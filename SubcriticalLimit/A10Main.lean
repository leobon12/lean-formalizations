import SubcriticalLimit.A09Main
import SubcriticalLimit.MxHeight

/-!
# `StA10`: `Er` is small against the height (second bound of Lemma 3.3)

`main_of : StA09 d → StA10 d`; `main : StA10 d`.

The height `v ∈ [k, k + 1)` at a mesh point costs `P(H_n(z) ≥ q n - (k + 1)) ≤ e^{-dn + q(k+1)}`; independently `P(Er > κ k) ≤ C e^{-K' k}`, `K' = q + 1 + 2/a`.
On `V ≥ a log n` we have `k + 1 ≥ a log n`, so `e^{-(2/a) k} ≤ e^{2/a} n^{-2}`. Sum over `k`, over at most `C e^{dn}` mesh points, and over `n ≥ N₀`.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology Set
open PositiveQMetric NonposCharge
open SubcriticalLimit.Skel
open HigherDimLFPP.DGZ (cbox)
open scoped NNReal ENNReal

namespace SubcriticalLimit.A10

variable {d : ℕ} [NeZero d]

/-- the upper tail of the field at one point, with the exponent `q` -/
theorem height_tail {K : NoiseKernel d} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} (S : Setup K P) (n : ℕ) (z : Space d) (s : ℝ) :
    P {ω | Mx.qd d * n - s ≤ Mx.Ht S n z ω} ≤ ENNReal.ofReal (Real.exp (-(d * n) + Mx.qd d * s)) := by
  have := S.isProbabilityMeasure
  have hl := Mx.hasLaw_Ht S (Nat.cast_nonneg n : (0 : ℝ) ≤ n) z
  have hq := (Mx.qd_pos d).le
  have hm : mgf (Mx.Ht S n z) P (Mx.qd d) = Real.exp (d * n) := by
    rw [mgf_gaussianReal hl]
    congr 1
    rw [Real.coe_toNNReal _ (Nat.cast_nonneg n), ← Mx.qd_sq d]; ring
  have hi : Integrable (fun ω => Real.exp (Mx.qd d * Mx.Ht S n z ω)) P := by
    by_contra h
    exact (Real.exp_pos _).ne' (hm.symm.trans (mgf_undef h))
  have h := measure_ge_le_exp_mul_mgf (μ := P) (X := Mx.Ht S n z) (Mx.qd d * n - s) hq hi
  rw [← ENNReal.ofReal_toReal (measure_ne_top P _)]
  refine ENNReal.ofReal_le_ofReal (h.trans (le_of_eq ?_))
  rw [hm, ← Real.exp_add]
  congr 1
  have := Mx.qd_sq d
  linear_combination (-2 * (n : ℝ)) * this

/-- one mesh point: the sum over the integer part of the height -/
theorem point {K : NoiseKernel d} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} (S : Setup K P) {E : Ω → ℝ≥0∞} {n : ℕ} (hn : 1 ≤ n) {z : Space d}
    {κ a C : ℝ} (hκ : 0 < κ) (ha : 0 < a) (hC : 0 < C)
    (hE : ∀ v : ℝ, 0 ≤ v → P {ω | ENNReal.ofReal (κ * v) < E ω} ≤ ENNReal.ofReal (C * Real.exp (-((Mx.qd d + 1 + 2 / a) * v)))) (hi : IndepFun E (Mx.Ht S n z) P) :
    P {ω | a * Real.log n ≤ Mx.V S n z ω ∧ ENNReal.ofReal (κ * Mx.V S n z ω) < E ω} ≤
      ENNReal.ofReal (C * Real.exp (Mx.qd d + 2 / a) * (∑' k : ℕ, Real.exp (-(k : ℝ))) * (Real.exp (-(d * n)) * ((n : ℝ) ^ 2)⁻¹)) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hlog : 0 ≤ Real.log n := Real.log_natCast_nonneg n
  set B : ℝ := C * Real.exp (Mx.qd d + 2 / a) * (Real.exp (-(d * n)) * ((n : ℝ) ^ 2)⁻¹) with hB
  have hB0 : 0 ≤ B := by positivity
  let G : ℕ → Set Ω := fun k => {ω | a * Real.log n ≤ k + 1 ∧ ENNReal.ofReal (κ * k) < E ω ∧ Mx.qd d * n - (k + 1) ≤ Mx.Ht S n z ω}
  have hsub : {ω | a * Real.log n ≤ Mx.V S n z ω ∧ ENNReal.ofReal (κ * Mx.V S n z ω) < E ω} ⊆ ⋃ k, G k := by
    rintro ω ⟨h1, h2⟩
    have hV : 0 ≤ Mx.V S n z ω := (mul_nonneg ha.le hlog).trans h1
    have h3 := Nat.floor_le hV
    have h4 := (Nat.lt_floor_add_one (Mx.V S n z ω)).le
    refine mem_iUnion.2 ⟨⌊Mx.V S n z ω⌋₊, h1.trans h4, lt_of_le_of_lt (ENNReal.ofReal_le_ofReal (by gcongr)) h2, ?_⟩
    have h5 : Mx.V S n z ω = Mx.qd d * n - Mx.Ht S n z ω := rfl
    linarith
  have hG : ∀ k, P (G k) ≤ ENNReal.ofReal (B * Real.exp (-(k : ℝ))) := by
    intro k
    by_cases hk : a * Real.log n ≤ k + 1
    swap
    · have : G k = ∅ := by ext ω; simp [G, hk]
      rw [this, measure_empty]; exact zero_le
    have h1 : G k ⊆ E ⁻¹' Ioi (ENNReal.ofReal (κ * k)) ∩ Mx.Ht S n z ⁻¹' Ici (Mx.qd d * n - (k + 1)) := fun ω h => ⟨h.2.1, h.2.2⟩
    refine (measure_mono h1).trans ?_
    rw [hi.measure_inter_preimage_eq_mul _ _ measurableSet_Ioi measurableSet_Ici]
    refine (mul_le_mul' (hE k k.cast_nonneg) (height_tail S n z (k + 1))).trans ?_
    rw [← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have h2 : 2 * Real.log n ≤ 2 / a * (k + 1) := by
      rw [div_mul_eq_mul_div, le_div_iff₀ ha]; linarith
    have h3 : ((n : ℝ) ^ 2)⁻¹ = Real.exp (-(2 * Real.log n)) := by
      rw [Real.exp_neg, two_mul, Real.exp_add, Real.exp_log hn0, sq]
    rw [hB, h3]
    simp only [mul_assoc, ← Real.exp_add]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hC.le
    linarith
  have hs : Summable fun k : ℕ => Real.exp (-(k : ℝ)) := Real.summable_exp_neg_nat
  calc _ ≤ P (⋃ k, G k) := measure_mono hsub
    _ ≤ ∑' k, P (G k) := measure_iUnion_le _
    _ ≤ ∑' k : ℕ, ENNReal.ofReal (B * Real.exp (-(k : ℝ))) := ENNReal.tsum_le_tsum hG
    _ = ENNReal.ofReal (∑' k : ℕ, B * Real.exp (-(k : ℝ))) := (ENNReal.ofReal_tsum_of_nonneg (fun k => by positivity) (hs.mul_left B)).symm
    _ = _ := by rw [tsum_mul_left, hB]; congr 1; ring

/-- **`StA10` from `StA09`.** `p₀` is that of `StA09`. -/
theorem main_of (h09 : StA09 d) : StA10 d := by
  intro K
  obtain ⟨p₀, hp₀, h09⟩ := h09 K
  refine ⟨p₀, hp₀, ?_⟩
  intro Ω _ P S R κ a ε hκ ha hε
  have hq := Mx.qd_pos d
  obtain ⟨C, hC, h09⟩ := h09 κ (Mx.qd d + 1 + 2 / a) hκ (by positivity)
  obtain ⟨ρ, hρ, hJ⟩ := Mx.exists_radius (HigherDimLFPP.Osc.isCompact_box (0 : Space d) R).isBounded
  set M : ℝ := C * Real.exp (Mx.qd d + 2 / a) * ∑' k : ℕ, Real.exp (-(k : ℝ)) with hM
  have hM0 : 0 ≤ M := mul_nonneg (by positivity) (tsum_nonneg fun k => (Real.exp_pos _).le)
  let f : ℕ → ℝ := fun n => (2 * (ρ / 1) + 3) ^ d * M * ((n : ℝ) ^ 2)⁻¹
  have hf0 : ∀ n, 0 ≤ f n := fun n => by positivity
  have hf : Summable f := (Real.summable_nat_pow_inv.2 one_lt_two).mul_left _
  obtain ⟨N, hN⟩ := ((tendsto_sum_nat_add f).eventually_lt_const hε).exists_forall_of_atTop
  refine ⟨max N 1, fun Λ D hD A hA => ?_⟩
  let T : ℕ → Space d → Set Ω := fun n z => {ω | a * Real.log n ≤ Mx.V S n z ω ∧ ENNReal.ofReal (κ * Mx.V S n z ω) < Er S D Λ A n z ω}
  have hT : ∀ n, 1 ≤ n → P (⋃ z ∈ Mx.gridF d 1 ρ n, T n z) ≤ ENNReal.ofReal (f n) := by
    intro n hn
    refine (measure_biUnion_finset_le _ _).trans ?_
    refine (Finset.sum_le_sum fun z _ => point S hn hκ ha hC (h09 S Λ D hD A hA n z).1 (h09 S Λ D hD A hA n z).2).trans ?_
    rw [Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _), ← hM]
    refine ENNReal.ofReal_le_ofReal ?_
    refine (mul_le_mul_of_nonneg_right (Mx.card_gridF one_pos hρ n) (by positivity)).trans (le_of_eq ?_)
    have : Real.exp (d * n) * Real.exp (-(d * n)) = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    linear_combination ((2 * (ρ / 1) + 3) ^ d * M * ((n : ℝ) ^ 2)⁻¹) * this
  have hsub : {ω | ∃ n : ℕ, max N 1 ≤ n ∧ ∃ z ∈ Mx.mesh 1 n (cbox 0 R), a * Real.log n ≤ Mx.V S n z ω ∧ ENNReal.ofReal (κ * Mx.V S n z ω) < Er S D Λ A n z ω} ⊆
      ⋃ m : ℕ, ⋃ z ∈ Mx.gridF d 1 ρ (m + max N 1), T (m + max N 1) z := by
    rintro ω ⟨n, hn, z, hz, h⟩
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
    exact mem_iUnion.2 ⟨m, mem_iUnion₂.2 ⟨z, Mx.mesh_subset one_pos hJ _ hz, h⟩⟩
  calc _ ≤ _ := measure_mono hsub
    _ ≤ ∑' m, P (⋃ z ∈ Mx.gridF d 1 ρ (m + max N 1), T (m + max N 1) z) := measure_iUnion_le _
    _ ≤ ∑' m : ℕ, ENNReal.ofReal (f (m + max N 1)) := ENNReal.tsum_le_tsum fun m => hT _ (by omega)
    _ = ENNReal.ofReal (∑' m : ℕ, f (m + max N 1)) := (ENNReal.ofReal_tsum_of_nonneg (fun m => hf0 _) ((summable_nat_add_iff _).2 hf)).symm
    _ ≤ _ := ENNReal.ofReal_le_ofReal (hN _ (le_max_left _ _)).le

/-- **`StA10`, `Er` is small against the height.** -/
theorem main (hd : 3 ≤ d) : StA10 d := main_of (A09.main hd)

end SubcriticalLimit.A10
