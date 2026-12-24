import AlmostSureLFPP.MixAux
import AlmostSureLFPP.NzrMetric

/-!
# Step B4: joining at small multiples of the lengths (`Skel.StB4`)

From many good levels (`StMANY`, test `pkg Λ`, a constant number of levels), solid cubes (`StB4a`, for `U` the buffer of `A_1(0)` and for `U = {1/4 < |x| < 9/4}`) and the polynomial bounds for the units (`StB5u`, only to bound finitely many of them from above and below, uniformly in the depth).
Order of the constants: `K ≥ Λe^b/τ`; the levels `[m,2m]` with `18K 2^{-m} ≤ 1` and `C 3^d 2^{-2m} ≤ p/3`; `η = 2^{-2m}/4`; then `n, H₁` of `StB4a`; then `H`.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology PositiveQMetric NonposCharge NonposCharge.Proofs
open HigherDimLFPP.DGZ (cbox obox)
open scoped ENNReal

namespace AlmostSureLFPP.Mix
open Skel
variable {d : ℕ}

/-- three events of probability `≤ p/3` and a null set -/
theorem union_bound {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {p : ℝ} (hp : 0 < p) {A E₁ E₂ E₃ N : Set Ω} (h1 : P E₁ ≤ ENNReal.ofReal (p / 3)) (h2 : P E₂ ≤ ENNReal.ofReal (p / 3)) (h3 : P E₃ ≤ ENNReal.ofReal (p / 3)) (h4 : P N = 0)
    (h : ∀ ω, ω ∉ E₁ → ω ∉ E₂ → ω ∉ E₃ → ω ∉ N → ω ∉ A) : P A ≤ ENNReal.ofReal p := by
  have hsub : A ⊆ (E₁ ∪ E₂) ∪ (E₃ ∪ N) := fun ω hω => by
    by_contra hcon
    simp only [mem_union, not_or] at hcon
    exact h ω hcon.1.1 hcon.1.2 hcon.2.1 hcon.2.2 hω
  refine (measure_mono hsub).trans ((measure_union_le _ _).trans ((add_le_add ((measure_union_le _ _).trans (add_le_add h1 h2)) ((measure_union_le _ _).trans (add_le_add h3 h4.le))).trans ?_))
  rw [add_zero, ← ENNReal.ofReal_add (by linarith) (by linarith), ← ENNReal.ofReal_add (by linarith) (by linarith)]
  exact ENNReal.ofReal_le_ofReal (by linarith)

/-- the bounds of `StB4a` with the units bounded -/
theorem sol_le {H₁ S s H₀ : ℝ} (hH : 0 < H₁) (hs : s ≤ S) (hS : 0 ≤ S) (h : H₁ * (1 + S) ≤ H₀) {x y : ℝ≥0∞} (hx : x ≤ ENNReal.ofReal H₁) (hy : y ≤ ENNReal.ofReal (H₁ * s)) : x ≤ ENNReal.ofReal H₀ ∧ y ≤ ENNReal.ofReal H₀ :=
  ⟨hx.trans (ENNReal.ofReal_le_ofReal (by nlinarith)), hy.trans (ENNReal.ofReal_le_ofReal (by nlinarith))⟩

/-- **Step B4** (`Skel.StB4`), from MANY, B4a, B5u. -/
theorem main (d : ℕ) [NeZero d] (hM : StMANY d) (hS : StB4a d) (hU : StB5u d) : StB4 d := by
  intro hd k
  obtain ⟨p₁, hp₁, hM⟩ := hM hd k (1 / 2) (1 / 2) 1 (by norm_num) (by norm_num)
  obtain ⟨p₂, hp₂, hS⟩ := hS hd k
  obtain ⟨p₃, hp₃, hU⟩ := hU hd k
  refine ⟨min p₁ (min p₂ p₃), lt_min hp₁ (lt_min hp₂ hp₃), fun ψ q D hD Λ τ p hΛ hτ hp => ?_⟩
  have hψ : 0 < ψ := by cases hD with
    | plane h _ => exact h
    | higher h _ _ => exact h
  obtain ⟨B, b, -, -, hM⟩ := hM ψ hψ
  obtain ⟨v₀, C, hv₀, hC, hM⟩ := hM (.pkg Λ) hΛ
  obtain ⟨A₁, w₃, hA₁, hw₃, hU⟩ := hU ψ q D hD Λ hΛ
  set Λ' : ℝ := Λ * Real.exp b with hΛ'
  have hΛ0 : 0 < Λ' := by positivity
  obtain ⟨K, hK⟩ := exists_nat_ge (Λ' / τ)
  have hK0 : 0 < K := by
    have : (0 : ℝ) < K := (by positivity : 0 < Λ' / τ).trans_le hK
    exact_mod_cast this
  have hKτ : Λ' ≤ τ * K := by rwa [div_le_iff₀' hτ] at hK
  obtain ⟨m, hm1, hm2, hm3⟩ := exists_level K (C * 3 ^ d) (p / 3) (by linarith)
  set r₀ : ℝ := (2 : ℝ) ^ (-((2 * m : ℕ) : ℝ)) with hr₀
  have hr0 : 0 < r₀ := by positivity
  obtain ⟨n₁, H₁, w₁, -, hH₁, hw₁, hS₁⟩ := hS ψ q D hD Λ (r₀ / 4) (p / 3) 0 (buf 0 1) (shl 0 1) hΛ (by positivity) (by linarith) (isOpen_buf _ _) (isConnected_buf hd) (isCompact_shl _ _) (shl_subset_buf _ one_pos)
  obtain ⟨n₂, H₂, w₂, -, hH₂, hw₂, hS₂⟩ := hS ψ q D hD Λ (r₀ / 4) (p / 3) 0 (bufS d) (insert (halfPt d) (shl 0 1)) hΛ (by positivity) (by linarith) isOpen_bufS (isConnected_bufS hd) ((isCompact_shl _ _).insert _)
    (insert_subset (halfPt_mem hd) ((shl_subset_buf _ one_pos).trans buf_subset_bufS))
  -- the bound for the sums of the units
  set S : ℕ → ℝ := fun n => ∑ j ∈ Finset.Icc 0 n, A₁ * (2 : ℝ) ^ (A₁ * j) with hSdef
  have hS0 : ∀ n, 0 ≤ S n := fun n => Finset.sum_nonneg fun j _ => by positivity
  set H₀ : ℝ := H₁ * (1 + S n₁) + H₂ * (1 + S n₂) with hH₀
  have hH₀1 : H₁ * (1 + S n₁) ≤ H₀ := by have := hS0 n₂; have : 0 ≤ H₂ * (1 + S n₂) := by positivity
                                         linarith
  have hH₀2 : H₂ * (1 + S n₂) ≤ H₀ := by have := hS0 n₁; have : 0 ≤ H₁ * (1 + S n₁) := by positivity
                                         linarith
  have hH₀0 : 0 ≤ H₀ := by have := hS0 n₁; exact le_trans (by positivity) hH₀1
  set κ : ℝ := A₁ * (2 : ℝ) ^ (A₁ * ((2 * m : ℕ) : ℝ)) * (2 : ℝ) ^ (|ψ * q| * ((2 * m : ℕ) : ℝ)) with hκ
  have hκ0 : 0 < κ := by positivity
  refine ⟨(1 + 2 * Λ') * (H₀ + 1) + Λ' * κ, (v₀ + 4 * m) + 2 * n₁ + 2 * n₂ + w₁ + w₂ + w₃, by positivity, ?_, ?_⟩
  · have : (0 : ℝ) ≤ m := m.cast_nonneg
    have : (0 : ℝ) ≤ n₁ := n₁.cast_nonneg
    have : (0 : ℝ) ≤ n₂ := n₂.cast_nonneg
    linarith
  intro Ω _ P _ W hW o ρ₀ a v hF hv
  have hvk := four_le_vk ρ₀
  have m0 : (0 : ℝ) ≤ m := m.cast_nonneg
  have n10 : (0 : ℝ) ≤ n₁ := n₁.cast_nonneg
  have n20 : (0 : ℝ) ≤ n₂ := n₂.cast_nonneg
  have hv' : (v₀ + 4 * m) * vk ρ₀ + 2 * n₁ * vk ρ₀ + 2 * n₂ * vk ρ₀ + w₁ * vk ρ₀ + w₂ * vk ρ₀ + w₃ * vk ρ₀ ≤ v := le_trans (le_of_eq (by ring)) hv
  have hvk1 : 1 ≤ vk ρ₀ := by linarith
  have hvk0 : 0 ≤ vk ρ₀ := by linarith
  have f0 : v₀ * vk ρ₀ + 4 * m ≤ (v₀ + 4 * m) * vk ρ₀ := by
    rw [add_mul]; exact add_le_add_right (le_mul_of_one_le_right (by linarith) hvk1) _
  have f1 : 2 * (n₁ : ℝ) ≤ 2 * n₁ * vk ρ₀ := le_mul_of_one_le_right (by linarith) hvk1
  have f2 : 2 * (n₂ : ℝ) ≤ 2 * n₂ * vk ρ₀ := le_mul_of_one_le_right (by linarith) hvk1
  have f3 : 0 ≤ w₁ * vk ρ₀ := mul_nonneg (by linarith) hvk0
  have f4 : 0 ≤ w₂ * vk ρ₀ := mul_nonneg (by linarith) hvk0
  have f5 : 0 ≤ w₃ * vk ρ₀ := mul_nonneg (by linarith) hvk0
  have f6 : vk ρ₀ ≤ v₀ * vk ρ₀ := le_mul_of_one_le_left hvk0 hv₀
  have hv0 : 0 ≤ v := by linarith
  -- the units
  have hun := hU P W hW o ρ₀ a v (hF.mono (by linarith) le_rfl ((min_le_right _ _).trans (min_le_right _ _)) le_rfl) (by linarith)
  have hsum : ∀ n : ℕ, 2 * (n : ℝ) ≤ v → ∑ j ∈ Finset.Icc 0 n, sT a v j ≤ S n := fun n hn => Finset.sum_le_sum fun j hj => by
    have : (j : ℝ) ≤ n := by exact_mod_cast (Finset.mem_Icc.1 hj).2
    exact (hun j (by linarith)).2
  -- the three bad events
  have e1 := hS₁ P W hW o ρ₀ a v (hF.mono (by linarith) le_rfl ((min_le_right _ _).trans (min_le_left _ _)) le_rfl) (by linarith)
  have e2 := hS₂ P W hW o ρ₀ a v (hF.mono (by linarith) le_rfl ((min_le_right _ _).trans (min_le_left _ _)) le_rfl) (by linarith)
  have hcard : (Finset.Icc m (2 * m)).card = m + 1 := by rw [Nat.card_Icc]; omega
  have e3 := hM q D hD P W hW o ρ₀ hF.adm a hF.nrm v 3 (2 * m) (Finset.Icc m (2 * m)) (by norm_num) (fun j hj => by
    have hj2 := (Finset.mem_Icc.1 hj).2
    have hj3 : (j : ℝ) ≤ 2 * m := by exact_mod_cast hj2
    refine ⟨hj2, by linarith, ?_⟩
    exact (hF.pkg (v - j) ⟨by linarith, by linarith [(j.cast_nonneg : (0 : ℝ) ≤ j)]⟩).trans (ENNReal.ofReal_le_ofReal (min_le_left _ _))) (by rw [hcard]; push_cast; linarith)
  have e4 : P {ω | ¬ EucCont (W.M D ω)} = 0 := ae_iff.1 ((Nzr.ae_continuous_val P W.h hD W.isNormalizedLGF).mono fun ω h P a b hP _ => h.comp_continuousOn hP.2)
  refine union_bound hp e1 e2 (e3.trans (ENNReal.ofReal_le_ofReal hm3)) e4 fun ω g1 g2 g3 g4 => ?_
  rw [mem_ofPred_eq, not_not] at g1 g2 g4
  rw [mem_ofPred_eq] at g3
  push Not at g3
  refine fun hω => hω (tauEv_of (D := W.M D ω) (T := W.T o ψ a v ω) (r₀ := r₀) (κ := κ) (C := Λ') (H₀ := H₀) g4 (eucCont_pathMet _ _) hK0 hr0 hΛ0.le hH₀0 hκ0.le ?_ ?_ ?_ le_rfl hKτ)
  · refine good_near hF.nrm hv0 hA₁ hm2 (fun j hj => hun j ?_) g3
    have : (j : ℝ) ≤ 2 * m := by exact_mod_cast hj
    linarith
  · intro x hx y hy
    have h1 := g1 x hx y hy
    exact sol_le hH₁ (hsum n₁ (by linarith)) (hS0 n₁) hH₀1 h1.1 h1.2
  · intro y hy
    have h1 := g2 _ (mem_insert _ _) y (mem_insert_of_mem _ hy)
    exact sol_le hH₂ (hsum n₂ (by linarith)) (hS0 n₂) hH₀2 h1.1 h1.2

end AlmostSureLFPP.Mix
