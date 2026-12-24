import AlmostSureLFPP.ShjCell

/-!
# J14, third part: all cells of all levels (Borel-Cantelli)

At level `n` the cells which meet `Q_R` are at most `C n^{Ad}`, and each has a large oscillation with probability at most `C e^{-cn}`. So almost surely, for all large `n`:
`|H_t(x) - H_{t'}(x')| ≤ η` for `t, t' ∈ [α log₂ n, α log₂ (n+1)]`, `x ∈ Q_R`, `|x - x'| ≤ M n^{-α-1}` (`core`).
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology Set
open PositiveQMetric NonposCharge AllChargeCovariance
open AlmostSureLFPP.Jsh (sharpVec)
open scoped NNReal ENNReal

namespace AlmostSureLFPP.Shj
variable {d : ℕ}

/-- the cells of level `n` which are used for `Q_R` -/
def cells (d : ℕ) (α : ℝ) (R n : ℕ) : Finset (Fin d → ℤ) := Fintype.piFinset fun _ => Finset.Icc (-(((R + 1) * (n + 1) ^ ⌈α + 1⌉₊ : ℕ) : ℤ)) (((R + 1) * (n + 1) ^ ⌈α + 1⌉₊ : ℕ) : ℤ)

theorem card_cells_le (α : ℝ) (R n : ℕ) : ((cells d α R n).card : ℝ) ≤ (3 * (R + 1)) ^ d * ((n : ℝ) + 1) ^ (⌈α + 1⌉₊ * d) := by
  set N : ℕ := (R + 1) * (n + 1) ^ ⌈α + 1⌉₊ with hN
  have hN1 : 1 ≤ N := Nat.one_le_iff_ne_zero.2 (by positivity)
  have e : (cells d α R n).card = (2 * N + 1) ^ d := by
    rw [cells, Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin, Int.card_Icc, ← hN]
    congr 1; omega
  rw [e, pow_mul, ← mul_pow]
  push_cast
  refine pow_le_pow_left₀ (by positivity) ?_ d
  have h1 : (1 : ℝ) ≤ N := by exact_mod_cast hN1
  have h2 : (N : ℝ) = (R + 1) * ((n : ℝ) + 1) ^ ⌈α + 1⌉₊ := by rw [hN]; push_cast; ring
  calc 2 * (N : ℝ) + 1 ≤ 3 * N := by linarith
    _ = _ := by rw [h2]; ring

/-- Every pair of points of the statement is in one cell. -/
theorem exists_cell {α : ℝ} (hα : 0 < α) (M R : ℕ) {n : ℕ} (hn : 1 ≤ n) {x : Space d} (hx : ∀ i, |x i| ≤ R) :
    ∃ a ∈ cells d α R n, ∀ (t : ℝ≥0) (x' : Space d), (t : ℝ) ∈ Icc (tn α n) (tn α (n + 1)) → (∀ i, |x i - x' i| ≤ M * lam α n) →
      ∃ p : Fin (d + 1) → unitInterval, cT α n p = t ∧ cX α M n a p = x' := by
  have hl := lam_pos (α := α) hn
  have h1n : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have h0n : (0 : ℝ) < n := by linarith
  have hM : (0 : ℝ) < 2 * M + 1 := by positivity
  refine ⟨fun i => ⌊x i / lam α n⌋, Fintype.mem_piFinset.2 fun i => ?_, fun t x' ht hx' => ?_⟩
  · have h1 : |x i / lam α n| ≤ R * ((n : ℝ) + 1) ^ ⌈α + 1⌉₊ := by
      rw [abs_div, abs_of_pos hl, lam, Real.rpow_neg h0n.le, div_inv_eq_mul]
      have h2 : (n : ℝ) ^ (α + 1) ≤ ((n : ℝ) + 1) ^ ⌈α + 1⌉₊ := by
        rw [← Real.rpow_natCast]
        exact (Real.rpow_le_rpow h0n.le (by linarith) (by linarith)).trans (Real.rpow_le_rpow_of_exponent_le (by linarith) (Nat.le_ceil _))
      exact mul_le_mul (hx i) h2 (by positivity) (by positivity)
    have h3 : (1 : ℝ) ≤ ((n : ℝ) + 1) ^ ⌈α + 1⌉₊ := one_le_pow₀ (by linarith)
    rw [abs_le] at h1
    have hN : (((((R + 1) * (n + 1) ^ ⌈α + 1⌉₊ : ℕ) : ℤ)) : ℝ) = R * ((n : ℝ) + 1) ^ ⌈α + 1⌉₊ + ((n : ℝ) + 1) ^ ⌈α + 1⌉₊ := by push_cast; ring
    refine Finset.mem_Icc.2 ⟨Int.le_floor.2 ?_, (Int.cast_le (R := ℝ)).1 ((Int.floor_le _).trans ?_)⟩
    · rw [Int.cast_neg, hN]; linarith [h1.1]
    · rw [hN]; linarith [h1.2]
  · have hT : 0 < tn α (n + 1) - tn α n := sub_pos.2 (tn_lt hα hn)
    have hp0 : ((t : ℝ) - tn α n) / (tn α (n + 1) - tn α n) ∈ Icc (0 : ℝ) 1 :=
      ⟨div_nonneg (by linarith [ht.1]) hT.le, (div_le_one hT).2 (by linarith [ht.2])⟩
    have hpi : ∀ i, (x' i / lam α n - ⌊x i / lam α n⌋ + M) / (2 * M + 1) ∈ Icc (0 : ℝ) 1 := fun i => by
      have h1 : |x i / lam α n - x' i / lam α n| ≤ M := by
        rw [← sub_div, abs_div, abs_of_pos hl, div_le_iff₀ hl]; exact hx' i
      have h2 := Int.floor_le (x i / lam α n)
      have h3 := Int.lt_floor_add_one (x i / lam α n)
      have h4 : (0 : ℝ) ≤ M := Nat.cast_nonneg M
      rw [abs_le] at h1
      exact ⟨div_nonneg (by linarith [h1.2]) hM.le, (div_le_one hM).2 (by linarith [h1.1])⟩
    refine ⟨Fin.cons ⟨_, hp0⟩ fun i => ⟨_, hpi i⟩, NNReal.coe_injective ?_, ?_⟩
    · rw [coe_cT hα hn]
      simp only [Fin.cons_zero]
      field_simp
      ring
    · ext i
      simp only [cX, Fin.cons_succ]
      field_simp
      ring

/-- **The oscillation of the sharp field in depth and position**, almost surely at all large levels. -/
theorem core [NeZero d] {K : NoiseKernel d} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} (S : Setup K P) (hS : HasJointSharpField S) {α : ℝ} (hα : 0 < α) (M R : ℕ) {η : ℝ} (hη : 0 < η) :
    ∀ᵐ ω ∂P, ∀ᶠ n : ℕ in atTop, ∀ t t' : ℝ≥0, (t : ℝ) ∈ Icc (tn α n) (tn α (n + 1)) → (t' : ℝ) ∈ Icc (tn α n) (tn α (n + 1)) → ∀ x x' : Space d, (∀ i, |x i| ≤ R) →
      (∀ i, |x i - x' i| ≤ M * lam α n) → |S.sharp t ω x - S.sharp t' ω x'| ≤ η := by
  obtain ⟨C, hC, hcell⟩ := exists_cell_bound K.2 hα M
  let Y : ℕ → (Fin d → ℤ) → (Fin (d + 1) → unitInterval) → Ω → ℝ := fun n a p ω => S.sharp (cT α n p) ω (cX α M n a p)
  let E : ℕ → (Fin d → ℤ) → Set Ω := fun n a => {ω | ∃ p, η / 2 ≤ |Y n a p ω - Y n a 0 ω|}
  let Bad : ℕ → Set Ω := fun n => {ω | 1 ≤ n ∧ ω ∈ ⋃ a ∈ cells d α R n, E n a}
  set c : ℝ := (η / 2) ^ 2 / (4 * C) with hc
  have hc0 : 0 < c := by positivity
  set A : ℕ := ⌈α + 1⌉₊ * d
  set B : ℝ := (3 * (R + 1)) ^ d * (2 * Real.exp (1000 * ((d + 1 : ℕ) + 1))) * Real.exp c with hB
  have hB0 : 0 ≤ B := by positivity
  let f : ℕ → ℝ := fun n => B * (((n + 1 : ℕ) : ℝ) ^ A * Real.exp (-c * (n + 1 : ℕ)))
  have hf0 : ∀ n, 0 ≤ f n := fun n => by positivity
  have hE : ∀ n, 1 ≤ n → ∀ a, P (E n a) ≤ ENNReal.ofReal (2 * Real.exp (1000 * ((d + 1 : ℕ) + 1)) * Real.exp (-(c * n))) := fun n hn a => by
    have h0 : (0 : ℝ) < n := by exact_mod_cast hn
    have h := osc_tail S.whiteNoise (fun p => sharpVec K.1 (cT α n p) (cX α M n a p)) (Y n a) (fun p => sharp_ae_eq S _ _)
      (hS.mono fun ω hω => hω.comp (continuous_cell α M n a)) (div_pos hC h0) (hcell n hn a) (half_pos hη).le
    have e : (η / 2) ^ 2 / (4 * (C / n)) = c * n := by rw [hc]; field_simp
    rwa [e] at h
  have hBad : ∀ n, P (Bad n) ≤ ENNReal.ofReal (f n) := fun n => by
    by_cases hn : 1 ≤ n
    · calc P (Bad n) ≤ P (⋃ a ∈ cells d α R n, E n a) := measure_mono fun ω h => h.2
        _ ≤ ∑ a ∈ cells d α R n, P (E n a) := measure_biUnion_finset_le _ _
        _ ≤ ∑ _a ∈ cells d α R n, ENNReal.ofReal (2 * Real.exp (1000 * ((d + 1 : ℕ) + 1)) * Real.exp (-(c * n))) := Finset.sum_le_sum fun a _ => hE n hn a
        _ = ENNReal.ofReal ((cells d α R n).card * (2 * Real.exp (1000 * ((d + 1 : ℕ) + 1)) * Real.exp (-(c * n)))) := by
            rw [Finset.sum_const, nsmul_eq_mul, ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
        _ ≤ ENNReal.ofReal (f n) := by
            refine ENNReal.ofReal_le_ofReal ((mul_le_mul_of_nonneg_right (card_cells_le α R n) (by positivity)).trans (le_of_eq ?_))
            have e : Real.exp (-(c * n)) = Real.exp c * Real.exp (-c * (n + 1 : ℕ)) := by rw [← Real.exp_add]; congr 1; push_cast; ring
            simp only [f, hB, e]; push_cast; ring
    · have e : Bad n = ∅ := by ext ω; simp only [Bad, mem_ofPred_eq, hn, false_and, mem_empty_iff_false]
      rw [e, measure_empty]; exact zero_le
  have hs : Summable f := ((summable_nat_add_iff 1).2 (Real.summable_pow_mul_exp_neg_nat_mul A hc0)).mul_left B
  have hsum : ∑' n, P (Bad n) ≠ ∞ := ne_top_of_le_ne_top (by rw [← ENNReal.ofReal_tsum_of_nonneg hf0 hs]; exact ENNReal.ofReal_ne_top) (ENNReal.tsum_le_tsum hBad)
  filter_upwards [ae_eventually_notMem hsum] with ω hω
  filter_upwards [hω, eventually_ge_atTop 1] with n hb hn t t' ht ht' x x' hx hxx
  obtain ⟨a, ha, hcov⟩ := exists_cell hα M R hn hx
  obtain ⟨p, hp1, hp2⟩ := hcov t x ht fun i => by rw [sub_self, abs_zero]; exact mul_nonneg (Nat.cast_nonneg _) (lam_pos hn).le
  obtain ⟨p', hp1', hp2'⟩ := hcov t' x' ht' hxx
  have hg : ∀ q, |Y n a q ω - Y n a 0 ω| < η / 2 := fun q => by
    by_contra hq
    exact hb ⟨hn, mem_iUnion₂.2 ⟨a, ha, q, not_lt.1 hq⟩⟩
  have h1 := abs_lt.1 (hg p)
  have h2 := abs_lt.1 (hg p')
  simp only [Y, hp1, hp2, hp1', hp2'] at h1 h2
  rw [abs_le]; constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]

end AlmostSureLFPP.Shj
