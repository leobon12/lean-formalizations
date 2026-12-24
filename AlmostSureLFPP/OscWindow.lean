import AlmostSureLFPP.OscWeight
import HigherDimLFPPAS.Gauss.Window

/-!
# J13, part 2: Gaussian tail of the oscillation of `h ∗ κ_ε` over one window

`winProc κ h a n k p = H(t_n + σ τ_n, x) - H(t_n, x)`, `H = fld κ h`, `t_n = a log n`, `τ_n = a log(n+1) - a log n`, `x = ℓ_n (k + v)`, `ℓ_n = e^{-t_n} τ_n`, `p = (σ, v) ∈ [0,1]^{1+d}`.
The two tests have the same mass, so `winProc` is a process of pairings with tests of mean zero: Gaussian and centred by the definition of the field. `P(sup |winProc| ≥ x) ≤ c e^{-x²/(4Kτ_n)}` (`exists_win_sup_tail`).
The windows, cells and the chaining bound are those of `HigherDimLFPPAS.Gauss.Window`.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology PositiveQMetric
open HigherDimLQGMetric (IsNormalizedLGF testSub0)
open HigherDimLFPPAS.Gauss

namespace AlmostSureLFPP.Osc
variable {d : ℕ} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {h : Ω → Distribution d}

omit [MeasurableSpace Ω] in
theorem continuous_fld (κ : Mollifier d) (h : Ω → Distribution d) (ω : Ω) : Continuous fun q : ℝ × Space d => fld κ h q ω := by
  have h1 : Continuous fun q : ℝ × Space d => (sc q.1, q.2) := ((Real.continuous_exp.comp continuous_fst.neg).subtype_mk _).prodMk continuous_snd
  exact (ST.continuous_mollify_joint κ (h ω)).comp h1

/-- the difference of two mollifier tests has mean zero -/
def dTest (κ : Mollifier d) (q q' : ℝ × Space d) : HigherDimLQGMetric.TestRd0 d :=
  testSub0 (mollifierTest κ (sc q.1) q.2) (mollifierTest κ (sc q'.1) q'.2) (by rw [integral_mollifierTest, integral_mollifierTest])

omit [MeasurableSpace Ω] in
theorem apply_dTest (κ : Mollifier d) (h : Ω → Distribution d) (q q' : ℝ × Space d) (ω : Ω) : h ω (dTest κ q q').1 = fld κ h q ω - fld κ h q' ω := by
  simp only [dTest, HigherDimLQGMetric.testSub0_val, map_sub, fld, mollify]

omit [IsProbabilityMeasure P] in
theorem gaussian_diff (κ : Mollifier d) (hh : IsNormalizedLGF h P) {T : Type*} (a b : T → ℝ × Space d) : IsGaussianProcess (fun p ω => fld κ h (a p) ω - fld κ h (b p) ω) P := by
  have := hh.1.gaussian.comp_right fun p => dTest κ (a p) (b p)
  simpa only [Function.comp_def, apply_dTest] using this

omit [IsProbabilityMeasure P] in
theorem integral_diff (κ : Mollifier d) (hh : IsNormalizedLGF h P) (q q' : ℝ × Space d) : ∫ ω, (fld κ h q ω - fld κ h q' ω) ∂P = 0 := by
  simpa only [apply_dTest] using hh.1.centered (dTest κ q q')

omit [IsProbabilityMeasure P] in
theorem integrable_sq_diff (κ : Mollifier d) (hh : IsNormalizedLGF h P) (q q' : ℝ × Space d) : Integrable (fun ω => (fld κ h q ω - fld κ h q' ω) ^ 2) P :=
  ((gaussian_diff κ hh (fun _ : Unit => q) fun _ => q').hasGaussianLaw_eval ()).memLp_two.integrable_sq

/-- the window process -/
def winProc (κ : Mollifier d) (h : Ω → Distribution d) (a : ℝ) (n : ℕ) (k : Fin d → ℤ) (p : Fin (d + 1) → unitInterval) (ω : Ω) : ℝ :=
  fld κ h (winTopF2b a n k p) ω - fld κ h (winBaseF2b a n k p) ω

/-- `E (Y_p - Y_q)² ≤ K τ_n ‖p - q‖_∞` and `E Y_p² ≤ K τ_n`, for `n ≥ 1` with `τ_n ≤ 1` -/
theorem exists_win_increment (hd : 2 ≤ d) (κ : Mollifier d) :
    ∃ K : ℝ, 0 < K ∧ ∀ {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {h : Ω → Distribution d}, IsNormalizedLGF h P → ∀ {a : ℝ}, 0 < a → ∀ {n : ℕ}, 1 ≤ n →
      winSpanF2b a n ≤ 1 → ∀ (k : Fin d → ℤ) (p q : Fin (d + 1) → unitInterval),
      (∫ ω, (winProc κ h a n k p ω - winProc κ h a n k q ω) ^ 2 ∂P ≤ K * winSpanF2b a n * ‖cubeCoordF2b p - cubeCoordF2b q‖) ∧ ∫ ω, winProc κ h a n k p ω ^ 2 ∂P ≤ K * winSpanF2b a n := by
  obtain ⟨C, hC0, hC⟩ := exists_increment hd κ
  refine ⟨3 * C * (1 + 4 * √d) + 1, by positivity, fun {Ω} _ {P} _ {h} hh {a} ha {n} hn hτ1 k p q => ?_⟩
  set τ := winSpanF2b a n with hτ
  set T := winTimeF2b a n with hT
  set ℓ := winMeshF2b a n with hℓ
  have hτ0 : 0 < τ := winSpanF2b_pos ha hn
  have hℓ0 : 0 < ℓ := mul_pos (Real.exp_pos _) hτ0
  set Δ := ‖cubeCoordF2b p - cubeCoordF2b q‖ with hΔ
  have hΔ0 : 0 ≤ Δ := norm_nonneg _
  set xp := cellPtF2b ℓ k (cubeSpaceF2b p) with hxp
  set xq := cellPtF2b ℓ k (cubeSpaceF2b q) with hxq
  set tp := T + (p 0 : ℝ) * τ with htp
  set tq := T + (q 0 : ℝ) * τ with htq
  have hp0 := (p 0).2
  have hq0 := (q 0).2
  have htp1 : |tp - T| ≤ τ := by
    rw [htp, add_sub_cancel_left, abs_of_nonneg (by nlinarith [hp0.1]), mul_comm]
    nlinarith [hp0.2]
  have htq1 : |tq - T| ≤ τ := by
    rw [htq, add_sub_cancel_left, abs_of_nonneg (by nlinarith [hq0.1]), mul_comm]
    nlinarith [hq0.2]
  have hdiff : tp - tq = ((p 0 : ℝ) - (q 0 : ℝ)) * τ := by rw [htp, htq]; ring
  have hpq : |tp - tq| ≤ τ * Δ := by
    rw [hdiff, abs_mul, abs_of_pos hτ0, mul_comm]
    exact mul_le_mul_of_nonneg_left (abs_sub_le_cubeCoord p q 0) hτ0.le
  have hpq1 : |tp - tq| ≤ 1 := by
    rw [hdiff, abs_mul, abs_of_pos hτ0]
    have h1 : |(p 0 : ℝ) - (q 0 : ℝ)| ≤ 1 := by
      rw [abs_le]; constructor <;> linarith [hp0.1, hp0.2, hq0.1, hq0.2]
    nlinarith [abs_nonneg ((p 0 : ℝ) - (q 0 : ℝ))]
  have hx : ‖xp - xq‖ ≤ √d * (ℓ * Δ) :=
    (norm_cellPtF2b_sub_le hℓ0.le k _ _).trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (norm_cubeSpace_sub_le p q) hℓ0.le) (Real.sqrt_nonneg _))
  have hexpT : Real.exp T * ℓ = τ := by
    rw [hℓ, winMeshF2b, ← hT, ← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
  have htqT : tq ≤ T + 1 := by linarith [(abs_le.mp htq1).2]
  have hsp1 : Real.exp tq * ‖xp - xq‖ ≤ 3 * √d * τ * Δ := by
    have he : Real.exp tq ≤ 3 * Real.exp T := by
      calc Real.exp tq ≤ Real.exp (T + 1) := Real.exp_le_exp.2 htqT
        _ = Real.exp T * Real.exp 1 := Real.exp_add _ _
        _ ≤ Real.exp T * 3 := mul_le_mul_of_nonneg_left (by have := Real.exp_one_lt_d9; norm_num at this ⊢; linarith) (Real.exp_pos _).le
        _ = 3 * Real.exp T := by ring
    calc Real.exp tq * ‖xp - xq‖ ≤ (3 * Real.exp T) * (√d * (ℓ * Δ)) := mul_le_mul he hx (norm_nonneg _) (by positivity)
      _ = 3 * √d * (Real.exp T * ℓ) * Δ := by ring
      _ = 3 * √d * τ * Δ := by rw [hexpT]
  have hsp2 : Real.exp T * ‖xp - xq‖ ≤ √d * τ * Δ := by
    calc Real.exp T * ‖xp - xq‖ ≤ Real.exp T * (√d * (ℓ * Δ)) := mul_le_mul_of_nonneg_left hx (Real.exp_pos _).le
      _ = √d * (Real.exp T * ℓ) * Δ := by ring
      _ = √d * τ * Δ := by rw [hexpT]
  have m1 := hC hh tp tq hpq1 xp xp
  have m2 := hC hh tq tq (by simp) xp xq
  have m3 := hC hh T T (by simp) xp xq
  have m4 := hC hh tp T (htp1.trans hτ1) xp xp
  simp only [sub_self, norm_zero, mul_zero, add_zero, abs_zero, zero_add, max_self] at m1 m2 m3 m4
  constructor
  · have i1 := integrable_sq_diff κ hh (tp, xp) (tq, xp)
    have i2 := integrable_sq_diff κ hh (tq, xp) (tq, xq)
    have i3 := integrable_sq_diff κ hh (T, xp) (T, xq)
    have i12 : Integrable (fun ω => (fld κ h (tp, xp) ω - fld κ h (tq, xp) ω) ^ 2 + (fld κ h (tq, xp) ω - fld κ h (tq, xq) ω) ^ 2) P := i1.add i2
    calc ∫ ω, (winProc κ h a n k p ω - winProc κ h a n k q ω) ^ 2 ∂P
        ≤ ∫ ω, 3 * ((fld κ h (tp, xp) ω - fld κ h (tq, xp) ω) ^ 2 + (fld κ h (tq, xp) ω - fld κ h (tq, xq) ω) ^ 2 + (fld κ h (T, xp) ω - fld κ h (T, xq) ω) ^ 2) ∂P := by
          refine integral_mono_of_nonneg (Eventually.of_forall fun ω => sq_nonneg _) ((i12.add i3).const_mul 3) (Eventually.of_forall fun ω => ?_)
          have hdec : winProc κ h a n k p ω - winProc κ h a n k q ω = (fld κ h (tp, xp) ω - fld κ h (tq, xp) ω) + (fld κ h (tq, xp) ω - fld κ h (tq, xq) ω) + -(fld κ h (T, xp) ω - fld κ h (T, xq) ω) := by
            simp only [winProc, winTopF2b, winBaseF2b]
            ring
          have := sq_add_add_le_F2b (fld κ h (tp, xp) ω - fld κ h (tq, xp) ω) (fld κ h (tq, xp) ω - fld κ h (tq, xq) ω) (-(fld κ h (T, xp) ω - fld κ h (T, xq) ω))
          rw [← hdec, neg_sq] at this
          exact this
      _ = 3 * ((∫ ω, (fld κ h (tp, xp) ω - fld κ h (tq, xp) ω) ^ 2 ∂P) + (∫ ω, (fld κ h (tq, xp) ω - fld κ h (tq, xq) ω) ^ 2 ∂P) + ∫ ω, (fld κ h (T, xp) ω - fld κ h (T, xq) ω) ^ 2 ∂P) := by
          rw [integral_const_mul, integral_add i12 i3, integral_add i1 i2]
      _ ≤ 3 * (C * (τ * Δ) + C * (3 * √d * τ * Δ) + C * (√d * τ * Δ)) := by
          gcongr
          · exact m1.trans (mul_le_mul_of_nonneg_left hpq hC0)
          · exact m2.trans (mul_le_mul_of_nonneg_left hsp1 hC0)
          · exact m3.trans (mul_le_mul_of_nonneg_left hsp2 hC0)
      _ ≤ (3 * C * (1 + 4 * √d) + 1) * τ * Δ := by
          have : 0 ≤ τ * Δ := mul_nonneg hτ0.le hΔ0
          nlinarith
  · refine (show ∫ ω, winProc κ h a n k p ω ^ 2 ∂P ≤ C * |tp - T| from m4).trans ?_
    have hc : C ≤ 3 * C * (1 + 4 * √d) + 1 := by nlinarith [Real.sqrt_nonneg (d : ℝ), mul_nonneg hC0 (Real.sqrt_nonneg (d : ℝ))]
    exact (mul_le_mul_of_nonneg_left htp1 hC0).trans (mul_le_mul_of_nonneg_right hc hτ0.le)

/-- **Uniform Gaussian tail of the window suprema.** -/
theorem exists_win_sup_tail (hd : 2 ≤ d) (κ : Mollifier d) :
    ∃ K : ℝ, 0 < K ∧ ∀ {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {h : Ω → Distribution d}, IsNormalizedLGF h P → ∀ {a : ℝ}, 0 < a → ∀ {n : ℕ}, 1 ≤ n →
      winSpanF2b a n ≤ 1 → ∀ (k : Fin d → ℤ) {x : ℝ}, 0 ≤ x →
      P.real {ω | x ≤ ⨆ p, |winProc κ h a n k p ω|} ≤ 2 * Real.exp (1000 * ((d : ℝ) + 2)) * Real.exp (-x ^ 2 / (2 * (2 * (K * winSpanF2b a n)))) := by
  obtain ⟨K, hK0, hK⟩ := exists_win_increment hd κ
  refine ⟨K, hK0, fun {Ω} _ {P} _ {h} hh {a} ha {n} hn hτ1 k x hx => ?_⟩
  have hτ0 := winSpanF2b_pos ha hn
  set L : ℝ := √(K * winSpanF2b a n) with hLdef
  have hL0 : 0 < L := Real.sqrt_pos.2 (mul_pos hK0 hτ0)
  have hL2 : L ^ 2 = K * winSpanF2b a n := Real.sq_sqrt (mul_pos hK0 hτ0).le
  have hG : IsGaussianProcess (winProc κ h a n k) P := gaussian_diff κ hh (winTopF2b a n k) (winBaseF2b a n k)
  have hc : ∀ᵐ ω ∂P, Continuous fun p => winProc κ h a n k p ω := ae_of_all _ fun ω =>
    ((continuous_fld κ h ω).comp (continuous_winTopF2b a n k)).sub ((continuous_fld κ h ω).comp (continuous_winBaseF2b a n k))
  have hinc : ∀ p q, ∫ ω, (winProc κ h a n k p ω - winProc κ h a n k q ω) ^ 2 ∂P ≤ L ^ 2 * ‖cubeCoordF2b p - cubeCoordF2b q‖ := fun p q => by
    rw [hL2]
    exact (hK hh ha hn hτ1 k p q).1
  have hvar : ∀ p, Var[winProc κ h a n k p; P] ≤ L ^ 2 := fun p => by
    refine (variance_le_expectation_sq (hG.aemeasurable p).aestronglyMeasurable).trans ?_
    rw [hL2]
    exact (hK hh ha hn hτ1 k p p).2
  have ht := cube_sup_tail_F2b hG (fun p => integral_diff κ hh _ _) hc hL0.le hinc hvar hx
  have hconst : (20 * √5 * L * √((((d + 1 : ℕ) : ℝ) + 1) * 1)) ^ 2 / (2 * L ^ 2) = 1000 * ((d : ℝ) + 2) := by
    have h5 : √5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
    have hd2 : √((((d + 1 : ℕ) : ℝ) + 1) * 1) ^ 2 = (d : ℝ) + 2 := by
      rw [Real.sq_sqrt (by positivity)]
      push_cast
      ring
    rw [mul_pow, mul_pow, mul_pow, h5, hd2]
    field_simp
    ring
  rw [hconst, hL2] at ht
  exact ht

end AlmostSureLFPP.Osc
