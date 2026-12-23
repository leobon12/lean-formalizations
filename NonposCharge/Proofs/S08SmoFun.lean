import NonposCharge.Proofs.S13ResConv

/-!
# The function `Ψ_t - ψ_t` for Lemma 13.5 (`lem:smoothing`)

`rem Ψ θ t = (1 - ϑ₀(2^{t/2} ·)) Ψ_t`. With `q = 2^t`, `s = 2^{t/2}`: the function and its derivative are at most `C q^{d+1} w`, and
`∫ |rem| (1+|z|)^{1/4} ≤ C (s/2)^{-1/4}`.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology Set
open PositiveQMetric HigherDimLQGMetric

namespace NonposCharge.Proofs.S08Smo

open S13Res

variable {d : ℕ} [NeZero d] {K : NoiseKernel d} (Ψ : ResidKernel K)

/-- `Ψ_t - ψ_t`. -/
def rem (θ : Test d) (t : ℝ) (z : Space d) : ℝ := (1 - θ ((2 : ℝ) ^ (t / 2) • z)) * Ψ.dil t z

omit [NeZero d] in
theorem cut_add_rem (θ : Test d) (t : ℝ) (z : Space d) : Ψ.cut θ t z + rem Ψ θ t z = Ψ.dil t z := by
  change θ ((2 : ℝ) ^ (t / 2) • z) * Ψ.dil t z + _ = _
  rw [rem]; ring

omit [NeZero d] in
theorem dil_eq (t : ℝ) (z : Space d) : Ψ.dil t z = ((2 : ℝ) ^ t) ^ d * Ψ.toFun ((2 : ℝ) ^ t • z) := by
  rw [ResidKernel.dil, Real.rpow_mul (by norm_num), Real.rpow_natCast]

omit [NeZero d] in
theorem continuous_rem (θ : Test d) (t : ℝ) : Continuous (rem Ψ θ t) :=
  (continuous_const.sub (θ.continuous.comp (continuous_const_smul _))).mul (Ψ.contDiff_dil t).continuous

omit [NeZero d] in
theorem decay_scale {q : ℝ} (hq : 1 ≤ q) (z : Space d) : (1 + ‖q • z‖) ^ (-((d : ℝ) + 1)) ≤ wt z := by
  have h0 := norm_nonneg z
  refine (Real.rpow_le_rpow_of_nonpos (by positivity) (?_ : 1 + ‖z‖ ≤ 1 + ‖q • z‖) (by have : (0 : ℝ) ≤ d := Nat.cast_nonneg d; linarith)).trans ?_
  · rw [norm_smul, Real.norm_of_nonneg (by linarith)]; nlinarith
  · exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)

omit [NeZero d] in
theorem exists_bounds : ∃ C : ℝ, 0 ≤ C ∧ (∀ w, |Ψ.toFun w| ≤ C * (1 + ‖w‖) ^ (-((d : ℝ) + 1))) ∧
    ∀ w, ‖fderiv ℝ Ψ.toFun w‖ ≤ C * (1 + ‖w‖) ^ (-((d : ℝ) + 1)) := by
  obtain ⟨C, hC⟩ := Ψ.decay 0
  obtain ⟨D, hD⟩ := Ψ.decay 1
  have hC0 : 0 ≤ C := by simpa using (norm_nonneg _).trans (hC 0)
  have hp : ∀ w : Space d, 0 ≤ (1 + ‖w‖) ^ (-((d : ℝ) + 1)) := fun w => by positivity
  refine ⟨max C D, hC0.trans (le_max_left _ _), fun w => ?_, fun w => ?_⟩
  · have := hC w
    rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs] at this
    exact this.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (hp w))
  · rw [← norm_iteratedFDeriv_one]
    exact (hD w).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (hp w))

section

variable {θ : Test d} (hθ : IsCutoff θ)
include hθ

omit [NeZero d]

theorem abs_one_sub_le (w : Space d) : |1 - θ w| ≤ 1 := by
  have := hθ.mem_Icc w
  rw [abs_of_nonneg (by linarith [this.2])]; linarith [this.1]

theorem exists_rem_adm : ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ, 0 ≤ t → ∀ z, |rem Ψ θ t z| ≤ C * ((2 : ℝ) ^ t) ^ (d + 1) * wt z := by
  obtain ⟨C, hC0, hC, -⟩ := exists_bounds Ψ
  refine ⟨C, hC0, fun t ht z => ?_⟩
  have hq : 1 ≤ (2 : ℝ) ^ t := Real.one_le_rpow one_le_two ht
  rw [rem, dil_eq, abs_mul, abs_mul, abs_of_nonneg (by positivity : 0 ≤ ((2 : ℝ) ^ t) ^ d)]
  have hw := (wt_pos z).le
  calc |1 - θ ((2 : ℝ) ^ (t / 2) • z)| * (((2 : ℝ) ^ t) ^ d * |Ψ.toFun ((2 : ℝ) ^ t • z)|)
      ≤ 1 * (((2 : ℝ) ^ t) ^ (d + 1) * (C * wt z)) := by
        refine mul_le_mul (abs_one_sub_le hθ _) (mul_le_mul (pow_le_pow_right₀ hq (Nat.le_succ d)) ?_ (abs_nonneg _) (by positivity))
          (by positivity) zero_le_one
        exact (hC _).trans (mul_le_mul_of_nonneg_left (decay_scale hq z) hC0)
    _ = _ := by ring

theorem exists_rem_fderiv : ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ, 0 ≤ t → Differentiable ℝ (rem Ψ θ t) ∧
    ∀ z, ‖fderiv ℝ (rem Ψ θ t) z‖ ≤ C * ((2 : ℝ) ^ t) ^ (d + 1) * wt z := by
  obtain ⟨C, hC0, hC, hD⟩ := exists_bounds Ψ
  have hd : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fderiv ℝ θ) := (contDiff_infty_iff_fderiv.1 θ.contDiff).2
  obtain ⟨M, hM⟩ := (θ.hasCompactSupport.fderiv (𝕜 := ℝ)).exists_bound_of_continuous hd.continuous
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  refine ⟨C + C * M, by positivity, fun t ht => ?_⟩
  set q := (2 : ℝ) ^ t with hqd
  set s := (2 : ℝ) ^ (t / 2) with hsd
  have hq : 1 ≤ q := Real.one_le_rpow one_le_two ht
  have hs0 : 0 ≤ s := by positivity
  have hsq : s ≤ q := Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith)
  have hder : ∀ z, HasFDerivAt (rem Ψ θ t) ((1 - θ (s • z)) • (q ^ d • (q • fderiv ℝ Ψ.toFun (q • z))) +
      (q ^ d * Ψ.toFun (q • z)) • (-(s • fderiv ℝ θ (s • z)))) z := by
    intro z
    have h1 : ∀ (f : Space d → ℝ) (r : ℝ), Differentiable ℝ f → HasFDerivAt (fun z => f (r • z)) (r • fderiv ℝ f (r • z)) z := by
      intro f r hf
      have h := (hf (r • z)).hasFDerivAt.comp z ((hasFDerivAt_id z).const_smul r)
      refine h.congr_fderiv ?_
      ext v; simp
    have h2 := ((h1 _ s (θ.contDiff.differentiable (by simp))).const_sub 1).mul
      ((h1 _ q (Ψ.smooth.differentiable (by simp))).const_mul (q ^ d))
    have e : rem Ψ θ t = (fun z => 1 - θ (s • z)) * fun z => q ^ d * Ψ.toFun (q • z) := by
      funext z; simp only [rem, dil_eq, Pi.mul_apply]; rfl
    rw [e]
    exact h2
  refine ⟨fun z => (hder z).differentiableAt, fun z => ?_⟩
  rw [(hder z).fderiv]
  have hw := (wt_pos z).le
  have hdz := decay_scale hq z
  have h3 : ‖(1 - θ (s • z)) • (q ^ d • (q • fderiv ℝ Ψ.toFun (q • z)))‖ ≤ q ^ (d + 1) * (C * wt z) := by
    rw [norm_smul, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_of_nonneg (by positivity : 0 ≤ q ^ d), Real.norm_of_nonneg (by positivity : 0 ≤ q),
      ← mul_assoc (q ^ d), ← pow_succ]
    refine (mul_le_of_le_one_left (by positivity) (abs_one_sub_le hθ _)).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    exact (hD _).trans (mul_le_mul_of_nonneg_left hdz hC0)
  have h4 : ‖(q ^ d * Ψ.toFun (q • z)) • (-(s • fderiv ℝ θ (s • z)))‖ ≤ q ^ (d + 1) * (C * M * wt z) := by
    rw [norm_smul, norm_neg, norm_smul, norm_mul, Real.norm_of_nonneg (by positivity : 0 ≤ q ^ d), Real.norm_of_nonneg hs0, Real.norm_eq_abs]
    calc q ^ d * |Ψ.toFun (q • z)| * (s * ‖fderiv ℝ θ (s • z)‖) ≤ q ^ d * (C * wt z) * (q * M) := by
          refine mul_le_mul (mul_le_mul_of_nonneg_left ((hC _).trans (mul_le_mul_of_nonneg_left hdz hC0)) (by positivity))
            (mul_le_mul hsq (hM _) (norm_nonneg _) (by positivity)) (by positivity) (by positivity)
      _ = _ := by ring
  refine (norm_add_le _ _).trans ((add_le_add h3 h4).trans_eq (by ring))

theorem rem_weight_le {C : ℝ} (hC0 : 0 ≤ C) (hC : ∀ w, |Ψ.toFun w| ≤ C * (1 + ‖w‖) ^ (-((d : ℝ) + 1))) {t : ℝ} (ht : 0 ≤ t) (z : Space d) :
    |rem Ψ θ t z| * (1 + ‖z‖) ^ (1 / 4 : ℝ) ≤
      C * ((2 : ℝ) ^ (t / 2) / 2) ^ (-(1 / 4) : ℝ) * (((2 : ℝ) ^ t) ^ d * wt ((2 : ℝ) ^ t • z)) := by
  have hq : 1 ≤ (2 : ℝ) ^ t := Real.one_le_rpow one_le_two ht
  have hs : 0 < (2 : ℝ) ^ (t / 2) := by positivity
  have hsq : (2 : ℝ) ^ t = (2 : ℝ) ^ (t / 2) * (2 : ℝ) ^ (t / 2) := by rw [← Real.rpow_add (by norm_num)]; congr 1; ring
  have hw := (wt_pos ((2 : ℝ) ^ t • z)).le
  by_cases hz : ‖(2 : ℝ) ^ (t / 2) • z‖ ≤ 1 / 2
  · rw [rem, hθ.one _ hz, sub_self, zero_mul, abs_zero, zero_mul]; positivity
  have h1 : (2 : ℝ) ^ (t / 2) / 2 ≤ 1 + ‖(2 : ℝ) ^ t • z‖ := by
    have h2 : ‖(2 : ℝ) ^ t • z‖ = (2 : ℝ) ^ (t / 2) * ‖(2 : ℝ) ^ (t / 2) • z‖ := by
      rw [norm_smul, norm_smul, Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg hs.le, hsq, mul_assoc]
    rw [h2]; nlinarith [not_le.1 hz]
  have h3 : (1 + ‖z‖) ^ (1 / 4 : ℝ) ≤ (1 + ‖(2 : ℝ) ^ t • z‖) ^ (1 / 4 : ℝ) := by
    refine Real.rpow_le_rpow (by positivity) ?_ (by norm_num)
    rw [norm_smul, Real.norm_of_nonneg (by positivity)]; nlinarith [norm_nonneg z]
  have h4 : (1 + ‖(2 : ℝ) ^ t • z‖) ^ (-((d : ℝ) + 1)) * (1 + ‖(2 : ℝ) ^ t • z‖) ^ (1 / 4 : ℝ) =
      wt ((2 : ℝ) ^ t • z) * (1 + ‖(2 : ℝ) ^ t • z‖) ^ (-(1 / 4) : ℝ) := by
    rw [wt, ← Real.rpow_add (by positivity), ← Real.rpow_add (by positivity)]; congr 1; ring
  have h5 : (1 + ‖(2 : ℝ) ^ t • z‖) ^ (-(1 / 4) : ℝ) ≤ ((2 : ℝ) ^ (t / 2) / 2) ^ (-(1 / 4) : ℝ) :=
    Real.rpow_le_rpow_of_nonpos (by positivity) h1 (by norm_num)
  have h6 : |rem Ψ θ t z| ≤ ((2 : ℝ) ^ t) ^ d * (C * (1 + ‖(2 : ℝ) ^ t • z‖) ^ (-((d : ℝ) + 1))) := by
    rw [rem, dil_eq, abs_mul, abs_mul, abs_of_nonneg (by positivity : 0 ≤ ((2 : ℝ) ^ t) ^ d)]
    exact (mul_le_of_le_one_left (by positivity) (abs_one_sub_le hθ _)).trans (mul_le_mul_of_nonneg_left (hC _) (by positivity))
  calc _ ≤ ((2 : ℝ) ^ t) ^ d * (C * (1 + ‖(2 : ℝ) ^ t • z‖) ^ (-((d : ℝ) + 1))) * (1 + ‖(2 : ℝ) ^ t • z‖) ^ (1 / 4 : ℝ) :=
        mul_le_mul h6 h3 (by positivity) (by positivity)
    _ = ((2 : ℝ) ^ t) ^ d * C * (wt ((2 : ℝ) ^ t • z) * (1 + ‖(2 : ℝ) ^ t • z‖) ^ (-(1 / 4) : ℝ)) := by rw [← h4]; ring
    _ ≤ ((2 : ℝ) ^ t) ^ d * C * (wt ((2 : ℝ) ^ t • z) * ((2 : ℝ) ^ (t / 2) / 2) ^ (-(1 / 4) : ℝ)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h5 hw) (by positivity)
    _ = _ := by ring

theorem exists_rem_integral : ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ, 0 ≤ t → Integrable (fun z => |rem Ψ θ t z| * (1 + ‖z‖) ^ (1 / 4 : ℝ)) ∧
    ∫ z, |rem Ψ θ t z| * (1 + ‖z‖) ^ (1 / 4 : ℝ) ≤ C * ((2 : ℝ) ^ (t / 2) / 2) ^ (-(1 / 4) : ℝ) := by
  obtain ⟨C, hC0, hC, -⟩ := exists_bounds Ψ
  have hI0 : 0 ≤ ∫ z : Space d, wt z := integral_nonneg fun z => (wt_pos z).le
  refine ⟨C * ∫ z : Space d, wt z, by positivity, fun t ht => ?_⟩
  have hq : 0 < (2 : ℝ) ^ t := by positivity
  have h1 : Integrable fun z : Space d => C * ((2 : ℝ) ^ (t / 2) / 2) ^ (-(1 / 4) : ℝ) * (((2 : ℝ) ^ t) ^ d * wt ((2 : ℝ) ^ t • z)) :=
    ((integrable_wt.comp_smul hq.ne').const_mul _).const_mul _
  have h2 : Integrable (fun z => |rem Ψ θ t z| * (1 + ‖z‖) ^ (1 / 4 : ℝ)) := by
    refine h1.mono' ?_ (Eventually.of_forall fun z => ?_)
    · exact ((continuous_rem Ψ θ t).abs.mul ((continuous_const.add continuous_norm).rpow_const fun z => Or.inr (by norm_num))).aestronglyMeasurable
    · rw [Real.norm_of_nonneg (by positivity)]; exact rem_weight_le Ψ hθ hC0 hC ht z
  refine ⟨h2, (integral_mono h2 h1 fun z => rem_weight_le Ψ hθ hC0 hC ht z).trans (le_of_eq ?_)⟩
  rw [integral_const_mul, integral_const_mul, Measure.integral_comp_smul_of_nonneg volume (wt : Space d → ℝ) _ (hR := hq.le),
    finrank_euclideanSpace, Fintype.card_fin, smul_eq_mul, mul_inv_cancel_left₀ (by positivity)]
  ring

end

omit [NeZero d] in
/-- The weighted integral of a translate. -/
theorem integral_shift_le {f : Space d → ℝ} (hf : Continuous f) (hi : Integrable fun z => |f z| * (1 + ‖z‖) ^ (1 / 4 : ℝ)) {N R : ℝ}
    (hN : ∫ z, |f z| * (1 + ‖z‖) ^ (1 / 4 : ℝ) ≤ N) {x : Space d} (hx : ‖x‖ ≤ R) :
    Integrable (fun z => |f (x - z)| * (1 + ‖z‖) ^ (1 / 4 : ℝ)) ∧
      ∫ z, |f (x - z)| * (1 + ‖z‖) ^ (1 / 4 : ℝ) ≤ (1 + R) ^ (1 / 4 : ℝ) * N := by
  have hR : 0 ≤ R := (norm_nonneg x).trans hx
  have h1 : Integrable fun z => (1 + R) ^ (1 / 4 : ℝ) * (|f (x - z)| * (1 + ‖x - z‖) ^ (1 / 4 : ℝ)) := (hi.comp_sub_left x).const_mul _
  have h2 : ∀ z, |f (x - z)| * (1 + ‖z‖) ^ (1 / 4 : ℝ) ≤ (1 + R) ^ (1 / 4 : ℝ) * (|f (x - z)| * (1 + ‖x - z‖) ^ (1 / 4 : ℝ)) := by
    intro z
    have h3 : 1 + ‖z‖ ≤ (1 + R) * (1 + ‖x - z‖) := by
      have := norm_sub_norm_le z x
      rw [norm_sub_rev] at this
      nlinarith [norm_nonneg (x - z)]
    have h4 := Real.rpow_le_rpow (by positivity) h3 (by norm_num : (0 : ℝ) ≤ 1 / 4)
    rw [Real.mul_rpow (by positivity) (by positivity)] at h4
    exact (mul_le_mul_of_nonneg_left h4 (abs_nonneg _)).trans_eq (by ring)
  have h5 : Integrable (fun z => |f (x - z)| * (1 + ‖z‖) ^ (1 / 4 : ℝ)) := by
    refine h1.mono' ?_ (Eventually.of_forall fun z => ?_)
    · exact ((hf.comp (continuous_const.sub continuous_id)).abs.mul
        ((continuous_const.add continuous_norm).rpow_const fun z => Or.inr (by norm_num))).aestronglyMeasurable
    · rw [Real.norm_of_nonneg (by positivity)]; exact h2 z
  refine ⟨h5, (integral_mono h5 h1 h2).trans ?_⟩
  rw [integral_const_mul, integral_sub_left_eq_self (fun z => |f z| * (1 + ‖z‖) ^ (1 / 4 : ℝ)) volume x]
  exact mul_le_mul_of_nonneg_left hN (by positivity)

end NonposCharge.Proofs.S08Smo
