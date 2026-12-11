import GMCTilings.Clock.Approx

/-!
# The gradient potential is Hölder, uniformly in the regularisation (block E)

For `μ` with the global decay `μ(B(z,r)) ≤ A r^{d-δ}`, `0 < δ < 1`:
`∫ ‖∇Γ^η(a - z) - ∇Γ^η(b - z)‖ μ(dz) ≤ K ‖a - b‖^{1-δ}`, uniformly in `η` (`exists_lintegral_gradient_sub_le`). Consequently the gradient potential of the
compactly mollified measure `(ν * ρ_ε) dx` is within `K ε^{1-δ}` of that of `μ` (`exists_norm_measureGradient_moll_sub_le`). This replaces T5's Kato estimate (6.E):
the compact mollifier `ρ_ε` is compared with PW's `ψ_η` in the Dynkin estimate of PW's (9.5a) rather than through the heat kernel.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory Filter Topology Set Metric InnerProductSpace
open scoped ENNReal NNReal

namespace GMCTilings

open BouRabeeGwynne ParameterizedWalk

variable {d : ℕ}

/-- The bound of the derivative of `∇Γ^η` off the pole, uniform in `η`. -/
theorem norm_fderiv_regularizedGradient_le (hd : 1 ≤ d) (η : ℝ) {ξ : Euc d} (hξ : ξ ≠ 0) :
    ‖(2 * 1 * newtonProfileDeriv d (1 * ‖ξ - 0‖ ^ 2 + η ^ 2)) • ContinuousLinearMap.id ℝ (Euc d) +
        ((2 * 1 : ℝ) • (newtonProfileDeriv2 d (1 * ‖ξ - 0‖ ^ 2 + η ^ 2) • ((2 * 1 : ℝ) • innerSL ℝ (ξ - 0)))).smulRight (ξ - 0)‖ ≤
      ((d : ℝ) + 1) / (unitSphereArea d * ‖ξ‖ ^ d) := by
  have hσ := unitSphereArea_pos hd
  have hξ0 : 0 < ‖ξ‖ := norm_pos_iff.2 hξ
  have h := norm_fderiv_quadGrad_le (d := d) 1 (η ^ 2) 0 ξ
  refine h.trans ?_
  simp only [one_mul, sub_zero, mul_one, one_pow]
  set s := ‖ξ‖ ^ 2 + η ^ 2 with hs
  have ha2 : 0 < ‖ξ‖ ^ 2 := by positivity
  have hle : ‖ξ‖ ^ 2 ≤ s := by rw [hs]; nlinarith [sq_nonneg η]
  have hs0 : 0 < s := ha2.trans_le hle
  have hdpos : (0 : ℝ) < d := by exact_mod_cast hd
  have hP : s ^ (-(d : ℝ) / 2) ≤ (‖ξ‖ ^ d)⁻¹ := by
    rw [← sq_rpow_neg_half (norm_nonneg ξ)]
    exact Real.rpow_le_rpow_of_nonpos ha2 hle (by linarith)
  have hP0 : 0 < s ^ (-(d : ℝ) / 2) := Real.rpow_pos_of_pos hs0 _
  rw [abs_of_neg (by linarith [newtonProfileDeriv_neg (d := d) hd hs0]), abs_of_pos (newtonProfileDeriv2_pos hd hs0)]
  unfold newtonProfileDeriv newtonProfileDeriv2
  rw [Real.rpow_sub hs0, Real.rpow_one]
  have hq : ‖ξ‖ ^ 2 / s ≤ 1 := (div_le_one hs0).2 hle
  have hq0 : 0 ≤ ‖ξ‖ ^ 2 / s := by positivity
  have e1 : -(2 * (-s ^ (-(d : ℝ) / 2) / (2 * unitSphereArea d))) = s ^ (-(d : ℝ) / 2) / unitSphereArea d := by
    field_simp
  have e2 : 4 * ((d : ℝ) * (s ^ (-(d : ℝ) / 2) / s) / (4 * unitSphereArea d)) * ‖ξ‖ ^ 2 =
      (d : ℝ) * (s ^ (-(d : ℝ) / 2) / unitSphereArea d) * (‖ξ‖ ^ 2 / s) := by
    field_simp
  rw [e1, e2]
  have hb : s ^ (-(d : ℝ) / 2) / unitSphereArea d ≤ (‖ξ‖ ^ d)⁻¹ / unitSphereArea d := by gcongr
  have hb0 : 0 ≤ s ^ (-(d : ℝ) / 2) / unitSphereArea d := by positivity
  have e3 : ((d : ℝ) + 1) / (unitSphereArea d * ‖ξ‖ ^ d) = ((d : ℝ) + 1) * ((‖ξ‖ ^ d)⁻¹ / unitSphereArea d) := by
    field_simp
  rw [e3]
  have h4 : (d : ℝ) * (s ^ (-(d : ℝ) / 2) / unitSphereArea d) * (‖ξ‖ ^ 2 / s) ≤ (d : ℝ) * (s ^ (-(d : ℝ) / 2) / unitSphereArea d) := by
    exact mul_le_of_le_one_right (by positivity) hq
  nlinarith

/-- **The Lipschitz bound of `∇Γ^η`, uniform in `η`**, for `‖b - a‖ ≤ ‖a‖/2`. -/
theorem norm_regularizedGradient_sub_lip (hd : 1 ≤ d) (η : ℝ) {a b : Euc d} (ha : a ≠ 0) (hab : ‖b - a‖ ≤ ‖a‖ / 2) :
    ‖regularizedGradient d η b - regularizedGradient d η a‖ ≤
      ((d : ℝ) + 1) * 2 ^ d / (unitSphereArea d * ‖a‖ ^ d) * ‖b - a‖ := by
  have hσ := unitSphereArea_pos hd
  have hapos : 0 < ‖a‖ := norm_pos_iff.2 ha
  have hball : ∀ ξ ∈ closedBall a (‖a‖ / 2), ‖a‖ / 2 ≤ ‖ξ‖ := by
    intro ξ hξ
    rw [mem_closedBall, dist_eq_norm] at hξ
    have := norm_sub_norm_le a (a - ξ)
    rw [sub_sub_cancel, norm_sub_rev] at this
    linarith
  have hne : ∀ ξ ∈ closedBall a (‖a‖ / 2), ξ ≠ 0 := by
    intro ξ hξ h0
    have := hball ξ hξ
    rw [h0, norm_zero] at this
    linarith
  let f' : Euc d → (Euc d →L[ℝ] Euc d) := fun ξ =>
    (2 * 1 * newtonProfileDeriv d (1 * ‖ξ - 0‖ ^ 2 + η ^ 2)) • ContinuousLinearMap.id ℝ (Euc d) +
      ((2 * 1 : ℝ) • (newtonProfileDeriv2 d (1 * ‖ξ - 0‖ ^ 2 + η ^ 2) • ((2 * 1 : ℝ) • innerSL ℝ (ξ - 0)))).smulRight (ξ - 0)
  have hderiv : ∀ ξ ∈ closedBall a (‖a‖ / 2), HasFDerivWithinAt (regularizedGradient d η) (f' ξ) (closedBall a (‖a‖ / 2)) ξ := by
    intro ξ hξ
    have hs : 0 < 1 * ‖ξ - 0‖ ^ 2 + η ^ 2 := by
      have : 0 < ‖ξ‖ := norm_pos_iff.2 (hne ξ hξ)
      simp only [one_mul, sub_zero]
      positivity
    exact (hasFDerivAt_quadGrad (d := d) 1 (η ^ 2) 0 hs).hasFDerivWithinAt
  refine Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le (s := closedBall a (‖a‖ / 2)) hderiv
    (fun ξ hξ => ?_) (convex_closedBall _ _) (mem_closedBall_self (by positivity))
    (by rw [mem_closedBall, dist_eq_norm]; exact hab)
  refine (norm_fderiv_regularizedGradient_le hd η (hne ξ hξ)).trans ?_
  have hξ0 := hne ξ hξ
  have h1 : (‖a‖ / 2) ^ d ≤ ‖ξ‖ ^ d := pow_le_pow_left₀ (by positivity) (hball ξ hξ) d
  rw [div_pow] at h1
  have hξp : 0 < ‖ξ‖ := norm_pos_iff.2 hξ0
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have : (2 : ℝ) ^ d * ‖ξ‖ ^ d ≥ ‖a‖ ^ d := by
    have h2 : (0 : ℝ) < 2 ^ d := by positivity
    rw [div_le_iff₀ h2] at h1
    linarith
  have hd1 : (0 : ℝ) ≤ (d : ℝ) + 1 := by positivity
  nlinarith [mul_le_mul_of_nonneg_left this (mul_nonneg hd1 hσ.le)]

theorem continuous_regularizedGradient_sub {η : ℝ} (hη : η ≠ 0) (a : Euc d) :
    Continuous fun z : Euc d => regularizedGradient d η (a - z) :=
  (continuous_regularizedGradient hη).comp (continuous_const.sub continuous_id)

/-- **The Hölder bound**, in integrated form and uniformly in `η`. -/
theorem exists_lintegral_gradient_sub_le (hd : 2 ≤ d) {μ : Measure (Euc d)} {A δ : ℝ} (hA : 0 ≤ A) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (h : GlobalDecay μ A ((d : ℝ) - δ)) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ η : ℝ, η ≠ 0 → ∀ a b : Euc d,
      ∫⁻ z, ENNReal.ofReal ‖regularizedGradient d η (a - z) - regularizedGradient d η (b - z)‖ ∂μ ≤
        ENNReal.ofReal (K * ‖a - b‖ ^ (1 - δ)) := by
  have hd1 : 1 ≤ d := by omega
  have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hσ := unitSphereArea_pos hd1
  set s : ℝ := (d : ℝ) - δ with hs
  have hs0 : 0 < s := by simp only [hs]; linarith
  have hexp1 : s - ((d : ℝ) - 1) = 1 - δ := by simp only [hs]; ring
  have hexp2 : s - (d : ℝ) = -δ := by simp only [hs]; ring
  set K₁ : ℝ := 2 ^ (((d : ℝ) - 1) + s) * A / (1 - (1 / 2 : ℝ) ^ (1 - δ)) with hK₁
  set K₂ : ℝ := 2 ^ s * A / (1 - (2 : ℝ) ^ (-δ)) with hK₂
  have hq1 : (1 / 2 : ℝ) ^ (1 - δ) < 1 := Real.rpow_lt_one (by norm_num) (by norm_num) (by linarith)
  have hq2 : (2 : ℝ) ^ (-δ) < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  have hK₁0 : 0 ≤ K₁ := div_nonneg (by positivity) (by linarith)
  have hK₂0 : 0 ≤ K₂ := div_nonneg (by positivity) (by linarith)
  have h2e : (0 : ℝ) < (2 : ℝ) ^ (1 - δ) := by positivity
  have h3e : (0 : ℝ) < (3 : ℝ) ^ (1 - δ) := by positivity
  have h2d : (0 : ℝ) < (2 : ℝ) ^ (-δ) := by positivity
  set K : ℝ := 1 / unitSphereArea d * (K₁ * 2 ^ (1 - δ) + K₁ * 3 ^ (1 - δ)) +
    ((d : ℝ) + 1) * 2 ^ d / unitSphereArea d * (K₂ * 2 ^ (-δ)) with hK
  have hK0 : 0 ≤ K := by positivity
  refine ⟨K, hK0, fun η hη a b => ?_⟩
  by_cases hab : a = b
  · subst hab
    simp
  have hdist : 0 < ‖a - b‖ := norm_pos_iff.2 (sub_ne_zero.2 hab)
  set r := ‖a - b‖ with hr
  set k : Euc d → ℝ≥0∞ := fun z => ENNReal.ofReal ‖regularizedGradient d η (a - z) - regularizedGradient d η (b - z)‖ with hk
  have hkm : Measurable k :=
    (((continuous_regularizedGradient_sub hη a).sub (continuous_regularizedGradient_sub hη b)).norm.measurable).ennreal_ofReal
  have hpow : ∀ (x : Euc d) (α : ℝ), Measurable fun z : Euc d => ENNReal.ofReal (‖x - z‖ ^ (-α)) := fun x α =>
    (((continuous_const.sub continuous_id).norm.measurable.pow_const _)).ennreal_ofReal
  have hinner : ∫⁻ z in ball a (2 * r), k z ∂μ ≤
      ENNReal.ofReal (1 / unitSphereArea d * (K₁ * 2 ^ (1 - δ) + K₁ * 3 ^ (1 - δ)) * r ^ (1 - δ)) := by
    have hna : ∀ᵐ z ∂μ.restrict (ball a (2 * r)), z ≠ a :=
      ae_restrict_of_ae (measure_eq_zero_iff_ae_notMem.mp (h.measure_singleton hs0 a))
    have hnb : ∀ᵐ z ∂μ.restrict (ball a (2 * r)), z ≠ b :=
      ae_restrict_of_ae (measure_eq_zero_iff_ae_notMem.mp (h.measure_singleton hs0 b))
    have hsub : ball a (2 * r) ⊆ ball b (3 * r) := by
      intro z hz
      rw [mem_ball] at hz ⊢
      have := dist_triangle z a b
      rw [dist_eq_norm a b] at this
      linarith
    have hc1 : ∫⁻ z in ball a (2 * r), ENNReal.ofReal (‖a - z‖ ^ (-((d : ℝ) - 1))) ∂μ ≤ ENNReal.ofReal (K₁ * (2 * r) ^ (1 - δ)) := by
      have := h.lintegral_ball_rpow_le hA hs0 (α := (d : ℝ) - 1) (by linarith) (by rw [hs]; linarith) (ε := 2 * r) (by positivity) a
      rwa [hexp1, show 2 ^ (((d : ℝ) - 1) + s) * A * (2 * r) ^ (1 - δ) / (1 - (1 / 2 : ℝ) ^ (1 - δ)) = K₁ * (2 * r) ^ (1 - δ) by
        simp only [hK₁]; ring] at this
    have hc2 : ∫⁻ z in ball a (2 * r), ENNReal.ofReal (‖b - z‖ ^ (-((d : ℝ) - 1))) ∂μ ≤ ENNReal.ofReal (K₁ * (3 * r) ^ (1 - δ)) := by
      refine (lintegral_mono_set hsub).trans ?_
      have := h.lintegral_ball_rpow_le hA hs0 (α := (d : ℝ) - 1) (by linarith) (by rw [hs]; linarith) (ε := 3 * r) (by positivity) b
      rwa [hexp1, show 2 ^ (((d : ℝ) - 1) + s) * A * (3 * r) ^ (1 - δ) / (1 - (1 / 2 : ℝ) ^ (1 - δ)) = K₁ * (3 * r) ^ (1 - δ) by
        simp only [hK₁]; ring] at this
    calc ∫⁻ z in ball a (2 * r), k z ∂μ
        ≤ ∫⁻ z in ball a (2 * r), ENNReal.ofReal (1 / unitSphereArea d) * (ENNReal.ofReal (‖a - z‖ ^ (-((d : ℝ) - 1))) +
            ENNReal.ofReal (‖b - z‖ ^ (-((d : ℝ) - 1)))) ∂μ := by
          refine lintegral_mono_ae ?_
          filter_upwards [hna, hnb] with z hza hzb
          rw [← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_mul (by positivity)]
          refine ENNReal.ofReal_le_ofReal ?_
          have h1 := norm_regularizedGradient_le hd1 η (a - z)
          have h2 := norm_regularizedGradient_le hd1 η (b - z)
          rw [norm_fundamentalGradient_rpow hd1 (sub_ne_zero.2 (Ne.symm hza))] at h1
          rw [norm_fundamentalGradient_rpow hd1 (sub_ne_zero.2 (Ne.symm hzb))] at h2
          refine (norm_sub_le _ _).trans ?_
          calc _ ≤ _ := add_le_add h1 h2
            _ = _ := by ring
      _ = ENNReal.ofReal (1 / unitSphereArea d) * (∫⁻ z in ball a (2 * r), ENNReal.ofReal (‖a - z‖ ^ (-((d : ℝ) - 1))) ∂μ +
            ∫⁻ z in ball a (2 * r), ENNReal.ofReal (‖b - z‖ ^ (-((d : ℝ) - 1))) ∂μ) := by
          have hm : Measurable fun z : Euc d => ENNReal.ofReal (‖a - z‖ ^ (-((d : ℝ) - 1))) + ENNReal.ofReal (‖b - z‖ ^ (-((d : ℝ) - 1))) :=
            (hpow a _).add (hpow b _)
          rw [lintegral_const_mul _ hm, lintegral_add_left (hpow a _)]
      _ ≤ ENNReal.ofReal (1 / unitSphereArea d) * (ENNReal.ofReal (K₁ * (2 * r) ^ (1 - δ)) + ENNReal.ofReal (K₁ * (3 * r) ^ (1 - δ))) := by
          gcongr
      _ = _ := by
          rw [← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_mul (by positivity)]
          congr 1
          rw [Real.mul_rpow (by norm_num) hdist.le, Real.mul_rpow (by norm_num) hdist.le]
          ring
  have houter : ∫⁻ z in (ball a (2 * r))ᶜ, k z ∂μ ≤
      ENNReal.ofReal (((d : ℝ) + 1) * 2 ^ d / unitSphereArea d * (K₂ * 2 ^ (-δ)) * r ^ (1 - δ)) := by
    have hc : ∫⁻ z in (ball a (2 * r))ᶜ, ENNReal.ofReal (‖a - z‖ ^ (-(d : ℝ))) ∂μ ≤ ENNReal.ofReal (K₂ * (2 * r) ^ (-δ)) := by
      have := h.lintegral_compl_ball_rpow_le hA (α := (d : ℝ)) (by linarith) (by rw [hs]; linarith) (ε := 2 * r) (by positivity) a
      rwa [hexp2, show 2 ^ s * A * (2 * r) ^ (-δ) / (1 - (2 : ℝ) ^ (-δ)) = K₂ * (2 * r) ^ (-δ) by simp only [hK₂]; ring] at this
    calc ∫⁻ z in (ball a (2 * r))ᶜ, k z ∂μ
        ≤ ∫⁻ z in (ball a (2 * r))ᶜ, ENNReal.ofReal (((d : ℝ) + 1) * 2 ^ d / unitSphereArea d * r) *
            ENNReal.ofReal (‖a - z‖ ^ (-(d : ℝ))) ∂μ := by
          refine lintegral_mono_ae ?_
          filter_upwards [ae_restrict_mem measurableSet_ball.compl] with z hz
          rw [← ENNReal.ofReal_mul (by positivity)]
          refine ENNReal.ofReal_le_ofReal ?_
          have hz2 : 2 * r ≤ ‖a - z‖ := by
            rw [mem_compl_iff, mem_ball, not_lt, dist_comm, dist_eq_norm] at hz
            exact hz
          have hne : a - z ≠ 0 := by
            intro h0
            rw [h0, norm_zero] at hz2
            linarith
          have hb2 : ‖(b - z) - (a - z)‖ ≤ ‖a - z‖ / 2 := by
            rw [show (b - z) - (a - z) = b - a by abel, norm_sub_rev]
            linarith
          have hl := norm_regularizedGradient_sub_lip hd1 η hne hb2
          rw [show (b - z) - (a - z) = b - a by abel, norm_sub_rev b a, norm_sub_rev (regularizedGradient d η (b - z))] at hl
          refine hl.trans (le_of_eq ?_)
          have hv : 0 < ‖a - z‖ := norm_pos_iff.2 hne
          rw [Real.rpow_neg hv.le, Real.rpow_natCast]
          field_simp
          rfl
      _ = ENNReal.ofReal (((d : ℝ) + 1) * 2 ^ d / unitSphereArea d * r) *
            ∫⁻ z in (ball a (2 * r))ᶜ, ENNReal.ofReal (‖a - z‖ ^ (-(d : ℝ))) ∂μ := lintegral_const_mul _ (hpow a _)
      _ ≤ ENNReal.ofReal (((d : ℝ) + 1) * 2 ^ d / unitSphereArea d * r) * ENNReal.ofReal (K₂ * (2 * r) ^ (-δ)) := by gcongr
      _ = _ := by
          rw [← ENNReal.ofReal_mul (by positivity)]
          congr 1
          rw [Real.mul_rpow (by norm_num) hdist.le, Real.rpow_sub hdist, Real.rpow_one, Real.rpow_neg hdist.le]
          field_simp
  rw [← lintegral_add_compl k measurableSet_ball (μ := μ)]
  refine (add_le_add hinner houter).trans (le_of_eq ?_)
  rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
  congr 1
  simp only [hK]
  ring

end GMCTilings
