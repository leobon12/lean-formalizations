import ParameterizedWalk.Brownian.BallGreenFunction
import ParameterizedWalk.Brownian.DecayIntegrals
import ParameterizedWalk.Analysis.LaplacianProduct

/-!
# Mollified densities and potentials of a measure

Blueprint W5, Proposition 9.7(a), Proposition 9.9.B (Cauchy property). For a finite measure `μ` with bounded support we use
the explicit regularisation of WP5: `μ^ε = ψ_ε * μ` (`measureDensity`), `w^ε = Γ^ε * μ` (`measurePotential`), so that
`w^ε ∈ C²` and `-Δw^ε = μ^ε`. (The blueprint uses compact mollifiers `ρ_ε`; the limit functional is the same by the uniqueness
theorem, and `ψ_ε`, `Γ^ε` are explicit, so no regularity of `w = Γ * μ` is needed.)

* `hasFDerivAt_integral_kernel`, `contDiff_integral_kernel`, `laplacian_integral_kernel`: differentiating `∫ k(x - z) μ(dz)`;
* `contDiff_measurePotential`, `gradient_measurePotential`, `laplacian_measurePotential`;
* `norm_regularizedGradient_sub_le_one`, `norm_regularizedGradient_sub_le_two`: the kernel bounds;
* `norm_measureGradient_sub_le`: **`‖∇w^ε - ∇w^{ε'}‖_∞ ≤ K ε^{1-δ}`**, for `0 < ε' ≤ ε` and `(9.1)`.
-/

open MeasureTheory ProbabilityTheory Filter Set InnerProductSpace Laplacian Metric
open scoped ENNReal NNReal Topology RealInnerProductSpace

namespace ParameterizedWalk

open BouRabeeGwynne

variable {d : ℕ}

/-! ### Differentiating under `μ` -/

section Kernel

universe u

variable {μ : Measure (Euc d)} {ρ : ℝ}

/-- Bounded support: `‖x - z‖ ≤ ‖x₀‖ + 1 + ρ` for `x` near `x₀` and `μ`-a.e. `z`. -/
lemma ae_norm_sub_le (hρ : μ (closedBall 0 ρ)ᶜ = 0) (x₀ : Euc d) :
    ∀ᵐ z ∂μ, ∀ x ∈ ball x₀ 1, x - z ∈ closedBall (0 : Euc d) (‖x₀‖ + 1 + ρ) := by
  have hz : ∀ᵐ z ∂μ, z ∈ closedBall (0 : Euc d) ρ := by
    rw [ae_iff]
    exact hρ
  filter_upwards [hz] with z hz x hx
  rw [mem_closedBall_zero_iff] at hz ⊢
  rw [mem_ball, dist_eq_norm] at hx
  have h1 := norm_sub_le x z
  have h2 : ‖x‖ ≤ ‖x₀‖ + ‖x - x₀‖ := by
    have := norm_add_le x₀ (x - x₀)
    simpa using this
  linarith

variable [IsFiniteMeasure μ]

/-- `x ↦ ∫ k(x - z) μ(dz)` is differentiable under the integral. -/
theorem hasFDerivAt_integral_kernel {F : Type u} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    (hρ : μ (closedBall 0 ρ)ᶜ = 0) {k : Euc d → F} (hk : ContDiff ℝ 1 k) (x₀ : Euc d) :
    HasFDerivAt (fun x => ∫ z, k (x - z) ∂μ) (∫ z, fderiv ℝ k (x₀ - z) ∂μ) x₀ := by
  have hkc : Continuous k := hk.continuous
  have hk' : Continuous (fderiv ℝ k) := hk.continuous_fderiv one_ne_zero
  obtain ⟨C₁, hC₁⟩ := (isCompact_closedBall (0 : Euc d) (‖x₀‖ + 1 + ρ)).exists_bound_of_continuousOn
    hkc.continuousOn
  obtain ⟨C₂, hC₂⟩ := (isCompact_closedBall (0 : Euc d) (‖x₀‖ + 1 + ρ)).exists_bound_of_continuousOn
    hk'.continuousOn
  have hae := ae_norm_sub_le hρ x₀
  have hmeas : ∀ x, AEStronglyMeasurable (fun z => k (x - z)) μ := fun x =>
    (hkc.comp (continuous_const.sub continuous_id)).aestronglyMeasurable
  have hint : Integrable (fun z => k (x₀ - z)) μ := by
    refine Integrable.of_bound (C := C₁) (hmeas x₀) ?_
    filter_upwards [hae] with z hz
    exact hC₁ _ (hz x₀ (mem_ball_self one_pos))
  exact hasFDerivAt_integral_of_dominated_of_fderiv_le (𝕜 := ℝ) (μ := μ)
    (F := fun x z => k (x - z)) (F' := fun x z => fderiv ℝ k (x - z)) (bound := fun _ => C₂)
    (x₀ := x₀) (s := ball x₀ 1) (ball_mem_nhds x₀ one_pos)
    (Eventually.of_forall hmeas) hint
    ((hk'.comp (continuous_const.sub continuous_id)).aestronglyMeasurable)
    (by
      filter_upwards [hae] with z hz x hx
      exact hC₂ _ (hz x hx))
    (integrable_const _)
    (Eventually.of_forall fun z x _ => by
      have h1 : HasFDerivAt k (fderiv ℝ k (x - z)) (x - z) :=
        (hk.differentiable one_ne_zero (x - z)).hasFDerivAt
      have h2 : HasFDerivAt (fun x : Euc d => x - z) (ContinuousLinearMap.id ℝ (Euc d)) x :=
        (hasFDerivAt_id x).sub_const z
      have h3 := h1.comp x h2
      simpa [Function.comp_def] using h3)

/-- The convolution of `k ∈ C^n` with a finite measure with bounded support is `C^n`. -/
theorem contDiff_integral_kernel (hρ : μ (closedBall 0 ρ)ᶜ = 0) (n : ℕ) :
    ∀ {F : Type u} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] {k : Euc d → F},
      ContDiff ℝ n k → ContDiff ℝ n fun x => ∫ z, k (x - z) ∂μ := by
  induction n with
  | zero =>
    intro F _ _ _ k hk
    simp only [Nat.cast_zero, contDiff_zero] at hk ⊢
    rw [continuous_iff_continuousAt]
    intro x₀
    obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : Euc d) (‖x₀‖ + 1 + ρ)).exists_bound_of_continuousOn
      hk.continuousOn
    have hae := ae_norm_sub_le hρ x₀
    refine continuousAt_of_dominated (bound := fun _ => C) ?_ ?_ (integrable_const _) ?_
    · exact Eventually.of_forall fun x =>
        (hk.comp (continuous_const.sub continuous_id)).aestronglyMeasurable
    · filter_upwards [ball_mem_nhds x₀ one_pos] with x hx
      filter_upwards [hae] with z hz
      exact hC _ (hz x hx)
    · exact Eventually.of_forall fun z => (hk.comp (continuous_id.sub continuous_const)).continuousAt
  | succ n ih =>
    intro F _ _ _ k hk
    have hcast : ((n + 1 : ℕ) : WithTop ℕ∞) = (n : WithTop ℕ∞) + 1 := by norm_cast
    rw [hcast] at hk ⊢
    have h1 : ContDiff ℝ 1 k := hk.of_le le_add_self
    rw [contDiff_succ_iff_hasFDerivAt]
    refine ⟨fun x => ∫ z, fderiv ℝ k (x - z) ∂μ, ?_, fun x => hasFDerivAt_integral_kernel hρ h1 x⟩
    exact ih ((contDiff_succ_iff_fderiv.1 hk).2.2)

/-- `Δ ∫ k(x - z) μ(dz) = ∫ Δk(x - z) μ(dz)`. -/
theorem laplacian_integral_kernel (hρ : μ (closedBall 0 ρ)ᶜ = 0) {k : Euc d → ℝ} (hk : ContDiff ℝ 2 k)
    (x : Euc d) : Δ (fun x => ∫ z, k (x - z) ∂μ) x = ∫ z, Δ k (x - z) ∂μ := by
  have hw : ContDiff ℝ 2 fun x => ∫ z, k (x - z) ∂μ := by
    exact_mod_cast contDiff_integral_kernel hρ 2 (k := k) (by exact_mod_cast hk)
  rw [laplacian_eq_sum_coordinate_second isOpen_univ hw.contDiffOn (mem_univ x)]
  have h1 : ContDiff ℝ 1 k := hk.of_le (by norm_num)
  have hder : ∀ e : Euc d, ContDiff ℝ 1 fun v => fderiv ℝ k v e := fun e =>
    (contDiff_succ_iff_fderiv.1 (show ContDiff ℝ (1 + 1) k by exact_mod_cast hk)).2.2.clm_apply
      contDiff_const
  have hkc' : Continuous (fderiv ℝ k) := hk.continuous_fderiv (by norm_num)
  have hint : ∀ (x : Euc d), Integrable (fun z => fderiv ℝ k (x - z)) μ := by
    intro x₀
    obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : Euc d) (‖x₀‖ + 1 + ρ)).exists_bound_of_continuousOn
      hkc'.continuousOn
    refine Integrable.of_bound (C := C) (hkc'.comp (continuous_const.sub continuous_id)).aestronglyMeasurable ?_
    filter_upwards [ae_norm_sub_le hρ x₀] with z hz
    exact hC _ (hz x₀ (mem_ball_self one_pos))
  have hfirst : ∀ e : Euc d, (fun w => fderiv ℝ (fun x => ∫ z, k (x - z) ∂μ) w e) =
      fun w => ∫ z, fderiv ℝ k (w - z) e ∂μ := by
    intro e
    funext w
    rw [(hasFDerivAt_integral_kernel hρ h1 w).fderiv, ContinuousLinearMap.integral_apply (hint w)]
  have hsecond : ∀ e : Euc d, fderiv ℝ (fun w => fderiv ℝ (fun x => ∫ z, k (x - z) ∂μ) w e) x e =
      ∫ z, fderiv ℝ (fun v => fderiv ℝ k v e) (x - z) e ∂μ := by
    intro e
    rw [hfirst e, (hasFDerivAt_integral_kernel hρ (hder e) x).fderiv]
    refine ContinuousLinearMap.integral_apply ?_ e
    have hc2 : Continuous (fderiv ℝ fun v => fderiv ℝ k v e) := (hder e).continuous_fderiv one_ne_zero
    obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : Euc d) (‖x‖ + 1 + ρ)).exists_bound_of_continuousOn
      hc2.continuousOn
    refine Integrable.of_bound (C := C) (hc2.comp (continuous_const.sub continuous_id)).aestronglyMeasurable ?_
    filter_upwards [ae_norm_sub_le hρ x] with z hz
    exact hC _ (hz x (mem_ball_self one_pos))
  simp only [hsecond]
  rw [← integral_finsetSum]
  · refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    simp only
    rw [laplacian_eq_sum_coordinate_second isOpen_univ hk.contDiffOn (mem_univ (x - z))]
  · intro i _
    have hc2 := (hder (EuclideanSpace.basisFun (Fin d) ℝ i)).continuous_fderiv one_ne_zero
    have hc3 : Continuous fun v => fderiv ℝ (fun v => fderiv ℝ k v (EuclideanSpace.basisFun (Fin d) ℝ i)) v
        (EuclideanSpace.basisFun (Fin d) ℝ i) := hc2.clm_apply continuous_const
    obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : Euc d) (‖x‖ + 1 + ρ)).exists_bound_of_continuousOn
      hc3.continuousOn
    refine Integrable.of_bound (C := C) (hc3.comp (continuous_const.sub continuous_id)).aestronglyMeasurable ?_
    filter_upwards [ae_norm_sub_le hρ x] with z hz
    exact hC _ (hz x (mem_ball_self one_pos))

end Kernel

/-! ### The mollified density and potential -/

/-- `μ^ε(x) = ∫ ψ_ε(x - z) μ(dz)`: the mollified density of `μ`. -/
noncomputable def measureDensity (μ : Measure (Euc d)) (ε : ℝ) (x : Euc d) : ℝ :=
  ∫ z, regularizedLaplacian d ε (x - z) ∂μ

/-- `w^ε(x) = ∫ Γ^ε(x - z) μ(dz)`: the regularised Newtonian potential of `μ`. -/
noncomputable def measurePotential (μ : Measure (Euc d)) (ε : ℝ) (x : Euc d) : ℝ :=
  ∫ z, regularizedFundamental d ε (x - z) ∂μ

/-- `∇w^ε(x) = ∫ ∇Γ^ε(x - z) μ(dz)`. -/
noncomputable def measureGradient (μ : Measure (Euc d)) (ε : ℝ) (x : Euc d) : Euc d :=
  ∫ z, regularizedGradient d ε (x - z) ∂μ

section Potential

variable {μ : Measure (Euc d)} [IsFiniteMeasure μ] {ρ ε : ℝ}

lemma contDiff_regularizedFundamental (hd : 2 ≤ d) (hε : ε ≠ 0) {n : WithTop ℕ∞} :
    ContDiff ℝ n (regularizedFundamental d ε) := by
  simpa using contDiff_regularizedFundamental_sub (n := n) hd hε (0 : Euc d)

theorem contDiff_measurePotential (hd : 2 ≤ d) (hε : ε ≠ 0) (hρ : μ (closedBall 0 ρ)ᶜ = 0) :
    ContDiff ℝ 2 (measurePotential μ ε) := by
  exact_mod_cast contDiff_integral_kernel hρ 2 (contDiff_regularizedFundamental hd hε)

/-- `-Δw^ε = μ^ε`. -/
theorem laplacian_measurePotential (hd : 2 ≤ d) (hε : ε ≠ 0) (hρ : μ (closedBall 0 ρ)ᶜ = 0) (x : Euc d) :
    Δ (measurePotential μ ε) x = -measureDensity μ ε x := by
  have h := laplacian_integral_kernel hρ (contDiff_regularizedFundamental (n := 2) hd hε) x
  have hk : ∀ v : Euc d, Δ (regularizedFundamental d ε) v = -regularizedLaplacian d ε v := by
    intro v
    simpa using laplacian_regularizedFundamental_sub hd hε (0 : Euc d) v
  simp only [hk, integral_neg] at h
  exact h

theorem integrable_regularizedGradient_sub (hε : ε ≠ 0) (hρ : μ (closedBall 0 ρ)ᶜ = 0) (x : Euc d) :
    Integrable (fun z => regularizedGradient d ε (x - z)) μ := by
  have hc : Continuous (regularizedGradient d ε) := continuous_regularizedGradient hε
  obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : Euc d) (‖x‖ + 1 + ρ)).exists_bound_of_continuousOn
    hc.continuousOn
  refine Integrable.of_bound (C := C) (hc.comp (continuous_const.sub continuous_id)).aestronglyMeasurable ?_
  filter_upwards [ae_norm_sub_le hρ x] with z hz
  exact hC _ (hz x (mem_ball_self one_pos))

theorem hasFDerivAt_measurePotential (hd : 2 ≤ d) (hε : ε ≠ 0) (hρ : μ (closedBall 0 ρ)ᶜ = 0) (x : Euc d) :
    HasFDerivAt (measurePotential μ ε) (innerSL ℝ (measureGradient μ ε x)) x := by
  have h := hasFDerivAt_integral_kernel hρ (contDiff_regularizedFundamental (n := 1) hd hε) x
  have hk : ∀ v : Euc d, fderiv ℝ (regularizedFundamental d ε) v = innerSL ℝ (regularizedGradient d ε v) := by
    intro v
    have := hasFDerivAt_regularizedFundamental_sub hd hε (0 : Euc d) v
    simp only [sub_zero] at this
    exact this.fderiv
  simp only [hk] at h
  rwa [ContinuousLinearMap.integral_comp_comm (innerSL ℝ) (integrable_regularizedGradient_sub hε hρ x)] at h

/-- `∇w^ε` is the regularised gradient potential. -/
theorem gradient_measurePotential (hd : 2 ≤ d) (hε : ε ≠ 0) (hρ : μ (closedBall 0 ρ)ᶜ = 0) (x : Euc d) :
    gradient (measurePotential μ ε) x = measureGradient μ ε x :=
  gradient_eq_of_hasFDerivAt (hasFDerivAt_measurePotential hd hε hρ x)

theorem continuous_measureDensity (hd : 1 ≤ d) (hε : ε ≠ 0) : Continuous (measureDensity μ ε) := by
  refine continuous_of_dominated (bound := fun _ => regularizedLaplacian d ε 0) ?_ ?_
    (integrable_const _) ?_
  · exact fun y => ((continuous_regularizedLaplacian hε).comp
      (continuous_const.sub continuous_id)).aestronglyMeasurable
  · exact fun y => Eventually.of_forall fun u => by
      rw [Real.norm_eq_abs, abs_of_nonneg (regularizedLaplacian_nonneg hd hε _)]
      exact regularizedLaplacian_le hd hε _
  · exact Eventually.of_forall fun u => (continuous_regularizedLaplacian hε).comp
      (continuous_id.sub continuous_const)

omit [IsFiniteMeasure μ] in
theorem measureDensity_nonneg (hd : 1 ≤ d) (hε : ε ≠ 0) (x : Euc d) : 0 ≤ measureDensity μ ε x :=
  integral_nonneg fun _ => regularizedLaplacian_nonneg hd hε _

theorem measureDensity_le (hd : 1 ≤ d) (hε : ε ≠ 0) (x : Euc d) :
    measureDensity μ ε x ≤ regularizedLaplacian d ε 0 * μ.real univ := by
  have := norm_integral_le_of_norm_le_const (μ := μ) (f := fun z => regularizedLaplacian d ε (x - z))
    (C := regularizedLaplacian d ε 0) (Eventually.of_forall fun z => by
      rw [Real.norm_eq_abs, abs_of_nonneg (regularizedLaplacian_nonneg hd hε _)]
      exact regularizedLaplacian_le hd hε _)
  exact (le_abs_self _).trans this

end Potential

/-! ### The kernel bounds -/

/-- `‖∇Γ(v)‖ = ‖v‖^{-(d-1)}/σ_d`, in `rpow` form. -/
lemma norm_fundamentalGradient_rpow (hd : 1 ≤ d) {v : Euc d} (hv : v ≠ 0) :
    ‖fundamentalGradient d v‖ = ‖v‖ ^ (-((d : ℝ) - 1)) / unitSphereArea d := by
  have hpos : 0 < ‖v‖ := norm_pos_iff.2 hv
  rw [norm_fundamentalGradient hd, Real.rpow_neg hpos.le, Real.rpow_sub hpos, Real.rpow_natCast, Real.rpow_one]
  field_simp

/-- The second kernel bound: `‖∇Γ^ε(v) - ∇Γ^{ε'}(v)‖ ≤ (d/(2σ_d)) ε² ‖v‖^{-(d+1)}`, for `0 < ε' ≤ ε`, `v ≠ 0`. -/
theorem norm_regularizedGradient_sub_le_two (hd : 1 ≤ d) {ε ε' : ℝ} (hε' : 0 < ε') (hεε : ε' ≤ ε) {v : Euc d}
    (hv : v ≠ 0) :
    ‖regularizedGradient d ε v - regularizedGradient d ε' v‖ ≤
      (d : ℝ) / (2 * unitSphereArea d) * ε ^ 2 * ‖v‖ ^ (-((d : ℝ) + 1)) := by
  have hσ := unitSphereArea_pos hd
  set a := ‖v‖ with ha
  have ha0 : 0 < a := norm_pos_iff.2 hv
  have ha2 : 0 < a ^ 2 := by positivity
  set s' := a ^ 2 + ε' ^ 2 with hs'
  set s := a ^ 2 + ε ^ 2 with hs
  have hss : s' ≤ s := by
    have : ε' ^ 2 ≤ ε ^ 2 := pow_le_pow_left₀ hε'.le hεε 2
    simp only [hs, hs']
    linarith
  have hs0 : 0 < s' := by positivity
  have hderiv : ∀ t ∈ Icc s' s, HasDerivWithinAt (newtonProfileDeriv d) (newtonProfileDeriv2 d t) (Icc s' s) t :=
    fun t ht => (hasDerivAt_newtonProfileDeriv (hs0.trans_le ht.1)).hasDerivWithinAt
  have hF2pos : ∀ t, 0 < t → 0 < newtonProfileDeriv2 d t := fun t ht => newtonProfileDeriv2_pos hd ht
  have hbound : ∀ t ∈ Ico s' s, ‖newtonProfileDeriv2 d t‖ ≤ newtonProfileDeriv2 d (a ^ 2) := by
    intro t ht
    have ht0 : 0 < t := hs0.trans_le ht.1
    rw [Real.norm_eq_abs, abs_of_pos (hF2pos t ht0)]
    refine newtonProfileDeriv2_anti hd ha2 ?_
    have : a ^ 2 ≤ s' := by simp only [hs']; nlinarith [sq_nonneg ε']
    exact this.trans ht.1
  have hmv := norm_image_sub_le_of_norm_deriv_le_segment' hderiv hbound s (right_mem_Icc.2 hss)
  rw [regularizedGradient_eq, regularizedGradient_eq, ← sub_smul, norm_smul]
  have h2 : ‖2 * newtonProfileDeriv d (‖v‖ ^ 2 + ε ^ 2) - 2 * newtonProfileDeriv d (‖v‖ ^ 2 + ε' ^ 2)‖ ≤
      2 * (newtonProfileDeriv2 d (a ^ 2) * ε ^ 2) := by
    rw [← mul_sub, norm_mul]
    simp only [Real.norm_eq_abs, abs_two]
    refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
    rw [Real.norm_eq_abs] at hmv
    refine hmv.trans ?_
    refine mul_le_mul_of_nonneg_left ?_ (hF2pos _ ha2).le
    simp only [hs, hs']
    nlinarith [sq_nonneg ε']
  have hval : newtonProfileDeriv2 d (a ^ 2) * a = (d : ℝ) / (4 * unitSphereArea d) * a ^ (-((d : ℝ) + 1)) := by
    unfold newtonProfileDeriv2
    have e : (a ^ 2) ^ (-(d : ℝ) / 2 - 1) = a ^ (-(d : ℝ) - 2) := by
      rw [← Real.rpow_natCast a 2, ← Real.rpow_mul ha0.le]
      congr 1
      push_cast
      ring
    rw [e, show -((d : ℝ) + 1) = -(d : ℝ) - 2 + 1 by ring, Real.rpow_add ha0, Real.rpow_one]
    field_simp
  calc _ ≤ 2 * (newtonProfileDeriv2 d (a ^ 2) * ε ^ 2) * a := mul_le_mul_of_nonneg_right h2 ha0.le
    _ = 2 * ε ^ 2 * (newtonProfileDeriv2 d (a ^ 2) * a) := by ring
    _ = _ := by
        rw [hval]
        field_simp
        ring

/-- **The gradient of the mollified potentials is uniformly Cauchy** (Proposition 9.7(a), proof of Proposition 9.9.B):
under (9.1) with `s = d - δ`, `0 ≤ δ < 1`: `‖∇w^ε - ∇w^{ε'}‖_∞ ≤ K ε^{1-δ}` for `0 < ε' ≤ ε`. -/
theorem exists_norm_measureGradient_sub_le (hd : 2 ≤ d) {μ : Measure (Euc d)} [IsFiniteMeasure μ] {ρ A δ : ℝ}
    (hρ : μ (closedBall 0 ρ)ᶜ = 0) (hA : 0 ≤ A) (hδ0 : 0 ≤ δ) (hδ1 : δ < 1)
    (h : GlobalDecay μ A ((d : ℝ) - δ)) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ ε ε' : ℝ, 0 < ε' → ε' ≤ ε → ∀ x,
      ‖measureGradient μ ε x - measureGradient μ ε' x‖ ≤ K * ε ^ (1 - δ) := by
  have hd1 : 1 ≤ d := by omega
  have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hσ := unitSphereArea_pos hd1
  set s : ℝ := (d : ℝ) - δ with hs
  have hs0 : 0 < s := by simp only [hs]; linarith
  have hexp1 : s - ((d : ℝ) - 1) = 1 - δ := by simp only [hs]; ring
  have hexp2 : s - ((d : ℝ) + 1) = -1 - δ := by simp only [hs]; ring
  set K₁ : ℝ := 2 ^ (((d : ℝ) - 1) + s) * A / (1 - (1 / 2 : ℝ) ^ (1 - δ)) with hK₁
  set K₂ : ℝ := 2 ^ s * A / (1 - (2 : ℝ) ^ (-1 - δ)) with hK₂
  have hq1 : (1 / 2 : ℝ) ^ (1 - δ) < 1 := Real.rpow_lt_one (by norm_num) (by norm_num) (by linarith)
  have hq2 : (2 : ℝ) ^ (-1 - δ) < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  have hK₁0 : 0 ≤ K₁ := div_nonneg (by positivity) (by linarith)
  have hK₂0 : 0 ≤ K₂ := div_nonneg (by positivity) (by linarith)
  refine ⟨2 / unitSphereArea d * K₁ + (d : ℝ) / (2 * unitSphereArea d) * K₂, by positivity, ?_⟩
  intro ε ε' hε' hεε x
  have hε : 0 < ε := hε'.trans_le hεε
  have hE : (0 : ℝ) < ε ^ (1 - δ) := by positivity
  set k : Euc d → ℝ≥0∞ := fun z => ENNReal.ofReal ‖regularizedGradient d ε (x - z) - regularizedGradient d ε' (x - z)‖
    with hk
  have hkm : Measurable k := ((((continuous_regularizedGradient hε.ne').comp (continuous_const.sub continuous_id)).sub
    ((continuous_regularizedGradient hε'.ne').comp (continuous_const.sub continuous_id))).norm.measurable).ennreal_ofReal
  have hinner : ∫⁻ z in ball x ε, k z ∂μ ≤ ENNReal.ofReal (2 / unitSphereArea d * K₁ * ε ^ (1 - δ)) := by
    have hne : ∀ᵐ z ∂μ.restrict (ball x ε), z ≠ x :=
      ae_restrict_of_ae (measure_eq_zero_iff_ae_notMem.mp (h.measure_singleton hs0 x))
    calc ∫⁻ z in ball x ε, k z ∂μ
        ≤ ∫⁻ z in ball x ε, ENNReal.ofReal (2 / unitSphereArea d) *
            ENNReal.ofReal (‖x - z‖ ^ (-((d : ℝ) - 1))) ∂μ := by
          refine lintegral_mono_ae ?_
          filter_upwards [hne] with z hz
          rw [← ENNReal.ofReal_mul (by positivity)]
          refine ENNReal.ofReal_le_ofReal ?_
          have hv : x - z ≠ 0 := sub_ne_zero.2 (Ne.symm hz)
          have h1 := norm_regularizedGradient_le hd1 ε (x - z)
          have h2 := norm_regularizedGradient_le hd1 ε' (x - z)
          rw [norm_fundamentalGradient_rpow hd1 hv] at h1 h2
          refine (norm_sub_le _ _).trans ?_
          calc _ ≤ _ := add_le_add h1 h2
            _ = _ := by ring
      _ = ENNReal.ofReal (2 / unitSphereArea d) *
            ∫⁻ z in ball x ε, ENNReal.ofReal (‖x - z‖ ^ (-((d : ℝ) - 1))) ∂μ :=
          lintegral_const_mul _ (((continuous_const.sub continuous_id).norm.measurable.pow_const _).ennreal_ofReal)
      _ ≤ ENNReal.ofReal (2 / unitSphereArea d) *
            ENNReal.ofReal (2 ^ (((d : ℝ) - 1) + s) * A * ε ^ (s - ((d : ℝ) - 1)) /
              (1 - (1 / 2 : ℝ) ^ (s - ((d : ℝ) - 1)))) :=
          mul_le_mul_right (h.lintegral_ball_rpow_le hA hs0 (by linarith) (by rw [hs]; linarith) hε x) _
      _ = ENNReal.ofReal (2 / unitSphereArea d * K₁ * ε ^ (1 - δ)) := by
          rw [← ENNReal.ofReal_mul (by positivity), hexp1]
          congr 1
          simp only [hK₁]
          ring
  have houter : ∫⁻ z in (ball x ε)ᶜ, k z ∂μ ≤
      ENNReal.ofReal ((d : ℝ) / (2 * unitSphereArea d) * K₂ * ε ^ (1 - δ)) := by
    calc ∫⁻ z in (ball x ε)ᶜ, k z ∂μ
        ≤ ∫⁻ z in (ball x ε)ᶜ, ENNReal.ofReal ((d : ℝ) / (2 * unitSphereArea d) * ε ^ 2) *
            ENNReal.ofReal (‖x - z‖ ^ (-((d : ℝ) + 1))) ∂μ := by
          refine lintegral_mono_ae ?_
          filter_upwards [ae_restrict_mem measurableSet_ball.compl] with z hz
          rw [← ENNReal.ofReal_mul (by positivity)]
          refine ENNReal.ofReal_le_ofReal ?_
          have hne : x - z ≠ 0 := by
            intro h0
            rw [sub_eq_zero] at h0
            exact hz (h0 ▸ mem_ball_self hε)
          exact norm_regularizedGradient_sub_le_two hd1 hε' hεε hne
      _ = ENNReal.ofReal ((d : ℝ) / (2 * unitSphereArea d) * ε ^ 2) *
            ∫⁻ z in (ball x ε)ᶜ, ENNReal.ofReal (‖x - z‖ ^ (-((d : ℝ) + 1))) ∂μ :=
          lintegral_const_mul _ (((continuous_const.sub continuous_id).norm.measurable.pow_const _).ennreal_ofReal)
      _ ≤ ENNReal.ofReal ((d : ℝ) / (2 * unitSphereArea d) * ε ^ 2) *
            ENNReal.ofReal (2 ^ s * A * ε ^ (s - ((d : ℝ) + 1)) / (1 - (2 : ℝ) ^ (s - ((d : ℝ) + 1)))) :=
          mul_le_mul_right (h.lintegral_compl_ball_rpow_le hA (by linarith) (by rw [hs]; linarith) hε x) _
      _ = ENNReal.ofReal ((d : ℝ) / (2 * unitSphereArea d) * K₂ * ε ^ (1 - δ)) := by
          rw [← ENNReal.ofReal_mul (by positivity), hexp2]
          congr 1
          have e : ε ^ 2 * ε ^ (-1 - δ) = ε ^ (1 - δ) := by
            rw [← Real.rpow_natCast ε 2, ← Real.rpow_add hε]
            congr 1
            push_cast
            ring
          simp only [hK₂]
          calc _ = (d : ℝ) / (2 * unitSphereArea d) * (2 ^ s * A / (1 - (2 : ℝ) ^ (-1 - δ))) *
                (ε ^ 2 * ε ^ (-1 - δ)) := by ring
            _ = _ := by rw [e]
  rw [measureGradient, measureGradient,
    ← integral_sub (integrable_regularizedGradient_sub hε.ne' hρ x) (integrable_regularizedGradient_sub hε'.ne' hρ x)]
  have hnorm := norm_integral_le_lintegral_norm (μ := μ)
    (fun z => regularizedGradient d ε (x - z) - regularizedGradient d ε' (x - z))
  refine hnorm.trans ?_
  have htotal : ∫⁻ z, k z ∂μ ≤ ENNReal.ofReal ((2 / unitSphereArea d * K₁ +
      (d : ℝ) / (2 * unitSphereArea d) * K₂) * ε ^ (1 - δ)) := by
    rw [← lintegral_add_compl k measurableSet_ball (μ := μ)]
    refine (add_le_add hinner houter).trans (le_of_eq ?_)
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    congr 1
    ring
  exact ENNReal.toReal_le_of_le_ofReal (by positivity) htotal

end ParameterizedWalk
