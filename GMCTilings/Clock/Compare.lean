import GMCTilings.Clock.Holder

/-!
# The compact mollifier against PW's PCAF (block E)

`mollMeasure μ ε = (μ * ρ_ε) dx`. Its gradient potential is within `K ε^{1-δ}` of that of `μ` (`exists_norm_measureGradient_moll_sub_le`). PW's Dynkin/Doob estimate (9.5a),
written for a pair of measures (`exists_lintegral_sq_pcafApprox_sub_le₂`), and the limit `η → 0` then give
`E_x sup_t (∫_0^{t∧τ_D} (μ * ρ_ε)(B_s) ds - A_t)² ≤ K ε^{2(1-δ)}`, where `A = measurePCAF μ D` (`exists_lintegral_sq_measurePCAF_sub_moll_le`), and the almost sure limit along dyadic `ε`
(`ae_tendstoUniformly_mollPCAF_scaled`). So T5's clock is PW's PCAF, with no uniqueness theorem.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Filter Topology Set Metric InnerProductSpace Laplacian
open scoped ENNReal NNReal

namespace GMCTilings

open BouRabeeGwynne ParameterizedWalk

variable {d : ℕ}

attribute [local irreducible] mollTest

/-! ### The mollified measure -/

/-- `(μ * ρ_ε) dx`. -/
noncomputable def mollMeasure (μ : Measure (Euc d)) (ε : ℝ) : Measure (Euc d) :=
  volume.withDensity fun x => ENNReal.ofReal (mollDens μ ε x)

section MollMeasure

variable {μ : Measure (Euc d)} {ρ ε : ℝ}

theorem mollDens_eq_zero (hε : 0 < ε) (hρ : μ (closedBall 0 ρ)ᶜ = 0) {x : Euc d} (hx : x ∉ closedBall (0 : Euc d) (ρ + ε)) :
    mollDens μ ε x = 0 := by
  unfold mollDens
  refine integral_eq_zero_of_ae ?_
  have hae : ∀ᵐ y ∂μ, y ∈ closedBall (0 : Euc d) ρ := by
    rw [ae_iff]
    exact hρ
  filter_upwards [hae] with y hy
  refine mollTest_eq_zero hε ?_
  rw [mem_closedBall_zero_iff] at hy
  rw [mem_closedBall_zero_iff, not_le] at hx
  have h1 := norm_sub_le y (y - x)
  rw [sub_sub_cancel] at h1
  linarith

variable [IsFiniteMeasure μ]

theorem hasCompactSupport_mollDens (hε : 0 < ε) (hρ : μ (closedBall 0 ρ)ᶜ = 0) : HasCompactSupport (mollDens μ ε) :=
  HasCompactSupport.intro (isCompact_closedBall (0 : Euc d) (ρ + ε)) fun _ hx => mollDens_eq_zero hε hρ hx

theorem exists_mollDens_le (hε : 0 < ε) (hρ : μ (closedBall 0 ρ)ᶜ = 0) : ∃ M : ℝ, 0 ≤ M ∧ ∀ x, mollDens μ ε x ≤ M := by
  obtain ⟨M, hM⟩ := (continuous_mollDens μ hε).bounded_above_of_compact_support (hasCompactSupport_mollDens hε hρ)
  exact ⟨M, (norm_nonneg _).trans (hM 0), fun x => (le_abs_self _).trans (hM x)⟩

theorem measurable_ofReal_mollDens (hε : 0 < ε) : Measurable fun x : Euc d => ENNReal.ofReal (mollDens μ ε x) :=
  (continuous_mollDens μ hε).measurable.ennreal_ofReal

theorem isFiniteMeasure_mollMeasure (hε : 0 < ε) (hρ : μ (closedBall 0 ρ)ᶜ = 0) : IsFiniteMeasure (mollMeasure μ ε) := by
  refine ⟨?_⟩
  unfold mollMeasure
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  have hi : Integrable (mollDens μ ε) :=
    (continuous_mollDens μ hε).integrable_of_hasCompactSupport (hasCompactSupport_mollDens hε hρ)
  exact hi.lintegral_lt_top

theorem mollMeasure_compl (hε : 0 < ε) (hρ : μ (closedBall 0 ρ)ᶜ = 0) : mollMeasure μ ε (closedBall 0 (ρ + ε))ᶜ = 0 := by
  unfold mollMeasure
  rw [withDensity_apply _ measurableSet_closedBall.compl]
  refine setLIntegral_eq_zero measurableSet_closedBall.compl fun x hx => ?_
  rw [mollDens_eq_zero hε hρ hx, ENNReal.ofReal_zero]
  rfl

theorem integral_mollMeasure (hε : 0 < ε) {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (φ : Euc d → E) :
    ∫ z, φ z ∂(mollMeasure μ ε) = ∫ z, mollDens μ ε z • φ z := by
  unfold mollMeasure
  rw [integral_withDensity_eq_integral_toReal_smul (measurable_ofReal_mollDens hε) (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  simp only [ENNReal.toReal_ofReal (mollDens_nonneg hε μ z)]

end MollMeasure

/-! ### The gradient of the mollified measure -/

section Gradient

variable {μ : Measure (Euc d)} [IsFiniteMeasure μ] {ρ ε η : ℝ}

/-- `∫ ρ_ε(z - u) ∇Γ^η(y - z) dz` as an average of translates. -/
theorem integral_mollTest_smul_sub (hε : 0 < ε) (hη : η ≠ 0) (y u : Euc d) :
    ∫ z : Euc d, mollTest ε z u • (regularizedGradient d η (y - z) - regularizedGradient d η (y - u)) =
      (∫ z : Euc d, mollTest ε z u • regularizedGradient d η (y - z)) - regularizedGradient d η (y - u) := by
  have hc : Continuous fun z : Euc d => regularizedGradient d η (y - z) := continuous_regularizedGradient_sub hη y
  have hsupp : HasCompactSupport fun z : Euc d => mollTest ε u z := (mollTest ε u).hasCompactSupport
  have hcont : Continuous fun z : Euc d => mollTest ε u z := (mollTest ε u).continuous
  have e : ∀ z : Euc d, mollTest ε z u = mollTest ε u z := fun z => mollTest_comm hε z u
  simp_rw [e]
  have hi1 : Integrable fun z : Euc d => mollTest ε u z • regularizedGradient d η (y - z) :=
    (hcont.smul hc).integrable_of_hasCompactSupport hsupp.smul_right
  have hi2 : Integrable fun z : Euc d => mollTest ε u z • regularizedGradient d η (y - u) :=
    (hcont.smul continuous_const).integrable_of_hasCompactSupport hsupp.smul_right
  simp_rw [smul_sub]
  rw [integral_sub hi1 hi2, integral_smul_const, integral_mollTest hε u, one_smul]

theorem continuous_mollTest_smul_gradient (hε : 0 < ε) (hη : η ≠ 0) (y : Euc d) :
    Continuous (fun p : Euc d × Euc d => mollTest ε p.1 p.2 • regularizedGradient d η (y - p.1)) := by
  have hc : Continuous fun z : Euc d => regularizedGradient d η (y - z) := continuous_regularizedGradient_sub hη y
  exact (continuous_mollTest_uncurry hε).smul (hc.comp continuous_fst)

/-- Integrability on the product, for the Fubini step. -/
theorem integrable_mollTest_smul_gradient (hε : 0 < ε) (hη : η ≠ 0) (hρ : μ (closedBall 0 ρ)ᶜ = 0) (y : Euc d) :
    Integrable (fun p : Euc d × Euc d => mollTest ε p.1 p.2 • regularizedGradient d η (y - p.1))
      ((volume : Measure (Euc d)).prod μ) := by
  have hc : Continuous fun z : Euc d => regularizedGradient d η (y - z) := continuous_regularizedGradient_sub hη y
  obtain ⟨M, hM0, hM⟩ := exists_mollTest_le (d := d) hε
  obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : Euc d) (ρ + ε)).exists_bound_of_continuousOn hc.continuousOn
  set K := closedBall (0 : Euc d) (ρ + ε) with hK
  have hKc : IsCompact K := isCompact_closedBall _ _
  have hdom : Integrable (fun p : Euc d × Euc d => (K.indicator fun _ => M * max C 0) p.1)
      ((volume : Measure (Euc d)).prod μ) := by
    refine Integrable.comp_fst (μ := volume) ?_ μ
    rw [integrable_indicator_iff hKc.measurableSet]
    exact integrableOn_const hKc.measure_lt_top.ne
  refine hdom.mono' (continuous_mollTest_smul_gradient hε hη y).aestronglyMeasurable ?_
  have hae : ∀ᵐ u ∂μ, u ∈ closedBall (0 : Euc d) ρ := by
    rw [ae_iff]
    exact hρ
  have hae2 : ∀ᵐ p ∂((volume : Measure (Euc d)).prod μ), p.2 ∈ closedBall (0 : Euc d) ρ :=
    Measure.quasiMeasurePreserving_snd.ae hae
  filter_upwards [hae2] with p hp
  rw [norm_smul, Real.norm_of_nonneg (mollTest_nonneg hε _ _)]
  by_cases hz : p.1 ∈ K
  · rw [indicator_of_mem hz]
    exact mul_le_mul (hM _ _) ((hC _ hz).trans (le_max_left _ _)) (norm_nonneg _) hM0
  · rw [indicator_of_notMem hz, mollTest_eq_zero hε, zero_mul]
    rw [hK, mem_closedBall_zero_iff, not_le] at hz
    rw [mem_closedBall_zero_iff] at hp
    have h1 := norm_sub_le p.2 (p.2 - p.1)
    rw [sub_sub_cancel] at h1
    linarith

/-- The Fubini step: the gradient of `mollMeasure` is the `μ`-average of the `z`-integrals. -/
theorem measureGradient_mollMeasure (hε : 0 < ε) (hη : η ≠ 0) (hρ : μ (closedBall 0 ρ)ᶜ = 0) (y : Euc d) :
    measureGradient (mollMeasure μ ε) η y = ∫ u, ∫ z : Euc d, mollTest ε z u • regularizedGradient d η (y - z) ∂volume ∂μ := by
  have hswap := integral_integral_swap (f := fun (z u : Euc d) => mollTest ε z u • regularizedGradient d η (y - z))
    (integrable_mollTest_smul_gradient hε hη hρ y)
  rw [← hswap]
  unfold measureGradient
  rw [integral_mollMeasure hε]
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  simp only [mollDens]
  rw [integral_smul_const]

/-- **The gradient potentials of `μ` and of `(μ * ρ_ε) dx` are close, uniformly in the regularisation `η`.** -/
theorem exists_norm_measureGradient_moll_sub_le (hd : 2 ≤ d) (hρ : μ (closedBall 0 ρ)ᶜ = 0) {A δ : ℝ} (hA : 0 ≤ A)
    (hδ0 : 0 < δ) (hδ1 : δ < 1) (h : GlobalDecay μ A ((d : ℝ) - δ)) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ ε : ℝ, 0 < ε → ∀ η : ℝ, η ≠ 0 → ∀ y,
      ‖measureGradient (mollMeasure μ ε) η y - measureGradient μ η y‖ ≤ K * ε ^ (1 - δ) := by
  have hd1 : 1 ≤ d := by omega
  obtain ⟨K, hK0, hK⟩ := exists_lintegral_gradient_sub_le hd hA hδ0 hδ1 h
  refine ⟨K, hK0, fun ε hε η hη y => ?_⟩
  have hE : (0 : ℝ) < ε ^ (1 - δ) := by positivity
  have hint : Integrable (fun u => ∫ z : Euc d, mollTest ε z u • regularizedGradient d η (y - z)) μ :=
    (integrable_mollTest_smul_gradient hε hη hρ y).integral_prod_right (f := fun p : Euc d × Euc d =>
      mollTest ε p.1 p.2 • regularizedGradient d η (y - p.1))
  have hi2 := integrable_regularizedGradient_sub (μ := μ) hη hρ y
  rw [measureGradient_mollMeasure hε hη hρ y, measureGradient, ← integral_sub hint hi2]
  have hT : ∀ u, (∫ z : Euc d, mollTest ε z u • regularizedGradient d η (y - z)) - regularizedGradient d η (y - u) =
      ∫ z : Euc d, mollTest ε z u • (regularizedGradient d η (y - z) - regularizedGradient d η (y - u)) :=
    fun u => (integral_mollTest_smul_sub hε hη y u).symm
  simp_rw [hT]
  refine (norm_integral_le_lintegral_norm _).trans (ENNReal.toReal_le_of_le_ofReal (by positivity) ?_)
  have hcg : ∀ a : Euc d, Continuous fun z : Euc d => regularizedGradient d η (a - z) := continuous_regularizedGradient_sub hη
  set Φ : Euc d → Euc d → ℝ≥0∞ := fun v u =>
    ENNReal.ofReal (mollTest ε 0 v) * ENNReal.ofReal ‖regularizedGradient d η (y - v - u) - regularizedGradient d η (y - u)‖ with hΦ
  have hstep : ∀ u, ENNReal.ofReal ‖∫ z : Euc d, mollTest ε z u • (regularizedGradient d η (y - z) - regularizedGradient d η (y - u))‖ ≤
      ∫⁻ v, Φ v u := by
    intro u
    rw [ofReal_norm]
    refine (enorm_integral_le_lintegral_enorm _).trans ?_
    rw [← lintegral_add_left_eq_self _ u]
    refine lintegral_mono fun v => ?_
    rw [enorm_smul, ← ofReal_norm, ← ofReal_norm, Real.norm_of_nonneg (mollTest_nonneg hε _ _)]
    have e1 : mollTest ε (u + v) u = mollTest ε 0 v := by
      rw [mollTest_apply_eq hε, mollTest_apply_eq hε, show u - (u + v) = -v by abel, smul_neg, rhoM_neg, sub_zero]
    have e2 : y - (u + v) = y - v - u := by abel
    rw [e1, e2]
  have hΦm : Measurable (fun p : Euc d × Euc d => Φ p.1 p.2) := by
    have h1 : Measurable fun p : Euc d × Euc d => ENNReal.ofReal (mollTest ε 0 p.1) :=
      ((mollTest ε 0).continuous.measurable.comp measurable_fst).ennreal_ofReal
    have hcg2 : Continuous fun p : Euc d × Euc d => regularizedGradient d η (y - p.1 - p.2) - regularizedGradient d η (y - p.2) :=
      ((continuous_regularizedGradient hη).comp ((continuous_const.sub continuous_fst).sub continuous_snd)).sub
        ((continuous_regularizedGradient hη).comp (continuous_const.sub continuous_snd))
    exact h1.mul hcg2.norm.measurable.ennreal_ofReal
  calc ∫⁻ u, ENNReal.ofReal ‖∫ z : Euc d, mollTest ε z u • (regularizedGradient d η (y - z) - regularizedGradient d η (y - u))‖ ∂μ
      ≤ ∫⁻ u, ∫⁻ v, Φ v u ∂volume ∂μ := lintegral_mono hstep
    _ = ∫⁻ v, ∫⁻ u, Φ v u ∂μ ∂volume := (lintegral_lintegral_swap (f := Φ) hΦm.aemeasurable).symm
    _ ≤ ∫⁻ v, ENNReal.ofReal (mollTest ε 0 v) * ENNReal.ofReal (K * ε ^ (1 - δ)) ∂volume := by
        refine lintegral_mono fun v => ?_
        have hmeas : Measurable fun u : Euc d =>
            ENNReal.ofReal ‖regularizedGradient d η (y - v - u) - regularizedGradient d η (y - u)‖ :=
          (((hcg (y - v)).sub (hcg y)).norm.measurable).ennreal_ofReal
        simp only [hΦ]
        rw [lintegral_const_mul _ hmeas]
        by_cases hv : ‖v‖ < ε
        · refine mul_le_mul_right ((hK η hη (y - v) y).trans (ENNReal.ofReal_le_ofReal ?_)) _
          rw [show y - v - y = -v by abel, norm_neg]
          exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (norm_nonneg v) hv.le (by linarith)) hK0
        · rw [mollTest_eq_zero hε (by simpa using not_lt.1 hv)]
          simp
    _ = ENNReal.ofReal (K * ε ^ (1 - δ)) := by
        have hm : Measurable fun v : Euc d => ENNReal.ofReal (mollTest ε 0 v) := (mollTest ε 0).continuous.measurable.ennreal_ofReal
        rw [lintegral_mul_const _ hm, ← ofReal_integral_eq_lintegral_ofReal (integrable_mollTest ε 0)
          (ae_of_all _ fun v => mollTest_nonneg hε 0 v), integral_mollTest hε 0, ENNReal.ofReal_one, one_mul]

end Gradient

/-! ### PW's (9.5a) for a pair of measures -/

section Pair

variable {μ₁ μ₂ : Measure (Euc d)} [IsFiniteMeasure μ₁] [IsFiniteMeasure μ₂] {ρ₁ ρ₂ r L ε ε' : ℝ} {D : Set (Euc d)} {x : Euc d}

/-- **(9.5a) for two measures**: the proof of PW's `exists_lintegral_sq_pcafApprox_sub_le`, with two measures. -/
theorem exists_lintegral_sq_pcafApprox_sub_le₂ (hd : 2 ≤ d) (hρ₁ : μ₁ (closedBall 0 ρ₁)ᶜ = 0) (hρ₂ : μ₂ (closedBall 0 ρ₂)ᶜ = 0)
    (hε : ε ≠ 0) (hε' : ε' ≠ 0) (hD : IsOpen D) (hsub : D ⊆ ball 0 r) (hx : x ∈ D) (hL0 : 0 ≤ L)
    (hL : ∀ y, ‖measureGradient μ₁ ε y - measureGradient μ₂ ε' y‖ ≤ L) :
    ∃ Z : BrownianPath d → ℝ≥0∞, Measurable Z ∧
      ∫⁻ ω, Z ω ∂euclideanWienerLaw d ≤ ENNReal.ofReal ((8 / d + 8) * r ^ 2 * L ^ 2) ∧
      ∀ᵐ ω ∂euclideanWienerLaw d, ∀ t : ℝ≥0,
        ENNReal.ofReal ((pcafApprox μ₁ ε D (startAt x ω) t - pcafApprox μ₂ ε' D (startAt x ω) t) ^ 2) ≤ Z ω := by
  have hd1 : 1 ≤ d := by omega
  have hdpos : (0 : ℝ) < d := by exact_mod_cast hd1
  have hDb : Bornology.IsBounded D := isBounded_ball.subset hsub
  have hr : 0 < r := by
    have h0 := hsub hx
    rw [mem_ball] at h0
    exact dist_nonneg.trans_lt h0
  set φ : Euc d → ℝ := fun y => measurePotential μ₁ ε y - measurePotential μ₂ ε' y with hφdef
  have hc1 := contDiff_measurePotential hd hε hρ₁
  have hc2 := contDiff_measurePotential hd hε' hρ₂
  have hφ : ContDiff ℝ 2 φ := hc1.sub hc2
  have hgrad : ∀ y, gradient φ y = measureGradient μ₁ ε y - measureGradient μ₂ ε' y := by
    intro y
    refine gradient_eq_of_hasFDerivAt ?_
    refine ((hasFDerivAt_measurePotential hd hε hρ₁ y).fun_sub
      (hasFDerivAt_measurePotential hd hε' hρ₂ y)).congr_fderiv ?_
    rw [map_sub]
  have hlap : ∀ y, Δ φ y = -(measureDensity μ₁ ε y - measureDensity μ₂ ε' y) := by
    intro y
    have h1 : ContDiffAt ℝ 2 (measurePotential μ₁ ε) y := hc1.contDiffAt
    have h2 : ContDiffAt ℝ 2 (measurePotential μ₂ ε') y := hc2.contDiffAt
    rw [show φ = measurePotential μ₁ ε - measurePotential μ₂ ε' from rfl, h1.laplacian_sub h2,
      laplacian_measurePotential hd hε hρ₁, laplacian_measurePotential hd hε' hρ₂]
    ring
  obtain ⟨ψ, hψ, hψc, hEq⟩ := exists_compactSupport_eq_on_closure (K := closure D) (W := univ) hDb.isCompact_closure
    isOpen_univ (subset_univ _) hφ.contDiffOn
  set τ : BrownianPath d → ℝ≥0∞ := fun ω => pathExitTime D (startAt x ω) with hτ
  have hK : ∀ y ∈ closure D, ‖gradient ψ y‖ ^ 2 ≤ L ^ 2 := by
    intro y hy
    rw [(hEq y hy).2.2, hgrad y]
    exact pow_le_pow_left₀ (norm_nonneg _) (hL y) 2
  obtain ⟨hmax, -⟩ := lintegral_iSup_iSupSq_exit_le hd1 hD hsub hψ hψc (sq_nonneg L) hK hx
  set Z₀ : BrownianPath d → ℝ≥0∞ := fun ω => ⨆ T : ℕ, iSupSq (stoppedAt (dynkinProcess ψ x) τ) (T : ℝ≥0) ω
    with hZ₀
  have hτs := isStoppingTime_pathExitTime hD x
  have hZ₀m : Measurable Z₀ := by
    refine Measurable.iSup fun T => measurable_iSupSq (𝓕 := speedTwoFiltration d) ?_ ?_ _
    · exact stronglyAdapted_stoppedAt (stronglyAdapted_dynkinProcess hψ x) (continuous_dynkinProcess hψ x) hτs
    · exact continuous_stoppedAt (continuous_dynkinProcess hψ x) τ
  refine ⟨fun ω => 2 * Z₀ ω + ENNReal.ofReal (8 * r ^ 2 * L ^ 2), (hZ₀m.const_mul 2).add measurable_const, ?_, ?_⟩
  · rw [lintegral_add_right _ measurable_const, lintegral_const_mul _ hZ₀m, lintegral_const, measure_univ, mul_one]
    refine (add_le_add (mul_le_mul_right hmax 2) le_rfl).trans (le_of_eq ?_)
    have e1 : (2 : ℝ≥0∞) * (8 * ENNReal.ofReal (L ^ 2 * (r ^ 2 / (2 * d)))) =
        ENNReal.ofReal (2 * (8 * (L ^ 2 * (r ^ 2 / (2 * d))))) := by
      rw [ENNReal.ofReal_mul (p := 2) (by norm_num), ENNReal.ofReal_mul (p := 8) (by norm_num)]
      simp
    rw [e1, ← ENNReal.ofReal_add (by positivity) (by positivity)]
    congr 1
    field_simp
  · filter_upwards [ae_forall_le_exit_mem_closure hD hx, ae_startAt_zero x] with ω hω h0 t
    set s : ℝ≥0 := stopTimeAt τ t ω with hs
    have hst : (s : ℝ≥0∞) ≤ pathExitTime D (startAt x ω) := by
      rw [hs, coe_stopTimeAt]
      exact min_le_left _ _
    have hcl : ∀ u ≤ s, startAt x ω u ∈ closure D := fun u hu =>
      hω u ((ENNReal.coe_le_coe.mpr hu).trans hst)
    have hcontE : Continuous fun u => measureDensity μ₁ ε (startAt x ω u) :=
      continuous_density_comp hd1 hε _
    have hcontE' : Continuous fun u => measureDensity μ₂ ε' (startAt x ω u) :=
      continuous_density_comp hd1 hε' _
    have hint : timeIntegral (fun u => Δ ψ (startAt x ω u)) s =
        -(timeIntegral (fun u => measureDensity μ₁ ε (startAt x ω u)) s -
          timeIntegral (fun u => measureDensity μ₂ ε' (startAt x ω u)) s) := by
      have h1 : timeIntegral (fun u => Δ ψ (startAt x ω u)) s =
          timeIntegral (fun u => -(measureDensity μ₁ ε (startAt x ω u) - measureDensity μ₂ ε' (startAt x ω u))) s :=
        timeIntegral_congr fun u hu => by rw [(hEq _ (hcl u hu)).2.1, hlap]
      rw [h1, ← timeIntegral_sub_fun hcontE hcontE']
      simp only [timeIntegral, intervalIntegral.integral_neg]
    have hM : dynkinProcess ψ x s ω = φ (startAt x ω s) - φ x +
        (pcafApprox μ₁ ε D (startAt x ω) t - pcafApprox μ₂ ε' D (startAt x ω) t) := by
      rw [dynkinProcess, hint, (hEq _ (hcl s le_rfl)).1, (hEq x (subset_closure hx)).1]
      have hs' : stopTimeAt (pathExitTime D) t (startAt x ω) = s := rfl
      simp only [pcafApprox, hs']
      ring
    have hLip := abs_sub_le_of_norm_gradient_le (φ := φ) (L := L) (hφ.differentiable two_ne_zero)
      (fun y => by rw [hgrad]; exact hL y) (startAt x ω s) x
    have hbound : ‖startAt x ω s - x‖ ≤ 2 * r := by
      have h1 := hcl s le_rfl
      have h2 : startAt x ω s ∈ closedBall (0 : Euc d) r :=
        closure_minimal (hsub.trans ball_subset_closedBall) isClosed_closedBall h1
      have h3 := hsub hx
      rw [mem_closedBall_zero_iff] at h2
      rw [mem_ball_zero_iff] at h3
      have := norm_sub_le (startAt x ω s) x
      linarith
    have hφb : |φ (startAt x ω s) - φ x| ≤ 2 * r * L := by
      calc _ ≤ L * ‖startAt x ω s - x‖ := hLip
        _ ≤ L * (2 * r) := mul_le_mul_of_nonneg_left hbound hL0
        _ = _ := by ring
    set N := pcafApprox μ₁ ε D (startAt x ω) t - pcafApprox μ₂ ε' D (startAt x ω) t with hN
    have hNsq : N ^ 2 ≤ 2 * dynkinProcess ψ x s ω ^ 2 + 8 * r ^ 2 * L ^ 2 := by
      have hsq : (φ (startAt x ω s) - φ x) ^ 2 ≤ (2 * r * L) ^ 2 := sq_le_sq' (abs_le.mp hφb).1
        (abs_le.mp hφb).2
      rw [hM]
      have h3 : (2 * r * L) ^ 2 = 4 * r ^ 2 * L ^ 2 := by ring
      nlinarith [sq_nonneg (2 * (φ (startAt x ω s) - φ x) + N)]
    have hZ : ENNReal.ofReal (dynkinProcess ψ x s ω ^ 2) ≤ Z₀ ω := by
      obtain ⟨T, hT⟩ := exists_nat_ge t
      refine le_iSup_of_le T (ofReal_sq_le_iSupSq (stoppedAt (dynkinProcess ψ x) τ) hT ω |>.trans' ?_)
      exact le_rfl
    calc ENNReal.ofReal (N ^ 2) ≤ ENNReal.ofReal (2 * dynkinProcess ψ x s ω ^ 2 + 8 * r ^ 2 * L ^ 2) :=
          ENNReal.ofReal_le_ofReal hNsq
      _ = 2 * ENNReal.ofReal (dynkinProcess ψ x s ω ^ 2) + ENNReal.ofReal (8 * r ^ 2 * L ^ 2) := by
          rw [ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_mul (by norm_num)]
          simp
      _ ≤ 2 * Z₀ ω + ENNReal.ofReal (8 * r ^ 2 * L ^ 2) := by
          gcongr

end Pair

/-! ### The limit of the regularisation -/

/-- `∫_0^{t ∧ τ_D(f)} (μ * ρ_ε)(f(s)) ds`. -/
noncomputable def mollPCAF (μ : Measure (Euc d)) (ε : ℝ) (D : Set (Euc d)) (f : BrownianPath d) (t : ℝ≥0) : ℝ :=
  timeIntegral (fun u => mollDens μ ε (f u)) (stopTimeAt (pathExitTime D) t f)

section Limit

variable {μ : Measure (Euc d)} [IsFiniteMeasure μ] {ρ ε : ℝ}

theorem regularizedLaplacian_sub_comm (η : ℝ) (x z : Euc d) : regularizedLaplacian d η (x - z) = regularizedLaplacian d η (z - x) := by
  unfold regularizedLaplacian
  rw [norm_sub_rev]

theorem measureDensity_mollMeasure (hε : 0 < ε) (η : ℝ) (x : Euc d) :
    measureDensity (mollMeasure μ ε) η x = ∫ z, regularizedLaplacian d η (z - x) * mollDens μ ε z := by
  unfold measureDensity
  rw [integral_mollMeasure hε]
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  simp only
  rw [smul_eq_mul, mul_comm, regularizedLaplacian_sub_comm]

/-- `A^η[(μ * ρ_ε) dx]_t → ∫_0^{t∧τ} (μ * ρ_ε)(f_s) ds` as `η → 0`. -/
theorem tendsto_pcafApprox_mollMeasure (hd : 1 ≤ d) (hε : 0 < ε) (hρ : μ (closedBall 0 ρ)ᶜ = 0) (D : Set (Euc d)) (f : BrownianPath d)
    (t : ℝ≥0) :
    Tendsto (fun k => pcafApprox (mollMeasure μ ε) (dyadicScale k) D f t) atTop (𝓝 (mollPCAF μ ε D f t)) := by
  haveI := isFiniteMeasure_mollMeasure hε hρ
  obtain ⟨M, hM0, hM⟩ := exists_mollDens_le hε hρ
  have hMabs : ∀ y, |mollDens μ ε y| ≤ M := fun y => by rw [abs_of_nonneg (mollDens_nonneg hε μ y)]; exact hM y
  have hc := continuous_mollDens μ hε
  unfold pcafApprox mollPCAF timeIntegral
  refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _ => M) ?_ ?_ intervalIntegrable_const ?_
  · refine Eventually.of_forall fun k => ?_
    have := continuous_density_comp (μ := mollMeasure μ ε) hd (dyadicScale_ne_zero k) f
    exact (this.comp continuous_real_toNNReal).aestronglyMeasurable
  · refine Eventually.of_forall fun k => ae_of_all _ fun u _ => ?_
    show ‖measureDensity (mollMeasure μ ε) (dyadicScale k) (f u.toNNReal)‖ ≤ M
    rw [measureDensity_mollMeasure hε, Real.norm_eq_abs]
    exact abs_integral_regularizedLaplacian_mul_le hd (dyadicScale_ne_zero k) hMabs _
  · refine ae_of_all _ fun u _ => ?_
    simp_rw [measureDensity_mollMeasure hε]
    exact (tendsto_integral_regularizedLaplacian_mul hd hc hMabs _).comp tendsto_dyadicScale

variable {A δ r : ℝ} {D : Set (Euc d)}

/-- **The estimate**: `E_x sup_t (A_t - ∫_0^{t∧τ_D} (μ * ρ_ε)(B_s) ds)² ≤ K ε^{2(1-δ)}`, uniformly in `x ∈ D` and in `ε`. -/
theorem exists_lintegral_sq_measurePCAF_sub_moll_le (hd : 2 ≤ d) (hρ : μ (closedBall 0 ρ)ᶜ = 0) (hA : 0 ≤ A) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (h : GlobalDecay μ A ((d : ℝ) - δ)) (hD : IsOpen D) (hsub : D ⊆ ball 0 r) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ x ∈ D, ∀ ε : ℝ, 0 < ε → ∃ Y : BrownianPath d → ℝ≥0∞, Measurable Y ∧
      ∫⁻ ω, Y ω ∂euclideanWienerLaw d ≤ ENNReal.ofReal (K * (ε ^ (1 - δ)) ^ 2) ∧
      ∀ᵐ ω ∂euclideanWienerLaw d, ∀ t : ℝ≥0, ENNReal.ofReal
        (((measurePCAF μ D (startAt x ω) t : ℝ) - mollPCAF μ ε D (startAt x ω) t) ^ 2) ≤ Y ω := by
  have hd1 : 1 ≤ d := by omega
  obtain ⟨K₀, hK₀0, hK₀⟩ := exists_norm_measureGradient_moll_sub_le hd hρ hA hδ0 hδ1 h
  refine ⟨(8 / d + 8) * r ^ 2 * K₀ ^ 2, by positivity, fun x hx ε hε => ?_⟩
  haveI := isFiniteMeasure_mollMeasure hε hρ
  have hE : (0 : ℝ) < ε ^ (1 - δ) := by positivity
  choose Z hZm hZi hZb using fun j : ℕ =>
    exists_lintegral_sq_pcafApprox_sub_le₂ hd (mollMeasure_compl hε hρ) hρ (dyadicScale_ne_zero j) (dyadicScale_ne_zero j) hD hsub hx
      (L := K₀ * ε ^ (1 - δ)) (by positivity) (fun y => hK₀ ε hε _ (dyadicScale_ne_zero j) y)
  refine ⟨fun ω => liminf (fun j => Z j ω) atTop, Measurable.liminf hZm, ?_, ?_⟩
  · refine (lintegral_liminf_le hZm).trans ?_
    refine liminf_le_of_frequently_le' (Frequently.of_forall fun j => (hZi j).trans (le_of_eq ?_))
    congr 1
    ring
  · filter_upwards [ae_tendstoUniformly_pcafApprox hd hρ hA hδ0.le hδ1 h hD hsub hx, ae_all_iff.2 hZb]
      with ω ⟨ℓ, hℓ⟩ hb t
    have hval := (measurePCAF_path_of_tendstoUniformly hd1 hℓ).1 t
    rw [hval]
    have hpt : Tendsto (fun j => pcafApprox μ (dyadicScale j) D (startAt x ω) t) atTop (𝓝 (ℓ t)) := hℓ.tendsto_at t
    have hpt' := tendsto_pcafApprox_mollMeasure hd1 hε hρ D (startAt x ω) t
    have hT : Tendsto (fun j => ENNReal.ofReal ((pcafApprox (mollMeasure μ ε) (dyadicScale j) D (startAt x ω) t -
        pcafApprox μ (dyadicScale j) D (startAt x ω) t) ^ 2)) atTop
        (𝓝 (ENNReal.ofReal ((mollPCAF μ ε D (startAt x ω) t - ℓ t) ^ 2))) :=
      ENNReal.tendsto_ofReal ((hpt'.sub hpt).pow 2)
    have hle : liminf (fun j => ENNReal.ofReal ((pcafApprox (mollMeasure μ ε) (dyadicScale j) D (startAt x ω) t -
        pcafApprox μ (dyadicScale j) D (startAt x ω) t) ^ 2)) atTop ≤ liminf (fun j => Z j ω) atTop :=
      liminf_le_liminf (Eventually.of_forall fun j => hb j t)
    rw [hT.liminf_eq] at hle
    rwa [show (ℓ t - mollPCAF μ ε D (startAt x ω) t) ^ 2 = (mollPCAF μ ε D (startAt x ω) t - ℓ t) ^ 2 by ring]

/-- **The almost sure limit along `c 2^{-k}`, uniformly in `t`.** -/
theorem ae_tendstoUniformly_mollPCAF_scaled (hd : 2 ≤ d) (hρ : μ (closedBall 0 ρ)ᶜ = 0) (hA : 0 ≤ A) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (h : GlobalDecay μ A ((d : ℝ) - δ)) (hD : IsOpen D) (hsub : D ⊆ ball 0 r) {x : Euc d} (hx : x ∈ D) {c : ℝ} (hc : 0 < c) :
    ∀ᵐ ω ∂euclideanWienerLaw d,
      TendstoUniformly (fun k t => mollPCAF μ (c * dyadicScale k) D (startAt x ω) t) (fun t => (measurePCAF μ D (startAt x ω) t : ℝ)) atTop := by
  obtain ⟨K₀, hK₀0, hK⟩ := exists_lintegral_sq_measurePCAF_sub_moll_le hd hρ hA hδ0 hδ1 h hD hsub
  set K : ℝ := K₀ * (c ^ (1 - δ)) ^ 2 with hKdef
  have hK0 : 0 ≤ K := by positivity
  set q : ℝ := (1 / 2 : ℝ) ^ (1 - δ) with hq
  have hq0 : 0 < q := by positivity
  have hq1 : q < 1 := Real.rpow_lt_one (by norm_num) (by norm_num) (by linarith)
  choose Z hZm hZi hZb using fun k : ℕ => hK x hx (c * dyadicScale k) (mul_pos hc (dyadicScale_pos k))
  set w : ℕ → ℝ≥0∞ := fun k => ENNReal.ofReal ((q⁻¹) ^ k) with hw
  have hterm : ∀ k, ∫⁻ ω, w k * Z k ω ∂euclideanWienerLaw d ≤ ENNReal.ofReal (K * q ^ k) := by
    intro k
    rw [lintegral_const_mul _ (hZm k)]
    refine (mul_le_mul_right (hZi k) _).trans (le_of_eq ?_)
    rw [hw, Real.mul_rpow hc.le (dyadicScale_pos k).le, dyadicScale_rpow]
    simp only
    rw [← ENNReal.ofReal_mul (by positivity)]
    congr 1
    have : (q⁻¹) ^ k * q ^ k = 1 := by rw [← mul_pow, inv_mul_cancel₀ hq0.ne', one_pow]
    calc (q⁻¹) ^ k * (K₀ * (c ^ (1 - δ) * q ^ k) ^ 2) = ((q⁻¹) ^ k * q ^ k) * (K₀ * (c ^ (1 - δ)) ^ 2 * q ^ k) := by ring
      _ = K * q ^ k := by rw [this, one_mul]
  have htotal : ∫⁻ ω, ∑' k, w k * Z k ω ∂euclideanWienerLaw d ≠ ⊤ := by
    rw [lintegral_tsum fun k => ((hZm k).const_mul _).aemeasurable]
    refine ne_top_of_le_ne_top ?_ (ENNReal.tsum_le_tsum hterm)
    rw [GlobalDecay.tsum_ofReal_geometric hK0 hq0.le hq1]
    exact ENNReal.ofReal_ne_top
  have hfin := ae_lt_top (Measurable.tsum fun k => (hZm k).const_mul _) htotal
  filter_upwards [hfin, ae_all_iff.2 hZb] with ω hω hbound
  have hlim := ENNReal.tendsto_atTop_zero_of_tsum_ne_top hω.ne
  obtain ⟨k₀, hk₀⟩ := eventually_atTop.mp (hlim.eventually_lt_const one_pos)
  set s : ℝ := Real.sqrt q with hs
  have hs0 : 0 ≤ s := Real.sqrt_nonneg q
  have hs1 : s < 1 := by
    rw [hs, Real.sqrt_lt' one_pos]
    simpa using hq1
  have hclose : ∀ k ≥ k₀, ∀ t, |(measurePCAF μ D (startAt x ω) t : ℝ) - mollPCAF μ (c * dyadicScale k) D (startAt x ω) t| ≤ s ^ k := by
    intro k hk t
    have h1 := hk₀ k hk
    have h2 := hbound k t
    set y := (measurePCAF μ D (startAt x ω) t : ℝ) - mollPCAF μ (c * dyadicScale k) D (startAt x ω) t with hy
    have h3 : w k * ENNReal.ofReal (y ^ 2) < 1 := (mul_le_mul_right h2 _).trans_lt h1
    have hwk : 0 < (q⁻¹) ^ k := by positivity
    rw [hw] at h3
    simp only at h3
    rw [← ENNReal.ofReal_mul hwk.le, ← ENNReal.ofReal_one, ENNReal.ofReal_lt_ofReal_iff one_pos] at h3
    have h4 : y ^ 2 ≤ q ^ k := by
      have e : (q⁻¹) ^ k * q ^ k = 1 := by rw [← mul_pow, inv_mul_cancel₀ hq0.ne', one_pow]
      by_contra hlt
      rw [not_le] at hlt
      have : (q⁻¹) ^ k * q ^ k < (q⁻¹) ^ k * y ^ 2 := mul_lt_mul_of_pos_left hlt hwk
      linarith
    have e2 : (s ^ k) ^ 2 = q ^ k := by
      rw [← pow_mul, mul_comm, pow_mul, hs, Real.sq_sqrt hq0.le]
    exact abs_le_of_sq_le_sq (by rw [e2]; exact h4) (by positivity)
  rw [Metric.tendstoUniformly_iff]
  intro η hη
  have hpow := tendsto_pow_atTop_nhds_zero_of_lt_one hs0 hs1
  filter_upwards [hpow.eventually_lt_const hη, eventually_ge_atTop k₀] with k hk1 hk2 t
  rw [Real.dist_eq]
  exact (hclose k hk2 t).trans_lt hk1

end Limit

end GMCTilings
