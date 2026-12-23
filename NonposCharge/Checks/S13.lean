import NonposCharge.Defs.S13
import HigherDimLQGMetric.Field.Bump

/-!
# Checks for the definitions of Section 13

* `ResidKernel.kapK_ne_zero`: if a function `Ψ` as in Lemma 13.1(a) exists, then `κ_K ≠ 0`; so `κ_K^{-1}` in `residHat` is not a default value.
* `ResidKernel.integral_dil`: `∫ Ψ_t = 1`, so the powers of `2` in `Ψ_t` are right.
* `exists_isCutoff`: a cutoff `ϑ₀` exists.
* `transTest_reflTest`, `smoothC_ofCont`, `contDiff_smoothC`: `smoothC ψ η` is the convolution `ψ * η`, and it is smooth.
* `dSharp_le`, `le_dSharp`: `D^♯` is the largest lsc function below `inf_F M^F`, as Definition 13.2 says.
* `EtaData.map_apply`: `D_η = D^♯_η` whenever `D^♯_η` is an extended metric.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology Set TopologicalSpace
open PositiveQMetric PositiveQMetric.S01 HigherDimLQGMetric
open HigherDimLFPP.DGZ (cbox obox)
open scoped NNReal ENNReal RealInnerProductSpace

namespace NonposCharge

variable {d : ℕ}

section Kernel

variable [NeZero d] {K : NoiseKernel d} (Ψ : ResidKernel K)

include Ψ in
omit [NeZero d] in
theorem ResidKernel.kapK_ne_zero : kapK K ≠ 0 := by
  intro h
  have h1 := Ψ.fourier 0
  simp only [cosHat, inner_zero_right, Real.cos_zero, mul_one, Ψ.integral_eq_one, residHat, h, inv_zero, zero_mul] at h1
  exact one_ne_zero h1

omit [NeZero d] in
theorem ResidKernel.integral_dil (t : ℝ) : ∫ x, Ψ.dil t x = 1 := by
  have h2 : (0 : ℝ) < (2 : ℝ) ^ t := Real.rpow_pos_of_pos (by norm_num) _
  simp only [ResidKernel.dil]
  rw [integral_const_mul, Measure.integral_comp_smul_of_nonneg volume Ψ.toFun _ (hR := h2.le), Ψ.integral_eq_one]
  simp only [finrank_euclideanSpace, Fintype.card_fin, smul_eq_mul, mul_one]
  rw [Real.rpow_mul (by norm_num), Real.rpow_natCast]
  exact mul_inv_cancel₀ (pow_pos h2 _).ne'

end Kernel

/-- A cutoff `ϑ₀` exists. -/
theorem exists_isCutoff : ∃ θ : Test d, IsCutoff θ := by
  refine ⟨⟨fun x => Real.smoothTransition (2 - 2 * ‖x‖), ?_, ?_, subset_univ _⟩, ?_⟩
  · rw [contDiff_iff_contDiffAt]
    intro x
    by_cases hx : x = 0
    · subst hx
      refine (contDiffAt_const (c := (1 : ℝ))).congr_of_eventuallyEq ?_
      filter_upwards [Metric.ball_mem_nhds (0 : Space d) (by norm_num : (0 : ℝ) < 1 / 2)] with y hy
      rw [mem_ball_zero_iff] at hy
      exact Real.smoothTransition.one_of_one_le (by linarith)
    · exact Real.smoothTransition.contDiffAt.comp x
        (contDiffAt_const.sub (contDiffAt_const.mul (contDiffAt_norm ℝ hx)))
  · refine HasCompactSupport.intro (isCompact_closedBall (0 : Space d) 1) fun x hx => ?_
    rw [mem_closedBall_zero_iff, not_le] at hx
    exact Real.smoothTransition.zero_of_nonpos (by linarith)
  · exact
    { radial := fun x y h => by change Real.smoothTransition _ = Real.smoothTransition _; rw [h]
      mem_Icc := fun x => ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
      one := fun x hx => Real.smoothTransition.one_of_one_le (by linarith)
      zero := fun x hx => Real.smoothTransition.zero_of_nonpos (by linarith) }

theorem transTest_reflTest (ψ : Test d) (x y : Space d) : transTest (reflTest ψ) x y = ψ (x - y) := by
  change ψ (-(y - x)) = _
  rw [neg_sub]

theorem smoothC_ofCont (ψ : Test d) (f : C(Space d, ℝ)) (x : Space d) :
    smoothC ψ (ofCont f) x = ∫ y, ψ (x - y) * f y := by
  change ofCont f (transTest (reflTest ψ) x) = _
  rw [ofCont_apply]
  simp only [transTest_reflTest]

theorem contDiff_smoothC (ψ : Test d) (η : Distribution d) : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (smoothC ψ η) :=
  contDiff_pair_transTest η _

/-- `D^♯ ≤ inf_F M^F`. -/
theorem dSharp_le (M : FamLSC d) (p : Space d × Space d) : dSharp M p ≤ famInf M p := by
  refine iSup₂_le fun r hr => le_iInf fun F => le_iInf₂ fun h₁ h₂ => ?_
  exact iInf_le_of_le F (iInf_le_of_le (⟨p.1, h₁⟩, ⟨p.2, h₂⟩)
    (iInf₂_le (HigherDimLFPP.DGZ.mem_obox_self _ hr) (HigherDimLFPP.DGZ.mem_obox_self _ hr)))

/-- Every lsc function below `inf_F M^F` is below `D^♯`. -/
theorem le_dSharp (M : FamLSC d) {g : Space d × Space d → ℝ≥0∞} (hg : LowerSemicontinuous g) (h : g ≤ famInf M)
    (p : Space d × Space d) : g p ≤ dSharp M p := by
  refine le_of_forall_lt fun c hc => ?_
  obtain ⟨c', hc1, hc2⟩ := exists_between hc
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1 (hg p c' hc2)
  obtain ⟨r, hr, hsub⟩ : ∃ r : ℝ, 0 < r ∧ ∀ x y : Space d, y ∈ obox x r → dist y x < ε := by
    have hu : UniformContinuous fun y : Fin d → ℝ => (WithLp.toLp 2 y : Space d) :=
      (EuclideanSpace.equiv (Fin d) ℝ).symm.toContinuousLinearMap.uniformContinuous
    obtain ⟨r, hr, h⟩ := Metric.uniformContinuous_iff.1 hu ε hε
    exact ⟨r, hr, fun x y hy => h (a := WithLp.ofLp y) (b := WithLp.ofLp x) ((dist_pi_lt_iff hr).2 fun i => hy i)⟩
  refine hc1.trans_le (le_iSup₂_of_le r hr (le_iInf fun F => le_iInf fun q => le_iInf₂ fun h₁ h₂ => ?_))
  have hq : dist (((q.1 : Space d), (q.2 : Space d)) : Space d × Space d) p < ε :=
    max_lt (hsub _ _ h₁) (hsub _ _ h₂)
  refine (hball hq).le.trans ((h _).trans ?_)
  exact iInf_le_of_le F (iInf₂_le q.1.2 q.2.2)

theorem EtaData.map_apply [NeZero d] {K : NoiseKernel d} (A : EtaData K) (ξ : ℝ) (η : Distribution d)
    (h : SupercriticalLQGUniqueness.IsExtMetric (dSharp (lowerLim (A.fam ξ η)) : Space d × Space d → ℝ≥0∞))
    (p : Space d × Space d) : A.map ξ η p = dSharp (lowerLim (A.fam ξ η)) p := by
  have h1 : A.map ξ η = ⟨dSharp (lowerLim (A.fam ξ η)), h, (dSharp (lowerLim (A.fam ξ η))).2⟩ := dite_eq_left h
  rw [h1]

end NonposCharge
