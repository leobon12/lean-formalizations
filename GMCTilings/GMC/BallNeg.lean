import GMCTilings.GMC.NegLimit
import HigherDimLQGMetric.Sphere.Scaling

/-!
# Lemma 3.A(b): the negative moment of a ball mass

By (D1) and the recentring law `IsNormalizedLGF.map_affineComp_sub_sphereAvg`,
`μ_{H,β}(B̄(z,ϱ)) = ϱ^{d+β²/2} e^{β H_ϱ(z)} μ_{H^{z,ϱ},β}(B̄(0,1))` with `H^{z,ϱ}` of the law of `H`. Then Cauchy–Schwarz, Lemma 4.E and the variance of the sphere average.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Filter Topology Set Metric
open scoped ENNReal

namespace GMCTilings

open HigherDimLQGMetric
open HigherDimLFPP (Rd)

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {h : Ω → DistRd d}

/-- The exponential moment of a sphere average. -/
theorem IsNormalizedLGF.lintegral_exp_sphereAvg_le (hd : 2 ≤ d) (hh : IsNormalizedLGF h P) (t : ℝ) {R ϱ : ℝ} {z : Rd d}
    (hz : ‖z‖ ≤ R) (hϱ : 0 < ϱ) (hϱ1 : ϱ ≤ 1) :
    ∫⁻ ω, ENNReal.ofReal (Real.exp (t * sphereAvg (h ω) ϱ z)) ∂P ≤
      ENNReal.ofReal (Real.exp (t ^ 2 / 2 * (Real.log (1 / ϱ) + (2 * sphEnergy d + 2 * Real.log (R + 2))))) := by
  have := hh.1.gaussian.isProbabilityMeasure
  let p : SphPt d := ⟨0, ϱ, z, le_rfl, hϱ⟩
  let q : SphPt d := ⟨0, 1, 0, le_rfl, one_pos⟩
  set X : Ω → ℝ := fun ω => sphereAvg (h ω) ϱ z - sphereAvg (h ω) 1 0 with hX
  have hG : HasGaussianLaw X P := by
    have := (hh.1.isGaussianProcess_sphIncProc hd).hasGaussianLaw_eval (.inl (p, q))
    refine this.congr (ae_of_all _ fun ω => ?_)
    simp [sphIncProc, sphProc_zero, p, q, hX]
  have hmean : ∫ ω, X ω ∂P = 0 := by
    have := hh.1.integral_sphIncProc hd (.inl (p, q))
    simpa [sphIncProc, sphProc_zero, p, q, hX] using this
  have hvar := hh.1.variance_sphereAvg_sub_le_log hd hϱ one_pos z 0
  have hL : HasLaw X (gaussianReal 0 (Var[X; P]).toNNReal) P :=
    ⟨hG.aemeasurable, by rw [hG.map_eq_gaussianReal, hmean]⟩
  have hmgf := mgf_gaussianReal hL t
  unfold mgf at hmgf
  rw [Real.coe_toNNReal _ (variance_nonneg _ _)] at hmgf
  have hae : ∀ᵐ ω ∂P, sphereAvg (h ω) ϱ z = X ω := by
    filter_upwards [hh.2] with ω hω
    simp only [hX, hω, sub_zero]
  have hi : Integrable (fun ω => Real.exp (t * X ω)) P := by
    have h1 : Integrable (fun x : ℝ => Real.exp (t * x)) (gaussianReal 0 (Var[X; P]).toNNReal) :=
      integrable_exp_mul_gaussianReal t
    rw [← hL.map_eq] at h1
    exact (integrable_map_measure (by fun_prop) hG.aemeasurable).1 h1
  calc ∫⁻ ω, ENNReal.ofReal (Real.exp (t * sphereAvg (h ω) ϱ z)) ∂P
      = ∫⁻ ω, ENNReal.ofReal (Real.exp (t * X ω)) ∂P := lintegral_congr_ae (by
        filter_upwards [hae] with ω hω
        rw [hω])
    _ = ENNReal.ofReal (∫ ω, Real.exp (t * X ω) ∂P) :=
        (ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun _ => (Real.exp_pos _).le)).symm
    _ ≤ _ := by
        refine ENNReal.ofReal_le_ofReal ?_
        have hmgf' : ∫ ω, Real.exp (t * X ω) ∂P = Real.exp (0 * t + Var[X; P] * t ^ 2 / 2) := hmgf
        rw [hmgf']
        refine Real.exp_le_exp.2 ?_
        have hlogs : Real.log (‖z - 0‖ / 1 + ϱ / 1 + 1) ≤ Real.log (R + 2) := by
          refine Real.log_le_log (by positivity) ?_
          simp only [sub_zero, div_one]
          linarith
        have hv : Var[X; P] ≤ Real.log (1 / ϱ) + (2 * sphEnergy d + 2 * Real.log (R + 2)) := by
          refine hvar.trans ?_
          linarith
        have ht2 : 0 ≤ t ^ 2 / 2 := by positivity
        calc 0 * t + Var[X; P] * t ^ 2 / 2 = t ^ 2 / 2 * Var[X; P] := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_left hv ht2

/-- `ofReal ∫ φ dμ ≤ μ(S)` for `0 ≤ φ ≤ 1_S`. -/
theorem ofReal_integral_le_measure {μ : Measure (Rd d)} [IsLocallyFiniteMeasure μ] {φ : Rd d → ℝ} (hφ : Continuous φ)
    (hφc : HasCompactSupport φ) (hφ0 : ∀ x, 0 ≤ φ x) (hφ1 : ∀ x, φ x ≤ 1) {S : Set (Rd d)} (hS : MeasurableSet S)
    (hsub : tsupport φ ⊆ S) : ENNReal.ofReal (∫ x, φ x ∂μ) ≤ μ S := by
  have hi : Integrable φ μ := hφ.integrable_of_hasCompactSupport hφc
  rw [ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ hφ0), ← lintegral_indicator_one hS]
  refine lintegral_mono fun x => ?_
  by_cases hx : x ∈ S
  · rw [indicator_of_mem hx]
    simpa using ENNReal.ofReal_le_one.2 (hφ1 x)
  · have hxs : x ∉ tsupport φ := fun h' => hx (hsub h')
    simp [image_eq_zero_of_notMem_tsupport hxs]

/-- **Lemma 3.A(b).** -/
theorem IsNormalizedLGF.exists_lintegral_gmc_closedBall_inv_le (hd : 3 ≤ d) (hh : IsNormalizedLGF h P) {β : ℝ} (hβ : β ^ 2 < 1)
    (R : ℝ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ z : Rd d, ‖z‖ ≤ R → ∀ ϱ, 0 < ϱ → ϱ ≤ 1 →
      ∫⁻ ω, (gmc β (h ω) (closedBall z ϱ))⁻¹ ∂P ≤ ENNReal.ofReal (C * ϱ ^ (-((d : ℝ) + 3 * β ^ 2 / 2))) := by
  have hd1 : 1 ≤ d := by omega
  have hd2 : 2 ≤ d := by omega
  have hdR : (3 : ℝ) ≤ d := by exact_mod_cast hd
  have hC := IsNormalizedLGF.isCovField hd2 hh
  have := hC.isProb
  have hβ2 : β ^ 2 + 2 < d := by linarith
  have h2β : 2 * β ^ 2 < d := by linarith
  have hβ0 : 0 ≤ β ^ 2 := sq_nonneg β
  -- the cutoff at scale one
  obtain ⟨φ, hφ, hφc, hφU, hφ1, hφr⟩ := exists_cutoff (U := ball (0 : Rd d) 1) (K := closedBall 0 (1 / 2)) isOpen_ball
    (isCompact_closedBall _ _) (closedBall_subset_ball (by norm_num))
  have hφz : φ 0 ≠ 0 := by
    rw [hφ1 0 (by simp)]
    exact one_ne_zero
  have hpφ : 0 < ∫ x, φ x := Continuous.integral_pos_of_hasCompactSupport_nonneg_nonzero hφ hφc (fun x => (hφr x).1) hφz
  have hA := hC.lintegral_integral_gmc_rpow_neg_ne_top hd hβ2 h2β hφ hφc (fun x => (hφr x).1) hpφ (q := 2) two_pos
  set A := ∫⁻ ω, ENNReal.ofReal (∫ x, φ x ∂(gmc β (h ω))) ^ (-(2 : ℝ)) ∂P with hAdef
  -- the second moment of the inverse mass of the unit ball
  let m₀ : DistRd d → ℝ≥0∞ := fun g => (gmc β g (closedBall 0 1))⁻¹
  have hm₀ : Measurable m₀ :=
    ((Measure.measurable_coe measurableSet_closedBall).comp (measurable_gmc β)).inv
  have hY2 : ∫⁻ ω, m₀ (h ω) ^ (2 : ℝ) ∂P ≤ A := by
    refine lintegral_mono fun ω => ?_
    have := isLocallyFiniteMeasure_gmc β (h ω)
    have h1 := ofReal_integral_le_measure (μ := gmc β (h ω)) hφ hφc (fun x => (hφr x).1) (fun x => (hφr x).2)
      (measurableSet_closedBall (x := (0 : Rd d)) (ε := 1)) (hφU.trans ball_subset_closedBall)
    rw [ENNReal.rpow_neg]
    simp only [m₀]
    rw [ENNReal.inv_rpow]
    exact ENNReal.inv_le_inv.2 (ENNReal.rpow_le_rpow h1 (by norm_num))
  set K := 2 * sphEnergy d + 2 * Real.log (R + 2) with hK
  set E := Real.exp (2 * β ^ 2 * K) with hE
  refine ⟨Real.sqrt E * (A ^ (1 / 2 : ℝ)).toReal, by positivity, fun z hz ϱ hϱ hϱ1 => ?_⟩
  -- the recentred field
  let T : Ω → DistRd d := fun ω => HigherDimLQGMetric.addConst (affineComp ϱ z (h ω)) (-sphereAvg (h ω) ϱ z)
  have hTm : Measurable T :=
    Measurable.addConst (Measurable.affineComp hh.1.measurable ϱ z) ((measurable_sphereAvg_left ϱ z).comp hh.1.measurable).neg
  have hlaw := hh.map_affineComp_sub_sphereAvg hd2 hϱ z
  have hYT : ∫⁻ ω, m₀ (T ω) ^ (2 : ℝ) ∂P ≤ A := by
    have e1 : ∫⁻ ω, m₀ (T ω) ^ (2 : ℝ) ∂P = ∫⁻ g, m₀ g ^ (2 : ℝ) ∂(P.map T) :=
      (lintegral_map (hm₀.pow_const _) hTm).symm
    have e2 : ∫⁻ g, m₀ g ^ (2 : ℝ) ∂(P.map h) = ∫⁻ ω, m₀ (h ω) ^ (2 : ℝ) ∂P :=
      lintegral_map (hm₀.pow_const _) hh.1.measurable
    rw [e1]
    have e3 : P.map T = P.map h := hlaw
    rw [e3, e2]
    exact hY2
  -- the identity
  set s := ϱ ^ (-(β ^ 2 / 2) - (d : ℝ)) with hs
  have hspos : 0 < s := Real.rpow_pos_of_pos hϱ _
  let c : Ω → ℝ≥0∞ := fun ω => ENNReal.ofReal (s * Real.exp ((-β) * sphereAvg (h ω) ϱ z))
  have hc1 : ∀ ω, c ω ≠ 0 := fun ω => by
    simp only [c, ne_eq, ENNReal.ofReal_eq_zero, not_le]
    positivity
  have hc2 : ∀ ω, c ω ≠ ⊤ := fun ω => ENNReal.ofReal_ne_top
  have hex := hC.ae_exists_isGMCLimit hd hβ2
  have hid : ∀ᵐ ω ∂P, (gmc β (h ω) (closedBall z ϱ))⁻¹ = c ω * m₀ (T ω) := by
    filter_upwards [hex] with ω hω
    have hmove := isGMCLimit_coneMove (Q := 0) z hϱ (-sphereAvg (h ω) ϱ z) (h ω) hω
    have hT : GMCTilings.coneMove 0 z ϱ (-sphereAvg (h ω) ϱ z) (h ω) = T ω := by
      simp only [GMCTilings.coneMove, T, zero_mul, zero_add]
    rw [hT] at hmove
    have hgm := gmc_eq_of_isGMCLimit hmove
    have hmeas : Measurable fun x : Rd d => ϱ⁻¹ • (x - z) := (continuous_dilate ϱ z).measurable
    have hpre : (fun x : Rd d => ϱ⁻¹ • (x - z)) ⁻¹' closedBall 0 1 = closedBall z ϱ := by
      ext x
      rw [mem_preimage, mem_closedBall_zero_iff, mem_closedBall, dist_eq_norm, norm_smul, norm_inv,
        Real.norm_of_nonneg hϱ.le, inv_mul_le_iff₀ hϱ, mul_one]
    have hm : gmc β (T ω) (closedBall 0 1) = c ω * gmc β (h ω) (closedBall z ϱ) := by
      have e : Real.exp (β * -sphereAvg (h ω) ϱ z) * ϱ ^ (β * 0 - β ^ 2 / 2 - (d : ℝ)) = s * Real.exp ((-β) * sphereAvg (h ω) ϱ z) := by
        rw [hs, mul_zero, zero_sub, mul_comm]
        congr 2
        ring
      rw [hgm, Measure.smul_apply, Measure.map_apply hmeas measurableSet_closedBall, hpre, smul_eq_mul, e]
    simp only [m₀]
    rw [hm, ENNReal.mul_inv (Or.inl (hc1 ω)) (Or.inl (hc2 ω)), ← mul_assoc, ENNReal.mul_inv_cancel (hc1 ω) (hc2 ω), one_mul]
  -- Cauchy–Schwarz
  have hcm : AEMeasurable c P := by
    refine Measurable.aemeasurable ?_
    refine ENNReal.measurable_ofReal.comp (measurable_const.mul ?_)
    exact (((measurable_sphereAvg_left ϱ z).comp hh.1.measurable).const_mul (-β)).exp
  have hYm : AEMeasurable (fun ω => m₀ (T ω)) P := (hm₀.comp hTm).aemeasurable
  have hCS := ENNReal.lintegral_mul_le_Lp_mul_Lq P (p := 2) (q := 2) Real.HolderConjugate.two_two hcm hYm
  have hsq : ∀ ω, c ω ^ (2 : ℝ) = ENNReal.ofReal (s ^ 2) * ENNReal.ofReal (Real.exp ((-(2 * β)) * sphereAvg (h ω) ϱ z)) := by
    intro ω
    simp only [c]
    rw [ENNReal.rpow_two, ← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_mul (by positivity), mul_pow,
      ← Real.exp_nat_mul]
    congr 3
    push_cast
    ring
  have hcint : ∫⁻ ω, c ω ^ (2 : ℝ) ∂P ≤ ENNReal.ofReal (s ^ 2 * (E * ϱ ^ (-(2 * β ^ 2)))) := by
    simp_rw [hsq]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ENNReal.ofReal_mul (by positivity)]
    refine mul_le_mul_right ?_ _
    refine (IsNormalizedLGF.lintegral_exp_sphereAvg_le hd2 hh (-(2 * β)) hz hϱ hϱ1).trans (ENNReal.ofReal_le_ofReal (le_of_eq ?_))
    rw [hE, Real.rpow_def_of_pos hϱ, ← Real.exp_add]
    congr 1
    rw [one_div, Real.log_inv, ← hK]
    ring
  calc ∫⁻ ω, (gmc β (h ω) (closedBall z ϱ))⁻¹ ∂P = ∫⁻ ω, c ω * m₀ (T ω) ∂P := lintegral_congr_ae hid
    _ ≤ (∫⁻ ω, c ω ^ (2 : ℝ) ∂P) ^ (1 / 2 : ℝ) * (∫⁻ ω, m₀ (T ω) ^ (2 : ℝ) ∂P) ^ (1 / 2 : ℝ) := hCS
    _ ≤ (ENNReal.ofReal (s ^ 2 * (E * ϱ ^ (-(2 * β ^ 2))))) ^ (1 / 2 : ℝ) * A ^ (1 / 2 : ℝ) :=
        mul_le_mul' (ENNReal.rpow_le_rpow hcint (by norm_num)) (ENNReal.rpow_le_rpow hYT (by norm_num))
    _ = ENNReal.ofReal (Real.sqrt E * ϱ ^ (-((d : ℝ) + 3 * β ^ 2 / 2))) * A ^ (1 / 2 : ℝ) := by
        congr 1
        have hprod : 0 ≤ s ^ 2 * (E * ϱ ^ (-(2 * β ^ 2))) := by positivity
        rw [ENNReal.ofReal_rpow_of_nonneg hprod (by norm_num), ← Real.sqrt_eq_rpow]
        congr 1
        have e1 : s ^ 2 * (E * ϱ ^ (-(2 * β ^ 2))) = (s * ϱ ^ (-β ^ 2)) ^ 2 * E := by
          rw [mul_pow, ← Real.rpow_natCast (ϱ ^ (-β ^ 2)) 2, ← Real.rpow_mul hϱ.le]
          push_cast
          have e4 : -β ^ 2 * 2 = -(2 * β ^ 2) := by ring
          rw [e4]
          ring
        rw [e1, Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity), mul_comm]
        congr 1
        rw [hs, ← Real.rpow_add hϱ]
        congr 1
        ring
    _ = _ := by
        have hAne : A ^ (1 / 2 : ℝ) ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg (by norm_num) hA
        conv_lhs => rw [← ENNReal.ofReal_toReal hAne]
        rw [← ENNReal.ofReal_mul (by positivity)]
        congr 1
        ring

end GMCTilings
