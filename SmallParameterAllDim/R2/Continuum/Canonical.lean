import SmallParameterAllDim.R2.Continuum.PinBridge
import SmallParameterAllDim.Planar.Main
import GaussianLQG.Uniform.Limit
import GaussianLQG.Uniform.Star
import GaussianLQG.Uniform.Holder.Done
import GaussianLQG.LQG.Bridge.Exists
import GaussianLQG.LQG.Localization.Measurability
import ConformalDimension.Planar.Strong
import HigherDimLQGContinuity.Norm.Rho
import HigherDimLQGMetric.Metric.WeylAxioms

/-!
# Every planar strong metric, mean-log normalized, through GaussianLQG's canonical metric (packet RB-FAT2, part 2)

* `canon γ`: a canonical γ-LQG metric of GaussianLQG (`IsCanonicalLQGMetric`, the Gwynne–Miller LFPP limit with the
  crossing-median normalization `𝔞_ε`), for every `γ ∈ (0, 2)`; `uniformMomentInput_canon`: GaussianLQG's uniform moments
  (S6) for this family (`uniformMomentInput_of_lfppUniformMoments` + `StarBound.exists_lfppUniformMoments` +
  `Uniform.ifaceHolderMomentU_holds`).
* `canonR γ = transport (canon γ)` on `ℝ²` (ConformalDimension), strong at `(ξ_γ, distExp 2 ξ_γ)`.
* `ae_canonR_eq`: under `normLGFLaw 2`, `canonR γ g = e^{ξ_γ X(g)} · canon γ (pinG g)` (transported), with the Gaussian
  `X = pinX` and `pinG ∼ normGFFLaw` (`PinBridge`).
* `rho_repr`: for small `γ` and **every** strong `E` at `ξ_γ` (identified with `canonR γ` up to a deterministic constant by
  `planar_eq_smul_transport_distExp`), `log E(0, e₁)` is integrable and
  `ρ^E_g(x, y) = e^{ξ_γ X(g) - L} canon γ (pinG g)(x̄, ȳ)` a.s., with a deterministic `L` bounded uniformly in `γ`: the
  conversion from the crossing-median normalization to the mean-log normalization.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal

namespace SmallParameterAllDim.R2.Continuum

open HigherDimLFPP (Rd e₁ cToR2)
open HigherDimLQGMetric (DistRd ContMetric normLGFLaw IsStrongExpMetric distExp)
open ConformalDimension.Planar (ofR2 toR2 transport toR2Metric)
open HigherDimLQGContinuity (rho logMean)

/-! ## The canonical family -/

/-- `γ` clipped into `(0, 2)` (junk value `1` outside). -/
def gclip (γ : ℝ) : ℝ := if 0 < γ ∧ γ < 2 then γ else 1

theorem gclip_mem (γ : ℝ) : 0 < gclip γ ∧ gclip γ < 2 := by
  unfold gclip; split_ifs with h
  · exact h
  · norm_num

theorem gclip_of_mem {γ : ℝ} (h0 : 0 < γ) (h2 : γ < 2) : gclip γ = γ := by
  unfold gclip; rw [ite_eq_left_iff.2 (fun h => absurd ⟨h0, h2⟩ h)]

/-- A canonical γ-LQG metric (GaussianLQG `IsCanonicalLQGMetric`) for every `γ ∈ (0, 2)`. -/
def canon (γ : ℝ) : LQGMetric.DistC → LQGMetric.ContMetric :=
  (GaussianLQG.exists_isCanonicalLQGMetric (gclip_mem γ).1 (gclip_mem γ).2).choose

theorem canon_spec {γ : ℝ} (h0 : 0 < γ) (h2 : γ < 2) : GaussianLQG.IsCanonicalLQGMetric γ (canon γ) := by
  have := (GaussianLQG.exists_isCanonicalLQGMetric (gclip_mem γ).1 (gclip_mem γ).2).choose_spec
  change GaussianLQG.IsCanonicalLQGMetric (gclip γ) (canon γ) at this
  rwa [gclip_of_mem h0 h2] at this

/-- **GaussianLQG's uniform moments (S6) for the canonical family.** -/
theorem uniformMomentInput_canon : GaussianLQG.UniformMomentInput canon := by
  obtain ⟨c, hc, hstar⟩ := GaussianLQG.StarBound.exists_lfppUniformMoments
    GaussianLQG.Uniform.ifaceHolderMomentU_holds
  exact GaussianLQG.uniformMomentInput_of_lfppUniformMoments c hc hstar canon fun γ h0 h2 => canon_spec h0 h2

/-- The transported canonical metric on `ℝ²`. -/
def canonR (γ : ℝ) : DistRd 2 → ContMetric 2 := transport (canon γ)

theorem canonR_strong {γ : ℝ} (h0 : 0 < γ) (h2 : γ < 2) :
    IsStrongExpMetric 2 (LQGMetric.xiGamma γ) (distExp 2 (LQGMetric.xiGamma γ)) (canonR γ) := by
  have h := ConformalDimension.Planar.isStrongExpMetric_transport (canon_spec h0 h2).1
  rw [SmallParameterAllDim.distExp_two_xiGamma γ h0 h2]
  simpa [canonR] using h

theorem measurable_canon {γ : ℝ} (h0 : 0 < γ) (h2 : γ < 2) : Measurable (canon γ) :=
  (canon_spec h0 h2).1.measurable

/-- **The pin factorization.** Under `normLGFLaw 2`, a.s. for all `x, y`:
`canonR γ g (x, y) = e^{ξ_γ X(g)} canon γ (pinG g)(x̄, ȳ)`, with `x̄ = cToR2⁻¹ x`. -/
theorem ae_canonR_eq {γ : ℝ} (h0 : 0 < γ) (h2 : γ < 2) :
    ∀ᵐ g ∂(normLGFLaw 2), ∀ x y : Rd 2,
      (canonR γ g).1 (x, y) =
        Real.exp (LQGMetric.xiGamma γ * pinX g) * (canon γ (pinG g)).1 (cToR2.symm x, cToR2.symm y) := by
  have hN := HigherDimLQGMetric.normLGFLaw_spec_holds 2 le_rfl
  have hlgf : HigherDimLQGMetric.IsLGFPlusCont (fun g : DistRd 2 => g) (normLGFLaw 2) :=
    hN.2.1.1.isLGFPlusCont
  filter_upwards [(canonR_strong h0 h2).ae_apply_addFun_const hlgf] with g hg x y
  have h1 := hg (-pinX g) x y
  rw [HigherDimLQGMetric.addFun_const] at h1
  have h3 : canonR γ (HigherDimLQGMetric.addConst g (-pinX g)) = toR2Metric (canon γ (pinG g)) := by
    rw [canonR, ConformalDimension.Planar.transport_apply, ConformalDimension.Planar.ofR2_addConst]
    rfl
  rw [h3, ConformalDimension.Planar.toR2Metric_apply] at h1
  rw [h1, ← mul_assoc, ← Real.exp_add]
  ring_nf
  simp

/-! ## The log moment of the canonical unit distance -/

theorem canon_pos (D : LQGMetric.ContMetric) : 0 < D.1 (0, 1) := by
  have h := (toR2Metric D).apply_pos (HigherDimLQGContinuity.p2_zero_ne_e₁ (d := 2) (by norm_num))
  rwa [ConformalDimension.Planar.toR2Metric_apply, map_zero, HigherDimLFPP.cToR2_symm_e₁] at h

theorem abs_log_le_add_inv {a : ℝ} (ha : 0 < a) : |Real.log a| ≤ a + a⁻¹ := by
  have h1 : Real.log a ≤ a := (Real.log_le_sub_one_of_pos ha).trans (by linarith)
  have h2 : -Real.log a ≤ a⁻¹ := by
    rw [← Real.log_inv]
    exact (Real.log_le_sub_one_of_pos (inv_pos.2 ha)).trans (by linarith)
  have h3 : 0 < a⁻¹ := inv_pos.2 ha
  rw [abs_le]; constructor <;> linarith

/-- For the unit pair `(0, 1)` of `ℂ`: `|log D(0,1)| ≤ A(B̄₁) + I(B̄₁, 1)⁻¹`. -/
theorem ofReal_abs_log_le (D : LQGMetric.ContMetric) :
    ENNReal.ofReal |Real.log (D.1 (0, 1))| ≤
      GaussianLQG.holderConst D.1 (Metric.closedBall 0 1) +
        (GaussianLQG.sepInf D.1 (Metric.closedBall 0 1) 1)⁻¹ := by
  have hpos : 0 < D.1 (0, 1) := canon_pos D
  have h0 : (0 : ℂ) ∈ Metric.closedBall (0 : ℂ) 1 := Metric.mem_closedBall_self zero_le_one
  have h1 : (1 : ℂ) ∈ Metric.closedBall (0 : ℂ) 1 := by simp
  have hA : ENNReal.ofReal (D.1 (0, 1)) ≤ GaussianLQG.holderConst D.1 (Metric.closedBall 0 1) := by
    unfold GaussianLQG.holderConst
    refine le_iSup₂_of_le (0 : ℂ) h0 (le_iSup₂_of_le (1 : ℂ) h1 (le_iSup_of_le (by norm_num) ?_))
    simp
  have hI : GaussianLQG.sepInf D.1 (Metric.closedBall 0 1) 1 ≤ ENNReal.ofReal (D.1 (0, 1)) := by
    unfold GaussianLQG.sepInf
    exact iInf₂_le_of_le (0 : ℂ) h0 (iInf₂_le_of_le (1 : ℂ) h1 (iInf_le_of_le (by simp) le_rfl))
  calc ENNReal.ofReal |Real.log (D.1 (0, 1))| ≤ ENNReal.ofReal (D.1 (0, 1) + (D.1 (0, 1))⁻¹) :=
        ENNReal.ofReal_le_ofReal (abs_log_le_add_inv hpos)
    _ = ENNReal.ofReal (D.1 (0, 1)) + (ENNReal.ofReal (D.1 (0, 1)))⁻¹ := by
        rw [ENNReal.ofReal_add hpos.le (inv_nonneg.2 hpos.le), ENNReal.ofReal_inv_of_pos hpos]
    _ ≤ _ := add_le_add hA (ENNReal.inv_le_inv.2 hI)

theorem isProbabilityMeasure_normGFFLaw : IsProbabilityMeasure LQGMetric.normGFFLaw := by
  rw [← map_pinG]
  exact (Measure.isProbabilityMeasure_map_iff measurable_pinG.aemeasurable).2 inferInstance

/-- **Uniform log moment of the canonical unit distance** under `normGFFLaw`. -/
theorem log_moment_canon :
    ∃ γ₁ : ℝ, 0 < γ₁ ∧ γ₁ < 2 ∧ ∃ M : ℝ, 0 ≤ M ∧ ∀ γ ∈ Ioc (0 : ℝ) γ₁,
      Integrable (fun h => Real.log ((canon γ h).1 (0, 1))) LQGMetric.normGFFLaw ∧
      |∫ h, Real.log ((canon γ h).1 (0, 1)) ∂LQGMetric.normGFFLaw| ≤ M := by
  have := isProbabilityMeasure_normGFFLaw
  obtain ⟨γp, hγp, H⟩ := uniformMomentInput_canon 1 le_rfl
  obtain ⟨C, hC, HC⟩ := H (Metric.closedBall 0 1) (isCompact_closedBall _ _) 1 one_pos
  refine ⟨min γp 1, lt_min hγp one_pos, (min_le_right _ _).trans_lt (by norm_num), (C + C).toReal,
    ENNReal.toReal_nonneg, fun γ hγ => ?_⟩
  have hγ0 : 0 < γ := hγ.1
  have hγ2 : γ < 2 := hγ.2.trans_lt ((min_le_right _ _).trans_lt (by norm_num))
  obtain ⟨hA, hI⟩ := HC γ ⟨hγ0, hγ.2.trans (min_le_left _ _)⟩
  simp only [ENNReal.rpow_one] at hA hI
  have hmeas : Measurable fun h => Real.log ((canon γ h).1 (0, 1)) :=
    Real.measurable_log.comp ((ContinuousMap.measurable_eval _).comp
      (measurable_subtype_coe.comp (measurable_canon hγ0 hγ2)))
  have hbound : ∫⁻ h, ENNReal.ofReal |Real.log ((canon γ h).1 (0, 1))| ∂LQGMetric.normGFFLaw ≤ C + C := by
    calc ∫⁻ h, ENNReal.ofReal |Real.log ((canon γ h).1 (0, 1))| ∂LQGMetric.normGFFLaw
        ≤ ∫⁻ h, (GaussianLQG.holderConst (canon γ h).1 (Metric.closedBall 0 1) +
            (GaussianLQG.sepInf (canon γ h).1 (Metric.closedBall 0 1) 1)⁻¹) ∂LQGMetric.normGFFLaw :=
          lintegral_mono fun h => ofReal_abs_log_le _
      _ = (∫⁻ h, GaussianLQG.holderConst (canon γ h).1 (Metric.closedBall 0 1) ∂LQGMetric.normGFFLaw) +
            ∫⁻ h, (GaussianLQG.sepInf (canon γ h).1 (Metric.closedBall 0 1) 1)⁻¹ ∂LQGMetric.normGFFLaw :=
          lintegral_add_left ((GaussianLQG.measurable_holderConst_contMetric _).comp
            (measurable_canon hγ0 hγ2)) _
      _ ≤ C + C := add_le_add hA hI
  have hfin : HasFiniteIntegral (fun h => Real.log ((canon γ h).1 (0, 1))) LQGMetric.normGFFLaw := by
    rw [hasFiniteIntegral_iff_norm]
    simp only [Real.norm_eq_abs]
    exact hbound.trans_lt (ENNReal.add_lt_top.2 ⟨hC.lt_top, hC.lt_top⟩)
  have hint : Integrable (fun h => Real.log ((canon γ h).1 (0, 1))) LQGMetric.normGFFLaw :=
    ⟨hmeas.aestronglyMeasurable, hfin⟩
  refine ⟨hint, ?_⟩
  calc |∫ h, Real.log ((canon γ h).1 (0, 1)) ∂LQGMetric.normGFFLaw|
      ≤ ∫ h, |Real.log ((canon γ h).1 (0, 1))| ∂LQGMetric.normGFFLaw := abs_integral_le_integral_abs
    _ = (∫⁻ h, ENNReal.ofReal |Real.log ((canon γ h).1 (0, 1))| ∂LQGMetric.normGFFLaw).toReal := by
        rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ => abs_nonneg _)
          hint.abs.aestronglyMeasurable]
    _ ≤ (C + C).toReal :=
        ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨hC, hC⟩) hbound

/-! ## Mean-log normalization of every planar strong metric -/

theorem integrable_pinX : Integrable pinX (normLGFLaw 2) := by
  refine ((integral_exp_mul_pinX 1).1.add (integral_exp_mul_pinX (-1)).1).mono'
    measurable_pinX.aestronglyMeasurable (ae_of_all _ fun g => ?_)
  rw [Real.norm_eq_abs]
  simp only [Pi.add_apply, one_mul, neg_one_mul]
  have h1 := Real.add_one_le_exp (pinX g)
  have h2 := Real.add_one_le_exp (-pinX g)
  rcases abs_cases (pinX g) with ⟨h, -⟩ | ⟨h, -⟩ <;> rw [h] <;> linarith [Real.exp_pos (pinX g),
    Real.exp_pos (-pinX g)]

/-- **Representation of the mean-log normalized planar strong metric.** For small `γ` and every strong `E` at
`(ξ_γ, distExp 2 ξ_γ)`: `log E(0, e₁)` is integrable and there is a deterministic `L` with `|L| ≤ M` (uniform in `γ`)
such that a.s. under `normLGFLaw 2`, for all `x, y`: `ρ^E_g(x, y) = e^{ξ_γ X(g) - L} canon γ (pinG g)(x̄, ȳ)`. -/
theorem rho_repr :
    ∃ γ₁ : ℝ, 0 < γ₁ ∧ γ₁ < 2 ∧ ∃ M : ℝ, 0 ≤ M ∧ ∀ γ ∈ Ioc (0 : ℝ) γ₁, ∀ E : DistRd 2 → ContMetric 2,
      IsStrongExpMetric 2 (LQGMetric.xiGamma γ) (distExp 2 (LQGMetric.xiGamma γ)) E →
      Integrable (fun g => Real.log ((E g).1 (0, e₁ 2))) (normLGFLaw 2) ∧
      ∃ L : ℝ, |L| ≤ M ∧ ∀ᵐ g ∂(normLGFLaw 2), ∀ x y : Rd 2,
        (rho E g).1 (x, y) = Real.exp (LQGMetric.xiGamma γ * pinX g - L) *
          (canon γ (pinG g)).1 (cToR2.symm x, cToR2.symm y) := by
  obtain ⟨γ₁, hγ₁, hγ₁2, M, hM, H⟩ := log_moment_canon
  refine ⟨γ₁, hγ₁, hγ₁2, M, hM, fun γ hγ E hE => ?_⟩
  have hγ0 : 0 < γ := hγ.1
  have hγ2 : γ < 2 := hγ.2.trans_lt hγ₁2
  obtain ⟨hintC, hLM⟩ := H γ hγ
  set ξ := LQGMetric.xiGamma γ
  set L := ∫ h, Real.log ((canon γ h).1 (0, 1)) ∂LQGMetric.normGFFLaw
  have hN := HigherDimLQGMetric.normLGFLaw_spec_holds 2 le_rfl
  -- log-integrability and log-mean of the transported canonical metric
  have hlogR : (fun g => Real.log ((canonR γ g).1 (0, e₁ 2))) =ᵐ[normLGFLaw 2]
      fun g => ξ * pinX g + Real.log ((canon γ (pinG g)).1 (0, 1)) := by
    filter_upwards [ae_canonR_eq hγ0 hγ2] with g hg
    rw [hg, HigherDimLFPP.cToR2_symm_e₁, map_zero, Real.log_mul (Real.exp_pos _).ne'
      (canon_pos _).ne', Real.log_exp]
  have hint2 : Integrable (fun g => Real.log ((canon γ (pinG g)).1 (0, 1))) (normLGFLaw 2) := by
    have : Integrable (fun h => Real.log ((canon γ h).1 (0, 1))) ((normLGFLaw 2).map pinG) := by
      rwa [map_pinG]
    exact this.comp_measurable measurable_pinG
  have hintR : Integrable (fun g => Real.log ((canonR γ g).1 (0, e₁ 2))) (normLGFLaw 2) :=
    ((integrable_pinX.const_mul ξ).add hint2).congr hlogR.symm
  have hmeanR : logMean (canonR γ) = L := by
    unfold logMean
    rw [integral_congr_ae hlogR, integral_add (integrable_pinX.const_mul ξ) hint2, integral_const_mul,
      hasGaussianLaw_pinX.2, mul_zero, zero_add]
    have hint' : Integrable (fun h => Real.log ((canon γ h).1 (0, 1))) ((normLGFLaw 2).map pinG) := by
      rwa [map_pinG]
    rw [← integral_map measurable_pinG.aemeasurable hint'.aestronglyMeasurable, map_pinG]
  -- identification of `E` with `canonR γ`
  obtain ⟨c, hc, hEc⟩ := SmallParameterAllDim.Planar.planar_eq_smul_transport_distExp
    SmallParameterAllDim.Planar.distExpTwoStmt_holds hγ0 hγ2 (canon_spec hγ0 hγ2).1 hE
  have hEae : ∀ᵐ g ∂(normLGFLaw 2), ∀ x y : Rd 2, (E g).1 (x, y) = c * (canonR γ g).1 (x, y) := by
    filter_upwards [hEc (normLGFLaw 2) (fun g => g) hN.2.1.1.isLGFPlusCont] with g hg x y
    have := hg 0 x y
    rwa [HigherDimLQGMetric.addFun_zero] at this
  obtain ⟨hintE, -, hrho⟩ := HigherDimLQGContinuity.rho_congr_ae le_rfl hc hintR hEae
  refine ⟨hintE, L, hLM, ?_⟩
  filter_upwards [hrho, ae_canonR_eq hγ0 hγ2] with g hg hg' x y
  rw [hg, HigherDimLQGContinuity.rho_apply, hmeanR, hg' x y, ← mul_assoc, ← Real.exp_add]
  congr 2
  ring

end SmallParameterAllDim.R2.Continuum
