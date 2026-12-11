import LBMHigherDim.GMC.Ident.Core
import LBMHigherDim.GMC.FirstMoment

/-!
# The canonical map is the `L²` limit of GST's mollified approximation; the bridge to `gmc` (blueprint L1, Cor L1.9 (b),
Cor L1.23 (a))

* `IsNormalizedLGF.tendsto_eLpNorm_gmcApprox_sub_canonGMC`: for every normalized LGF, `β² < d`, `d ≥ 2` and `f ∈ C_c`,
  `∫ f d(gmcApprox β h δ) → ∫ f dΨ_β(h)` in `L²(P)` as `δ ↓ 0` (Corollary L1.9 (b) with Theorem L1.22 (b)).
* `canonGmcBridgeInput_of`: the named input (N2) `CanonGmcBridgeInput d β` on GST's range `d ≥ 3`, `β² + 2 < d`
  (Corollary L1.23 (a)).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal

namespace LBMHigherDim

open HigherDimLQGMetric GMCTilings
open HigherDimLFPP (Rd)

universe u

variable {d : ℕ}

/-- `ω ↦ ∫ f dν_ω` is measurable for a measurable family of locally finite measures and `f ∈ C_c`. -/
theorem measurable_integral_of_measurable {X : Type*} [MeasurableSpace X] {ν : X → Measure (Rd d)}
    (hν : Measurable ν) (hlf : ∀ x, IsLocallyFiniteMeasure (ν x)) {f : Rd d → ℝ} (hf : Continuous f)
    (hfc : HasCompactSupport f) : Measurable fun x => ∫ y, f y ∂(ν x) := by
  have e : (fun x => ∫ y, f y ∂(ν x)) = fun x => (∫⁻ y, ENNReal.ofReal (f y) ∂(ν x)).toReal -
      (∫⁻ y, ENNReal.ofReal (-f y) ∂(ν x)).toReal := by
    funext x
    haveI := hlf x
    exact integral_eq_lintegral_pos_part_sub_lintegral_neg_part (integrable_of_cc hf hfc)
  rw [e]
  exact (((Measure.measurable_lintegral hf.measurable.ennreal_ofReal).comp hν).ennreal_toReal).sub
    (((Measure.measurable_lintegral hf.measurable.neg.ennreal_ofReal).comp hν).ennreal_toReal)

theorem integral_canonGMC_of_sphereAvg_eq_zero (β : ℝ) {g : DistRd d} (hg : sphereAvg g 1 0 = 0) (f : Rd d → ℝ) :
    ∫ x, f x ∂(canonGMC β g) = ∫ x, f x * gmcWeight d β x ∂(wickGMC β g) := by
  rw [canonGMC_of_sphereAvg_eq_zero β hg, integral_withDensity_eq_integral_toReal_smul
    (measurable_gmcWeight d β).ennreal_ofReal (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  congr 1
  funext x
  rw [ENNReal.toReal_ofReal (gmcWeight_pos d β x).le, smul_eq_mul, mul_comm]

/-- Two locally finite measures with the same integrals against GST's countable family `vagueFam` are equal. -/
theorem eq_of_integral_vagueFam_eq {μ ν : Measure (Rd d)} [IsLocallyFiniteMeasure μ] [IsLocallyFiniteMeasure ν]
    (hμν : ∀ n k : ℕ, ∫ x, vagueFam d n k x ∂μ = ∫ x, vagueFam d n k x ∂ν) : μ = ν := by
  refine Measure.ext_of_integral_eq_on_compactlySupported fun f => ?_
  obtain ⟨n, hn⟩ := exists_vagueFam_approx f.continuous f.hasCompactSupport
  set χ := cutoffBall d (n + 1)
  have hχ := continuous_cutoffBall (d := d) (n + 1)
  have hχc := hasCompactSupport_cutoffBall (d := d) (n + 1)
  have h0μ : 0 ≤ ∫ x, χ x ∂μ := integral_nonneg fun x => cutoffBall_nonneg _ x
  have h0ν : 0 ≤ ∫ x, χ x ∂ν := integral_nonneg fun x => cutoffBall_nonneg _ x
  refine eq_of_forall_dist_le fun ε hε => ?_
  set C : ℝ := ∫ x, χ x ∂μ + ∫ x, χ x ∂ν + 1 with hC
  have hCpos : 0 < C := by linarith
  obtain ⟨k, hk⟩ := hn (ε / C) (div_pos hε hCpos)
  have h1 := abs_integral_sub_le_of_le (μ := μ) f.continuous f.hasCompactSupport (continuous_vagueFam n k)
    (hasCompactSupport_vagueFam n k) hχ hχc hk
  have h2 := abs_integral_sub_le_of_le (μ := ν) f.continuous f.hasCompactSupport (continuous_vagueFam n k)
    (hasCompactSupport_vagueFam n k) hχ hχc hk
  rw [Real.dist_eq]
  have e : (∫ x, f x ∂μ) - ∫ x, f x ∂ν = ((∫ x, f x ∂μ) - ∫ x, vagueFam d n k x ∂μ) -
      ((∫ x, f x ∂ν) - ∫ x, vagueFam d n k x ∂ν) := by rw [hμν n k]; ring
  rw [e]
  refine (abs_sub _ _).trans ((add_le_add h1 h2).trans ?_)
  rw [← mul_add, div_mul_eq_mul_div, div_le_iff₀ hCpos]
  nlinarith

section Field

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {h : Ω → DistRd d}

/-- The core identification for `f ≥ 0`, with the canonical map. -/
theorem _root_.HigherDimLQGMetric.IsNormalizedLGF.tendsto_eLpNorm_gmcInt_sub_canonGMC_of_nonneg (hd : 2 ≤ d)
    (hh : IsNormalizedLGF h P) {β : ℝ} (hβ : β ^ 2 < d) {f : Rd d → ℝ} (hf : Continuous f) (hfc : HasCompactSupport f)
    (hf0 : ∀ x, 0 ≤ f x) :
    Tendsto (fun δ => eLpNorm (fun ω => gmcInt β (h ω) δ f - ∫ x, f x ∂(canonGMC β (h ω))) 2 P) (𝓝[>] 0) (𝓝 0) := by
  have hc := IsNormalizedLGF.isCovField hd hh
  refine (hc.tendsto_eLpNorm_gmcInt_sub_wickGMC hd hβ hf hfc hf0).congr fun δ => eLpNorm_congr_ae ?_
  filter_upwards [hh.2] with ω hω
  rw [integral_canonGMC_of_sphereAvg_eq_zero β hω]

/-- **Corollary L1.9 (b) with Theorem L1.22 (b), `L²` phase**: for every normalized LGF, `β² < d` and `f ∈ C_c`,
`∫ f d(gmcApprox β h δ) → ∫ f dΨ_β(h)` in `L²(P)` as `δ ↓ 0` through all reals. -/
theorem _root_.HigherDimLQGMetric.IsNormalizedLGF.tendsto_eLpNorm_gmcApprox_sub_canonGMC (hd : 2 ≤ d)
    (hh : IsNormalizedLGF h P) {β : ℝ} (hβ : β ^ 2 < d) {f : Rd d → ℝ} (hf : Continuous f)
    (hfc : HasCompactSupport f) :
    Tendsto (fun δ => eLpNorm (fun ω => ∫ x, f x ∂(gmcApprox β (h ω) δ) - ∫ x, f x ∂(canonGMC β (h ω))) 2 P)
      (𝓝[>] 0) (𝓝 0) := by
  have hc := IsNormalizedLGF.isCovField hd hh
  set fp : Rd d → ℝ := fun x => max (f x) 0 with hfp
  set fm : Rd d → ℝ := fun x => max (-f x) 0 with hfm
  have hfpc : Continuous fp := hf.max continuous_const
  have hfmc : Continuous fm := hf.neg.max continuous_const
  have hfps : HasCompactSupport fp := hfc.comp_left (g := fun t : ℝ => max t 0) (by simp)
  have hfms : HasCompactSupport fm := hfc.neg.comp_left (g := fun t : ℝ => max t 0) (by simp)
  have hp := hh.tendsto_eLpNorm_gmcInt_sub_canonGMC_of_nonneg hd hβ hfpc hfps fun x => le_max_right _ _
  have hm := hh.tendsto_eLpNorm_gmcInt_sub_canonGMC_of_nonneg hd hβ hfmc hfms fun x => le_max_right _ _
  have hlf : ∀ ω, IsLocallyFiniteMeasure (canonGMC β (h ω)) := fun ω => isLocallyFiniteMeasure_canonGMC hd β (h ω)
  have hΨm : Measurable fun ω => canonGMC β (h ω) := (measurable_canonGMC' β).comp hc.measurable
  have hsplit : ∀ x, f x = fp x - fm x := fun x => by
    simp only [hfp, hfm]
    rcases le_total 0 (f x) with h0 | h0
    · rw [max_eq_left h0, max_eq_right (by linarith)]; ring
    · rw [max_eq_right h0, max_eq_left (by linarith)]; ring
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (by simpa using hp.add hm)
    (Eventually.of_forall fun _ => bot_le) ?_
  filter_upwards [self_mem_nhdsWithin] with δ hδ
  have hδ0 : 0 < δ := hδ
  set Dp : Ω → ℝ := fun ω => gmcInt β (h ω) δ fp - ∫ x, fp x ∂(canonGMC β (h ω))
  set Dm : Ω → ℝ := fun ω => gmcInt β (h ω) δ fm - ∫ x, fm x ∂(canonGMC β (h ω))
  have hDp : AEStronglyMeasurable Dp P :=
    (((measurable_gmcInt β hδ0 fp hfpc.measurable).comp hc.measurable).sub
      (measurable_integral_of_measurable hΨm hlf hfpc hfps)).aestronglyMeasurable
  have hDm : AEStronglyMeasurable Dm P :=
    (((measurable_gmcInt β hδ0 fm hfmc.measurable).comp hc.measurable).sub
      (measurable_integral_of_measurable hΨm hlf hfmc hfms)).aestronglyMeasurable
  have e : (fun ω => ∫ x, f x ∂(gmcApprox β (h ω) δ) - ∫ x, f x ∂(canonGMC β (h ω))) = Dp - Dm := by
    funext ω
    haveI := hlf ω
    simp only [Pi.sub_apply, Dp, Dm]
    rw [integral_gmcApprox β (h ω) hδ0]
    have i1 : Integrable (fun x => fp x * gmcDens β (h ω) δ x) :=
      (hfpc.mul (continuous_gmcDens β (h ω) hδ0)).integrable_of_hasCompactSupport hfps.mul_right
    have i2 : Integrable (fun x => fm x * gmcDens β (h ω) δ x) :=
      (hfmc.mul (continuous_gmcDens β (h ω) hδ0)).integrable_of_hasCompactSupport hfms.mul_right
    have e1 : gmcInt β (h ω) δ f = gmcInt β (h ω) δ fp - gmcInt β (h ω) δ fm := by
      unfold gmcInt
      rw [← integral_sub i1 i2]
      congr 1
      funext x
      rw [hsplit x]
      ring
    have e2 : ∫ x, f x ∂(canonGMC β (h ω)) = ∫ x, fp x ∂(canonGMC β (h ω)) - ∫ x, fm x ∂(canonGMC β (h ω)) := by
      rw [← integral_sub (integrable_of_cc hfpc hfps) (integrable_of_cc hfmc hfms)]
      congr 1
      funext x
      exact hsplit x
    rw [e1, e2]
    ring
  rw [e]
  exact eLpNorm_sub_le hDp hDm one_le_two

end Field

/-- **The named input (N2), Corollary L1.23 (a)**: on GST's range `d ≥ 3`, `β² + 2 < d`, the canonical map agrees a.s.
with GST's `gmc` for every normalized LGF. -/
theorem canonGmcBridgeInput_of (hd : 3 ≤ d) {β : ℝ} (hβ : β ^ 2 + 2 < d) : CanonGmcBridgeInput.{u} d β := by
  intro Ω _ P _ h hh
  have hd2 : 2 ≤ d := by omega
  have hβd : β ^ 2 < d := by linarith
  have hc := IsNormalizedLGF.isCovField hd2 hh
  have hex := hc.ae_exists_isGMCLimit hd hβ
  have hΨm : Measurable fun ω => canonGMC β (h ω) := (measurable_canonGMC' β).comp hc.measurable
  have hlf : ∀ ω, IsLocallyFiniteMeasure (canonGMC β (h ω)) := fun ω => isLocallyFiniteMeasure_canonGMC hd2 β (h ω)
  set δs : ℕ → ℝ := fun j => 1 / ((j : ℝ) + 1) with hδsdef
  have hδs : Tendsto δs atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.2 ⟨tendsto_one_div_add_atTop_nhds_zero_nat, Eventually.of_forall fun j => by
      simp only [hδsdef, mem_Ioi]; positivity⟩
  have hfam : ∀ n k : ℕ, ∀ᵐ ω ∂P, ∫ x, vagueFam d n k x ∂(gmc β (h ω)) =
      ∫ x, vagueFam d n k x ∂(canonGMC β (h ω)) := by
    intro n k
    have hφ := continuous_vagueFam (d := d) n k
    have hφc := hasCompactSupport_vagueFam (d := d) n k
    have hL2 := hh.tendsto_eLpNorm_gmcApprox_sub_canonGMC hd2 hβd hφ hφc
    have hmeas : ∀ j, AEStronglyMeasurable (fun ω => ∫ x, vagueFam d n k x ∂(gmcApprox β (h ω) (δs j))) P := by
      intro j
      have hδj : 0 < δs j := by simp only [hδsdef]; positivity
      have e : (fun ω => ∫ x, vagueFam d n k x ∂(gmcApprox β (h ω) (δs j))) =
          fun ω => gmcInt β (h ω) (δs j) (vagueFam d n k) := funext fun ω => integral_gmcApprox β (h ω) hδj _
      rw [e]
      exact ((measurable_gmcInt β hδj _ hφ.measurable).comp hc.measurable).aestronglyMeasurable
    have hTM : TendstoInMeasure P (fun j ω => ∫ x, vagueFam d n k x ∂(gmcApprox β (h ω) (δs j))) atTop
        (fun ω => ∫ x, vagueFam d n k x ∂(canonGMC β (h ω))) :=
      tendstoInMeasure_of_tendsto_eLpNorm two_ne_zero hmeas
        (measurable_integral_of_measurable hΨm hlf hφ hφc).aestronglyMeasurable (hL2.comp hδs)
    obtain ⟨ns, hns, hae⟩ := hTM.exists_seq_tendsto_ae
    filter_upwards [hex, hae] with ω hω1 hω2
    have hlim : IsGMCLimit β (h ω) (gmc β (h ω)) := by
      unfold gmc
      rw [dif_pos hω1]
      exact hω1.choose_spec
    exact tendsto_nhds_unique ((hlim.2 _ hφ hφc).comp (hδs.comp hns.tendsto_atTop)) hω2
  filter_upwards [hex, ae_all_iff.2 fun n => ae_all_iff.2 (hfam n)] with ω hω1 hω2
  have hlim : IsGMCLimit β (h ω) (gmc β (h ω)) := by
    unfold gmc
    rw [dif_pos hω1]
    exact hω1.choose_spec
  haveI := hlim.1
  haveI := hlf ω
  exact (eq_of_integral_vagueFam_eq fun n k => (hω2 n k).symm)

end LBMHigherDim
