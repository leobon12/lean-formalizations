import LBMHigherDim.GMC.L1Phase.SphereConv
import LBMHigherDim.GMC.L1Phase.Inputs

/-!
# The canonical map is the spherical-average GMC for every subcritical parameter (packet LBM-GMC1)

Blueprint L1, Corollary L1.9 (a) and Theorem L1.22 (b) in the `L¹` phase:
* `IsNormalizedLGF.tendsto_lintegral_abs_sphere_sub_canonGMC`: `∫ f r^{α²/2} e^{α h_r} → ∫ f dΨ_α(h)` in `L¹(P)`
  (`f ≥ 0` in `C_c`; spheres ≈ mollifier (`SphereConv`) and mollifier → GMC (`MollIdent`));
* **`IsNormalizedLGF.isGMCOf_canonGMC_of_sq_lt_two_mul`**: `IsGMCOf P α h univ (Ψ_α ∘ h)` (Definition L0.5) for
  `0 < α`, `α² < 2d`;
* **`canonIsGMCOfInput_of_sq_lt_two_mul`** (N1), **`canonL1PhaseInput`**: GMC2B's named input `CanonL1PhaseInput d α`
  for every `d ≥ 2` and `0 < α`, `α² < 2d` — in particular on the whole `L¹` phase `d ≤ α² < 2d`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Filter Topology Set Metric
open scoped ENNReal

namespace LBMHigherDim

open HigherDimLQGMetric GMCTilings
open HigherDimLFPP (Rd)

universe u

variable {d : ℕ}

section Normalized

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {h : Ω → DistRd d}

/-- The spherical mass `ω ↦ ∫ f r^{α²/2} e^{α h_r}` is measurable. -/
theorem measurable_sphMass (hH : IsNormalizedLGF h P) (hd : 2 ≤ d) (α r : ℝ) {f : Rd d → ℝ} (hf : Measurable f) :
    Measurable fun ω => ∫ x, f x * (r ^ (α ^ 2 / 2) * Real.exp (α * sphereAvg (h ω) r x)) := by
  have hj : Measurable fun q : Ω × Rd d => f q.2 * (r ^ (α ^ 2 / 2) * Real.exp (α * sphereAvg (h q.1) r q.2)) := by
    refine (hf.comp measurable_snd).mul (measurable_const.mul (Measurable.exp (Measurable.const_mul ?_ α)))
    exact Measurable.comp (g := fun p : Ω × ℝ × Rd d => sphereAvg (h p.1) p.2.1 p.2.2)
      (f := fun q : Ω × Rd d => ((q.1, (r, q.2)) : Ω × ℝ × Rd d)) (IsNormalizedLGF.measurable_sphereAvg_joint hH hd)
      (measurable_fst.prodMk (measurable_const.prodMk measurable_snd))
  exact hj.stronglyMeasurable.integral_prod_right.measurable

/-- A.s. `∫ f dΨ_α(h) = ∫ f w_α d𝔐_α(h)`. -/
theorem ae_integral_canonGMC_eq (hH : IsNormalizedLGF h P) (α : ℝ) (f : Rd d → ℝ) :
    ∀ᵐ ω ∂P, ∫ x, f x ∂(canonGMC α (h ω)) = ∫ x, f x * gmcWeight d α x ∂(wickGMC α (h ω)) := by
  filter_upwards [hH.2] with ω hω
  rw [canonGMC_of_sphereAvg_eq_zero α hω, integral_withDensity_eq_integral_toReal_smul
    (measurable_gmcWeight d α).ennreal_ofReal (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  congr 1
  funext x
  rw [ENNReal.toReal_ofReal (gmcWeight_pos d α x).le, smul_eq_mul, mul_comm]

/-- **`L¹` convergence of the spherical masses** (`f ≥ 0` in `C_c`, `0 < α`, `α² < 2d`). -/
theorem _root_.HigherDimLQGMetric.IsNormalizedLGF.tendsto_lintegral_abs_sphere_sub_canonGMC
    (hH : IsNormalizedLGF h P) (hd : 2 ≤ d) {α : ℝ} (hα : 0 < α) (hα2 : α ^ 2 < 2 * d) {f : Rd d → ℝ}
    (hf : Continuous f) (hfc : HasCompactSupport f) (hf0 : ∀ x, 0 ≤ f x) :
    Tendsto (fun r => ∫⁻ ω, ENNReal.ofReal |(∫ x, f x * (r ^ (α ^ 2 / 2) * Real.exp (α * sphereAvg (h ω) r x))) -
      ∫ x, f x ∂(canonGMC α (h ω))| ∂P) (𝓝[>] 0) (𝓝 0) := by
  have hC := IsNormalizedLGF.isCovField hd hH
  have h1 := hH.tendsto_lintegral_abs_sphere_sub_gmcInt hd hα hα2 hf hfc hf0
  have h2 := hC.tendsto_lintegral_abs_gmcInt_sub_wickGMC hd hα hα2 hf hfc hf0
  have h3 := h1.add h2
  rw [add_zero] at h3
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h3
    (Eventually.of_forall fun _ => bot_le) ?_
  filter_upwards [self_mem_nhdsWithin] with r hr
  have hm1 : Measurable fun ω => ∫ x, f x * (r ^ (α ^ 2 / 2) * Real.exp (α * sphereAvg (h ω) r x)) :=
    measurable_sphMass hH hd α r hf.measurable
  have hm2 : Measurable fun ω => gmcInt α (h ω) r f :=
    (measurable_gmcInt α hr f hf.measurable).comp hC.measurable
  rw [← lintegral_add_left' (f := fun ω => ENNReal.ofReal |(∫ x, f x * (r ^ (α ^ 2 / 2) *
    Real.exp (α * sphereAvg (h ω) r x))) - gmcInt α (h ω) r f|) (by exact (hm1.sub hm2).abs.ennreal_ofReal.aemeasurable)]
  refine lintegral_mono_ae ?_
  filter_upwards [ae_integral_canonGMC_eq hH α f] with ω hω
  rw [hω, ← ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _)]
  refine ENNReal.ofReal_le_ofReal ?_
  exact abs_sub_le _ _ _

/-- `E[e^{αZ_i − …}] = 1`. -/
theorem lintegral_wickZ_eq_one {I : Type*} {Z : I → Ω → ℝ} (hZ : IsGaussianProcess Z P)
    (hZm : ∀ i, Measurable (Z i)) (hZc : ∀ i, P[Z i] = 0) (α : ℝ) (i : I) :
    ∫⁻ ω, ENNReal.ofReal (wickZ P Z α i ω) ∂P = 1 := by
  have h1 := lintegral_mul_wick_one hZ hZm hZc i α (Φ := fun _ => (1 : ℝ≥0∞)) measurable_const
  simp only [one_mul, lintegral_const, measure_univ] at h1
  unfold wickZ
  rw [h1]

/-- A.s. integrability of `x ↦ f(x) r^{α²/2} e^{α h_r(x)}` (`f ≥ 0` in `C_c`, `r > 0`). -/
theorem ae_integrable_sphMass (hH : IsNormalizedLGF h P) (hd : 2 ≤ d) (α : ℝ) {f : Rd d → ℝ} (hf : Continuous f)
    (hfc : HasCompactSupport f) (hf0 : ∀ x, 0 ≤ f x) {r : ℝ} (hr : 0 < r) :
    ∀ᵐ ω ∂P, Integrable (fun x => f x * (r ^ (α ^ 2 / 2) * Real.exp (α * sphereAvg (h ω) r x))) := by
  have hZ := isGaussianProcess_jointProc hH hd
  have hZm := measurable_jointProc hH hd
  have hZc := integral_jointProc hH hd
  have hAm := measurable_sphFam_joint hH hd hr
  have hAv := measurable_cov_diag hAm hZc
  have hnA : Measurable (sphW d α r) := (continuous_const.mul (continuous_const.sub (continuous_lrS hd r))).rexp.measurable
  -- the identity `regM = ∫⁻ ofReal(f r^{α²/2} e^{α h_r})`
  have hreg : ∀ ω, regM P (jointProc h) α sphFam (sphW d α) f r ω =
      ∫⁻ x, ENNReal.ofReal (f x * (r ^ (α ^ 2 / 2) * Real.exp (α * sphereAvg (h ω) r x))) := by
    intro ω
    have hfin := toReal_regM_sph hH hd α hf hf0 hr ω
    unfold regM
    refine lintegral_congr fun x => ?_
    rw [← ENNReal.ofReal_mul (show 0 ≤ f x * sphW d α r x from mul_nonneg (hf0 x) (Real.exp_pos _).le), mul_assoc]
    congr 2
    have hcov : cov[jointProc h (sphFam r x), jointProc h (sphFam r x); P] =
        -Real.log r + 2 * kappaSphere d - 2 * lrS r x := by
      unfold sphFam
      rw [cov_jointProc_inl_self hH hd, sclamp_of_pos hr]
    have hZ' : jointProc h (sphFam r x) ω = sphereAvg (h ω) r x := by
      show sphereAvg (h ω) (sclamp r : ℝ) x = _
      rw [sclamp_of_pos hr]
    unfold wickZ sphW
    rw [hcov, hZ', Real.rpow_def_of_pos hr, ← Real.exp_add, ← Real.exp_add]
    congr 1
    ring
  -- its mean is finite
  have hmean : ∫⁻ ω, regM P (jointProc h) α sphFam (sphW d α) f r ω ∂P =
      ∫⁻ x, ENNReal.ofReal (f x * sphW d α r x) := by
    unfold regM
    rw [lintegral_lintegral_swap]
    · refine lintegral_congr fun x => ?_
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_wickZ_eq_one hZ hZm hZc, mul_one]
    · exact (((hf.measurable.mul hnA).ennreal_ofReal.comp measurable_snd).mul
        (measurable_wickZ_joint (α := α) hAm hAv).ennreal_ofReal).aemeasurable
  have hfin : ∫⁻ x, ENNReal.ofReal (f x * sphW d α r x) ≠ ⊤ :=
    ((hf.mul (continuous_const.mul (continuous_const.sub (continuous_lrS hd r))).rexp).integrable_of_hasCompactSupport
      hfc.mul_right).lintegral_lt_top.ne
  have hmeasR : Measurable fun ω => regM P (jointProc h) α sphFam (sphW d α) f r ω := by
    unfold regM
    exact (((hf.measurable.mul hnA).ennreal_ofReal.comp measurable_snd).mul
      (measurable_wickZ_joint (α := α) hAm hAv).ennreal_ofReal).lintegral_prod_right'
  filter_upwards [ae_lt_top' hmeasR.aemeasurable (by rw [hmean]; exact hfin)] with ω hω
  rw [hreg ω] at hω
  have hm : Measurable fun x => f x * (r ^ (α ^ 2 / 2) * Real.exp (α * sphereAvg (h ω) r x)) :=
    hf.measurable.mul (measurable_const.mul ((measurable_sphereAvg_right hH hd r ω).const_mul α).exp)
  refine ⟨hm.aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun x => mul_nonneg (hf0 x)
    (mul_nonneg (Real.rpow_nonneg hr.le _) (Real.exp_pos _).le))]
  exact hω

/-- **The canonical map is the spherical-average GMC** (Definition L0.5) for `0 < α`, `α² < 2d`
(blueprint L1, Corollary L1.9 (a), Theorem L1.22 (b), in the `L¹` phase). -/
theorem _root_.HigherDimLQGMetric.IsNormalizedLGF.isGMCOf_canonGMC_of_sq_lt_two_mul (hH : IsNormalizedLGF h P)
    (hd : 2 ≤ d) {α : ℝ} (hα : 0 < α) (hα2 : α ^ 2 < 2 * d) :
    IsGMCOf P α h Set.univ fun ω => canonGMC α (h ω) := by
  intro ψ hψ hψc _
  have hC := IsNormalizedLGF.isCovField hd hH
  have hlf : ∀ ω, IsLocallyFiniteMeasure (canonGMC α (h ω)) := fun ω => isLocallyFiniteMeasure_canonGMC hd α (h ω)
  have hΨm : Measurable fun ω => canonGMC α (h ω) := (measurable_canonGMC' α).comp hC.measurable
  set ψp : Rd d → ℝ := fun x => max (ψ x) 0 with hψp
  set ψm : Rd d → ℝ := fun x => max (-ψ x) 0 with hψm
  have hψpc : Continuous ψp := hψ.max continuous_const
  have hψmc : Continuous ψm := hψ.neg.max continuous_const
  have hψpk : HasCompactSupport ψp := hψc.comp_left (g := fun t : ℝ => max t 0) (by simp)
  have hψmk : HasCompactSupport ψm := hψc.neg.comp_left (g := fun t : ℝ => max t 0) (by simp)
  have hψp0 : ∀ x, 0 ≤ ψp x := fun x => le_max_right _ _
  have hψm0 : ∀ x, 0 ≤ ψm x := fun x => le_max_right _ _
  have hsplit : ∀ x, ψ x = ψp x - ψm x := fun x => by
    simp only [hψp, hψm]
    rcases le_total (ψ x) 0 with h | h
    · rw [max_eq_right h, max_eq_left (by linarith)]; ring
    · rw [max_eq_left h, max_eq_right (by linarith)]; ring
  have Lp := hH.tendsto_lintegral_abs_sphere_sub_canonGMC hd hα hα2 hψpc hψpk hψp0
  have Lm := hH.tendsto_lintegral_abs_sphere_sub_canonGMC hd hα hα2 hψmc hψmk hψm0
  have hsum := Lp.add Lm
  rw [add_zero] at hsum
  refine tendstoInMeasure_of_tendsto_eLpNorm (p := 1) one_ne_zero
    (fun r => (measurable_sphMass hH hd α r hψ.measurable).aestronglyMeasurable)
    (measurable_integral_of_measurable hΨm hlf hψ hψc).aestronglyMeasurable ?_
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsum
    (Eventually.of_forall fun _ => bot_le) ?_
  filter_upwards [self_mem_nhdsWithin] with r hr
  rw [← lintegral_ofReal_abs_eq_eLpNorm]
  have hmp := measurable_sphMass hH hd α r hψpc.measurable
  have hmm := measurable_sphMass hH hd α r hψmc.measurable
  have hLp := measurable_integral_of_measurable hΨm hlf hψpc hψpk
  rw [← lintegral_add_left' (f := fun ω => ENNReal.ofReal |(∫ x, ψp x * (r ^ (α ^ 2 / 2) *
    Real.exp (α * sphereAvg (h ω) r x))) - ∫ x, ψp x ∂(canonGMC α (h ω))|)
    (by exact (hmp.sub hLp).abs.ennreal_ofReal.aemeasurable)]
  refine lintegral_mono_ae ?_
  filter_upwards [ae_integrable_sphMass hH hd α hψpc hψpk hψp0 hr,
    ae_integrable_sphMass hH hd α hψmc hψmk hψm0 hr] with ω hip him
  have hl := hlf ω
  have e1 : (∫ x, ψ x * (r ^ (α ^ 2 / 2) * Real.exp (α * sphereAvg (h ω) r x))) =
      (∫ x, ψp x * (r ^ (α ^ 2 / 2) * Real.exp (α * sphereAvg (h ω) r x))) -
        ∫ x, ψm x * (r ^ (α ^ 2 / 2) * Real.exp (α * sphereAvg (h ω) r x)) := by
    rw [← integral_sub hip him]
    congr 1
    funext x
    rw [hsplit x]
    ring
  have e2 : (∫ x, ψ x ∂(canonGMC α (h ω))) = (∫ x, ψp x ∂(canonGMC α (h ω))) - ∫ x, ψm x ∂(canonGMC α (h ω)) := by
    rw [← integral_sub (hψpc.integrable_of_hasCompactSupport hψpk) (hψmc.integrable_of_hasCompactSupport hψmk)]
    congr 1
    funext x
    exact hsplit x
  simp only [Pi.sub_apply]
  rw [e1, e2, ← ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _)]
  refine ENNReal.ofReal_le_ofReal ?_
  generalize (∫ x, ψp x * (r ^ (α ^ 2 / 2) * Real.exp (α * sphereAvg (h ω) r x))) = a1
  generalize (∫ x, ψm x * (r ^ (α ^ 2 / 2) * Real.exp (α * sphereAvg (h ω) r x))) = a2
  generalize (∫ x, ψp x ∂(canonGMC α (h ω))) = b1
  generalize (∫ x, ψm x ∂(canonGMC α (h ω))) = b2
  have := abs_sub (a1 - b1) (a2 - b2)
  have e3 : a1 - a2 - (b1 - b2) = (a1 - b1) - (a2 - b2) := by ring
  rw [e3]
  exact this

end Normalized

/-- **The named input (N1), every `0 < α`, `α² < 2d`**: `CanonIsGMCOfInput d α`. -/
theorem canonIsGMCOfInput_of_sq_lt_two_mul (hd : 2 ≤ d) {α : ℝ} (hα : 0 < α) (hα2 : α ^ 2 < 2 * d) :
    CanonIsGMCOfInput.{u} d α :=
  fun hh => hh.isGMCOf_canonGMC_of_sq_lt_two_mul hd hα hα2

/-- **GMC2B's named input `CanonL1PhaseInput d α`, proved** for every `d ≥ 2` and `0 < α`, `α² < 2d` (in particular on
the whole `L¹` phase `d ≤ α² < 2d`; on the targets' path `d = 2`, `α ∈ [√2, 2)`). -/
theorem canonL1PhaseInput (hd : 2 ≤ d) {α : ℝ} (hα : 0 < α) (hα2 : α ^ 2 < 2 * d) : CanonL1PhaseInput.{u} d α :=
  canonL1PhaseInput_of_isGMCOfInput hd hα2 (canonIsGMCOfInput_of_sq_lt_two_mul hd hα hα2)

/-- **The prototype lemma `isGMCOf_canonGMC` with no input** (prototype hypotheses verbatim). -/
theorem isGMCOf_canonGMC'' (hd : 2 ≤ d) {α : ℝ} (hα : 0 < α) (hα' : α < Real.sqrt (2 * d)) {Ω : Type u}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {h : Ω → DistRd d} (hh : IsNormalizedLGF h P) :
    IsGMCOf P α h Set.univ fun ω => canonGMC α (h ω) := by
  have h2 : (0 : ℝ) ≤ 2 * d := by positivity
  have hα2 : α ^ 2 < 2 * d := by
    calc α ^ 2 < Real.sqrt (2 * d) ^ 2 := pow_lt_pow_left₀ hα' hα.le two_ne_zero
      _ = 2 * d := Real.sq_sqrt h2
  exact hh.isGMCOf_canonGMC_of_sq_lt_two_mul hd hα hα2

end LBMHigherDim
