import LBMHigherDim.Field.SphGauss
import LBMHigherDim.Field.SphPath
import LBMHigherDim.Field.Rotation
import Mathlib

/-!
# The case `d = 2`: the spherical average process is a two-sided Brownian motion (blueprint L4, Lemma L4.8(e))

* `unitSphereProb_two_eq`: the uniform probability on the unit circle of `ℝ²` is the image of `dθ/2π` on `(0, 2π]` under
  `θ ↦ (cos θ, sin θ)` (rotation invariance, `integral_unitSphereProb_comp_isom`, and periodicity);
* `sphPot_two_eq_zero`: `∫ log|y − u| dσ̄(u) = 0` for `|y| ≤ 1` (Mathlib `circleAverage_log_norm_sub_const_eq_posLog`);
* `PhiF_two`: `φ₂(τ) = τ` for `τ ≥ 0`;
* `isBMPath_id_map`: a continuous centred Gaussian process with the Brownian covariance has the two-sided Wiener law;
* **`sphPath_law_two'`** (prototype `sphPath_law_two`, LBM-A₂) and **`lgfRadialLaw_two'`** (prototype `lgfRadialLaw_two`).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Filter Topology Real Set

namespace LBMHigherDim

open HigherDimLQGMetric
open HigherDimLFPP (Rd)

/-- The linear isometry `ℂ ≃ ℝ²` (`1 ↦ e₀`, `i ↦ e₁`). -/
noncomputable def cplxR2 : ℂ ≃ₗᵢ[ℝ] Rd 2 := Complex.orthonormalBasisOneI.repr

/-- The rotation of `ℝ²` by the unit complex number `a`. -/
noncomputable def rotR2 (a : Circle) : Rd 2 ≃ₗᵢ[ℝ] Rd 2 := (cplxR2.symm.trans (rotation a)).trans cplxR2

theorem rotR2_apply (a : Circle) (u : Rd 2) : rotR2 a u = cplxR2 (a * cplxR2.symm u) := by
  simp [rotR2, rotation_apply]

/-- The uniform probability on the unit circle, as the image of `dθ/2π` on `(0, 2π]`. -/
noncomputable def circleProb : Measure (Rd 2) :=
  (ENNReal.ofReal (2 * π))⁻¹ • ((volume.restrict (Ioc 0 (2 * π))).map fun θ => cplxR2 (circleMap 0 1 θ))

theorem continuous_cplxR2_circleMap : Continuous fun θ : ℝ => cplxR2 (circleMap 0 1 θ) :=
  cplxR2.continuous.comp (continuous_circleMap 0 1)

theorem integral_circleProb {g : Rd 2 → ℝ} (hg : Measurable g) :
    ∫ u, g u ∂circleProb = (2 * π)⁻¹ * ∫ θ in (0 : ℝ)..2 * π, g (cplxR2 (circleMap 0 1 θ)) := by
  have hm : AEMeasurable (fun θ : ℝ => cplxR2 (circleMap 0 1 θ)) (volume.restrict (Ioc 0 (2 * π))) :=
    continuous_cplxR2_circleMap.measurable.aemeasurable
  rw [circleProb, integral_smul_measure, intervalIntegral.integral_of_le (by positivity),
    integral_map hm hg.aestronglyMeasurable, smul_eq_mul, ENNReal.toReal_inv, ENNReal.toReal_ofReal (by positivity)]

instance isFiniteMeasure_circleProb : IsFiniteMeasure circleProb := by
  refine ⟨?_⟩
  rw [circleProb, Measure.smul_apply, Measure.map_apply continuous_cplxR2_circleMap.measurable MeasurableSet.univ,
    preimage_univ, Measure.restrict_apply_univ, Real.volume_Ioc, smul_eq_mul]
  exact ENNReal.mul_lt_top (ENNReal.inv_lt_top.2 (ENNReal.ofReal_pos.2 (by positivity))) ENNReal.ofReal_lt_top

/-- For a unit vector `u`, the average of `F` over the rotations of `u` is the circle average. -/
theorem integral_rot_eq {F : Rd 2 → ℝ} {u : Rd 2} (hu : ‖u‖ = 1) :
    ∫ θ in (0 : ℝ)..2 * π, F (rotR2 (Circle.exp θ) u) = ∫ θ in (0 : ℝ)..2 * π, F (cplxR2 (circleMap 0 1 θ)) := by
  set z : ℂ := cplxR2.symm u
  have hz : ‖z‖ = 1 := by simp [z, hu]
  set α : ℝ := Complex.arg z
  have hzα : z = Complex.exp (α * Complex.I) := by
    have := Complex.norm_mul_exp_arg_mul_I z
    rw [hz] at this; simpa using this.symm
  have hrot : ∀ θ : ℝ, rotR2 (Circle.exp θ) u = cplxR2 (circleMap 0 1 (θ + α)) := fun θ => by
    rw [rotR2_apply]
    congr 1
    rw [Circle.coe_exp, show cplxR2.symm u = z from rfl, hzα, ← Complex.exp_add]
    simp only [circleMap, zero_add, Complex.ofReal_one, one_mul, Complex.ofReal_add]
    congr 1; ring
  simp_rw [hrot]
  rw [intervalIntegral.integral_comp_add_right (fun θ => F (cplxR2 (circleMap 0 1 θ))) α]
  have hper : Function.Periodic (fun θ => F (cplxR2 (circleMap 0 1 θ))) (2 * π) := fun θ => by
    simp only [periodic_circleMap 0 1 θ]
  have := hper.intervalIntegral_add_eq α 0
  rw [zero_add] at this
  rw [zero_add, add_comm (2 * π) α]
  exact this

/-- **The uniform probability on the unit circle of `ℝ²`** is `circleProb`. -/
theorem unitSphereProb_two_eq : unitSphereProb 2 = circleProb := by
  have hP := isProbabilityMeasure_unitSphereProb (d := 2) (by norm_num)
  refine ext_of_forall_integral_eq_of_IsFiniteMeasure fun f => ?_
  have hf : Continuous fun u => f u := f.continuous
  set C : ℝ := ∫ θ in (0 : ℝ)..2 * π, f (cplxR2 (circleMap 0 1 θ))
  rw [integral_circleProb hf.measurable]
  -- rotation invariance for every angle
  have hinv : ∀ θ : ℝ, ∫ u, f (rotR2 (Circle.exp θ) u) ∂(unitSphereProb 2) = ∫ u, f u ∂(unitSphereProb 2) :=
    fun θ => integral_unitSphereProb_comp_isom (by norm_num) (rotR2 (Circle.exp θ)) (fun u => f u)
  -- Fubini over `(0, 2π] × S¹`
  have hjoint : Continuous fun p : ℝ × Rd 2 => f (rotR2 (Circle.exp p.1) p.2) := by
    have : Continuous fun p : ℝ × Rd 2 => cplxR2 ((Circle.exp p.1 : ℂ) * cplxR2.symm p.2) :=
      cplxR2.continuous.comp ((Circle.exp.continuous.comp continuous_fst).subtype_val.mul
        (cplxR2.symm.continuous.comp continuous_snd))
    refine hf.comp ?_
    simpa only [rotR2_apply] using this
  have : IsFiniteMeasure (volume.restrict (Ioc (0 : ℝ) (2 * π))) := by
    refine ⟨?_⟩; rw [Measure.restrict_apply_univ]; exact measure_Ioc_lt_top
  have hint : Integrable (fun p : ℝ × Rd 2 => f (rotR2 (Circle.exp p.1) p.2))
      ((volume.restrict (Ioc (0 : ℝ) (2 * π))).prod (unitSphereProb 2)) := by
    refine (integrable_const ‖f‖).mono' hjoint.aestronglyMeasurable (ae_of_all _ fun p => ?_)
    exact f.norm_coe_le_norm _
  have hsw := integral_integral_swap (f := fun θ u => f (rotR2 (Circle.exp θ) u)) hint
  simp_rw [hinv] at hsw
  rw [integral_const, smul_eq_mul, Measure.real, Measure.restrict_apply_univ, Real.volume_Ioc, sub_zero,
    ENNReal.toReal_ofReal (by positivity)] at hsw
  have hinner : ∀ᵐ u ∂(unitSphereProb 2), ∫ θ, f (rotR2 (Circle.exp θ) u) ∂(volume.restrict (Ioc 0 (2 * π))) = C := by
    filter_upwards [ae_unitSphereProb_norm_eq_one 2] with u hu
    rw [← intervalIntegral.integral_of_le (by positivity)]
    exact integral_rot_eq hu
  rw [integral_congr_ae hinner, integral_const, smul_eq_mul, probReal_univ, one_mul] at hsw
  have hπ : (2 * π) ≠ 0 := by positivity
  field_simp
  linarith

/-- `F₁(y) = −∫ log|y − u| dσ̄(u) = 0` for `|y| ≤ 1` in `d = 2` (circle average of `log|· − y|`). -/
theorem sphPot_two_eq_zero {y : Rd 2} (hy : ‖y‖ ≤ 1) : sphPot 2 y = 0 := by
  show ∫ u, -Real.log ‖y - u‖ ∂(unitSphereProb 2) = 0
  rw [unitSphereProb_two_eq,
    integral_circleProb (g := fun u => -Real.log ‖y - u‖)
      (Real.measurable_log.comp (measurable_const.sub measurable_id).norm).neg]
  have e : ∀ θ : ℝ, -Real.log ‖y - cplxR2 (circleMap 0 1 θ)‖ = -Real.log ‖circleMap 0 1 θ - cplxR2.symm y‖ := by
    intro θ
    congr 2
    rw [norm_sub_rev, ← cplxR2.symm.norm_map, map_sub, LinearIsometryEquiv.symm_apply_apply]
  simp_rw [e]
  rw [intervalIntegral.integral_neg]
  have h := circleAverage_log_norm_sub_const_eq_posLog (a := cplxR2.symm y)
  rw [circleAverage_def, smul_eq_mul] at h
  rw [mul_neg, h, (posLog_eq_zero_iff _).2 (by rw [abs_of_nonneg (norm_nonneg _)]; simpa using hy), neg_zero]

/-- **Lemma L4.8(e)**: `φ₂(τ) = τ` for `τ ≥ 0`. -/
theorem PhiF_two {τ : ℝ} (hτ : 0 ≤ τ) : GMCTilings.PhiF 2 τ = τ := by
  have hE : sphEnergy 2 = 0 := by
    unfold sphEnergy
    rw [integral_congr_ae ((ae_unitSphereProb_norm_eq_one 2).mono fun u hu =>
      sphPot_two_eq_zero hu.le), integral_zero]
  have hI : ∫ u, sphPot 2 (Real.exp (-τ) • u) ∂(unitSphereProb 2) = 0 := by
    rw [integral_congr_ae ((ae_unitSphereProb_norm_eq_one 2).mono fun u hu => sphPot_two_eq_zero (by
      rw [norm_smul, hu, mul_one, Real.norm_of_nonneg (Real.exp_pos _).le]
      exact Real.exp_le_one_iff.2 (by linarith))), integral_zero]
  rw [GMCTilings.PhiF, hE, hI]
  ring

/-- A continuous centred Gaussian process with `S₀ = 0` and the Brownian covariance, pushed to `C(ℝ, ℝ)`, is a standard
two-sided Brownian motion (only a.e.-measurability of `S` is needed). -/
theorem isBMPath_id_map {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {S : Ω → C(ℝ, ℝ)}
    (hS : AEMeasurable S P) (hG : IsGaussianProcess (fun t ω => S ω t) P) (hc : ∀ t, ∫ ω, S ω t ∂P = 0)
    (h0 : ∀ᵐ ω ∂P, S ω 0 = 0)
    (hcov : ∀ s t, cov[fun ω => S ω s, fun ω => S ω t; P] = (|s| + |t| - |s - t|) / 2) :
    GMCTilings.IsBMPath (id : C(ℝ, ℝ) → C(ℝ, ℝ)) (P.map S) := by
  have hev : ∀ t : ℝ, Measurable fun f : C(ℝ, ℝ) => f t := fun t => (continuous_eval_const t).measurable
  have hAE : ∀ t : ℝ, AEStronglyMeasurable (fun f : C(ℝ, ℝ) => f t) (P.map S) := fun t =>
    (hev t).aestronglyMeasurable
  refine ⟨measurable_id, ⟨fun I => ⟨?_, ?_⟩⟩, fun t => ?_, ?_, fun s t => ?_⟩
  · exact (measurable_pi_iff.2 fun (i : I) => hev i.1).aemeasurable
  · have hm : Measurable fun f : C(ℝ, ℝ) => I.restrict (fun t => f t) :=
      measurable_pi_iff.2 fun i => hev i.1
    have := (hG.hasGaussianLaw I).isGaussian_map
    show IsGaussian (Measure.map (fun f : C(ℝ, ℝ) => I.restrict fun t => f t) (Measure.map S P))
    rw [AEMeasurable.map_map_of_aemeasurable hm.aemeasurable hS]
    exact this
  · show ∫ f : C(ℝ, ℝ), f t ∂(P.map S) = 0
    rw [integral_map hS (hAE t)]
    exact hc t
  · show ∀ᵐ f : C(ℝ, ℝ) ∂(P.map S), f 0 = 0
    rw [ae_map_iff hS (measurableSet_eq_fun (hev 0) measurable_const)]
    exact h0
  · show cov[fun f : C(ℝ, ℝ) => f s, fun f : C(ℝ, ℝ) => f t; P.map S] = _
    rw [covariance_map (hAE s) (hAE t) hS]
    exact hcov s t

theorem sphPath_apply_zero {d : ℕ} (f : DistRd d) (x : Rd d) : sphPath f x 0 = 0 := by
  unfold sphPath
  split_ifs with hc
  · simp
  · rfl

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- **LBM-A₂** (prototype `sphPath_law_two`; L0 Prop LBM-A₂, Lemma L4.8(e)): for any whole-space LGF on `ℝ²` and any centre
`x`, `S^x` is a standard two-sided Brownian motion. -/
theorem sphPath_law_two' [IsProbabilityMeasure P] {h : Ω → DistRd 2} (hh : IsWholeSpaceLGF h P) (x : Rd 2) :
    AEMeasurable (fun ω => sphPath (h ω) x) P ∧ P.map (fun ω => sphPath (h ω) x) = Copy.twoSidedWienerLaw := by
  have hS := aemeasurable_sphPath' le_rfl hh x
  refine ⟨hS, ?_⟩
  have hB := isBMPath_id_map hS (isGaussianProcess_sphPath le_rfl hh x) (integral_sphPath le_rfl hh x)
    (ae_of_all _ fun ω => sphPath_apply_zero _ _) (fun s t => by
      rw [covariance_sphPath le_rfl hh x, PhiF_two (abs_nonneg _), PhiF_two (abs_nonneg _),
        PhiF_two (abs_nonneg _), abs_sub_comm])
  have := hB.map_eq GMCTilings.isBMPath_id
  rwa [Measure.map_id, Measure.map_id] at this

/-- **The `d = 2` law lemma** (prototype `lgfRadialLaw_two`; Lemma L4.8(e), Remark L4.18): the radial process of the
normalized planar LGF is a standard two-sided Brownian motion. -/
theorem lgfRadialLaw_two' : GMCTilings.lgfRadialLaw 2 = Copy.twoSidedWienerLaw := by
  obtain ⟨hP, hn, -⟩ := normLGFLaw_spec 2 le_rfl
  rw [← map_sphPath le_rfl hn.1 0]
  exact (sphPath_law_two' hn.1 0).2

end LBMHigherDim
