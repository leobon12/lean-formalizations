import StrongConfluence.PlaneFieldMap
import StrongConfluence.Lm2ComponentPlane
import StrongConfluence.Lm2PlaneBorel
import AllChargeCovariance.StatementCheckField

/-!
# The canonical metric for `d = 2`, the hypotheses: every strong Liouville quantum gravity metric in the plane satisfies (M1) to (M3)

First each clause in the words of the planar library, for the whole-plane field with any additive constant (`ae_length`, `ae_curves`, `ae_const`, `ae_smooth`, `ae_scaling`; one component: `Lm2.ae_oneFiniteComponent_plane`), then the bundle
`canonical_isExponentialMetric_plane`, for every pin. The positivity of `Q`, and that `Q` is the crossing exponent, are not used.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory TopologicalSpace Set Filter Topology
open PositiveQMetric AllChargeCovariance
open SupercriticalLQGUniqueness (IsStrongLQGMetric weylScale scaleTranslateDist)
open LQGMetric (DistC IsWholePlaneGFF IsGFFPlusCont affineComp)
open scoped Distributions ENNReal

namespace StrongConfluence.Plane

/-! ## Fields -/

theorem isGFFPlusCont {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {h : Ω → DistC} (hh : IsWholePlaneGFF h P) : IsGFFPlusCont h P := by
  refine ⟨hh.measurable, 0, measurable_const, ?_⟩
  have h0 : (fun ω => h ω - LQGMetric.ofCont ((0 : Ω → C(ℂ, ℝ)) ω)) = h := funext fun ω => by
    change h ω - Distribution.ofFun ⊤ (0 : ℂ → ℝ) volume ⊤ = h ω
    rw [Distribution.ofFun_zero, sub_zero]
  rw [h0]; exact hh

/-- `h(z + r·)` is the planar library's `affineComp r z h`. -/
theorem similar_eq_plane {r : ℝ} (hr : 0 < r) (z : ℂ) (h : DistC) : similar (E := ℂ) hr z h = affineComp r z h := by
  ext ψ
  have hp : (ST.simDiffeo hr z).pushTest ψ = (r ^ 2)⁻¹ • LQGMetric.testAffinePull r z ψ := by
    ext y
    rw [pushTest_sim, Complex.finrank_real_complex, inv_pow]
    simp only [LQGMetric.testAffinePull, hr.ne', dite_false]
    rfl
  change h ((ST.simDiffeo hr z).pushTest ψ) = _
  rw [hp, map_smul]
  rfl

/-! ## The action of a weight -/

/-- The planar library's action of `e^{ξf}` (unit speed curves) is the action `NonposCharge.weyl` (all finite curves), if `D`-convergence implies Euclidean convergence. -/
theorem weylScale_eq_weyl (M : SupercriticalLQGUniqueness.LSCMetric) (hM : Continuous (SupercriticalConformalCovariance.Domain.forget M)) (ξ : ℝ) (f : C(ℂ, ℝ)) (x y : ℂ) :
    weylScale ξ f M (x, y) = NonposCharge.weyl (LSCMetric.ofPlanar M).toExtMetric (fun z => Real.exp (ξ * f z)) (x, y) := by
  have hw : Continuous ((fun z => Real.exp (ξ * f z)) ∘ (LSCMetric.ofPlanar M).toExtMetric.val) :=
    Real.continuous_exp.comp (continuous_const.mul (f.continuous.comp hM))
  rw [NonposCharge.weyl_eq_weightedDistOn _ hw fun _ => Real.exp_pos _, ExtMetric.weightedDistOn_eq_iInf_unitSpeed _ _ _ hw.continuousOn fun _ _ => Real.exp_pos _]
  apply le_antisymm
  · refine le_iInf fun L => le_iInf fun P => le_iInf fun hL => le_iInf fun hc => le_iInf fun hu => le_iInf fun h0 => le_iInf fun h1 => le_iInf fun _ => ?_
    exact iInf_le_of_le P <| iInf_le_of_le L <| iInf_le_of_le (show M.IsCurve P 0 L from ⟨hL, hc⟩) <| iInf_le_of_le hu <| iInf_le_of_le h0 <| iInf_le_of_le h1 le_rfl
  · unfold SupercriticalLQGUniqueness.weylScale
    refine le_iInf fun P => le_iInf fun L => le_iInf fun hc => le_iInf fun hu => le_iInf fun h0 => le_iInf fun h1 => ?_
    exact iInf_le_of_le L <| iInf_le_of_le P <| iInf_le_of_le hc.1 <| iInf_le_of_le hc.2 <| iInf_le_of_le hu <| iInf_le_of_le h0 <| iInf_le_of_le h1 <|
      iInf_le_of_le (fun t _ => ⟨P t, mem_univ _, rfl⟩) le_rfl

/-! ## The clauses -/

section Clauses
variable {ξ : Set.Ioi (0 : ℝ)} {Q : ℝ} {D : DistC → SupercriticalLQGUniqueness.LSCMetric} (hD : IsStrongLQGMetric ξ Q D) {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
  {h : Ω → DistC}
include hD

theorem ae_length (hh : IsGFFPlusCont h P) : ∀ᵐ ω ∂P, (LSCMetric.ofPlanar (D (h ω))).toExtMetric.IsLength := by
  filter_upwards [hD.2.1 P h hh] with ω hω using (LSCMetric.ofPlanar_isLength _).2 hω

theorem ae_curves (hh : IsGFFPlusCont h P) : ∀ᵐ ω ∂P, ∀ (γ : ℝ → ℂ) (a b : ℝ), (LSCMetric.ofPlanar (D (h ω))).toExtMetric.IsCurve γ a b → ContinuousOn γ (Icc a b) := by
  filter_upwards [SupercriticalConformalCovariance.Domain.ae_sample_of_isGFFPlusCont hD P h hh] with ω hω γ a b hγ
  exact hω.1.comp_continuousOn hγ.2

/-- The weight rule, for all continuous functions at once. -/
theorem ae_smooth (hh : IsGFFPlusCont h P) : ∀ᵐ ω ∂P, ∀ (f : C(ℂ, ℝ)) (x y : ℂ),
    D (LQGMetric.addFun (h ω) f) (x, y) = NonposCharge.weyl (LSCMetric.ofPlanar (D (h ω))).toExtMetric (fun z => Real.exp (ξ * f z)) (x, y) := by
  filter_upwards [SupercriticalConformalCovariance.Domain.ae_sample_of_isGFFPlusCont hD P h hh] with ω hω f x y
  rw [← weylScale_eq_weyl _ hω.1]
  exact (congrFun (hω.2.2 f) (x, y)).symm

/-- The constant rule, for all constants at once. -/
theorem ae_const (hh : IsGFFPlusCont h P) : ∀ᵐ ω ∂P, ∀ (c : ℝ) (x y : ℂ), D (LQGMetric.addConst (h ω) c) (x, y) = ENNReal.ofReal (Real.exp (ξ * c)) * D (h ω) (x, y) := by
  filter_upwards [ae_smooth hD P hh, ae_length hD P hh] with ω h1 h2 c x y
  have h3 := NonposCharge.weyl_const (LSCMetric.ofPlanar (D (h ω))).toExtMetric h2 (Real.exp_pos ((ξ : ℝ) * c)) x y
  have h4 := h1 (ContinuousMap.const ℂ c) x y
  simp only [ContinuousMap.const_apply] at h4
  rw [h3] at h4
  exact h4

/-- The scaling rule (M3), for a number `m(ω)` in place of the average of the field `h(z + r·)`. -/
theorem ae_scaling (hh : IsWholePlaneGFF h P) (z : ℂ) {r : ℝ} (hr : 0 < r) {m : Ω → ℝ} (hm : Measurable m) : ∀ᵐ ω ∂P, ∀ u v : ℂ,
    D (h ω) (z + r • u, z + r • v) = ENNReal.ofReal (r ^ ((ξ : ℝ) * Q) * Real.exp (ξ * m ω)) * D (LQGMetric.addConst (affineComp r z (h ω)) (-(m ω))) (u, v) := by
  filter_upwards [hD.2.2.2.2.1 P h (isGFFPlusCont hh) ⟨r, hr⟩ z, ae_const hD P (isGFFPlusCont ((hh.affineComp hr z).addConst hm.neg))] with ω h1 h2 u v
  have h3 := h2 (m ω + Q * Real.log r) u v
  have h4 : LQGMetric.addConst (LQGMetric.addConst (affineComp r z (h ω)) (-(m ω))) (m ω + Q * Real.log r) = LQGMetric.addConst (affineComp r z (h ω)) (Q * Real.log r) :=
    (SupercriticalLQGUniqueness.B2.Strong.addFun_addConst_const _ _ _).trans (by rw [neg_add_cancel_left])
  have h5 := h1 u v
  rw [SupercriticalLQGUniqueness.B2.Strong.scaleTranslateDist_eq_affineComp] at h5
  rw [add_comm z, add_comm z]
  refine h5.trans ?_
  change D (LQGMetric.addConst (affineComp r z (h ω)) (Q * Real.log r)) (u, v) = _
  rw [← h4]
  refine h3.trans ?_
  congr 2
  rw [Real.rpow_def_of_pos hr, ← Real.exp_add]; congr 1; ring

end Clauses

/-- **The canonical metric for `d = 2`, the hypotheses**, in the words of `Proofs.canonical_isExponentialMetric_plane`. -/
theorem canonical_isExponentialMetric_plane (ξ : Set.Ioi (0 : ℝ)) {Q : ℝ} (_hQ : SupercriticalLQGUniqueness.IsLFPPExponent ξ Q) {D : LQGMetric.DistC → SupercriticalLQGUniqueness.LSCMetric}
    (hD : SupercriticalLQGUniqueness.IsStrongLQGMetric ξ Q D) (ρ : PinDensity ℂ) : IsExponentialMetric (E := ℂ) ξ Q ρ fun g => LSCMetric.ofPlanar (D g) := by
  have hL : ∀ {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {h : Ω → Dist ℂ}, IsPinnedField ρ h P → IsWholePlaneGFF h P := fun hh => (ST.isWholeSpaceField_iff_GFF _ _).1 hh.field
  refine ⟨fun P _ h hh => ((Lm2.measurable_ofPlanar.comp hD.1).comp (hL hh).measurable).aemeasurable, fun P _ h hh => ae_length hD P (isGFFPlusCont (hL hh)), fun P _ h hh => ?_,
    fun P _ h hh => Lm2.ae_oneFiniteComponent_plane hD P h (isGFFPlusCont (hL hh)), fun P _ h hh c => ?_, fun P _ h hh f => ?_, fun P _ h hh z r hr => ?_⟩
  · filter_upwards [ae_curves hD P (isGFFPlusCont (hL hh))] with ω hω γ a b hγ _ using hω γ a b hγ
  · filter_upwards [ae_const hD P (isGFFPlusCont (hL hh))] with ω hω x y using hω c x y
  · filter_upwards [ae_smooth hD P (isGFFPlusCont (hL hh))] with ω hω x y using hω ⟨f, f.contDiff.continuous⟩ x y
  · have hm : Measurable fun ω => similar (E := ℂ) hr z (h ω) ρ.toFun := by
      simp only [similar_eq_plane]
      exact ST.measurable_cylinder_iff.1 ((hL hh).affineComp hr z).measurable ρ.toFun
    filter_upwards [ae_scaling hD P (hL hh) z hr hm] with ω h1 u v
    have h2 := h1 u v
    rw [← similar_eq_plane hr] at h2
    exact h2

end StrongConfluence.Plane
