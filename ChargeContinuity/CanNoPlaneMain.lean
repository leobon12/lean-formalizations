import ChargeContinuity.CanNoAssign
import ChargeContinuity.CanNoPlane
import ChargeContinuity.StatementCanonical
import SupercriticalLQGUniqueness.Implementation.Exists_strongLQGMetric_lfppLimit
import SupercriticalLQGUniqueness.Implementation.ExistsUnique_isLFPPExponent

/-!
# Normalized canonical metrics, `d = 2`

The planar library lives on `ℂ`; everything is carried to `ℝ²` by the isometry `planeIso`. `exists_normalized_plane`: a normalized canonical metric at one parameter.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory TopologicalSpace Set Filter Topology
open PositiveQMetric AllChargeCovariance StrongConfluence
open scoped Distributions ENNReal

namespace ChargeContinuity.CanNo

/-! ### `d = 2` -/

theorem measurable_rot : Measurable (Plane.rot planeIso : Distr 2 → LQGMetric.DistC) :=
  AllChargeCovariance.ST.measurable_cylinder_iff.2 fun ψ => AllChargeCovariance.ST.measurable_cylinder_iff.1 (measurable_id (α := Distr 2)) (Plane.push planeIso ψ)

theorem measurable_ofPlane {D : LQGMetric.DistC → SupercriticalLQGUniqueness.LSCMetric} (hD : Measurable D) : Measurable (ofPlane D) :=
  (Plane.measurable_pullM planeIso.symm).comp (Lm2.measurable_ofPlanar.comp (hD.comp measurable_rot))

/-- The field `h ∘ A` on `ℂ`. -/
theorem isGFFPlusCont_rot {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {h : Ω → Distr 2} (hh : IsSpherePinnedField h P) : LQGMetric.IsGFFPlusCont (fun ω => Plane.rot planeIso (h ω)) P :=
  Plane.isGFFPlusCont ((AllChargeCovariance.ST.isWholeSpaceField_iff_GFF _ _).1 (Plane.isWholeSpaceField_rot Complex.orthonormalBasisOneI.measurePreserving_repr hh.field))

theorem ball_image (z : Space 2) {r : ℝ} (hr : 0 < r) : IsCompact (planeIso.symm '' Metric.closedBall z r) ∧ IsConnected (planeIso.symm '' Metric.closedBall z r) ∧ (planeIso.symm '' Metric.closedBall z r).Nontrivial :=
  ⟨(isCompact_closedBall z r).image planeIso.symm.continuous, ((convex_closedBall z r).isConnected ⟨z, Metric.mem_closedBall_self hr.le⟩).image _ planeIso.symm.continuous.continuousOn,
    ((infinite_of_mem_nhds z (Metric.closedBall_mem_nhds z hr)).nontrivial).image planeIso.symm.injective⟩

/-- Two connected compact sets in the plane which are not points have finite distance. -/
theorem ae_exists_finite {ξ : Ioi (0 : ℝ)} {Q : ℝ} {D : LQGMetric.DistC → SupercriticalLQGUniqueness.LSCMetric} (hD : SupercriticalLQGUniqueness.IsStrongLQGMetric ξ Q D)
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (g : Ω → LQGMetric.DistC) (hg : LQGMetric.IsGFFPlusCont g P) {A B : Set ℂ}
    (hA : IsCompact A ∧ IsConnected A ∧ A.Nontrivial) (hB : IsCompact B ∧ IsConnected B ∧ B.Nontrivial) (hAB : Disjoint A B) : ∀ᵐ ω ∂P, ∃ x ∈ A, ∃ y ∈ B, LSCMetric.ofPlanar (D (g ω)) (x, y) < ∞ := by
  have hU : IsConnected ((⊤ : Opens ℂ) : Set ℂ) := by simpa using isConnected_univ (α := ℂ)
  have h1 := hD.2.2.2.2.2 P g hg ⊤ hU A B hA.1 hB.1 hA.2.1 hB.2.1 hA.2.2 hB.2.2 (subset_univ _) (subset_univ _) hAB
  filter_upwards [h1] with ω h2
  unfold SupercriticalLQGUniqueness.LSCMetric.internalSetDist at h2
  simp only [iInf_lt_iff] at h2
  obtain ⟨x, hx, y, hy, h2⟩ := h2
  refine ⟨x, hx, y, hy, ?_⟩
  rw [← LSCMetric.ofPlanar_internal] at h2
  exact ((LSCMetric.ofPlanar (D (g ω))).toExtMetric.le_internal _ (x, y)).trans_lt h2

/-- `T < ∞` for a metric of the plane carried to `ℝ²`. -/
theorem shellCrossing_pullM (M : LSCMetric ℂ) (h1 : M.toExtMetric.IsLength) (h2 : ∀ (γ : ℝ → ℂ) (a b : ℝ), M.toExtMetric.IsCurve γ a b → ContinuousOn γ (Icc a b))
    (h3 : ∃ x ∈ planeIso.symm '' Metric.closedBall 0 (rho 2), ∃ y ∈ planeIso.symm '' Metric.closedBall (far 2) (rho 2), M (x, y) < ∞) : shellCrossing (Plane.pullM planeIso.symm M) < ∞ := by
  have a1 : (Plane.pullM planeIso.symm M).toExtMetric.IsLength := by rw [Plane.toExtMetric_pullM]; exact Plane.isLength_pullE planeIso.symm h1
  have a2 := Plane.curves_pullE planeIso.symm (M := M.toExtMetric) fun γ a b hγ _ => h2 γ a b hγ
  rw [← Plane.toExtMetric_pullM] at a2
  obtain ⟨_, ⟨x, hx, rfl⟩, _, ⟨y, hy, rfl⟩, h3⟩ := h3
  exact shellCrossing_lt_top _ a1 a2 ⟨x, hx, y, hy, h3⟩

theorem disjoint_images : Disjoint (planeIso.symm '' Metric.closedBall 0 (rho 2)) (planeIso.symm '' Metric.closedBall (far 2) (rho 2)) :=
  (disjoint_image_iff planeIso.symm.injective).2 disjoint_balls

theorem ae_crossing_rot {ξ : Ioi (0 : ℝ)} {Q : ℝ} {D : LQGMetric.DistC → SupercriticalLQGUniqueness.LSCMetric} (hD : SupercriticalLQGUniqueness.IsStrongLQGMetric ξ Q D)
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (g : Ω → LQGMetric.DistC) (hg : LQGMetric.IsGFFPlusCont g P) :
    ∀ᵐ ω ∂P, shellCrossing (Plane.pullM planeIso.symm (LSCMetric.ofPlanar (D (g ω)))) < ∞ := by
  have hr := ST.rho_pos (d := 2)
  have h1 := Plane.ae_length hD P hg
  have h2 := Plane.ae_curves hD P hg
  have h3 := ae_exists_finite hD P g hg (ball_image 0 hr) (ball_image (far 2) hr) disjoint_images
  filter_upwards [h1, h2, h3] with ω h1 h2 h3 using shellCrossing_pullM _ h1 h2 h3

theorem ae_crossing_plane {ξ : Ioi (0 : ℝ)} {Q : ℝ} {D : LQGMetric.DistC → SupercriticalLQGUniqueness.LSCMetric} (hD : SupercriticalLQGUniqueness.IsStrongLQGMetric ξ Q D)
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (h : Ω → Distr 2) (hh : IsSpherePinnedField h P) : ∀ᵐ ω ∂P, shellCrossing (ofPlane D (h ω)) < ∞ :=
  ae_crossing_rot hD P _ (isGFFPlusCont_rot hh)

theorem exists_normalized_plane {ψ : ℝ} (hψ : 0 < ψ) : ∃ (q : ℝ) (D : Distr 2 → LSCMetric (Space 2)), IsCanonicalMetric ψ 2 q D ∧ IsNormalized D := by
  obtain ⟨Q, hQ, -⟩ := SupercriticalLQGUniqueness.Implementation.existsUnique_isLFPPExponent_impl ⟨ψ, hψ⟩
  obtain ⟨D, hD, -⟩ := SupercriticalLQGUniqueness.Implementation.exists_strongLQGMetric_lfppLimit_impl ⟨ψ, hψ⟩ Q hQ
  obtain ⟨m, hm, h⟩ := exists_median le_rfl (measurable_ofPlane hD.1) fun P _ h hh => ae_crossing_plane hD P h hh
  refine ⟨Q, _, .plane hψ hQ (isStrong_shift hD (Real.log m⁻¹ / ψ)), isNormalized_of_ae hm h fun P _ g hg => ?_⟩
  filter_upwards [ae_shift hD P (isGFFPlusCont_rot hg) (Real.log m⁻¹ / ψ)] with ω hω x y
  have h1 := hω (planeIso.symm x) (planeIso.symm y)
  rw [show ((⟨ψ, hψ⟩ : Ioi (0 : ℝ)) : ℝ) * (Real.log m⁻¹ / ψ) = Real.log m⁻¹ from mul_div_cancel₀ _ hψ.ne', Real.exp_log (inv_pos.2 hm)] at h1
  exact h1

end ChargeContinuity.CanNo
