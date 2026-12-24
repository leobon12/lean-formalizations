import ChargeContinuity.CanPlField
import StrongConfluence.PlaneCanonical
import LQGMetric.Papers.GM.S1.Dilate
import SupercriticalConformalCovariance.Rotation.Norm

/-!
# Definition 1.1 in the plane, part 4: the similarity rule on `ℂ`, and internal distances under isometries

* `ae_orthogonal`: `D_g(Ou, Ov) = D_{g∘O}(u,v)` for every orthogonal map `O` of `ℂ`: a rotation, or complex conjugation and then a rotation.
* `ae_similarity`: `D_g(z + rOu, z + rOv) = r^{ξQ} D_{g(z+rO·)}(u,v)`.
* `intDist_pullE`: internal distances of the metric `M(B·, B·)`.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory TopologicalSpace Set Filter
open PositiveQMetric AllChargeCovariance StrongConfluence StrongConfluence.Plane
open SupercriticalLQGUniqueness (IsStrongLQGMetric IsLFPPExponent)
open LQGMetric (DistC IsGFFPlusCont affineComp)
open scoped Distributions ENNReal

namespace ChargeContinuity.CanPl

section Plane
variable {ξ : Set.Ioi (0 : ℝ)} {Q : ℝ} (hQ : IsLFPPExponent ξ Q) {D : DistC → SupercriticalLQGUniqueness.LSCMetric} (hD : IsStrongLQGMetric ξ Q D) {Ω : Type} [MeasurableSpace Ω]
  (P : Measure Ω) [IsProbabilityMeasure P] {h : Ω → DistC}
include hQ hD

theorem ae_rotation (hh : IsGFFPlusCont h P) (a : Circle) : ∀ᵐ ω ∂P, ∀ u v : ℂ, D (h ω) (rotation a u, rotation a v) = D (rot (rotation a) (h ω)) (u, v) := by
  filter_upwards [SupercriticalConformalCovariance.Rotation.ae_rotation_covariance ξ Q hQ D hD a (Circle.norm_coe a) P h hh] with ω hω u v
  rw [rot_rotation]; exact hω u v

theorem ae_conj (hh : IsGFFPlusCont h P) : ∀ᵐ ω ∂P, ∀ u v : ℂ, D (h ω) (Complex.conjLIE u, Complex.conjLIE v) = D (rot Complex.conjLIE (h ω)) (u, v) := by
  filter_upwards [AllChargeCovariance.Plane.ae_conj_covariance ξ Q hQ D hD P h hh] with ω hω u v
  rw [rot_conj, hω]; rfl

/-- **Every orthogonal map of `ℂ`.** -/
theorem ae_orthogonal (hh : IsGFFPlusCont h P) (O : ℂ ≃ₗᵢ[ℝ] ℂ) : ∀ᵐ ω ∂P, ∀ u v : ℂ, D (h ω) (O u, O v) = D (rot O (h ω)) (u, v) := by
  obtain ⟨a, rfl | rfl⟩ := linear_isometry_complex O
  · exact ae_rotation hQ hD P hh a
  · have h1 : IsGFFPlusCont (fun ω => rot (rotation a) (h ω)) P := (ST.isAdmissible_iff_GFF _ _).1 (isAdmissible_rot (rotation a).measurePreserving ((ST.isAdmissible_iff_GFF _ _).2 hh))
    filter_upwards [ae_rotation hQ hD P hh a, ae_conj hQ hD P h1] with ω e1 e2 u v
    rw [← rot_trans]
    exact (e1 _ _).trans (e2 u v)

/-- **The similarity rule with an orthogonal map**, on `ℂ`. -/
theorem ae_similarity (hh : IsGFFPlusCont h P) (z : ℂ) {r : ℝ} (hr : 0 < r) (O : ℂ ≃ₗᵢ[ℝ] ℂ) : ∀ᵐ ω ∂P, ∀ u v : ℂ,
    D (h ω) (z + r • O u, z + r • O v) = ENNReal.ofReal (r ^ ((ξ : ℝ) * Q)) * D (rot O (similar (E := ℂ) hr z (h ω))) (u, v) := by
  have h1 : IsGFFPlusCont (fun ω => affineComp r z (h ω)) P := LQGMetric.GM.isGFFPlusCont_affineComp hh hr z
  filter_upwards [hD.2.2.2.2.1 P h hh ⟨r, hr⟩ z, ae_const hD P h1, ae_orthogonal hQ hD P h1 O] with ω e1 e2 e3 u v
  have e4 := e1 (O u) (O v)
  rw [SupercriticalLQGUniqueness.B2.Strong.scaleTranslateDist_eq_affineComp] at e4
  rw [add_comm z, add_comm z, similar_eq_plane hr, ← e3, Real.rpow_def_of_pos hr, show Real.log r * ((ξ : ℝ) * Q) = ξ * (Q * Real.log r) by ring]
  exact e4.trans (e2 _ _ _)

end Plane

section Metric
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Internal distances of the metric `M(B·, B·)`. -/
theorem intDist_pullE (B : F ≃ₗᵢ[ℝ] E) (M : ExtMetric E) (U : Set F) (x y : F) :
    AllChargeCovariance.intDist (pullE B M) U x y = AllChargeCovariance.intDist M (B '' U) (B x) (B y) := by
  have h := LQGMetric.MetricGeometry.internalEDist_image_of_edist_eq (eB B M) one_ne_zero ENNReal.one_ne_top (fun a b => by rw [one_mul]; rfl) ((pullE B M).pt '' U) ((pullE B M).pt x)
    ((pullE B M).pt y)
  rw [one_mul] at h
  refine h.symm.trans ?_
  have e : eB B M '' ((pullE B M).pt '' U) = M.pt '' (B '' U) := by
    rw [image_image, image_image]; rfl
  rw [e]; rfl

end Metric

end ChargeContinuity.CanPl
