import PositiveQMetric.S14.Endpoint
import PositiveQMetric.S14.Geometry

/-!
# SV-14.1: arclength reparametrization of an actual arm

Lemma 13.5 (paper text lines 2929–2974) charges an arm in its own-metric
arclength parameter. Every finite arm of an lsc metric has such a
reparametrization with the same endpoints, the same length, and image inside
the original image, so contacts found on it are contacts of the original arm.
Euclidean continuity of the reparametrized curve is a proved consequence of
lower semicontinuity and boundedness (`continuousOn_ambient_of_bounded`).
The reparametrization is the library's `lengthParam`.
-/

set_option autoImplicit false
noncomputable section
open Set
open scoped ENNReal
open LQGMetric.MetricGeometry

namespace PositiveQMetric.S14

/-- SV-14.1: the own-metric arclength version of an arm. -/
theorem RectArm.exists_arclength {d : ℕ} (D : LSCMetric (Fin d → ℝ))
    {z : Fin d → ℝ} {r : ℝ} (hr : 0 < r) (A : RectArm D.toExtMetric z r) :
    ∃ A' : RectArm D.toExtMetric z r,
      A'.duration = (D.toExtMetric.len A.curve 0 A.duration).toReal ∧
      D.toExtMetric.len A'.curve 0 A'.duration = D.toExtMetric.len A.curve 0 A.duration ∧
      (∀ s ∈ Icc (0 : ℝ) A'.duration, ∃ t ∈ Icc (0 : ℝ) A.duration, A'.curve s = A.curve t) ∧
      (∀ s ∈ Icc (0 : ℝ) A'.duration, ∀ t ∈ Icc (0 : ℝ) A'.duration, s ≤ t →
        D.toExtMetric.len A'.curve s t = ENNReal.ofReal (t - s)) := by
  let E := D.toExtMetric
  let T := A.duration
  have hT : 0 ≤ T := A.duration_pos.le
  let P : ℝ → E.Space := E.pt ∘ A.curve
  have hcont : ContinuousOn P (Icc 0 T) := A.metric_curve.2
  have hL : curveLength P 0 T ≠ ∞ := A.finite_length.ne
  let Λ : ℝ := (curveLength P 0 T).toReal
  have hΛpos : 0 < Λ := ENNReal.toReal_pos (A.length_pos hr).ne' hL
  let Q : ℝ → E.Space := lengthParam P 0 T
  have himg := variationOnFromTo_image_Icc hT hcont hL
  have hvals : ∀ u ∈ Icc (0 : ℝ) Λ, ∃ t ∈ Icc (0 : ℝ) T, Q u = P t := by
    intro u hu
    rw [← himg] at hu
    obtain ⟨t, ht, rfl⟩ := hu
    exact ⟨t, ht, lengthParam_variationOnFromTo hL ht⟩
  let c : ℝ → (Fin d → ℝ) := fun u => E.val (Q u)
  have hcvals : ∀ u ∈ Icc (0 : ℝ) Λ, ∃ t ∈ Icc (0 : ℝ) T, c u = A.curve t := by
    intro u hu
    obtain ⟨t, ht, he⟩ := hvals u hu
    exact ⟨t, ht, congrArg E.val he⟩
  have hmetric : ContinuousOn (E.pt ∘ c) (Icc 0 Λ) :=
    (lipschitzOnWith_lengthParam hT hcont hL).continuousOn
  have hband : MapsTo c (Icc 0 Λ) (testBand z r) := by
    intro u hu
    obtain ⟨t, ht, he⟩ := hcvals u hu
    rw [he]
    exact A.contained ht
  have hQ0 : Q 0 = P 0 := by
    have h := lengthParam_variationOnFromTo hL (⟨le_rfl, hT⟩ : (0 : ℝ) ∈ Icc 0 T)
    rwa [variationOnFromTo.self] at h
  have hQΛ : Q Λ = P T := by
    have h := lengthParam_variationOnFromTo hL (⟨hT, le_rfl⟩ : T ∈ Icc 0 T)
    rwa [variationOnFromTo.eq_of_le _ _ hT, inter_self] at h
  have hlen : curveLength Q 0 Λ = curveLength P 0 T := curveLength_lengthParam hT hcont hL
  have hunit := hasUnitSpeedOn_lengthParam hT hcont hL
  refine ⟨{ duration := Λ
            duration_pos := hΛpos
            curve := c
            metric_curve := ⟨hΛpos.le, hmetric⟩
            euclidean_continuous := continuousOn_ambient_of_bounded D hmetric
              (x := z) (R := 2 * r) (fun u hu => by
                rw [dist_eq_norm]
                exact (hband hu).2)
            contained := hband
            inner := by
              change ‖E.val (Q 0) - z‖ = r
              rw [hQ0]
              exact A.inner
            outer := by
              change ‖E.val (Q Λ) - z‖ = 2 * r
              rw [hQΛ]
              exact A.outer
            finite_length := by
              change curveLength (E.pt ∘ c) 0 Λ < ∞
              exact hlen ▸ A.finite_length }, rfl, hlen, hcvals, ?_⟩
  intro s hs t ht _
  exact curveLength_of_hasUnitSpeedOn hunit hs ht

end PositiveQMetric.S14

#print axioms PositiveQMetric.S14.RectArm.exists_arclength
