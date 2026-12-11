import PositiveQMetric.Assembly.Vocab
import PositiveQMetric.Metric.Internal
import HigherDimLQGMetric.Sec10.Pure

/-!
# SV-14.21: covariance on the actual extended-metric carrier

The forward gate is Proposition 13.33. Its exact covariance and the constant
Weyl rule give the metric of the recentered field, without any finite-metric
or subcritical assumption. The field rescaling facts in `Sec10.Pure` are
generic; its finite-metric assignment theorems are not used here.
-/

set_option autoImplicit false
noncomputable section
open Set MeasureTheory
open scoped ENNReal

namespace PositiveQMetric.S14

/-- Transport of actual internal distance under a positive finite exact metric
scaling. This reuses the generic metric-space theorem on V-0's type copies. -/
theorem internal_image_of_dist_eq
    {p : Assembly.Parameters} (D E : Assembly.MetricValue p)
    (e : Space p.d ≃ Space p.d) {c : ℝ≥0∞} (hc : c ≠ 0) (hct : c ≠ ∞)
    (he : ∀ x y, E (e x, e y) = c * D (x, y))
    (U : Set (Space p.d)) (x y : Space p.d) :
    Assembly.internal E (e '' U) (e x) (e y) = c * Assembly.internal D U x y := by
  let f : D.toExtMetric.Space ≃ E.toExtMetric.Space :=
    { toFun := fun z => E.toExtMetric.pt (e (D.toExtMetric.val z))
      invFun := fun z => D.toExtMetric.pt (e.symm (E.toExtMetric.val z))
      left_inv := fun z => e.symm_apply_apply z
      right_inv := fun z => e.apply_symm_apply z }
  have hf : ∀ a b, edist (f a) (f b) = c * edist a b := he
  have hU : f '' (D.toExtMetric.pt '' U) = E.toExtMetric.pt '' (e '' U) := by
    rw [image_image, image_image]
    rfl
  have ht := LQGMetric.MetricGeometry.internalEDist_image_of_edist_eq
    f hc hct hf (D.toExtMetric.pt '' U) (D.toExtMetric.pt x) (D.toExtMetric.pt y)
  rw [hU] at ht
  exact ht

/-- Actual constrained crossing distances scale by the same factor. -/
theorem internalSetDist_image_of_dist_eq
    {p : Assembly.Parameters} (D E : Assembly.MetricValue p)
    (e : Space p.d ≃ Space p.d) {c : ℝ≥0∞} (hc : c ≠ 0) (hct : c ≠ ∞)
    (he : ∀ x y, E (e x, e y) = c * D (x, y))
    (U K₁ K₂ : Set (Space p.d)) :
    Assembly.internalSetDist E (e '' U) (e '' K₁) (e '' K₂) =
      c * Assembly.internalSetDist D U K₁ K₂ := by
  unfold Assembly.internalSetDist
  simp only [iInf_image, internal_image_of_dist_eq D E e hc hct he,
    ENNReal.mul_iInf_of_ne hc hct]

/-- The actual covariance factor, on the existing V-0 extended metric. The
identity is on one event for all point pairs, at each fixed radius. -/
theorem ae_metric_rescaling_of_exact_covariance
    (p : Assembly.Parameters) (E : Assembly.Rule p)
    (hE : Assembly.PreStrong p E) (hCov : Assembly.ExactCovariance p E)
    {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (h : Ω → Distribution p.d) (hh : HigherDimLQGMetric.IsNormalizedLGF h μ)
    (r : Scale) :
    ∀ᵐ ω ∂μ, ∀ x y : Space p.d,
      E (h ω) (r.1 • x, r.1 • y) =
        ENNReal.ofReal (r.1 ^ (p.ξ.1 * Assembly.Q p) *
          Real.exp (p.ξ.1 * HigherDimLQGMetric.sphereAvg (h ω) r.1 0)) *
        E (HigherDimLQGMetric.s8a_pureRescaled h r.1 ω) (x, y) := by
  let g := HigherDimLQGMetric.s8a_pureRescaled h r.1
  have hg := HigherDimLQGMetric.s8a_pureRescaled_isLGF hh.1 r.2
  filter_upwards [hCov μ h hh.1.isLGFPlusCont r 0,
    hE.weyl μ g hg.isLGFPlusCont, hE.length μ g hg.isLGFPlusCont] with ω hc hw hl
  intro x y
  have he : HigherDimLQGMetric.addConst (g ω)
      (HigherDimLQGMetric.sphereAvg (h ω) r.1 0 + Assembly.Q p * Real.log r.1) =
      HigherDimLQGMetric.addConst (HigherDimLQGMetric.affineComp r.1 0 (h ω))
        (Assembly.Q p * Real.log r.1) := by
    dsimp [g, HigherDimLQGMetric.s8a_pureRescaled]
    rw [HigherDimLQGMetric.addConst_addConst]
    congr 1
    ring
  have hw' := hw (ContinuousMap.const (Space p.d)
    (HigherDimLQGMetric.sphereAvg (h ω) r.1 0 + Assembly.Q p * Real.log r.1)) x y
  rw [HigherDimLQGMetric.addFun_const, he] at hw'
  have hc' := hc x y
  simp only [add_zero] at hc'
  rw [hc', hw']
  change (E (g ω)).toExtMetric.weightedDistOn
      (fun _ => Real.exp (p.ξ.1 *
        (HigherDimLQGMetric.sphereAvg (h ω) r.1 0 + Assembly.Q p * Real.log r.1)))
      univ (x, y) = _
  rw [(E (g ω)).toExtMetric.weightedDistOn_const univ (Real.exp_pos _)
    ⟨x, mem_univ _⟩ ⟨y, mem_univ _⟩,
    (E (g ω)).toExtMetric.internal_univ hl]
  congr 1
  congr 1
  rw [Real.rpow_def_of_pos r.2, ← Real.exp_add]
  congr 1
  ring

/-- Exact covariance scales the literal constrained shell-crossing variable.
The reference sets may be the fixed closed annulus and its two boundaries. -/
theorem ae_crossing_rescaling_of_exact_covariance
    (p : Assembly.Parameters) (E : Assembly.Rule p)
    (hE : Assembly.PreStrong p E) (hCov : Assembly.ExactCovariance p E)
    {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (h : Ω → Distribution p.d) (hh : HigherDimLQGMetric.IsNormalizedLGF h μ)
    (r : Scale) (U K₁ K₂ : Set (Space p.d)) :
    ∀ᵐ ω ∂μ,
      Assembly.internalSetDist (E (h ω)) ((fun x => r.1 • x) '' U)
        ((fun x => r.1 • x) '' K₁) ((fun x => r.1 • x) '' K₂) =
      ENNReal.ofReal (r.1 ^ (p.ξ.1 * Assembly.Q p) *
        Real.exp (p.ξ.1 * HigherDimLQGMetric.sphereAvg (h ω) r.1 0)) *
      Assembly.internalSetDist (E (HigherDimLQGMetric.s8a_pureRescaled h r.1 ω))
        U K₁ K₂ := by
  filter_upwards [ae_metric_rescaling_of_exact_covariance p E hE hCov μ h hh r]
    with ω hω
  let e : Space p.d ≃ Space p.d :=
    (LinearEquiv.smulOfNeZero ℝ (Space p.d) r.1 r.2.ne').toEquiv
  exact internalSetDist_image_of_dist_eq
    (E (HigherDimLQGMetric.s8a_pureRescaled h r.1 ω)) (E (h ω)) e
    (ENNReal.ofReal_pos.mpr (mul_pos (Real.rpow_pos_of_pos r.2 _) (Real.exp_pos _))).ne'
    ENNReal.ofReal_ne_top hω U K₁ K₂

end PositiveQMetric.S14

#print axioms PositiveQMetric.S14.internal_image_of_dist_eq
#print axioms PositiveQMetric.S14.internalSetDist_image_of_dist_eq
#print axioms PositiveQMetric.S14.ae_metric_rescaling_of_exact_covariance
#print axioms PositiveQMetric.S14.ae_crossing_rescaling_of_exact_covariance
