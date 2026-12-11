import PositiveQMetric.S18.AssemblyRecordLabels3

/-!
# The survivor side's a.s. metric facts from three proved a.s. statements

The survivor label data (`S18SurvivorLabelData`) carry metric identities at the realization: the
pinned-field scaling, the pinned base-field metrics for every profile sum, the Weyl identities at
the base fields, the length property and continuity of the weights. All follow
**deterministically** from three facts at `h`, collected in `s18GoodField`:
- Weyl's identity for every continuous perturbation (`PreStrong.weyl`);
- the length property (`PreStrong.length`);
- metric continuity of the identity: metric balls are Euclidean-bounded (Proposition 12.7 through
  XFER-1), then `continuous_val_of_bounded_balls`.

`s18GoodField_ae` shows the set has full measure for canonical `PreStrong` rules. The
deterministic consequences:
- `s18_weighted_const_mul`: weighting by `k·w` is `k ×` weighting by `w`;
- `s18_baseField_eq_weighted`: `D_{h−F} = D_h^{e^{−ξF}}`;
- `s18_pinBase_eq`: `D_{pin(h−F)} = e^{−ξ(h−F)_1(0)} · D_h^{e^{−ξF}}`, for every `F` at once.
-/

set_option autoImplicit false
noncomputable section
open Set MeasureTheory
open scoped ENNReal

namespace PositiveQMetric

open Assembly Interfaces HigherDimLQGMetric

/-- Weighting by `k·w` is `k ×` weighting by `w`. -/
theorem s18_weighted_const_mul {X : Type*} (D : ExtMetric X) (w : X → ℝ)
    (hw : Continuous (w ∘ D.val)) (hpos : ∀ x, 0 < w x) {k : ℝ} (hk : 0 < k) (x y : X) :
    D.weightedDistOn (fun z => k * w z) univ (x, y) =
      ENNReal.ofReal k * D.weightedDistOn w univ (x, y) := by
  have hcomp := D.weighted_comp w (fun _ => k) hw continuous_const hpos (fun _ => hk)
  have h1 := congrArg (fun M : ExtMetric X => M (x, y)) hcomp
  simp only [ExtMetric.weighted_apply] at h1
  rw [← h1]
  have hL := D.weighted_isLength w hw hpos
  have h2 := (D.weighted w hw hpos).weightedDistOn_const univ hk ⟨x, mem_univ x⟩ ⟨y, mem_univ y⟩
  rw [(D.weighted w hw hpos).internal_univ hL] at h2
  rw [h2, ExtMetric.weighted_apply]

/-- The three a.s. facts at a field. -/
def s18GoodField (p : Parameters) (D : Rule p) : Set (Distribution p.d) :=
  {h | (∀ (f : C(Space p.d, ℝ)) (x y : Space p.d), D (addFun h f) (x, y) =
      (D h).toExtMetric.weightedDistOn (fun z => Real.exp (p.ξ.1 * f z)) univ (x, y)) ∧
    (D h).toExtMetric.IsLength ∧ Continuous (D h).toExtMetric.val}

/-- **The three facts hold a.s.** for canonical `PreStrong` rules. -/
theorem s18GoodField_ae (p : Parameters) (H : XferS11Inputs p) {D : Rule p} (hD : Canonical p D)
    (hDpre : PreStrong p D) : ∀ᵐ h ∂i11Law p, h ∈ s18GoodField p D := by
  have hh := i11_isNormalizedLGF_id p
  have hballs : ∀ᵐ h ∂i11Law p, MetricBallsBoundedInput (D h).toExtMetric :=
    xfer_canonical_of_realization' H hD (Q := fun _ M => MetricBallsBoundedInput M.toExtMetric)
      fun _ ρ => ρ.metricBallsBoundedInput (xfer_dim_pos p)
  filter_upwards [hDpre.weyl (i11Law p) id hh.1.isLGFPlusCont,
    hDpre.length (i11Law p) id hh.1.isLGFPlusCont, hballs] with h hW hL hB
  refine ⟨fun f x y => hW f x y, hL, ?_⟩
  apply LSCMetric.continuous_val_of_bounded_balls
  intro x
  have hb := hB x 1 ENNReal.one_lt_top
  refine hb.subset fun y hy => ?_
  have hy' : (D h).toExtMetric (y, x) ≤ 1 := hy
  show (D h).toExtMetric (x, y) ≤ 1
  rw [(D h).toExtMetric.comm]
  exact hy'

/-- **The base-field metric** `D_{h−F} = D_h^{e^{−ξF}}` at a good field. -/
theorem s18_baseField_eq_weighted (p : Parameters) (D : Rule p) {h : Distribution p.d}
    (hg : h ∈ s18GoodField p D) (F : C(Space p.d, ℝ)) :
    (D (addFun h (-F))).toExtMetric =
      (D h).toExtMetric.weighted (fun z => Real.exp (-p.ξ.1 * F z))
        ((Real.continuous_exp.comp (continuous_const.mul F.continuous)).comp hg.2.2)
        (fun _ => Real.exp_pos _) := by
  ext ⟨x, y⟩
  rw [ExtMetric.weighted_apply]
  change D (addFun h (-F)) (x, y) = _
  rw [hg.1 (-F) x y]
  congr 1
  funext z
  simp only [ContinuousMap.neg_apply, mul_neg, neg_mul]

/-- **The pinned base-field metric** `D_{pin(h−F)} = e^{ξc}·D_h^{e^{−ξF}}`, `c = −(h−F)_1(0)`, at a
good field, for every `F` at once. -/
theorem s18_pinBase_eq (p : Parameters) (D : Rule p) {h : Distribution p.d}
    (hg : h ∈ s18GoodField p D) (F : C(Space p.d, ℝ)) :
    (D (s18Pin (addFun h (-F)))).toExtMetric =
      ((D h).toExtMetric.weighted (fun z => Real.exp (-p.ξ.1 * F z))
        ((Real.continuous_exp.comp (continuous_const.mul F.continuous)).comp hg.2.2)
        (fun _ => Real.exp_pos _)).scale
        (Real.exp (p.ξ.1 * -(sphereAvg (addFun h (-F)) 1 0))) (Real.exp_pos _) := by
  set c : ℝ := -(sphereAvg (addFun h (-F)) 1 0) with hc
  have hpin : s18Pin (addFun h (-F)) =
      addFun h (-F + ContinuousMap.const (Space p.d) c) := by
    unfold s18Pin addConst
    rw [addFun_addFun]
  ext ⟨x, y⟩
  rw [ExtMetric.scale_apply, ExtMetric.weighted_apply, hpin]
  change D (addFun h (-F + ContinuousMap.const (Space p.d) c)) (x, y) = _
  rw [hg.1 _ x y]
  have hw : Continuous ((fun z => Real.exp (-p.ξ.1 * F z)) ∘ (D h).toExtMetric.val) :=
    (Real.continuous_exp.comp (continuous_const.mul F.continuous)).comp hg.2.2
  rw [← s18_weighted_const_mul (D h).toExtMetric _ hw (fun _ => Real.exp_pos _)
    (Real.exp_pos (p.ξ.1 * c)) x y]
  congr 1
  funext z
  simp only [ContinuousMap.add_apply, ContinuousMap.neg_apply, ContinuousMap.const_apply]
  rw [← Real.exp_add]
  congr 1
  ring

end PositiveQMetric

#print axioms PositiveQMetric.s18_weighted_const_mul
#print axioms PositiveQMetric.s18GoodField_ae
#print axioms PositiveQMetric.s18_baseField_eq_weighted
#print axioms PositiveQMetric.s18_pinBase_eq
