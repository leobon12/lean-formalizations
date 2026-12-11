import LQGMetric.Metric.CurveNatural
import LQGMetric.Metric.Internal
import Mathlib.Topology.Maps.Proper.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order

/-! # Compact constrained internal distances

Product compactness of all maps from the unit interval into the constraint
replaces sequential path extraction. The distance is identified with the
library's actual internal length metric, not a discrete-chain approximation.
-/

noncomputable section

open Set Filter Topology
open scoped ENNReal NNReal

namespace PositiveQMetric.Appendix

/-- Infimum of finite speed bounds for paths in a constraint. Continuity in
the tested extended metric follows from the displayed Lipschitz inequality. -/
def constrainedSpeedInf {X : Type*} (D : X → X → ℝ≥0∞) (K : Set X) (x y : X) : ℝ≥0∞ :=
  ⨅ (c : ℝ≥0) (P : unitInterval → K) (_ : (P 0 : X) = x) (_ : (P 1 : X) = y)
    (_ : ∀ s t, D (P s) (P t) ≤ c * edist s t), (c : ℝ≥0∞)

private theorem pathLength_le_speed {X : Type*} [EMetricSpace X] {x y : X}
    (γ : Path x y) {c : ℝ≥0} (hc : LipschitzWith c γ) :
    LQGMetric.MetricGeometry.pathLength γ ≤ c := by
  have h : LipschitzOnWith c γ.extend (Icc (0 : ℝ) 1) := by
    intro s hs t ht
    simpa only [γ.extend_apply hs, γ.extend_apply ht, Subtype.edist_eq] using
      hc ⟨s, hs⟩ ⟨t, ht⟩
  have hv := h.comp_eVariationOn_le (g := id) (s := Icc (0 : ℝ) 1) (fun _ h => h)
  simpa only [LQGMetric.MetricGeometry.pathLength, LQGMetric.MetricGeometry.curveLength,
    Function.comp_id, eVariationOn_id_Icc, sub_zero, ENNReal.ofReal_one,
    mul_one] using hv

/-- The finite-speed formula is exactly the actual constrained length distance. -/
theorem constrainedSpeedInf_eq_internalEDist {X : Type*} [EMetricSpace X]
    (K : Set X) (x y : X) :
    constrainedSpeedInf (fun x y : X => edist x y) K x y =
      LQGMetric.MetricGeometry.internalEDist K x y := by
  open LQGMetric.MetricGeometry in
  refine le_antisymm ?_ ?_
  · unfold internalEDist
    refine le_iInf fun γ => ?_
    by_cases hfin : pathLength γ.1 = ∞
    · rw [hfin]; exact le_top
    obtain ⟨γ', hlen, htrace, hlip⟩ := exists_lipschitz_path γ.1 hfin
    let P : unitInterval → K := fun t => ⟨γ' t, by
      obtain ⟨s, hs⟩ := htrace (mem_range_self t)
      exact hs ▸ γ.2 s⟩
    rw [← ENNReal.coe_toNNReal hfin]
    unfold constrainedSpeedInf
    exact iInf_le_of_le (pathLength γ.1).toNNReal <| iInf_le_of_le P <|
      iInf_le_of_le γ'.source <| iInf_le_of_le γ'.target <| iInf_le_of_le hlip le_rfl
  · unfold constrainedSpeedInf
    refine le_iInf fun c => le_iInf fun P => le_iInf fun h0 => le_iInf fun h1 =>
      le_iInf fun hP => ?_
    let γ : Path x y :=
      { toFun := fun t => (P t : X)
        continuous_toFun := (show LipschitzWith c (fun t => (P t : X)) from hP).continuous
        source' := h0
        target' := h1 }
    exact (internalEDist_le_pathLength γ (fun t => (P t).2)).trans
      (pathLength_le_speed γ hP)

/-- Fixed-speed compact path feasibility is closed, including moving endpoints.
Only joint lower semicontinuity of the distance evaluation is required here. -/
theorem isClosed_constrained_speed_feasible {S X : Type*}
    [TopologicalSpace S] [TopologicalSpace X] [T2Space X]
    (D : S → X → X → ℝ≥0∞)
    (hD : LowerSemicontinuous (fun p : S × (X × X) => D p.1 p.2.1 p.2.2))
    {K : Set X} (hK : IsCompact K) (c : ℝ≥0) :
    IsClosed {p : S × (X × X) | ∃ P : unitInterval → K,
      (P 0 : X) = p.2.1 ∧ (P 1 : X) = p.2.2 ∧
      ∀ s t, D p.1 (P s) (P t) ≤ c * edist s t} := by
  let : CompactSpace K := isCompact_iff_compactSpace.mp hK
  let A : Set ((S × (X × X)) × (unitInterval → K)) := {q |
    (q.2 0 : X) = q.1.2.1 ∧ (q.2 1 : X) = q.1.2.2 ∧
      ∀ s t, D q.1.1 (q.2 s) (q.2 t) ≤ c * edist s t}
  have hA : IsClosed A := by
    refine (isClosed_eq (by fun_prop) (by fun_prop)).inter
      ((isClosed_eq (by fun_prop) (by fun_prop)).inter ?_)
    change IsClosed {q : (S × (X × X)) × (unitInterval → K) |
      ∀ s t, D q.1.1 (q.2 s) (q.2 t) ≤ c * edist s t}
    have hst (s t : unitInterval) :=
      (hD.comp (show Continuous (fun q : (S × (X × X)) × (unitInterval → K) =>
        (q.1.1, ((q.2 s : X), (q.2 t : X)))) by fun_prop)).isClosed_preimage
          ((c : ℝ≥0∞) * edist s t)
    have heq : {q : (S × (X × X)) × (unitInterval → K) |
        ∀ s t, D q.1.1 (q.2 s) (q.2 t) ≤ c * edist s t} =
        ⋂ s, ⋂ t, ((fun p : S × (X × X) => D p.1 p.2.1 p.2.2) ∘
          fun q : (S × (X × X)) × (unitInterval → K) =>
            (q.1.1, ((q.2 s : X), (q.2 t : X)))) ⁻¹' Iic (c * edist s t) := by
      ext q
      simp only [mem_iInter, mem_preimage, mem_Iic, mem_ofPred_eq, Function.comp_apply]
    exact heq.symm ▸ isClosed_iInter (fun s => isClosed_iInter (fun t => hst s t))
  have heq : Prod.fst '' A = {p : S × (X × X) | ∃ P : unitInterval → K,
      (P 0 : X) = p.2.1 ∧ (P 1 : X) = p.2.2 ∧
      ∀ s t, D p.1 (P s) (P t) ≤ c * edist s t} := by
    ext p
    constructor
    · rintro ⟨⟨q, P⟩, hP, rfl⟩
      exact ⟨P, hP⟩
    · rintro ⟨P, hP⟩
      exact ⟨(p, P), hP, rfl⟩
  rw [← heq]
  exact isClosedMap_fst_of_compactSpace A hA

/-- A.2: compactly constrained length distances are jointly lower semicontinuous.
This generic speed formula is specialized to actual metrics below. -/
theorem lowerSemicontinuous_constrainedSpeedInf {S X : Type*}
    [TopologicalSpace S] [TopologicalSpace X] [T2Space X]
    (D : S → X → X → ℝ≥0∞)
    (hD : LowerSemicontinuous (fun p : S × (X × X) => D p.1 p.2.1 p.2.2))
    {K : Set X} (hK : IsCompact K) :
    LowerSemicontinuous (fun p : S × (X × X) => constrainedSpeedInf (D p.1) K p.2.1 p.2.2) := by
  intro p a ha
  obtain ⟨b, hab, hb⟩ := exists_between ha
  obtain ⟨c, rfl, hc⟩ := ENNReal.lt_iff_exists_coe.mp hb
  have hnot : p ∉ {q : S × (X × X) | ∃ P : unitInterval → K,
      (P 0 : X) = q.2.1 ∧ (P 1 : X) = q.2.2 ∧
      ∀ s t, D q.1 (P s) (P t) ≤ c * edist s t} := by
    rintro ⟨P, h0, h1, hP⟩
    exact (not_le_of_gt hc) (iInf_le_of_le c <| iInf_le_of_le P <|
      iInf_le_of_le h0 <| iInf_le_of_le h1 <| iInf_le_of_le hP le_rfl)
  filter_upwards [(isClosed_constrained_speed_feasible D hD hK c).isOpen_compl.mem_nhds hnot]
    with q hq
  refine hab.trans_le ?_
  unfold constrainedSpeedInf
  refine le_iInf fun d => le_iInf fun P => le_iInf fun h0 => le_iInf fun h1 =>
    le_iInf fun hP => ?_
  by_contra hbad
  have hdc : d ≤ c := ENNReal.coe_le_coe.mp (le_of_lt (lt_of_not_ge hbad))
  exact hq ⟨P, h0, h1, fun s t => (hP s t).trans (by gcongr)⟩

/-- Taking an infimum over a compact parameter space preserves joint lower
semicontinuity. This applies to the two endpoint parameters of compact curves. -/
theorem lowerSemicontinuous_iInf_compact_parameter {S T : Type*}
    [TopologicalSpace S] [TopologicalSpace T] [CompactSpace T]
    {f : S × T → ℝ≥0∞} (hf : LowerSemicontinuous f) :
    LowerSemicontinuous (fun s => ⨅ t, f (s, t)) := by
  intro s a ha
  obtain ⟨b, hab, hb⟩ := exists_between ha
  have hclosed : IsClosed (Prod.fst '' (f ⁻¹' Iic b)) :=
    isClosedMap_fst_of_compactSpace _ (hf.isClosed_preimage b)
  have hnot : s ∉ Prod.fst '' (f ⁻¹' Iic b) := by
    rintro ⟨⟨s, t⟩, ht, rfl⟩
    exact (not_le_of_gt hb) ((iInf_le (fun t => f (s, t)) t).trans ht)
  filter_upwards [hclosed.isOpen_compl.mem_nhds hnot] with s' hs'
  refine hab.trans_le (le_iInf fun t => ?_)
  exact le_of_not_gt (fun ht => hs' ⟨(s', t), ht.le, rfl⟩)

end PositiveQMetric.Appendix
