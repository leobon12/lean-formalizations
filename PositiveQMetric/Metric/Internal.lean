import PositiveQMetric.Metric.Length
import LQGMetric.Metric.InternalOps
import SupercriticalLQGUniqueness.Uniqueness.Toolkit.InternalMetrics.InternalOfInternal

/-! # Internal metrics of internal metrics

The substantive theorem is already generic in the planar library. The adapter
below instantiates it on `D.Space`, without a dimension or topology hypothesis.
-/

set_option autoImplicit false
noncomputable section
open Set
open scoped ENNReal
open LQGMetric.MetricGeometry

namespace PositiveQMetric.ExtMetric
variable {α : Type*}

private abbrev intoInternal :=
  @SupercriticalLQGUniqueness.Uniqueness.Toolkit.InternalMetrics.intoInternal

/-- The actual internal metric of `V` computed in the certified internal metric
space of `U`. Paths use that internal metric's own topology. -/
def internalOfInternal (D : ExtMetric α) {V U : Set α} (hVU : V ⊆ U) (p : V × V) : ℝ≥0∞ :=
  internalEDist (range (intoInternal (image_mono (f := D.pt) hVU)))
    (intoInternal (image_mono hVU) ⟨D.pt p.1, ⟨p.1, p.1.2, rfl⟩⟩)
    (intoInternal (image_mono hVU) ⟨D.pt p.2, ⟨p.2, p.2.2, rfl⟩⟩)

/-- Internalizing an internal metric on a smaller carrier changes nothing. -/
theorem internalOfInternal_eq (D : ExtMetric α) {V U : Set α} (hVU : V ⊆ U) (p : V × V) :
    D.internalOfInternal hVU p = D.internal V p :=
  SupercriticalLQGUniqueness.Uniqueness.Toolkit.InternalMetrics.internalEDist_internalSpace
    (image_mono hVU) _ _

/-- Internal distance is the literal infimum of lengths of curves; arbitrary
compact parameter intervals and degenerate curves are allowed. -/
theorem internal_eq_iInf_len (D : ExtMetric α) (U : Set α) (p : U × U) :
    D.internal U p =
      ⨅ (P : ℝ → α) (a : ℝ) (b : ℝ) (_ : D.IsCurve P a b) (_ : MapsTo P (Icc a b) U)
        (_ : P a = (p.1 : α)) (_ : P b = (p.2 : α)), D.len P a b := by
  apply le_antisymm
  · refine le_iInf fun P => le_iInf fun a => le_iInf fun b => le_iInf fun hP =>
      le_iInf fun hU => le_iInf fun ha => le_iInf fun hb => ?_
    have h := internalEDist_le_curveLength (Y := D.pt '' U) hP.1 hP.2
      (fun t ht => ⟨P t, hU ht, rfl⟩)
    change internalEDist (D.pt '' U) (D.pt p.1) (D.pt p.2) ≤
      curveLength (D.pt ∘ P) a b
    rw [← ha, ← hb]
    exact h
  · refine le_iInf fun γ => ?_
    let P : ℝ → α := D.val ∘ γ.1.extend
    have hP : D.IsCurve P 0 1 := ⟨zero_le_one, γ.1.continuous_extend.continuousOn⟩
    have hU : MapsTo P (Icc (0 : ℝ) 1) U := by
      intro t ht
      obtain ⟨x, hx, he⟩ := γ.2 ⟨t, ht⟩
      change D.pt x = γ.1 ⟨t, ht⟩ at he
      change D.val (γ.1.extend t) ∈ U
      rw [γ.1.extend_apply ht, ← he]
      exact hx
    exact iInf_le_of_le P <| iInf_le_of_le 0 <| iInf_le_of_le 1 <|
      iInf_le_of_le hP <| iInf_le_of_le hU <|
      iInf_le_of_le (congrArg D.val γ.1.extend_zero) <|
      iInf_le_of_le (congrArg D.val γ.1.extend_one) le_rfl

/-- If the constraint contains no connecting metric-continuous path, its actual
internal distance is infinity. This does not assume rectifiability. -/
theorem internal_eq_top_of_no_curve (D : ExtMetric α) (U : Set α) (p : U × U)
    (h : ¬ ∃ (P : ℝ → α) (a b : ℝ), D.IsCurve P a b ∧ MapsTo P (Icc a b) U ∧
      P a = (p.1 : α) ∧ P b = (p.2 : α)) : D.internal U p = ∞ := by
  rw [D.internal_eq_iInf_len]
  apply iInf_eq_top.mpr
  intro P
  apply iInf_eq_top.mpr
  intro a
  apply iInf_eq_top.mpr
  intro b
  apply iInf_eq_top.mpr
  intro hP
  apply iInf_eq_top.mpr
  intro hU
  apply iInf_eq_top.mpr
  intro ha
  apply iInf_eq_top.mpr
  intro hb
  exact (h ⟨P, a, b, hP, hU, ha, hb⟩).elim

/-- Length of a curve in `U` measured by `D.internal U`. The curve is required
only to be `D`-continuous, and lengths can be infinite. -/
theorem len_internalMetric (D : ExtMetric α) (U : Set α) (P : ℝ → U) (a b : ℝ)
    (hP : ContinuousOn (fun t => D.pt (P t)) (Icc a b)) :
    (D.internalMetric U).len P a b = D.len (fun t => (P t : α)) a b := by
  change curveLength ((D.internalMetric U).pt ∘ P) a b =
    curveLength (fun t => D.pt (P t)) a b
  rw [curveLength_eq_iSup_internalEDist (Y := D.pt '' U) hP
    (fun t _ => ⟨P t, (P t).2, rfl⟩)]
  rfl

/-- The bundled internal metric has exactly the same distance as the library's
certified internal space. -/
private def internalSpaceEquiv (D : ExtMetric α) (U : Set α) :
    (D.internalMetric U).Space ≃ InternalSpace (D.pt '' U) where
  toFun x := InternalSpace.mk
    ⟨D.pt ((D.internalMetric U).val x),
      ⟨(D.internalMetric U).val x, ((D.internalMetric U).val x).2, rfl⟩⟩
  invFun z := (D.internalMetric U).pt ⟨D.val z.val, by
    obtain ⟨x, hx, he⟩ := z.val_mem
    change D.pt x = z.val at he
    exact (congrArg D.val he) ▸ hx⟩
  left_inv _ := rfl
  right_inv z := by apply InternalSpace.val_injective; rfl

/-- The actual internal metric is itself a length metric, with its own topology
and with infinite distances allowed. -/
theorem internalMetric_isLength (D : ExtMetric α) (U : Set α) :
    (D.internalMetric U).IsLength := by
  intro x y
  let e := D.internalSpaceEquiv U
  have he : ∀ a b, edist (e a) (e b) = (1 : ℝ≥0∞) * edist a b := by
    intro a b
    rw [one_mul]
    rfl
  have htransport := internalEDist_image_of_edist_eq e one_ne_zero ENNReal.one_ne_top he
    univ ((D.internalMetric U).pt x) ((D.internalMetric U).pt y)
  have heu : e '' univ = univ := by
    ext z
    exact ⟨fun _ => mem_univ z, fun _ => ⟨e.symm z, mem_univ _, e.apply_symm_apply z⟩⟩
  rw [heu, one_mul] at htransport
  have hfull : range (intoInternal (Subset.rfl : D.pt '' U ⊆ D.pt '' U)) = univ := by
    ext z
    refine ⟨fun _ => mem_univ _, fun _ => ?_⟩
    exact ⟨⟨z.val, z.val_mem⟩, by apply InternalSpace.val_injective; rfl⟩
  have h :=
    SupercriticalLQGUniqueness.Uniqueness.Toolkit.InternalMetrics.internalEDist_internalSpace
      (Subset.rfl : D.pt '' U ⊆ D.pt '' U)
      (⟨D.pt x, ⟨x, x.2, rfl⟩⟩ : D.pt '' U)
      (⟨D.pt y, ⟨y, y.2, rfl⟩⟩ : D.pt '' U)
  rw [hfull] at h
  exact htransport.symm.trans h

/-- The nested-carrier form of internal-of-internal for the public metric
bundle. No openness or length-space assumption is required. -/
theorem internalMetric_internal (D : ExtMetric α) {V U : Set α} (hVU : V ⊆ U)
    (p : V × V) :
    (D.internalMetric U).internal {x : U | (x : α) ∈ V}
      (⟨⟨p.1, hVU p.1.2⟩, p.1.2⟩, ⟨⟨p.2, hVU p.2.2⟩, p.2.2⟩) = D.internal V p := by
  let e := D.internalSpaceEquiv U
  let W : Set U := {x | (x : α) ∈ V}
  have he : ∀ a b, edist (e a) (e b) = (1 : ℝ≥0∞) * edist a b := by
    intro a b
    rw [one_mul]
    rfl
  have hset : e '' ((D.internalMetric U).pt '' W) =
      range (intoInternal (image_mono (f := D.pt) hVU)) := by
    ext z
    constructor
    · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
      exact ⟨⟨D.pt x, ⟨x, hx, rfl⟩⟩, rfl⟩
    · rintro ⟨q, rfl⟩
      obtain ⟨v, hv, heq⟩ := q.2
      refine ⟨(D.internalMetric U).pt ⟨v, hVU hv⟩, ⟨⟨v, hVU hv⟩, hv, rfl⟩, ?_⟩
      apply InternalSpace.val_injective
      exact heq
  have htransport := internalEDist_image_of_edist_eq e one_ne_zero ENNReal.one_ne_top he
    ((D.internalMetric U).pt '' W)
    ((D.internalMetric U).pt ⟨p.1, hVU p.1.2⟩)
    ((D.internalMetric U).pt ⟨p.2, hVU p.2.2⟩)
  rw [hset, one_mul] at htransport
  exact htransport.symm.trans (D.internalOfInternal_eq hVU p)

/-- Restricting the ambient carrier does not change lengths of curves in it. -/
@[simp] theorem len_restrict (D : ExtMetric α) (U : Set α) (P : ℝ → U) (a b : ℝ) :
    (D.restrict U).len P a b = D.len (fun t => (P t : α)) a b := rfl

/-- Restricting the metric to `U` before taking its global internal metric gives
the actual internal metric in `U`. The ambient topology outside `U` plays no role. -/
theorem internal_restrict_univ (D : ExtMetric α) (U : Set α) (x y : U) :
    (D.restrict U).internal univ (⟨x, mem_univ _⟩, ⟨y, mem_univ _⟩) =
      D.internal U (x, y) := by
  let R := D.restrict U
  let F : R.Space → D.Space := fun z => D.pt (R.val z)
  have hF : Isometry F := fun _ _ => rfl
  apply le_antisymm
  · change internalEDist (R.pt '' univ) (R.pt x) (R.pt y) ≤
      internalEDist (D.pt '' U) (D.pt x) (D.pt y)
    refine le_iInf fun γ => ?_
    have hU : ∀ t, D.val (γ.1 t) ∈ U := by
      intro t
      obtain ⟨z, hz, he⟩ := γ.2 t
      exact (congrArg D.val he) ▸ hz
    let Q : unitInterval → R.Space := fun t => R.pt ⟨D.val (γ.1 t), hU t⟩
    have hQc : Continuous Q := by
      refine EMetric.continuous_iff.mpr fun t ε hε => ?_
      obtain ⟨δ, hδ, h⟩ := EMetric.continuous_iff.mp γ.1.continuous t ε hε
      exact ⟨δ, hδ, fun s hs => h s hs⟩
    let δ : Path (R.pt x) (R.pt y) :=
      ⟨⟨Q, hQc⟩, by apply Subtype.ext; exact congrArg D.val γ.1.source,
        by apply Subtype.ext; exact congrArg D.val γ.1.target⟩
    have hlen : pathLength δ = pathLength γ.1 := rfl
    exact (internalEDist_le_pathLength (Y := R.pt '' univ) δ
      (fun t => ⟨R.val (δ t), mem_univ _, rfl⟩)).trans_eq hlen
  · change internalEDist (D.pt '' U) (D.pt x) (D.pt y) ≤
      internalEDist (R.pt '' univ) (R.pt x) (R.pt y)
    refine le_iInf fun γ => ?_
    have hlen : pathLength (γ.1.map hF.continuous) = pathLength γ.1 := by
      simpa only [one_mul] using pathLength_map_of_edist_eq
        (c := (1 : ℝ≥0∞)) (fun a b => by rw [one_mul]; rfl) hF.continuous γ.1
    exact (internalEDist_le_pathLength (Y := D.pt '' U) (γ.1.map hF.continuous)
      (fun t => ⟨R.val (γ.1 t), (R.val (γ.1 t)).2, rfl⟩)).trans_eq hlen

end PositiveQMetric.ExtMetric
