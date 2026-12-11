import BouRabeeGwynne.SupportFaceProjection
import BouRabeeGwynne.FacetNull
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.FieldSimp

/-!
# Deduplicating supporting planes in a fixed slicing direction

Normalizing `(a,c)` to `(a/(a·e),c/(a·e))` removes all positive proportional
copies within each directional class. Distinct normalized planes have null
ties on the perpendicular base, including dimension one.
-/

open scoped BigOperators ENNReal MeasureTheory Pointwise Classical
open MeasureTheory

namespace BouRabeeGwynne

variable {d : ℕ}

/-- A plane normalized so that its normal has scalar product one with `e`. -/
noncomputable def normalizedPlane (e : Euc d) (p : Euc d × ℝ) : Euc d × ℝ :=
  ((inner ℝ p.1 e)⁻¹ • p.1, p.2 / inner ℝ p.1 e)

lemma normalizedPlane_inner {e : Euc d} {p : Euc d × ℝ}
    (hn : inner ℝ p.1 e ≠ 0) : inner ℝ (normalizedPlane e p).1 e = 1 := by
  simp only [normalizedPlane, inner_smul_left, RCLike.conj_to_real, inv_mul_cancel₀ hn]

lemma normalizedPlane_parameter {e : Euc d} {p : Euc d × ℝ}
    (hn : inner ℝ p.1 e ≠ 0) (y : Euc d) :
    ConvexPolytope.planeParameter e y (normalizedPlane e p) =
      ConvexPolytope.planeParameter e y p := by
  rw [ConvexPolytope.planeParameter, normalizedPlane_inner hn, div_one]
  simp only [normalizedPlane, inner_smul_left, RCLike.conj_to_real]
  unfold ConvexPolytope.planeParameter
  ring

lemma normalizedPlane_equation {e x : Euc d} {p : Euc d × ℝ}
    (hn : inner ℝ p.1 e ≠ 0) :
    inner ℝ (normalizedPlane e p).1 x = (normalizedPlane e p).2 ↔
      inner ℝ p.1 x = p.2 := by
  simp only [normalizedPlane, inner_smul_left, RCLike.conj_to_real]
  rw [← div_eq_inv_mul, div_left_inj' hn]

/-- On a compact convex part of `e`'s perpendicular hyperplane, the equality
locus of two distinct normalized plane parameters has zero `(d-1)`-area.
The rank argument does not truncate to `d-2`, so it also covers `d=1`. -/
theorem normalized_plane_tie_measure_zero
    {e : Euc d} (he : e ≠ 0) {p q : Euc d × ℝ}
    (hp : inner ℝ p.1 e = 1) (hq : inner ℝ q.1 e = 1) (hpq : p ≠ q)
    {s : Set (Euc d)} (hs : IsCompact s) (hconv : Convex ℝ s)
    (hperp : ∀ x ∈ s, inner ℝ e x = 0)
    (htie : ∀ x ∈ s, p.2 - inner ℝ p.1 x = q.2 - inner ℝ q.1 x) :
    μHE[d - 1] s = 0 := by
  by_cases hne : s.Nonempty
  · let f : Euc d →ₗ[ℝ] ℝ := (innerSL ℝ e).toLinearMap
    have hf : f ≠ 0 := by
      intro hzero
      have hh := congrArg (fun g : Euc d →ₗ[ℝ] ℝ => g e) hzero
      change inner ℝ e e = 0 at hh
      exact he (inner_self_eq_zero.mp hh)
    have hle : (affineSpan ℝ s).direction ≤ LinearMap.ker f := by
      rw [direction_affineSpan, vectorSpan_def]
      apply Submodule.span_le.mpr
      rintro z ⟨x, hx, y, hy, rfl⟩
      change inner ℝ e (x - y) = 0
      rw [inner_sub_right, hperp x hx, hperp y hy, sub_self]
    have hker := Module.Dual.finrank_ker_add_one_of_ne_zero hf
    have hamb : Module.finrank ℝ (Euc d) = d := finrank_euclideanSpace_fin
    have hdimle : Module.finrank ℝ (affineSpan ℝ s).direction ≤ d - 1 := by
      have hm := Submodule.finrank_mono hle
      omega
    have hdimne : Module.finrank ℝ (affineSpan ℝ s).direction ≠ d - 1 := by
      intro hdim
      have hdir : (affineSpan ℝ s).direction = LinearMap.ker f := by
        apply Submodule.eq_of_le_of_finrank_eq hle
        omega
      have hv : p.1 - q.1 ∈ (affineSpan ℝ s).direction := by
        rw [hdir]
        change inner ℝ e (p.1 - q.1) = 0
        rw [inner_sub_right, real_inner_comm p.1 e, real_inner_comm q.1 e, hp, hq,
          sub_self]
      have hconst : ∀ x ∈ s, inner ℝ (p.1 - q.1) x = p.2 - q.2 := by
        intro x hx
        rw [inner_sub_left]
        linarith [htie x hx]
      have hle' : (affineSpan ℝ s).direction ≤
          LinearMap.ker (innerSL ℝ (p.1 - q.1)).toLinearMap := by
        rw [direction_affineSpan, vectorSpan_def]
        apply Submodule.span_le.mpr
        rintro z ⟨x, hx, y, hy, rfl⟩
        change inner ℝ (p.1 - q.1) (x - y) = 0
        rw [inner_sub_right, hconst x hx, hconst y hy, sub_self]
      have hz := hle' hv
      change inner ℝ (p.1 - q.1) (p.1 - q.1) = 0 at hz
      have hnormal : p.1 = q.1 := sub_eq_zero.mp (inner_self_eq_zero.mp hz)
      obtain ⟨x, hx⟩ := hne
      have hoffset : p.2 = q.2 := by
        have hh := htie x hx
        rw [hnormal] at hh
        linarith
      exact hpq (Prod.ext hnormal hoffset)
    exact euclideanHausdorffMeasure_eq_zero_of_affineSpan_rank_lt hs hconv hne
      (lt_of_le_of_ne hdimle hdimne)
  · simp only [Set.not_nonempty_iff_eq_empty.mp hne, measure_empty]

namespace ConvexPolytope

variable (P : ConvexPolytope d)

noncomputable def normalizedUpperPlanes (e : Euc d) : Finset (Euc d × ℝ) :=
  (P.upperConstraints e).image (normalizedPlane e)

noncomputable def normalizedLowerPlanes (e : Euc d) : Finset (Euc d × ℝ) :=
  (P.lowerConstraints e).image (normalizedPlane e)

lemma convex_supportFace (p : Euc d × ℝ) : Convex ℝ (P.supportFace p) :=
  P.convex.inter (convex_hyperplane (innerSL ℝ p.1).toLinearMap.isLinear p.2)

lemma upperActiveRegion_normalized {e : Euc d} (he : e ≠ 0)
    {p : Euc d × ℝ} (hn : inner ℝ p.1 e ≠ 0) :
    P.upperActiveRegion e he (normalizedPlane e p) = P.upperActiveRegion e he p := by
  ext y
  simp only [upperActiveRegion, Set.mem_setOf_eq, normalizedPlane_parameter hn]

lemma lowerActiveRegion_normalized {e : Euc d} (he : e ≠ 0)
    {p : Euc d × ℝ} (hn : inner ℝ p.1 e ≠ 0) :
    P.lowerActiveRegion e he (normalizedPlane e p) = P.lowerActiveRegion e he p := by
  ext y
  simp only [lowerActiveRegion, Set.mem_setOf_eq, normalizedPlane_parameter hn]

lemma mem_normalizedUpperPlanes_inner {e : Euc d} {p : Euc d × ℝ}
    (hp : p ∈ P.normalizedUpperPlanes e) : inner ℝ p.1 e = 1 := by
  obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hp
  exact normalizedPlane_inner (Finset.mem_filter.mp hq).2.ne'

lemma mem_normalizedLowerPlanes_inner {e : Euc d} {p : Euc d × ℝ}
    (hp : p ∈ P.normalizedLowerPlanes e) : inner ℝ p.1 e = 1 := by
  obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hp
  exact normalizedPlane_inner (Finset.mem_filter.mp hq).2.ne

lemma isCompact_upperActiveRegion {e : Euc d} (he : e ≠ 0) {p : Euc d × ℝ}
    (hp : p ∈ P.normalizedUpperPlanes e) : IsCompact (P.upperActiveRegion e he p) := by
  obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hp
  have hq' := Finset.mem_filter.mp hq
  rw [P.upperActiveRegion_normalized he hq'.2.ne',
    ← P.project_supportFace_eq_upperActiveRegion he hq'.1 hq'.2]
  exact (P.isCompact_supportFace q).image (hyperplaneProjection e).continuous

lemma isCompact_lowerActiveRegion {e : Euc d} (he : e ≠ 0) {p : Euc d × ℝ}
    (hp : p ∈ P.normalizedLowerPlanes e) : IsCompact (P.lowerActiveRegion e he p) := by
  obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hp
  have hq' := Finset.mem_filter.mp hq
  rw [P.lowerActiveRegion_normalized he hq'.2.ne,
    ← P.project_supportFace_eq_lowerActiveRegion he hq'.1 hq'.2]
  exact (P.isCompact_supportFace q).image (hyperplaneProjection e).continuous

lemma convex_upperActiveRegion {e : Euc d} (he : e ≠ 0) {p : Euc d × ℝ}
    (hp : p ∈ P.normalizedUpperPlanes e) : Convex ℝ (P.upperActiveRegion e he p) := by
  obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hp
  have hq' := Finset.mem_filter.mp hq
  rw [P.upperActiveRegion_normalized he hq'.2.ne',
    ← P.project_supportFace_eq_upperActiveRegion he hq'.1 hq'.2]
  exact (P.convex_supportFace q).linear_image (hyperplaneProjection e).toLinearMap

lemma convex_lowerActiveRegion {e : Euc d} (he : e ≠ 0) {p : Euc d × ℝ}
    (hp : p ∈ P.normalizedLowerPlanes e) : Convex ℝ (P.lowerActiveRegion e he p) := by
  obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hp
  have hq' := Finset.mem_filter.mp hq
  rw [P.lowerActiveRegion_normalized he hq'.2.ne,
    ← P.project_supportFace_eq_lowerActiveRegion he hq'.1 hq'.2]
  exact (P.convex_supportFace q).linear_image (hyperplaneProjection e).toLinearMap

theorem projectedBase_eq_iUnion_normalizedUpper {e : Euc d} (he : e ≠ 0) :
    P.projectedBase e he = ⋃ p ∈ P.normalizedUpperPlanes e, P.upperActiveRegion e he p := by
  rw [P.projectedBase_eq_iUnion_upperActiveRegion he]
  ext y
  constructor
  · intro hy
    obtain ⟨p, hp, hy⟩ := Set.mem_iUnion₂.mp hy
    refine Set.mem_iUnion₂.mpr ⟨normalizedPlane e p, Finset.mem_image.mpr ⟨p, hp, rfl⟩, ?_⟩
    rwa [P.upperActiveRegion_normalized he (Finset.mem_filter.mp hp).2.ne']
  · intro hy
    obtain ⟨p, hp, hy⟩ := Set.mem_iUnion₂.mp hy
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hp
    rw [P.upperActiveRegion_normalized he (Finset.mem_filter.mp hq).2.ne'] at hy
    exact Set.mem_iUnion₂.mpr ⟨q, hq, hy⟩

theorem projectedBase_eq_iUnion_normalizedLower {e : Euc d} (he : e ≠ 0) :
    P.projectedBase e he = ⋃ p ∈ P.normalizedLowerPlanes e, P.lowerActiveRegion e he p := by
  rw [P.projectedBase_eq_iUnion_lowerActiveRegion he]
  ext y
  constructor
  · intro hy
    obtain ⟨p, hp, hy⟩ := Set.mem_iUnion₂.mp hy
    refine Set.mem_iUnion₂.mpr ⟨normalizedPlane e p, Finset.mem_image.mpr ⟨p, hp, rfl⟩, ?_⟩
    rwa [P.lowerActiveRegion_normalized he (Finset.mem_filter.mp hp).2.ne]
  · intro hy
    obtain ⟨p, hp, hy⟩ := Set.mem_iUnion₂.mp hy
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hp
    rw [P.lowerActiveRegion_normalized he (Finset.mem_filter.mp hq).2.ne] at hy
    exact Set.mem_iUnion₂.mpr ⟨q, hq, hy⟩

theorem upperActiveRegion_inter_measure_zero {e : Euc d} (he : e ≠ 0)
    {p q : Euc d × ℝ} (hp : p ∈ P.normalizedUpperPlanes e)
    (hq : q ∈ P.normalizedUpperPlanes e) (hpq : p ≠ q) :
    μHE[d - 1] (P.upperActiveRegion e he p ∩ P.upperActiveRegion e he q) = 0 := by
  have hp' := P.mem_normalizedUpperPlanes_inner hp
  have hq' := P.mem_normalizedUpperPlanes_inner hq
  apply normalized_plane_tie_measure_zero he hp' hq' hpq
    ((P.isCompact_upperActiveRegion he hp).inter_right
      (P.isCompact_upperActiveRegion he hq).isClosed)
    ((P.convex_upperActiveRegion he hp).inter (P.convex_upperActiveRegion he hq))
  · intro x hx
    exact hx.1.1.1
  · intro x hx
    have hh := hx.1.2.trans hx.2.2.symm
    simpa only [planeParameter, hp', hq', div_one] using hh

theorem lowerActiveRegion_inter_measure_zero {e : Euc d} (he : e ≠ 0)
    {p q : Euc d × ℝ} (hp : p ∈ P.normalizedLowerPlanes e)
    (hq : q ∈ P.normalizedLowerPlanes e) (hpq : p ≠ q) :
    μHE[d - 1] (P.lowerActiveRegion e he p ∩ P.lowerActiveRegion e he q) = 0 := by
  have hp' := P.mem_normalizedLowerPlanes_inner hp
  have hq' := P.mem_normalizedLowerPlanes_inner hq
  apply normalized_plane_tie_measure_zero he hp' hq' hpq
    ((P.isCompact_lowerActiveRegion he hp).inter_right
      (P.isCompact_lowerActiveRegion he hq).isClosed)
    ((P.convex_lowerActiveRegion he hp).inter (P.convex_lowerActiveRegion he hq))
  · intro x hx
    exact hx.1.1.1
  · intro x hx
    have hh := hx.1.2.trans hx.2.2.symm
    simpa only [planeParameter, hp', hq', div_one] using hh

/-- The upper endpoint regions partition the actual base up to surface-null ties. -/
theorem projectedBase_restrict_eq_sum_upper {e : Euc d} (he : e ≠ 0) :
    (μHE[d - 1]).restrict (P.projectedBase e he) =
      ∑ p ∈ P.normalizedUpperPlanes e, (μHE[d - 1]).restrict (P.upperActiveRegion e he p) := by
  classical
  let F := P.normalizedUpperPlanes e
  have hrep : P.projectedBase e he = ⋃ p : F, P.upperActiveRegion e he p := by
    rw [P.projectedBase_eq_iUnion_normalizedUpper he]
    ext y
    simp only [Set.mem_iUnion]
    constructor
    · rintro ⟨p, hp, hy⟩
      exact ⟨⟨p, hp⟩, hy⟩
    · rintro ⟨p, hy⟩
      exact ⟨p.val, p.property, hy⟩
  have hdisj : Pairwise (fun p q : F => AEDisjoint (μHE[d - 1])
      (P.upperActiveRegion e he p) (P.upperActiveRegion e he q)) := by
    intro p q hpq
    exact P.upperActiveRegion_inter_measure_zero he p.property q.property
      (fun h => hpq (Subtype.ext h))
  rw [hrep, Measure.restrict_iUnion_ae hdisj]
  · exact Measure.sum_coe_finset F
      (fun p => (μHE[d - 1]).restrict (P.upperActiveRegion e he p))
  · intro p
    exact (P.isCompact_upperActiveRegion he p.property).isClosed.measurableSet.nullMeasurableSet

theorem projectedBase_restrict_eq_sum_lower {e : Euc d} (he : e ≠ 0) :
    (μHE[d - 1]).restrict (P.projectedBase e he) =
      ∑ p ∈ P.normalizedLowerPlanes e, (μHE[d - 1]).restrict (P.lowerActiveRegion e he p) := by
  classical
  let F := P.normalizedLowerPlanes e
  have hrep : P.projectedBase e he = ⋃ p : F, P.lowerActiveRegion e he p := by
    rw [P.projectedBase_eq_iUnion_normalizedLower he]
    ext y
    simp only [Set.mem_iUnion]
    constructor
    · rintro ⟨p, hp, hy⟩
      exact ⟨⟨p, hp⟩, hy⟩
    · rintro ⟨p, hy⟩
      exact ⟨p.val, p.property, hy⟩
  have hdisj : Pairwise (fun p q : F => AEDisjoint (μHE[d - 1])
      (P.lowerActiveRegion e he p) (P.lowerActiveRegion e he q)) := by
    intro p q hpq
    exact P.lowerActiveRegion_inter_measure_zero he p.property q.property
      (fun h => hpq (Subtype.ext h))
  rw [hrep, Measure.restrict_iUnion_ae hdisj]
  · exact Measure.sum_coe_finset F
      (fun p => (μHE[d - 1]).restrict (P.lowerActiveRegion e he p))
  · intro p
    exact (P.isCompact_lowerActiveRegion he p.property).isClosed.measurableSet.nullMeasurableSet

theorem integral_projectedBase_eq_sum_upper {e : Euc d} (he : e ≠ 0)
    {f : Euc d → ℝ} (hf : IntegrableOn f (P.projectedBase e he) (μHE[d - 1])) :
    (∫ y in P.projectedBase e he, f y ∂μHE[d - 1]) =
      ∑ p ∈ P.normalizedUpperPlanes e, ∫ y in P.upperActiveRegion e he p, f y ∂μHE[d - 1] := by
  rw [P.projectedBase_restrict_eq_sum_upper he]
  apply integral_finsetSum_measure
  intro p _
  exact hf.mono_set (fun _ hy => hy.1)

theorem integral_projectedBase_eq_sum_lower {e : Euc d} (he : e ≠ 0)
    {f : Euc d → ℝ} (hf : IntegrableOn f (P.projectedBase e he) (μHE[d - 1])) :
    (∫ y in P.projectedBase e he, f y ∂μHE[d - 1]) =
      ∑ p ∈ P.normalizedLowerPlanes e, ∫ y in P.lowerActiveRegion e he p, f y ∂μHE[d - 1] := by
  rw [P.projectedBase_restrict_eq_sum_lower he]
  apply integral_finsetSum_measure
  intro p _
  exact hf.mono_set (fun _ hy => hy.1)

end ConvexPolytope
end BouRabeeGwynne
