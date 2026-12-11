import PositiveQMetric.S18.O1MeasRelax
import PositiveQMetric.S18.O17LocMeas
import PositiveQMetric.S18.T18D1R4Meas

/-!
# O1-Meas, part 2: the lower half of a fixed certificate's validity is universally measurable

A certificate's validity (`S17.WallCertificate.Valid`) has ten clauses. This file splits it
(`o1meas_valid_iff`) into
* the **lower half** `O1MeasLowerValid`: the comparison (13.14) and the three literal lower tests (outer wall, cut
  walls, cut neighbourhoods) — every clause is "for all pairs of points, an inequality between lower semicontinuous
  functionals of the metrics";
* the **upper half** `O1MeasUpperValid`: the two gate charts and the four actual upper routes.

For a fixed certificate, the lower half is a **universally measurable** event of any Borel family of metrics
(`o1meas_lowerValid_umeas`): each clause is co-analytic, the complement of the projection of a Borel set (A.2's
lower semicontinuity of the constrained speed infimum on a compact constraint, `t18d1r4_measurable_csi`, and the
identification of the internal distance with it, `e24_csi_eq_internal`). The cut neighbourhoods need a compact
`cutK` and Borel `cutJ` (`O1MeasLowerReg`); the walls' constraints are compact by definition.

The fixed-certificate event of `S18/O1Meas.lean` then splits as pinning ∩ lower ∩ upper (`o1meas_fixed_eq`), and
the lower event of a Borel rule is null-measurable for the law of the field (`o1meas_lower_nullMeasurable`), with
no continuity input.
-/

set_option autoImplicit false
noncomputable section

open Set MeasureTheory Filter Topology
open scoped ENNReal NNReal
open LQGMetric.MetricGeometry

namespace PositiveQMetric

open Assembly Interfaces HigherDimLQGMetric S17

local instance o1measLSCSC (d : ℕ) : SecondCountableTopology (LSCMetric (Space d)) :=
  TopologicalSpace.secondCountableTopology_induced _ _ _

/-! ## §1. The split of validity -/

section Split

variable {X : Type*} [MetricSpace X]

/-- **The lower half of validity**: comparison and the three literal lower tests. -/
def O1MeasLowerValid (cert : WallCertificate X) (D E : LSCMetric X) : Prop :=
  MetricComparable D.toExtMetric E.toExtMetric cert.cstar cert.C ∧
  (∀ x y : cert.outerWall.constraint,
    cert.outerWall.coordinate x = cert.outerWall.low →
    cert.outerWall.coordinate y = cert.outerWall.high →
    ENNReal.ofReal cert.aWall ≤ D.toExtMetric.internal cert.outerWall.constraint (x, y)) ∧
  (∀ R s, ∀ x y : (cert.cutWall R s).constraint,
    (cert.cutWall R s).coordinate x = (cert.cutWall R s).low →
    (cert.cutWall R s).coordinate y = (cert.cutWall R s).high →
    ENNReal.ofReal (cert.cutWallLow R s) ≤
      D.toExtMetric.internal (cert.cutWall R s).constraint (x, y)) ∧
  (∀ R x y (hx : x ∈ cert.cutK R) (hy : y ∈ cert.cutK R),
    x ∈ cert.cutJ R false → y ∈ cert.cutJ R true →
    ENNReal.ofReal (cert.cutLow R) ≤ D.toExtMetric.internal (cert.cutK R) (⟨x, hx⟩, ⟨y, hy⟩))

/-- **The upper half of validity**: the gate charts and the actual upper routes. -/
def O1MeasUpperValid (cert : WallCertificate X) (_D E : LSCMetric X) (eligible : Set (X × X)) : Prop :=
  (∀ i, StrictGateAccess E.toExtMetric (cert.leafOuter i) (cert.leafHole i)
    (cert.leafΓ E.toExtMetric i) cert.T) ∧
  (∀ R s, GateAccessProperty E.toExtMetric (cert.cutOuter R s) (cert.cutHole R s)
    (cert.cutΓ E.toExtMetric R s) cert.T) ∧
  (∀ i p q, p ∈ cert.leafH i → q ∈ cert.leafH i →
    ∃ γ : Path (E.toExtMetric.pt p) (E.toExtMetric.pt q),
      (∀ t, γ t ∈ E.toExtMetric.pt '' cert.leafK i) ∧
      pathLength γ ≤ ENNReal.ofReal (cert.stub i)) ∧
  (∀ i j p q, p ∈ cert.leafH i → q ∈ cert.leafH j →
    ∃ γ : Path (E.toExtMetric.pt p) (E.toExtMetric.pt q),
      (∀ t, γ t ∈ E.toExtMetric.pt '' cert.buffers cert.genIndex) ∧
      pathLength γ ≤ ENNReal.ofReal cert.LT) ∧
  (∀ R p q, p ∈ cert.cutH R false → q ∈ cert.cutH R true →
    ∃ γ : Path (E.toExtMetric.pt p) (E.toExtMetric.pt q),
      (∀ t, E.toExtMetric.val (γ t) ∈ cert.upperTube ∩ cert.U) ∧
      pathLength γ ≤ ENNReal.ofReal (cert.markUpper R + 2 * cert.ηcut)) ∧
  (∀ x y, (x, y) ∈ eligible → ∃ (p q : X)
      (left : Path (E.toExtMetric.pt x) (E.toExtMetric.pt p))
      (right : Path (E.toExtMetric.pt y) (E.toExtMetric.pt q))
      (tree : Path (E.toExtMetric.pt p) (E.toExtMetric.pt q)),
      pathLength left ≠ ∞ ∧ pathLength right ≠ ∞ ∧ pathLength tree ≤ ENNReal.ofReal cert.LT ∧
      HigherDimLQGMetric.pathWeightedLength (cert.weight ∘ E.toExtMetric.val) left ≤
        ENNReal.ofReal cert.η₀ ∧
      HigherDimLQGMetric.pathWeightedLength (cert.weight ∘ E.toExtMetric.val) right ≤
        ENNReal.ofReal cert.η₀ ∧
      (∀ t, E.toExtMetric.val (tree t) ∈ cert.upperTube) ∧
      (∀ t, E.toExtMetric.val (left t) ∈ cert.Ui) ∧ (∀ t, E.toExtMetric.val (right t) ∈ cert.Ui) ∧
      (∀ t, E.toExtMetric.val (tree t) ∈ cert.Ui))

/-- **Validity is the lower half and the upper half.** -/
theorem o1meas_valid_iff (cert : WallCertificate X) (D E : LSCMetric X) (eligible : Set (X × X)) :
    cert.Valid D E eligible ↔ O1MeasLowerValid cert D E ∧ O1MeasUpperValid cert D E eligible := by
  constructor
  · intro h
    exact ⟨⟨h.comparable, h.outerLower, h.cutWallLower, h.cutLower⟩,
      ⟨h.leafChart, h.cutChart, h.stubRoute, h.networkRoute, h.cutMiddleRoute, h.insertionRoute⟩⟩
  · rintro ⟨⟨h1, h2, h3, h4⟩, ⟨h5, h6, h7, h8, h9, h10⟩⟩
    exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩

/-- The deterministic regularity the lower half needs beyond the certificate's own fields: compact cut
neighbourhoods `cutK` and Borel cut contact locations `cutJ`. -/
structure O1MeasLowerReg [MeasurableSpace X] (cert : WallCertificate X) : Prop where
  cutK_compact : ∀ R, IsCompact (cert.cutK R)
  cutJ_meas : ∀ R s, MeasurableSet (cert.cutJ R s)

end Split

/-! ## §2. Universal measurability of the lower half -/

section Lower

variable {d : ℕ} {S : Type*} [MeasurableSpace S] [StandardBorelSpace S]

/-- Joint measurability of the evaluation of a measurable metric-valued map. -/
theorem o1meas_eval_measurable (Dm : S → LSCMetric (Space d)) (hD : Measurable Dm) :
    Measurable (fun q : S × (Space d × Space d) => (Dm q.1).toExtMetric q.2) :=
  o17loc_eval_measurable.comp ((hD.comp measurable_fst).prodMk measurable_snd)

/-- Joint measurability of A.2's constrained speed infimum of a measurable metric-valued map (compact `K`). -/
theorem o1meas_csi_measurable (Dm : S → LSCMetric (Space d)) (hD : Measurable Dm)
    {K : Set (Space d)} (hK : IsCompact K) :
    Measurable (fun q : S × (Space d × Space d) =>
      Appendix.constrainedSpeedInf (fun u v => (Dm q.1).toExtMetric (u, v)) K q.2.1 q.2.2) := by
  have hc : Measurable (fun q : S × (Space d × Space d) =>
      ((Dm q.1, q.2) : LSCMetric (Space d) × (Space d × Space d))) :=
    (hD.comp measurable_fst).prodMk measurable_snd
  have h2 := (t18d1r4_measurable_csi hK).comp hc
  exact h2

/-- **The comparison (13.14) is a universally measurable event.** -/
theorem o1meas_comparable_umeas (Dm Em : S → LSCMetric (Space d)) (hD : Measurable Dm)
    (hE : Measurable Em) (cs C : ℝ) :
    LQGMetric.UMeasurableSet {s | MetricComparable (Dm s).toExtMetric (Em s).toExtMetric cs C} := by
  have hevD := o1meas_eval_measurable Dm hD
  have hevE := o1meas_eval_measurable Em hE
  have h1 : MeasurableSet {q : S × (Space d × Space d) |
      ENNReal.ofReal cs * (Dm q.1).toExtMetric q.2 ≤ (Em q.1).toExtMetric q.2} :=
    measurableSet_le (hevD.const_mul _) hevE
  have h2 : MeasurableSet {q : S × (Space d × Space d) |
      (Em q.1).toExtMetric q.2 ≤ ENNReal.ofReal C * (Dm q.1).toExtMetric q.2} :=
    measurableSet_le hevE (hevD.const_mul _)
  have e : {s | MetricComparable (Dm s).toExtMetric (Em s).toExtMetric cs C} =
      {s : S | 0 < cs ∧ cs ≤ C} ∩
        ({s | ∀ xy : Space d × Space d, (s, xy) ∈ {q : S × (Space d × Space d) |
          ENNReal.ofReal cs * (Dm q.1).toExtMetric q.2 ≤ (Em q.1).toExtMetric q.2}} ∩
        {s | ∀ xy : Space d × Space d, (s, xy) ∈ {q : S × (Space d × Space d) |
          (Em q.1).toExtMetric q.2 ≤ ENNReal.ofReal C * (Dm q.1).toExtMetric q.2}}) := by
    ext s
    simp only [mem_ofPred_eq, mem_inter_iff]
    constructor
    · intro h
      exact ⟨⟨h.lower_pos, h.constants_le⟩, fun xy => h.lower xy.1 xy.2, fun xy => h.upper xy.1 xy.2⟩
    · rintro ⟨⟨h0, h1⟩, hl, hu⟩
      exact ⟨h0, h1, fun x y => hl (x, y), fun x y => hu (x, y)⟩
  rw [e]
  refine LQGMetric.UMeasurableSet.inter ?_ (LQGMetric.UMeasurableSet.inter
    (LQGMetric.UMeasurableSet.setOf_forall h1) (LQGMetric.UMeasurableSet.setOf_forall h2))
  by_cases hc : 0 < cs ∧ cs ≤ C
  · have : {s : S | 0 < cs ∧ cs ≤ C} = univ := eq_univ_of_forall fun _ => hc
    rw [this]; exact LQGMetric.UMeasurableSet.univ
  · have : {s : S | 0 < cs ∧ cs ≤ C} = ∅ := eq_empty_of_forall_notMem fun _ h => hc h
    rw [this]; exact LQGMetric.UMeasurableSet.empty

/-- **A literal lower test on a compact constraint is a universally measurable event**: for compact `K` and Borel
`A`, `B`, the event "every pair of points of `K`, the first in `A` and the second in `B`, is at internal distance
`≥ a` in `K`". -/
theorem o1meas_lowerTest_umeas (Dm : S → LSCMetric (Space d)) (hD : Measurable Dm)
    {K A B : Set (Space d)} (hK : IsCompact K) (hA : MeasurableSet A) (hB : MeasurableSet B) (a : ℝ) :
    LQGMetric.UMeasurableSet {s | ∀ x y : K, (x : Space d) ∈ A → (y : Space d) ∈ B →
      ENNReal.ofReal a ≤ (Dm s).toExtMetric.internal K (x, y)} := by
  have hcsi := o1meas_csi_measurable Dm hD hK
  have hKm : MeasurableSet K := hK.isClosed.measurableSet
  set R : Set (S × (Space d × Space d)) := {q | q.2.1 ∈ K → q.2.2 ∈ K → q.2.1 ∈ A → q.2.2 ∈ B →
    ENNReal.ofReal a ≤
      Appendix.constrainedSpeedInf (fun u v => (Dm q.1).toExtMetric (u, v)) K q.2.1 q.2.2} with hRdef
  have hR : MeasurableSet R := by
    have hle : MeasurableSet {q : S × (Space d × Space d) | ENNReal.ofReal a ≤
        Appendix.constrainedSpeedInf (fun u v => (Dm q.1).toExtMetric (u, v)) K q.2.1 q.2.2} :=
      measurableSet_le measurable_const hcsi
    have h1 : MeasurableSet {q : S × (Space d × Space d) | q.2.1 ∈ K} := hKm.preimage measurable_snd.fst
    have h2 : MeasurableSet {q : S × (Space d × Space d) | q.2.2 ∈ K} := hKm.preimage measurable_snd.snd
    have h3 : MeasurableSet {q : S × (Space d × Space d) | q.2.1 ∈ A} := hA.preimage measurable_snd.fst
    have h4 : MeasurableSet {q : S × (Space d × Space d) | q.2.2 ∈ B} := hB.preimage measurable_snd.snd
    have e : R = {q : S × (Space d × Space d) | q.2.1 ∈ K}ᶜ ∪
        ({q : S × (Space d × Space d) | q.2.2 ∈ K}ᶜ ∪
        ({q : S × (Space d × Space d) | q.2.1 ∈ A}ᶜ ∪
        ({q : S × (Space d × Space d) | q.2.2 ∈ B}ᶜ ∪
        {q : S × (Space d × Space d) | ENNReal.ofReal a ≤
          Appendix.constrainedSpeedInf (fun u v => (Dm q.1).toExtMetric (u, v)) K q.2.1 q.2.2}))) := by
      ext q
      simp only [hRdef, mem_ofPred_eq, mem_union, mem_compl_iff]
      tauto
    rw [e]
    exact h1.compl.union (h2.compl.union (h3.compl.union (h4.compl.union hle)))
  have e : {s | ∀ x y : K, (x : Space d) ∈ A → (y : Space d) ∈ B →
      ENNReal.ofReal a ≤ (Dm s).toExtMetric.internal K (x, y)} =
      {s | ∀ xy : Space d × Space d, (s, xy) ∈ R} := by
    ext s
    simp only [mem_ofPred_eq, hRdef]
    constructor
    · intro H xy hx hy ha hb
      have := H ⟨xy.1, hx⟩ ⟨xy.2, hy⟩ ha hb
      rwa [← e24_csi_eq_internal] at this
    · intro H x y ha hb
      have := H ((x : Space d), (y : Space d)) x.2 y.2 ha hb
      rwa [e24_csi_eq_internal (Dm s).toExtMetric K x y] at this
  rw [e]
  exact LQGMetric.UMeasurableSet.setOf_forall hR

/-- **The lower half of a fixed certificate's validity is universally measurable** for any Borel family of metrics
(regular cut neighbourhoods). -/
theorem o1meas_lowerValid_umeas (cert : WallCertificate (Space d)) (hreg : O1MeasLowerReg cert)
    (Dm Em : S → LSCMetric (Space d)) (hD : Measurable Dm) (hE : Measurable Em) :
    LQGMetric.UMeasurableSet {s | O1MeasLowerValid cert (Dm s) (Em s)} := by
  have hlev : ∀ (w : CoordinateWall (Space d)) (t : ℝ), MeasurableSet {u : Space d | w.coordinate u = t} :=
    fun w t => (isClosed_eq w.coordinate.continuous continuous_const).measurableSet
  -- the outer wall
  have hO := o1meas_lowerTest_umeas Dm hD cert.outerWall.compact_constraint
    (hlev cert.outerWall cert.outerWall.low) (hlev cert.outerWall cert.outerWall.high) cert.aWall
  -- the cut walls
  have hW : LQGMetric.UMeasurableSet {s | ∀ R s', ∀ x y : (cert.cutWall R s').constraint,
      (cert.cutWall R s').coordinate x = (cert.cutWall R s').low →
      (cert.cutWall R s').coordinate y = (cert.cutWall R s').high →
      ENNReal.ofReal (cert.cutWallLow R s') ≤
        (Dm s).toExtMetric.internal (cert.cutWall R s').constraint (x, y)} := by
    have e : {s | ∀ R s', ∀ x y : (cert.cutWall R s').constraint,
        (cert.cutWall R s').coordinate x = (cert.cutWall R s').low →
        (cert.cutWall R s').coordinate y = (cert.cutWall R s').high →
        ENNReal.ofReal (cert.cutWallLow R s') ≤
          (Dm s).toExtMetric.internal (cert.cutWall R s').constraint (x, y)} =
        ⋂ R, ⋂ s', {s | ∀ x y : (cert.cutWall R s').constraint,
          ((x : Space d)) ∈ {u : Space d | (cert.cutWall R s').coordinate u = (cert.cutWall R s').low} →
          ((y : Space d)) ∈ {u : Space d | (cert.cutWall R s').coordinate u = (cert.cutWall R s').high} →
          ENNReal.ofReal (cert.cutWallLow R s') ≤
            (Dm s).toExtMetric.internal (cert.cutWall R s').constraint (x, y)} := by
      ext s
      simp only [mem_ofPred_eq, mem_iInter]
    rw [e]
    exact LQGMetric.UMeasurableSet.iInter fun R => LQGMetric.UMeasurableSet.iInter fun s' =>
      o1meas_lowerTest_umeas Dm hD (cert.cutWall R s').compact_constraint
        (hlev _ _) (hlev _ _) (cert.cutWallLow R s')
  -- the cut neighbourhoods
  have hC : LQGMetric.UMeasurableSet {s | ∀ R x y (hx : x ∈ cert.cutK R) (hy : y ∈ cert.cutK R),
      x ∈ cert.cutJ R false → y ∈ cert.cutJ R true →
      ENNReal.ofReal (cert.cutLow R) ≤
        (Dm s).toExtMetric.internal (cert.cutK R) (⟨x, hx⟩, ⟨y, hy⟩)} := by
    have e : {s | ∀ R x y (hx : x ∈ cert.cutK R) (hy : y ∈ cert.cutK R),
        x ∈ cert.cutJ R false → y ∈ cert.cutJ R true →
        ENNReal.ofReal (cert.cutLow R) ≤
          (Dm s).toExtMetric.internal (cert.cutK R) (⟨x, hx⟩, ⟨y, hy⟩)} =
        ⋂ R, {s | ∀ x y : cert.cutK R, (x : Space d) ∈ cert.cutJ R false →
          (y : Space d) ∈ cert.cutJ R true →
          ENNReal.ofReal (cert.cutLow R) ≤ (Dm s).toExtMetric.internal (cert.cutK R) (x, y)} := by
      ext s
      simp only [mem_ofPred_eq, mem_iInter]
      constructor
      · intro H R x y hx hy
        exact H R x y x.2 y.2 hx hy
      · intro H R x y hx hy hxJ hyJ
        exact H R ⟨x, hx⟩ ⟨y, hy⟩ hxJ hyJ
    rw [e]
    exact LQGMetric.UMeasurableSet.iInter fun R =>
      o1meas_lowerTest_umeas Dm hD (hreg.cutK_compact R) (hreg.cutJ_meas R false)
        (hreg.cutJ_meas R true) (cert.cutLow R)
  have hM := o1meas_comparable_umeas Dm Em hD hE cert.cstar cert.C
  have e : {s | O1MeasLowerValid cert (Dm s) (Em s)} =
      {s | MetricComparable (Dm s).toExtMetric (Em s).toExtMetric cert.cstar cert.C} ∩
      ({s | ∀ x y : cert.outerWall.constraint, (x : Space d) ∈
          {u : Space d | cert.outerWall.coordinate u = cert.outerWall.low} →
          (y : Space d) ∈ {u : Space d | cert.outerWall.coordinate u = cert.outerWall.high} →
          ENNReal.ofReal cert.aWall ≤
            (Dm s).toExtMetric.internal cert.outerWall.constraint (x, y)} ∩
      ({s | ∀ R s', ∀ x y : (cert.cutWall R s').constraint,
        (cert.cutWall R s').coordinate x = (cert.cutWall R s').low →
        (cert.cutWall R s').coordinate y = (cert.cutWall R s').high →
        ENNReal.ofReal (cert.cutWallLow R s') ≤
          (Dm s).toExtMetric.internal (cert.cutWall R s').constraint (x, y)} ∩
      {s | ∀ R x y (hx : x ∈ cert.cutK R) (hy : y ∈ cert.cutK R),
        x ∈ cert.cutJ R false → y ∈ cert.cutJ R true →
        ENNReal.ofReal (cert.cutLow R) ≤
          (Dm s).toExtMetric.internal (cert.cutK R) (⟨x, hx⟩, ⟨y, hy⟩)})) := by
    ext s
    rfl
  rw [e]
  exact hM.inter (hO.inter (hW.inter hC))

end Lower

/-! ## §3. Metric-free admissibility and the fixed-certificate event -/

/-- **Metric-free admissibility** of a template–certificate pair at `(Λ, κ)` and placement scale `r`: the
template is `Λ`-bounded, the certificate has slack at `2κ`, and the cubical `rκ`-thickening of its carrier lies
in `Lin ∪ ⋃ holes`. None of these depends on the field. -/
def O1MeasAdm (p : Parameters) (K₀ : T18C7Consts) (r Λ κ : ℝ)
    (τ : T18C7Consts × (T18O1Template p.d × Set (Space p.d)))
    (cert : S17.WallCertificate (Space p.d)) : Prop :=
  O1TplBnd K₀ Λ τ ∧ O1RobustSlack cert p.ξ.1 (2 * κ) ∧
    {x | ∃ y ∈ cert.Z, cubicalRadius (x - y) ≤ r * κ} ⊆ cert.Lin ∪ ⋃ i, cert.leafHole i

/-- **The fixed-certificate event**: the given template and certificate certify the realization (with some
contact set), and the recentred `D` has a continuous coordinate map. -/
def o1measFixed (p : Parameters) (D E : Rule p) (c : ℝ → ℝ) (c₁ : ℝ) (v : ℤ → Space p.d)
    (σ j : ℤ) (z : Space p.d) (τ : T18C7Consts × (T18O1Template p.d × Set (Space p.d)))
    (cert : S17.WallCertificate (Space p.d)) : Set (Distribution p.d) :=
  {h | (∃ eX : Set (Space p.d × Space p.d), O1RealCertWith D E ((64 : ℝ) ^ (j + σ)) (z + v (j + σ))
        (o1certPlaceC7S p.ξ.1 c c₁ τ (z + v (j + σ)) ((64 : ℝ) ^ (j + σ))) h cert eX) ∧
      Continuous (D (t18wlRec ((64 : ℝ) ^ (j + σ)) (z + v (j + σ)) h)).toExtMetric.val}

/-- **The certified set is the union of the fixed-certificate events of the admissible pairs.** -/
theorem o1meas_good_iff (p : Parameters) (D E : Rule p) (c : ℝ → ℝ) (c₁ : ℝ) (K₀ : T18C7Consts)
    (v : ℤ → Space p.d) (σ j : ℤ) (z : Space p.d) (Λ κ : ℝ) (h : Distribution p.d) :
    h ∈ o1slackGood p D E c c₁ K₀ v σ j z Λ κ ↔
      ∃ τ cert, O1MeasAdm p K₀ ((64 : ℝ) ^ (j + σ)) Λ κ τ cert ∧
        h ∈ o1measFixed p D E c c₁ v σ j z τ cert := by
  constructor
  · rintro ⟨τ, cert, eX, hb, hc, hs, hm, hd⟩
    exact ⟨τ, cert, ⟨hb, hs, hm⟩, ⟨eX, hc⟩, hd⟩
  · rintro ⟨τ, cert, ⟨hb, hs, hm⟩, ⟨eX, hc⟩, hd⟩
    exact ⟨τ, cert, eX, hb, hc, hs, hm, hd⟩

/-- **Soundness of codes**: the fixed-certificate event of an admissible pair lies in the certified set. -/
theorem o1meas_fixed_sound (p : Parameters) (D E : Rule p) (c : ℝ → ℝ) (c₁ : ℝ) (K₀ : T18C7Consts)
    (v : ℤ → Space p.d) (σ j : ℤ) (z : Space p.d) {Λ κ : ℝ}
    {τ : T18C7Consts × (T18O1Template p.d × Set (Space p.d))} {cert : S17.WallCertificate (Space p.d)}
    (hadm : O1MeasAdm p K₀ ((64 : ℝ) ^ (j + σ)) Λ κ τ cert) :
    o1measFixed p D E c c₁ v σ j z τ cert ⊆ o1slackGood p D E c c₁ K₀ v σ j z Λ κ :=
  fun h hh => (o1meas_good_iff p D E c c₁ K₀ v σ j z Λ κ h).2 ⟨τ, cert, hadm, hh⟩

/-! ## §4. The fixed-certificate event splits; its lower part is null-measurable -/

/-- The field-free pinning clauses of `O1RealCertWith` (the certificate's data agree with the placed label's). -/
def O1MeasPin {d : ℕ} (θ : T18PDc3bArmData d) (cert : S17.WallCertificate (Space d)) : Prop :=
  cert.weight = ⇑θ.base.w.toContinuousMap ∧ cert.profile = θ.base.f ∧ cert.W = θ.base.W ∧
    cert.U = θ.base.U ∧ cert.Ui = θ.base.Ui ∧ cert.A = θ.base.A ∧ cert.b = θ.base.b ∧
    cert.c1 = θ.base.c1 ∧ cert.a = θ.base.a ∧ cert.buffers = θ.base.buffers ∧
    ENNReal.ofReal cert.ε₀ = θ.base.rInactive ∧ ENNReal.ofReal cert.rRest = θ.base.rGeneral ∧
    cert.outerWall.constraint ⊆ θ.base.B ∧ (∀ i, closure (cert.leafOuter i) ⊆ θ.base.B) ∧
    (∀ R s, closure (cert.cutOuter R s) ⊆ θ.base.B) ∧ cert.body ⊆ θ.base.B ∧ cert.L ⊆ θ.base.B ∧
    (∀ n i, Disjoint (θ.base.other n i) cert.W) ∧ (∀ n i, Disjoint (θ.base.other n i) cert.U) ∧
    0 ≤ cert.b

/-- **The lower event** of a fixed certificate at the placed label `(z + v (j+σ), 64^(j+σ))`. -/
def o1measLower (p : Parameters) (D E : Rule p) (v : ℤ → Space p.d) (σ j : ℤ) (z : Space p.d)
    (cert : S17.WallCertificate (Space p.d)) : Set (Distribution p.d) :=
  {h | O1MeasLowerValid cert (D (t18wlRec ((64 : ℝ) ^ (j + σ)) (z + v (j + σ)) h))
    (E (t18wlRec ((64 : ℝ) ^ (j + σ)) (z + v (j + σ)) h))}

/-- **The upper event** of a fixed template and certificate: the upper half of validity for some contact set
containing the eligible contacts, and a continuous coordinate map for the recentred `D`. -/
def o1measUpper (p : Parameters) (D E : Rule p) (c : ℝ → ℝ) (c₁ : ℝ) (v : ℤ → Space p.d)
    (σ j : ℤ) (z : Space p.d) (τ : T18C7Consts × (T18O1Template p.d × Set (Space p.d)))
    (cert : S17.WallCertificate (Space p.d)) : Set (Distribution p.d) :=
  {h | (∃ eX : Set (Space p.d × Space p.d),
      O1MeasUpperValid cert (D (t18wlRec ((64 : ℝ) ^ (j + σ)) (z + v (j + σ)) h))
        (E (t18wlRec ((64 : ℝ) ^ (j + σ)) (z + v (j + σ)) h)) eX ∧
      ∀ PQ, (h, PQ) ∈ t18pdc3bEligible D ((64 : ℝ) ^ (j + σ)) (z + v (j + σ))
        (o1certPlaceC7S p.ξ.1 c c₁ τ (z + v (j + σ)) ((64 : ℝ) ^ (j + σ))) →
        (PQ.1.1 0, PQ.2.1 1) ∈ eX) ∧
    Continuous (D (t18wlRec ((64 : ℝ) ^ (j + σ)) (z + v (j + σ)) h)).toExtMetric.val}

/-- **The fixed-certificate event is pinning ∩ lower ∩ upper.** (The continuity of the weight along the metric
follows from the continuity of the coordinate map and of the profile.) -/
theorem o1meas_fixed_eq (p : Parameters) (D E : Rule p) (c : ℝ → ℝ) (c₁ : ℝ) (v : ℤ → Space p.d)
    (σ j : ℤ) (z : Space p.d) (τ : T18C7Consts × (T18O1Template p.d × Set (Space p.d)))
    (cert : S17.WallCertificate (Space p.d)) :
    o1measFixed p D E c c₁ v σ j z τ cert =
      {_h | O1MeasPin (o1certPlaceC7S p.ξ.1 c c₁ τ (z + v (j + σ)) ((64 : ℝ) ^ (j + σ))) cert} ∩
        o1measLower p D E v σ j z cert ∩ o1measUpper p D E c c₁ v σ j z τ cert := by
  ext h
  constructor
  · rintro ⟨⟨eX, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19,
      h20, hv, -, hel⟩, hd⟩
    have hv' := (o1meas_valid_iff cert _ _ eX).1 hv
    exact ⟨⟨⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20⟩,
      hv'.1⟩, ⟨eX, hv'.2, hel⟩, hd⟩
  · rintro ⟨⟨⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20⟩,
      hlow⟩, ⟨eX, hup, hel⟩, hd⟩
    have hwc : Continuous cert.weight :=
      Real.continuous_exp.comp (continuous_const.mul cert.profile_continuous)
    exact ⟨⟨eX, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19,
      h20, (o1meas_valid_iff cert _ _ eX).2 ⟨hlow, hup⟩, hwc.comp hd, hel⟩, hd⟩

/-- **The lower event of a Borel rule is null-measurable** for the law of the field (regular cut
neighbourhoods; no continuity input). -/
theorem o1meas_lower_nullMeasurable (p : Parameters) (D E : Rule p) (hD : BorelRule D)
    (hE : BorelRule E) (v : ℤ → Space p.d) (σ j : ℤ) (z : Space p.d)
    (cert : S17.WallCertificate (Space p.d)) (hreg : O1MeasLowerReg cert) :
    NullMeasurableSet (o1measLower p D E v σ j z cert) (i11Law p) := by
  have hrec : Measurable (t18wlRec ((64 : ℝ) ^ (j + σ)) (z + v (j + σ)) :
      Distribution p.d → Distribution p.d) :=
    ((i11_isNormalizedLGF_id p).1.addConst
      (measurable_sphereAvg_left ((64 : ℝ) ^ (j + σ)) (z + v (j + σ))).neg).measurable
  have hU := o1meas_lowerValid_umeas cert hreg
    (fun h => D (t18wlRec ((64 : ℝ) ^ (j + σ)) (z + v (j + σ)) h))
    (fun h => E (t18wlRec ((64 : ℝ) ^ (j + σ)) (z + v (j + σ)) h))
    ((s18_measurable_rule hD).comp hrec) ((s18_measurable_rule hE).comp hrec)
  exact hU.nullMeasurableSet (i11Law p)

end PositiveQMetric

#print axioms PositiveQMetric.o1meas_good_iff
#print axioms PositiveQMetric.o1meas_fixed_sound
#print axioms PositiveQMetric.o1meas_valid_iff
#print axioms PositiveQMetric.o1meas_comparable_umeas
#print axioms PositiveQMetric.o1meas_lowerTest_umeas
#print axioms PositiveQMetric.o1meas_lowerValid_umeas
#print axioms PositiveQMetric.o1meas_fixed_eq
#print axioms PositiveQMetric.o1meas_lower_nullMeasurable
