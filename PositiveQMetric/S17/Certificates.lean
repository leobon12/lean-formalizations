import PositiveQMetric.S17.NetworkRecovery
import PositiveQMetric.S17.WallCrossing
import PositiveQMetric.S17.Profiles
import PositiveQMetric.S11.NetworksOccurrences
import PositiveQMetric.S16.ActualContacts
import Mathlib.Algebra.Order.Field.Pi
import Mathlib.Topology.MetricSpace.Thickening

/-!
# Literal finite wall data and simultaneous strict reserves

SV-17.12; Definition 13.24 and (13.18)--(13.21), paper pp. 73--74,
text lines 3870--3930. Every path below is a path for the shared extended
metric, and every lower bound retains its compact constraint. Finite networks
reuse `BufferedNetwork`; a recovered realization need not remain embedded.
The source's leaf-contact carrier exclusion is imposed only on leaf contact
sets. In particular it is not imposed on either cut contact set (ruling Q7).

These are literal data, rather than a predicate promising insertion, activity,
restoration, contact chronology, or persistence. The existence of such data
from the limiting protected-tree construction is a separate obligation.
-/

set_option autoImplicit false
noncomputable section

open Set Metric
open scoped ENNReal BigOperators

namespace PositiveQMetric.S17

/-- Fixed constants and open regions in SV-17.12. All constants are chosen
before the original path subsequently tested by the signed contract. -/
structure WallParameters (X : Type*) [TopologicalSpace X] where
  ξ : ℝ
  ξ_pos : 0 < ξ
  cstar : ℝ
  C : ℝ
  cstar_pos : 0 < cstar
  constants_le : cstar ≤ C
  collector : Set X
  working : Set X
  dataRegion : Set X
  collector_open : IsOpen collector
  working_open : IsOpen working
  data_open : IsOpen dataRegion
  collector_closure_subset : closure collector ⊆ working
  A : ℝ
  A_pos : 0 < A
  insertionCharge : ℝ
  insertionCharge_pos : 0 < insertionCharge
  inactiveBudget : ℝ
  inactiveBudget_pos : 0 < inactiveBudget
  activeRatio : ℝ
  activeRatio_pos : 0 < activeRatio
  activeThreshold : ℝ
  activeThreshold_pos : 0 < activeThreshold

/-- Finite tree edges with shared vertex incidences, distinguished leaf
stubs and protected middle edges. Subdivision allows each distinguished
route to be an edge. Reference and side-access paths are recorded separately,
so they do not spuriously turn the protected abstract tree into a graph
with cycles. -/
structure WallTreeData {X : Type*} [MetricSpace X] (E : ExtMetric X)
    (nv ne nl nr : ℕ) where
  network : BufferedNetwork E (Fin nv) (Fin ne)
  isTree : (S11.occurrenceGraph network.source network.target).IsTree
  no_loop : ∀ e, network.source e ≠ network.target e
  no_parallel : Function.Injective (fun e => s(network.source e, network.target e))
  leafEdge : Fin nl → Fin ne
  markEdge : Fin nr → Fin ne
  leafVertex : Fin nl → Fin nv
  leaf_incidence : ∀ i, network.source (leafEdge i) = leafVertex i
  leaf_degree : ∀ i, Nat.card ((S11.occurrenceGraph network.source network.target).neighborSet
    (leafVertex i)) = 1
  leafMark : Fin nl → Fin nr
  totalUpper : ℝ
  totalUpper_nonneg : 0 ≤ totalUpper
  edge_total : (∑ e, E.len (network.edge e) 0 1) ≤ ENNReal.ofReal totalUpper
  leafUpper : Fin nl → ℝ
  leafUpper_nonneg : ∀ i, 0 ≤ leafUpper i
  leaf_length : ∀ i, E.len (network.edge (leafEdge i)) 0 1 ≤ ENNReal.ofReal (leafUpper i)
  markUpper : Fin nr → ℝ
  markUpper_nonneg : ∀ i, 0 ≤ markUpper i
  mark_length : ∀ i, E.len (network.edge (markEdge i)) 0 1 ≤ ENNReal.ofReal (markUpper i)
  cutSource : Fin nr → Bool → Fin nv
  cutArc : Fin nr → Bool → ℝ → X
  cutArc_curve : ∀ i side, E.IsCurve (cutArc i side) 0 1
  cutArc_continuous : ∀ i side, ContinuousOn (cutArc i side) (Icc 0 1)
  cutArc_start : ∀ i side, cutArc i side 0 = network.vertex
    (if side then network.target (markEdge i) else network.source (markEdge i))
  cutArc_finish : ∀ i side, cutArc i side 1 = network.vertex (cutSource i side)
  cutTube : Fin nr → Bool → Set X
  cutTube_open : ∀ i side, IsOpen (cutTube i side)
  cutArc_in_tube : ∀ i side, MapsTo (cutArc i side) (Icc 0 1) (cutTube i side)
  cutUpper : ℝ
  cutUpper_pos : 0 < cutUpper
  cutArc_length : ∀ i side, E.len (cutArc i side) 0 1 ≤ ENNReal.ofReal cutUpper

/-- Nested finite gate geometry. Inner holes and open outer buffers are
different sets; closed original contacts lie in the separately recorded
compact contact sets. A cut version uses this same structure without a
carrier-exclusion field. -/
structure WallGateGeometry (X : Type*) [MetricSpace X] where
  hole : Set X
  hole_open : IsOpen hole
  compact_hole_closure : IsCompact (closure hole)
  outer : Set X
  outer_open : IsOpen outer
  contact : Set X
  compact_contact : IsCompact contact
  margin : ℝ
  margin_pos : 0 < margin
  hole_buffer : cthickening margin (closure hole) ⊆ outer
  contact_buffer : cthickening margin contact ⊆ outer

/-- A lower test between two compact cut contact neighborhoods. The
constraint is retained in the statement, including all body points and
both contact sets. It therefore cannot be mistaken for a global distance
lower bound for paths allowed to leave the constraint. -/
structure CompactCutGeometry (X : Type*) [TopologicalSpace X]
    (body left right : Set X) where
  constraint : Set X
  compact_constraint : IsCompact constraint
  body_subset : body ⊆ constraint
  left_subset : left ⊆ constraint
  right_subset : right ⊆ constraint

/-- Fixed coordinate/slab data for one wall. Its metric lower test is
separate, so the very same geometry is used in all recovered metrics. -/
structure CoordinateWall (X : Type*) [TopologicalSpace X] where
  coordinate : C(X, ℝ)
  low : ℝ
  high : ℝ
  low_lt_high : low < high
  region : Set X
  constraint : Set X
  holes : Set X
  compact_constraint : IsCompact constraint
  slab_confinement : region ∩ coordinate ⁻¹' Icc low high ⊆ constraint

/-- Reuse the proved wall-crossing API with a literal recorded lower test. -/
def CoordinateWall.toCompactWallTest {X : Type*} [TopologicalSpace X]
    (w : CoordinateWall X) (D : ExtMetric X) (a : ℝ) (ha : 0 < a)
    (h : ∀ x y : w.constraint, w.coordinate x = w.low → w.coordinate y = w.high →
      ENNReal.ofReal a ≤ D.internal w.constraint (x, y)) : CompactWallTest D where
  coordinate := w.coordinate
  low := w.low
  high := w.high
  low_lt_high := w.low_lt_high
  region := w.region
  constraint := w.constraint
  holes := w.holes
  compact_constraint := w.compact_constraint
  slab_confinement := w.slab_confinement
  lowerCost := a
  lowerCost_pos := ha
  lower_test := h

/-- A closed original-contact test. `K` is the compact allowed connector
constraint, `J` the compact location set, and `H` the compact set of anchors
on the recorded stub or cut arc. This is a sublevel of the actual compact
constrained distance, not an open-buffer distance extended by infinity. -/
def closedGateAccessSet {X : Type*} (E : ExtMetric X)
    (K J H : Set X) (δ₀ : ℝ) : Set X :=
  {x | x ∈ J ∧ ∃ y ∈ H,
    Appendix.constrainedSpeedInf (fun x y => E (x, y)) K x y ≤ ENNReal.ofReal δ₀}

/-- The smaller closed access test is compact by A.2 and compact projection.
No semicontinuity of open intrinsic distance is assumed here. -/
theorem isCompact_closedGateAccessSet {X : Type*} [TopologicalSpace X] [T2Space X]
    (E : LSCMetric X) {K J H : Set X} (hK : IsCompact K)
    (hJ : IsCompact J) (hH : IsCompact H) (δ₀ : ℝ) :
    IsCompact (closedGateAccessSet E.toExtMetric K J H δ₀) := by
  have hE : LowerSemicontinuous (fun p : Unit × (X × X) => E (p.2.1, p.2.2)) :=
    E.lowerSemicontinuous.comp continuous_snd
  have hF := Appendix.lowerSemicontinuous_constrainedSpeedInf
    (fun (_ : Unit) x y => E (x, y)) hE hK
  have hF' : LowerSemicontinuous (fun p : X × X =>
      Appendix.constrainedSpeedInf (fun x y => E (x, y)) K p.1 p.2) :=
    hF.comp (g := fun p : X × X => ((), p))
      (continuous_const.prodMk continuous_id)
  have hc : IsCompact ((J ×ˢ H) ∩ {p : X × X |
      Appendix.constrainedSpeedInf (fun x y => E (x, y)) K p.1 p.2 ≤ ENNReal.ofReal δ₀}) :=
    (hJ.prod hH).inter_right (hF'.isClosed_preimage _)
  have heq : Prod.fst '' ((J ×ˢ H) ∩ {p : X × X |
      Appendix.constrainedSpeedInf (fun x y => E (x, y)) K p.1 p.2 ≤ ENNReal.ofReal δ₀}) =
      closedGateAccessSet E.toExtMetric K J H δ₀ := by
    ext x
    constructor
    · rintro ⟨⟨z, y⟩, ⟨⟨hz, hy⟩, hxy⟩, rfl⟩
      exact ⟨hz, y, hy, hxy⟩
    · rintro ⟨hx, y, hy, hxy⟩
      exact ⟨(x, y), ⟨⟨hx, hy⟩, hxy⟩, rfl⟩
  rw [← heq]
  exact hc.image continuous_fst

/-- Membership in a closed contact test is an upper bound on the literal
shared internal metric, when the location and anchor lie in its constraint. -/
theorem closedGateAccessSet_actual {X : Type*} (E : ExtMetric X)
    {K J H : Set X} (hJK : J ⊆ K) (hHK : H ⊆ K) {δ₀ : ℝ} {x : X}
    (hx : x ∈ closedGateAccessSet E K J H δ₀) :
    ∃ (y : X) (hy : y ∈ H),
      E.internal K (⟨x, hJK hx.1⟩, ⟨y, hHK hy⟩) ≤ ENNReal.ofReal δ₀ := by
  obtain ⟨y, hy, hxy⟩ := hx.2
  refine ⟨y, hy, ?_⟩
  rwa [constrainedSpeedInf_eq_internal E K ⟨x, hJK hx.1⟩ ⟨y, hHK hy⟩] at hxy

/-- Literal compact-contact data of one gate. The anchor set is tied to
the relevant actual route in the enclosing certificate. -/
structure WallGateContactData {X : Type*} [MetricSpace X]
    (E : ExtMetric X) (g : WallGateGeometry X) (δ₀ : ℝ) where
  constraint : Set X
  compact_constraint : IsCompact constraint
  constraint_subset_outer : constraint ⊆ g.outer
  location : Set X
  compact_location : IsCompact location
  location_subset_constraint : location ⊆ constraint
  anchors : Set X
  compact_anchors : IsCompact anchors
  anchors_subset_constraint : anchors ⊆ constraint
  contact_eq : g.contact = closedGateAccessSet E constraint location anchors δ₀

/-- Fixed wall/cut coordinates and body geometry. Successive cut compatibility
is a property of the fixed ambient coordinates on the body, independently
of any subsequent network realization. -/
structure WallCoordinateData (X : Type*) [MetricSpace X]
    (p : WallParameters X) (nl nr nw nx : ℕ) where
  body : Set X
  innerBody : Set X
  compact_body : IsCompact body
  compact_innerBody : IsCompact innerBody
  margin : ℝ
  margin_pos : 0 < margin
  inner_buffer : cthickening margin innerBody ⊆ interior body
  body_buffer : cthickening margin body ⊆ p.collector ∩ p.dataRegion
  leaf : Fin nl → WallGateGeometry X
  leaf_disjoint : Pairwise (fun i j => Disjoint (leaf i).outer (leaf j).outer)
  leaf_outer_local : ∀ i, closure (leaf i).outer ⊆ p.working ∩ p.dataRegion
  cut : Fin nr → Bool → WallGateGeometry X
  cut_pair_disjoint : ∀ i, Disjoint (cut i false).outer (cut i true).outer
  cut_outer_body : ∀ i side, closure (cut i side).outer ⊆ interior body
  leafMark : Fin nl → Fin nr
  cutCoordinate : Fin nr → Bool → C(X, ℝ)
  cut_compatible : ∀ i x, x ∈ body →
    (cutCoordinate i false x < 1 → cutCoordinate i true x = -1) ∧
    (-1 < cutCoordinate i true x → cutCoordinate i false x = 1)
  leaf_own_side : ∀ i x, x ∈ (leaf i).outer →
    cutCoordinate (leafMark i) false x = -1 ∧ cutCoordinate (leafMark i) true x = -1
  leaf_other_side : ∀ i j x, j ≠ leafMark i → x ∈ (leaf i).outer →
    cutCoordinate j false x = 1 ∧ cutCoordinate j true x = 1
  left_cut_levels : ∀ i x, x ∈ (cut i false).contact →
    cutCoordinate i false x ∈ Icc (-(1 / 2 : ℝ)) (1 / 2)
  right_cut_levels : ∀ i x, x ∈ (cut i true).contact →
    cutCoordinate i true x ∈ Icc (-(1 / 2 : ℝ)) (1 / 2)
  walls : Fin nw → CoordinateWall X
  outerWall : Fin nw
  outer_inner : ∀ x ∈ innerBody,
    (walls outerWall).coordinate x ≤ (walls outerWall).low
  outer_exterior : ∀ x ∉ body,
    (walls outerWall).high ≤ (walls outerWall).coordinate x
  cutWall : Fin nr → Bool → Fin nw
  cutWall_coordinate : ∀ i side,
    (walls (cutWall i side)).coordinate = cutCoordinate i side
  cutWall_low : ∀ i side, (walls (cutWall i side)).low = -(1 / 2 : ℝ)
  cutWall_high : ∀ i side, (walls (cutWall i side)).high = 1 / 2
  outerWall_holes : (walls outerWall).holes ⊆ ⋃ i, (leaf i).hole
  cutWall_holes : ∀ i side, (walls (cutWall i side)).holes ⊆ (cut i side).hole
  exitWall : Fin nx → Fin nw
  all_walls : ∀ j, j = outerWall ∨ (∃ i side, j = cutWall i side) ∨ ∃ i, j = exitWall i
  wall_holes : ∀ j, (walls j).holes ⊆
    (⋃ i, (leaf i).hole) ∪ (⋃ i, (cut i false).hole ∪ (cut i true).hole)
  cutLower : ∀ i, CompactCutGeometry X body (cut i false).contact (cut i true).contact

/-- Exact numerical costs in (13.18)--(13.21), with a separately recorded
general-restoration ledger and a rational strict restoration threshold.
The cutoff concerns the original E-arms only. -/
structure WallCostData {X : Type*} [TopologicalSpace X]
    (p : WallParameters X) (nl nr nw : ℕ) where
  lambdaMinus : ℝ
  lambdaMinus_pos : 0 < lambdaMinus
  lambdaPlus : ℝ
  lambdaPlus_pos : 0 < lambdaPlus
  lambdaPlus_lt_one : lambdaPlus < 1
  Bminus : ℝ
  one_lt_Bminus : 1 < Bminus
  Bplus : ℝ
  Bplus_pos : 0 < Bplus
  η₀ : ℝ
  η₀_nonneg : 0 ≤ η₀
  δ₀ : ℝ
  δ₀_pos : 0 < δ₀
  δ : ℝ
  δ₀_lt_δ : δ₀ < δ
  ηcut : ℝ
  ηcut_pos : 0 < ηcut
  treeUpper : ℝ
  treeUpper_nonneg : 0 ≤ treeUpper
  leafUpper : Fin nl → ℝ
  leafUpper_nonneg : ∀ i, 0 ≤ leafUpper i
  markUpper : Fin nr → ℝ
  markUpper_nonneg : ∀ i, 0 ≤ markUpper i
  wallLower : Fin nw → ℝ
  wallLower_pos : ∀ j, 0 < wallLower j
  cutLower : Fin nr → ℝ
  cutLower_pos : ∀ i, 0 < cutLower i
  cprime : ℝ
  cprime_pos : 0 < cprime
  armCutoff : ℝ
  generalUpper : ℝ
  generalUpper_nonneg : 0 ≤ generalUpper
  generalLedger : 2 * δ + treeUpper ≤ generalUpper
  restorationThreshold : ℚ

/-- Metric validity of the recorded compact lower tests. The body,
coordinates, compact constraints and numerical lower bounds are fixed
independently of the metric realizing this proposition. -/
structure WallMetricTests {X : Type*} [MetricSpace X]
    (D : ExtMetric X) {p : WallParameters X} {nl nr nw nx : ℕ}
    (g : WallCoordinateData X p nl nr nw nx) (q : WallCostData p nl nr nw) : Prop where
  wall : ∀ j, ∀ x y : (g.walls j).constraint,
    (g.walls j).coordinate x = (g.walls j).low →
    (g.walls j).coordinate y = (g.walls j).high →
      ENNReal.ofReal (q.wallLower j) ≤ D.internal (g.walls j).constraint (x, y)
  cut : ∀ i, ∀ x y : (g.cutLower i).constraint,
    (x : X) ∈ (g.cut i false).contact → (y : X) ∈ (g.cut i true).contact →
      ENNReal.ofReal (q.cutLower i) ≤ D.internal (g.cutLower i).constraint (x, y)

/-- The previously proved wall theorem can be applied to any realization
of the same literal finite geometry. -/
def WallMetricTests.wallTest {X : Type*} [MetricSpace X]
    {D : ExtMetric X} {p : WallParameters X} {nl nr nw nx : ℕ}
    {g : WallCoordinateData X p nl nr nw nx} {q : WallCostData p nl nr nw}
    (h : WallMetricTests D g q) (j : Fin nw) : CompactWallTest D :=
  (g.walls j).toCompactWallTest D (q.wallLower j) (q.wallLower_pos j) (h.wall j)

/-- The finite list of all numerical slack differences. Sum types retain
every wall and mark, and the five singleton entries retain insertion,
inactive restoration, ratio, arm-cutoff and general restoration slack. -/
def WallCostData.gap {X : Type*} [TopologicalSpace X]
    {p : WallParameters X} {nl nr nw : ℕ} (q : WallCostData p nl nr nw) :
    Fin nw ⊕ (Fin nr ⊕ (Fin nr ⊕ Fin 5)) → ℝ
  | .inl j => q.Bminus * q.wallLower j - 2 * p.A
  | .inr (.inl i) => q.cprime * q.lambdaMinus * q.cutLower i -
      (2 * q.Bplus * q.δ + q.lambdaPlus * (q.markUpper i + 2 * q.ηcut))
  | .inr (.inr (.inl i)) => q.lambdaMinus * q.cutLower i - 2 * p.activeThreshold
  | .inr (.inr (.inr i)) =>
    if i = 0 then p.insertionCharge / 2 - (2 * q.η₀ + q.lambdaPlus * q.treeUpper) / p.cstar
    else if i = 1 then p.inactiveBudget - ∑ j, (2 * q.δ + q.leafUpper j)
    else if i = 2 then p.activeRatio - q.cprime
    else if i = 3 then q.armCutoff - p.C * p.A / q.lambdaMinus
    else (q.restorationThreshold : ℝ) - q.generalUpper

/-- Literal positive finite reserve, without a contract or persistence field. -/
def WallCostData.Strict {X : Type*} [TopologicalSpace X]
    {p : WallParameters X} {nl nr nw : ℕ} (q : WallCostData p nl nr nw) : Prop :=
  ∀ i, 0 < q.gap i

/-- Finitely many strict numerical inequalities have one positive margin.
This includes empty leaf/wall families and does not take a minimum over an
empty set of protected marks. -/
theorem WallCostData.exists_common_margin {X : Type*} [TopologicalSpace X]
    {p : WallParameters X} {nl nr nw : ℕ} {q : WallCostData p nl nr nw}
    (h : q.Strict) : ∃ ρ : ℝ, 0 < ρ ∧ ∀ i, ρ < q.gap i := by
  obtain ⟨ρ, hρ, hg⟩ := Pi.exists_forall_pos_add_lt (x := fun _ => (0 : ℝ)) h
  exact ⟨ρ, hρ, by simpa only [zero_add] using hg⟩

/-- The wall reserve (13.18), for every recorded wall including exit tests. -/
theorem WallCostData.Strict.wall {X : Type*} [TopologicalSpace X]
    {p : WallParameters X} {nl nr nw : ℕ} {q : WallCostData p nl nr nw}
    (h : q.Strict) (j : Fin nw) : 2 * p.A < q.Bminus * q.wallLower j := by
  have hg := h (.inl j)
  simpa only [WallCostData.gap, sub_pos] using hg

/-- The insertion reserve (13.19) charges both complete weighted sides. -/
theorem WallCostData.Strict.insertion {X : Type*} [TopologicalSpace X]
    {p : WallParameters X} {nl nr nw : ℕ} {q : WallCostData p nl nr nw}
    (h : q.Strict) :
    (2 * q.η₀ + q.lambdaPlus * q.treeUpper) / p.cstar < p.insertionCharge / 2 := by
  have hg := h (.inr (.inr (.inr 0)))
  simpa only [WallCostData.gap, ite_eq_left, sub_pos] using hg

/-- The protected shortcut reserve (13.20). -/
theorem WallCostData.Strict.shortcut {X : Type*} [TopologicalSpace X]
    {p : WallParameters X} {nl nr nw : ℕ} {q : WallCostData p nl nr nw}
    (h : q.Strict) (i : Fin nr) :
    2 * q.Bplus * q.δ + q.lambdaPlus * (q.markUpper i + 2 * q.ηcut) <
      q.cprime * q.lambdaMinus * q.cutLower i := by
  have hg := h (.inr (.inl i))
  simpa only [WallCostData.gap, sub_pos] using hg

/-- The inactive one-charge-per-leaf reserve (13.21). -/
theorem WallCostData.Strict.inactive {X : Type*} [TopologicalSpace X]
    {p : WallParameters X} {nl nr nw : ℕ} {q : WallCostData p nl nr nw}
    (h : q.Strict) : (∑ i, (2 * q.δ + q.leafUpper i)) < p.inactiveBudget := by
  have hg := h (.inr (.inr (.inr 1)))
  simpa [WallCostData.gap] using hg

/-- The active threshold uses the source factor one half, without a
minimum over an empty family of protected marks. -/
theorem WallCostData.Strict.threshold {X : Type*} [TopologicalSpace X]
    {p : WallParameters X} {nl nr nw : ℕ} {q : WallCostData p nl nr nw}
    (h : q.Strict) (i : Fin nr) : 2 * p.activeThreshold < q.lambdaMinus * q.cutLower i := by
  have hg := h (.inr (.inr (.inl i)))
  simpa only [WallCostData.gap, sub_pos] using hg

/-- The chart budget is strictly larger than the original local E-arm cap. -/
theorem WallCostData.Strict.original_arm_cutoff {X : Type*} [TopologicalSpace X]
    {p : WallParameters X} {nl nr nw : ℕ} {q : WallCostData p nl nr nw}
    (h : q.Strict) : p.C * p.A / q.lambdaMinus < q.armCutoff := by
  have hg := h (.inr (.inr (.inr 3)))
  simpa [WallCostData.gap] using hg

/-- A rational strict restoration threshold exceeds the full recorded ledger. -/
theorem WallCostData.Strict.general {X : Type*} [TopologicalSpace X]
    {p : WallParameters X} {nl nr nw : ℕ} {q : WallCostData p nl nr nw}
    (h : q.Strict) : q.generalUpper < (q.restorationThreshold : ℝ) := by
  have hg := h (.inr (.inr (.inr 4)))
  simpa [WallCostData.gap] using hg

/-- The fixed signed profile, its compact positive carrier and literal
pointwise weight bounds. Cut contacts have no carrier-exclusion condition.
The single open upper tube will contain every recovered upper route. -/
structure WallProfileData {d : ℕ} {p : WallParameters (Space d)}
    {nl nr nw nx : ℕ} (g : WallCoordinateData (Space d) p nl nr nw nx)
    (q : WallCostData p nl nr nw) where
  profile : Space d → ℝ
  smooth : SmoothCompactlySupportedIn (p.collector ∩ p.dataRegion) profile
  carrier : Set (Space d)
  compact_carrier : IsCompact carrier
  positive_subset : {x | 0 < profile x} ⊆ carrier
  carrier_buffer : cthickening g.margin carrier ⊆ g.innerBody ∪ ⋃ i, (g.leaf i).hole
  leaf_contact_avoids : ∀ i,
    Disjoint (cthickening g.margin (g.leaf i).contact) carrier
  upperTube : Set (Space d)
  upperTube_open : IsOpen upperTube
  global_weight : ∀ x, q.lambdaMinus ≤ Real.exp (-p.ξ * profile x) ∧
    Real.exp (-p.ξ * profile x) ≤ q.Bplus
  upper_weight : ∀ x ∈ upperTube, Real.exp (-p.ξ * profile x) ≤ q.lambdaPlus
  wall_weight : ∀ j x, x ∈ (g.walls j).constraint →
    (g.walls j).low ≤ (g.walls j).coordinate x →
    (g.walls j).coordinate x ≤ (g.walls j).high →
    x ∉ (g.walls j).holes → q.Bminus ≤ Real.exp (-p.ξ * profile x)

/-- The positive carrier has the source's stated localization. -/
theorem WallProfileData.carrier_subset {d : ℕ} {p : WallParameters (Space d)}
    {nl nr nw nx : ℕ} {g : WallCoordinateData (Space d) p nl nr nw nx}
    {q : WallCostData p nl nr nw} (f : WallProfileData g q) :
    f.carrier ⊆ g.innerBody ∪ ⋃ i, (g.leaf i).hole :=
  (self_subset_cthickening f.carrier).trans f.carrier_buffer

/-- Leaf deletion endpoints avoid the carrier. No such statement is made
or required of cut-access endpoints. -/
theorem WallProfileData.leaf_contact_disjoint {d : ℕ} {p : WallParameters (Space d)}
    {nl nr nw nx : ℕ} {g : WallCoordinateData (Space d) p nl nr nw nx}
    {q : WallCostData p nl nr nw} (f : WallProfileData g q) (i : Fin nl) :
    Disjoint (g.leaf i).contact f.carrier :=
  (f.leaf_contact_avoids i).mono_left (self_subset_cthickening _)

end PositiveQMetric.S17

#print axioms PositiveQMetric.S17.WallCostData.exists_common_margin
