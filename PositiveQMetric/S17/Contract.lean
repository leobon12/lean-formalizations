import PositiveQMetric.S17.GateCharts
import PositiveQMetric.S17.Insertion
import PositiveQMetric.S17.SufficiencyHole

/-!
# SV-17.12 and SV-17.16: a finite wall certificate implies the signed local contract

Definition 13.24, (13.18)–(13.21) and Lemma 13.25 (first sentence), paper
pp. 73–75, text lines 3870–3982; Proposition 13.19's three clauses
(text lines 3612–3622) in the strict/local form approved by ruling Q7.

`WallCertificate` records the *literal fixed data* of Definition 13.24: regions,
bodies, the outer wall and the cut walls as metric-free coordinate walls, the
leaf and cut gates (buffers, holes, compact connector constraints, compact
locations and anchor sets of the closed contact tests), the profile and its
compact positive carrier, and all numerical constants with the strict
reserves (13.18)–(13.21) as fields. Nothing in it mentions a metric.

`WallCertificate.Valid D E` is the list of metric facts the proof uses, each a
literal lower test, an actual route with an upper cost, or a gate-chart
universal conclusion (the latter is proved from recorded annuli by
`gateAccess_of_annuli`). It contains no activity, restoration or insertion
conclusion.

`WallCertificate.signedContract` proves the contract (`SignedLocalContract`):
1. insertion below `a/2` for every eligible pair, and unchanged weighted cost of
   retained pieces outside the collector;
2. every globally admissible path is active or has a strict restoration of
   original `E`-cost `< ε₀`;
3. every globally admissible path has a strict restoration below `r_rest`.

Leaf contact sets avoid the carrier (their locations do); cut contact sets are
unrestricted (ruling Q7 C1).
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology LQGMetric.MetricGeometry
open scoped ENNReal

namespace PositiveQMetric.S17

/-- Retained original pieces outside the support of the profile have
unchanged weighted cost (Proposition 13.19(1), second sentence). -/
theorem weightedLen_eq_len_of_profile_zero {X : Type*} (D : ExtMetric X) (ξ : ℝ)
    (f : X → ℝ) (P : ℝ → X) {s t : ℝ} (hst : s ≤ t) (hzero : ∀ r ∈ Icc s t, f (P r) = 0) :
    D.weightedLen (fun x => Real.exp (-ξ * f x)) P s t = D.len P s t := by
  have hw : ∀ r ∈ Icc s t, Real.exp (-ξ * f (P r)) = 1 := fun r hr => by
    rw [hzero r hr, mul_zero, Real.exp_zero]
  apply le_antisymm
  · have := HigherDimLQGMetric.weightedLength_le_ofReal_mul_curveLength
      (w := fun x : D.Space => Real.exp (-ξ * f (D.val x))) (P := D.pt ∘ P) (a := s) (b := t)
      (M := 1) (fun r hr => (hw r hr).le)
    rw [ENNReal.ofReal_one, one_mul] at this
    exact this
  · have := HigherDimLQGMetric.ofReal_mul_curveLength_le_weightedLength
      (w := fun x : D.Space => Real.exp (-ξ * f (D.val x))) (P := D.pt ∘ P) (a := s) (b := t)
      (m := 1) hst (fun r hr => (hw r hr).ge)
    rw [ENNReal.ofReal_one, one_mul] at this
    exact this

/-- Proposition 13.19 in the strict/local form of ruling Q7: the signed local
contract of a fixed profile `f` (weight `e^{-ξ f}`) for the pair `(D, E)`. -/
structure SignedLocalContract {X : Type*} [MetricSpace X] (D E : ExtMetric X)
    (ξ : ℝ) (f : X → ℝ) (collector W U Ui : Set X) (A b c1 a ε₀ rRest : ℝ)
    (buffers : ℕ → Set X) (eligible : Set (X × X)) : Prop where
  insertion : ∀ x y, (x, y) ∈ eligible →
    D.weightedDistOn (fun z => Real.exp (-ξ * f z)) Ui (x, y) < ENNReal.ofReal (a / 2)
  retained : ∀ (P : ℝ → X) (s t : ℝ), s ≤ t → (∀ r ∈ Icc s t, P r ∉ collector) →
    D.weightedLen (fun z => Real.exp (-ξ * f z)) P s t = D.len P s t
  activeOrInactive : ∀ P : C(unitInterval, X),
    FinitePathAdmissible D (fun z => Real.exp (-ξ * f z)) W A (IccExtend zero_le_one P) →
    ActiveInterval D E (fun z => Real.exp (-ξ * f z)) U b c1 (IccExtend zero_le_one P) ∨
      StrictRestoration E f buffers (ENNReal.ofReal ε₀) P
  general : ∀ P : C(unitInterval, X),
    FinitePathAdmissible D (fun z => Real.exp (-ξ * f z)) W A (IccExtend zero_le_one P) →
    StrictRestoration E f buffers (ENNReal.ofReal rRest) P

/-- SV-17.12: the literal, metric-free data of a finite wall certificate with
its strict numerical reserves. -/
structure WallCertificate (X : Type*) [MetricSpace X] where
  /-- comparison constants (13.14) -/
  cstar : ℝ
  C : ℝ
  ξ : ℝ
  /-- span bound, insertion charge, inactive budget, active ratio/threshold -/
  A : ℝ
  a : ℝ
  ε₀ : ℝ
  c1 : ℝ
  cprime : ℝ
  b : ℝ
  rRest : ℝ
  /-- weight bounds and costs -/
  lamMinus : ℝ
  lamPlus : ℝ
  Bminus : ℝ
  Bplus : ℝ
  T : ℝ
  δ₀ : ℝ
  δ : ℝ
  ηcut : ℝ
  η₀ : ℝ
  LT : ℝ
  aWall : ℝ
  /-- regions: collector, working region, active region `U`, insertion region,
  compact body `L`, inner body, excursion body (body plus gate buffers) -/
  collector : Set X
  W : Set X
  U : Set X
  Ui : Set X
  L : Set X
  Lin : Set X
  body : Set X
  /-- profile and compact carrier -/
  profile : X → ℝ
  Z : Set X
  /-- connection-buffer catalog (countable, e.g. rational polycubes) -/
  buffers : ℕ → Set X
  /-- leaves -/
  m : ℕ
  nr : ℕ
  leafOuter : Fin m → Set X
  leafHole : Fin m → Set X
  leafK : Fin m → Set X
  leafJ : Fin m → Set X
  leafH : Fin m → Set X
  stub : Fin m → ℝ
  leafIndex : Fin m → ℕ
  genIndex : ℕ
  leafMark : Fin m → Fin nr
  /-- outer wall and cut walls (fixed coordinates) -/
  outerWall : CoordinateWall X
  cutWall : Fin nr → Bool → CoordinateWall X
  cutWallLow : Fin nr → Bool → ℝ
  /-- cut gates -/
  cutOuter : Fin nr → Bool → Set X
  cutHole : Fin nr → Bool → Set X
  cutKc : Fin nr → Bool → Set X
  cutJ : Fin nr → Bool → Set X
  cutH : Fin nr → Bool → Set X
  cutK : Fin nr → Set X
  cutLow : Fin nr → ℝ
  markUpper : Fin nr → ℝ
  upperTube : Set X
  -- positivity and numerical reserves (13.18)–(13.21)
  cstar_pos : 0 < cstar
  A_nonneg : 0 ≤ A
  a_pos : 0 < a
  lamMinus_pos : 0 < lamMinus
  lamPlus_pos : 0 < lamPlus
  Bminus_pos : 0 < Bminus
  Bplus_nonneg : 0 ≤ Bplus
  δ₀_nonneg : 0 ≤ δ₀
  δ₀_lt_δ : δ₀ < δ
  ηcut_nonneg : 0 ≤ ηcut
  η₀_nonneg : 0 ≤ η₀
  LT_nonneg : 0 ≤ LT
  cprime_pos : 0 < cprime
  cprime_lt : cprime < c1
  stub_nonneg : ∀ i, 0 ≤ stub i
  markUpper_nonneg : ∀ R, 0 ≤ markUpper R
  cutLow_pos : ∀ R, 0 < cutLow R
  aWall_pos : 0 < aWall
  cutWallLow_pos : ∀ R s, 0 < cutWallLow R s
  /-- (13.18) for the outer wall and every cut wall -/
  reserve_wall : 2 * A < Bminus * aWall
  reserve_cutWall : ∀ R s, 2 * A < Bminus * cutWallLow R s
  /-- (13.19) -/
  reserve_insertion : (2 * η₀ + lamPlus * LT) / cstar < a / 2
  /-- (13.20) -/
  reserve_shortcut : ∀ R, 2 * Bplus * δ + lamPlus * (markUpper R + 2 * ηcut) <
    cprime * lamMinus * cutLow R
  reserve_threshold : ∀ R, b < lamMinus * cutLow R
  /-- (13.21) -/
  reserve_inactive : (∑ i, (2 * δ + stub i)) < ε₀
  /-- the general ledger `2δ + L_T < r_rest` -/
  reserve_general : 2 * δ + LT < rRest
  /-- the original-arm cutoff of the charts exceeds `C A / λ₋` -/
  reserve_cutoff : C * A / lamMinus ≤ T
  -- profile bounds (Definition 13.24(5))
  weight_lower : ∀ x, lamMinus ≤ Real.exp (-ξ * profile x)
  weight_upper : ∀ x, Real.exp (-ξ * profile x) ≤ Bplus
  weight_tube : ∀ x ∈ upperTube, Real.exp (-ξ * profile x) ≤ lamPlus
  profile_continuous : Continuous profile
  profile_support : ∀ x, x ∉ collector → profile x = 0
  carrier_compact : IsCompact Z
  carrier_pos : ∀ x, 0 < profile x → x ∈ Z
  carrier_sub : Z ⊆ Lin ∪ ⋃ i, leafHole i
  wall_weight : ∀ x ∈ outerWall.constraint, x ∉ outerWall.holes →
    outerWall.low ≤ outerWall.coordinate x → outerWall.coordinate x ≤ outerWall.high →
    Bminus ≤ Real.exp (-ξ * profile x)
  cutWall_weight : ∀ R s x, x ∈ (cutWall R s).constraint → x ∉ (cutWall R s).holes →
    (cutWall R s).low ≤ (cutWall R s).coordinate x →
    (cutWall R s).coordinate x ≤ (cutWall R s).high → Bminus ≤ Real.exp (-ξ * profile x)
  -- outer wall geometry (Definition 13.24(2))
  Lin_sub_L : Lin ⊆ L
  L_sub_body : L ⊆ body
  L_sub_W : L ⊆ W
  outer_region : ∀ x, (x ∈ L ∨ outerWall.coordinate x = outerWall.high) → x ∈ outerWall.region
  outer_constraint_W : outerWall.constraint ⊆ W
  outer_inner : ∀ x ∈ Lin, outerWall.coordinate x ≤ outerWall.low
  outer_exterior : ∀ x, x ∉ L → outerWall.high ≤ outerWall.coordinate x
  outer_holes : outerWall.holes ⊆ ⋃ i, leafHole i
  -- leaf gates
  leafOuter_open : ∀ i, IsOpen (leafOuter i)
  leafHole_sub : ∀ i, leafHole i ⊆ leafOuter i
  leafHole_body : ∀ i, leafHole i ⊆ body
  leafOuter_W : ∀ i, closure (leafOuter i) ⊆ W
  leafOuter_disjoint : Pairwise (fun i j => Disjoint (leafOuter i) (leafOuter j))
  leafOuter_buffer : ∀ i, leafOuter i ⊆ buffers (leafIndex i)
  leafOuter_gen : ∀ i, leafOuter i ⊆ buffers genIndex
  leafK_buffer : ∀ i, leafK i ⊆ buffers (leafIndex i)
  leafK_gen : ∀ i, leafK i ⊆ buffers genIndex
  leafJ_K : ∀ i, leafJ i ⊆ leafK i
  leafH_K : ∀ i, leafH i ⊆ leafK i
  leafJ_outer : ∀ i, leafJ i ⊆ leafOuter i
  leafJ_compact : ∀ i, IsCompact (leafJ i)
  leafK_compact : ∀ i, IsCompact (leafK i)
  leafH_compact : ∀ i, IsCompact (leafH i)
  leafMark_injective : Function.Injective leafMark
  -- cut walls and cut gates (Definition 13.24(2)–(3))
  cut_low : ∀ R s, (cutWall R s).low = -(1 / 2)
  cut_high : ∀ R s, (cutWall R s).high = 1 / 2
  cut_compatible : ∀ R x, x ∈ body →
    ((cutWall R false).coordinate x < 1 → (cutWall R true).coordinate x = -1) ∧
    (-1 < (cutWall R true).coordinate x → (cutWall R false).coordinate x = 1)
  leaf_own_side : ∀ i x, x ∈ leafOuter i →
    (cutWall (leafMark i) false).coordinate x = -1 ∧ (cutWall (leafMark i) true).coordinate x = -1
  leaf_other_side : ∀ i R x, R ≠ leafMark i → x ∈ leafOuter i →
    (cutWall R false).coordinate x = 1 ∧ (cutWall R true).coordinate x = 1
  cut_region : ∀ R s, body ⊆ (cutWall R s).region
  body_W : body ⊆ W
  body_U : body ⊆ U
  cutOuter_open : ∀ R s, IsOpen (cutOuter R s)
  cutHole_sub : ∀ R s, cutHole R s ⊆ cutOuter R s
  cutOuter_W : ∀ R s, closure (cutOuter R s) ⊆ W
  cut_holes : ∀ R s, (cutWall R s).holes ⊆ cutHole R s
  leaf_cut_disjoint : ∀ i R s, Disjoint (leafOuter i) (cutOuter R s)
  body_cutK : ∀ R, body ⊆ cutK R
  cutJ_K : ∀ R s, cutJ R s ⊆ cutKc R s
  cutH_K : ∀ R s, cutH R s ⊆ cutKc R s
  cutKc_U : ∀ R s, cutKc R s ⊆ U

/-- Membership of a metric point in an image set, read in ambient coordinates. -/
theorem val_mem_of_mem_image {X : Type*} {E : ExtMetric X} {K : Set X} {z : E.Space}
    (h : z ∈ E.pt '' K) : E.val z ∈ K := by
  obtain ⟨x, hx, rfl⟩ := h
  exact hx

/-- Three actual paths (the last one reversed) concatenate to an actual path
with the summed length bound and the common confinement. -/
theorem exists_three_piece_path {X : Type*} (E : ExtMetric X) {x p q y : X} {S : Set X}
    (γ1 : Path (E.pt x) (E.pt p)) (γ2 : Path (E.pt p) (E.pt q)) (γ3 : Path (E.pt y) (E.pt q))
    (h1 : ∀ t, γ1 t ∈ E.pt '' S) (h2 : ∀ t, γ2 t ∈ E.pt '' S) (h3 : ∀ t, γ3 t ∈ E.pt '' S)
    {l1 l2 l3 : ℝ} (hl1 : 0 ≤ l1) (hl2 : 0 ≤ l2) (hl3 : 0 ≤ l3)
    (hγ1 : pathLength γ1 ≤ ENNReal.ofReal l1) (hγ2 : pathLength γ2 ≤ ENNReal.ofReal l2)
    (hγ3 : pathLength γ3 ≤ ENNReal.ofReal l3) :
    ∃ Q : Path (E.pt x) (E.pt y), (∀ t, Q t ∈ E.pt '' S) ∧
      pathLength Q ≤ ENNReal.ofReal (l1 + l2 + l3) := by
  refine ⟨(γ1.trans γ2).trans γ3.symm, ?_, ?_⟩
  · intro t
    have hz : ((γ1.trans γ2).trans γ3.symm) t ∈ range ((γ1.trans γ2).trans γ3.symm) :=
      mem_range_self _
    rw [Path.trans_range, Path.trans_range, Path.symm_range] at hz
    rcases hz with (⟨u, hu⟩ | ⟨u, hu⟩) | ⟨u, hu⟩
    · rw [← hu]; exact h1 u
    · rw [← hu]; exact h2 u
    · rw [← hu]; exact h3 u
  · rw [pathLength_trans, pathLength_trans, pathLength_symm,
      ENNReal.ofReal_add (add_nonneg hl1 hl2) hl3, ENNReal.ofReal_add hl1 hl2]
    exact add_le_add (add_le_add hγ1 hγ2) hγ3

namespace WallCertificate

variable {X : Type*} [MetricSpace X] (cert : WallCertificate X)

/-- The weight `e^{-ξ f}` of the recorded profile. -/
def weight : X → ℝ := fun x => Real.exp (-cert.ξ * cert.profile x)

/-- The closed leaf contact test (threshold `δ₀`) for a metric `E`. -/
def leafΓ (E : ExtMetric X) (i : Fin cert.m) : Set X :=
  closedGateAccessSet E (cert.leafK i) (cert.leafJ i) (cert.leafH i) cert.δ₀

/-- The closed cut contact test (threshold `δ₀`) for a metric `E`. -/
def cutΓ (E : ExtMetric X) (R : Fin cert.nr) (s : Bool) : Set X :=
  closedGateAccessSet E (cert.cutKc R s) (cert.cutJ R s) (cert.cutH R s) cert.δ₀

/-- SV-17.12, metric validity of a certificate for the pair `(D, E)`: the
recorded lower tests, gate-chart conclusions and actual upper routes. -/
structure Valid (D E : LSCMetric X) (eligible : Set (X × X)) : Prop where
  comparable : MetricComparable D.toExtMetric E.toExtMetric cert.cstar cert.C
  outerLower : ∀ x y : cert.outerWall.constraint,
    cert.outerWall.coordinate x = cert.outerWall.low →
    cert.outerWall.coordinate y = cert.outerWall.high →
    ENNReal.ofReal cert.aWall ≤ D.toExtMetric.internal cert.outerWall.constraint (x, y)
  cutWallLower : ∀ R s, ∀ x y : (cert.cutWall R s).constraint,
    (cert.cutWall R s).coordinate x = (cert.cutWall R s).low →
    (cert.cutWall R s).coordinate y = (cert.cutWall R s).high →
    ENNReal.ofReal (cert.cutWallLow R s) ≤
      D.toExtMetric.internal (cert.cutWall R s).constraint (x, y)
  /-- the lower test between the two compact cut neighbourhoods (Definition 13.24(3)) -/
  cutLower : ∀ R x y (hx : x ∈ cert.cutK R) (hy : y ∈ cert.cutK R),
    x ∈ cert.cutJ R false → y ∈ cert.cutJ R true →
    ENNReal.ofReal (cert.cutLow R) ≤ D.toExtMetric.internal (cert.cutK R) (⟨x, hx⟩, ⟨y, hy⟩)
  /-- strict leaf charts (finding F1): the contact differs from the arm's hole endpoint -/
  leafChart : ∀ i, StrictGateAccess E.toExtMetric (cert.leafOuter i) (cert.leafHole i)
    (cert.leafΓ E.toExtMetric i) cert.T
  cutChart : ∀ R s, GateAccessProperty E.toExtMetric (cert.cutOuter R s) (cert.cutHole R s)
    (cert.cutΓ E.toExtMetric R s) cert.T
  /-- the leaf stub joins any two anchors of its own gate inside the gate constraint -/
  stubRoute : ∀ i p q, p ∈ cert.leafH i → q ∈ cert.leafH i →
    ∃ γ : Path (E.toExtMetric.pt p) (E.toExtMetric.pt q),
      (∀ t, γ t ∈ E.toExtMetric.pt '' cert.leafK i) ∧
      pathLength γ ≤ ENNReal.ofReal (cert.stub i)
  /-- the whole network joins anchors of any two leaf gates -/
  networkRoute : ∀ i j p q, p ∈ cert.leafH i → q ∈ cert.leafH j →
    ∃ γ : Path (E.toExtMetric.pt p) (E.toExtMetric.pt q),
      (∀ t, γ t ∈ E.toExtMetric.pt '' cert.buffers cert.genIndex) ∧
      pathLength γ ≤ ENNReal.ofReal cert.LT
  /-- the two short cut arcs and the protected middle join the two cut anchors,
  inside the upper tube and `U` -/
  cutMiddleRoute : ∀ R p q, p ∈ cert.cutH R false → q ∈ cert.cutH R true →
    ∃ γ : Path (E.toExtMetric.pt p) (E.toExtMetric.pt q),
      (∀ t, E.toExtMetric.val (γ t) ∈ cert.upperTube ∩ cert.U) ∧
      pathLength γ ≤ ENNReal.ofReal (cert.markUpper R + 2 * cert.ηcut)
  /-- insertion: two exterior-port accesses of weighted cost `≤ η₀` and a tree
  route of length `≤ L_T` in the upper tube, inside the insertion region -/
  insertionRoute : ∀ x y, (x, y) ∈ eligible → ∃ (p q : X)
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
      (∀ t, E.toExtMetric.val (tree t) ∈ cert.Ui)

variable [T2Space X]

omit [T2Space X] in
theorem leafΓ_sub (E : ExtMetric X) (i : Fin cert.m) :
    cert.leafΓ E i ⊆ cert.leafOuter i := fun _ hx => cert.leafJ_outer i hx.1

theorem isClosed_leafΓ (E : LSCMetric X) (i : Fin cert.m) :
    IsClosed (cert.leafΓ E.toExtMetric i) :=
  (isCompact_closedGateAccessSet E (cert.leafK_compact i) (cert.leafJ_compact i)
    (cert.leafH_compact i) cert.δ₀).isClosed

omit [T2Space X] in
/-- Finding F1: the leaf contact sets carry no condition relating them to the carrier `Z`
(Definition 13.24(2)'s "disjoint from Z" is incompatible with Prop. 13.19's construction,
`gateChart_not_disjoint_carrier_of_weight`); the leaf charts are strict instead
(`Valid.leafChart`). -/
theorem leafΓ_sub_J (E : ExtMetric X) (i : Fin cert.m) : cert.leafΓ E i ⊆ cert.leafJ i :=
  fun _ hx => hx.1

theorem δ_nonneg : 0 ≤ cert.δ := cert.δ₀_nonneg.trans cert.δ₀_lt_δ.le

/-- Leaf routes between closed contacts of one gate: access, stub, access. -/
theorem leafRoute {D E : LSCMetric X} {eligible : Set (X × X)} (hv : cert.Valid D E eligible)
    (i : Fin cert.m) (x y : X) (hx : x ∈ cert.leafΓ E.toExtMetric i)
    (hy : y ∈ cert.leafΓ E.toExtMetric i) :
    ∃ Q : Path (E.toExtMetric.pt x) (E.toExtMetric.pt y),
      (∀ u, Q u ∈ E.toExtMetric.pt '' cert.buffers (cert.leafIndex i)) ∧
      pathLength Q ≤ ENNReal.ofReal (2 * cert.δ + cert.stub i) := by
  have hδ := cert.δ_nonneg
  obtain ⟨p, hp, γ1, hγ1K, hγ1⟩ := exists_access_path_of_closedGate E.toExtMetric
    (cert.leafJ_K i) (cert.leafH_K i) cert.δ₀_nonneg cert.δ₀_lt_δ hx
  obtain ⟨q, hq, γ3, hγ3K, hγ3⟩ := exists_access_path_of_closedGate E.toExtMetric
    (cert.leafJ_K i) (cert.leafH_K i) cert.δ₀_nonneg cert.δ₀_lt_δ hy
  obtain ⟨γ2, hγ2K, hγ2⟩ := hv.stubRoute i p q hp hq
  have himg : E.toExtMetric.pt '' cert.leafK i ⊆
      E.toExtMetric.pt '' cert.buffers (cert.leafIndex i) := image_mono (cert.leafK_buffer i)
  obtain ⟨Q, hQ, hQlen⟩ := exists_three_piece_path E.toExtMetric γ1 γ2 γ3
    (fun t => himg (hγ1K t)) (fun t => himg (hγ2K t)) (fun t => himg (hγ3K t))
    hδ (cert.stub_nonneg i) hδ hγ1.le hγ2 hγ3.le
  exact ⟨Q, hQ, hQlen.trans (le_of_eq (by ring_nf))⟩

/-- General routes between closed contacts of any two leaf gates. -/
theorem generalRoute {D E : LSCMetric X} {eligible : Set (X × X)} (hv : cert.Valid D E eligible)
    (i j : Fin cert.m) (x y : X) (hx : x ∈ cert.leafΓ E.toExtMetric i)
    (hy : y ∈ cert.leafΓ E.toExtMetric j) :
    ∃ Q : Path (E.toExtMetric.pt x) (E.toExtMetric.pt y),
      (∀ u, Q u ∈ E.toExtMetric.pt '' cert.buffers cert.genIndex) ∧
      pathLength Q ≤ ENNReal.ofReal (2 * cert.δ + cert.LT) := by
  have hδ := cert.δ_nonneg
  obtain ⟨p, hp, γ1, hγ1K, hγ1⟩ := exists_access_path_of_closedGate E.toExtMetric
    (cert.leafJ_K i) (cert.leafH_K i) cert.δ₀_nonneg cert.δ₀_lt_δ hx
  obtain ⟨q, hq, γ3, hγ3K, hγ3⟩ := exists_access_path_of_closedGate E.toExtMetric
    (cert.leafJ_K j) (cert.leafH_K j) cert.δ₀_nonneg cert.δ₀_lt_δ hy
  obtain ⟨γ2, hγ2K, hγ2⟩ := hv.networkRoute i j p q hp hq
  obtain ⟨Q, hQ, hQlen⟩ := exists_three_piece_path E.toExtMetric γ1 γ2 γ3
    (fun t => image_mono (cert.leafK_gen i) (hγ1K t)) hγ2K
    (fun t => image_mono (cert.leafK_gen j) (hγ3K t))
    hδ cert.LT_nonneg hδ hγ1.le hγ2 hγ3.le
  exact ⟨Q, hQ, hQlen.trans (le_of_eq (by ring_nf))⟩

/-- Cut routes: two accesses of weight `≤ B₊` and the protected middle in the
upper tube. -/
theorem cutRoute {D E : LSCMetric X} {eligible : Set (X × X)} (hv : cert.Valid D E eligible)
    (R : Fin cert.nr) (x y : X) (hx : x ∈ cert.cutΓ E.toExtMetric R false)
    (hy : y ∈ cert.cutΓ E.toExtMetric R true) :
    ∃ (p q : X) (left : Path (E.toExtMetric.pt x) (E.toExtMetric.pt p))
      (right : Path (E.toExtMetric.pt y) (E.toExtMetric.pt q))
      (middle : Path (E.toExtMetric.pt p) (E.toExtMetric.pt q)),
      pathLength left ≤ ENNReal.ofReal cert.δ ∧ pathLength right ≤ ENNReal.ofReal cert.δ ∧
      pathLength middle ≤ ENNReal.ofReal (cert.markUpper R + 2 * cert.ηcut) ∧
      (∀ r, cert.weight (E.toExtMetric.val (left r)) ≤ cert.Bplus) ∧
      (∀ r, cert.weight (E.toExtMetric.val (right r)) ≤ cert.Bplus) ∧
      (∀ r, cert.weight (E.toExtMetric.val (middle r)) ≤ cert.lamPlus) ∧
      (∀ r, E.toExtMetric.val (left r) ∈ cert.U) ∧ (∀ r, E.toExtMetric.val (right r) ∈ cert.U) ∧
      (∀ r, E.toExtMetric.val (middle r) ∈ cert.U) := by
  obtain ⟨p, hp, γ1, hγ1K, hγ1⟩ := exists_access_path_of_closedGate E.toExtMetric
    (cert.cutJ_K R false) (cert.cutH_K R false) cert.δ₀_nonneg cert.δ₀_lt_δ hx
  obtain ⟨q, hq, γ3, hγ3K, hγ3⟩ := exists_access_path_of_closedGate E.toExtMetric
    (cert.cutJ_K R true) (cert.cutH_K R true) cert.δ₀_nonneg cert.δ₀_lt_δ hy
  obtain ⟨γ2, hγ2U, hγ2⟩ := hv.cutMiddleRoute R p q hp hq
  exact ⟨p, q, γ1, γ3, γ2, hγ1.le, hγ3.le, hγ2, fun r => cert.weight_upper _,
    fun r => cert.weight_upper _, fun r => cert.weight_tube _ (hγ2U r).1,
    fun r => cert.cutKc_U R false (val_mem_of_mem_image (hγ1K r)),
    fun r => cert.cutKc_U R true (val_mem_of_mem_image (hγ3K r)), fun r => (hγ2U r).2⟩

/-- SV-17.13–16, the path clauses for one tested original path, with every
span and curve hypothesis only on intervals whose image lies in a set `W'`
containing the wall constraint, the closed gate buffers, the body and `L`. With
`W' = W` this is the global contract; with `W' = W ∩ B` the local one. -/
theorem pathClauses (D E : LSCMetric X) (eligible : Set (X × X))
    (hv : cert.Valid D E eligible) {W' : Set X} (hW' : W' ⊆ cert.W)
    (hconstr : cert.outerWall.constraint ⊆ W') (hleafW' : ∀ i, closure (cert.leafOuter i) ⊆ W')
    (hcutW' : ∀ R s, closure (cert.cutOuter R s) ⊆ W') (hbodyW' : cert.body ⊆ W')
    (hLW' : cert.L ⊆ W') (P : C(unitInterval, X))
    (hcD : WCurve D.toExtMetric W' (IccExtend zero_le_one P))
    (hcE : WCurve E.toExtMetric W' (IccExtend zero_le_one P))
    (hspan : WSpan D.toExtMetric cert.weight W' cert.A (IccExtend zero_le_one P))
    (h0 : IccExtend zero_le_one P 0 ∉ cert.W) (h1 : IccExtend zero_le_one P 1 ∉ cert.W) :
    (ActiveInterval D.toExtMetric E.toExtMetric cert.weight cert.U cert.b cert.c1
        (IccExtend zero_le_one P) ∨
      StrictRestoration E.toExtMetric cert.profile cert.buffers (ENNReal.ofReal cert.ε₀) P) ∧
    StrictRestoration E.toExtMetric cert.profile cert.buffers (ENNReal.ofReal cert.rRest) P := by
  have hcomp := hv.comparable
  have hδ := cert.δ_nonneg
  have hPc : Continuous (IccExtend zero_le_one P) := P.continuous.Icc_extend'
  have h0' : IccExtend zero_le_one P 0 ∉ W' := fun h => h0 (hW' h)
  have h1' : IccExtend zero_le_one P 1 ∉ W' := fun h => h1 (hW' h)
  have hwit : ∀ u ∈ Icc (0 : ℝ) 1, IccExtend zero_le_one P u ∈ cert.Z →
      Nonempty (BodyVisitWitness (IccExtend zero_le_one P) cert.leafHole cert.body u) :=
    fun u hu huZ => bodyVisitWitness_of_outerWall
      (cert.outerWall.toCompactWallTest D.toExtMetric cert.aWall cert.aWall_pos hv.outerLower)
      cert.A_nonneg cert.Bminus_pos cert.reserve_wall cert.wall_weight cert.Lin_sub_L
      cert.outer_region hconstr cert.outer_inner cert.outer_exterior
      cert.leafHole cert.outer_holes cert.L_sub_body cert.leafHole_body hPc.continuousOn
      hcD hspan (fun h => h0' (hLW' h)) (fun h => h1' (hLW' h)) cert.carrier_sub hu huZ
  refine ⟨?_, ?_⟩
  · by_cases hact : ActiveInterval D.toExtMetric E.toExtMetric cert.weight cert.U cert.b cert.c1
        (IccExtend zero_le_one P)
    · exact Or.inl hact
    · right
      exact inactive_strictRestoration_of_strictGates hcomp cert.profile cert.weight cert.A_nonneg
        cert.lamMinus_pos cert.weight_lower cert.reserve_cutoff cert.buffers cert.leafIndex
        cert.leafOuter cert.leafHole (cert.leafΓ E.toExtMetric) cert.body cert.Z
        cert.leafOuter_open cert.leafHole_sub hleafW' cert.leafOuter_buffer
        cert.leafOuter_disjoint (cert.isClosed_leafΓ E) (cert.leafΓ_sub E.toExtMetric)
        cert.carrier_compact cert.carrier_pos hv.leafChart
        P hcE hspan h0' h1' hwit _ hact
        (active_of_cross_leaf_excursion hcomp cert.A_nonneg cert.lamMinus_pos cert.weight_lower
          cert.reserve_cutoff cert.Bminus_pos cert.Bplus_nonneg cert.lamPlus_pos.le hδ
          cert.ηcut_nonneg cert.cprime_pos cert.cprime_lt cert.leafOuter cert.leafMark
          cert.leafMark_injective
          (fun R s => (cert.cutWall R s).toCompactWallTest D.toExtMetric (cert.cutWallLow R s)
            (cert.cutWallLow_pos R s) (hv.cutWallLower R s))
          cert.cut_low cert.cut_high cert.cut_compatible cert.leaf_own_side cert.leaf_other_side
          cert.cut_region hbodyW' cert.body_U cert.cutWall_weight cert.reserve_cutWall
          cert.cutOuter cert.cutHole (cert.cutΓ E.toExtMetric) cert.cutOuter_open cert.cutHole_sub
          hcutW' cert.cut_holes cert.leaf_cut_disjoint hv.cutChart cert.cutK
          cert.body_cutK cert.cutLow cert.markUpper cert.cutLow_pos cert.markUpper_nonneg
          (fun R x y hx hy hxΓ hyΓ => hv.cutLower R x y hx hy hxΓ.1 hyΓ.1) (cert.cutRoute hv)
          cert.reserve_shortcut cert.reserve_threshold
          hPc.continuousOn hcD hcE hspan)
        cert.stub hδ cert.stub_nonneg cert.reserve_inactive (cert.leafRoute hv)
  · exact general_strictRestoration_of_strictGates hcomp cert.profile cert.weight cert.A_nonneg
      cert.lamMinus_pos cert.weight_lower cert.reserve_cutoff cert.buffers cert.genIndex
      cert.leafOuter cert.leafHole (cert.leafΓ E.toExtMetric) cert.body cert.Z
      cert.leafOuter_open cert.leafHole_sub hleafW' cert.leafOuter_gen
      (cert.leafΓ_sub E.toExtMetric) cert.carrier_compact
      cert.carrier_pos hv.leafChart P hcE hspan
      h0' h1' hwit hδ cert.LT_nonneg cert.reserve_general (cert.generalRoute hv)

/-- Insertion (Proposition 13.19(1)) from the recorded insertion routes. -/
theorem insertionClause (D E : LSCMetric X) (eligible : Set (X × X))
    (hv : cert.Valid D E eligible) (x y : X) (hxy : (x, y) ∈ eligible) :
    D.toExtMetric.weightedDistOn cert.weight cert.Ui (x, y) < ENNReal.ofReal (cert.a / 2) := by
  obtain ⟨p, q, left, right, tree, hlf, hrf, htree, hlc, hrc, htube, hlU, hrU, htU⟩ :=
    hv.insertionRoute x y hxy
  exact weighted_internal_lt_of_insertion D.toExtMetric _ cert.Ui
    (insertion_of_weighted_access_tree_paths D.toExtMetric E.toExtMetric hv.comparable cert.weight
      cert.Ui x y p q cert.η₀_nonneg cert.lamPlus_pos cert.LT_nonneg cert.a_pos
      cert.reserve_insertion left right tree hlf hrf htree hlc hrc
      (fun t => cert.weight_tube _ (htube t)) hlU hrU htU)

/-- SV-17.12/16 (Lemma 13.25, first sentence): a valid finite wall certificate
with its strict reserves implies the signed local contract with the recorded
constants, for every globally admissible finite path. -/
theorem signedContract (D E : LSCMetric X) (eligible : Set (X × X))
    (hv : cert.Valid D E eligible) :
    SignedLocalContract D.toExtMetric E.toExtMetric cert.ξ cert.profile cert.collector cert.W
      cert.U cert.Ui cert.A cert.b cert.c1 cert.a cert.ε₀ cert.rRest cert.buffers eligible := by
  have hclauses : ∀ P : C(unitInterval, X),
      FinitePathAdmissible D.toExtMetric cert.weight cert.W cert.A (IccExtend zero_le_one P) →
      _ := fun P hadm => by
    have hPc : Continuous (IccExtend zero_le_one P) := P.continuous.Icc_extend'
    have hD : D.toExtMetric.IsCurve (IccExtend zero_le_one P) 0 1 :=
      ⟨zero_le_one, D.continuousOn_of_finite_len hPc.continuousOn hadm.1⟩
    exact cert.pathClauses D E eligible hv subset_rfl cert.outer_constraint_W cert.leafOuter_W
      cert.cutOuter_W cert.body_W cert.L_sub_W P (wCurve_of_isCurve hD)
      (wCurve_of_isCurve ((hv.comparable.isCurve_iff _ 0 1).mp hD)) hadm.2.2.2.wSpan
      hadm.2.1 hadm.2.2.1
  exact ⟨fun x y hxy => cert.insertionClause D E eligible hv x y hxy,
    fun P s t hst hout => weightedLen_eq_len_of_profile_zero D.toExtMetric cert.ξ cert.profile P
      hst fun r hr => cert.profile_support _ (hout r hr),
    fun P hadm => (hclauses P hadm).1, fun P hadm => (hclauses P hadm).2⟩

end WallCertificate

end PositiveQMetric.S17

#print axioms PositiveQMetric.S17.weightedLen_eq_len_of_profile_zero
#print axioms PositiveQMetric.S17.WallCertificate.signedContract
