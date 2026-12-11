import ParameterizedWalk.LInfty.Convergence
import ParameterizedWalk.Revised.S2Setting
import ParameterizedWalk.Tiling.Connected
import ParameterizedWalk.Glue.MeshCondition

/-!
# The standing settings of §§3–5 of the revised paper and the printed notions they use (packet PW2-S35)

Revised paper (L. Bonanno, 7 Dec 2026, `source/parameterized-walk-2026-12-07.pdf`), §3 (PDF p. 16), §4 (PDF p. 25), §5
(PDF p. 30).

* `setEDist A B = d(A, B) = inf_{x ∈ A, y ∈ B} ‖x - y‖`, in `ℝ≥0∞` (`⊤` if `A` or `B` is empty);
* `meshOn T S = sup_{v ∈ S} diam(P_v)`, in `ℝ≥0∞`;
* `Setting3 T U D`: the setup of §3 (PDF p. 16), with the mesh assumption (3.1);
* `Setting4 T U V D δ uC`: the setup of §4 (PDF p. 25): `U ⋐ V ⋐ D`, `d(∂U, ∂V) > ½ d(∂U, ∂D)`,
  `u_C ∈ C^{1,1-δ̄}_loc(D)`, `0 < δ̄ < 1`; `Setting4.mesh_lt` is (5.1);
* `withDomain T D h`: the same tiling with BRG's `domain` field set to `D \ X` (the paper's tilings have no such field; every
  notion of the paper only reads `V`, `pos`, `cell`, so it agrees definitionally for `T` and `withDomain T D h`);
* `touchingEdges T A = Ē[A]`, `innerEdges T A = E[A]` (1.3) as sets of unordered pairs, `edgeCond T e = a(e)` (1.11),
  `edgeGradSq u e = |∇u(e)|²`, `dirichletEnergyOn T u F = D(u, F)` (1.12); `dirichletEnergyOn_touchingEdges`: it is the library's
  `CellGeometry.edgeEnergy` for `F = Ē[A]`;
* `extendZero S g`: a function on a set `S` of vertices, extended by `0`;
* `IsMinimizerAmong F B φ u`: "`u` minimizes `F` among all functions with `u = φ` on `B`" (the plain reading: no finiteness
  required); `IsMinimizerAmong.isMinimizerOn`: it is `Revised.S2.IsMinimizerOn` once one admissible function has finite
  energy.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open Filter Topology Set MeasureTheory
open scoped ENNReal NNReal

open BouRabeeGwynne

namespace ParameterizedWalk.Revised.S35

variable {d : ℕ}

/-! ## Distances and the mesh -/

/-- `d(A, B) = inf_{x ∈ A, y ∈ B} ‖x - y‖`, in `ℝ≥0∞` (`⊤` if `A` or `B` is empty). -/
noncomputable def setEDist (A B : Set (Euc d)) : ℝ≥0∞ := ⨅ x ∈ A, ⨅ y ∈ B, edist x y

/-- `sup_{v ∈ S} diam(P_v)`, in `ℝ≥0∞` (`0` for `S = ∅`). -/
noncomputable def meshOn (T : OrthogonalTiling d) (S : Set T.V) : ℝ≥0∞ :=
  ⨆ v ∈ S, Metric.ediam (T.cell v).carrier

lemma ediam_le_meshOn (T : OrthogonalTiling d) {S : Set T.V} {v : T.V} (hv : v ∈ S) :
    Metric.ediam (T.cell v).carrier ≤ meshOn T S :=
  le_iSup₂ (f := fun v (_ : v ∈ S) => Metric.ediam (T.cell v).carrier) v hv

lemma dist_le_toReal_meshOn (T : OrthogonalTiling d) {S : Set T.V} (hS : meshOn T S ≠ ⊤) {v : T.V} (hv : v ∈ S)
    {x y : Euc d} (hx : x ∈ (T.cell v).carrier) (hy : y ∈ (T.cell v).carrier) :
    dist x y ≤ (meshOn T S).toReal := by
  have h1 : edist x y ≤ meshOn T S := (Metric.edist_le_ediam_of_mem hx hy).trans (ediam_le_meshOn T hv)
  rw [edist_dist] at h1
  exact (ENNReal.ofReal_le_iff_le_toReal hS).1 h1

/-! ## The standing settings -/

/-- **The setup of §3** (revised paper, PDF p. 16), also the setup of §4: `U ⊆ ℝ^d` a bounded, connected domain, `D` an
open neighbourhood of `Ū`, `G = (V, E)` a bounded orthogonal tiling graph in `ℝ^d` (locally finite, `⋃_v P_v` bounded)
which covers `D` with zero perimeter at `∞` (Definition 1.1, here the frozen `CoversWithZeroPerimeter`, equal to
`Paper.definition_1_1` for `d ≥ 2`), and the mesh assumption (3.1)
`sup_{v ∈ V̄[U]} diam(P_v) < min(¼ d(∂U, ∂D), 1)`. The standing `d ≥ 2` is that of §1.2. -/
structure Setting3 (T : OrthogonalTiling d) (U D : Set (Euc d)) : Prop where
  two_le : 2 ≤ d
  isOpen_U : IsOpen U
  isConnected_U : IsConnected U
  isBounded_U : Bornology.IsBounded U
  isOpen_D : IsOpen D
  closure_subset : closure U ⊆ D
  locallyFinite : GraphLocallyFinite T
  isBounded_cells : Bornology.IsBounded (⋃ v, (T.cell v).carrier)
  covers : CoversWithZeroPerimeter T D
  mesh : meshOn T (closedCellsMeeting T U) < min (setEDist (frontier U) (frontier D) / 4) 1

/-- **The setup of §4** (revised paper, PDF p. 25), on top of that of §3: an open set `V` with `U ⋐ V ⋐ D` and
`d(∂U, ∂V) > ½ d(∂U, ∂D)`, and `u_C : D → ℝ` with `u_C ∈ C^{1,1-δ̄}_loc(D)` for some `0 < δ̄ < 1` (`IsC1HolderOn`: `C¹` on `D`,
the derivative `(1-δ̄)`-Hölder on each compact subset of `D`). `U ⋐ V` is `closure U ⊆ V` (`closure U` is compact since `U`
is bounded), `V ⋐ D` is `closure V` compact with `closure V ⊆ D`. §5 works in the same setting (PDF p. 30). -/
structure Setting4 (T : OrthogonalTiling d) (U V D : Set (Euc d)) (δ : ℝ) (uC : Euc d → ℝ) : Prop
    extends Setting3 T U D where
  isOpen_V : IsOpen V
  closure_U_subset_V : closure U ⊆ V
  isCompact_closure_V : IsCompact (closure V)
  closure_V_subset : closure V ⊆ D
  dist_lt : setEDist (frontier U) (frontier D) / 2 < setEDist (frontier U) (frontier V)
  delta_pos : 0 < δ
  delta_lt_one : δ < 1
  regular : IsC1HolderOn uC D (1 - δ).toNNReal

/-! ## The `domain` field -/

/-- The cells meeting a compact set disjoint from the singular set are finitely many, so `D \ X` is a valid `domain` field. -/
lemma locallyFiniteCells_sdiff (T : OrthogonalTiling d) (D : Set (Euc d)) :
    LocallyFiniteCells (D \ singularSet T) T.cell := fun _ hK hKD =>
  finite_cellsMeeting_of_isCompact T hK (Set.disjoint_left.2 fun _ hx hX => (hKD hx).2 hX)

/-- The tiling `T` with BRG's `domain` field set to `D \ X` (the representation of ARCHITECTURE §2.1). Every notion of the
paper reads only `V`, `pos`, `cell`, so it is definitionally the same for `T` and `withDomain T D h`. -/
def withDomain (T : OrthogonalTiling d) (D : Set (Euc d)) (h : D \ singularSet T ⊆ ⋃ v, (T.cell v).carrier) :
    OrthogonalTiling d :=
  { T with
    domain := D \ singularSet T
    cells_cover_domain := h
    locallyFinite := locallyFiniteCells_sdiff T D
    orthogonal := T.orthogonal }

lemma withDomain_domain (T : OrthogonalTiling d) (D : Set (Euc d)) (h : D \ singularSet T ⊆ ⋃ v, (T.cell v).carrier) :
    (withDomain T D h).domain = D \ singularSet (withDomain T D h) := rfl

/-- A cell inside the open set `D`, for a tiling covering `D` with zero perimeter at `∞`, is essentially covered
(for the tiling with `domain = D \ X`). -/
lemma essentiallyCovered_withDomain {T : OrthogonalTiling d} (hd : 2 ≤ d) {D : Set (Euc d)} (hD : IsOpen D)
    (h : CoversWithZeroPerimeter T D) {v : T.V} (hv : (T.cell v).carrier ⊆ D) :
    CellGeometry.EssentiallyCovered (withDomain T D h.1) v :=
  CellGeometry.essentiallyCovered_of_zeroPerimeter (T := withDomain T D h.1) hd h.2 hD rfl hv

/-- `CoversWithZeroPerimeter` passes to subsets. -/
lemma CoversWithZeroPerimeter.mono {T : OrthogonalTiling d} {D D' : Set (Euc d)} (h : CoversWithZeroPerimeter T D)
    (hD' : D' ⊆ D) : CoversWithZeroPerimeter T D' :=
  ⟨fun _ hx => h.1 ⟨hD' hx.1, hx.2⟩, h.2⟩

/-- Setup (S) of the library holds for `withDomain T D' _`, for every bounded open `D' ⊆ D`. -/
lemma energySetup_withDomain {T : OrthogonalTiling d} (hd : 2 ≤ d) {D D' : Set (Euc d)}
    (h : CoversWithZeroPerimeter T D) (hD'o : IsOpen D') (hD'b : Bornology.IsBounded D') (hD' : D' ⊆ D)
    (hb : Bornology.IsBounded (⋃ v, (T.cell v).carrier)) :
    EnergySetup (withDomain T D' (h.mono hD').1) D' :=
  ⟨hd, hD'o, hD'b, rfl, h.mono hD', hb⟩

/-! ## Consequences of the mesh assumption -/

/-- The mesh `ε = sup_{v ∈ V̄[U]} diam(P_v)` of (3.1) and (5.1), as a real number. -/
noncomputable def meshReal (T : OrthogonalTiling d) (U : Set (Euc d)) : ℝ := (meshOn T (closedCellsMeeting T U)).toReal

lemma meshReal_nonneg (T : OrthogonalTiling d) (U : Set (Euc d)) : 0 ≤ meshReal T U := ENNReal.toReal_nonneg

namespace Setting3

variable {T : OrthogonalTiling d} {U D : Set (Euc d)} (S : Setting3 T U D)
include S

lemma meshOn_lt_one : meshOn T (closedCellsMeeting T U) < 1 := S.mesh.trans_le (min_le_right _ _)

lemma meshOn_ne_top : meshOn T (closedCellsMeeting T U) ≠ ⊤ := (S.meshOn_lt_one.trans ENNReal.one_lt_top).ne

lemma meshReal_lt_one : meshReal T U < 1 :=
  ((ENNReal.toReal_lt_toReal S.meshOn_ne_top ENNReal.one_ne_top).2 S.meshOn_lt_one).trans_eq ENNReal.toReal_one

lemma ofReal_meshReal : ENNReal.ofReal (meshReal T U) = meshOn T (closedCellsMeeting T U) := ENNReal.ofReal_toReal S.meshOn_ne_top

lemma dist_le_meshReal {v : T.V} (hv : v ∈ closedCellsMeeting T U) {x y : Euc d} (hx : x ∈ (T.cell v).carrier)
    (hy : y ∈ (T.cell v).carrier) : dist x y ≤ meshReal T U :=
  dist_le_toReal_meshOn T S.meshOn_ne_top hv hx hy

lemma U_subset_D : U ⊆ D := subset_closure.trans S.closure_subset

/-- `2 ε₀ < ½ d(∂U, ∂D)`, from (3.1). -/
lemma two_mul_lt : ENNReal.ofReal (2 * meshReal T U) < setEDist (frontier U) (frontier D) / 2 := by
  rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat, S.ofReal_meshReal]
  have h1 : meshOn T (closedCellsMeeting T U) < setEDist (frontier U) (frontier D) / 4 :=
    S.mesh.trans_le (min_le_left _ _)
  exact calc 2 * meshOn T (closedCellsMeeting T U) < 2 * (setEDist (frontier U) (frontier D) / 4) :=
        ENNReal.mul_lt_mul_right (by norm_num) (by norm_num) h1
    _ = setEDist (frontier U) (frontier D) / 2 := by
        rw [div_eq_mul_inv, div_eq_mul_inv, mul_comm, mul_assoc]
        congr 1
        rw [show (4 : ℝ≥0∞) = 2 * 2 by norm_num, ENNReal.mul_inv (by norm_num) (by norm_num), mul_assoc,
          ENNReal.inv_mul_cancel (by norm_num) (by norm_num), mul_one]

/-- (3.1) gives the library's mesh assumption (M) with `V := D` and `ε := ε₀`. -/
lemma meshCondition_D : MeshCondition T U D (meshReal T U) := by
  refine MeshCondition.of_lt_iInf_edist S.isOpen_D S.U_subset_D (meshReal_nonneg T U) (fun _ hv _ hx _ hy =>
    S.dist_le_meshReal hv hx hy) ?_
  refine S.two_mul_lt.trans_le ?_
  exact ENNReal.half_le_self

/-- The cells of `V̄[U]` lie in `D`. -/
lemma cell_subset_D {v : T.V} (hv : v ∈ closedCellsMeeting T U) : (T.cell v).carrier ⊆ D :=
  S.meshCondition_D.cell_subset hv

/-- The cells of `V̄[U]` are essentially covered (for the tiling with `domain = D \ X`). -/
lemma essentiallyCovered {v : T.V} (hv : v ∈ closedCellsMeeting T U) :
    CellGeometry.EssentiallyCovered (withDomain T D S.covers.1) v :=
  essentiallyCovered_withDomain S.two_le S.isOpen_D S.covers (S.cell_subset_D hv)

end Setting3

namespace Setting4

variable {T : OrthogonalTiling d} {U V D : Set (Euc d)} {δ : ℝ} {uC : Euc d → ℝ} (S : Setting4 T U V D δ uC)
include S

lemma U_subset_V : U ⊆ V := subset_closure.trans S.closure_U_subset_V

lemma V_subset_D : V ⊆ D := subset_closure.trans S.closure_V_subset

lemma isBounded_V : Bornology.IsBounded V := S.isCompact_closure_V.isBounded.subset subset_closure

lemma nonempty_U : U.Nonempty := S.isConnected_U.nonempty

/-- **(5.1)**: `ε = sup_{v ∈ V̄[U]} diam(P_v) < min(½ d(∂U, ∂V), 1)`, from (3.1) and `d(∂U, ∂V) > ½ d(∂U, ∂D)`. -/
lemma mesh_lt : meshOn T (closedCellsMeeting T U) < min (setEDist (frontier U) (frontier V) / 2) 1 := by
  refine lt_min ?_ S.meshOn_lt_one
  have h1 : 2 * meshOn T (closedCellsMeeting T U) < setEDist (frontier U) (frontier V) := by
    have := S.two_mul_lt.trans S.dist_lt
    rwa [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat, S.ofReal_meshReal] at this
  rw [ENNReal.lt_div_iff_mul_lt (by norm_num) (by norm_num), mul_comm]
  exact h1

/-- `2 ε₀ < d(∂U, ∂V)`. -/
lemma two_mul_lt_V : ENNReal.ofReal (2 * meshReal T U) < setEDist (frontier U) (frontier V) :=
  S.two_mul_lt.trans S.dist_lt

/-- The library's mesh assumption (M) on `V`, with `ε := ε₀`. -/
lemma meshCondition : MeshCondition T U V (meshReal T U) :=
  MeshCondition.of_lt_iInf_edist S.isOpen_V S.U_subset_V (meshReal_nonneg T U) (fun _ hv _ hx _ hy => S.dist_le_meshReal hv hx hy)
    S.two_mul_lt_V

/-- The cells of `V̄[U]` lie in `V`. -/
lemma cell_subset_V {v : T.V} (hv : v ∈ closedCellsMeeting T U) : (T.cell v).carrier ⊆ V :=
  S.meshCondition.cell_subset hv

/-- Setup (S) of the library, for `D := V` (bounded, open). -/
lemma energySetup : EnergySetup (withDomain T V (S.covers.mono S.V_subset_D).1) V :=
  energySetup_withDomain S.two_le S.covers S.isOpen_V S.isBounded_V S.V_subset_D S.isBounded_cells

end Setting4

/-! ## Edge sets and the Dirichlet energy, printed -/

section Edges

variable (T : OrthogonalTiling d)

/-- `Ē[A] = {{v, w} ∈ E : at least one of v, w ∈ A}` (1.3), as unordered pairs. -/
def touchingEdges (A : Set T.V) : Set (Sym2 T.V) := {e | ∃ v w, e = s(v, w) ∧ touchingEdge T A v w}

/-- `E[A] = {{v, w} ∈ E : v, w ∈ A}` (1.3), as unordered pairs. -/
def innerEdges (A : Set T.V) : Set (Sym2 T.V) := {e | ∃ v w, e = s(v, w) ∧ innerEdge T A v w}

/-- The conductance `a(e) = Vol_{d-1}(P_v ∩ P_w) / ‖v - w‖` (1.11) on an unordered pair `e = {v, w}` (`0` off the edges). -/
noncomputable def edgeCond : Sym2 T.V → ℝ := Sym2.lift ⟨T.conductanceReal, T.conductanceReal_symm⟩

variable {T}

/-- `|∇u(e)|² = (u(w) - u(v))²` on `e = {v, w}`, with either orientation. -/
noncomputable def edgeGradSq (u : T.V → ℝ) : Sym2 T.V → ℝ :=
  Sym2.lift ⟨fun v w => (u w - u v) ^ 2, fun v w => by dsimp only; ring⟩

variable (T)

/-- **The Dirichlet energy (1.12)** `D(u, F) = ∑_{e ∈ F} a(e) |∇u(e)|²`, in `ℝ≥0∞`. -/
noncomputable def dirichletEnergyOn (u : T.V → ℝ) (F : Set (Sym2 T.V)) : ℝ≥0∞ :=
  ∑' e : F, ENNReal.ofReal (edgeCond T e * edgeGradSq u e)

variable {T}

@[simp] lemma edgeCond_mk (v w : T.V) : edgeCond T s(v, w) = T.conductanceReal v w := rfl

@[simp] lemma edgeGradSq_mk (u : T.V → ℝ) (v w : T.V) : edgeGradSq u s(v, w) = (u w - u v) ^ 2 := rfl

lemma touchingEdge_symm {A : Set T.V} {v w : T.V} (h : touchingEdge T A v w) : touchingEdge T A w v :=
  ⟨T.adj_symm h.1, h.2.symm⟩

lemma mk_mem_touchingEdges {A : Set T.V} {v w : T.V} : s(v, w) ∈ touchingEdges T A ↔ touchingEdge T A v w := by
  constructor
  · rintro ⟨a, b, hab, h⟩
    rcases Sym2.eq_iff.1 hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact h
    · exact touchingEdge_symm h
  · exact fun h => ⟨v, w, rfl, h⟩

lemma mk_mem_innerEdges {A : Set T.V} {v w : T.V} : s(v, w) ∈ innerEdges T A ↔ innerEdge T A v w := by
  constructor
  · rintro ⟨a, b, hab, h⟩
    rcases Sym2.eq_iff.1 hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact h
    · exact ⟨T.adj_symm h.1, h.2.2, h.2.1⟩
  · exact fun h => ⟨v, w, rfl, h⟩

/-- **`D(u, Ē[A])` is the library's `CellGeometry.edgeEnergy`** (half the sum over ordered pairs), by double counting. -/
theorem dirichletEnergyOn_touchingEdges (A : Set T.V) (u : T.V → ℝ) :
    dirichletEnergyOn T u (touchingEdges T A) = CellGeometry.edgeEnergy T A u := by
  classical
  set F : Sym2 T.V → ℝ≥0∞ := (touchingEdges T A).indicator fun e => ENNReal.ofReal (edgeCond T e * edgeGradSq u e)
    with hF
  have hdiag : ∀ x, F s(x, x) = 0 := fun x => by
    rw [hF, Set.indicator_of_notMem]
    rw [mk_mem_touchingEdges]
    exact fun h => T.toTilingData.adj_irrefl x h.1
  have h2 := S2.tsum_prod_eq_two_mul_tsum_sym2 F hdiag
  have hpair : ∀ p : T.V × T.V, F s(p.1, p.2) = {p : T.V × T.V | touchingEdge T A p.1 p.2}.indicator
      (fun p => ENNReal.ofReal (T.conductanceReal p.1 p.2 * (u p.2 - u p.1) ^ 2)) p := by
    intro p
    by_cases hp : touchingEdge T A p.1 p.2
    · rw [hF, Set.indicator_of_mem (mk_mem_touchingEdges.2 hp), Set.indicator_of_mem (show p ∈ {p : T.V × T.V |
        touchingEdge T A p.1 p.2} from hp)]
      rfl
    · rw [hF, Set.indicator_of_notMem (fun h => hp (mk_mem_touchingEdges.1 h)), Set.indicator_of_notMem
        (show p ∉ {p : T.V × T.V | touchingEdge T A p.1 p.2} from hp)]
  rw [CellGeometry.edgeEnergy, dirichletEnergyOn, tsum_subtype (touchingEdges T A)
    (fun e => ENNReal.ofReal (edgeCond T e * edgeGradSq u e))]
  simp_rw [← hpair]
  rw [h2, mul_comm, ENNReal.mul_div_cancel_right (by norm_num) (by norm_num)]

/-- `D(u, Ē[A])` only reads the values of `u` on `B₁A`. -/
lemma dirichletEnergyOn_touchingEdges_congr {A : Set T.V} {f g : T.V → ℝ} (h : EqOn f g (T.closedVertexSet A)) :
    dirichletEnergyOn T f (touchingEdges T A) = dirichletEnergyOn T g (touchingEdges T A) := by
  refine tsum_congr fun e => ?_
  obtain ⟨v, w, hvw, hp⟩ := e.2
  rw [hvw, edgeGradSq_mk, edgeGradSq_mk, h (mem_closedVertexSet_left hp), h (mem_closedVertexSet_right hp)]

end Edges

/-! ## Minimizers -/

/-- "`u` minimizes `F` among all functions `f` with `f = φ` on `B`": `u = φ` on `B` and `F(u) ≤ F(f)` for all such `f`. -/
def IsMinimizerAmong {α : Type*} (F : (α → ℝ) → ℝ≥0∞) (B : Set α) (φ u : α → ℝ) : Prop :=
  EqOn u φ B ∧ ∀ f : α → ℝ, EqOn f φ B → F u ≤ F f

/-- A minimizer in the plain sense is one in the sense of Prop 2.1 once an admissible function has finite energy. -/
lemma IsMinimizerAmong.isMinimizerOn {α : Type*} {F : (α → ℝ) → ℝ≥0∞} {B : Set α} {φ u : α → ℝ}
    (h : IsMinimizerAmong F B φ u) {f₀ : α → ℝ} (hf₀ : EqOn f₀ φ B) (hfin : F f₀ < ⊤) :
    Revised.S2.IsMinimizerOn F B φ u :=
  ⟨h.1, (h.2 f₀ hf₀).trans_lt hfin, h.2⟩

/-! ## Functions on a set of vertices -/

section Extend

variable {T : OrthogonalTiling d}

open Classical in
/-- A function on a set `S` of vertices, extended by `0` to all vertices. -/
noncomputable def extendZero (S : Set T.V) (g : S → ℝ) : T.V → ℝ := fun v => if h : v ∈ S then g ⟨v, h⟩ else 0

@[simp] lemma extendZero_coe {S : Set T.V} (g : S → ℝ) (v : S) : extendZero S g v = g v := by
  simp [extendZero, v.2]

lemma extendZero_of_mem {S : Set T.V} (g : S → ℝ) {v : T.V} (hv : v ∈ S) : extendZero S g v = g ⟨v, hv⟩ := by
  simp [extendZero, hv]

end Extend

end ParameterizedWalk.Revised.S35
