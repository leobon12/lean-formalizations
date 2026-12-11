import ParameterizedWalk.Discrete.KilledHilbert
import ParameterizedWalk.Discrete.FinitePoisson
import ParameterizedWalk.Discrete.KilledApproximation

/-!
# The standing settings of §2 of the revised paper, in the printed form (packet PW2-S2)

The revised paper (7 Dec 2026, `source/parameterized-walk-2026-12-07.pdf`), §2.1 (PDF p. 7): a locally finite, connected
graph `G = (V, E)` with a non-empty boundary `∂V`, conductances `a : E → (0, ∞)`, a killing function `b : V → [0, ∞)` with
`∑_{v ∈ ∂V} b(v) < ∞`, the energy (2.1) and the space `H₀` with the inner product (2.2).

The existing library encodes `(G, a)` as a `ReflectedWalk.ConductanceGraph` (`c x y = a({x, y})` on edges, `0` off edges) and
sums over edges as half sums over ordered pairs. This file states the printed objects literally, as sums over the edge set
`E = G.toSimpleGraph.edgeSet ⊆ Sym2 V`, and proves that they are the existing ones:

* `tsum_prod_eq_two_mul_tsum_sym2`, `tsum_prod_eq_two_mul_tsum_sym2_real`: double counting over unordered pairs;
* `edgeEnergy_eq_dirichletEnergy`: `∑_{e ∈ E} a(e) |∇f(e)|² = dirichletEnergy`;
* `edgeForm_eq_dirichletForm`: `∑_{e ∈ E} a(e) ∇f(e) ∇g(e) = dirichletForm` for functions of finite energy;
* `ofEdgeWeights`, `GraphSetting.ofEdgeWeights`: the encoding of a simple graph with conductances `a : E → (0, ∞)`;
* `GraphSetting`, `Setting21`: the standing settings of §2 and §2.1 (the walk settings are in `Revised/S2Walk.lean`);
  `GraphSetting.countable`: a locally finite connected graph is countable;
* `Setting21.H0`, `Setting21.inner`, `Setting21.H0_isHilbert`: `H₀` and (2.2), a Hilbert space (the library's `KilledSpace`);
* `Setting21.energy_eq_killedEnergy`: the energy (2.1) is `killedEnergy`;
* `Setting21.isMinimizer_iff`: "`u` minimises `E` among the functions equal to `φ` on `∂V`" (Prop 2.1) is `IsKilledMinimizer`;
* `IsMinimizerOn`: "`u` minimises `F` among all functions equal to `φ` on `B`", in the sense of Prop 2.1, with the bindings
  `isMinimizerOn_fullEnergy_iff`, `isMinimizerOn_edgeEnergy_iff` to the library's `IsKilledMinimizer`;
* `laplacian`, `VectorField`, `grad`, `gradA`, `edgeMul`: Notation 2.2, Definition 2.11, Notations 2.12, 2.13;
* `neg_tsum_div_mul_eq`, `neg_tsum_laplacian_mul_eq`: Lemma 2.14 in the printed form.
-/

open Filter Topology Set
open scoped ENNReal NNReal

namespace ParameterizedWalk.Revised.S2

open ReflectedWalk ParameterizedWalk

/-! ### Double counting over unordered pairs -/

section DoubleCounting

variable {V : Type*}

/-- The fibre of `p ↦ s(p.1, p.2)` over an off-diagonal unordered pair `s(x, y)` is `{(x, y), (y, x)}`. -/
lemma setOf_mk_eq_mk {x y : V} :
    {p : V × V | s(p.1, p.2) = s(x, y)} = {(x, y), (y, x)} := by
  ext p
  simp only [mem_ofPred_eq, mem_insert_iff, mem_singleton_iff]
  exact Sym2.mk_eq_mk_iff (q := (x, y))

/-- **Double counting** in `ℝ≥0∞`: a function of unordered pairs vanishing on the diagonal has
`∑_{(x,y)} F({x,y}) = 2 ∑_e F(e)`. -/
theorem tsum_prod_eq_two_mul_tsum_sym2 (F : Sym2 V → ℝ≥0∞) (hF : ∀ x, F s(x, x) = 0) :
    ∑' p : V × V, F s(p.1, p.2) = 2 * ∑' e : Sym2 V, F e := by
  rw [← (Equiv.sigmaFiberEquiv (fun p : V × V => s(p.1, p.2))).tsum_eq, ENNReal.tsum_sigma',
    ← ENNReal.tsum_mul_left]
  refine tsum_congr fun e => ?_
  have hconst : ∀ q : {p : V × V // s(p.1, p.2) = e},
      F s(((Equiv.sigmaFiberEquiv (fun p : V × V => s(p.1, p.2))) ⟨e, q⟩).1,
        ((Equiv.sigmaFiberEquiv (fun p : V × V => s(p.1, p.2))) ⟨e, q⟩).2) = F e := by
    intro q
    simp only [Equiv.sigmaFiberEquiv_apply]
    rw [q.2]
  rw [tsum_congr hconst, ENNReal.tsum_const]
  induction e using Sym2.ind with
  | _ x y =>
    by_cases hxy : x = y
    · subst hxy
      simp [hF]
    · have hcard : ENat.card {p : V × V // s(p.1, p.2) = s(x, y)} = 2 := by
        have h1 : ENat.card {p : V × V // s(p.1, p.2) = s(x, y)} =
            ({p : V × V | s(p.1, p.2) = s(x, y)} : Set (V × V)).encard := rfl
        rw [h1, setOf_mk_eq_mk, Set.encard_pair]
        intro h
        exact hxy (Prod.ext_iff.1 h).1
      rw [hcard]
      norm_num

/-- **Double counting** in `ℝ`, for a summable family. -/
theorem tsum_prod_eq_two_mul_tsum_sym2_real (F : Sym2 V → ℝ) (hF : ∀ x, F s(x, x) = 0)
    (hs : Summable fun p : V × V => F s(p.1, p.2)) :
    ∑' p : V × V, F s(p.1, p.2) = 2 * ∑' e : Sym2 V, F e := by
  classical
  set e₀ := Equiv.sigmaFiberEquiv (fun p : V × V => s(p.1, p.2)) with he₀
  have h1 : HasSum (fun σ : (Σ e : Sym2 V, {p : V × V // s(p.1, p.2) = e}) =>
      F s((e₀ σ).1, (e₀ σ).2)) (∑' p : V × V, F s(p.1, p.2)) :=
    (e₀.hasSum_iff (f := fun p : V × V => F s(p.1, p.2))).2 hs.hasSum
  have hfib : ∀ e : Sym2 V, HasSum (fun q : {p : V × V // s(p.1, p.2) = e} =>
      F s((e₀ ⟨e, q⟩).1, (e₀ ⟨e, q⟩).2)) (2 * F e) := by
    intro e
    have hconst : (fun q : {p : V × V // s(p.1, p.2) = e} =>
        F s((e₀ ⟨e, q⟩).1, (e₀ ⟨e, q⟩).2)) = fun _ => F e := by
      funext q
      simp only [he₀, Equiv.sigmaFiberEquiv_apply]
      rw [q.2]
    rw [hconst]
    induction e using Sym2.ind with
    | _ x y =>
      by_cases hxy : x = y
      · subst hxy
        rw [hF, mul_zero]
        exact hasSum_zero
      · have hne : (x, y) ≠ (y, x) := fun h => hxy (Prod.ext_iff.1 h).1
        let q₁ : {p : V × V // s(p.1, p.2) = s(x, y)} := ⟨(x, y), rfl⟩
        let q₂ : {p : V × V // s(p.1, p.2) = s(x, y)} := ⟨(y, x), Sym2.eq_swap⟩
        have hq : q₁ ≠ q₂ := fun h => hne (congrArg Subtype.val h)
        have hall : ∀ q : {p : V × V // s(p.1, p.2) = s(x, y)}, q = q₁ ∨ q = q₂ := by
          intro q
          have hq' := q.2
          have hmem : q.1 ∈ ({p : V × V | s(p.1, p.2) = s(x, y)} : Set (V × V)) := hq'
          rw [setOf_mk_eq_mk] at hmem
          rcases hmem with h | h
          · exact Or.inl (Subtype.ext h)
          · exact Or.inr (Subtype.ext h)
        have hsum : HasSum (fun _ : {p : V × V // s(p.1, p.2) = s(x, y)} => F s(x, y))
            (∑ q ∈ ({q₁, q₂} : Finset {p : V × V // s(p.1, p.2) = s(x, y)}), F s(x, y)) :=
          hasSum_sum_of_ne_finset_zero (fun q hq' => by
            exfalso
            rcases hall q with h | h <;> simp_all)
        rw [Finset.sum_pair hq] at hsum
        rw [two_mul]
        exact hsum
  have h2 := h1.sigma hfib
  have h3 : HasSum F ((∑' p : V × V, F s(p.1, p.2)) / 2) := by
    have := h2.div_const 2
    simpa [mul_div_cancel_left₀ _ (two_ne_zero : (2 : ℝ) ≠ 0)] using this
  rw [h3.tsum_eq]
  ring

end DoubleCounting

/-! ### Sums over the edge set `E` -/

section Edges

variable {V : Type*} (G : ConductanceGraph V)

/-- `a(e) |∇f(e)|²` on an unordered pair `e = {x, y}`: `c(x, y) (f(x) - f(y))²`; it vanishes off the edges. -/
noncomputable def edgeSq (f : V → ℝ) : Sym2 V → ℝ :=
  Sym2.lift ⟨fun x y => G.c x y * (f x - f y) ^ 2, fun x y => by dsimp only; rw [G.c_symm]; ring⟩

/-- `a(e) ∇f(e) ∇g(e)` on an unordered pair `e = {x, y}`: `c(x, y) (f(x) - f(y)) (g(x) - g(y))`. -/
noncomputable def edgeProd (f g : V → ℝ) : Sym2 V → ℝ :=
  Sym2.lift ⟨fun x y => G.c x y * ((f x - f y) * (g x - g y)), fun x y => by
    dsimp only; rw [G.c_symm]; ring⟩

@[simp] lemma edgeSq_mk (f : V → ℝ) (x y : V) : edgeSq G f s(x, y) = G.c x y * (f x - f y) ^ 2 := rfl

@[simp] lemma edgeProd_mk (f g : V → ℝ) (x y : V) :
    edgeProd G f g s(x, y) = G.c x y * ((f x - f y) * (g x - g y)) := rfl

lemma edgeSq_nonneg (f : V → ℝ) (e : Sym2 V) : 0 ≤ edgeSq G f e := by
  induction e using Sym2.ind with
  | _ x y => exact mul_nonneg (G.c_nonneg x y) (sq_nonneg _)

/-- **The Dirichlet part of (2.1)**, `∑_{e ∈ E} a(e) |∇f(e)|²`, summed over the edge set. -/
noncomputable def edgeEnergy (f : V → ℝ) : ℝ≥0∞ :=
  ∑' e : G.toSimpleGraph.edgeSet, ENNReal.ofReal (edgeSq G f e)

/-- **The Dirichlet part of (2.2)**, `∑_{e ∈ E} a(e) ∇f(e) ∇g(e)`, summed over the edge set. -/
noncomputable def edgeForm (f g : V → ℝ) : ℝ :=
  ∑' e : G.toSimpleGraph.edgeSet, edgeProd G f g e

lemma c_eq_zero_of_not_adj {x y : V} (h : ¬ G.Adj x y) : G.c x y = 0 :=
  le_antisymm (not_lt.1 h) (G.c_nonneg x y)

lemma mem_edgeSet_of_c_ne_zero {x y : V} (h : G.c x y ≠ 0) : s(x, y) ∈ G.toSimpleGraph.edgeSet := by
  rw [SimpleGraph.mem_edgeSet]
  exact lt_of_le_of_ne (G.c_nonneg x y) (Ne.symm h)

lemma support_edgeSq_subset (f : V → ℝ) :
    Function.support (fun e => ENNReal.ofReal (edgeSq G f e)) ⊆ G.toSimpleGraph.edgeSet := by
  intro e he
  induction e using Sym2.ind with
  | _ x y =>
    refine mem_edgeSet_of_c_ne_zero G fun hc => he ?_
    simp [hc]

lemma support_edgeProd_subset (f g : V → ℝ) :
    Function.support (edgeProd G f g) ⊆ G.toSimpleGraph.edgeSet := by
  intro e he
  induction e using Sym2.ind with
  | _ x y =>
    refine mem_edgeSet_of_c_ne_zero G fun hc => he ?_
    simp [hc]

lemma gradSq_eq_edgeSq (f : V → ℝ) (p : V × V) : G.gradSq f p = edgeSq G f s(p.1, p.2) := by
  simp only [ConductanceGraph.gradSq, edgeSq_mk]
  ring

lemma gradProd_eq_edgeProd (f g : V → ℝ) (p : V × V) :
    G.gradProd f g p = edgeProd G f g s(p.1, p.2) := by
  simp only [ConductanceGraph.gradProd, edgeProd_mk]
  ring

/-- The printed Dirichlet energy `∑_{e ∈ E} a(e) |∇f(e)|²` is the library's `dirichletEnergy` (half the sum over
ordered pairs). -/
theorem edgeEnergy_eq_dirichletEnergy (f : V → ℝ) : edgeEnergy G f = dirichletEnergy G f := by
  rw [dirichletEnergy, edgeEnergy, tsum_subtype_eq_of_support_subset (support_edgeSq_subset G f)]
  have h := tsum_prod_eq_two_mul_tsum_sym2 (fun e => ENNReal.ofReal (edgeSq G f e))
    (fun x => by simp [G.c_self])
  simp_rw [gradSq_eq_edgeSq]
  rw [h, mul_comm, ENNReal.mul_div_cancel_right (by norm_num) (by norm_num)]

/-- The printed form `∑_{e ∈ E} a(e) ∇f(e) ∇g(e)` is the library's `dirichletForm`, for functions of finite energy. -/
theorem edgeForm_eq_dirichletForm {f g : V → ℝ} (hf : G.HasFiniteEnergy f) (hg : G.HasFiniteEnergy g) :
    edgeForm G f g = G.dirichletForm f g := by
  rw [ConductanceGraph.dirichletForm, edgeForm, tsum_subtype_eq_of_support_subset (support_edgeProd_subset G f g)]
  have hs : Summable fun p : V × V => edgeProd G f g s(p.1, p.2) :=
    (G.summable_gradProd hf hg).congr fun p => gradProd_eq_edgeProd G f g p
  have h := tsum_prod_eq_two_mul_tsum_sym2_real (edgeProd G f g) (fun x => by simp [G.c_self]) hs
  simp_rw [gradProd_eq_edgeProd]
  rw [h]
  ring

end Edges

/-! ### The graph `(G, a)` of §2 and its encoding -/

section Encoding

variable {V : Type*}

open Classical in
/-- A simple graph `Γ` with conductances `a : E → (0, ∞)` on its edge set, as a `ConductanceGraph`: `c x y = a({x, y})` if
`x ∼ y`, and `0` otherwise. Local finiteness gives `π(x) = ∑_y c x y < ∞`. This is the encoding of the printed data
`(G = (V, E), a)` used by `GraphSetting` (see `toSimpleGraph_ofEdgeWeights`, `c_ofEdgeWeights`). -/
noncomputable def ofEdgeWeights (Γ : SimpleGraph V) (hΓ : ∀ v, (Γ.neighborSet v).Finite) (a : Γ.edgeSet → ℝ)
    (ha : ∀ e, 0 < a e) : ConductanceGraph V where
  c x y := if h : Γ.Adj x y then a ⟨s(x, y), h⟩ else 0
  c_symm x y := by
    by_cases h : Γ.Adj x y
    · have h' : Γ.Adj y x := h.symm
      rw [dite_eq_left h, dite_eq_left h']
      congr 2
      exact Sym2.eq_swap
    · have h' : ¬ Γ.Adj y x := fun h' => h h'.symm
      rw [dite_eq_right h, dite_eq_right h']
  c_nonneg x y := by
    by_cases h : Γ.Adj x y
    · rw [dite_eq_left h]
      exact (ha _).le
    · rw [dite_eq_right h]
  c_self x := dite_eq_right (Γ.loopless.irrefl x)
  summable_c x := by
    refine summable_of_ne_finset_zero (s := (hΓ x).toFinset) fun y hy => ?_
    have h : ¬ Γ.Adj x y := fun h => hy ((hΓ x).mem_toFinset.2 h)
    exact dite_eq_right h

variable {Γ : SimpleGraph V} {hΓ : ∀ v, (Γ.neighborSet v).Finite} {a : Γ.edgeSet → ℝ} {ha : ∀ e, 0 < a e}

lemma c_ofEdgeWeights {x y : V} (h : Γ.Adj x y) : (ofEdgeWeights Γ hΓ a ha).c x y = a ⟨s(x, y), h⟩ :=
  dite_eq_left h

/-- The edges of the encoding are the edges of `Γ`. -/
theorem toSimpleGraph_ofEdgeWeights : (ofEdgeWeights Γ hΓ a ha).toSimpleGraph = Γ := by
  ext x y
  rw [ConductanceGraph.toSimpleGraph_adj]
  by_cases h : Γ.Adj x y
  · rw [c_ofEdgeWeights h]
    exact ⟨fun _ => h, fun _ => ha _⟩
  · have : (ofEdgeWeights Γ hΓ a ha).c x y = 0 := dite_eq_right h
    rw [this]
    exact ⟨fun h' => absurd h' (lt_irrefl 0), fun h' => absurd h' h⟩

/-- Conversely, every conductance graph is a graph `(V, E)` with `E = {c > 0}` and conductances `a(e) = c` on `E`, which
are positive. -/
lemma c_pos_of_mem_edgeSet (G : ConductanceGraph V) {x y : V} (h : s(x, y) ∈ G.toSimpleGraph.edgeSet) :
    0 < G.c x y := h

end Encoding

/-! ### The standing settings -/

/-- **The graph of §2** (PDF p. 7): a locally finite, connected graph `G = (V, E)` with conductances `a : E → (0, ∞)`.
Encoding: `G : ConductanceGraph V`; the edge set is `E = G.toSimpleGraph.edgeSet = {{x, y} : c x y > 0}` and
`a({x, y}) = c x y` on `E` (`c` vanishes off `E`); `ofEdgeWeights` builds this from a simple graph and `a`. -/
structure GraphSetting (V : Type*) where
  /-- The graph `G = (V, E)` with its conductances `a`. -/
  G : ConductanceGraph V
  /-- `G` is locally finite. -/
  locallyFinite : ∀ v, (G.toSimpleGraph.neighborSet v).Finite
  /-- `G` is connected. -/
  connected : G.toSimpleGraph.Connected

/-- **The standing setting of §2.1** (PDF p. 7): the graph of `GraphSetting`, a distinguished non-empty (possibly infinite)
boundary `∂V` (`bdry`), and a killing function `b : V → [0, ∞)` with `∑_{v ∈ ∂V} b(v) < ∞`. -/
structure Setting21 (V : Type*) extends GraphSetting V where
  /-- The boundary `∂V`. -/
  bdry : Set V
  /-- `∂V` is non-empty. -/
  bdry_nonempty : bdry.Nonempty
  /-- The killing function `b : V → [0, ∞)`. -/
  b : V → ℝ≥0
  /-- `∑_{v ∈ ∂V} b(v) < ∞`. -/
  summable_b : Summable fun v : bdry => (b v : ℝ)

/-- Every printed graph is a `GraphSetting`: a locally finite connected simple graph `Γ` with conductances `a : E → (0, ∞)`,
encoded by `ofEdgeWeights` (whose edge set is that of `Γ`, `toSimpleGraph_ofEdgeWeights`). -/
noncomputable def GraphSetting.ofEdgeWeights {V : Type*} (Γ : SimpleGraph V) (hΓ : ∀ v, (Γ.neighborSet v).Finite)
    (hconn : Γ.Connected) (a : Γ.edgeSet → ℝ) (ha : ∀ e, 0 < a e) : GraphSetting V where
  G := S2.ofEdgeWeights Γ hΓ a ha
  locallyFinite := by rw [toSimpleGraph_ofEdgeWeights]; exact hΓ
  connected := by rw [toSimpleGraph_ofEdgeWeights]; exact hconn

/-- In a locally finite graph, the vertices reached from `v` by walks of length at most `n` form a finite set. -/
lemma finite_setOf_walk_length_le {V : Type*} (Γ : SimpleGraph V) (hΓ : ∀ v, (Γ.neighborSet v).Finite) :
    ∀ (n : ℕ) (v : V), {w | ∃ p : Γ.Walk v w, p.length ≤ n}.Finite := by
  intro n
  induction n with
  | zero =>
    intro v
    refine (Set.finite_singleton v).subset ?_
    rintro w ⟨p, hp⟩
    cases p with
    | nil => rfl
    | cons h p => simp at hp
  | succ n ih =>
    intro v
    refine ((Set.finite_singleton v).union ((hΓ v).biUnion fun u _ => ih u)).subset ?_
    rintro w ⟨p, hp⟩
    cases p with
    | nil => exact Or.inl rfl
    | cons h p =>
      refine Or.inr (Set.mem_biUnion h ⟨p, ?_⟩)
      simp only [SimpleGraph.Walk.length_cons] at hp
      omega

/-- A locally finite connected graph has countably many vertices. -/
theorem GraphSetting.countable {V : Type*} (S : GraphSetting V) : Countable V := by
  obtain ⟨v₀⟩ := S.connected.nonempty
  have huniv : (univ : Set V) = ⋃ n : ℕ, {w | ∃ p : S.G.toSimpleGraph.Walk v₀ w, p.length ≤ n} := by
    ext w
    simp only [mem_univ, mem_iUnion, mem_ofPred_eq, true_iff]
    obtain ⟨p⟩ := S.connected.preconnected v₀ w
    exact ⟨p.length, p, le_rfl⟩
  rw [← Set.countable_univ_iff, huniv]
  exact Set.countable_iUnion fun n =>
    (finite_setOf_walk_length_le S.G.toSimpleGraph S.locallyFinite n v₀).countable

namespace Setting21

variable {V : Type*} (S : Setting21 V)

/-- A bound for `|φ|` on `∂V` from the boundedness of `φ` on `∂V`. -/
lemma exists_abs_le_of_bddAbove {φ : V → ℝ} (hφ : BddAbove ((fun v => |φ v|) '' S.bdry)) :
    ∃ M, ∀ x ∈ S.bdry, |φ x| ≤ M := by
  obtain ⟨M, hM⟩ := hφ
  exact ⟨M, fun x hx => hM ⟨x, hx, rfl⟩⟩

/-- The interior `V̇ = V \ ∂V`. -/
def interior : Set V := S.bdryᶜ

/-- **The energy (2.1)**: `E(u) = ∑_{e ∈ E} a(e) |∇u(e)|² + ∑_{v ∈ V̇} b(v) u(v)²`, in `[0, ∞]`. -/
noncomputable def energy (u : V → ℝ) : ℝ≥0∞ :=
  edgeEnergy S.G u + ∑' v : S.interior, ENNReal.ofReal ((S.b v : ℝ) * u v ^ 2)

/-- The energy (2.1) is the library's `killedEnergy` with boundary `∂V`. -/
theorem energy_eq_killedEnergy (u : V → ℝ) : S.energy u = killedEnergy S.G S.b S.bdry u := by
  rw [energy, killedEnergy, edgeEnergy_eq_dirichletEnergy, killingEnergy, interior]
  congr 1
  exact tsum_subtype (S.bdryᶜ) fun v => ENNReal.ofReal ((S.b v : ℝ) * u v ^ 2)

/-- The admissible class of Prop 2.1, `I = {u : V → ℝ : E(u) < ∞, u|_{∂V} ≡ φ}`. -/
def admissible (φ : V → ℝ) : Set (V → ℝ) := {u | S.energy u < ⊤ ∧ EqOn u φ S.bdry}

/-- `u` is the energy minimiser of Prop 2.1: `u ∈ I` and `E(u) = inf_{f ∈ I} E(f)`. The rest of §2 calls this function `u`
("the function which minimizes `E` among all functions which equal `φ` on the boundary"). -/
def IsMinimizer (φ u : V → ℝ) : Prop :=
  u ∈ S.admissible φ ∧ S.energy u = ⨅ f ∈ S.admissible φ, S.energy f

/-- Prop 2.1's minimiser is the library's `IsKilledMinimizer`. -/
theorem isMinimizer_iff {φ u : V → ℝ} : S.IsMinimizer φ u ↔ IsKilledMinimizer S.G S.b S.bdry φ u := by
  simp only [IsMinimizer, admissible, energy_eq_killedEnergy, mem_ofPred_eq]
  constructor
  · rintro ⟨⟨hlt, heq⟩, hinf⟩
    refine ⟨heq, hlt, fun f hf => ?_⟩
    rw [hinf]
    by_cases hft : killedEnergy S.G S.b S.bdry f < ⊤
    · exact iInf₂_le f ⟨hft, hf⟩
    · rw [not_lt, top_le_iff] at hft
      rw [hft]
      exact le_top
  · intro h
    refine ⟨⟨h.lt_top, h.eqOn⟩, le_antisymm (le_iInf₂ fun f hf => h.le f hf.2) (iInf₂_le u ⟨h.lt_top, h.eqOn⟩)⟩

/-- **The space `H₀`** of §2.1: `{u : V → ℝ : E(u) < ∞, u|_{∂V} = 0}`. -/
def H0 : Set (V → ℝ) := {u | S.energy u < ⊤ ∧ EqOn u 0 S.bdry}

/-- `H₀` is the carrier of the library's `killedSubmodule`, the underlying space of `KilledSpace`. -/
theorem H0_eq : S.H0 = (killedSubmodule S.G S.b S.bdry : Set (V → ℝ)) := by
  ext u
  simp only [H0, mem_ofPred_eq, SetLike.mem_coe, mem_killedSubmodule, energy_eq_killedEnergy]

/-- **The inner product (2.2)**: `⟨f, g⟩_{H₀} = ∑_{e ∈ E} a(e) ∇g(e) ∇f(e) + ∑_{v ∈ V̇} b(v) f(v) g(v)`. -/
noncomputable def inner (f g : V → ℝ) : ℝ :=
  edgeForm S.G g f + ∑' v : S.interior, (S.b v : ℝ) * f v * g v

/-- For functions of finite energy, (2.2) is the library's `killedForm`. -/
theorem inner_eq_killedForm {f g : V → ℝ} (hf : killedEnergy S.G S.b S.bdry f < ⊤)
    (hg : killedEnergy S.G S.b S.bdry g < ⊤) : S.inner f g = killedForm S.G S.b S.bdry f g := by
  rw [inner, killedForm, edgeForm_eq_dirichletForm S.G (hasFiniteEnergy_of_killedEnergy_lt_top hg)
    (hasFiniteEnergy_of_killedEnergy_lt_top hf), S.G.dirichletForm_comm, interior]
  congr 1
  rw [tsum_subtype (S.bdryᶜ) fun v => (S.b v : ℝ) * f v * g v]
  refine tsum_congr fun v => ?_
  by_cases hv : v ∈ S.bdryᶜ
  · simp only [indicator_of_mem hv]
    ring
  · simp [indicator_of_notMem hv]

/-- **§2.1: `H₀` is a Hilbert space with the inner product (2.2).** The library's `KilledSpace` (a real inner product
space and a complete space, instances in `Discrete/KilledHilbert.lean`) has underlying set `H₀` and inner product (2.2). -/
theorem H0_isHilbert :
    (∀ f : KilledSpace S.G S.b S.bdry S.connected S.bdry_nonempty, f.toFun ∈ S.H0) ∧
    (∀ u ∈ S.H0, ∃ f : KilledSpace S.G S.b S.bdry S.connected S.bdry_nonempty, f.toFun = u) ∧
    (∀ f g : KilledSpace S.G S.b S.bdry S.connected S.bdry_nonempty,
      @Inner.inner ℝ _ _ f g = S.inner f.toFun g.toFun) ∧
    CompleteSpace (KilledSpace S.G S.b S.bdry S.connected S.bdry_nonempty) := by
  refine ⟨fun f => ?_, fun u hu => ?_, fun f g => ?_, inferInstance⟩
  · rw [H0_eq]
    exact f.2
  · rw [H0_eq] at hu
    exact ⟨⟨u, hu⟩, rfl⟩
  · rw [KilledSpace.inner_def, S.inner_eq_killedForm f.lt_top g.lt_top]

end Setting21

/-! ### Minimisers in the sense of Prop 2.1 -/

section Minimizers

/-- "`u` minimises `F` among all functions equal to `φ` on `B`", read as in Prop 2.1 (the minimiser lies in the admissible
class `I`, of finite energy): `u = φ` on `B`, `F(u) < ∞`, and `F(u) ≤ F(f)` for every `f` with `f = φ` on `B`. -/
structure IsMinimizerOn {α : Type*} (F : (α → ℝ) → ℝ≥0∞) (B : Set α) (φ u : α → ℝ) : Prop where
  eqOn : EqOn u φ B
  lt_top : F u < ⊤
  le : ∀ f : α → ℝ, EqOn f φ B → F u ≤ F f

variable {V : Type*} (G : ConductanceGraph V)

/-- The energy `∑_{e ∈ E} a(e) |∇f(e)|² + ∑_{v ∈ V} b(v) f(v)²`, killing on all of `V` (Lemmas 2.10, 2.18, 2.19). -/
noncomputable def fullEnergy (b : V → ℝ≥0) (f : V → ℝ) : ℝ≥0∞ :=
  edgeEnergy G f + ∑' v, ENNReal.ofReal ((b v : ℝ) * f v ^ 2)

lemma fullEnergy_eq_killedEnergy (b : V → ℝ≥0) (f : V → ℝ) : fullEnergy G b f = killedEnergy G b ∅ f := by
  rw [fullEnergy, killedEnergy, edgeEnergy_eq_dirichletEnergy, killingEnergy, compl_empty]
  simp only [indicator_univ]

variable {G}

lemma isMinimizerOn_killedEnergy_iff {b : V → ℝ≥0} {B : Set V} {φ u : V → ℝ} :
    IsMinimizerOn (killedEnergy G b B) B φ u ↔ IsKilledMinimizer G b B φ u :=
  ⟨fun h => ⟨h.eqOn, h.lt_top, h.le⟩, fun h => ⟨h.eqOn, h.lt_top, h.le⟩⟩

/-- Minimising the energy with killing on all of `V` (the boundary term `∑_B b φ²` being finite) is the library's
`IsKilledMinimizer` (killing off `B`). -/
theorem isMinimizerOn_fullEnergy_iff {b : V → ℝ≥0} {B : Set V} {φ u : V → ℝ}
    (hφ : ∑' v, B.indicator (fun v => ENNReal.ofReal ((b v : ℝ) * φ v ^ 2)) v < ⊤) :
    IsMinimizerOn (fullEnergy G b) B φ u ↔ IsKilledMinimizer G b B φ u := by
  rw [isKilledMinimizer_iff_empty_boundary hφ]
  have hF : fullEnergy G b = killedEnergy G b ∅ := funext (fullEnergy_eq_killedEnergy G b)
  rw [hF]
  exact ⟨fun h => ⟨h.eqOn, h.lt_top, h.le⟩, fun h => ⟨h.1, h.2.1, h.2.2⟩⟩

/-- Minimising the Dirichlet energy `E₀ = ∑_{e ∈ E} a(e) |∇f(e)|²` is `IsKilledMinimizer` with `b = 0`. -/
theorem isMinimizerOn_edgeEnergy_iff {B : Set V} {φ u : V → ℝ} :
    IsMinimizerOn (edgeEnergy G) B φ u ↔ IsKilledMinimizer G (fun _ => 0) B φ u := by
  rw [← isMinimizerOn_killedEnergy_iff]
  have hF : edgeEnergy G = killedEnergy G (fun _ => 0) B :=
    funext fun f => by rw [killedEnergy_zero_eq, edgeEnergy_eq_dirichletEnergy]
  rw [hF]

/-- The boundary term is finite when `B` is finite. -/
lemma tsum_indicator_lt_top_of_finite {b : V → ℝ≥0} {B : Set V} (hB : B.Finite) (φ : V → ℝ) :
    ∑' v, B.indicator (fun v => ENNReal.ofReal ((b v : ℝ) * φ v ^ 2)) v < ⊤ := by
  classical
  rw [tsum_eq_sum (s := hB.toFinset) fun v hv => indicator_of_notMem (fun h => hv (hB.mem_toFinset.2 h)) _]
  exact ENNReal.sum_lt_top.2 fun v _ => (indicator_le_self _ _ v).trans_lt ENNReal.ofReal_lt_top

/-- The boundary term is finite when `∑_B b < ∞` and `|φ| ≤ M` on `B`. -/
lemma tsum_indicator_lt_top_of_bdd {b : V → ℝ≥0} {B : Set V} (hb : Summable fun v : B => (b v : ℝ))
    {φ : V → ℝ} {M : ℝ} (hM : ∀ v ∈ B, |φ v| ≤ M) :
    ∑' v, B.indicator (fun v => ENNReal.ofReal ((b v : ℝ) * φ v ^ 2)) v < ⊤ := by
  rw [← tsum_subtype B (fun v => ENNReal.ofReal ((b v : ℝ) * φ v ^ 2))]
  have hle : ∀ v : B, ENNReal.ofReal ((b v : ℝ) * φ v ^ 2) ≤ ENNReal.ofReal ((b v : ℝ) * M ^ 2) := by
    intro v
    refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left ?_ (b v).coe_nonneg)
    have h := hM v v.2
    have h0 : 0 ≤ |φ v| := abs_nonneg _
    rw [← sq_abs]
    exact pow_le_pow_left₀ h0 h 2
  refine (ENNReal.tsum_le_tsum hle).trans_lt ?_
  have hs : Summable fun v : B => (b v : ℝ) * M ^ 2 := hb.mul_right _
  rw [← ENNReal.ofReal_tsum_of_nonneg (f := fun v : B => (b v : ℝ) * M ^ 2)
    (fun v => mul_nonneg (b v).coe_nonneg (sq_nonneg M)) hs]
  exact ENNReal.ofReal_lt_top

end Minimizers

/-! ### Laplacian, directed edges, vector fields (Notation 2.2, Definition 2.11, Notations 2.12, 2.13) -/

section VectorFields

variable {V : Type*} (G : ConductanceGraph V)

/-- **The discrete Laplacian of Notation 2.2**, `Δ^G_a f(v) = ∑_{w ∼ v} a(w, v) (f(w) - f(v))`, a sum over the neighbours
of `v`. -/
noncomputable def laplacian (f : V → ℝ) (v : V) : ℝ :=
  ∑' w : {w : V // G.Adj w v}, G.c w v * (f w - f v)

/-- Notation 2.2 is the library's `graphLaplacian`. -/
theorem laplacian_eq_graphLaplacian (f : V → ℝ) (v : V) : laplacian G f v = graphLaplacian G f v := by
  rw [laplacian, graphLaplacian]
  have hsupp : Function.support (fun w => G.c w v * (f w - f v)) ⊆ {w | G.Adj w v} := by
    intro w hw
    by_contra hadj
    exact hw (by simp [c_eq_zero_of_not_adj G hadj])
  refine (tsum_subtype_eq_of_support_subset (f := fun w => G.c w v * (f w - f v)) hsupp).trans
    (tsum_congr fun w => ?_)
  rw [ConductanceGraph.lapTerm, G.c_symm]

/-- **A vector field (Definition 2.11)**: a map `θ : Ē → ℝ` on the directed edges `Ē` of `G` (the darts of
`G.toSimpleGraph`) with `θ(v, w) = -θ(w, v)` for all adjacent `v, w`. -/
structure VectorField where
  /-- The values `θ(v, w)` on directed edges `(v, w)`. -/
  toFun : G.toSimpleGraph.Dart → ℝ
  /-- `θ(v, w) = -θ(w, v)`. -/
  antisymm : ∀ d, toFun d.symm = -toFun d

namespace VectorField

variable {G}

/-- `θ(v, w)` for `v ∼ w`. -/
def apply (θ : VectorField G) {v w : V} (h : G.Adj v w) : ℝ := θ.toFun ⟨(v, w), h⟩

lemma apply_swap (θ : VectorField G) {v w : V} (h : G.Adj v w) :
    θ.apply (G.adj_symm h) = -θ.apply h :=
  θ.antisymm ⟨(v, w), h⟩

open Classical in
/-- The extension of `θ` by `0` to all ordered pairs, the encoding used by the library's `vectorFieldDiv`. -/
noncomputable def extend (θ : VectorField G) (v w : V) : ℝ := if h : G.Adj v w then θ.apply h else 0

lemma extend_of_adj (θ : VectorField G) {v w : V} (h : G.Adj v w) : θ.extend v w = θ.apply h := by
  classical exact dite_eq_left h

lemma extend_of_not_adj (θ : VectorField G) {v w : V} (h : ¬ G.Adj v w) : θ.extend v w = 0 := by
  classical exact dite_eq_right h

lemma extend_antisymm (θ : VectorField G) (v w : V) : θ.extend v w = -θ.extend w v := by
  by_cases h : G.Adj v w
  · rw [θ.extend_of_adj h, θ.extend_of_adj (G.adj_symm h), θ.apply_swap h, neg_neg]
  · have h' : ¬ G.Adj w v := fun h' => h (G.adj_symm h')
    rw [θ.extend_of_not_adj h, θ.extend_of_not_adj h', neg_zero]

/-- **The divergence (2.25)**: `div^G(θ)(v) = ∑_{w ∼ v} θ(w, v)`. -/
noncomputable def div (θ : VectorField G) (v : V) : ℝ := ∑' w : {w : V // G.Adj w v}, θ.apply w.2

/-- The divergence (2.25) is the library's `vectorFieldDiv` of the extension by `0`. -/
theorem div_eq_vectorFieldDiv (θ : VectorField G) (v : V) : θ.div v = vectorFieldDiv θ.extend v := by
  rw [div, vectorFieldDiv]
  have hsupp : Function.support (fun w => θ.extend w v) ⊆ {w | G.Adj w v} := by
    intro w hw
    by_contra hadj
    exact hw (θ.extend_of_not_adj hadj)
  rw [← tsum_subtype_eq_of_support_subset (f := fun w => θ.extend w v) hsupp]
  exact tsum_congr fun w => (θ.extend_of_adj w.2).symm

end VectorField

/-- **The gradient (2.26)**: `∇^G u(w, v) = u(w) - u(v)` on directed edges, a vector field. -/
def grad (u : V → ℝ) : VectorField G where
  toFun d := u d.fst - u d.snd
  antisymm d := by simp [SimpleGraph.Dart.symm]

/-- **The weighted gradient (2.27)**: `∇^G_a u(w, v) = a(w, v) (u(w) - u(v))` on directed edges, a vector field. -/
def gradA (u : V → ℝ) : VectorField G where
  toFun d := G.c d.fst d.snd * (u d.fst - u d.snd)
  antisymm d := by
    simp only [SimpleGraph.Dart.symm]
    show G.c d.snd d.fst * (u d.snd - u d.fst) = -(G.c d.fst d.snd * (u d.fst - u d.snd))
    rw [G.c_symm]
    ring

@[simp] lemma grad_apply (u : V → ℝ) {v w : V} (h : G.Adj v w) : (grad G u).apply h = u v - u w := rfl

@[simp] lemma gradA_apply (u : V → ℝ) {v w : V} (h : G.Adj v w) :
    (gradA G u).apply h = G.c v w * (u v - u w) := rfl

/-- **(2.28)**: `Δ^G_a u = div^G(∇^G_a u)`. -/
theorem laplacian_eq_div_gradA (u : V → ℝ) (v : V) : laplacian G u v = (gradA G u).div v := rfl

/-- **The product (2.29) of two vector fields on an undirected edge** `e = {v, w}`:
`θ(e) θ̃(e) = θ(v, w) θ̃(v, w) (= θ(w, v) θ̃(w, v))`, extended by `0` off the edges. -/
noncomputable def edgeMul (θ θ' : VectorField G) : Sym2 V → ℝ :=
  Sym2.lift ⟨fun v w => θ.extend v w * θ'.extend v w, fun v w => by
    dsimp only
    rw [θ.extend_antisymm v w, θ'.extend_antisymm v w, neg_mul_neg]⟩

/-- Notation 2.13: on an edge `e = {v, w}` the product is `θ(v, w) θ̃(v, w)`, and also `θ(w, v) θ̃(w, v)`. -/
theorem edgeMul_mk (θ θ' : VectorField G) {v w : V} (h : G.Adj v w) :
    edgeMul G θ θ' s(v, w) = θ.apply h * θ'.apply h ∧
      edgeMul G θ θ' s(v, w) = θ.apply (G.adj_symm h) * θ'.apply (G.adj_symm h) := by
  refine ⟨?_, ?_⟩
  · show θ.extend v w * θ'.extend v w = _
    rw [θ.extend_of_adj h, θ'.extend_of_adj h]
  · show θ.extend v w * θ'.extend v w = _
    rw [θ.extend_of_adj h, θ'.extend_of_adj h, θ.apply_swap h, θ'.apply_swap h, neg_mul_neg]

/-- The weight `a(e)` on an unordered pair `e = {x, y}`: `c x y` (`0` off the edges). -/
noncomputable def edgeWeight : Sym2 V → ℝ := Sym2.lift ⟨G.c, G.c_symm⟩

@[simp] lemma edgeWeight_mk (x y : V) : edgeWeight G s(x, y) = G.c x y := rfl

/-- `a(e) ∇u(e) ∇ũ(e)` (the product (2.29) of `∇u`, `∇ũ` times `a(e)`) is `edgeProd`. -/
lemma edgeWeight_mul_edgeMul_grad (u u' : V → ℝ) (e : Sym2 V) :
    edgeWeight G e * edgeMul G (grad G u) (grad G u') e = edgeProd G u u' e := by
  induction e using Sym2.ind with
  | _ x y =>
    show G.c x y * ((grad G u).extend x y * (grad G u').extend x y) = G.c x y * ((u x - u y) * (u' x - u' y))
    by_cases h : G.Adj x y
    · rw [VectorField.extend_of_adj _ h, VectorField.extend_of_adj _ h, grad_apply, grad_apply]
    · rw [c_eq_zero_of_not_adj G h, zero_mul, zero_mul]

lemma support_edgeMul_subset (θ θ' : VectorField G) :
    Function.support (edgeMul G θ θ') ⊆ G.toSimpleGraph.edgeSet := by
  intro e he
  induction e using Sym2.ind with
  | _ x y =>
    by_contra h
    have hadj : ¬ G.Adj x y := h
    exact he (show θ.extend x y * θ'.extend x y = 0 by rw [θ.extend_of_not_adj hadj, zero_mul])

lemma edgeMul_grad_mk (θ : VectorField G) (g : V → ℝ) (x y : V) :
    edgeMul G θ (grad G g) s(x, y) = θ.extend x y * (g x - g y) := by
  show θ.extend x y * (grad G g).extend x y = _
  by_cases h : G.Adj x y
  · rw [(grad G g).extend_of_adj h, grad_apply]
  · rw [θ.extend_of_not_adj h, zero_mul, zero_mul]

lemma edgeMul_gradA_grad (u g : V → ℝ) (e : Sym2 V) :
    edgeMul G (gradA G u) (grad G g) e = edgeWeight G e * edgeMul G (grad G u) (grad G g) e := by
  induction e using Sym2.ind with
  | _ x y =>
    show (gradA G u).extend x y * (grad G g).extend x y =
      G.c x y * ((grad G u).extend x y * (grad G g).extend x y)
    by_cases h : G.Adj x y
    · rw [(gradA G u).extend_of_adj h, (grad G g).extend_of_adj h, (grad G u).extend_of_adj h,
        gradA_apply, grad_apply, grad_apply]
      ring
    · rw [(gradA G u).extend_of_not_adj h, c_eq_zero_of_not_adj G h]
      ring

/-- **Lemma 2.14, (2.30), in the printed form**: on a finite graph, for a vector field `θ` and `ũ` vanishing on `B`,
`-∑_{v ∈ V \ B} div^G(θ)(v) ũ(v) = ∑_{e ∈ E} θ(e) ∇^G ũ(e)`. From the library's `neg_sum_vectorFieldDiv_mul`. -/
theorem neg_tsum_div_mul_eq [Finite V] (B : Set V) (θ : VectorField G) {g : V → ℝ} (hg : EqOn g 0 B) :
    -∑' v : ↥Bᶜ, θ.div v * g v = ∑' e : G.toSimpleGraph.edgeSet, edgeMul G θ (grad G g) e := by
  cases nonempty_fintype V
  have hL : ∑' v : ↥Bᶜ, θ.div v * g v = ∑ v, Bᶜ.indicator (fun v => vectorFieldDiv θ.extend v * g v) v := by
    rw [tsum_subtype (Bᶜ) (fun v => θ.div v * g v), tsum_fintype]
    refine Finset.sum_congr rfl fun v _ => ?_
    simp only [θ.div_eq_vectorFieldDiv]
  rw [hL, neg_sum_vectorFieldDiv_mul θ.extend_antisymm hg,
    tsum_subtype_eq_of_support_subset (support_edgeMul_subset G θ (grad G g))]
  have hs : Summable fun p : V × V => edgeMul G θ (grad G g) s(p.1, p.2) := Summable.of_finite
  have h := tsum_prod_eq_two_mul_tsum_sym2_real (edgeMul G θ (grad G g))
    (fun x => by rw [edgeMul_grad_mk]; ring) hs
  rw [div_eq_iff two_ne_zero, mul_comm, ← h, tsum_fintype]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [edgeMul_grad_mk]

/-- **Lemma 2.14, (2.31), in the printed form**: `-∑_{v ∈ V \ B} Δ^G_a u(v) ũ(v) = ∑_{e ∈ E} a(e) ∇^G u(e) ∇^G ũ(e)`,
from (2.30) and (2.28), as in the paper. -/
theorem neg_tsum_laplacian_mul_eq [Finite V] (B : Set V) (u : V → ℝ) {g : V → ℝ} (hg : EqOn g 0 B) :
    -∑' v : ↥Bᶜ, laplacian G u v * g v =
      ∑' e : G.toSimpleGraph.edgeSet, edgeWeight G e * edgeMul G (grad G u) (grad G g) e := by
  simp_rw [laplacian_eq_div_gradA, ← edgeMul_gradA_grad]
  exact neg_tsum_div_mul_eq G B (gradA G u) hg

end VectorFields

end ParameterizedWalk.Revised.S2
