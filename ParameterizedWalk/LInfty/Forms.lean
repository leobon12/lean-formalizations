import ParameterizedWalk.Tiling.NoFlux
import ParameterizedWalk.Discrete.Barrier
import ParameterizedWalk.Discrete.KilledHilbert
import ParameterizedWalk.Discrete.RefGraphBridge

/-!
# The energy on `(B₁A, Ē[A])`, discrete solutions, the effective mesh (Paper §4)

Blueprint W3, "Forms and discrete solutions", "Effective mesh" (ruling W6). For `A ⊆ T.V`:

* `touchingCellGraph T hfin A`: the edges `Ē[A]` of the tiling graph, as a conductance graph on all of `T.V`
  (the vertices off `B₁A` are isolated, so nothing depends on the values of a function there);
* `cellEnergy T hfin b A f = 𝓔_A(f)`, `cellForm T hfin b A f g = 𝓔_A(f, g)`, killing `b`, killed on `A`;
* `IsDiscreteSolution T hfin b A f u`: (DS), with right side `f`;
* `IsEffectiveMeshBound T A e`, `effectiveMesh T A`: (4.1);
* `edgeVolumeSum T A = ∑_{e ∈ Ē[A]} ‖e‖ Vol_{d-1}(H_e)`.
-/

open Filter Topology Set MeasureTheory
open scoped ENNReal NNReal

namespace ParameterizedWalk

open BouRabeeGwynne ReflectedWalk CellGeometry

variable {d : ℕ}

/-- The edges `Ē[A]`, with the conductances of the tiling, as a conductance graph on `T.V`. -/
noncomputable def touchingCellGraph (T : OrthogonalTiling d) (hfin : GraphLocallyFinite T) (A : Set T.V) :
    ConductanceGraph T.V :=
  touchingGraph (toConductanceGraph T hfin) A

/-- The killing `v ↦ μ(P_v)`. As a real number this is `cellMass T μ v`, by `rfl`. -/
noncomputable def cellKilling (T : OrthogonalTiling d) (μ : Measure (Euc d)) (v : T.V) : ℝ≥0 :=
  (μ (T.cell v).carrier).toNNReal

/-- `𝓔_A(f) = ∑_{e ∈ Ē[A]} a(e) ∇f(e)² + ∑_{v ∈ A} b(v) f(v)²`, in `ℝ≥0∞`. -/
noncomputable def cellEnergy (T : OrthogonalTiling d) (hfin : GraphLocallyFinite T) (b : T.V → ℝ≥0)
    (A : Set T.V) (f : T.V → ℝ) : ℝ≥0∞ :=
  killedEnergy (touchingCellGraph T hfin A) b Aᶜ f

/-- `𝓔_A(f, g) = ∑_{e ∈ Ē[A]} a(e) ∇f(e) ∇g(e) + ∑_{v ∈ A} b(v) f(v) g(v)`. -/
noncomputable def cellForm (T : OrthogonalTiling d) (hfin : GraphLocallyFinite T) (b : T.V → ℝ≥0)
    (A : Set T.V) (f g : T.V → ℝ) : ℝ :=
  killedForm (touchingCellGraph T hfin A) b Aᶜ f g

/-- `ℋ₀(A)`: bounded on `A`, vanishing on `∂A`, of finite energy. Values off `B₁A` play no role. -/
structure IsCellTest (T : OrthogonalTiling d) (hfin : GraphLocallyFinite T) (b : T.V → ℝ≥0)
    (A : Set T.V) (ψ : T.V → ℝ) : Prop where
  bounded : ∃ M, ∀ v ∈ A, |ψ v| ≤ M
  boundary : ∀ v ∈ T.vertexBoundary A, ψ v = 0
  energy_lt_top : cellEnergy T hfin b A ψ < ⊤

/-- (DS): `u` is bounded on `B₁A`, of finite energy, and `𝓔_A(u, ψ) = ∑_{v ∈ A} f(v) ψ(v)` for `ψ ∈ ℋ₀(A)`
(Paper §4, blueprint W3). The theorems take `f v = cellMass T ν₁ v - cellMass T ν₂ v`. -/
structure IsDiscreteSolution (T : OrthogonalTiling d) (hfin : GraphLocallyFinite T) (b : T.V → ℝ≥0)
    (A : Set T.V) (f u : T.V → ℝ) : Prop where
  bounded : ∃ M, ∀ v ∈ T.closedVertexSet A, |u v| ≤ M
  energy_lt_top : cellEnergy T hfin b A u < ⊤
  weak : ∀ ψ, IsCellTest T hfin b A ψ → cellForm T hfin b A u ψ = ∑' v : A, f v * ψ v

/-- `e` bounds the effective mesh (4.1): `diam P_v ≤ e` and `‖y - w‖ ≤ e` for `v ∈ A`, `w ∼ v`, `y ∈ H_{v,w}`. -/
structure IsEffectiveMeshBound (T : OrthogonalTiling d) (A : Set T.V) (e : ℝ) : Prop where
  nonneg : 0 ≤ e
  dist_le : ∀ v ∈ A, ∀ x ∈ (T.cell v).carrier, ∀ y ∈ (T.cell v).carrier, dist x y ≤ e
  facet_dist_le : ∀ v ∈ A, ∀ w, T.adj v w → ∀ y ∈ T.facet v w, dist y (T.pos w) ≤ e

/-- The effective mesh (4.1) `𝔢(A) = sup_{v ∈ A} max{diam P_v, sup_{w ∼ v, y ∈ H_{v,w}} ‖y - w‖}`, in `ℝ≥0∞`
(ruling W6). -/
noncomputable def effectiveMesh (T : OrthogonalTiling d) (A : Set T.V) : ℝ≥0∞ :=
  ⨆ v ∈ A, max (Metric.ediam (T.cell v).carrier)
    (⨆ w ∈ T.neighbors v, ⨆ y ∈ T.facet v w, edist y (T.pos w))

/-- `∑_{e ∈ Ē[A]} ‖e‖ Vol_{d-1}(H_e)`, half the sum over ordered pairs. -/
noncomputable def edgeVolumeSum (T : OrthogonalTiling d) (A : Set T.V) : ℝ≥0∞ :=
  (∑' p : T.V × T.V, {p : T.V × T.V | touchingEdge T A p.1 p.2}.indicator
    (fun p => ENNReal.ofReal ‖T.pos p.2 - T.pos p.1‖ * T.facetVolume p.1 p.2) p) / 2

/-- The discrete gradient field `∇_a f(x, y) = a(x, y) (f(x) - f(y))`. -/
noncomputable def gradField (T : OrthogonalTiling d) (f : T.V → ℝ) (x y : T.V) : ℝ :=
  T.conductanceReal x y * (f x - f y)

variable {T : OrthogonalTiling d} {hfin : GraphLocallyFinite T} {b : T.V → ℝ≥0} {A : Set T.V}

lemma conductanceReal_eq_zero_of_not_adj' {x y : T.V} (h : ¬T.adj x y) : T.conductanceReal x y = 0 :=
  conductanceReal_eq_zero_of_not_adj h

lemma touchingCellGraph_c (x y : T.V) : (touchingCellGraph T hfin A).c x y =
    {p : T.V × T.V | touchingEdge T A p.1 p.2}.indicator (fun p => T.conductanceReal p.1 p.2) (x, y) := by
  by_cases hxy : x ∈ A ∨ y ∈ A
  · rw [touchingCellGraph, touchingGraph_c_of_mem hxy]
    by_cases hadj : T.adj x y
    · rw [Set.indicator_of_mem (show (x, y) ∈ {p : T.V × T.V | touchingEdge T A p.1 p.2} from ⟨hadj, hxy⟩)]
      rfl
    · rw [Set.indicator_of_notMem (show (x, y) ∉ {p : T.V × T.V | touchingEdge T A p.1 p.2} from
        fun h => hadj h.1)]
      exact conductanceReal_eq_zero_of_not_adj hadj
  · rw [touchingCellGraph, touchingGraph_c_of_not_mem hxy,
      Set.indicator_of_notMem (show (x, y) ∉ {p : T.V × T.V | touchingEdge T A p.1 p.2} from
        fun h => hxy h.2)]

lemma touchingCellGraph_c_of_touching {x y : T.V} (h : touchingEdge T A x y) :
    (touchingCellGraph T hfin A).c x y = T.conductanceReal x y := by
  rw [touchingCellGraph_c, Set.indicator_of_mem (show (x, y) ∈ _ from h)]

lemma touchingCellGraph_c_of_not_touching {x y : T.V} (h : ¬touchingEdge T A x y) :
    (touchingCellGraph T hfin A).c x y = 0 := by
  rw [touchingCellGraph_c, Set.indicator_of_notMem (show (x, y) ∉ _ from h)]

lemma mem_closedVertexSet_left {x y : T.V} (h : touchingEdge T A x y) : x ∈ T.closedVertexSet A := by
  by_cases hx : x ∈ A
  · exact Or.inl hx
  · exact Or.inr ⟨hx, y, h.2.resolve_left hx, T.adj_symm h.1⟩

lemma mem_closedVertexSet_right {x y : T.V} (h : touchingEdge T A x y) : y ∈ T.closedVertexSet A :=
  mem_closedVertexSet_left (x := y) (y := x) ⟨T.adj_symm h.1, h.2.symm⟩

lemma gradSq_touchingCellGraph (f : T.V → ℝ) (p : T.V × T.V) :
    (touchingCellGraph T hfin A).gradSq f p = energyTerm T A f p := by
  by_cases hp : touchingEdge T A p.1 p.2
  · rw [ConductanceGraph.gradSq, touchingCellGraph_c_of_touching hp, energyTerm,
      Set.indicator_of_mem (show p ∈ {p : T.V × T.V | touchingEdge T A p.1 p.2} from hp)]
  · rw [ConductanceGraph.gradSq, touchingCellGraph_c_of_not_touching hp, energyTerm,
      Set.indicator_of_notMem (show p ∉ {p : T.V × T.V | touchingEdge T A p.1 p.2} from hp), zero_mul]

/-- The Dirichlet part of `cellEnergy` is WP1B's `edgeEnergy`. -/
lemma dirichletEnergy_touchingCellGraph (f : T.V → ℝ) :
    dirichletEnergy (touchingCellGraph T hfin A) f = edgeEnergy T A f := by
  rw [dirichletEnergy, edgeEnergy_eq_tsum]
  simp_rw [gradSq_touchingCellGraph]

lemma edgeEnergy_le_cellEnergy (f : T.V → ℝ) : edgeEnergy T A f ≤ cellEnergy T hfin b A f := by
  rw [← dirichletEnergy_touchingCellGraph (hfin := hfin)]
  exact dirichletEnergy_le_killedEnergy f

lemma edgeEnergy_ne_top_of_cellEnergy {f : T.V → ℝ} (hf : cellEnergy T hfin b A f < ⊤) :
    edgeEnergy T A f ≠ ⊤ :=
  ((edgeEnergy_le_cellEnergy f).trans_lt hf).ne

/-- The term of the bilinear form is the pairing of the discrete gradient field with `∇ψ`. -/
lemma gradProd_touchingCellGraph (f ψ : T.V → ℝ) (p : T.V × T.V) :
    (touchingCellGraph T hfin A).gradProd f ψ p = pairingTerm T A (gradField T f) ψ p := by
  by_cases hp : touchingEdge T A p.1 p.2
  · rw [ConductanceGraph.gradProd, touchingCellGraph_c_of_touching hp, pairingTerm,
      Set.indicator_of_mem (show p ∈ {p : T.V × T.V | touchingEdge T A p.1 p.2} from hp), gradField]
    ring
  · rw [ConductanceGraph.gradProd, touchingCellGraph_c_of_not_touching hp, pairingTerm,
      Set.indicator_of_notMem (show p ∉ {p : T.V × T.V | touchingEdge T A p.1 p.2} from hp), zero_mul]

/-- The killing part of the form, over the subtype `A`. -/
lemma tsum_killing_eq_subtype (f g : T.V → ℝ) :
    ∑' v, (Aᶜ)ᶜ.indicator (fun v => (b v : ℝ) * (f v * g v)) v = ∑' v : A, (b v : ℝ) * (f v * g v) := by
  rw [compl_compl, tsum_subtype A (fun v => (b v : ℝ) * (f v * g v))]

/-- `𝓔_A(f, ψ)` as half the ordered-pair sum of the pairing, plus the sum over `A`. -/
lemma cellForm_eq (f ψ : T.V → ℝ) :
    cellForm T hfin b A f ψ = (∑' p, pairingTerm T A (gradField T f) ψ p) / 2 +
      ∑' v : A, (b v : ℝ) * (f v * ψ v) := by
  rw [cellForm, killedForm, tsum_killing_eq_subtype, ConductanceGraph.dirichletForm]
  simp_rw [gradProd_touchingCellGraph]

/-- The energy depends only on the values on `B₁A`. -/
lemma cellEnergy_congr {f g : T.V → ℝ} (h : EqOn f g (T.closedVertexSet A)) :
    cellEnergy T hfin b A f = cellEnergy T hfin b A g := by
  have h1 : ∀ p, (touchingCellGraph T hfin A).gradSq f p = (touchingCellGraph T hfin A).gradSq g p := by
    intro p
    by_cases hp : touchingEdge T A p.1 p.2
    · simp only [ConductanceGraph.gradSq, h (mem_closedVertexSet_left hp), h (mem_closedVertexSet_right hp)]
    · simp only [ConductanceGraph.gradSq, touchingCellGraph_c_of_not_touching hp, zero_mul]
  have h2 : ∀ v, (Aᶜ)ᶜ.indicator (fun v => ENNReal.ofReal ((b v : ℝ) * f v ^ 2)) v =
      (Aᶜ)ᶜ.indicator (fun v => ENNReal.ofReal ((b v : ℝ) * g v ^ 2)) v := by
    intro v
    by_cases hv : v ∈ A
    · simp [hv, h (Or.inl hv : v ∈ T.closedVertexSet A)]
    · simp [hv]
  rw [cellEnergy, cellEnergy, killedEnergy, killedEnergy, dirichletEnergy, dirichletEnergy, killingEnergy,
    killingEnergy]
  simp_rw [h1, h2]

/-- The form depends only on the values on `B₁A`. -/
lemma cellForm_congr {f g f' g' : T.V → ℝ} (h : EqOn f f' (T.closedVertexSet A))
    (h' : EqOn g g' (T.closedVertexSet A)) :
    cellForm T hfin b A f g = cellForm T hfin b A f' g' := by
  have h1 : ∀ p, (touchingCellGraph T hfin A).gradProd f g p =
      (touchingCellGraph T hfin A).gradProd f' g' p := by
    intro p
    by_cases hp : touchingEdge T A p.1 p.2
    · simp only [ConductanceGraph.gradProd, h (mem_closedVertexSet_left hp), h (mem_closedVertexSet_right hp),
        h' (mem_closedVertexSet_left hp), h' (mem_closedVertexSet_right hp)]
    · simp only [ConductanceGraph.gradProd, touchingCellGraph_c_of_not_touching hp, zero_mul]
  have h2 : ∀ v : A, (b v : ℝ) * (f v * g v) = (b v : ℝ) * (f' v * g' v) := fun v => by
    rw [h (Or.inl v.2 : (v : T.V) ∈ T.closedVertexSet A), h' (Or.inl v.2 : (v : T.V) ∈ T.closedVertexSet A)]
  rw [cellForm, cellForm, killedForm, killedForm, tsum_killing_eq_subtype, tsum_killing_eq_subtype,
    ConductanceGraph.dirichletForm, ConductanceGraph.dirichletForm]
  simp_rw [h1, h2]

/-- A function of finite energy has summable energy terms, and `𝓔_A(f)` in real form. -/
lemma cellEnergy_toReal {f : T.V → ℝ} (hf : cellEnergy T hfin b A f < ⊤) :
    (cellEnergy T hfin b A f).toReal = cellForm T hfin b A f f :=
  (killedForm_self f hf).symm

lemma summable_killing_sq {f : T.V → ℝ} (hf : cellEnergy T hfin b A f < ⊤) :
    Summable fun v : A => (b v : ℝ) * f v ^ 2 := by
  have h := (killedEnergy_lt_top_iff.1 hf).2
  rw [compl_compl] at h
  exact (summable_subtype_iff_indicator (s := A)
    (f := fun v => (b v : ℝ) * f v ^ 2)).2 h

/-- `𝓔_A(f) = ofReal(½∑ energyTerm + ∑_A b f²)`: the two real parts. -/
lemma cellEnergy_eq_ofReal {f : T.V → ℝ} (hf : cellEnergy T hfin b A f < ⊤) :
    cellEnergy T hfin b A f = ENNReal.ofReal ((∑' p, energyTerm T A f p) / 2 +
      ∑' v : A, (b v : ℝ) * f v ^ 2) := by
  rw [← ENNReal.ofReal_toReal hf.ne, cellEnergy_toReal hf, cellForm, killedForm, tsum_killing_eq_subtype,
    ConductanceGraph.dirichletForm]
  simp_rw [ConductanceGraph.gradProd_self, gradSq_touchingCellGraph, sq]

end ParameterizedWalk
