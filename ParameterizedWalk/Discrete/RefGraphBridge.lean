import ParameterizedWalk.Discrete.WellPosedness
import ParameterizedWalk.Frozen.IsDiscreteEnergyMinimizer
import ParameterizedWalk.Frozen.SolvesDiscretePDE
import ParameterizedWalk.Frozen.RefGraph

/-!
# The frozen discrete problems (1.19), (1.21) in terms of the killed energy (Paper Lemma 1.5.A)

The frozen `discreteEnergy`, `IsDiscreteEnergyMinimizer` and `SolvesDiscretePDE` live on functions on
all of `T.V`. This file identifies them with `killedEnergy`, `IsKilledMinimizer`, `SolvesKilledPoisson`
for the minimal reference graph `refGraph T hfin U`, boundary `∂V[U]` and killing `μ(P_v)`:

* `discreteEnergy_eq_killedEnergy`, `isDiscreteEnergyMinimizer_iff`, `solvesDiscretePDE_iff`;
* `exists_isDiscreteEnergyMinimizer`, `IsDiscreteEnergyMinimizer.eqOn_closed`: Paper Lemma 1.5.A for
  (1.21), given connectedness (`connected_refGraph`), `∂V[U] ≠ ∅` and finite energy of the data;
* `existsUnique_refPoisson`: Paper Lemma 1.5.A for (1.19), on a finite `\overline{V[U]}`.
-/

open Filter Topology Set MeasureTheory
open scoped ENNReal NNReal
open BouRabeeGwynne

namespace ParameterizedWalk

open ReflectedWalk

variable {d : ℕ} (T : OrthogonalTiling d) (hfin : GraphLocallyFinite T) (U : Set (Euc d))
  (μ : Measure (Euc d))

/-- The killing function `μ(P_v)` on `\overline{V[U]}`, as a function to `ℝ≥0`. -/
noncomputable def refKilling (v : closedCellsMeeting T U) : ℝ≥0 :=
  (μ (T.cell (v : T.V)).carrier).toNNReal

/-- The boundary `∂V[U]` as a subset of the vertices of the reference graph. -/
def refBoundary : Set (closedCellsMeeting T U) := Subtype.val ⁻¹' boundaryCellsMeeting T U

variable {T U}

lemma mem_refBoundary_compl {v : closedCellsMeeting T U} :
    v ∈ (refBoundary T U)ᶜ ↔ (v : T.V) ∈ cellsMeeting T U := by
  have hv := v.2
  simp only [closedCellsMeeting, OrthogonalTiling.closedVertexSet, mem_union] at hv
  constructor
  · intro h
    rcases hv with hv | hv
    · exact hv
    · exact (h hv).elim
  · intro h h'
    exact h'.1 h

lemma mem_closed_of_mem {v : T.V} (hv : v ∈ cellsMeeting T U) : v ∈ closedCellsMeeting T U :=
  Or.inl hv

lemma mem_closed_of_adj {v w : T.V} (hv : v ∈ cellsMeeting T U) (hvw : T.adj v w) :
    w ∈ closedCellsMeeting T U := by
  by_cases hw : w ∈ cellsMeeting T U
  · exact Or.inl hw
  · exact Or.inr ⟨hw, v, hv, hvw⟩

lemma refGraph_c_eq {v w : closedCellsMeeting T U}
    (h : (v : T.V) ∈ cellsMeeting T U ∨ (w : T.V) ∈ cellsMeeting T U) :
    (refGraph T hfin U).c v w = T.conductanceReal v w := by
  simp [refGraph, h]

lemma refGraph_c_eq_zero {v w : closedCellsMeeting T U}
    (h : ¬((v : T.V) ∈ cellsMeeting T U ∨ (w : T.V) ∈ cellsMeeting T U)) :
    (refGraph T hfin U).c v w = 0 := by
  simp [refGraph, h]

lemma conductanceReal_eq_zero_of_not_adj {v w : T.V} (h : ¬T.adj v w) :
    T.conductanceReal v w = 0 := by
  simp [OrthogonalTiling.conductanceReal, h]

variable {μ}

/-- The frozen energy (1.21) is the killed energy on the reference graph, if `μ(P_v) < ∞` on `V[U]`. -/
theorem discreteEnergy_eq_killedEnergy (hμ : ∀ v ∈ cellsMeeting T U, μ (T.cell v).carrier ≠ ⊤)
    (f : T.V → ℝ) :
    discreteEnergy T U μ f = killedEnergy (refGraph T hfin U) (refKilling T U μ) (refBoundary T U)
      (fun v => f v) := by
  classical
  rw [discreteEnergy, killedEnergy, dirichletEnergy, killingEnergy]
  congr 1
  · congr 1
    let e : closedCellsMeeting T U × closedCellsMeeting T U → T.V × T.V :=
      fun q => ((q.1 : T.V), (q.2 : T.V))
    have he : Function.Injective e := fun a a' h => by
      simp only [e, Prod.mk.injEq] at h
      exact Prod.ext (Subtype.ext h.1) (Subtype.ext h.2)
    have hsupp : Function.support (Set.indicator {p : T.V × T.V | touchingEdge T (cellsMeeting T U) p.1 p.2}
        (fun p => ENNReal.ofReal (T.conductanceReal p.1 p.2 * (f p.2 - f p.1) ^ 2))) ⊆ range e := by
      intro p hp
      have hmem : touchingEdge T (cellsMeeting T U) p.1 p.2 := by
        by_contra hcon
        exact hp (indicator_of_notMem (show p ∉ {p : T.V × T.V |
          touchingEdge T (cellsMeeting T U) p.1 p.2} from hcon) _)
      obtain ⟨hadj, htouch⟩ := hmem
      have hadj' : T.adj p.2 p.1 := T.adj_symm hadj
      rcases htouch with h | h
      · exact ⟨(⟨p.1, mem_closed_of_mem h⟩, ⟨p.2, mem_closed_of_adj h hadj⟩), rfl⟩
      · exact ⟨(⟨p.1, mem_closed_of_adj h hadj'⟩, ⟨p.2, mem_closed_of_mem h⟩), rfl⟩
    rw [← he.tsum_eq hsupp]
    refine tsum_congr fun q => ?_
    simp only [e, ConductanceGraph.gradSq]
    by_cases hA : (q.1 : T.V) ∈ cellsMeeting T U ∨ (q.2 : T.V) ∈ cellsMeeting T U
    · rw [refGraph_c_eq hfin hA]
      by_cases hadj : T.adj (q.1 : T.V) q.2
      · rw [indicator_of_mem (show _ ∈ {p : T.V × T.V |
          touchingEdge T (cellsMeeting T U) p.1 p.2} from ⟨hadj, hA⟩)]
      · rw [indicator_of_notMem (show _ ∉ {p : T.V × T.V |
          touchingEdge T (cellsMeeting T U) p.1 p.2} from fun h => hadj h.1),
          conductanceReal_eq_zero_of_not_adj hadj]
        simp
    · rw [refGraph_c_eq_zero hfin hA, indicator_of_notMem (show _ ∉ {p : T.V × T.V |
        touchingEdge T (cellsMeeting T U) p.1 p.2} from fun h => hA h.2)]
      simp
  · have hsupp : Function.support (Set.indicator (cellsMeeting T U)
        (fun v => μ (T.cell v).carrier * ENNReal.ofReal (f v ^ 2))) ⊆
        range (Subtype.val : closedCellsMeeting T U → T.V) := by
      intro v hv
      have hmem : v ∈ cellsMeeting T U := by
        by_contra hcon
        exact hv (indicator_of_notMem hcon _)
      exact ⟨⟨v, mem_closed_of_mem hmem⟩, rfl⟩
    rw [← Subtype.val_injective.tsum_eq hsupp]
    refine tsum_congr fun v => ?_
    by_cases hv : (v : T.V) ∈ cellsMeeting T U
    · rw [indicator_of_mem hv, indicator_of_mem (mem_refBoundary_compl.2 hv),
        ENNReal.ofReal_mul (NNReal.coe_nonneg _), ENNReal.ofReal_coe_nnreal, refKilling,
        ENNReal.coe_toNNReal (hμ _ hv)]
    · rw [indicator_of_notMem hv, indicator_of_notMem (fun h => hv (mem_refBoundary_compl.1 h))]

/-- The boundary data on the reference graph. -/
noncomputable def refData (T : OrthogonalTiling d) (U : Set (Euc d)) (uC : Euc d → ℝ) :
    closedCellsMeeting T U → ℝ := fun v => uC (T.pos v)

/-- The frozen (1.21) on `T.V` is `IsKilledMinimizer` for the restriction to the reference graph. -/
theorem isDiscreteEnergyMinimizer_iff (hμ : ∀ v ∈ cellsMeeting T U, μ (T.cell v).carrier ≠ ⊤)
    {uC : Euc d → ℝ} {u : T.V → ℝ} :
    IsDiscreteEnergyMinimizer T U μ uC u ↔
      IsKilledMinimizer (refGraph T hfin U) (refKilling T U μ) (refBoundary T U) (refData T U uC)
        (fun v => u v) := by
  classical
  simp only [IsDiscreteEnergyMinimizer, discreteEnergy_eq_killedEnergy hfin hμ]
  constructor
  · rintro ⟨h1, h2, h3⟩
    refine ⟨fun v hv => h1 _ hv, h2, fun f hf => ?_⟩
    let F : T.V → ℝ := fun x => if hx : x ∈ closedCellsMeeting T U then f ⟨x, hx⟩ else 0
    have hF : (fun v : closedCellsMeeting T U => F v) = f := by
      funext v
      simp [F, v.2]
    have := h3 F fun v hv => by
      have hvc : v ∈ closedCellsMeeting T U := Or.inr hv
      simp only [F, hvc, ↓reduceDIte]
      exact hf hv
    rwa [hF] at this
  · rintro ⟨h1, h2, h3⟩
    refine ⟨fun v hv => h1 (x := ⟨v, Or.inr hv⟩) hv, h2, fun f hf => ?_⟩
    exact h3 _ fun v hv => hf _ hv

/-- At a vertex of `V[U]` the frozen Laplacian is the Laplacian of the reference graph. -/
theorem graphLaplacian_refGraph {u : T.V → ℝ} {v : closedCellsMeeting T U}
    (hv : (v : T.V) ∈ cellsMeeting T U) :
    graphLaplacian (refGraph T hfin U) (fun w => u w) v = discreteLaplacian T u v := by
  classical
  simp only [graphLaplacian, ConductanceGraph.lapTerm, discreteLaplacian]
  have hsupp : Function.support (fun w => T.conductanceReal v w * (u w - u v)) ⊆
      range (Subtype.val : closedCellsMeeting T U → T.V) := by
    intro w hw
    have hadj : T.adj (v : T.V) w := by
      by_contra hna
      exact hw (by simp [conductanceReal_eq_zero_of_not_adj hna])
    exact ⟨⟨w, mem_closed_of_adj hv hadj⟩, rfl⟩
  rw [← Subtype.val_injective.tsum_eq hsupp]
  exact tsum_congr fun w => by rw [refGraph_c_eq hfin (Or.inl hv)]

/-- The right side `ν₁(P_v) - ν₂(P_v)` on the reference graph. -/
noncomputable def refRight (T : OrthogonalTiling d) (U : Set (Euc d)) (ν₁ ν₂ : Measure (Euc d)) :
    closedCellsMeeting T U → ℝ := fun v => cellMass T ν₁ v - cellMass T ν₂ v

/-- The frozen (1.19) on `T.V` is `SolvesKilledPoisson` for the restriction to the reference graph. -/
theorem solvesDiscretePDE_iff {ν₁ ν₂ : Measure (Euc d)} {uC : Euc d → ℝ} {u : T.V → ℝ} :
    SolvesDiscretePDE T U μ ν₁ ν₂ uC u ↔
      SolvesKilledPoisson (refGraph T hfin U) (refKilling T U μ) (refBoundary T U)
        (refRight T U ν₁ ν₂) (refData T U uC) (fun v => u v) := by
  have hmass : ∀ v : closedCellsMeeting T U, ((refKilling T U μ v : ℝ≥0) : ℝ) = cellMass T μ v :=
    fun v => rfl
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨fun v hv => ?_, fun v hv => h2 _ hv⟩
    have hvA := mem_refBoundary_compl.1 hv
    rw [graphLaplacian_refGraph hfin hvA, hmass]
    exact h1 _ hvA
  · rintro ⟨h1, h2⟩
    refine ⟨fun v hv => ?_, fun v hv => h2 (x := ⟨v, Or.inr hv⟩) hv⟩
    have hv' : (⟨v, Or.inl hv⟩ : closedCellsMeeting T U) ∉ refBoundary T U :=
      mem_refBoundary_compl.2 hv
    have := h1 _ hv'
    rwa [graphLaplacian_refGraph hfin hv, hmass] at this

/-- Paper Lemma 1.5.A for (1.21), existence: given connectedness of the reference graph, `∂V[U] ≠ ∅`
and finite energy of the data, a minimiser exists. -/
theorem exists_isDiscreteEnergyMinimizer (hμ : ∀ v ∈ cellsMeeting T U, μ (T.cell v).carrier ≠ ⊤)
    (hG : (refGraph T hfin U).toSimpleGraph.Connected) (hB : (boundaryCellsMeeting T U).Nonempty)
    {uC : Euc d → ℝ} (hE : discreteEnergy T U μ (fun v => uC (T.pos v)) < ⊤) :
    ∃ u : T.V → ℝ, IsDiscreteEnergyMinimizer T U μ uC u := by
  classical
  obtain ⟨b₀, hb₀⟩ := hB
  have hB' : (refBoundary T U).Nonempty := ⟨⟨b₀, Or.inr hb₀⟩, hb₀⟩
  rw [discreteEnergy_eq_killedEnergy hfin hμ] at hE
  obtain ⟨w, hw⟩ := exists_isKilledMinimizer (φ := refData T U uC) hG hB'
    ⟨refData T U uC, fun _ _ => rfl, hE⟩
  let u : T.V → ℝ := fun x => if hx : x ∈ closedCellsMeeting T U then w ⟨x, hx⟩ else 0
  have hu : (fun v : closedCellsMeeting T U => u v) = w := by
    funext v
    simp [u, v.2]
  refine ⟨u, (isDiscreteEnergyMinimizer_iff hfin hμ).2 ?_⟩
  rwa [hu]

/-- Paper Lemma 1.5.A for (1.21), uniqueness: two minimisers agree on `\overline{V[U]}` (the frozen
statement does not constrain the values off `\overline{V[U]}`). -/
theorem IsDiscreteEnergyMinimizer.eqOn_closed
    (hμ : ∀ v ∈ cellsMeeting T U, μ (T.cell v).carrier ≠ ⊤)
    (hG : (refGraph T hfin U).toSimpleGraph.Connected) (hB : (boundaryCellsMeeting T U).Nonempty)
    {uC : Euc d → ℝ} {u u' : T.V → ℝ} (h : IsDiscreteEnergyMinimizer T U μ uC u)
    (h' : IsDiscreteEnergyMinimizer T U μ uC u') :
    EqOn u u' (closedCellsMeeting T U) := by
  obtain ⟨b₀, hb₀⟩ := hB
  have hB' : (refBoundary T U).Nonempty := ⟨⟨b₀, Or.inr hb₀⟩, hb₀⟩
  have heq := ((isDiscreteEnergyMinimizer_iff hfin hμ).1 h).unique hG hB'
    ((isDiscreteEnergyMinimizer_iff hfin hμ).1 h')
  intro x hx
  exact congrFun heq ⟨x, hx⟩

/-- Paper Lemma 1.5.A for (1.19): on a finite `\overline{V[U]}`, given connectedness and `∂V[U] ≠ ∅`,
the discrete PDE has a solution on `T.V`, unique on `\overline{V[U]}`. -/
theorem existsUnique_refPoisson [Finite (closedCellsMeeting T U)]
    (hG : (refGraph T hfin U).toSimpleGraph.Connected) (hB : (boundaryCellsMeeting T U).Nonempty)
    (ν₁ ν₂ : Measure (Euc d)) (uC : Euc d → ℝ) :
    (∃ u : T.V → ℝ, SolvesDiscretePDE T U μ ν₁ ν₂ uC u) ∧
      ∀ u u' : T.V → ℝ, SolvesDiscretePDE T U μ ν₁ ν₂ uC u → SolvesDiscretePDE T U μ ν₁ ν₂ uC u' →
        EqOn u u' (closedCellsMeeting T U) := by
  classical
  obtain ⟨b₀, hb₀⟩ := hB
  have hB' : (refBoundary T U).Nonempty := ⟨⟨b₀, Or.inr hb₀⟩, hb₀⟩
  obtain ⟨w, hw, -⟩ := existsUnique_solvesKilledPoisson (b := refKilling T U μ) hG hB'
    (refRight T U ν₁ ν₂) (refData T U uC)
  refine ⟨?_, fun u u' h h' x hx => ?_⟩
  · let u : T.V → ℝ := fun x => if hx : x ∈ closedCellsMeeting T U then w ⟨x, hx⟩ else 0
    have hu : (fun v : closedCellsMeeting T U => u v) = w := by
      funext v
      simp [u, v.2]
    refine ⟨u, (solvesDiscretePDE_iff hfin).2 ?_⟩
    rwa [hu]
  · have heq := ((solvesDiscretePDE_iff hfin).1 h).unique hG hB'
      ((solvesDiscretePDE_iff hfin).1 h')
    exact congrFun heq ⟨x, hx⟩

end ParameterizedWalk
