import ParameterizedWalk.Coupling.ChainConvergence
import ParameterizedWalk.Frozen.BoundaryCellsMeeting
import ParameterizedWalk.Frozen.IsParamWalk
import ParameterizedWalk.Path.TilingCrossings

/-!
# The chains of the parameterized walks

Blueprint W4 §7: the data `WalkChainData` for the parameterized walks on the reference graphs of an outer set `U₀`, with `inV n γ = V_n[B_ρ(γ)]` and `bd n γ = ∂V_n[B_ρ(γ)]`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Filter Topology Set Metric
open scoped ENNReal NNReal

open BouRabeeGwynne ReflectedWalk

namespace ParameterizedWalk

variable {d : ℕ}

/-- The chain data of a sequence of parameterized walks. -/
noncomputable def tilingChainData (G : ℕ → OrthogonalTiling d) (hfin : ∀ n, GraphLocallyFinite (G n)) (U₀ : Set (Euc d)) (μ : Measure (Euc d))
    (hcount : ∀ n, Countable (closedCellsMeeting (G n) U₀))
    (𝓧 : ∀ n, ProcessFamily (closedCellsMeeting (G n) U₀)) (hw : ∀ n, IsParamWalk (G n) (hfin n) U₀ μ (𝓧 n))
    (base : ∀ n, closedCellsMeeting (G n) U₀) (δ : ℕ → ℝ≥0) (hδ : ∀ n, 0 < δ n) (ρ : ℝ) : WalkChainData d where
  V n := closedCellsMeeting (G n) U₀
  countable := hcount
  G n := refGraph (G n) (hfin n) U₀
  w n := refRate (G n) (hfin n) U₀ μ
  hmin n := (hw n).choose
  𝓧 := 𝓧
  reflected n := (hw n).choose_spec
  pos n v := (G n).pos v
  pos_injective n := fun _ _ h => Subtype.ext ((G n).pos_injective h)
  base := base
  δ := δ
  δ_pos := hδ
  inV n γ := {v | (v : (G n).V) ∈ cellsMeeting (G n) (ball γ ρ)}
  bd n γ := {v | (v : (G n).V) ∈ boundaryCellsMeeting (G n) (ball γ ρ)}

/-- A vertex in a ball belongs to the cells meeting the ball. -/
lemma mem_inV_tilingChainData (G : ℕ → OrthogonalTiling d) (hfin : ∀ n, GraphLocallyFinite (G n)) (U₀ : Set (Euc d)) (μ : Measure (Euc d))
    (hcount : ∀ n, Countable (closedCellsMeeting (G n) U₀))
    (𝓧 : ∀ n, ProcessFamily (closedCellsMeeting (G n) U₀)) (hw : ∀ n, IsParamWalk (G n) (hfin n) U₀ μ (𝓧 n))
    (base : ∀ n, closedCellsMeeting (G n) U₀) (δ : ℕ → ℝ≥0) (hδ : ∀ n, 0 < δ n) (ρ : ℝ) (n : ℕ) (γ : Euc d)
    (v : closedCellsMeeting (G n) U₀) (hv : (G n).pos v ∈ ball γ ρ) :
    v ∈ (tilingChainData G hfin U₀ μ hcount 𝓧 hw base δ hδ ρ).inV n γ :=
  ⟨(G n).pos v, interior_subset ((G n).pos_mem_interior v), hv⟩

end ParameterizedWalk
