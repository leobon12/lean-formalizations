import ParameterizedWalk.Frozen.IsTilingSequenceFor
import ParameterizedWalk.Frozen.ShapeCondition
import ParameterizedWalk.Frozen.VolumeCondition
import ParameterizedWalk.Frozen.SolvesDiscretePDE
import ParameterizedWalk.Frozen.IsDiscreteEnergyMinimizer
import ParameterizedWalk.Frozen.ClosedCellsMeeting

/-!
# Changing the `domain` field of a tiling sequence

`IsTilingSequenceFor G D` pins the `domain` field of BRG's tilings to `D \ X_n`. The walk theorems apply the `L^∞`
theorems with a smaller pair: blueprint W4, input (L), takes `(U, D) = (B', D')` for the same tilings (rulings W22,
PW-DEP R-DEP-5: the `L^∞` input of the walk theorems is `Theorem113Statement`, `Theorem114Statement`). This file shows
that this is harmless: for `D' ⊆ D` the tilings with `domain := D' \ X_n` form a tiling sequence for `D'`, and every
notion of the statements only depends on `V`, `pos` and `cell`, so it agrees definitionally with the one of `G n`.
-/

open MeasureTheory Set
open scoped ENNReal

namespace ParameterizedWalk

open BouRabeeGwynne

variable {d : ℕ}

/-- The same tiling, with a smaller `domain` field. -/
def restrictDomain (T : OrthogonalTiling d) (D' : Set (Euc d)) (h : D' ⊆ T.domain) : OrthogonalTiling d :=
  { T with
    domain := D'
    cells_cover_domain := h.trans T.cells_cover_domain
    locallyFinite := fun K hK hKD => T.locallyFinite K hK (hKD.trans h)
    orthogonal := T.orthogonal }

variable {G : ℕ → OrthogonalTiling d} {D D' : Set (Euc d)}

/-- The tilings of a tiling sequence for `D`, as a tiling sequence for `D' ⊆ D`. -/
def restrictDomainSeq (hG : IsTilingSequenceFor G D) (hD' : D' ⊆ D) (n : ℕ) : OrthogonalTiling d :=
  restrictDomain (G n) (D' \ singularSet (G n)) (by
    rw [hG.domain_eq n]
    exact sdiff_subset_sdiff_left hD')

/-- `IsTilingSequenceFor` passes to smaller sets (with the `domain` field changed). -/
theorem IsTilingSequenceFor.restrictDomainSeq (hG : IsTilingSequenceFor G D) (hD' : D' ⊆ D) :
    IsTilingSequenceFor (ParameterizedWalk.restrictDomainSeq hG hD') D' where
  locallyFinite n := hG.locallyFinite n
  domain_eq _ := rfl
  covers n := ⟨fun _ hx => (hG.covers n).1 ⟨hD' hx.1, hx.2⟩, (hG.covers n).2⟩
  bounded n := hG.bounded n
  mesh := hG.mesh

/-- The hypotheses and conclusions of the frozen statements do not see the change of the `domain` field. -/
theorem restrictDomainSeq_transfer (hG : IsTilingSequenceFor G D) (hD' : D' ⊆ D) :
    (ShapeCondition (restrictDomainSeq hG hD') ↔ ShapeCondition G) ∧
    (VolumeCondition (restrictDomainSeq hG hD') ↔ VolumeCondition G) ∧
    (∀ n, Finite (restrictDomainSeq hG hD' n).V ↔ Finite (G n).V) ∧
    (∀ n (U : Set (Euc d)), closedCellsMeeting (restrictDomainSeq hG hD' n) U = closedCellsMeeting (G n) U) ∧
    (∀ n (U : Set (Euc d)) (μ ν₁ ν₂ : Measure (Euc d)) (uC : Euc d → ℝ) (u : (G n).V → ℝ),
      SolvesDiscretePDE (restrictDomainSeq hG hD' n) U μ ν₁ ν₂ uC u ↔ SolvesDiscretePDE (G n) U μ ν₁ ν₂ uC u) ∧
    (∀ n (U : Set (Euc d)) (μ : Measure (Euc d)) (uC : Euc d → ℝ) (u : (G n).V → ℝ),
      IsDiscreteEnergyMinimizer (restrictDomainSeq hG hD' n) U μ uC u ↔
        IsDiscreteEnergyMinimizer (G n) U μ uC u) :=
  ⟨Iff.rfl, Iff.rfl, fun _ => Iff.rfl, fun _ _ => rfl, fun _ _ _ _ _ _ _ => Iff.rfl,
    fun _ _ _ _ _ => Iff.rfl⟩

end ParameterizedWalk
