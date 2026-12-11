import ParameterizedWalk.Frozen.IsInterpolatedWalkVersion
import ParameterizedWalk.Frozen.WalkPath
import ParameterizedWalk.Frozen.InterpolatedExitTime
import ParameterizedWalk.Frozen.InterpolatedPosition
import ParameterizedWalk.Frozen.PathSpaceInstBorelSpace
import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.Topology.Bases

/-!
# The statement of Paper Lemma 2.22 used by the assembly

Blueprint W1 Lemma 2.22, W4 Theorem 7.D(c). This module imports only the frozen surface, so that the statement can be used next to `Joint/`, `Coupling/`, and proved in `ReferenceProof.lean` from the modules `Walk/Local*.lean` of PW-WP3C.

* `includeCells`: `\overline{V[U]} ⊆ \overline{V[U']}`;
* `stoppedVersion`: `t ↦ Y_{t ∧ τ^n_U}` for a walk on any graph;
* `denseSample`: what Theorem 1.10 reads from the walk before the exit: `τ^n_U`, the interpolated positions at the times of a dense sequence before `τ^n_U`, and the start;
* `Lemma222Input`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory Set
open scoped ENNReal NNReal

open BouRabeeGwynne ReflectedWalk

namespace ParameterizedWalk

variable {d : ℕ}

/-- `V̄[U] ⊆ V̄[U']` for `U ⊆ U'`. -/
lemma closedCellsMeeting_mono (T : OrthogonalTiling d) {U U' : Set (Euc d)} (h : U ⊆ U') :
    closedCellsMeeting T U ⊆ closedCellsMeeting T U' := by
  classical
  rintro v (hv | ⟨-, w, hw, hadj⟩)
  · exact Or.inl (hv.mono (inter_subset_inter_right _ h))
  · by_cases hv' : v ∈ cellsMeeting T U'
    · exact Or.inl hv'
    · exact Or.inr ⟨hv', w, hw.mono (inter_subset_inter_right _ h), hadj⟩

/-- The inclusion of the vertices of the reference graph of `U` into those of `U'`. -/
def includeCells (T : OrthogonalTiling d) {U U' : Set (Euc d)} (h : U ⊆ U') (v : closedCellsMeeting T U) :
    closedCellsMeeting T U' := ⟨v.1, closedCellsMeeting_mono T h v.2⟩

/-- The stopped continuous path `t ↦ Y_{t ∧ τ^n_U}` of a continuous version of the interpolated walk (`walkPath` for any set `U` inside the region of the graph). -/
noncomputable def stoppedVersion {V : Type*} (pos : V → Euc d) (U : Set (Euc d)) (x : ℝ≥0 → Option V) (y : C(ℝ≥0, Euc d)) : PathSpace d :=
  ⟨stopAt y (interpolatedExitTime pos U x)⟩

open Classical in
/-- What is read from the stopped walk: `τ^n_U`; the interpolated positions at the times of a dense sequence before `τ^n_U` (`0` after it); and the interpolated position at time `0`. -/
noncomputable def denseSample {V : Type*} (pos : V → Euc d) (U : Set (Euc d)) (x : ℝ≥0 → Option V) : ℝ≥0∞ × (ℕ → Euc d) × Euc d :=
  (interpolatedExitTime pos U x,
    fun i => if ((TopologicalSpace.denseSeq ℝ≥0 i : ℝ≥0) : ℝ≥0∞) < interpolatedExitTime pos U x then
      interpolatedPosition pos x (TopologicalSpace.denseSeq ℝ≥0 i) else 0,
    interpolatedPosition pos x 0)

/-- **Paper Lemma 2.22** (locality of the walk up to the exit), for the reference graphs of `U ⊆ U'`: from a start in `V̄[U]`, the stopped walk has the same law on the two graphs, in the two forms used by Theorem 7.D(c): the law of
`denseSample`, without a continuous version, and the law of the stopped continuous versions. -/
def Lemma222Input : Prop :=
  ∀ (d : ℕ) (T : OrthogonalTiling d) (hfin : GraphLocallyFinite T) (U U' : Set (Euc d)) (μ : Measure (Euc d)) (hUU' : U ⊆ U'),
    IsOpen U → (refGraph T hfin U).toSimpleGraph.Connected → (refGraph T hfin U').toSimpleGraph.Connected →
    (Summable fun v : closedCellsMeeting T U => cellMass T μ v) → (Summable fun v : closedCellsMeeting T U' => cellMass T μ v) →
    ∀ (𝓧 : ProcessFamily (closedCellsMeeting T U)) (𝓧' : ProcessFamily (closedCellsMeeting T U')),
      IsParamWalk T hfin U μ 𝓧 → IsParamWalk T hfin U' μ 𝓧' →
    ∀ v₀ : closedCellsMeeting T U,
      AEMeasurable (fun ω => denseSample (fun v : closedCellsMeeting T U => T.pos v) U (𝓧.trajectory ω)) (𝓧.P v₀) ∧
      AEMeasurable (fun ω => denseSample (fun v : closedCellsMeeting T U' => T.pos v) U (𝓧'.trajectory ω))
        (𝓧'.P (includeCells T hUU' v₀)) ∧
      (𝓧.P v₀).map (fun ω => denseSample (fun v : closedCellsMeeting T U => T.pos v) U (𝓧.trajectory ω)) =
        (𝓧'.P (includeCells T hUU' v₀)).map
          (fun ω => denseSample (fun v : closedCellsMeeting T U' => T.pos v) U (𝓧'.trajectory ω)) ∧
      ∀ (Y : 𝓧.Ω → C(ℝ≥0, Euc d)) (Y' : 𝓧'.Ω → C(ℝ≥0, Euc d)),
        IsInterpolatedWalkVersion T hfin U μ v₀ 𝓧 Y → IsInterpolatedWalkVersion T hfin U' μ (includeCells T hUU' v₀) 𝓧' Y' →
        (𝓧.P v₀).map (walkPath U 𝓧 Y) =
          (𝓧'.P (includeCells T hUU' v₀)).map
            (fun ω => stoppedVersion (fun v : closedCellsMeeting T U' => T.pos v) U (𝓧'.trajectory ω) (Y' ω))

end ParameterizedWalk
