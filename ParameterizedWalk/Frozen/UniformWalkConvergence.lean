import ParameterizedWalk.Frozen.GraphLocallyFinite
import ParameterizedWalk.Frozen.ClosedCellsMeeting
import ParameterizedWalk.Frozen.TargetPath
import ParameterizedWalk.Frozen.TargetLaw
import ParameterizedWalk.Frozen.IsInterpolatedWalkVersion
import ParameterizedWalk.Frozen.WalkPath
import ParameterizedWalk.Frozen.WalkLaw
import ParameterizedWalk.Frozen.PathSpaceProkhorovDist

/-!
# Frozen definition: `UniformWalkConvergence`

Anchor of the statement surface of the parameterized-walk formalization (manifest
`ParameterizedWalk/Frozen/frozen-anchors.json`; rulings `planning/RULINGS.md`).
Source: `source/parameterized-walk.pdf`, (1.16), (1.17): PDF p. 5, txt l. 226, 235; blueprint W1 Setup 1.4(f)–(h), Thms 1.8, 1.9, W4 Thm 7.D(b),(c);
ruling W16 ("every version" form with an existence clause).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory Filter
open scoped ENNReal NNReal Topology

open BouRabeeGwynne ReflectedWalk

namespace ParameterizedWalk

/-- The conclusion (1.16)/(1.17) in "every version" form: the target paths are measurable; eventually a
continuous version of the interpolated walk from `z^n` exists; and eventually, uniformly in `z ∈ U`, EVERY
such version has a stopped law within `η` of `μ^z` in `d^Pr`. -/
def UniformWalkConvergence {d : ℕ} (G : ℕ → OrthogonalTiling d) (hfin : ∀ n, GraphLocallyFinite (G n))
    (μ : Measure (Euc d)) (U D : Set (Euc d)) (A : BrownianPath d → ℝ≥0 → ℝ≥0)
    (s : (n : ℕ) → Euc d → closedCellsMeeting (G n) U) : Prop :=
  (∀ z ∈ U, AEMeasurable (targetPath U D A z) (euclideanWienerLaw d)) ∧
  (∀ᶠ n in atTop, ∀ z ∈ U, ∃ (𝓧 : ProcessFamily (closedCellsMeeting (G n) U))
      (Y : 𝓧.Ω → C(ℝ≥0, Euc d)), IsInterpolatedWalkVersion (G n) (hfin n) U μ (s n z) 𝓧 Y) ∧
  ∀ η : ℝ, 0 < η → ∀ᶠ n in atTop, ∀ z ∈ U,
    ∀ (𝓧 : ProcessFamily (closedCellsMeeting (G n) U)) (Y : 𝓧.Ω → C(ℝ≥0, Euc d)),
      IsInterpolatedWalkVersion (G n) (hfin n) U μ (s n z) 𝓧 Y →
      AEMeasurable (walkPath U 𝓧 Y) (𝓧.P (s n z)) ∧
      PathSpace.prokhorovDist (walkLaw U (s n z) 𝓧 Y) (targetLaw U D A z) ≤ ENNReal.ofReal η

end ParameterizedWalk
