import ReflectedWalk.Existence
import ReflectedWalk.RateFunction
import ReflectedWalk.RightContinuityAtInfty
import ReflectedWalk.StrongMarkov

/-!
# Lemma 3.10 for the constructed process family (Gwynne–Sung, Section 3.4)

`RightContinuityAtInfty.lean` proves, deterministically in the sample, that the process
(3.26) is right continuous at `∞`; `Existence.lean` specialises it to the process family
`Existence.processFamily` under `P_z = sampleLaw E hG z` (`Existence.rightContinuousAtInfty`,
the corresponding conjunct of `Existence.isReflectedWalk`) and discharges the remaining a.s.
input (the first clause of (3.16)) by **Lemma 3.5** (`RateFunction.lean`)
(`Existence.rightContinuousAtInfty_of_rateFunction`).  This file concludes **Lemma 3.10 for the
constructed family** with no hypothesis beyond `IsReflectedWalk` and the rate-function bound.
-/

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal

universe u

namespace ReflectedWalk

open IndexSet

variable {V : Type u}

/-! ### The process family of `Existence.lean` -/

section family

variable [MeasurableSpace V] [Countable V] [MeasurableSingletonClass V] [Nontrivial V]
  {G : ConductanceGraph V} (E : G.Exhaustion) (hG : G.toSimpleGraph.Connected) (w : V → ℝ)

open Existence

/-- **Lemma 3.10 for the constructed process family**, with no hypothesis beyond
`IsReflectedWalk` and the rate-function bound `w ≥ w*` off a finite set: for every `z`, every
stopping time `τ` for the natural filtration, every `x ∈ VG`, every `F ∈ 𝓕_τ` and every
measurable set `B` of trajectories,

`P_z (F ∩ {τ < ∞, X_τ = x} ∩ {X_{·+τ} ∈ B}) = P_z (F ∩ {τ < ∞, X_τ = x}) · P_x (B)`. -/
theorem Existence.strongMarkov (hmin : G.EnergyMinimizer)
    (h : IsReflectedWalk G w hmin (processFamily E hG w)) (hw : ∀ x, 0 < w x)
    (hfin : {x | w x < E.rateFunction hG x}.Finite) (z : V)
    {τ : Sample V → WithTop ℝ≥0}
    (hτ : IsStoppingTime (processFamily E hG w).naturalFiltration τ) (x : V)
    {F : Set (Sample V)} (hF : MeasurableSet[hτ.measurableSpace] F)
    {B : Set (Trajectory V)} (hB : MeasurableSet B) :
    sampleLaw E hG z (F ∩ Theorem16.stopEvent (process E w) τ x ∩
        Theorem16.futureAt (process E w) τ ⁻¹' B) =
      sampleLaw E hG z (F ∩ Theorem16.stopEvent (process E w) τ x) *
        (processFamily E hG w).law x B :=
  Theorem16.strongMarkov h z (Existence.rightContinuousAtInfty_of_rateFunction E hG w hw hfin z)
    hτ x hF hB

end family

end ReflectedWalk
