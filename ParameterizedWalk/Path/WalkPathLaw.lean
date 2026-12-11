import ParameterizedWalk.Path.ExitTime
import ParameterizedWalk.Frozen.WalkLaw
import ParameterizedWalk.Frozen.IsInterpolatedWalkVersion

/-!
# Measurability and law transfer of the stopped walk path `walkPath` (PW-WP4A)

The anchors `walkPath U 𝓧 Y` (`t ↦ Y_{t ∧ τ^n_U}`) and `walkLaw U v₀ 𝓧 Y` (its law `μ^{n,z}` under the walk
started at `v₀ = z^n`) of the "every version" form of (1.16)/(1.17) (ruling W16). From the path layer:

* `aemeasurable_walkPath`: `walkPath U 𝓧 Y` is a.e. measurable as soon as almost surely the trajectory is
  regular (`IsRegularTrajectory`) and `Y ω` interpolates it (for `U` open and a countable vertex set);
  `IsInterpolatedWalkVersion.aemeasurable_walkPath` is the form for a version;
* `walkLaw_eq_of_law_eq`: **law transfer between versions and walk families**: two walk families with the
  same trajectory law from `v₀` (e.g. by uniqueness in law of the reflected walk), each with a continuous
  version on almost surely regular trajectories, have the same `walkLaw`;
* `walkLaw_eq_of_interpolatesOn`: two versions of one family have the same `walkLaw`.

The almost sure regularity of the trajectories of a reflected walk (right regularity, complete holding
intervals, dense vertex times) is an input here (packet WP4b: from `ReflectedWalk.IsReflectedWalk`).
-/

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal

namespace ParameterizedWalk

open BouRabeeGwynne ReflectedWalk

variable {d : ℕ} {T : OrthogonalTiling d} {U : Set (Euc d)}

/-- **The stopped walk path is a.e. measurable** for every continuous version on almost surely regular
trajectories. -/
theorem aemeasurable_walkPath (hU : IsOpen U) [Countable (closedCellsMeeting T U)]
    {𝓧 : ProcessFamily (closedCellsMeeting T U)} {Y : 𝓧.Ω → C(ℝ≥0, Euc d)} {P : Measure 𝓧.Ω}
    (hin : ∀ᵐ ω ∂P, IsRegularTrajectory (𝓧.trajectory ω) ∧
      InterpolatesOn (fun v : closedCellsMeeting T U => T.pos v) (𝓧.trajectory ω) (Y ω)) :
    AEMeasurable (walkPath U 𝓧 Y) P :=
  aemeasurable_stoppedVersion (X := 𝓧.X) hU 𝓧.measurable_X hin

/-- The measurability clause of the "every version" form, for a version with almost surely regular
trajectories. -/
theorem IsInterpolatedWalkVersion.aemeasurable_walkPath (hU : IsOpen U)
    [Countable (closedCellsMeeting T U)] {hfin : GraphLocallyFinite T} {μ : Measure (Euc d)}
    {v₀ : closedCellsMeeting T U} {𝓧 : ProcessFamily (closedCellsMeeting T U)}
    {Y : 𝓧.Ω → C(ℝ≥0, Euc d)} (hv : IsInterpolatedWalkVersion T hfin U μ v₀ 𝓧 Y)
    (hreg : ∀ᵐ ω ∂𝓧.P v₀, IsRegularTrajectory (𝓧.trajectory ω)) :
    AEMeasurable (walkPath U 𝓧 Y) (𝓧.P v₀) :=
  ParameterizedWalk.aemeasurable_walkPath hU (hreg.and hv.interpolates)

/-- **Law transfer between walk families and versions** (ruling W16): equal trajectory laws from `v₀`
and continuous versions on almost surely regular trajectories give equal laws `μ^{n,z}`. -/
theorem walkLaw_eq_of_law_eq (hU : IsOpen U) [Countable (closedCellsMeeting T U)]
    {v₀ : closedCellsMeeting T U} {𝓧 𝓧' : ProcessFamily (closedCellsMeeting T U)}
    {Y : 𝓧.Ω → C(ℝ≥0, Euc d)} {Y' : 𝓧'.Ω → C(ℝ≥0, Euc d)} (hlaw : 𝓧.law v₀ = 𝓧'.law v₀)
    (hin : ∀ᵐ ω ∂𝓧.P v₀, IsRegularTrajectory (𝓧.trajectory ω) ∧
      InterpolatesOn (fun v : closedCellsMeeting T U => T.pos v) (𝓧.trajectory ω) (Y ω))
    (hin' : ∀ᵐ ω ∂𝓧'.P v₀, IsRegularTrajectory (𝓧'.trajectory ω) ∧
      InterpolatesOn (fun v : closedCellsMeeting T U => T.pos v) (𝓧'.trajectory ω) (Y' ω)) :
    walkLaw U v₀ 𝓧 Y = walkLaw U v₀ 𝓧' Y' :=
  map_stoppedVersion_eq (X := 𝓧.X) (X' := 𝓧'.X) hU 𝓧.measurable_X 𝓧'.measurable_X hlaw hin hin'

/-- Two continuous versions of one walk family have the same law `μ^{n,z}`. -/
theorem walkLaw_eq_of_interpolatesOn (hU : IsOpen U) [Countable (closedCellsMeeting T U)]
    {v₀ : closedCellsMeeting T U} {𝓧 : ProcessFamily (closedCellsMeeting T U)}
    {Y Y' : 𝓧.Ω → C(ℝ≥0, Euc d)}
    (hin : ∀ᵐ ω ∂𝓧.P v₀, IsRegularTrajectory (𝓧.trajectory ω) ∧
      InterpolatesOn (fun v : closedCellsMeeting T U => T.pos v) (𝓧.trajectory ω) (Y ω))
    (hin' : ∀ᵐ ω ∂𝓧.P v₀,
      InterpolatesOn (fun v : closedCellsMeeting T U => T.pos v) (𝓧.trajectory ω) (Y' ω)) :
    walkLaw U v₀ 𝓧 Y = walkLaw U v₀ 𝓧 Y' :=
  walkLaw_eq_of_law_eq hU rfl hin (by filter_upwards [hin, hin'] with ω h h' using ⟨h.1, h'⟩)

end ParameterizedWalk
