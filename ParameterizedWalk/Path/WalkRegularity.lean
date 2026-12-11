import ParameterizedWalk.Path.InterpolationMeasurable
import ParameterizedWalk.Frozen.IsParamWalk
import ReflectedWalk.UniquenessSkeleton

/-!
# Almost sure regularity of the trajectories of a reflected walk: the parts read off (i), (ii) (PW-WP4A)

The path layer needs, almost surely, a regular trajectory (`IsRegularTrajectory`: right regular, complete
holding intervals, dense vertex times). Two of the three clauses follow at once from the properties of
`ReflectedWalk.IsReflectedWalk` (Gwynne–Sung Theorem 1.6):

* right regularity is property (ii) together with its `∞`-side (`Theorem16.RightContinuous`,
  `Theorem16.RightContinuousAtInfty`): `ae_rightRegular_of_isReflectedWalk`;
* density of the vertex times follows from property (i) at the (countably many) dyadic times:
  `ae_dense_of_isReflectedWalk`.

The third clause (complete holding intervals: every sojourn ends with a jump to a vertex, then
`hasCompleteHoldingIntervals_of_forall_exit`) needs the first-step property (iii) and the Markov property
(iv); it is left to packet WP4b.
-/

open MeasureTheory Set Filter Topology
open scoped NNReal

namespace ParameterizedWalk

open ReflectedWalk

universe u

variable {V : Type u}

/-- A trajectory that is at a vertex at every dyadic time has dense vertex times. -/
theorem dense_of_forall_dyadic {x : ℝ≥0 → Option V} (h : ∀ n k, ∃ v, x (dyadic n k) = some v) :
    Dense {t | ∃ v, x t = some v} := by
  refine dense_of_exists_between fun a b hab => ?_
  obtain ⟨n, k, hk1, hk2⟩ : ∃ n k, a < dyadic n k ∧ dyadic n k < b :=
    let ⟨n, hn⟩ := (eventually_exists_dyadic_mem hab).exists
    ⟨n, hn⟩
  exact ⟨dyadic n k, h n k, hk1, hk2⟩

section Properties

variable {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} {X : ℝ≥0 → Ω → Option V}

omit [MeasurableSpace Ω] in
/-- `RightRegular` along one sample is RW's pointwise `Theorem16.RightRegularAt` (so RW's hitting-time
lemmas at regular outcomes, e.g. `Theorem16.hittingAfter_le_iff_of_rightRegular`, apply). -/
theorem rightRegular_iff_rightRegularAt {ω : Ω} :
    RightRegular (fun t => X t ω) ↔ Theorem16.RightRegularAt X ω :=
  Iff.rfl

/-- Right regularity from property (ii) and its `∞`-side. -/
theorem ae_rightRegular_of_rightContinuous (h₁ : Theorem16.RightContinuous P X)
    (h₂ : Theorem16.RightContinuousAtInfty P X) : ∀ᵐ ω ∂P, RightRegular (fun t => X t ω) := by
  filter_upwards [h₁, h₂] with ω hω₁ hω₂
  exact ⟨hω₁, hω₂⟩

/-- Dense vertex times from property (i) at the dyadic times. -/
theorem ae_dense_of_almostEverywhereDefined (h : Theorem16.AlmostEverywhereDefined P X) :
    ∀ᵐ ω ∂P, Dense {t | ∃ v, X t ω = some v} := by
  have hall : ∀ᵐ ω ∂P, ∀ n k, ∃ v, X (dyadic n k) ω = some v := by
    rw [ae_all_iff]
    intro n
    rw [ae_all_iff]
    intro k
    filter_upwards [h (dyadic n k)] with ω hω using hω.1
  filter_upwards [hall] with ω hω
  exact dense_of_forall_dyadic hω

end Properties

section Walks

variable {G : ConductanceGraph V} {w : V → ℝ} {hmin : G.EnergyMinimizer} {𝓧 : ProcessFamily V}

/-- Almost surely the trajectory of a reflected walk is right regular. -/
theorem ae_rightRegular_of_isReflectedWalk (h : IsReflectedWalk G w hmin 𝓧) (z : V) :
    ∀ᵐ ω ∂𝓧.P z, RightRegular (𝓧.trajectory ω) :=
  ae_rightRegular_of_rightContinuous (h z).2.2.1 (h z).2.2.2.1

/-- Almost surely the vertex times of a reflected walk are dense. -/
theorem ae_dense_of_isReflectedWalk (h : IsReflectedWalk G w hmin 𝓧) (z : V) :
    ∀ᵐ ω ∂𝓧.P z, Dense {t | ∃ v, 𝓧.trajectory ω t = some v} :=
  ae_dense_of_almostEverywhereDefined (h z).2.1

/-- A reflected walk has almost surely regular trajectories as soon as almost surely every vertex time
lies in a complete holding interval. -/
theorem ae_isRegularTrajectory_of_isReflectedWalk (h : IsReflectedWalk G w hmin 𝓧) (z : V)
    (hhold : ∀ᵐ ω ∂𝓧.P z, HasCompleteHoldingIntervals (𝓧.trajectory ω)) :
    ∀ᵐ ω ∂𝓧.P z, IsRegularTrajectory (𝓧.trajectory ω) := by
  filter_upwards [ae_rightRegular_of_isReflectedWalk h z, hhold, ae_dense_of_isReflectedWalk h z]
    with ω h₁ h₂ h₃
  exact ⟨h₁, h₂, h₃⟩

end Walks

section ParamWalk

variable {d : ℕ} {T : BouRabeeGwynne.OrthogonalTiling d} {hfin : GraphLocallyFinite T}
  {U : Set (BouRabeeGwynne.Euc d)} {μ : Measure (BouRabeeGwynne.Euc d)}
  {𝓧 : ProcessFamily (closedCellsMeeting T U)}

theorem IsParamWalk.ae_rightRegular (h : IsParamWalk T hfin U μ 𝓧) (z : closedCellsMeeting T U) :
    ∀ᵐ ω ∂𝓧.P z, RightRegular (𝓧.trajectory ω) :=
  let ⟨_, h'⟩ := h
  ae_rightRegular_of_isReflectedWalk h' z

theorem IsParamWalk.ae_dense (h : IsParamWalk T hfin U μ 𝓧) (z : closedCellsMeeting T U) :
    ∀ᵐ ω ∂𝓧.P z, Dense {t | ∃ v, 𝓧.trajectory ω t = some v} :=
  let ⟨_, h'⟩ := h
  ae_dense_of_isReflectedWalk h' z

end ParamWalk

end ParameterizedWalk
