import ParameterizedWalk.Walk.HoldingTimes
import ReflectedWalk.Theorem16Closed

/-!
# Existence and uniqueness in law of the reflected walk for a rate with `∑ π/w < ∞`

Blueprint Proposition 2.17(2), final clause: on a connected conductance graph, a rate function `w > 0` with
`∑_x π(x)/w(x) < ∞` defines a continuous-time random walk reflected off of `∞` (properties (i)–(vi) of [GS25,
Theorem 1.6]), unique in law. Finite and infinite graphs are treated together: the Gwynne–Sung engine needs only
`Countable V`, `Nontrivial V` and connectedness (request Q28); `Infinite V` occurs only in the wrappers
`Existence.existence_half` and `Theorem16Statement`, which are not used here.
-/

universe u

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace ParameterizedWalk

open ReflectedWalk ReflectedWalk.IndexSet

section EnergyMinimizer

variable {V : Type u} (G : ConductanceGraph V) (hG : G.toSimpleGraph.Connected)

/-- The energy-minimiser bundle of a connected graph (Contract A of `ReflectedWalk.Theorem16Statement`). -/
noncomputable def energyMinimizerOf : G.EnergyMinimizer where
  toFun := G.energyMin hG
  eqOn := fun hA φ => G.energyMin_eqOn hG hA φ
  hasFiniteEnergy := fun hA φ => G.energyMin_hasFiniteEnergy hG hA φ
  le_energy := fun hA φ _ hf hfA => G.energyMin_le_energy hG hA φ hf hfA

variable {G}

/-- Every energy-minimiser bundle agrees with `energyMin` on non-empty sets. -/
theorem energyMinimizer_toFun_eq (hmin : G.EnergyMinimizer) {A : Finset V} (hA : A.Nonempty)
    (φ : V → ℝ) : hmin.toFun A φ = G.energyMin hG A φ :=
  G.energyMin_unique hG hA φ (hmin.hasFiniteEnergy hA φ) (hmin.eqOn hA φ)
    fun _ hg hgA => hmin.le_energy hA φ hg hgA

include hG in
/-- `IsReflectedWalk` does not depend on the energy-minimiser bundle. -/
theorem isReflectedWalk_congr_hmin {w : V → ℝ} {hmin : G.EnergyMinimizer}
    (hmin' : G.EnergyMinimizer) {𝓧 : ProcessFamily V} (h : IsReflectedWalk G w hmin 𝓧) :
    IsReflectedWalk G w hmin' 𝓧 := by
  intro z
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩ := h z
  refine ⟨h0, h1, h2, h3, h4, h5, h6, fun A hA => ⟨(h7 A hA).1, fun φ => ⟨((h7 A hA).2 φ).1, ?_⟩⟩⟩
  have e : hmin'.toFun A φ = hmin.toFun A φ := by
    rw [energyMinimizer_toFun_eq hG hmin' hA, energyMinimizer_toFun_eq hG hmin hA]
  show hmin'.toFun A φ z = _
  rw [e]
  exact ((h7 A hA).2 φ).2

end EnergyMinimizer

section Constructed

variable {V : Type u} [MeasurableSpace V] [Countable V] [MeasurableSingletonClass V] [Nontrivial V]
  {G : ConductanceGraph V} (E : G.Exhaustion) (hG : G.toSimpleGraph.Connected) {w : V → ℝ}

/-- The hypothesis `hsum` of `Existence.isReflectedWalk` and `Existence.markovProperty`, for a rate with
`∑ π/w < ∞` (blueprint Proposition 2.17(2); request Q28). -/
theorem sampleLaw_ae_holdingTimesSummable (hw : ∀ x, 0 < w x)
    (hsum : Summable fun x => G.pi x / w x) (z : V) :
    ∀ᵐ ω ∂Existence.sampleLaw E hG z,
      HoldingTimesSummable (E.levelSets (E.nz z)) ω.1 w ω.2 :=
  ae_holdingTimesSummable_of_summable hG E w hw hsum (E.nz z) (E.mem_Gsub_nz z)

/-- The process (3.26) of [GS25] built from an exhaustion is a reflected walk with rate `w`. -/
theorem isReflectedWalk_processFamily (hmin : G.EnergyMinimizer) (hw : ∀ x, 0 < w x)
    (hsum : Summable fun x => G.pi x / w x) :
    IsReflectedWalk G w hmin (Existence.processFamily E hG w) :=
  have hs := sampleLaw_ae_holdingTimesSummable E hG hw hsum
  Existence.isReflectedWalk E hG w hw hmin hs (Existence.markovProperty E hG w hw hs)

end Constructed

section Main

variable {V : Type u} [Countable V] [Nontrivial V] {G : ConductanceGraph V}
  (hG : G.toSimpleGraph.Connected) {w : V → ℝ}

include hG

/-- **Existence** (blueprint Proposition 2.17(2)): on a connected countable graph with at least two vertices
(finite or infinite), a rate `w > 0` with `∑ π/w < ∞` has a reflected walk. -/
theorem exists_isReflectedWalk_of_summable (hmin : G.EnergyMinimizer) (hw : ∀ x, 0 < w x)
    (hsum : Summable fun x => G.pi x / w x) :
    ∃ 𝓧 : ProcessFamily V, IsReflectedWalk G w hmin 𝓧 := by
  let _ : MeasurableSpace V := ⊤
  have _ : MeasurableSingletonClass V := ⟨fun _ => trivial⟩
  obtain ⟨E⟩ := Existence.exists_exhaustion hG
  exact ⟨_, isReflectedWalk_processFamily E hG hmin hw hsum⟩

/-- **Uniqueness in law** (blueprint Proposition 2.17(2), [GS25, Theorem 1.6]), for every rate `w > 0`: any two
reflected walks have identically distributed trajectories from every starting point. No summability of `π/w` and
no `Infinite V` is needed; the two walks may carry different energy-minimiser bundles. -/
theorem identDistrib_of_isReflectedWalk {hmin hmin' : G.EnergyMinimizer} (hw : ∀ x, 0 < w x)
    {𝓧 𝓧' : ProcessFamily V} (h : IsReflectedWalk G w hmin 𝓧) (h' : IsReflectedWalk G w hmin' 𝓧')
    (z : V) :
    IdentDistrib 𝓧'.trajectory 𝓧.trajectory (𝓧'.P z) (𝓧.P z) := by
  let _ : MeasurableSpace V := ⊤
  have _ : MeasurableSingletonClass V := ⟨fun _ => trivial⟩
  obtain ⟨E⟩ := Existence.exists_exhaustion hG
  have hdiv : Theorem16.HoldingTimesDiverge G hmin E := fun w hw 𝓨 h𝓨 x n =>
    Theorem16.ae_tsum_stepHolding_eq_top h𝓨 hG hw (fun v => (h𝓨 v).2.2.2.1) E x n
  obtain ⟨q, hq⟩ := Theorem16.step1 hmin hG E hdiv w hw
  exact Theorem16.uniqueness_half h
    (fun 𝓨 h𝓨 => Theorem16.approximatedBy_of_approximated (hq 𝓨 h𝓨)) z 𝓧'
    (isReflectedWalk_congr_hmin hG hmin h')

end Main

end ParameterizedWalk
