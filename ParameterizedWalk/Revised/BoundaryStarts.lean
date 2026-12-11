import ParameterizedWalk.Coupling.BoundaryOscillation
import ParameterizedWalk.Coupling.TimeChange
import ParameterizedWalk.Walk.LiteralCoupling
import ParameterizedWalk.Path.WalkVersion
import ParameterizedWalk.Brownian.ExitTimes

/-!
# Starts near the boundary (survey A, gap M2(b))

The start rule of the revised §1.4 picks `z^n ∈ V̄_n[V]`, which may lie outside `V̄_n[U]` (and in any case outside `V_n[U]`)
when `z ∈ U` is within `2ε_n` of `∂U`. From such a start the interpolated walk is outside `U` at time `0`, so `τ^n_U = 0` and
the stopped walk is the constant path `z^n`. The printed bound (1.19) then needs the **uniform boundary regularity** of the
target `X`: from a start `z ∈ U` close to `∂U`, `X_{· ∧ τ_U}` stays close to `z` with high probability.

* `exists_stoppedPath_eq_of_isClock`: along a clock, every value of `X_{· ∧ τ_U}` is a value of the Brownian path `B` on
  `[0, τ_U(B)]` (no strong Markov property is needed);
* `exists_targetPath_boundary_le`: **uniform boundary regularity of `X`**, from the oscillation bound of Paper Lemma 7.4
  (`uniform_speedTwo_boundary_oscillation`, BouRabeeGwynne's Lipschitz boundary estimate);
* `stoppedSup_le_of_start_notMem`, `ae_stoppedSup_le_of_start_notMem`: the walk from a start whose position is off `U`
  is stopped at time `0`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory Filter Set Metric
open scoped ENNReal NNReal Topology

open BouRabeeGwynne ReflectedWalk

namespace ParameterizedWalk.Revised

variable {d : ℕ}

/-! ## The target near the boundary -/

section Target

variable {U D : Set (Euc d)} {A : BrownianPath d → ℝ≥0 → ℝ≥0}

/-- The path at its exit time from an open set is outside the set. -/
lemma apply_pathExitTime_notMem {U : Set (Euc d)} (hU : IsOpen U) {f : BrownianPath d} (hfin : pathExitTime U f ≠ ⊤) :
    f (pathExitTime U f).toNNReal ∉ U := by
  have := continuousExitTime_not_mem (z := 0) (ω := f) hU hfin
  simpa [pathExitTime] using this

/-- **Along a clock, `X_{t ∧ τ_U}` is a value of `B` before its exit from `U`**: if `A f` is a clock with lifetime `τ_D(f)`
(finite) and `U ⊆ D` is open, then every value of the stopped time-changed path is `f s` for some `s ≤ τ_U(f)`. -/
theorem exists_stoppedPath_eq_of_isClock (hU : IsOpen U) (hUD : U ⊆ D) {f : BrownianPath d}
    (hT : pathExitTime D f ≠ ⊤) (hc : IsClock (A f) (pathExitTime D f).toNNReal) (t : ℝ≥0) :
    ∃ s : ℝ≥0, (s : ℝ≥0∞) ≤ pathExitTime U f ∧ (stoppedPath U (timeChangedPath D A f)).path t = f s := by
  set T := (pathExitTime D f).toNNReal with hTdef
  set c := clockTime (A f) T with hcdef
  have hX : ∀ r, timeChangedPath D A f r = f (c r) := timeChangedPath_apply_of_isClock hT hc
  have hσD : pathExitTime U f ≤ pathExitTime D f := pathExitTime_le_of_subset hUD f
  have hσfin : pathExitTime U f ≠ ⊤ := ne_top_of_le_ne_top hT hσD
  set σ := (pathExitTime U f).toNNReal with hσdef
  have hσcoe : (σ : ℝ≥0∞) = pathExitTime U f := ENNReal.coe_toNNReal hσfin
  have hσT : σ ≤ T := ENNReal.toNNReal_mono hT hσD
  set s₀ := A f σ with hs₀
  have hcs₀ : c s₀ = σ := hc.clockTime_clock hσT
  have hout : timeChangedPath D A f s₀ ∉ U := by
    rw [hX, hcs₀]
    exact apply_pathExitTime_notMem hU hσfin
  have hτ : pathExitTime U (timeChangedPath D A f) ≤ s₀ := continuousExitTime_le_of_not_mem (by simpa using hout)
  have hτfin : pathExitTime U (timeChangedPath D A f) ≠ ⊤ := ne_top_of_le_ne_top ENNReal.coe_ne_top hτ
  set t' := min t (pathExitTime U (timeChangedPath D A f)).toNNReal with ht'
  have ht's₀ : t' ≤ s₀ := (min_le_right _ _).trans (by simpa using ENNReal.toNNReal_mono ENNReal.coe_ne_top hτ)
  refine ⟨c t', ?_, ?_⟩
  · rw [← hσcoe, ENNReal.coe_le_coe, ← hcs₀]
    exact hc.monotone_clockTime ht's₀
  · change stopAt (timeChangedPath D A f) (pathExitTime U (timeChangedPath D A f)) t = f (c t')
    rw [stopAt, ite_eq_right hτfin]
    change timeChangedPath D A f t' = f (c t')
    exact hX t'

/-- **Uniform boundary regularity of the target** (survey A, gap M2(b); blueprint W4 Lemma 7.4): for `ε, η > 0` there is
`θ > 0` such that from every start `z ∈ U` with `d(z, Uᶜ) ≤ θ`, the stopped time change `X_{· ∧ τ_U}` stays within `ε` of `z`
except with probability at most `η`. -/
theorem exists_targetPath_boundary_le (hS : StandingDomains d U D) {μ : Measure (Euc d)} (hA : IsRevuzPCAF D μ A)
    (hF : HasFullSupport D A) {ε η : ℝ} (hε : 0 < ε) (hη : 0 < η) :
    ∃ θ > 0, ∀ z ∈ U, infDist z Uᶜ ≤ θ →
      euclideanWienerLaw d {ω | ENNReal.ofReal ε ≤ ⨆ t, edist z ((targetPath U D A z ω).path t)} ≤ ENNReal.ofReal η := by
  have hd1 : 1 ≤ d := by have := hS.two_le; omega
  have hUo : IsOpen U := hS.lipschitz.1.1
  have hUD : U ⊆ D := subset_closure.trans hS.closure_subset
  obtain ⟨a, ha, hosc⟩ := uniform_speedTwo_boundary_oscillation hd1 hS.lipschitz.2 hUo hS.bounded
    (η := ε / 2) (ε := η) (by positivity) hη
  refine ⟨a, ha, fun z hz hzθ => ?_⟩
  refine le_trans (measure_mono_ae ?_) (hosc a ha le_rfl a ha le_rfl z hz)
  filter_upwards [ae_startAt_zero z, ae_isClock hd1 hS.isOpen_D hS.bounded_D hA hF (hUD hz),
    ae_pathExitTime_ne_top hd1 hS.bounded.thickening z] with ω h0 ⟨hT, hc⟩ hout
  intro hbad
  by_contra hnot
  have hnot' : ∀ s ∈ Icc (pathExitTime (innerDomain U a) (startAt z ω)).toNNReal
      (pathExitTime (thickening a U) (startAt z ω)).toNNReal,
      ∀ t ∈ Icc (pathExitTime (innerDomain U a) (startAt z ω)).toNNReal
        (pathExitTime (thickening a U) (startAt z ω)).toNNReal,
      dist (startAt z ω s) (startAt z ω t) ≤ ε / 2 := by
    intro s hs t ht
    by_contra hlt
    exact hnot ⟨s, hs, t, ht, lt_of_not_ge hlt⟩
  have hinner : pathExitTime (innerDomain U a) (startAt z ω) = 0 := by
    refine le_antisymm ?_ zero_le
    have h0' : startAt z ω 0 ∉ innerDomain U a := by
      rw [h0]
      simp only [innerDomain, mem_ofPred_eq, not_lt]
      exact hzθ
    have hle : pathExitTime (innerDomain U a) (startAt z ω) ≤ ((0 : ℝ≥0) : ℝ≥0∞) :=
      continuousExitTime_le_of_not_mem (by simpa using h0')
    simpa using hle
  have hbound : ∀ t, edist z ((targetPath U D A z ω).path t) ≤ ENNReal.ofReal (ε / 2) := by
    intro t
    obtain ⟨s, hsU, hs⟩ := exists_stoppedPath_eq_of_isClock (A := A) hUo hUD hT hc t
    change edist z ((stoppedPath U (timeChangedPath D A (startAt z ω))).path t) ≤ _
    rw [hs, edist_dist, dist_comm]
    refine ENNReal.ofReal_le_ofReal ?_
    have key := hnot' s ⟨?_, ?_⟩ 0 ⟨?_, ?_⟩
    · rwa [h0] at key
    · rw [hinner]
      exact zero_le
    · have hle : pathExitTime U (startAt z ω) ≤ pathExitTime (thickening a U) (startAt z ω) :=
        pathExitTime_le_of_subset (self_subset_thickening ha U) _
      exact ENNReal.le_toNNReal_of_coe_le (hsU.trans hle) hout
    · rw [hinner]
      exact le_rfl
    · exact zero_le
  have hle : ⨆ t, edist z ((targetPath U D A z ω).path t) ≤ ENNReal.ofReal (ε / 2) := iSup_le hbound
  have hlt : ENNReal.ofReal (ε / 2) < ENNReal.ofReal ε := (ENNReal.ofReal_lt_ofReal_iff hε).2 (by linarith)
  exact absurd (hbad.trans hle) (not_le.2 hlt)

end Target

/-! ## The walk from a start off `U` -/

section Walk

/-- At time `0` the interpolated position is the start, if time `0` lies in a holding interval. -/
lemma interpolatedPosition_zero_of_hold {V : Type*} {pos : V → Euc d} {x : ℝ≥0 → Option V} {v : V}
    (h0 : x 0 = some v) (hhold : HasCompleteHoldingIntervals x) : interpolatedPosition pos x 0 = pos v := by
  obtain ⟨w, s, t, hI, hmem⟩ := hhold 0 v h0
  have hs : s = 0 := le_antisymm hmem.1 zero_le
  subst hs
  rw [interpolatedPosition_eq_interpolation, interpolation_eq_of_mem hI hmem, affinePiece_left]

/-- **A walk started off `U` is stopped at time `0`**: the supremum of (1.19) is at most `sup_t ‖pos v - c_t‖`. -/
theorem stoppedSup_le_of_start_notMem {V : Type*} {pos : V → Euc d} {U : Set (Euc d)} {x : ℝ≥0 → Option V} {v : V}
    (h0 : x 0 = some v) (hhold : HasCompleteHoldingIntervals x) (hv : pos v ∉ U) (c : ℝ≥0 → Euc d) :
    stoppedSup pos U x c ≤ ⨆ t, edist (pos v) (c t) := by
  have hpos0 : interpolatedPosition pos x 0 = pos v := interpolatedPosition_zero_of_hold h0 hhold
  have hτ : interpolatedExitTime pos U x = 0 := by
    refine le_antisymm ?_ zero_le
    have hmem : (0 : ℝ≥0) ∈ {t : ℝ≥0 | x t ≠ none ∧ interpolatedPosition pos x t ∉ U} :=
      ⟨by rw [h0]; exact Option.some_ne_none v, by rw [hpos0]; exact hv⟩
    exact (iInf₂_le (f := fun (t : ℝ≥0) (_ : t ∈ {t : ℝ≥0 | x t ≠ none ∧ interpolatedPosition pos x t ∉ U}) =>
      (t : ℝ≥0∞)) 0 hmem).trans (by simp)
  have hstop : ∀ t, stopTime t (interpolatedExitTime pos U x) = 0 := fun t => by
    rw [hτ, stopTime, ite_eq_right ENNReal.zero_ne_top]
    simp
  refine iSup₂_le fun t _ => ?_
  rw [hstop t, hpos0]
  exact le_iSup (fun t => edist (pos v) (c t)) t

variable {T : OrthogonalTiling d} {hfin : GraphLocallyFinite T} {V U : Set (Euc d)} {μ : Measure (Euc d)}
  {𝓧 : ProcessFamily (closedCellsMeeting T V)}

/-- Almost surely, the walk on `V̄[V]` from a vertex `v ∉ V[U]` is stopped at time `0` for the exit from `U`. -/
theorem ae_stoppedSup_le_of_start_notMem (hw : IsParamWalk T hfin V μ 𝓧)
    (hconn : (refGraph T hfin V).toSimpleGraph.Connected) {v : closedCellsMeeting T V}
    (hv : (v : T.V) ∉ cellsMeeting T U) :
    ∀ᵐ ω ∂𝓧.P v, ∀ c : ℝ≥0 → Euc d,
      stoppedSup (fun w : closedCellsMeeting T V => T.pos w) U (𝓧.trajectory ω) c ≤ ⨆ t, edist (T.pos v) (c t) := by
  have hstart : ∀ᵐ ω ∂𝓧.P v, 𝓧.X 0 ω = some v := by
    obtain ⟨_, hw'⟩ := hw
    exact (hw' v).1
  filter_upwards [hstart, hw.ae_hasCompleteHoldingIntervals hconn v] with ω h0 hhold c
  exact stoppedSup_le_of_start_notMem (pos := fun w : closedCellsMeeting T V => T.pos w) h0 hhold
    (pos_notMem_of_notMem_cellsMeeting hv) c

end Walk

end ParameterizedWalk.Revised
