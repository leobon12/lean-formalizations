import GMCTilings.Limit.NaturalClock
import ReflectedWalk.HoldingDivergence
import ParameterizedWalk.Path.WalkVersion

/-!
# The jump-time skeleton of a reflected walk on a finite graph (bridge 4 of ruling G9, T6 Remark 7.7.b(4))

The library has no lemma stating the jump-time law as such, but Gwynne–Sung's uniqueness proof carries it: `Theorem16.map_embeddedPairOf` is the law of
the embedded chain of (3.31) with its holding times. For a finite graph, take `G_n` to be all the vertices: then the embedded chain is the jump chain, and
the holding times are those of the jump chain. Here, for such a walk, almost surely:

* the intervals `[A_j, A_{j+1})` of the cumulated holding times are the holding intervals of the trajectory (`ae_isHoldingInterval`);
* so a continuous version `Y` of the interpolated walk is `natPath A (pos ∘ V)`, and `walkPath` is `stoppedPath U` of it (`ae_walkPath_eq`).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.unusedSectionVars false

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

namespace GMCTilings.Limit

open BouRabeeGwynne ParameterizedWalk ReflectedWalk ReflectedWalk.Theorem16 ReflectedWalk.Theorem16.TimeChange

/-- The cumulated holding times. -/
noncomputable def jumpTimes (τ : ℕ → ℝ) (n : ℕ) : ℝ≥0 := ∑ j ∈ Finset.range n, (τ j).toNNReal

@[simp] lemma jumpTimes_zero (τ : ℕ → ℝ) : jumpTimes τ 0 = 0 := by simp [jumpTimes]

lemma jumpTimes_succ (τ : ℕ → ℝ) (n : ℕ) : jumpTimes τ (n + 1) = jumpTimes τ n + (τ n).toNNReal := by
  simp [jumpTimes, Finset.sum_range_succ]

lemma measurable_jumpTimes : Measurable (jumpTimes : (ℕ → ℝ) → ℕ → ℝ≥0) := by
  refine measurable_pi_iff.2 fun n => ?_
  unfold jumpTimes
  exact Finset.measurable_sum _ fun j _ => measurable_real_toNNReal.comp (measurable_pi_apply j)

section Walk

local notation "tStep" => ReflectedWalk.Theorem16.stepTime

variable {V : Type} [Fintype V] [Nontrivial V] {G : ConductanceGraph V} {w : V → ℝ} {hmin : G.EnergyMinimizer}
  {𝓧 : ProcessFamily V}

/-- The exhaustion of a finite connected graph by itself. -/
noncomputable def selfExhaustion (hG : G.toSimpleGraph.Connected) : G.Exhaustion where
  Gsub _ := Finset.univ
  mono _ _ _ := le_rfl
  connected _ := by
    rw [Finset.coe_univ]
    exact (SimpleGraph.induceUnivIso _).connected_iff.2 hG
  exists_mem _ := ⟨0, Finset.mem_univ _⟩

/-- The good event of the jump chain at one outcome. -/
structure GoodJump (𝓧 : ProcessFamily V) (z : V) (ω : 𝓧.Ω) : Prop where
  start : 𝓧.X 0 ω = some z
  defined : ∀ j, tStep 𝓧.X Finset.univ j ω ≠ ⊤ ∧ ∃ x, stoppedValue 𝓧.X (tStep 𝓧.X Finset.univ j) ω = some x
  regular : RightRegularAt 𝓧.X ω
  tendsto : Tendsto (fun j => stepAt 𝓧.X Finset.univ j ω) atTop atTop

theorem ae_goodJump (h : IsReflectedWalk G w hmin 𝓧) (hG : G.toSimpleGraph.Connected) (hw : ∀ x, 0 < w x) (z : V) :
    ∀ᵐ ω ∂𝓧.P z, GoodJump 𝓧 z ω := by
  let _ : MeasurableSpace V := ⊤
  have hR : ∀ v, RightContinuousAtInfty (𝓧.P v) 𝓧.X := fun v => (h v).2.2.2.1
  have hnon : (Finset.univ : Finset V).Nonempty := Finset.univ_nonempty
  have h1 := ae_forall_definedAt h hG z hR hnon
  have h2 := ae_rightRegularAt (h z).2.2.1 (hR z)
  have h3 := ae_tendsto_stepAt_atTop h hG hw hR (selfExhaustion hG) z 0
  filter_upwards [(h z).1, h1, h2, h3] with ω h0 h1 h2 h3
  exact ⟨h0, fun j => (mem_definedAt_iff _ j ω).1 (h1 j), h2, h3⟩

namespace GoodJump

variable {z : V} {ω : 𝓧.Ω} (hω : GoodJump 𝓧 z ω)

include hω

lemma finite : StepTimesFinite 𝓧.X Finset.univ ω := fun j => (hω.defined j).1

lemma exists_pos (j : ℕ) : ∃ x, posAt 𝓧.X Finset.univ j ω = some x := (hω.defined j).2

lemma posAt_mem (j : ℕ) : posAt 𝓧.X Finset.univ j ω ∈ some '' ((Finset.univ : Finset V) : Set V) := by
  obtain ⟨x, hx⟩ := hω.exists_pos j
  exact ⟨x, by simp, hx.symm⟩

lemma exitAt_eq (j : ℕ) : exitAt 𝓧.X Finset.univ j ω = stepAt 𝓧.X Finset.univ (j + 1) ω :=
  exitAt_eq_stepAt_succ (hω.posAt_mem j)

/-- On `[t_j, t_{j+1})` the trajectory is at the embedded position. -/
lemma eq_posAt_of_mem {j : ℕ} {s : ℝ≥0} (h1 : stepAt 𝓧.X Finset.univ j ω ≤ s) (h2 : s < stepAt 𝓧.X Finset.univ (j + 1) ω) :
    𝓧.X s ω = posAt 𝓧.X Finset.univ j ω := by
  refine eq_posAt_of_lt_exitAfter (hω.defined j).1 h1 ?_
  rw [← coe_exitAt (exitAfter_ne_top hω.finite j), hω.exitAt_eq j]
  exact_mod_cast h2

/-- The trajectory leaves the embedded position at once after `t_{j+1}`: no right neighbourhood of `t_{j+1}` stays at it. -/
lemma not_constant_after {j : ℕ} {ε : ℝ≥0} (hε : 0 < ε) :
    ¬ ∀ s ∈ Ico (stepAt 𝓧.X Finset.univ (j + 1) ω) (stepAt 𝓧.X Finset.univ (j + 1) ω + ε),
      𝓧.X s ω = posAt 𝓧.X Finset.univ j ω := by
  intro hcon
  have hlt : exitAt 𝓧.X Finset.univ j ω < stepAt 𝓧.X Finset.univ (j + 1) ω + ε := by
    rw [hω.exitAt_eq j]
    exact lt_add_of_pos_right _ hε
  obtain ⟨s, hs1, hs2, hs3⟩ := exists_ne_posAt_lt hω.finite hlt
  rw [hω.exitAt_eq j] at hs1
  exact hs3 (hcon s ⟨hs1, hs2⟩)

lemma stepAt_lt_succ (j : ℕ) : stepAt 𝓧.X Finset.univ j ω < stepAt 𝓧.X Finset.univ (j + 1) ω := by
  obtain ⟨x, hx⟩ := hω.exists_pos j
  have hv : 𝓧.X (stepAt 𝓧.X Finset.univ j ω) ω = some x := (posAt_eq_apply _ _ _ _).symm.trans hx
  obtain ⟨ε, hε, hc⟩ := hω.regular.1 _ ⟨x, hv⟩
  refine lt_of_le_of_ne (stepAt_le_succ hω.finite j) fun heq => ?_
  refine hω.not_constant_after (j := j) hε fun s hs => ?_
  rw [← heq] at hs
  rw [hc s hs, posAt_eq_apply]

lemma posAt_ne_succ (j : ℕ) : posAt 𝓧.X Finset.univ (j + 1) ω ≠ posAt 𝓧.X Finset.univ j ω := by
  intro heq
  obtain ⟨x, hx⟩ := hω.exists_pos (j + 1)
  have hv : 𝓧.X (stepAt 𝓧.X Finset.univ (j + 1) ω) ω = some x := (posAt_eq_apply _ _ _ _).symm.trans hx
  obtain ⟨ε, hε, hc⟩ := hω.regular.1 _ ⟨x, hv⟩
  refine hω.not_constant_after (j := j) hε fun s hs => ?_
  rw [hc s hs, ← heq, posAt_eq_apply]

lemma stepAt_zero_eq : stepAt 𝓧.X Finset.univ 0 ω = 0 := TimeChange.stepAt_zero

lemma posAt_zero : posAt 𝓧.X Finset.univ 0 ω = some z := by
  rw [posAt_eq_apply, hω.stepAt_zero_eq]; exact hω.start

/-- `[t_j, t_{j+1})` is a complete holding interval of the trajectory. -/
theorem isHoldingInterval (j : ℕ) {x y : V} (hx : posAt 𝓧.X Finset.univ j ω = some x)
    (hy : posAt 𝓧.X Finset.univ (j + 1) ω = some y) :
    IsHoldingInterval (𝓧.trajectory ω) x y (stepAt 𝓧.X Finset.univ j ω) (stepAt 𝓧.X Finset.univ (j + 1) ω) := by
  refine ⟨hω.stepAt_lt_succ j, fun r hr => ?_, ?_, ?_, ?_⟩
  · change 𝓧.X r ω = some x
    rw [hω.eq_posAt_of_mem hr.1 hr.2, hx]
  · exact (posAt_eq_apply _ _ _ _).symm.trans hy
  · rintro rfl
    exact hω.posAt_ne_succ j (hy.trans hx.symm)
  · rcases j with _ | j
    · exact Or.inl hω.stepAt_zero_eq
    · refine Or.inr fun s' hs' => ?_
      obtain ⟨x', hx'⟩ := hω.exists_pos j
      have hlt := hω.stepAt_lt_succ j
      obtain ⟨q, hq1, hq2⟩ := exists_between (max_lt hs' hlt)
      refine ⟨q, ⟨(le_max_left _ _).trans_lt hq1, hq2⟩, ?_⟩
      change 𝓧.X q ω ≠ some x
      rw [hω.eq_posAt_of_mem ((le_max_right _ _).trans hq1.le) hq2, ← hx]
      exact (hω.posAt_ne_succ j).symm

/-- The holding times are the increments of the embedded times, so the cumulated holding times are the embedded times. -/
theorem jumpTimes_eq (n : ℕ) : jumpTimes (holdingSeqOf 𝓧.X Finset.univ ω) n = stepAt 𝓧.X Finset.univ n ω := by
  induction n with
  | zero => simp [hω.stepAt_zero_eq]
  | succ n ih =>
    rw [jumpTimes_succ, ih]
    have h1 : holdingSeqOf 𝓧.X Finset.univ ω n = ((holdAt 𝓧.X Finset.univ n ω : ℝ≥0) : ℝ) := by
      change (holdingTime 𝓧.X Finset.univ n ω).toReal = _
      rw [show holdingTime 𝓧.X Finset.univ n ω = stepHolding 𝓧.X Finset.univ n ω from rfl, stepHolding_eq_coe hω.finite]
      rfl
    rw [h1, Real.toNNReal_coe, stepAt_add_holdAt hω.finite, hω.exitAt_eq n]

theorem goodTimes : GoodTimes (jumpTimes (holdingSeqOf 𝓧.X Finset.univ ω)) := by
  have hfun : jumpTimes (holdingSeqOf 𝓧.X Finset.univ ω) = fun n => stepAt 𝓧.X Finset.univ n ω := funext hω.jumpTimes_eq
  rw [hfun]
  exact ⟨hω.stepAt_zero_eq, strictMono_nat_of_lt_succ hω.stepAt_lt_succ, hω.tendsto⟩

/-- The embedded chain as a sequence of vertices agrees with `posAt`. -/
lemma posAt_eq_embedded (v₀ : V) (j : ℕ) :
    posAt 𝓧.X Finset.univ j ω = some (embeddedChainOf 𝓧.X Finset.univ v₀ ω j) := by
  obtain ⟨x, hx⟩ := hω.exists_pos j
  rw [embeddedChainOf, show stoppedValue 𝓧.X (tStep 𝓧.X Finset.univ j) ω = posAt 𝓧.X Finset.univ j ω from rfl, hx]
  rfl

/-- Every time lies in one of the holding intervals. -/
lemma exists_mem_interval (t : ℝ≥0) : ∃ n, stepAt 𝓧.X Finset.univ n ω ≤ t ∧ t < stepAt 𝓧.X Finset.univ (n + 1) ω := by
  have := hω.goodTimes.exists_piece t
  simpa only [hω.jumpTimes_eq] using this

lemma trajectory_ne_none (t : ℝ≥0) : 𝓧.trajectory ω t ≠ none := by
  obtain ⟨n, h1, h2⟩ := hω.exists_mem_interval t
  obtain ⟨x, hx⟩ := hω.exists_pos n
  change 𝓧.X t ω ≠ none
  rw [hω.eq_posAt_of_mem h1 h2, hx]
  simp

end GoodJump

end Walk

end GMCTilings.Limit
