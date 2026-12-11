import ParameterizedWalk.Path.WalkSeparation
import ParameterizedWalk.Path.WalkRegularity
import ReflectedWalk.HoldingDivergence
import ReflectedWalk.Existence

/-!
# Sojourns of a reflected walk: complete holding intervals, chains, jumps along edges (PW-WP4B)

Pathwise regularity of almost every trajectory of an **arbitrary** process family satisfying the properties of
[GS25, Theorem 1.6] (`ReflectedWalk.IsReflectedWalk`), as needed by the interpolation of blueprint W1 Setup 1.4(d)
and by W2 Propositions 3.14, 3.15 (the facts (G1)–(G3) of blueprint W2 §3.5):

* every vertex time lies in a complete holding interval (request Q61; [GS25, Lemma 3.11(1)]);
* near every `∞`-time the walk avoids every finite set of vertices, on both sides ([GS25, Lemma 3.11(2)] and its
  right-hand analogue, used in the proof of [GS25, Proposition 5.3]);
* every holding interval starting at a positive time is preceded by one ending there ([GS25, Lemma 3.13]);
* every holding interval ends with a jump along an edge of the graph.

**Route.** RW proves, for an arbitrary reflected walk and every level `Gₙ` of an exhaustion, that the stopping
times `tⁿ_j` of [GS25, (3.31)] are almost surely finite, with the walk at a vertex at each of them
(`Theorem16.ae_forall_definedAt`), and run to `∞` (`Theorem16.ae_tendsto_stepAt_atTop`). Pathwise these say that
`[0, ∞)` is cut into the intervals `[tⁿ_j, tⁿ_{j+1})`, on each of which the walk either sits at one vertex of `Gₙ`
or avoids `Gₙ` (`StepTimesRegular`, `stepInterval_of_mem`, `stepInterval_of_notMem`). Everything above follows from
this and from [GS25, Lemma 3.12] (`ae_visitsSeparators`), pathwise.
-/

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped NNReal ENNReal

namespace ParameterizedWalk

open ReflectedWalk ReflectedWalk.Theorem16 ReflectedWalk.Theorem16.TimeChange

universe u

variable {V : Type u}

/-! ## The step times of (3.31) along one outcome -/

section Pathwise

variable {Ω : Type u} {X : ℝ≥0 → Ω → Option V} {Gn : Finset V} {ω : Ω}

/-- Along the outcome `ω`, the recursion (3.31) at level `Gn` is defined at every step (finite times, the walk at
a vertex) and its times run to `∞`. -/
def StepTimesRegular (X : ℝ≥0 → Ω → Option V) (Gn : Finset V) (ω : Ω) : Prop :=
  (∀ j, ω ∈ definedAt X Gn j) ∧ Tendsto (fun j => stepAt X Gn j ω) atTop atTop

lemma StepTimesRegular.stepTime_eq (hst : StepTimesRegular X Gn ω) (j : ℕ) :
    stepTime X Gn j ω = ((stepAt X Gn j ω : ℝ≥0) : WithTop ℝ≥0) :=
  (coe_stepAt ((mem_definedAt_iff Gn j ω).1 (hst.1 j)).1).symm

lemma StepTimesRegular.exists_pos (hst : StepTimesRegular X Gn ω) (j : ℕ) :
    ∃ u, X (stepAt X Gn j ω) ω = some u := by
  obtain ⟨u, hu⟩ := ((mem_definedAt_iff Gn j ω).1 (hst.1 j)).2
  refine ⟨u, ?_⟩
  rw [stoppedValue, hst.stepTime_eq j] at hu
  exact hu

lemma stepAt_zero : stepAt X Gn 0 ω = 0 := rfl

/-- On a step interval starting at a vertex `u ∈ Gn`, the walk sits at `u`, and it is elsewhere at the end. -/
lemma stepInterval_of_mem (hω : RightRegularAt X ω) (hst : StepTimesRegular X Gn ω) {j : ℕ} {u : V}
    (hu : X (stepAt X Gn j ω) ω = some u) (huG : u ∈ Gn) :
    (∀ r ∈ Ico (stepAt X Gn j ω) (stepAt X Gn (j + 1) ω), X r ω = some u) ∧
      X (stepAt X Gn (j + 1) ω) ω ≠ some u := by
  have hsv : stoppedValue X (stepTime X Gn j) ω = some u := by
    rw [stoppedValue, hst.stepTime_eq j]; exact hu
  have hnext : stepTime X Gn (j + 1) ω =
      hittingAfter X {s | s ≠ some u} (stepAt X Gn j ω) ω := by
    rw [show stepTime X Gn (j + 1) = nextStep X Gn (stepTime X Gn j) from rfl,
      nextStep_eq_of_eq huG hsv, hitAfter_coe (hst.stepTime_eq j)]
  rw [hst.stepTime_eq (j + 1)] at hnext
  refine ⟨fun r hr => ?_, mem_of_hittingAfter_eq_of_rightRegular hω (admissibleTarget_ne u) hnext.symm⟩
  by_contra hne
  have hle := hittingAfter_le_of_mem (u := X) (s := {s | s ≠ some u}) hr.1 hne
  rw [← hnext] at hle
  exact absurd (WithTop.coe_le_coe.1 hle) (not_le.2 hr.2)

/-- On a step interval starting at a vertex `u ∉ Gn`, the walk avoids `Gn`, and it is in `Gn` at the end. -/
lemma stepInterval_of_notMem (hω : RightRegularAt X ω) (hst : StepTimesRegular X Gn ω) {j : ℕ} {u : V}
    (hu : X (stepAt X Gn j ω) ω = some u) (huG : u ∉ Gn) :
    (∀ r ∈ Ico (stepAt X Gn j ω) (stepAt X Gn (j + 1) ω), X r ω ∉ some '' (Gn : Set V)) ∧
      X (stepAt X Gn (j + 1) ω) ω ∈ some '' (Gn : Set V) := by
  have hsv : stoppedValue X (stepTime X Gn j) ω ∉ some '' (Gn : Set V) := by
    rw [stoppedValue, hst.stepTime_eq j, untopA_coe, hu]
    rintro ⟨v, hv, hvu⟩
    exact huG (Option.some_inj.1 hvu ▸ Finset.mem_coe.1 hv)
  have hnext : stepTime X Gn (j + 1) ω =
      hittingAfter X (some '' (Gn : Set V)) (stepAt X Gn j ω) ω := by
    rw [show stepTime X Gn (j + 1) = nextStep X Gn (stepTime X Gn j) from rfl,
      nextStep_eq_of_notMem hsv, hitAfter_coe (hst.stepTime_eq j)]
  rw [hst.stepTime_eq (j + 1)] at hnext
  refine ⟨fun r hr hrG => ?_,
    mem_of_hittingAfter_eq_of_rightRegular hω (admissibleTarget_image Gn) hnext.symm⟩
  have hle := hittingAfter_le_of_mem (u := X) (s := some '' (Gn : Set V)) hr.1 hrG
  rw [← hnext] at hle
  exact absurd (WithTop.coe_le_coe.1 hle) (not_le.2 hr.2)

lemma StepTimesRegular.stepAt_le_succ (hst : StepTimesRegular X Gn ω) (j : ℕ) :
    stepAt X Gn j ω ≤ stepAt X Gn (j + 1) ω := by
  have h := le_nextStep (X := X) Gn (stepTime X Gn j) ω
  rw [show nextStep X Gn (stepTime X Gn j) = stepTime X Gn (j + 1) from rfl,
    hst.stepTime_eq j, hst.stepTime_eq (j + 1)] at h
  exact WithTop.coe_le_coe.1 h

/-- The step times are strictly increasing. -/
lemma StepTimesRegular.stepAt_lt_succ (hω : RightRegularAt X ω) (hst : StepTimesRegular X Gn ω)
    (j : ℕ) : stepAt X Gn j ω < stepAt X Gn (j + 1) ω := by
  obtain ⟨u, hu⟩ := hst.exists_pos j
  obtain ⟨ε, hε, hεX⟩ := hω.1 _ ⟨u, hu⟩
  by_contra hle
  have hlt : stepAt X Gn (j + 1) ω < stepAt X Gn j ω + ε :=
    lt_of_le_of_lt (not_lt.1 hle) (lt_add_of_pos_right _ hε)
  have hXe : X (stepAt X Gn (j + 1) ω) ω = some u :=
    (hεX _ ⟨hst.stepAt_le_succ j, hlt⟩).trans hu
  by_cases huG : u ∈ Gn
  · exact (stepInterval_of_mem hω hst hu huG).2 hXe
  · obtain ⟨v, hv, hvu⟩ := (stepInterval_of_notMem hω hst hu huG).2
    rw [hXe] at hvu
    exact huG (Option.some_inj.1 hvu ▸ Finset.mem_coe.1 hv)

/-- Every time lies in a step interval. -/
lemma StepTimesRegular.exists_mem_Ico (hst : StepTimesRegular X Gn ω) (r : ℝ≥0) :
    ∃ j, stepAt X Gn j ω ≤ r ∧ r < stepAt X Gn (j + 1) ω := by
  classical
  have hex : ∃ k, r < stepAt X Gn k ω := (hst.2.eventually_gt_atTop r).exists
  set k := Nat.find hex
  have hk : r < stepAt X Gn k ω := Nat.find_spec hex
  have hk0 : k ≠ 0 := by
    intro h0
    rw [h0, stepAt_zero] at hk
    exact (not_lt.2 zero_le) hk
  obtain ⟨j, hj⟩ := Nat.exists_eq_add_one_of_ne_zero hk0
  have hjk : j < k := by omega
  rw [hj] at hk
  exact ⟨j, not_lt.1 (Nat.find_min hex hjk), hk⟩

/-- Every positive time is the right end of a left neighbourhood inside one step interval. -/
lemma StepTimesRegular.exists_lt_le (hst : StepTimesRegular X Gn ω) {t : ℝ≥0} (ht : 0 < t) :
    ∃ j, stepAt X Gn j ω < t ∧ t ≤ stepAt X Gn (j + 1) ω := by
  classical
  have hex : ∃ k, t ≤ stepAt X Gn k ω := ((hst.2.eventually_ge_atTop t)).exists
  set k := Nat.find hex
  have hk : t ≤ stepAt X Gn k ω := Nat.find_spec hex
  have hk0 : k ≠ 0 := by
    intro h0
    rw [h0, stepAt_zero] at hk
    exact (not_le.2 ht) hk
  obtain ⟨j, hj⟩ := Nat.exists_eq_add_one_of_ne_zero hk0
  have hjk : j < k := by omega
  rw [hj] at hk
  exact ⟨j, not_le.1 (Nat.find_min hex hjk), hk⟩

/-- **Sojourns at vertices of `Gn` end with a jump to a vertex.** -/
theorem StepTimesRegular.exists_exit (hω : RightRegularAt X ω) (hst : StepTimesRegular X Gn ω)
    {r : ℝ≥0} {v : V} (hr : X r ω = some v) (hvG : v ∈ Gn) :
    ∃ t w, r < t ∧ (∀ q ∈ Ico r t, X q ω = some v) ∧ X t ω = some w ∧ w ≠ v := by
  obtain ⟨j, hj1, hj2⟩ := hst.exists_mem_Ico r
  obtain ⟨u, hu⟩ := hst.exists_pos j
  by_cases huG : u ∈ Gn
  · obtain ⟨hcon, hend⟩ := stepInterval_of_mem hω hst hu huG
    have huv : u = v := Option.some_inj.1 ((hcon r ⟨hj1, hj2⟩).symm.trans hr)
    subst huv
    obtain ⟨w, hw⟩ := hst.exists_pos (j + 1)
    refine ⟨_, w, hj2, fun q hq => hcon q ⟨hj1.trans hq.1, hq.2⟩, hw, ?_⟩
    rintro rfl
    exact hend hw
  · exact absurd ⟨v, Finset.mem_coe.2 hvG, hr.symm⟩
      ((stepInterval_of_notMem hω hst hu huG).1 r ⟨hj1, hj2⟩)

/-- **Near an `∞`-time the walk avoids `Gn`, on both sides.** -/
theorem StepTimesRegular.exists_Ioo_notMem (hω : RightRegularAt X ω) (hst : StepTimesRegular X Gn ω)
    {t : ℝ≥0} (ht : X t ω = none) :
    ∃ a b, a < t ∧ t < b ∧ ∀ r ∈ Ioo a b, X r ω ∉ some '' (Gn : Set V) := by
  obtain ⟨j, hj1, hj2⟩ := hst.exists_mem_Ico t
  obtain ⟨u, hu⟩ := hst.exists_pos j
  by_cases huG : u ∈ Gn
  · have := (stepInterval_of_mem hω hst hu huG).1 t ⟨hj1, hj2⟩
    rw [ht] at this
    exact absurd this (by simp)
  · have hlt : stepAt X Gn j ω < t := by
      refine lt_of_le_of_ne hj1 ?_
      rintro rfl
      rw [hu] at ht
      exact absurd ht (by simp)
    exact ⟨_, _, hlt, hj2, fun r hr =>
      (stepInterval_of_notMem hω hst hu huG).1 r ⟨hr.1.le, hr.2⟩⟩

/-- **Just before a positive time** the walk either sits at one vertex of `Gn` or avoids `Gn`. -/
theorem StepTimesRegular.exists_left (hω : RightRegularAt X ω) (hst : StepTimesRegular X Gn ω)
    {t : ℝ≥0} (ht : 0 < t) :
    ∃ s < t, (∃ u ∈ Gn, ∀ r ∈ Ico s t, X r ω = some u) ∨
      (∀ r ∈ Ico s t, X r ω ∉ some '' (Gn : Set V)) := by
  obtain ⟨j, hj1, hj2⟩ := hst.exists_lt_le ht
  obtain ⟨u, hu⟩ := hst.exists_pos j
  refine ⟨_, hj1, ?_⟩
  by_cases huG : u ∈ Gn
  · exact Or.inl ⟨u, huG, fun r hr =>
      (stepInterval_of_mem hω hst hu huG).1 r ⟨hr.1, lt_of_lt_of_le hr.2 hj2⟩⟩
  · exact Or.inr fun r hr =>
      (stepInterval_of_notMem hω hst hu huG).1 r ⟨hr.1, lt_of_lt_of_le hr.2 hj2⟩

end Pathwise

/-! ## Almost every trajectory of a reflected walk -/

section Walk

variable {G : ConductanceGraph V} {w : V → ℝ} {hmin : G.EnergyMinimizer} {𝓧 : ProcessFamily V}

/-- **The rate of a reflected walk is positive.** Property (iii) gives the exit time from `z` the law
`Exp(w z)`, and `Exp(r)` is the zero measure for `r ≤ 0` (its density `r e^{-rt}` is not positive), which cannot
be the law of a random variable under a probability measure. -/
theorem rate_pos_of_isReflectedWalk (h : IsReflectedWalk G w hmin 𝓧) (z : V) : 0 < w z := by
  by_contra hle
  push Not at hle
  obtain ⟨hmeas, -, -, hlaw, -⟩ := (h z).2.2.2.2.1
  have hpdf : gammaPDF 1 (w z) = 0 := by
    funext x
    rw [gammaPDF_eq, Pi.zero_apply, ENNReal.ofReal_eq_zero]
    split_ifs with hx
    · rw [Real.rpow_one, Real.Gamma_one, div_one, sub_self, Real.rpow_zero, mul_one]
      exact mul_nonpos_of_nonpos_of_nonneg hle (Real.exp_pos _).le
    · exact le_rfl
  have hexp : ProbabilityTheory.expMeasure (w z) = 0 := by
    rw [ProbabilityTheory.expMeasure, gammaMeasure, hpdf, withDensity_zero]
  rw [hexp, Measure.map_zero] at hlaw
  have h1 := congrArg (fun μ : Measure (WithTop ℝ≥0) => μ Set.univ) hlaw
  simp only [Measure.map_apply_of_aemeasurable hmeas MeasurableSet.univ, Set.preimage_univ,
    measure_univ, Measure.coe_zero, Pi.zero_apply, one_ne_zero] at h1

/-- Almost surely the recursion (3.31) is regular at every level of an exhaustion (RW:
`Theorem16.ae_forall_definedAt`, `Theorem16.ae_tendsto_stepAt_atTop`). -/
theorem ae_stepTimesRegular [Countable V] [Nontrivial V] (h : IsReflectedWalk G w hmin 𝓧)
    (hG : G.toSimpleGraph.Connected) (E : G.Exhaustion) (z : V) :
    ∀ᵐ ω ∂𝓧.P z, ∀ n, StepTimesRegular 𝓧.X (E.Gsub n) ω := by
  let _ : MeasurableSpace V := ⊤
  have _ : MeasurableSingletonClass V := ⟨fun _ => MeasurableSpace.measurableSet_top⟩
  have hw : ∀ x, 0 < w x := rate_pos_of_isReflectedWalk h
  have hR : ∀ v, RightContinuousAtInfty (𝓧.P v) 𝓧.X := fun v => (h v).2.2.2.1
  rw [ae_all_iff]
  intro n
  filter_upwards [ae_forall_definedAt h hG z hR (E.nonempty n),
    ae_tendsto_stepAt_atTop h hG hw hR E z n] with ω h1 h2
  exact ⟨h1, h2⟩

end Walk

/-! ## The pathwise regularity used by the path layer -/

/-- The pathwise regularity of almost every trajectory of a reflected walk on `G` used by the path layer:
regular (right regular, complete holding intervals, dense vertex times), finite sets avoided near `∞`-times,
holding intervals chained ([GS25, Lemma 3.13]), separating sets visited ([GS25, Lemma 3.12]), jumps along edges. -/
structure IsWalkTrajectory (G : ConductanceGraph V) (x : ℝ≥0 → Option V) : Prop where
  regular : IsRegularTrajectory x
  avoids : AvoidsFiniteSetsNearInfinityTimes x
  chain : HoldingIntervalsChain x
  separators : VisitsSeparators G x
  adj : ∀ v w s t, IsHoldingInterval x v w s t → G.toSimpleGraph.Adj v w

section Walk

variable {G : ConductanceGraph V} {w : V → ℝ} {hmin : G.EnergyMinimizer} {𝓧 : ProcessFamily V}

/-- **Almost every trajectory of a reflected walk is regular** (requests Q61, Q62 of the path layer): for an
arbitrary process family satisfying the properties of [GS25, Theorem 1.6] on a connected, locally finite
conductance graph, almost surely every vertex time lies in a complete holding interval, finite sets are avoided
near `∞`-times, holding intervals form chains ([GS25, Lemma 3.13]), separating sets are visited ([GS25,
Lemma 3.12]) and every holding interval ends with a jump along an edge. -/
theorem ae_isWalkTrajectory [Countable V] [Nontrivial V] (h : IsReflectedWalk G w hmin 𝓧)
    (hG : G.toSimpleGraph.Connected) (hlf : ∀ v, {u | G.toSimpleGraph.Adj v u}.Finite) (z : V) :
    ∀ᵐ ω ∂𝓧.P z, IsWalkTrajectory G (𝓧.trajectory ω) := by
  classical
  have _ : Nonempty V := ⟨z⟩
  obtain ⟨E⟩ := Existence.exists_exhaustion (G := G) hG
  filter_upwards [ae_stepTimesRegular h hG E z, ae_rightRegularAt (h z).2.2.1 (h z).2.2.2.1,
    ae_dense_of_isReflectedWalk h z, ae_visitsSeparators h hG z] with ω hst hω hdense hsep
  have hlevel : ∀ K : Finset V, ∃ n, K ⊆ E.Gsub n := fun K =>
    let ⟨N, hN⟩ := E.exists_subset K
    ⟨N, hN N le_rfl⟩
  have hreg : RightRegular (𝓧.trajectory ω) := hω
  -- every sojourn ends with a jump to another vertex
  have hexit : ∀ (r : ℝ≥0) (v : V), 𝓧.trajectory ω r = some v → ∃ t w, r < t ∧
      (∀ q ∈ Ico r t, 𝓧.trajectory ω q = some v) ∧ 𝓧.trajectory ω t = some w ∧ w ≠ v := by
    intro r v hr
    obtain ⟨n, hn⟩ := hlevel {v}
    exact (hst n).exists_exit hω hr (hn (Finset.mem_singleton_self v))
  have hhold : HasCompleteHoldingIntervals (𝓧.trajectory ω) :=
    hasCompleteHoldingIntervals_of_forall_exit hreg hexit
  -- finite sets are avoided near `∞`-times
  have havoid : AvoidsFiniteSetsNearInfinityTimes (𝓧.trajectory ω) := by
    intro t ht K
    obtain ⟨n, hn⟩ := hlevel K
    obtain ⟨a, b, hat, htb, hab⟩ := (hst n).exists_Ioo_notMem hω ht
    filter_upwards [Ioo_mem_nhds hat htb] with r hr
    rintro ⟨v, hv, hvr⟩
    exact hab r hr ⟨v, hn hv, hvr⟩
  -- every holding interval ends with a jump along an edge
  have hadj : ∀ v w s t, IsHoldingInterval (𝓧.trajectory ω) v w s t → G.toSimpleGraph.Adj v w := by
    intro v w' s t hI
    by_contra hnadj
    obtain ⟨u, hu, v', hv', hXv'⟩ := hsep s t v w' (hlf w').toFinset hI.lt.le hI.left_eq_some
      hI.eq_some_right fun p => by
        obtain ⟨u, hu, huw⟩ := exists_mem_support_adj_of_walk p hI.ne.symm
        exact ⟨u, hu, (hlf w').mem_toFinset.2 huw.symm⟩
    have hv'' : G.toSimpleGraph.Adj w' v' := (hlf w').mem_toFinset.1 hv'
    rcases eq_or_lt_of_le hu.2 with rfl | hlt
    · rw [hI.eq_some_right] at hXv'
      rw [Option.some_inj.1 hXv'] at hv''
      exact G.toSimpleGraph.loopless.irrefl _ hv''
    · rw [hI.eq_some ⟨hu.1, hlt⟩] at hXv'
      rw [← Option.some_inj.1 hXv'] at hv''
      exact hnadj hv''.symm
  -- the walk is left-constant before every positive vertex time
  have hleft : ∀ t : ℝ≥0, 0 < t → (∃ v, 𝓧.trajectory ω t = some v) →
      LeftVertexConstant (𝓧.trajectory ω) t := by
    rintro t ht ⟨y, hy⟩
    obtain ⟨n, hn⟩ := hlevel (insert y (hlf y).toFinset)
    obtain ⟨s, hst', hcase⟩ := (hst n).exists_left hω ht
    rcases hcase with ⟨u, -, hu⟩ | hout
    · exact ⟨u, s, hst', hu⟩
    · exfalso
      obtain ⟨r, ⟨v, hv⟩, hsr, hrt⟩ := hdense.exists_between hst'
      have hvG : v ∉ E.Gsub n := fun hvG => hout r ⟨hsr.le, hrt⟩ ⟨v, hvG, hv.symm⟩
      have hvy : v ≠ y := fun hvy => hvG (hn (by simp [hvy]))
      obtain ⟨u, hu, v', hv', hXv'⟩ := hsep r t v y (hlf y).toFinset hrt.le hv hy fun p => by
        obtain ⟨u, hu, huy⟩ := exists_mem_support_adj_of_walk p hvy
        exact ⟨u, hu, (hlf y).mem_toFinset.2 huy.symm⟩
      have hv'' : G.toSimpleGraph.Adj y v' := (hlf y).mem_toFinset.1 hv'
      rcases eq_or_lt_of_le hu.2 with rfl | hlt
      · rw [hy] at hXv'
        rw [← Option.some_inj.1 hXv'] at hv''
        exact G.toSimpleGraph.loopless.irrefl _ hv''
      · exact hout u ⟨hsr.le.trans hu.1, hlt⟩
          ⟨v', hn (Finset.mem_insert_of_mem hv'), hXv'.symm⟩
  exact ⟨⟨hreg, hhold, hdense⟩, havoid, holdingIntervalsChain_of_leftVertexConstant hreg hleft, hsep,
    hadj⟩

end Walk

end ParameterizedWalk
