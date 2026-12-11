import ParameterizedWalk.Frozen.IsHoldingInterval

/-!
# Holding intervals of a trajectory reflected off of `∞` (PW-WP4A)

Pathwise, deterministic facts about a trajectory `x : ℝ≥0 → Option V` (`some v` a vertex, `none` the
point `∞`), the inputs of the interpolation of blueprint W1 Setup 1.4(d) and of W2 Proposition 3.15.
Holding intervals are the prototype's `ParameterizedWalk.IsHoldingInterval` (a complete sojourn `[s, t)` at
`v`, maximal on the left, ending with a jump to `w ≠ v`).

Ported (ADAPT) from `ReflectedGMS.ContinuousInterpolation` and `ReflectedGMS.SpatialExtensionConstruction`
(`GMS/Process/ContinuousInterpolation.lean`, `GMS/Process/SpatialExtensionCore.lean`): the GMS versions
are stated for the collapsed vertex path of a planar cell configuration and require the jump to traverse an
edge of the cell graph; here no graph structure is used (`w ≠ v` replaces adjacency).

## Main statements

* `IsHoldingInterval.unique`: two holding intervals through one time coincide;
* `hasCompleteHoldingIntervals_of_rightRegular`: right regularity (properties (ii), (ii at `∞`) of
  `ReflectedWalk.IsReflectedWalk`), finite-set avoidance near `∞`-times and finiteness of every sojourn put
  every vertex time into a holding interval;
* `holdingIntervalsChain_of_leftVertexConstant`: if the path is left-constant before every positive vertex
  time ([GS25, Lemma 3.13], blueprint W2 (G3)), every holding interval starting at a positive time is
  preceded by a holding interval ending there.
-/

open Set Filter Topology
open scoped NNReal

namespace ParameterizedWalk

variable {V : Type*}

/-! ## Pathwise properties -/

/-- **Right regularity** of a trajectory: properties (ii) and (ii at `∞`) of
`ReflectedWalk.IsReflectedWalk` (`Theorem16.RightContinuous`, `Theorem16.RightContinuousAtInfty`) read
along one path. (GMS `SpatialExtensionConstruction.RightRegular`.) -/
def RightRegular (x : ℝ≥0 → Option V) : Prop :=
  (∀ t, (∃ v, x t = some v) → ∃ ε : ℝ≥0, 0 < ε ∧ ∀ s ∈ Ico t (t + ε), x s = x t) ∧
  (∀ t, x t = none → ∀ v : V, ∃ ε : ℝ≥0, 0 < ε ∧ ∀ s ∈ Ioo t (t + ε), x s ≠ some v)

/-- No sojourn of the trajectory at a vertex is infinite. (GMS `ContinuousInterpolation.LeavesEveryVertex`.) -/
def LeavesEveryVertex (x : ℝ≥0 → Option V) : Prop :=
  ∀ (r : ℝ≥0) (v : V), x r = some v → ∃ q, r < q ∧ x q ≠ some v

/-- Near every `∞`-time the trajectory avoids every finite set of vertices (it converges to `∞` in the
one-point compactification). (GMS `SpatialExtensionConstruction.AvoidsFiniteCutsAtNonvertexTimes`.) -/
def AvoidsFiniteSetsNearInfinityTimes (x : ℝ≥0 → Option V) : Prop :=
  ∀ t, x t = none → ∀ K : Finset V, ∀ᶠ s in 𝓝 t, x s ∉ some '' (K : Set V)

/-- The trajectory sits at a single vertex on a left neighbourhood of `t`.
(GMS `SpatialExtensionConstruction.LeftVertexConstant`.) -/
def LeftVertexConstant (x : ℝ≥0 → Option V) (t : ℝ≥0) : Prop :=
  ∃ v : V, ∃ s : ℝ≥0, s < t ∧ ∀ r ∈ Ico s t, x r = some v

/-- Every vertex time lies in a complete holding interval.
(GMS `ContinuousInterpolation.HasCompleteCollapsedHoldingIntervals`.) -/
def HasCompleteHoldingIntervals (x : ℝ≥0 → Option V) : Prop :=
  ∀ (r : ℝ≥0) (v : V), x r = some v → ∃ w s t, IsHoldingInterval x v w s t ∧ r ∈ Ico s t

/-- Every holding interval that starts at a positive time is preceded by a holding interval ending at that
time: the trajectory never returns from `∞` directly to a vertex (blueprint W2 (G3): "for `s_k > 0` there
is `l` with `s'_l = s_k`"; [GS25, Lemma 3.13]). -/
def HoldingIntervalsChain (x : ℝ≥0 → Option V) : Prop :=
  ∀ v w s t, IsHoldingInterval x v w s t → 0 < s → ∃ u s', IsHoldingInterval x u v s' s

/-! ## Elementary facts about holding intervals -/

section Basic

variable {x : ℝ≥0 → Option V} {v w : V} {s t : ℝ≥0}

lemma IsHoldingInterval.lt (h : IsHoldingInterval x v w s t) : s < t := h.1

lemma IsHoldingInterval.eq_some (h : IsHoldingInterval x v w s t) {r : ℝ≥0} (hr : r ∈ Ico s t) :
    x r = some v :=
  h.2.1 r hr

lemma IsHoldingInterval.eq_some_right (h : IsHoldingInterval x v w s t) : x t = some w := h.2.2.1

lemma IsHoldingInterval.ne (h : IsHoldingInterval x v w s t) : w ≠ v := h.2.2.2.1

lemma IsHoldingInterval.left_eq_some (h : IsHoldingInterval x v w s t) : x s = some v :=
  h.eq_some ⟨le_rfl, h.lt⟩

/-- Maximality on the left: every left neighbourhood of a positive left end contains a time not at `v`. -/
lemma IsHoldingInterval.left_maximal (h : IsHoldingInterval x v w s t) :
    s = 0 ∨ ∀ s' < s, ∃ q ∈ Ioo s' s, x q ≠ some v :=
  h.2.2.2.2

/-- **Two complete holding intervals through one time coincide** (GMS
`IsCollapsedHoldingInterval.unique`). -/
theorem IsHoldingInterval.unique {v' w' : V} {s' t' r : ℝ≥0}
    (h : IsHoldingInterval x v w s t) (h' : IsHoldingInterval x v' w' s' t')
    (hr : r ∈ Ico s t) (hr' : r ∈ Ico s' t') : v = v' ∧ w = w' ∧ s = s' ∧ t = t' := by
  have hvv : v = v' := by
    have h1 := h.eq_some hr
    rw [h'.eq_some hr'] at h1
    exact (Option.some_injective _ h1).symm
  subst hvv
  have htt : t = t' := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · have hX := h'.eq_some ⟨hr'.1.trans hr.2.le, hlt⟩
      rw [h.eq_some_right] at hX
      exact h.ne (Option.some_injective _ hX)
    · have hX := h.eq_some ⟨hr.1.trans hr'.2.le, hlt⟩
      rw [h'.eq_some_right] at hX
      exact h'.ne (Option.some_injective _ hX)
  subst htt
  have hww : w = w' := Option.some_injective _ (h.eq_some_right.symm.trans h'.eq_some_right)
  subst hww
  refine ⟨rfl, rfl, ?_, rfl⟩
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · rcases h'.left_maximal with h0 | hmax
    · rw [h0] at hlt
      exact (not_lt.2 zero_le) hlt
    · obtain ⟨q, hq, hqv⟩ := hmax s hlt
      exact hqv (h.eq_some ⟨hq.1.le, hq.2.trans_le (hr'.1.trans hr.2.le)⟩)
  · rcases h.left_maximal with h0 | hmax
    · rw [h0] at hlt
      exact (not_lt.2 zero_le) hlt
    · obtain ⟨q, hq, hqv⟩ := hmax s' hlt
      exact hqv (h'.eq_some ⟨hq.1.le, hq.2.trans_le (hr.1.trans hr'.2.le)⟩)

/-- The holding interval through the right end `t` of a holding interval `[s, t)` starts at `t`
(the vertex `w` at time `t` differs from the vertex `v` just before). -/
lemma IsHoldingInterval.left_eq_right {w' : V} {s' t' : ℝ≥0}
    (h : IsHoldingInterval x v w s t) (h' : IsHoldingInterval x w w' s' t') (ht : t ∈ Ico s' t') :
    s' = t := by
  refine le_antisymm ht.1 ?_
  by_contra hlt
  have hlt' : s' < t := not_le.1 hlt
  have hq1 : max s s' < t := max_lt h.lt hlt'
  have hXv := h.eq_some ⟨le_max_left _ _, hq1⟩
  have hXw := h'.eq_some ⟨le_max_right _ _, hq1.trans ht.2⟩
  rw [hXv] at hXw
  exact h.ne (Option.some_injective _ hXw).symm

end Basic

/-! ## Existence of complete holding intervals -/

section Existence

variable {x : ℝ≥0 → Option V}

/-- At a positive `∞`-time the trajectory is not left-constant at any vertex (GMS
`not_leftVertexConstant_of_none`). -/
theorem not_leftVertexConstant_of_none (hcut : AvoidsFiniteSetsNearInfinityTimes x) {t : ℝ≥0}
    (ht : x t = none) (htpos : 0 < t) : ¬ LeftVertexConstant x t := by
  rintro ⟨v, s, hst, hv⟩
  have : (𝓝[<] t).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, htpos⟩
  have h1 : ∀ᶠ r in 𝓝[<] t, x r ∉ some '' (({v} : Finset V) : Set V) :=
    (hcut t ht {v}).filter_mono nhdsWithin_le_nhds
  have h2 : ∀ᶠ r in 𝓝[<] t, r ∈ Ico s t := Ico_mem_nhdsLT hst
  obtain ⟨r, hr1, hr2⟩ := (h1.and h2).exists
  exact hr1 ⟨v, by simp, (hv r hr2).symm⟩

/-- **The exit time of a sojourn** (GMS `exists_exit_of_rightRegular`): from a vertex time `r` at `v`, the
trajectory stays at `v` up to a time `t > r` at which it sits at a different vertex `w`. -/
theorem exists_exit_of_rightRegular (hreg : RightRegular x)
    (hcut : AvoidsFiniteSetsNearInfinityTimes x) (hleave : LeavesEveryVertex x)
    {r : ℝ≥0} {v : V} (hr : x r = some v) :
    ∃ t w, r < t ∧ (∀ q ∈ Ico r t, x q = some v) ∧ x t = some w ∧ w ≠ v := by
  let S : Set ℝ≥0 := {q | r < q ∧ ∀ p ∈ Ico r q, x p = some v}
  obtain ⟨ε, hε, hεX⟩ := hreg.1 r ⟨v, hr⟩
  have hεS : r + ε ∈ S :=
    ⟨lt_add_of_pos_right r hε, fun p hp => (hεX p hp).trans hr⟩
  obtain ⟨q₀, hrq₀, hq₀⟩ := hleave r v hr
  have hbdd : BddAbove S := by
    refine ⟨q₀, fun q hq => ?_⟩
    by_contra hlt
    exact hq₀ (hq.2 q₀ ⟨hrq₀.le, not_le.1 hlt⟩)
  have hrt : r < sSup S := lt_of_lt_of_le hεS.1 (le_csSup hbdd hεS)
  have hcon : ∀ p ∈ Ico r (sSup S), x p = some v := by
    intro p hp
    obtain ⟨q, hqS, hpq⟩ := exists_lt_of_lt_csSup ⟨_, hεS⟩ hp.2
    exact hqS.2 p ⟨hp.1, hpq⟩
  have htpos : 0 < sSup S := lt_of_le_of_lt zero_le hrt
  obtain ⟨w, hw⟩ : ∃ w, x (sSup S) = some w := by
    rcases hXt : x (sSup S) with _ | w
    · exact absurd ⟨v, r, hrt, hcon⟩ (not_leftVertexConstant_of_none hcut hXt htpos)
    · exact ⟨w, rfl⟩
  refine ⟨sSup S, w, hrt, hcon, hw, ?_⟩
  intro hwv
  have hw' : x (sSup S) = some v := hwv ▸ hw
  obtain ⟨ε', hε', hε'X⟩ := hreg.1 (sSup S) ⟨v, hw'⟩
  have hmem : sSup S + ε' ∈ S := by
    refine ⟨hrt.trans (lt_add_of_pos_right _ hε'), fun p hp => ?_⟩
    rcases lt_or_ge p (sSup S) with hpt | hpt
    · exact hcon p ⟨hp.1, hpt⟩
    · exact (hε'X p ⟨hpt, hp.2⟩).trans hw'
  exact absurd (le_csSup hbdd hmem) (not_le.2 (lt_add_of_pos_right _ hε'))

/-- **The maximal holding interval preceding a jump**, constructed as an infimum (GMS
`exists_collapsedHoldingInterval_of_leftVertexConstant`): a left-constancy interval at `v` ending at a
time `t` with `x t = some w ≠ v` extends to a complete holding interval `[s, t)`. -/
theorem exists_isHoldingInterval_of_leftVertexConstant (hreg : RightRegular x) {t : ℝ≥0} {v w : V}
    (hleft : ∃ s, s < t ∧ ∀ r ∈ Ico s t, x r = some v) (hw : x t = some w) (hvw : v ≠ w) :
    ∃ s, IsHoldingInterval x v w s t := by
  obtain ⟨s₀, hs₀, hv₀⟩ := hleft
  let S : Set ℝ≥0 := {r | r < t ∧ ∀ q ∈ Ico r t, x q = some v}
  have hS₀ : s₀ ∈ S := ⟨hs₀, hv₀⟩
  have hSne : S.Nonempty := ⟨s₀, hS₀⟩
  have hSbdd : BddBelow S := ⟨0, fun _ _ => zero_le⟩
  have hst : sInf S < t := lt_of_le_of_lt (csInf_le hSbdd hS₀) hs₀
  have hgt : ∀ q, sInf S < q → q < t → x q = some v := by
    intro q hsq hqt
    obtain ⟨r, hrS, hrq⟩ := exists_lt_of_csInf_lt hSne hsq
    exact hrS.2 q ⟨hrq.le, hqt⟩
  have hXs : x (sInf S) = some v := by
    by_contra hne
    obtain ⟨ε, hε, hεs⟩ : ∃ ε : ℝ≥0, 0 < ε ∧
        ∀ q ∈ Ioo (sInf S) (sInf S + ε), x q ≠ some v := by
      by_cases hnone : x (sInf S) = none
      · exact hreg.2 (sInf S) hnone v
      · obtain ⟨u, hu⟩ := Option.ne_none_iff_exists'.1 hnone
        obtain ⟨ε, hε, h⟩ := hreg.1 (sInf S) ⟨u, hu⟩
        refine ⟨ε, hε, fun q hq hqv => hne ?_⟩
        rw [← h q ⟨hq.1.le, hq.2⟩]
        exact hqv
    obtain ⟨q, hq1, hq2⟩ :=
      exists_between (lt_min (lt_add_of_pos_right (sInf S) hε) hst)
    exact hεs q ⟨hq1, lt_of_lt_of_le hq2 (min_le_left _ _)⟩
      (hgt q hq1 (lt_of_lt_of_le hq2 (min_le_right _ _)))
  refine ⟨sInf S, hst, ?_, hw, Ne.symm hvw, Or.inr ?_⟩
  · intro q hq
    rcases eq_or_lt_of_le hq.1 with h | h
    · rw [← h]
      exact hXs
    · exact hgt q h hq.2
  · intro r hr
    by_contra hcon
    have hcon' : ∀ q ∈ Ioo r (sInf S), x q = some v := by
      intro q hq
      by_contra hq'
      exact hcon ⟨q, hq, hq'⟩
    obtain ⟨r', hr'1, hr'2⟩ := exists_between hr
    have hr'S : r' ∈ S := by
      refine ⟨hr'2.trans hst, fun q hq => ?_⟩
      rcases lt_or_ge q (sInf S) with hqs | hqs
      · exact hcon' q ⟨lt_of_lt_of_le hr'1 hq.1, hqs⟩
      · rcases eq_or_lt_of_le hqs with h | h
        · rw [← h]
          exact hXs
        · exact hgt q h hq.2
    exact absurd (csInf_le hSbdd hr'S) (not_le.2 hr'2)

/-- **Every vertex time lies in a complete holding interval** as soon as every sojourn ends with a jump to
another vertex (the form in which the walk's first-step property (iii) and the Markov property (iv) at
rational times give it). -/
theorem hasCompleteHoldingIntervals_of_forall_exit (hreg : RightRegular x)
    (hexit : ∀ (r : ℝ≥0) (v : V), x r = some v →
      ∃ t w, r < t ∧ (∀ q ∈ Ico r t, x q = some v) ∧ x t = some w ∧ w ≠ v) :
    HasCompleteHoldingIntervals x := by
  intro r v hr
  obtain ⟨t, w, hrt, hcon, hw, hwv⟩ := hexit r v hr
  obtain ⟨s, hs⟩ := exists_isHoldingInterval_of_leftVertexConstant hreg ⟨r, hrt, hcon⟩ hw
    (Ne.symm hwv)
  refine ⟨w, s, t, hs, ?_, hrt⟩
  by_contra hsr
  have hsr' : r < s := not_le.1 hsr
  rcases hs.left_maximal with h0 | hmax
  · rw [h0] at hsr'
    exact (not_lt.2 zero_le) hsr'
  · obtain ⟨q, hq, hqv⟩ := hmax r hsr'
    exact hqv (hcon q ⟨hq.1.le, hq.2.trans hs.lt⟩)

/-- **Every vertex time lies in a complete holding interval** (GMS
`hasCompleteCollapsedHoldingIntervals_of_inputs`). -/
theorem hasCompleteHoldingIntervals_of_rightRegular (hreg : RightRegular x)
    (hcut : AvoidsFiniteSetsNearInfinityTimes x) (hleave : LeavesEveryVertex x) :
    HasCompleteHoldingIntervals x := by
  intro r v hr
  obtain ⟨t, w, hrt, hcon, hw, hwv⟩ := exists_exit_of_rightRegular hreg hcut hleave hr
  obtain ⟨s, hs⟩ := exists_isHoldingInterval_of_leftVertexConstant hreg ⟨r, hrt, hcon⟩ hw
    (Ne.symm hwv)
  refine ⟨w, s, t, hs, ?_, hrt⟩
  by_contra hsr
  have hsr' : r < s := not_le.1 hsr
  rcases hs.left_maximal with h0 | hmax
  · rw [h0] at hsr'
    exact (not_lt.2 zero_le) hsr'
  · obtain ⟨q, hq, hqv⟩ := hmax r hsr'
    exact hqv (hcon q ⟨hq.1.le, hq.2.trans hs.lt⟩)

/-- **Holding intervals form chains** when the trajectory is left-constant before every positive vertex
time ([GS25, Lemma 3.13]; blueprint W2 (G3)). -/
theorem holdingIntervalsChain_of_leftVertexConstant (hreg : RightRegular x)
    (hleft : ∀ t : ℝ≥0, 0 < t → (∃ v, x t = some v) → LeftVertexConstant x t) :
    HoldingIntervalsChain x := by
  intro v w s t h hs
  obtain ⟨u, s₀, hs₀, hu⟩ := hleft s hs ⟨v, h.left_eq_some⟩
  have huv : u ≠ v := by
    rintro rfl
    rcases h.left_maximal with h0 | hmax
    · exact hs.ne' h0
    · obtain ⟨q, hq, hqv⟩ := hmax s₀ hs₀
      exact hqv (hu q ⟨hq.1.le, hq.2⟩)
  obtain ⟨s', hs'⟩ :=
    exists_isHoldingInterval_of_leftVertexConstant hreg ⟨s₀, hs₀, hu⟩ h.left_eq_some huv
  exact ⟨u, s', hs'⟩

end Existence

end ParameterizedWalk
