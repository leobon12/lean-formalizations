import ParameterizedWalk.Walk.NoSkip
import ParameterizedWalk.Path.HoldingIntervals

/-!
# Regularity of the paths of the reflected walk: dyadic events and their consequences

The path properties of [GS25, Lemmas 3.11–3.13] quantify over all real times, so they are not events of the cylinder σ-field.
Here each is reduced, for right-regular paths, to a measurable event about the dyadic times:

* `exitEvent`: every sojourn started at a dyadic time ends with a jump to a vertex;
* `altEvent`: for each vertex `y` and horizon `n`, the number of passages from `y` to the rest along the dyadic grid of level `k`
  is bounded in `k` (the content of [GS25, Lemma 3.11(1)]);
* `sepEvent G`: [GS25, Lemma 3.12] at dyadic times.

The deterministic consequences, for a right-regular path:

* `forall_exit_of_mem_exitEvent`: every sojourn ends with a jump to a vertex (input of `hasCompleteHoldingIntervals_of_forall_exit`);
* `avoidsFiniteSets_of_mem`: [GS25, Lemma 3.11(2)] (with the right-continuity at `∞`, in both directions);
* `exists_mem_Icc_of_mem_sepEvent`: [GS25, Lemma 3.12] at all times;
* `leftVertexConstant_of_mem`: [GS25, Lemma 3.13].
-/

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal
open Classical

universe u

namespace ParameterizedWalk

open ReflectedWalk

variable {V : Type u}

section Dyadic

lemma dyadicTime_refine (k d j : ℕ) : dyadicTime k j = dyadicTime (k + d) (j * 2 ^ d) := by
  simp only [dyadicTime]
  have h2 : (2 : ℝ≥0) ^ k ≠ 0 := by positivity
  have h3 : (2 : ℝ≥0) ^ d ≠ 0 := by positivity
  rw [pow_add]
  push_cast
  field_simp

lemma dyadicTime_lt_iff {k i j : ℕ} : dyadicTime k i < dyadicTime k j ↔ i < j := by
  have h2 : (0 : ℝ≥0) < 2 ^ k := by positivity
  simp only [dyadicTime]
  rw [div_lt_div_iff_of_pos_right h2]
  exact Nat.cast_lt

lemma dyadicTime_le_iff {k i j : ℕ} : dyadicTime k i ≤ dyadicTime k j ↔ i ≤ j := by
  rw [← not_lt, dyadicTime_lt_iff, not_lt]

/-- A dyadic time of level `k₀` is a dyadic time of every level `k ≥ k₀`. -/
lemma exists_dyadicTime_eq_of_le {k₀ k : ℕ} (h : k₀ ≤ k) (j₀ : ℕ) : ∃ j, dyadicTime k₀ j₀ = dyadicTime k j := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
  exact ⟨_, dyadicTime_refine k₀ d j₀⟩

end Dyadic

section Events

/-- Every sojourn started at a dyadic time ends with a jump to a vertex: there are `w ≠ v` and a dyadic time `r` such that on the
dyadic times of `[q, r]` the path first equals `v` and then `w`. -/
def exitEvent : Set (Trajectory V) :=
  {γ | ∀ k j v, γ (dyadicTime k j) = some v → ∃ w, w ≠ v ∧ ∃ k' j', dyadicTime k j < dyadicTime k' j' ∧
    γ (dyadicTime k' j') = some w ∧ ∀ k₁ j₁ k₂ j₂, dyadicTime k j ≤ dyadicTime k₁ j₁ → dyadicTime k₁ j₁ ≤ dyadicTime k₂ j₂ →
      dyadicTime k₂ j₂ ≤ dyadicTime k' j' →
      (γ (dyadicTime k₁ j₁) = some v ∨ γ (dyadicTime k₁ j₁) = some w) ∧
        (γ (dyadicTime k₁ j₁) = some w → γ (dyadicTime k₂ j₂) = some w)}

/-- The number of passages from `y` to the rest along the dyadic grid of level `k`, before the horizon `n`. -/
noncomputable def altCount (y : V) (n k : ℕ) (γ : Trajectory V) : ℕ :=
  ((Finset.range (n * 2 ^ k)).filter fun j => γ (dyadicTime k j) = some y ∧ γ (dyadicTime k (j + 1)) ≠ some y).card

/-- For each vertex and horizon, the numbers of passages are bounded in the level of the grid. -/
def altEvent : Set (Trajectory V) := {γ | ∀ (y : V) (n : ℕ), ∃ M, ∀ k, altCount y n k γ ≤ M}

/-- [GS25, Lemma 3.12] at dyadic times. -/
def sepEvent (G : ConductanceGraph V) : Set (Trajectory V) :=
  {γ | ∀ k j k' j' x y (S : Finset V), dyadicTime k j < dyadicTime k' j' →
    (∀ w : G.toSimpleGraph.Walk x y, ∃ z ∈ w.support, z ∈ S) → γ (dyadicTime k j) = some x →
    γ (dyadicTime k' j') = some y →
    ∃ k₁ j₁, dyadicTime k j ≤ dyadicTime k₁ j₁ ∧ dyadicTime k₁ j₁ ≤ dyadicTime k' j' ∧
      γ (dyadicTime k₁ j₁) ∈ some '' (↑S : Set V)}

variable [MeasurableSpace V] [Countable V] [MeasurableSingletonClass V]

omit [MeasurableSpace V] [Countable V] [MeasurableSingletonClass V] in
private lemma measurable_eq_some (t : ℝ≥0) (v : V) : Measurable fun γ : Trajectory V => γ t = some v :=
  measurableSet_setOf.1 ((measurable_pi_apply t) (measurableSet_singleton _))

omit [MeasurableSpace V] [MeasurableSingletonClass V] in
private lemma measurable_mem_some (t : ℝ≥0) (S : Set V) : Measurable fun γ : Trajectory V => γ t ∈ some '' S :=
  measurableSet_setOf.1 ((measurable_pi_apply t) (Set.to_countable (some '' S)).measurableSet)

omit [MeasurableSpace V] [MeasurableSingletonClass V] in
lemma measurableSet_exitEvent : MeasurableSet (exitEvent (V := V)) := by
  refine measurableSet_setOf.2 ?_
  refine Measurable.forall fun k => Measurable.forall fun j => Measurable.forall fun v => ?_
  refine (measurable_eq_some _ v).imp ?_
  refine Measurable.exists fun w => measurable_const.and ?_
  refine Measurable.exists fun k' => Measurable.exists fun j' => measurable_const.and
    ((measurable_eq_some _ w).and ?_)
  refine Measurable.forall fun k₁ => Measurable.forall fun j₁ => Measurable.forall fun k₂ => Measurable.forall fun j₂ => ?_
  refine measurable_const.imp (measurable_const.imp (measurable_const.imp ?_))
  exact ((measurable_eq_some _ v).or (measurable_eq_some _ w)).and
    ((measurable_eq_some _ w).imp (measurable_eq_some _ w))

omit [MeasurableSpace V] [Countable V] [MeasurableSingletonClass V] in
lemma measurable_altCount (y : V) (n k : ℕ) : Measurable (altCount (V := V) y n k) := by
  have heq : altCount (V := V) y n k = fun γ => ∑ j ∈ Finset.range (n * 2 ^ k),
      if γ (dyadicTime k j) = some y ∧ γ (dyadicTime k (j + 1)) ≠ some y then 1 else 0 := by
    funext γ
    rw [altCount, Finset.card_filter]
  rw [heq]
  refine Finset.measurable_sum _ fun j _ => Measurable.ite ?_ measurable_const measurable_const
  exact measurableSet_setOf.2 ((measurable_eq_some _ y).and (measurable_eq_some _ y).not)

omit [MeasurableSpace V] [MeasurableSingletonClass V] in
lemma measurableSet_altEvent : MeasurableSet (altEvent (V := V)) := by
  refine measurableSet_setOf.2 ?_
  refine Measurable.forall fun y => Measurable.forall fun n => Measurable.exists fun M => Measurable.forall fun k => ?_
  exact measurableSet_setOf.1 ((measurable_altCount y n k) measurableSet_Iic)

omit [MeasurableSpace V] [MeasurableSingletonClass V] in
lemma measurableSet_sepEvent (G : ConductanceGraph V) : MeasurableSet (sepEvent G) := by
  refine measurableSet_setOf.2 ?_
  refine Measurable.forall fun k => Measurable.forall fun j => Measurable.forall fun k' => Measurable.forall fun j' => ?_
  refine Measurable.forall fun x => Measurable.forall fun y => Measurable.forall fun S => ?_
  refine measurable_const.imp (measurable_const.imp ((measurable_eq_some _ x).imp ((measurable_eq_some _ y).imp ?_)))
  refine Measurable.exists fun k₁ => Measurable.exists fun j₁ => measurable_const.and (measurable_const.and ?_)
  exact measurable_mem_some _ _

end Events

section Deterministic

variable {γ : Trajectory V}

/-- A dyadic time just after a time `r` with a vertex value, with the same value. -/
lemma exists_dyadic_right_of_some (hreg : RightRegular γ) {r b : ℝ≥0} (hrb : r < b) {v : V} (hr : γ r = some v) :
    ∃ k j, r < dyadicTime k j ∧ dyadicTime k j < b ∧ γ (dyadicTime k j) = some v := by
  obtain ⟨ε, hε, hc⟩ := hreg.1 r ⟨v, hr⟩
  obtain ⟨k, j, h1, h2⟩ := exists_dyadicTime_mem_Ioo (lt_min hrb (lt_add_of_pos_right r hε))
  refine ⟨k, j, h1, h2.trans_le (min_le_left _ _), ?_⟩
  rw [hc _ ⟨h1.le, h2.trans_le (min_le_right _ _)⟩, hr]

/-- A dyadic time just after a time `r` with a value different from `v`, also with a value different from `v`. -/
lemma exists_dyadic_right_of_ne (hreg : RightRegular γ) {r b : ℝ≥0} (hrb : r < b) {v : V} (hr : γ r ≠ some v) :
    ∃ k j, r < dyadicTime k j ∧ dyadicTime k j < b ∧ γ (dyadicTime k j) ≠ some v := by
  cases hγ : γ r with
  | some u =>
    obtain ⟨k, j, h1, h2, h3⟩ := exists_dyadic_right_of_some hreg hrb hγ
    refine ⟨k, j, h1, h2, ?_⟩
    rw [h3, ← hγ]
    exact hr
  | none =>
    obtain ⟨ε, hε, hc⟩ := hreg.2 r hγ v
    obtain ⟨k, j, h1, h2⟩ := exists_dyadicTime_mem_Ioo (lt_min hrb (lt_add_of_pos_right r hε))
    exact ⟨k, j, h1, h2.trans_le (min_le_left _ _), hc _ ⟨h1, h2.trans_le (min_le_right _ _)⟩⟩

/-- Discrete intermediate value: along the grid, a path at `v` at `i` and not at `v` at `l > i` has a passage in between. -/
lemma exists_passage {k i l : ℕ} {v : V} (hi : γ (dyadicTime k i) = some v) (hil : i < l)
    (hl : γ (dyadicTime k l) ≠ some v) :
    ∃ m, i ≤ m ∧ m < l ∧ γ (dyadicTime k m) = some v ∧ γ (dyadicTime k (m + 1)) ≠ some v := by
  induction l, hil using Nat.le_induction with
  | base => exact ⟨i, le_rfl, Nat.lt_succ_self i, hi, hl⟩
  | succ l hil ih =>
    by_cases hlv : γ (dyadicTime k l) = some v
    · exact ⟨l, by omega, Nat.lt_succ_self l, hlv, hl⟩
    · obtain ⟨m, h1, h2, h3, h4⟩ := ih hlv
      exact ⟨m, h1, by omega, h3, h4⟩

/-- **The key alternation lemma.** On a right-regular path in `altEvent`, if the visits to `v` accumulate at `t > 0` from the left, then
the path is constant `v` on a left neighbourhood of `t`. -/
theorem exists_left_const_of_accumulate (hreg : RightRegular γ) (halt : γ ∈ altEvent) {t : ℝ≥0} {v : V}
    (htpos : 0 < t) (hacc : ∀ s < t, ∃ r ∈ Ico s t, γ r = some v) : ∃ s < t, ∀ r ∈ Ico s t, γ r = some v := by
  by_contra hcon
  push Not at hcon
  obtain ⟨n, hn⟩ := exists_nat_ge t
  obtain ⟨M, hM⟩ := halt v n
  -- passages after `s`, counted
  have hcount : ∀ m : ℕ, ∀ s < t, ∃ K, ∀ k, K ≤ k → m ≤ ((Finset.range (n * 2 ^ k)).filter fun j =>
      s ≤ dyadicTime k j ∧ dyadicTime k (j + 1) < t ∧ γ (dyadicTime k j) = some v ∧
        γ (dyadicTime k (j + 1)) ≠ some v).card := by
    intro m
    induction m with
    | zero => exact fun s _ => ⟨0, fun _ _ => Nat.zero_le _⟩
    | succ m ih =>
      intro s hs
      obtain ⟨r₁, ⟨hr₁s, hr₁t⟩, hr₁⟩ := hacc s hs
      obtain ⟨k₁, j₁, ha1, ha2, ha3⟩ := exists_dyadic_right_of_some hreg hr₁t hr₁
      obtain ⟨r₂, ⟨hr₂a, hr₂t⟩, hr₂⟩ := hcon _ ha2
      obtain ⟨k₂, j₂, hb1, hb2, hb3⟩ := exists_dyadic_right_of_ne hreg hr₂t hr₂
      obtain ⟨K, hK⟩ := ih (dyadicTime k₂ j₂) hb2
      refine ⟨max K (max k₁ k₂), fun k hk => ?_⟩
      obtain ⟨i, hi⟩ := exists_dyadicTime_eq_of_le ((le_max_left _ _).trans ((le_max_right _ _).trans hk)) j₁
      obtain ⟨l, hl⟩ := exists_dyadicTime_eq_of_le ((le_max_right _ _).trans ((le_max_right _ _).trans hk)) j₂
      have hil : i < l := by
        rw [← dyadicTime_lt_iff (k := k), ← hi, ← hl]
        exact lt_of_le_of_lt hr₂a hb1
      rw [hi] at ha3 ha1
      rw [hl] at hb3 hb2
      obtain ⟨p, hp1, hp2, hp3, hp4⟩ := exists_passage ha3 hil hb3
      have hIH := hK k ((le_max_left _ _).trans hk)
      rw [hl] at hIH
      have hpN : p < n * 2 ^ k := by
        have hlt : dyadicTime k l < dyadicTime k (n * 2 ^ k) := by
          rw [show dyadicTime k (n * 2 ^ k) = n by
            simp only [dyadicTime]
            push_cast
            field_simp]
          exact lt_of_lt_of_le hb2 hn
        exact hp2.trans (dyadicTime_lt_iff.1 hlt)
      have hsub : insert p ((Finset.range (n * 2 ^ k)).filter fun j => dyadicTime k l ≤ dyadicTime k j ∧
          dyadicTime k (j + 1) < t ∧ γ (dyadicTime k j) = some v ∧ γ (dyadicTime k (j + 1)) ≠ some v) ⊆
          (Finset.range (n * 2 ^ k)).filter fun j => s ≤ dyadicTime k j ∧ dyadicTime k (j + 1) < t ∧
            γ (dyadicTime k j) = some v ∧ γ (dyadicTime k (j + 1)) ≠ some v := by
        intro j hj
        rcases Finset.mem_insert.mp hj with rfl | hj
        · refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hpN, ?_, ?_, hp3, hp4⟩
          · exact hr₁s.trans (ha1.le.trans (dyadicTime_le_iff.2 hp1))
          · exact lt_of_le_of_lt (dyadicTime_le_iff.2 hp2) hb2
        · obtain ⟨hj1, hj2, hj3⟩ := Finset.mem_filter.mp hj
          refine Finset.mem_filter.mpr ⟨hj1, ?_, hj3⟩
          refine hr₁s.trans ?_
          exact ha1.le.trans ((dyadicTime_le_iff.2 hil.le).trans hj2)
      have hnotin : p ∉ (Finset.range (n * 2 ^ k)).filter fun j => dyadicTime k l ≤ dyadicTime k j ∧
          dyadicTime k (j + 1) < t ∧ γ (dyadicTime k j) = some v ∧ γ (dyadicTime k (j + 1)) ≠ some v := by
        intro hp
        have := (Finset.mem_filter.mp hp).2.1
        exact absurd (dyadicTime_le_iff.1 this) (by omega)
      have hins := Finset.card_insert_of_notMem hnotin
      have hcard := Finset.card_le_card hsub
      omega
  -- contradiction with the bound
  obtain ⟨K, hK⟩ := hcount (M + 1) 0 htpos
  have hle := hK K le_rfl
  have hsub : ((Finset.range (n * 2 ^ K)).filter fun j => (0 : ℝ≥0) ≤ dyadicTime K j ∧ dyadicTime K (j + 1) < t ∧
      γ (dyadicTime K j) = some v ∧ γ (dyadicTime K (j + 1)) ≠ some v) ⊆
      (Finset.range (n * 2 ^ K)).filter fun j => γ (dyadicTime K j) = some v ∧ γ (dyadicTime K (j + 1)) ≠ some v :=
    Finset.monotone_filter_right _ fun j _ h => h.2.2
  have := (Finset.card_le_card hsub).trans (hM K)
  omega

/-- **Every sojourn started at a dyadic time ends with a jump to a vertex**, on a right-regular path in `exitEvent`. -/
theorem exists_exit_of_dyadic (hreg : RightRegular γ) (hexit : γ ∈ exitEvent) {k j : ℕ} {v : V}
    (hq : γ (dyadicTime k j) = some v) :
    ∃ t w, dyadicTime k j < t ∧ (∀ s ∈ Ico (dyadicTime k j) t, γ s = some v) ∧ γ t = some w ∧ w ≠ v := by
  obtain ⟨w, hwv, k', j', hqr, hr, hcond⟩ := hexit k j v hq
  set q := dyadicTime k j with hqdef
  set r' := dyadicTime k' j' with hr'def
  -- the supremum of the dyadic times of `[q, r']` at `v`
  set D : Set ℝ≥0 := {d | ∃ k₁ j₁, d = dyadicTime k₁ j₁ ∧ q ≤ d ∧ d ≤ r' ∧ γ d = some v} with hD
  have hDne : D.Nonempty := ⟨q, k, j, rfl, le_rfl, hqr.le, hq⟩
  have hDbdd : BddAbove D := ⟨r', fun d ⟨_, _, _, _, h, _⟩ => h⟩
  set e := sSup D with he
  have hler : e ≤ r' := csSup_le hDne fun d ⟨_, _, _, _, h, _⟩ => h
  have hbefore : ∀ k₁ j₁, q ≤ dyadicTime k₁ j₁ → dyadicTime k₁ j₁ < e → γ (dyadicTime k₁ j₁) = some v := by
    intro k₁ j₁ h1 h2
    obtain ⟨d, ⟨k₂, j₂, rfl, hd1, hd2, hd3⟩, hd⟩ := exists_lt_of_lt_csSup hDne h2
    obtain ⟨hor, hmono⟩ := hcond k₁ j₁ k₂ j₂ h1 hd.le hd2
    rcases hor with h | h
    · exact h
    · have := hmono h
      rw [hd3] at this
      exact absurd (Option.some.inj this) (Ne.symm hwv)
  have hafter : ∀ k₁ j₁, e < dyadicTime k₁ j₁ → dyadicTime k₁ j₁ ≤ r' → γ (dyadicTime k₁ j₁) = some w := by
    intro k₁ j₁ h1 h2
    have hqd : q ≤ dyadicTime k₁ j₁ := (le_csSup hDbdd ⟨k, j, rfl, le_rfl, hqr.le, hq⟩).trans h1.le
    obtain ⟨hor, -⟩ := hcond k₁ j₁ k' j' hqd h2 le_rfl
    rcases hor with h | h
    · exact absurd (le_csSup hDbdd ⟨k₁, j₁, rfl, hqd, h2, h⟩) (not_le.mpr h1)
    · exact h
  have hqe : q < e := by
    obtain ⟨k₁, j₁, h1, h2, h3⟩ := exists_dyadic_right_of_some hreg hqr hq
    exact lt_of_lt_of_le h1 (le_csSup hDbdd ⟨k₁, j₁, rfl, h1.le, h2.le, h3⟩)
  refine ⟨e, w, hqe, fun s hs => ?_, ?_, hwv⟩
  · by_contra hne
    obtain ⟨k₁, j₁, h1, h2, h3⟩ := exists_dyadic_right_of_ne hreg hs.2 hne
    exact h3 (hbefore k₁ j₁ (hs.1.trans h1.le) h2)
  · rcases hler.lt_or_eq with hlt | heq
    · by_contra hne
      obtain ⟨k₁, j₁, h1, h2, h3⟩ := exists_dyadic_right_of_ne hreg hlt hne
      exact h3 (hafter k₁ j₁ h1 h2.le)
    · rw [heq]
      exact hr

/-- **Every sojourn ends with a jump to a vertex**, on a right-regular path in `exitEvent`; the input of
`hasCompleteHoldingIntervals_of_forall_exit`. -/
theorem forall_exit_of_mem_exitEvent (hreg : RightRegular γ) (hexit : γ ∈ exitEvent) (r : ℝ≥0) (v : V) (hr : γ r = some v) :
    ∃ t w, r < t ∧ (∀ q ∈ Ico r t, γ q = some v) ∧ γ t = some w ∧ w ≠ v := by
  obtain ⟨ε, hε, hc⟩ := hreg.1 r ⟨v, hr⟩
  obtain ⟨k, j, h1, h2⟩ := exists_dyadicTime_mem_Ioo (lt_add_of_pos_right r hε)
  have hq : γ (dyadicTime k j) = some v := by rw [hc _ ⟨h1.le, h2⟩, hr]
  obtain ⟨t, w, htq, hcon, hw, hwv⟩ := exists_exit_of_dyadic hreg hexit hq
  refine ⟨t, w, h1.trans htq, fun s hs => ?_, hw, hwv⟩
  rcases lt_or_ge s (dyadicTime k j) with hsq | hsq
  · rw [hc s ⟨hs.1, hsq.trans h2⟩, hr]
  · exact hcon s ⟨hsq, hs.2⟩

/-- **[GS25, Lemma 3.11(2)]**, together with the right-continuity at `∞`: at an `∞`-time the path avoids every finite set on a
neighbourhood. -/
theorem avoidsFiniteSets_of_mem (hreg : RightRegular γ) (hexit : γ ∈ exitEvent) (halt : γ ∈ altEvent) :
    AvoidsFiniteSetsNearInfinityTimes γ := by
  intro t ht K
  have hone : ∀ y ∈ K, ∀ᶠ s in 𝓝 t, γ s ≠ some y := by
    intro y _
    rw [← nhdsLT_sup_nhdsGE t, eventually_sup]
    refine ⟨?_, ?_⟩
    · by_cases htpos : 0 < t
      · by_contra hfreq
        rw [not_eventually] at hfreq
        simp only [not_not] at hfreq
        have hacc : ∀ s < t, ∃ r ∈ Ico s t, γ r = some y := by
          intro s hs
          obtain ⟨r, hr1, hr2⟩ := (hfreq.and_eventually (Ioo_mem_nhdsLT hs)).exists
          exact ⟨r, ⟨hr2.1.le, hr2.2⟩, hr1⟩
        obtain ⟨s, hst, hcon⟩ := exists_left_const_of_accumulate hreg halt htpos hacc
        obtain ⟨t', w, hrt, hc', hw, hwv⟩ := forall_exit_of_mem_exitEvent hreg hexit s y (hcon s ⟨le_rfl, hst⟩)
        rcases lt_trichotomy t' t with hlt | heq | hgt
        · rw [hcon t' ⟨hrt.le, hlt⟩] at hw
          exact hwv (Option.some.inj hw).symm
        · rw [heq, ht] at hw
          exact absurd hw (by simp)
        · rw [hc' t ⟨hst.le, hgt⟩] at ht
          exact absurd ht (by simp)
      · have ht0 : t = 0 := le_antisymm (not_lt.mp htpos) zero_le
        rw [ht0]
        filter_upwards [self_mem_nhdsWithin] with s hs
        exact absurd (mem_Iio.mp hs) (not_lt.mpr zero_le)
    · obtain ⟨ε, hε, hc⟩ := hreg.2 t ht y
      have hmem : Ico t (t + ε) ∈ 𝓝[≥] t := Ico_mem_nhdsGE (lt_add_of_pos_right t hε)
      filter_upwards [hmem] with s hs
      rcases hs.1.eq_or_lt with heq | hlt
      · rw [← heq, ht]
        simp
      · exact hc s ⟨hlt, hs.2⟩
  have hall := (Finset.eventually_all K).2 hone
  filter_upwards [hall] with s hs
  rintro ⟨y, hy, hyv⟩
  exact hs y (Finset.mem_coe.mp hy) hyv.symm

/-- **[GS25, Lemma 3.12]** on a right-regular path in `sepEvent G`: if `γ s = x`, `γ t = y`, `s < t`, and every path from `x` to `y`
meets the finite set `S`, then `γ u ∈ S` for some `u ∈ [s, t]`. -/
theorem exists_mem_Icc_of_mem_sepEvent {G : ConductanceGraph V} (hreg : RightRegular γ) (hsep : γ ∈ sepEvent G) {s t : ℝ≥0}
    (hst : s < t) {x y : V} (hx : γ s = some x) (hy : γ t = some y) {S : Finset V}
    (hS : ∀ w : G.toSimpleGraph.Walk x y, ∃ z ∈ w.support, z ∈ S) : ∃ u ∈ Icc s t, γ u ∈ some '' (↑S : Set V) := by
  obtain ⟨k, j, h1, h2, h3⟩ := exists_dyadic_right_of_some hreg hst hx
  obtain ⟨ε, hε, hc⟩ := hreg.1 t ⟨y, hy⟩
  obtain ⟨k', j', h4, h5⟩ := exists_dyadicTime_mem_Ioo (lt_add_of_pos_right t hε)
  have h6 : γ (dyadicTime k' j') = some y := by rw [hc _ ⟨h4.le, h5⟩, hy]
  obtain ⟨k₁, j₁, h7, h8, h9⟩ := hsep k j k' j' x y S (h2.trans h4) hS h3 h6
  rcases le_or_gt (dyadicTime k₁ j₁) t with hle | hgt
  · exact ⟨_, ⟨h1.le.trans h7, hle⟩, h9⟩
  · refine ⟨t, ⟨hst.le, le_rfl⟩, ?_⟩
    rw [hc (dyadicTime k₁ j₁) ⟨hgt.le, h8.trans_lt h5⟩] at h9
    exact h9

/-- A walk from `x ≠ y` to `y` contains a neighbour of `y`. -/
lemma exists_adj_end_mem_support {G : ConductanceGraph V} {y : V} :
    ∀ {x : V} (_ : x ≠ y) (w : G.toSimpleGraph.Walk x y), ∃ z ∈ w.support, G.Adj y z
  | _, hxy, .nil => absurd rfl hxy
  | x, _, .cons (v := u) h p => by
    by_cases huy : u = y
    · subst huy
      exact ⟨x, by rw [SimpleGraph.Walk.support_cons]; exact List.mem_cons_self, G.adj_symm h⟩
    · obtain ⟨z, hz, hzy⟩ := exists_adj_end_mem_support huy p
      exact ⟨z, by rw [SimpleGraph.Walk.support_cons]; exact List.mem_cons_of_mem _ hz, hzy⟩

/-- **[GS25, Lemma 3.13].** On a right-regular path in `altEvent` and `sepEvent G`, with vertices at all dyadic times, if `G` is locally
finite at `y = γ t`, `t > 0`, then the path is constant at a vertex on a left neighbourhood of `t`. -/
theorem leftVertexConstant_of_mem {G : ConductanceGraph V} (hreg : RightRegular γ) (halt : γ ∈ altEvent) (hsep : γ ∈ sepEvent G)
    (hdense : ∀ k j, ∃ v, γ (dyadicTime k j) = some v) {t : ℝ≥0} (htpos : 0 < t) {y : V} (hy : γ t = some y)
    (hlf : {z | G.Adj y z}.Finite) : LeftVertexConstant γ t := by
  by_cases hc : ∃ s < t, ∀ r ∈ Ico s t, γ r = some y
  · obtain ⟨s, hs, hcon⟩ := hc
    exact ⟨y, s, hs, hcon⟩
  push Not at hc
  set S : Finset V := hlf.toFinset with hS
  have hSmem : ∀ z, z ∈ S ↔ G.Adj y z := fun z => by simp [hS]
  have hyS : y ∉ S := fun h => G.adj_irrefl y ((hSmem y).1 h)
  obtain ⟨ε, hε, hconst⟩ := hreg.1 t ⟨y, hy⟩
  -- the neighbours of `y` are visited just before `t`
  have hvisit : ∀ s < t, ∃ u ∈ Ico s t, γ u ∈ some '' (↑S : Set V) := by
    intro s hs
    obtain ⟨r, ⟨hr1, hr2⟩, hr3⟩ := hc s hs
    obtain ⟨k, j, h1, h2, h3⟩ := exists_dyadic_right_of_ne hreg hr2 hr3
    obtain ⟨x, hx⟩ := hdense k j
    have hxy : x ≠ y := fun e => h3 (by rw [hx, e])
    obtain ⟨k', j', h4, h5⟩ := exists_dyadicTime_mem_Ioo (lt_add_of_pos_right t hε)
    have h6 : γ (dyadicTime k' j') = some y := by rw [hconst _ ⟨h4.le, h5⟩, hy]
    obtain ⟨k₁, j₁, h7, h8, h9⟩ := hsep k j k' j' x y S (h2.trans h4)
      (fun w => by
        obtain ⟨z, hz, hzy⟩ := exists_adj_end_mem_support hxy w
        exact ⟨z, hz, (hSmem z).2 hzy⟩) hx h6
    refine ⟨_, ⟨(hr1.trans h1.le).trans h7, ?_⟩, h9⟩
    by_contra hge
    rw [hconst _ ⟨not_lt.mp hge, h8.trans_lt h5⟩, hy] at h9
    obtain ⟨z, hz, hzv⟩ := h9
    exact hyS (by rw [← Option.some.inj hzv]; exact Finset.mem_coe.mp hz)
  -- one neighbour is visited arbitrarily close to `t`
  obtain ⟨v, hacc⟩ : ∃ v, ∀ s < t, ∃ r ∈ Ico s t, γ r = some v := by
    by_contra hno
    push Not at hno
    choose! g hg hg' using hno
    have hsup : S.sup g < t := (Finset.sup_lt_iff (by simpa [bot_eq_zero] using htpos)).2 fun v _ => hg v
    obtain ⟨u, ⟨hu1, hu2⟩, z, hz, hzv⟩ := hvisit _ hsup
    exact hg' z u ⟨(Finset.le_sup (Finset.mem_coe.mp hz)).trans hu1, hu2⟩ hzv.symm
  obtain ⟨s, hs, hcon⟩ := exists_left_const_of_accumulate hreg halt htpos hacc
  exact ⟨v, s, hs, hcon⟩

end Deterministic

end ParameterizedWalk
