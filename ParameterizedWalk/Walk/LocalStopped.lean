import ParameterizedWalk.Walk.LocalRenewal

/-!
# The walk stopped at the first visit to the complement of a set (PW-WP3C)

For `S ⊆ V`, let `T` be the hitting time of `Sᶜ`. The stopped trajectory `t ↦ γ(t ∧ T)` is not a cylinder-measurable functional
of `γ` (`T` is not); `walkStoppedAt S t γ` is a cylinder-measurable functional (`measurable_stoppedAt`) of dyadic coordinates, which on
right regular trajectories is described by (`stoppedAt_eq_some_of_mem`, `stoppedAt_eq_some_of_notMem`):

* for `v ∈ S`: `walkStoppedAt S t γ = v` iff `γ` has not visited `Sᶜ` by time `t` and `γ t = v`;
* for `v ∉ S`: `walkStoppedAt S t γ = v` iff the first visit to `Sᶜ` takes place by time `t`, is attained, and is at `v`;

and is `∞` otherwise. Further: `stoppedAt_shift` (behaviour under the shift), `stoppedAt_of_lt_hitT`, `stoppedAt_of_hitT_le` (it is
`γ(t ∧ T)`), and `stoppedOccupation` (`∫_0^∞ e^{-λ t} 1_{walkStoppedAt S t γ = v} dt`, cylinder-measurable in `γ`, by the joint
measurability `measurableSet_stoppedJoint`).
-/

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal

universe u

namespace ParameterizedWalk

open ReflectedWalk

variable {V : Type u} {S : Set V} {γ : Trajectory V}

/-- `γ` has visited `Sᶜ` by time `s`, read off `γ s` and the dyadic times before `s`. -/
def DeadBy (S : Set V) (s : ℝ≥0) (γ : Trajectory V) : Prop :=
  γ s ∈ some '' Sᶜ ∨ ∃ k j, dyadicTime k j < s ∧ γ (dyadicTime k j) ∈ some '' Sᶜ

/-- The first visit of `γ` to `Sᶜ` is attained, at `p`, read off the dyadic times: `p` is visited at a dyadic time before which
`p` is the only vertex of `Sᶜ` seen at dyadic times. -/
def StopsAt (S : Set V) (p : V) (γ : Trajectory V) : Prop :=
  ∃ k j, γ (dyadicTime k j) = some p ∧ ∀ k' j', dyadicTime k' j' < dyadicTime k j →
    γ (dyadicTime k' j') ∈ some '' Sᶜ → γ (dyadicTime k' j') = some p

open Classical in
/-- **The cylinder-measurable stopped trajectory.** -/
noncomputable def walkStoppedAt (S : Set V) (s : ℝ≥0) (γ : Trajectory V) : Option V :=
  if DeadBy S s γ then (if h : ∃ p, p ∉ S ∧ StopsAt S p γ then some h.choose else none) else γ s

lemma StopsAt.unique {p p₁ : V} (hp : p ∉ S) (hp₁ : p₁ ∉ S) (h : StopsAt S p γ) (h₁ : StopsAt S p₁ γ) : p = p₁ := by
  obtain ⟨k, j, h2, h3⟩ := h
  obtain ⟨k₁, j₁, h4, h5⟩ := h₁
  rcases lt_trichotomy (dyadicTime k j) (dyadicTime k₁ j₁) with hlt | heq | hlt
  · have := h5 k j hlt ⟨p, hp, h2.symm⟩
    rw [h2] at this
    exact Option.some.inj this
  · rw [heq, h4] at h2
    exact (Option.some.inj h2).symm
  · have := h3 k₁ j₁ hlt ⟨p₁, hp₁, h4.symm⟩
    rw [h4] at this
    exact (Option.some.inj this).symm

theorem stoppedAt_eq_some_iff {s : ℝ≥0} {v : V} : walkStoppedAt S s γ = some v ↔
    (v ∈ S ∧ ¬ DeadBy S s γ ∧ γ s = some v) ∨ (v ∉ S ∧ DeadBy S s γ ∧ StopsAt S v γ) := by
  classical
  unfold walkStoppedAt
  by_cases hd : DeadBy S s γ
  · simp only [hd, ↓reduceIte, not_true_eq_false, false_and, and_false, false_or, true_and]
    by_cases h : ∃ p, p ∉ S ∧ StopsAt S p γ
    · rw [dite_eq_left_of_eq_true (eq_true h)]
      constructor
      · intro heq
        have hv : h.choose = v := Option.some.inj heq
        exact ⟨hv ▸ h.choose_spec.1, hv ▸ h.choose_spec.2⟩
      · rintro ⟨hv, hs⟩
        rw [StopsAt.unique h.choose_spec.1 hv h.choose_spec.2 hs]
    · rw [dite_eq_right_of_eq_false (eq_false h)]
      constructor
      · intro heq
        exact absurd heq (by simp)
      · rintro ⟨hv, hs⟩
        exact absurd ⟨v, hv, hs⟩ h
  · simp only [hd, ↓reduceIte, not_false_eq_true, true_and, false_and, and_false, or_false]
    constructor
    · intro heq
      refine ⟨?_, heq⟩
      by_contra hv
      exact hd (Or.inl ⟨v, hv, heq.symm⟩)
    · exact fun h => h.2

/-! ## Measurability -/

section Measurable

lemma measurableSet_preimage_eval (t : ℝ≥0) (A : Set (Option V)) :
    MeasurableSet ((fun γ : Trajectory V => γ t) ⁻¹' A) :=
  measurable_pi_apply t (Theorem16.measurableSet_option A)

variable [Countable V]

omit [Countable V] in
lemma measurableSet_deadBy (S : Set V) (s : ℝ≥0) : MeasurableSet {γ : Trajectory V | DeadBy S s γ} := by
  have h : {γ : Trajectory V | DeadBy S s γ} = (fun γ : Trajectory V => γ s) ⁻¹' (some '' Sᶜ) ∪
      ⋃ k : ℕ, ⋃ j : {j : ℕ // dyadicTime k j < s},
        (fun γ : Trajectory V => γ (dyadicTime k j.1)) ⁻¹' (some '' Sᶜ) := by
    ext γ
    simp [DeadBy]
  rw [h]
  exact (measurableSet_preimage_eval s _).union
    (MeasurableSet.iUnion fun k => MeasurableSet.iUnion fun j => measurableSet_preimage_eval _ _)

omit [Countable V] in
lemma measurableSet_stopsAt (S : Set V) (p : V) : MeasurableSet {γ : Trajectory V | StopsAt S p γ} := by
  have h : {γ : Trajectory V | StopsAt S p γ} = ⋃ k : ℕ, ⋃ j : ℕ,
      ((fun γ : Trajectory V => γ (dyadicTime k j)) ⁻¹' {some p}) ∩
        ⋂ k' : ℕ, ⋂ j' : {j' : ℕ // dyadicTime k' j' < dyadicTime k j},
          ((fun γ : Trajectory V => γ (dyadicTime k' j'.1)) ⁻¹' (some '' Sᶜ))ᶜ ∪
            (fun γ : Trajectory V => γ (dyadicTime k' j'.1)) ⁻¹' {some p} := by
    ext γ
    simp only [StopsAt, mem_ofPred_eq, mem_iUnion, mem_inter_iff, mem_preimage, mem_singleton_iff, mem_iInter,
      mem_union, mem_compl_iff, Subtype.forall, imp_iff_not_or]
  rw [h]
  exact MeasurableSet.iUnion fun k => MeasurableSet.iUnion fun j => (measurableSet_preimage_eval _ _).inter
    (MeasurableSet.iInter fun k' => MeasurableSet.iInter fun j' =>
      (measurableSet_preimage_eval _ _).compl.union (measurableSet_preimage_eval _ _))

/-- **The stopped trajectory is a cylinder-measurable functional.** -/
theorem measurable_stoppedAt (S : Set V) (s : ℝ≥0) : Measurable (walkStoppedAt S s : Trajectory V → Option V) := by
  classical
  have hsome : ∀ v, MeasurableSet {γ : Trajectory V | walkStoppedAt S s γ = some v} := by
    intro v
    simp_rw [stoppedAt_eq_some_iff]
    by_cases hv : v ∈ S
    · simp only [hv, not_true_eq_false, false_and, or_false, true_and]
      exact (measurableSet_deadBy S s).compl.inter (measurableSet_preimage_eval s {some v})
    · simp only [hv, false_and, not_false_eq_true, true_and, false_or]
      exact (measurableSet_deadBy S s).inter (measurableSet_stopsAt S v)
  refine measurable_to_countable' fun o => ?_
  cases o with
  | some v => exact hsome v
  | none =>
    have : walkStoppedAt S s ⁻¹' {none} = (⋃ v, {γ : Trajectory V | walkStoppedAt S s γ = some v})ᶜ := by
      ext γ
      cases hγ : walkStoppedAt S s γ with
      | none => simp [hγ]
      | some u =>
        simp only [mem_preimage, hγ, mem_singleton_iff, reduceCtorEq, mem_compl_iff, mem_iUnion, mem_ofPred_eq,
          Option.some.injEq, exists_eq', not_true_eq_false]
    rw [this]
    exact (MeasurableSet.iUnion hsome).compl

end Measurable

/-! ## Right regular trajectories -/

section Pathwise

lemma deadBy_iff (hreg : RightRegular γ) {s : ℝ≥0} : DeadBy S s γ ↔ ∃ r ≤ s, γ r ∈ some '' Sᶜ := by
  constructor
  · rintro (h | ⟨k, j, h1, h2⟩)
    · exact ⟨s, le_rfl, h⟩
    · exact ⟨_, h1.le, h2⟩
  · rintro ⟨r, hr, h⟩
    rcases hr.eq_or_lt with rfl | hlt
    · exact Or.inl h
    · obtain ⟨p, hp, hpv⟩ := h
      obtain ⟨k, j, -, h3, h4⟩ := exists_dyadic_right_of_some hreg hlt hpv.symm
      exact Or.inr ⟨k, j, h3, p, hp, h4.symm⟩

lemma stopsAt_iff (hreg : RightRegular γ) {p : V} (hp : p ∉ S) :
    StopsAt S p γ ↔ ∃ t, γ t = some p ∧ ∀ r < t, γ r ∉ some '' Sᶜ := by
  constructor
  · rintro ⟨k, j, h1, h2⟩
    set q := dyadicTime k j with hq
    have hle : hitT Sᶜ γ ≤ (q : WithTop ℝ≥0) := hitT_le_of_mem_image ⟨p, hp, h1.symm⟩
    cases hT : hitT Sᶜ γ with
    | top =>
      rw [hT] at hle
      exact absurd hle (not_le.2 (WithTop.coe_lt_top q))
    | coe t =>
      have htq : t ≤ q := WithTop.coe_le_coe.1 (hT ▸ hle)
      have hlow : ∀ r < t, γ r ∉ some '' Sᶜ := fun r hr =>
        notMem_of_lt_hitT (by rw [hT]; exact WithTop.coe_lt_coe.2 hr)
      refine ⟨t, ?_, hlow⟩
      rcases hit_or_none_of_hitT_eq hreg hT with ⟨p', hp', hv⟩ | hnone
      · rcases htq.eq_or_lt with heq | hlt
        · rw [heq]
          exact h1
        · obtain ⟨k', j', -, h3, h4⟩ := exists_dyadic_right_of_some hreg hlt hv.symm
          have := h2 k' j' h3 ⟨p', hp', h4.symm⟩
          rw [h4] at this
          rw [← hv, this]
      · exfalso
        rcases htq.eq_or_lt with heq | hlt
        · rw [← heq, hnone] at h1
          exact absurd h1 (by simp)
        · obtain ⟨ε, hε, hav⟩ := hreg.2 t hnone p
          obtain ⟨r, r1, r2, y, hy, hyr⟩ := exists_hit_lt hT (lt_min hε (tsub_pos_of_lt hlt))
          have hrε : r < t + ε := r2.trans_le (by gcongr; exact min_le_left _ _)
          have hrq : r < q := by
            have : r < t + (q - t) := r2.trans_le (by gcongr; exact min_le_right _ _)
            rwa [add_tsub_cancel_of_le htq] at this
          have hrt : t < r := by
            refine lt_of_le_of_ne r1 fun h => ?_
            rw [← h, hnone] at hyr
            exact absurd hyr (by simp)
          obtain ⟨k', j', -, h3, h4⟩ := exists_dyadic_right_of_some hreg hrq hyr.symm
          have hd := h2 k' j' h3 ⟨y, hy, h4.symm⟩
          have hyp : y = p := by
            rw [h4] at hd
            exact Option.some.inj hd
          exact hav r ⟨hrt, hrε⟩ (by rw [← hyr, hyp])
  · rintro ⟨t, h1, h2⟩
    obtain ⟨ε, hε, hc⟩ := hreg.1 t ⟨p, h1⟩
    obtain ⟨k, j, h3, h4⟩ := exists_dyadicTime_mem_Ioo (lt_add_of_pos_right t hε)
    have hval : γ (dyadicTime k j) = some p := by rw [hc _ ⟨h3.le, h4⟩, h1]
    refine ⟨k, j, hval, fun k' j' h5 h6 => ?_⟩
    have ht' : t ≤ dyadicTime k' j' := by
      by_contra hcon
      exact h2 _ (not_le.1 hcon) h6
    rw [hc _ ⟨ht', h5.trans h4⟩, h1]

/-- **The stopped trajectory at a vertex of `S`.** -/
theorem stoppedAt_eq_some_of_mem (hreg : RightRegular γ) {s : ℝ≥0} {v : V} (hv : v ∈ S) :
    walkStoppedAt S s γ = some v ↔ (∀ r ≤ s, γ r ∉ some '' Sᶜ) ∧ γ s = some v := by
  rw [stoppedAt_eq_some_iff]
  simp only [hv, true_and, not_true_eq_false, false_and, or_false, deadBy_iff hreg, not_exists, not_and]

/-- **The stopped trajectory at a vertex off `S`.** -/
theorem stoppedAt_eq_some_of_notMem (hreg : RightRegular γ) {s : ℝ≥0} {v : V} (hv : v ∉ S) :
    walkStoppedAt S s γ = some v ↔ ∃ t ≤ s, γ t = some v ∧ ∀ r < t, γ r ∉ some '' Sᶜ := by
  rw [stoppedAt_eq_some_iff]
  simp only [hv, false_and, not_false_eq_true, true_and, false_or, deadBy_iff hreg, stopsAt_iff hreg hv]
  constructor
  · rintro ⟨⟨r, hr, hrS⟩, t, h1, h2⟩
    refine ⟨t, ?_, h1, h2⟩
    by_contra hcon
    exact h2 r (lt_of_le_of_lt hr (not_le.1 hcon)) hrS
  · rintro ⟨t, ht, h1, h2⟩
    exact ⟨⟨t, ht, v, hv, h1.symm⟩, t, h1, h2⟩

/-- The shift of a trajectory. -/
def shiftTraj (a : ℝ≥0) (γ : Trajectory V) : Trajectory V := fun s => γ (s + a)

lemma rightRegular_shiftTraj (hreg : RightRegular γ) (a : ℝ≥0) : RightRegular (shiftTraj a γ) := by
  refine ⟨fun t ht => ?_, fun t ht y => ?_⟩
  · obtain ⟨ε, hε, hc⟩ := hreg.1 (t + a) ht
    refine ⟨ε, hε, fun s hs => ?_⟩
    refine hc (s + a) ⟨by gcongr; exact hs.1, ?_⟩
    calc s + a < t + ε + a := by gcongr; exact hs.2
      _ = t + a + ε := by ring
  · obtain ⟨ε, hε, hc⟩ := hreg.2 (t + a) ht y
    refine ⟨ε, hε, fun s hs => ?_⟩
    refine hc (s + a) ⟨by gcongr; exact hs.1, ?_⟩
    calc s + a < t + ε + a := by gcongr; exact hs.2
      _ = t + a + ε := by ring

/-- **Behaviour under the shift**: before the first visit to `Sᶜ`, the stopped trajectory restarts. -/
theorem stoppedAt_shift (hreg : RightRegular γ) {a : ℝ≥0} (halive : ∀ r ≤ a, γ r ∉ some '' Sᶜ) (s : ℝ≥0) :
    walkStoppedAt S (s + a) γ = walkStoppedAt S s (shiftTraj a γ) := by
  have hreg' := rightRegular_shiftTraj hreg a
  refine Theorem16.option_eq_of_forall_some_iff fun v => ?_
  by_cases hv : v ∈ S
  · rw [stoppedAt_eq_some_of_mem hreg hv, stoppedAt_eq_some_of_mem hreg' hv]
    refine and_congr_left fun _ => ⟨fun h r hr => h _ (by gcongr), fun h r hr => ?_⟩
    by_cases hra : r ≤ a
    · exact halive r hra
    · have := h (r - a) (tsub_le_iff_right.2 hr)
      simpa only [shiftTraj, tsub_add_cancel_of_le (not_le.1 hra).le] using this
  · rw [stoppedAt_eq_some_of_notMem hreg hv, stoppedAt_eq_some_of_notMem hreg' hv]
    constructor
    · rintro ⟨t, ht, h1, h2⟩
      have hat : a ≤ t := by
        by_contra hcon
        exact halive t (not_le.1 hcon).le ⟨v, hv, h1.symm⟩
      refine ⟨t - a, tsub_le_iff_right.2 ht, ?_, fun r hr => ?_⟩
      · simpa only [shiftTraj, tsub_add_cancel_of_le hat] using h1
      · exact h2 (r + a) (lt_tsub_iff_right.1 hr)
    · rintro ⟨t, ht, h1, h2⟩
      refine ⟨t + a, by gcongr, h1, fun r hr => ?_⟩
      by_cases hra : r ≤ a
      · exact halive r hra
      · have := h2 (r - a) (tsub_lt_iff_right (not_le.1 hra).le |>.2 hr)
        simpa only [shiftTraj, tsub_add_cancel_of_le (not_le.1 hra).le] using this

/-- Before the hitting time of `Sᶜ`, the stopped trajectory is the trajectory. -/
theorem stoppedAt_of_lt_hitT (hreg : RightRegular γ) {s : ℝ≥0} (hs : (s : WithTop ℝ≥0) < hitT Sᶜ γ) :
    walkStoppedAt S s γ = γ s := by
  have hno : ∀ r ≤ s, γ r ∉ some '' Sᶜ := fun r hr =>
    notMem_of_lt_hitT (lt_of_le_of_lt (WithTop.coe_le_coe.2 hr) hs)
  have hd : ¬ DeadBy S s γ := fun h => by
    obtain ⟨r, hr, h'⟩ := (deadBy_iff hreg).1 h
    exact hno r hr h'
  simp [walkStoppedAt, hd]

/-- From the hitting time of `Sᶜ` on, the stopped trajectory is frozen at the value at the hitting time. -/
theorem stoppedAt_of_hitT_le (hreg : RightRegular γ) {s t : ℝ≥0} (ht : hitT Sᶜ γ = t) (hs : t ≤ s) :
    walkStoppedAt S s γ = γ t := by
  have hlow : ∀ r < t, γ r ∉ some '' Sᶜ := fun r hr =>
    notMem_of_lt_hitT (by rw [ht]; exact WithTop.coe_lt_coe.2 hr)
  refine Theorem16.option_eq_of_forall_some_iff fun v => ?_
  by_cases hv : v ∈ S
  · rw [stoppedAt_eq_some_of_mem hreg hv]
    constructor
    · rintro ⟨h1, h2⟩
      rcases hit_or_none_of_hitT_eq hreg ht with h | h
      · exact absurd h (h1 t hs)
      · rcases hs.eq_or_lt with rfl | hlt
        · exact h2
        · exfalso
          obtain ⟨r, r1, r2, h3⟩ := exists_hit_lt ht (tsub_pos_of_lt hlt)
          rw [add_tsub_cancel_of_le hs] at r2
          exact h1 r r2.le h3
    · intro h
      rcases hit_or_none_of_hitT_eq hreg ht with ⟨p, hp, hpv⟩ | h'
      · rw [h] at hpv
        exact absurd (Option.some.inj hpv ▸ hv) hp
      · rw [h'] at h
        exact absurd h (by simp)
  · rw [stoppedAt_eq_some_of_notMem hreg hv]
    constructor
    · rintro ⟨t', ht', h1, h2⟩
      have hle : hitT Sᶜ γ ≤ (t' : WithTop ℝ≥0) := hitT_le_of_mem_image ⟨v, hv, h1.symm⟩
      have htt' : t ≤ t' := WithTop.coe_le_coe.1 (ht ▸ hle)
      rcases htt'.eq_or_lt with rfl | hlt
      · exact h1
      · exfalso
        obtain ⟨r, r1, r2, h3⟩ := exists_hit_lt ht (tsub_pos_of_lt hlt)
        rw [add_tsub_cancel_of_le htt'] at r2
        exact h2 r r2 h3
    · intro h
      exact ⟨t, hs, h, hlow⟩

/-- For a fixed time at a vertex, the stopped trajectory is right constant. -/
theorem exists_stoppedAt_right_const (hreg : RightRegular γ) {t : ℝ≥0} (ht : ∃ u, γ t = some u) :
    ∃ ε : ℝ≥0, 0 < ε ∧ ∀ s ∈ Ico t (t + ε), walkStoppedAt S s γ = walkStoppedAt S t γ := by
  by_cases hhit : ∃ r ≤ t, γ r ∈ some '' Sᶜ
  · refine ⟨1, one_pos, fun s hs => Theorem16.option_eq_of_forall_some_iff fun v => ?_⟩
    obtain ⟨r, hr, hrS⟩ := hhit
    by_cases hv : v ∈ S
    · rw [stoppedAt_eq_some_of_mem hreg hv, stoppedAt_eq_some_of_mem hreg hv]
      exact ⟨fun h => absurd hrS (h.1 r (hr.trans hs.1)), fun h => absurd hrS (h.1 r hr)⟩
    · rw [stoppedAt_eq_some_of_notMem hreg hv, stoppedAt_eq_some_of_notMem hreg hv]
      constructor
      · rintro ⟨t', -, h1, h2⟩
        refine ⟨t', ?_, h1, h2⟩
        by_contra hcon
        exact h2 r (lt_of_le_of_lt hr (not_le.1 hcon)) hrS
      · rintro ⟨t', ht', h1, h2⟩
        exact ⟨t', ht'.trans hs.1, h1, h2⟩
  · push Not at hhit
    obtain ⟨ε, hε, hc⟩ := hreg.1 t ht
    obtain ⟨u, hu⟩ := ht
    have huS : u ∈ S := by
      by_contra hu'
      exact hhit t le_rfl ⟨u, hu', hu.symm⟩
    refine ⟨ε, hε, fun s hs => ?_⟩
    have hno : ∀ r ≤ s, γ r ∉ some '' Sᶜ := by
      intro r hr
      by_cases hrt : r ≤ t
      · exact hhit r hrt
      · have hval : γ r = some u := by
          rw [hc r ⟨(not_le.1 hrt).le, lt_of_le_of_lt hr hs.2⟩, hu]
        rintro ⟨p, hp, hpv⟩
        rw [hval] at hpv
        exact hp (Option.some.inj hpv ▸ huS)
    have hval : γ s = some u := by rw [hc s hs, hu]
    rw [(stoppedAt_eq_some_of_mem hreg huS).2 ⟨hno, hval⟩, (stoppedAt_eq_some_of_mem hreg huS).2 ⟨hhit, hu⟩]

end Pathwise

/-! ## Joint measurability in the time -/

/-- The value `v` at time `t`, read off the dyadic approximations of `t` from above. -/
def ValueAt (γ : Trajectory V) (t : ℝ≥0) (v : V) : Prop :=
  ∃ m : ℕ, ∀ k ≥ m, γ (Theorem16.dyadicCeil k t) = some v

lemma valueAt_iff (hreg : RightRegular γ) {t : ℝ≥0} {v : V} : ValueAt γ t v ↔ γ t = some v := by
  have hclose : ∀ {ε : ℝ≥0}, 0 < ε → ∀ᶠ k in atTop, Theorem16.dyadicCeil k t ∈ Ico t (t + ε) := by
    intro ε hε
    have hpow : Tendsto (fun k : ℕ => ((2 : ℝ≥0) ^ k)⁻¹) atTop (𝓝 0) := by
      simpa using tendsto_pow_atTop_nhds_zero_of_lt_one (r := (2⁻¹ : ℝ≥0)) zero_le
        (by norm_num [NNReal.inv_lt_one_iff])
    filter_upwards [hpow.eventually (gt_mem_nhds hε)] with k hk
    refine ⟨Theorem16.le_dyadicCeil k t, (Theorem16.dyadicCeil_lt k t).trans_le ?_⟩
    gcongr
  constructor
  · rintro ⟨m, hm⟩
    cases hγ : γ t with
    | none =>
      exfalso
      obtain ⟨ε, hε, hav⟩ := hreg.2 t hγ v
      obtain ⟨k, hk1, hk2⟩ := ((hclose hε).and (eventually_ge_atTop m)).exists
      have hval := hm k hk2
      rcases hk1.1.eq_or_lt with heq | hlt
      · rw [← heq, hγ] at hval
        exact absurd hval (by simp)
      · exact hav _ ⟨hlt, hk1.2⟩ hval
    | some u =>
      obtain ⟨ε, hε, hc⟩ := hreg.1 t ⟨u, hγ⟩
      obtain ⟨k, hk1, hk2⟩ := ((hclose hε).and (eventually_ge_atTop m)).exists
      rw [← hm k hk2, hc _ hk1, hγ]
  · intro h
    obtain ⟨ε, hε, hc⟩ := hreg.1 t ⟨v, h⟩
    obtain ⟨m, hm⟩ := eventually_atTop.1 (hclose hε)
    exact ⟨m, fun k hk => by rw [hc _ (hm k hk), h]⟩

open Classical in
/-- The set of `(γ, t)` with `walkStoppedAt S t γ = v`, in a form that is jointly measurable (`stoppedJoint_iff`). -/
def stoppedJoint (S : Set V) (v : V) : Set (Trajectory V × ℝ≥0) :=
  {p | (v ∈ S ∧ ¬ ((∃ u ∉ S, ValueAt p.1 p.2 u) ∨ ∃ k j, dyadicTime k j < p.2 ∧ p.1 (dyadicTime k j) ∈ some '' Sᶜ) ∧
      ValueAt p.1 p.2 v) ∨
    (v ∉ S ∧ ((∃ u ∉ S, ValueAt p.1 p.2 u) ∨ ∃ k j, dyadicTime k j < p.2 ∧ p.1 (dyadicTime k j) ∈ some '' Sᶜ) ∧
      StopsAt S v p.1)}

lemma stoppedJoint_iff (hreg : RightRegular γ) {t : ℝ≥0} {v : V} :
    (γ, t) ∈ stoppedJoint S v ↔ walkStoppedAt S t γ = some v := by
  have hdead : ((∃ u ∉ S, γ t = some u) ∨ ∃ k j, dyadicTime k j < t ∧ γ (dyadicTime k j) ∈ some '' Sᶜ) ↔
      DeadBy S t γ := by
    unfold DeadBy
    refine or_congr ?_ Iff.rfl
    constructor
    · rintro ⟨u, hu, h⟩
      exact ⟨u, hu, h.symm⟩
    · rintro ⟨u, hu, h⟩
      exact ⟨u, hu, h.symm⟩
  simp only [stoppedJoint, mem_ofPred_eq, valueAt_iff hreg, hdead]
  exact stoppedAt_eq_some_iff.symm

section JointMeasurable

variable [Countable V]

omit [Countable V] in
lemma measurableSet_valueAtStep (k : ℕ) (v : V) :
    MeasurableSet {p : Trajectory V × ℝ≥0 | p.1 (Theorem16.dyadicCeil k p.2) = some v} := by
  have h : {p : Trajectory V × ℝ≥0 | p.1 (Theorem16.dyadicCeil k p.2) = some v} = ⋃ n : ℕ,
      (Prod.snd ⁻¹' ((fun t : ℝ≥0 => ⌈t * 2 ^ k⌉₊) ⁻¹' {n})) ∩
        (Prod.fst ⁻¹' ((fun γ : Trajectory V => γ ((n : ℝ≥0) / 2 ^ k)) ⁻¹' {some v})) := by
    ext ⟨γ, t⟩
    simp only [mem_ofPred_eq, Theorem16.dyadicCeil, mem_iUnion, mem_inter_iff, mem_preimage, mem_singleton_iff,
      exists_eq_left']
  rw [h]
  refine MeasurableSet.iUnion fun n => MeasurableSet.inter ?_ ?_
  · have hm : Measurable fun t : ℝ≥0 => ⌈t * 2 ^ k⌉₊ := Nat.measurable_ceil.comp (by fun_prop)
    exact measurable_snd (hm (measurableSet_singleton n))
  · exact measurable_fst (measurableSet_preimage_eval _ _)

omit [Countable V] in
lemma measurableSet_valueAt (v : V) : MeasurableSet {p : Trajectory V × ℝ≥0 | ValueAt p.1 p.2 v} := by
  have h : {p : Trajectory V × ℝ≥0 | ValueAt p.1 p.2 v} = ⋃ m : ℕ, ⋂ k : {k : ℕ // k ≥ m},
      {p : Trajectory V × ℝ≥0 | p.1 (Theorem16.dyadicCeil k.1 p.2) = some v} := by
    ext p
    simp [ValueAt]
  rw [h]
  exact MeasurableSet.iUnion fun m => MeasurableSet.iInter fun k => measurableSet_valueAtStep k.1 v

lemma measurableSet_deadJoint (S : Set V) : MeasurableSet {p : Trajectory V × ℝ≥0 |
    (∃ u ∉ S, ValueAt p.1 p.2 u) ∨ ∃ k j, dyadicTime k j < p.2 ∧ p.1 (dyadicTime k j) ∈ some '' Sᶜ} := by
  have h : {p : Trajectory V × ℝ≥0 |
      (∃ u ∉ S, ValueAt p.1 p.2 u) ∨ ∃ k j, dyadicTime k j < p.2 ∧ p.1 (dyadicTime k j) ∈ some '' Sᶜ} =
      (⋃ u : {u : V // u ∉ S}, {p : Trajectory V × ℝ≥0 | ValueAt p.1 p.2 u.1}) ∪
      ⋃ k : ℕ, ⋃ j : ℕ, (Prod.snd ⁻¹' Ioi (dyadicTime k j)) ∩
        (Prod.fst ⁻¹' ((fun γ : Trajectory V => γ (dyadicTime k j)) ⁻¹' (some '' Sᶜ))) := by
    ext p
    simp only [mem_ofPred_eq, mem_union, mem_iUnion, Subtype.exists, exists_prop, mem_inter_iff, mem_preimage, mem_Ioi]
  rw [h]
  refine (MeasurableSet.iUnion fun u : {u : V // u ∉ S} => measurableSet_valueAt u.1).union
    (MeasurableSet.iUnion fun k => MeasurableSet.iUnion fun j => MeasurableSet.inter ?_ ?_)
  · exact measurable_snd measurableSet_Ioi
  · exact measurable_fst (measurableSet_preimage_eval _ _)

/-- **Joint measurability.** -/
theorem measurableSet_stoppedJoint (S : Set V) (v : V) : MeasurableSet (stoppedJoint S v) := by
  classical
  by_cases hv : v ∈ S
  · have h : stoppedJoint S v = {p : Trajectory V × ℝ≥0 |
        (∃ u ∉ S, ValueAt p.1 p.2 u) ∨ ∃ k j, dyadicTime k j < p.2 ∧ p.1 (dyadicTime k j) ∈ some '' Sᶜ}ᶜ ∩
        {p : Trajectory V × ℝ≥0 | ValueAt p.1 p.2 v} := by
      ext p
      simp only [stoppedJoint, mem_ofPred_eq, hv, true_and, not_true_eq_false, false_and, or_false, mem_inter_iff,
        mem_compl_iff]
    rw [h]
    exact (measurableSet_deadJoint S).compl.inter (measurableSet_valueAt v)
  · have h : stoppedJoint S v = {p : Trajectory V × ℝ≥0 |
        (∃ u ∉ S, ValueAt p.1 p.2 u) ∨ ∃ k j, dyadicTime k j < p.2 ∧ p.1 (dyadicTime k j) ∈ some '' Sᶜ} ∩
        (Prod.fst ⁻¹' {γ : Trajectory V | StopsAt S v γ}) := by
      ext p
      simp only [stoppedJoint, mem_ofPred_eq, hv, false_and, not_false_eq_true, true_and, false_or, mem_inter_iff,
        mem_preimage]
    rw [h]
    exact (measurableSet_deadJoint S).inter (measurable_fst (measurableSet_stopsAt S v))

end JointMeasurable

open Classical in
/-- `Ψ(γ) = ∫_0^∞ e^{-λ t} 1_{walkStoppedAt S t γ = v} dt`, in the jointly measurable form. -/
noncomputable def stoppedOccupation (S : Set V) (lam : ℝ) (v : V) (γ : Trajectory V) : ℝ≥0∞ :=
  laplaceInt lam fun t => if (γ, t) ∈ stoppedJoint S v then 1 else 0

open Classical in
lemma stoppedOccupation_eq (hreg : RightRegular γ) (lam : ℝ) (v : V) :
    stoppedOccupation S lam v γ = laplaceInt lam fun t => if walkStoppedAt S t γ = some v then 1 else 0 := by
  refine laplaceInt_congr fun t => ?_
  simp only [stoppedJoint_iff hreg]

section Occupation

variable [Countable V]

lemma measurable_stoppedOccupation (S : Set V) (lam : ℝ) (v : V) :
    Measurable (stoppedOccupation S lam v : Trajectory V → ℝ≥0∞) := by
  classical
  have hm : Measurable fun q : Trajectory V × ℝ => ENNReal.ofReal (Real.exp (-lam * q.2)) *
      (if (q.1, q.2.toNNReal) ∈ stoppedJoint S v then (1 : ℝ≥0∞) else 0) := by
    refine Measurable.mul (by fun_prop) (Measurable.ite ?_ measurable_const measurable_const)
    exact (measurable_fst.prodMk (measurable_real_toNNReal.comp measurable_snd))
      (measurableSet_stoppedJoint S v)
  exact hm.lintegral_prod_right' (ν := (volume : Measure ℝ).restrict (Ici 0))

end Occupation

end ParameterizedWalk
