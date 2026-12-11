import ParameterizedWalk.Walk.LocalFiniteDim
import ParameterizedWalk.Path.WalkSojourns
import ParameterizedWalk.Path.ExitTime

/-!
# The stopped interpolated path is a measurable function of the stopped trajectory (PW-WP3C)

Let `x` be a regular trajectory of a walk on a graph, `S = e '' W`, with `pos v ∉ U` for `v ∉ S`, and let `y` be a continuous path
interpolating `x`. With `ξ = stoppedLocal S e x` (the trajectory stopped at the hitting time `T` of `Sᶜ`, relabelled by the local
vertices), `stoppedPathOf` gives (`stopAt_eq_stoppedPathOf`):

`y(r ∧ τ^n_U) = stoppedPathOf (pos ∘ e) U W ξ r` for every time `r`.

`stoppedPathOf` is a measurable functional of `ξ` for the cylinder σ-algebra (`measurable_stoppedPathOf`). The inputs:

* `rightRegular_stoppedLocal`: `ξ` is right regular;
* `isHoldingInterval_stoppedLocal`: a holding interval of `x` before `T` is a holding interval of `ξ`;
* `exitTimeOf_eq`: `τ^n_U` is computed from `ξ`: it is at most `T`, since the positions off `S` are off `U`, and it is the infimum
  of `T` and the exit candidates of the dyadic times before `T`.
-/

open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal

universe u

namespace ParameterizedWalk

open BouRabeeGwynne ReflectedWalk

variable {d : ℕ} {L V : Type u}

/-! ## Right regularity and holding intervals of the stopped trajectory -/

section Stopped

variable {S : Set V} {x : Trajectory V} {e : L → V}

lemma stoppedLocal_eq_some_iff (hinj : Function.Injective e) {t : ℝ≥0} {l : L} :
    stoppedLocal S e x t = some l ↔ walkStoppedAt S t x = some (e l) :=
  relabel_eq_some_iff hinj

/-- **The stopped trajectory is right regular.** -/
theorem rightRegular_stoppedLocal (hinj : Function.Injective e) (hreg : RightRegular x) :
    RightRegular (stoppedLocal S e x) := by
  constructor
  · rintro t ⟨l, hl⟩
    rw [stoppedLocal_eq_some_iff hinj] at hl
    by_cases hS : e l ∈ S
    · obtain ⟨halive, hv⟩ := (stoppedAt_eq_some_of_mem hreg hS).1 hl
      obtain ⟨ε, hε, hc⟩ := hreg.1 t ⟨e l, hv⟩
      refine ⟨ε, hε, fun s hs => ?_⟩
      have hval : stoppedLocal S e x t = some l := (stoppedLocal_eq_some_iff hinj).2 hl
      rw [hval, stoppedLocal_eq_some_iff hinj, stoppedAt_eq_some_of_mem hreg hS]
      refine ⟨fun r hr => ?_, by rw [hc s hs, hv]⟩
      by_cases hrt : r ≤ t
      · exact halive r hrt
      · rw [hc r ⟨(not_le.1 hrt).le, lt_of_le_of_lt hr hs.2⟩, hv]
        rintro ⟨p, hp, hpv⟩
        exact hp (Option.some.inj hpv ▸ hS)
    · obtain ⟨t', ht', h1, h2⟩ := (stoppedAt_eq_some_of_notMem hreg hS).1 hl
      refine ⟨1, one_pos, fun s hs => ?_⟩
      have hval : stoppedLocal S e x t = some l := (stoppedLocal_eq_some_iff hinj).2 hl
      rw [hval, stoppedLocal_eq_some_iff hinj]
      exact (stoppedAt_eq_some_of_notMem hreg hS).2 ⟨t', ht'.trans hs.1, h1, h2⟩
  · intro t ht l
    have hnot : walkStoppedAt S t x ≠ some (e l) := fun hc => by
      have := (stoppedLocal_eq_some_iff hinj (x := x) (S := S)).2 hc
      rw [ht] at this
      exact absurd this (by simp)
    have hgen : ∀ ε : ℝ≥0, (∀ s ∈ Ioo t (t + ε), x s ≠ some (e l)) → ∀ s ∈ Ioo t (t + ε),
        stoppedLocal S e x s ≠ some l := by
      intro ε hav s hs hval
      rw [stoppedLocal_eq_some_iff hinj] at hval
      by_cases hS : e l ∈ S
      · exact hav s hs ((stoppedAt_eq_some_of_mem hreg hS).1 hval).2
      · obtain ⟨t', ht', h1, h2⟩ := (stoppedAt_eq_some_of_notMem hreg hS).1 hval
        by_cases htt : t' ≤ t
        · exact hnot ((stoppedAt_eq_some_of_notMem hreg hS).2 ⟨t', htt, h1, h2⟩)
        · exact hav t' ⟨not_le.1 htt, lt_of_le_of_lt ht' hs.2⟩ h1
    cases hxt : x t with
    | none =>
      obtain ⟨ε, hε, hav⟩ := hreg.2 t hxt (e l)
      exact ⟨ε, hε, hgen ε hav⟩
    | some u =>
      by_cases hu : u = e l
      · refine ⟨1, one_pos, fun s hs hval => ?_⟩
        rw [stoppedLocal_eq_some_iff hinj] at hval
        have hxt' : x t = some (e l) := by rw [hxt, hu]
        by_cases hS : e l ∈ S
        · exact hnot ((stoppedAt_eq_some_of_mem hreg hS).2
            ⟨fun r hr => ((stoppedAt_eq_some_of_mem hreg hS).1 hval).1 r (hr.trans hs.1.le), hxt'⟩)
        · obtain ⟨t', ht', h1, h2⟩ := (stoppedAt_eq_some_of_notMem hreg hS).1 hval
          have htt : t' ≤ t := by
            by_contra hcon
            exact h2 t (not_le.1 hcon) ⟨e l, hS, hxt'.symm⟩
          exact hnot ((stoppedAt_eq_some_of_notMem hreg hS).2 ⟨t', htt, h1, h2⟩)
      · obtain ⟨ε, hε, hc⟩ := hreg.1 t ⟨u, hxt⟩
        refine ⟨ε, hε, hgen ε fun s hs => ?_⟩
        rw [hc s ⟨hs.1.le, hs.2⟩, hxt]
        exact fun h => hu (Option.some.inj h)

/-- **A holding interval of the trajectory before the hitting time of `Sᶜ` is a holding interval of the stopped trajectory**. -/
theorem isHoldingInterval_stoppedLocal (hinj : Function.Injective e) (hreg : RightRegular x) {v w : L} {s t : ℝ≥0}
    (hI : IsHoldingInterval x (e v) (e w) s t) (ht : (t : WithTop ℝ≥0) ≤ hitT Sᶜ x) :
    IsHoldingInterval (stoppedLocal S e x) v w s t := by
  have hlt : ∀ r < t, (r : WithTop ℝ≥0) < hitT Sᶜ x := fun r hr =>
    lt_of_lt_of_le (WithTop.coe_lt_coe.2 hr) ht
  have hval : ∀ r < t, stoppedLocal S e x r = relabel e (x r) := fun r hr => by
    simp only [stoppedLocal, stoppedAt_of_lt_hitT hreg (hlt r hr)]
  refine ⟨hI.lt, fun r hr => ?_, ?_, fun h => hI.ne (congrArg e h), ?_⟩
  · rw [hval r hr.2, hI.eq_some hr]
    exact (relabel_eq_some_iff hinj).2 rfl
  · rw [stoppedLocal_eq_some_iff hinj]
    rcases ht.eq_or_lt with heq | hlt'
    · rw [stoppedAt_of_hitT_le hreg heq.symm le_rfl]
      exact hI.eq_some_right
    · rw [stoppedAt_of_lt_hitT hreg hlt']
      exact hI.eq_some_right
  · rcases hI.2.2.2.2 with h0 | hleft
    · exact Or.inl h0
    · refine Or.inr fun s' hs' => ?_
      obtain ⟨q, hq, hne⟩ := hleft s' hs'
      refine ⟨q, hq, fun hc => hne ?_⟩
      rw [hval q (hq.2.trans hI.lt)] at hc
      exact (relabel_eq_some_iff hinj).1 hc

end Stopped

/-! ## The functional -/

section Functional

variable [Countable L]

open Classical in
/-- The infimum of the dyadic times at which the walk has stopped. -/
noncomputable def deadTimeOf (W : Set L) (ξ : Trajectory L) : ℝ≥0∞ :=
  ⨅ n : ℕ, ⨅ k : ℕ, if ξ (dyadic n k) ∈ some '' W then ⊤ else (dyadic n k : ℝ≥0∞)

open Classical in
/-- The infimum of the exit candidates at the dyadic times at which the walk has not stopped. -/
noncomputable def candTimeOf (pos : L → Euc d) (U : Set (Euc d)) (W : Set L) (ξ : Trajectory L) : ℝ≥0∞ :=
  ⨅ n : ℕ, ⨅ k : ℕ, if ξ (dyadic n k) ∈ some '' W then exitCandidate pos U ξ (dyadic n k) else ⊤

/-- **The exit time `τ^n_U`, as a functional of the stopped trajectory.** -/
noncomputable def exitTimeOf (pos : L → Euc d) (U : Set (Euc d)) (W : Set L) (ξ : Trajectory L) : ℝ≥0∞ :=
  min (deadTimeOf W ξ) (candTimeOf pos U W ξ)

/-- The time `r ∧ τ`. -/
noncomputable def cutTime (τ : ℝ≥0∞) (r : ℝ≥0) : ℝ≥0 := (min (r : ℝ≥0∞) τ).toNNReal

/-- The last level-`n` dyadic time before `m` (`0` for `m = 0`). -/
noncomputable def dyadicBelow (n : ℕ) (m : ℝ≥0) : ℝ≥0 := dyadic n (⌈m * 2 ^ n⌉₊ - 1)

/-- **The stopped interpolated path, as a functional of the stopped trajectory.** -/
noncomputable def stoppedPathOf (pos : L → Euc d) (U : Set (Euc d)) (W : Set L) (ξ : Trajectory L) (r : ℝ≥0) : Euc d :=
  limUnder atTop fun n => interpolationLimit pos ξ (dyadicBelow n (cutTime (exitTimeOf pos U W ξ) r))

omit [Countable L] in
lemma measurableSet_mem_image_eval (W : Set L) (t : ℝ≥0) :
    MeasurableSet {ξ : Trajectory L | ξ t ∈ some '' W} :=
  measurable_pi_apply t (Theorem16.measurableSet_option _)

omit [Countable L] in
lemma measurable_deadTimeOf (W : Set L) : Measurable (deadTimeOf W : Trajectory L → ℝ≥0∞) := by
  classical
  exact Measurable.iInf fun n => Measurable.iInf fun k => Measurable.ite (measurableSet_mem_image_eval W _)
    measurable_const measurable_const

lemma measurable_exitTimeOf (pos : L → Euc d) {U : Set (Euc d)} (hU : IsOpen U) (W : Set L) :
    Measurable (exitTimeOf pos U W : Trajectory L → ℝ≥0∞) := by
  classical
  refine (measurable_deadTimeOf W).min ?_
  exact Measurable.iInf fun n => Measurable.iInf fun k => Measurable.ite (measurableSet_mem_image_eval W _)
    (measurable_exitCandidate pos hU _) measurable_const

/-- Evaluation of the limit functional at a random dyadic time. -/
lemma measurable_to_countable_of_preimage_aux (pos : L → Euc d) (n : ℕ) (k : Trajectory L → ℕ) (hk : Measurable k) :
    Measurable fun ξ : Trajectory L => interpolationLimit pos ξ (dyadic n (k ξ)) := by
  intro B hB
  have h : (fun ξ : Trajectory L => interpolationLimit pos ξ (dyadic n (k ξ))) ⁻¹' B =
      ⋃ j : ℕ, k ⁻¹' {j} ∩ (fun ξ : Trajectory L => interpolationLimit pos ξ (dyadic n j)) ⁻¹' B := by
    ext ξ
    simp only [mem_preimage, mem_iUnion, mem_inter_iff, mem_singleton_iff, exists_eq_left']
  rw [h]
  exact MeasurableSet.iUnion fun j => (hk (measurableSet_singleton j)).inter
    (measurable_interpolationLimit_apply pos (dyadic n j) hB)

/-- **The functional is measurable.** -/
theorem measurable_stoppedPathOf (pos : L → Euc d) {U : Set (Euc d)} (hU : IsOpen U) (W : Set L) (r : ℝ≥0) :
    Measurable fun ξ : Trajectory L => stoppedPathOf pos U W ξ r := by
  have hcut : Measurable fun ξ : Trajectory L => cutTime (exitTimeOf pos U W ξ) r :=
    ENNReal.measurable_toNNReal.comp (measurable_const.min (measurable_exitTimeOf pos hU W))
  have hstep : ∀ n, Measurable fun ξ : Trajectory L =>
      interpolationLimit pos ξ (dyadicBelow n (cutTime (exitTimeOf pos U W ξ) r)) := by
    intro n
    have hk : Measurable fun ξ : Trajectory L => ⌈cutTime (exitTimeOf pos U W ξ) r * 2 ^ n⌉₊ - 1 := by
      have h1 : Measurable fun m : ℝ≥0 => ⌈m * 2 ^ n⌉₊ - 1 :=
        (measurable_from_top (f := fun a : ℕ => a - 1)).comp (Nat.measurable_ceil.comp (by fun_prop))
      exact h1.comp hcut
    have hgen : ∀ k : Trajectory L → ℕ, Measurable k →
        Measurable fun ξ : Trajectory L => interpolationLimit pos ξ (dyadic n (k ξ)) := by
      exact measurable_to_countable_of_preimage_aux pos n
    unfold dyadicBelow
    exact hgen _ hk
  exact (StronglyMeasurable.limUnder (l := atTop) fun n => (hstep n).stronglyMeasurable).measurable

end Functional

/-! ## The pathwise identity -/

section Pathwise

variable {pos : V → Euc d} {U : Set (Euc d)} {W : Set L} {e : L → V} {x : Trajectory V} {y : ℝ≥0 → Euc d}

/-- The pathwise inputs: a regular trajectory of a walk with a continuous interpolation, whose jumps from `e '' W` stay in the local
vertices, positions off `e '' W` are off `U`, at a vertex at the dyadic times, started at a local vertex. -/
structure LocalTrajectory (pos : V → Euc d) (U : Set (Euc d)) (W : Set L) (e : L → V) (x : Trajectory V) (y : ℝ≥0 → Euc d) :
    Prop where
  inj : Function.Injective e
  regular : IsRegularTrajectory x
  cont : Continuous y
  interp : InterpolatesOn pos x y
  chain : HoldingIntervalsChain x
  jump : ∀ v w s t, IsHoldingInterval x v w s t → v ∈ e '' W → w ∈ range e
  off : ∀ v, v ∉ e '' W → pos v ∉ U
  dyadic_some : ∀ n k, ∃ v, x (dyadic n k) = some v
  start : ∃ l, x 0 = some (e l)

/-- A time at a vertex of a holding interval starting at or after the hitting time of `Sᶜ`. -/
lemma hitT_le_of_holding {x : Trajectory V} {S : Set V} {v w : V} {s t q : ℝ≥0} (hI : IsHoldingInterval x v w s t) (hq : q ∈ Ico s t)
    (hle : hitT Sᶜ x ≤ (q : WithTop ℝ≥0)) : hitT Sᶜ x ≤ (s : WithTop ℝ≥0) := by
  cases hT : hitT Sᶜ x with
  | top => rw [hT] at hle; exact absurd hle (not_le.2 (WithTop.coe_lt_top _))
  | coe t₁ =>
    have ht₁ : t₁ ≤ q := WithTop.coe_le_coe.1 (hT ▸ hle)
    refine WithTop.coe_le_coe.2 (not_lt.1 fun hlt => ?_)
    have ht₁t : t₁ < t := lt_of_le_of_lt ht₁ hq.2
    obtain ⟨r, r1, r2, h3⟩ := exists_hit_lt hT (tsub_pos_of_lt ht₁t)
    rw [add_tsub_cancel_of_le ht₁t.le] at r2
    rw [hI.eq_some ⟨hlt.le.trans r1, r2⟩] at h3
    have h4 : x s ∈ some '' Sᶜ := by rwa [hI.left_eq_some]
    have h5 := hitT_le_of_mem_image h4
    rw [hT] at h5
    exact absurd (WithTop.coe_le_coe.1 h5) (not_le.2 hlt)

variable (Hx : LocalTrajectory pos U W e x y)

include Hx

lemma LocalTrajectory.reg : RightRegular x := Hx.regular.rightRegular

lemma LocalTrajectory.reg' : RightRegular (stoppedLocal (e '' W) e x) := rightRegular_stoppedLocal Hx.inj Hx.reg

/-- The holding interval through a time before the hitting time of `Sᶜ`. -/
lemma LocalTrajectory.exists_holding {q : ℝ≥0} (hq : (q : WithTop ℝ≥0) < hitT (e '' W)ᶜ x) {v : V} (hv : x q = some v) :
    ∃ lv lw s t, IsHoldingInterval x (e lv) (e lw) s t ∧ q ∈ Ico s t ∧ e lv = v ∧ lv ∈ W ∧
      (t : WithTop ℝ≥0) ≤ hitT (e '' W)ᶜ x := by
  have hvS : v ∈ e '' W := by
    by_contra hc
    exact notMem_of_lt_hitT hq ⟨v, hc, hv.symm⟩
  obtain ⟨w, s, t, hI, hmem⟩ := Hx.regular.hold q v hv
  obtain ⟨lv, hlv, rfl⟩ := hvS
  obtain ⟨lw, rfl⟩ := Hx.jump _ _ _ _ hI ⟨lv, hlv, rfl⟩
  refine ⟨lv, lw, s, t, hI, hmem, rfl, hlv, ?_⟩
  cases hT : hitT (e '' W)ᶜ x with
  | top => exact le_top
  | coe t₁ =>
    refine WithTop.coe_le_coe.2 (not_lt.1 fun hlt => ?_)
    obtain ⟨r, r1, r2, h3⟩ := exists_hit_lt hT (tsub_pos_of_lt hlt)
    rw [add_tsub_cancel_of_le hlt.le] at r2
    have hq' : q < t₁ := WithTop.coe_lt_coe.1 (hT ▸ hq)
    rw [hI.eq_some ⟨hmem.1.trans (hq'.le.trans r1), r2⟩] at h3
    obtain ⟨p, hp, hpv⟩ := h3
    exact hp (Option.some.inj hpv ▸ mem_image_of_mem e hlv)

/-- The stopped trajectory is alive at a dyadic time iff the time is before the hitting time of `Sᶜ`. -/
lemma LocalTrajectory.alive_iff (n k : ℕ) : stoppedLocal (e '' W) e x (dyadic n k) ∈ some '' W ↔
    ((dyadic n k : ℝ≥0) : WithTop ℝ≥0) < hitT (e '' W)ᶜ x := by
  have hreg := Hx.reg
  constructor
  · rintro ⟨l, hl, hval⟩
    have h1 := (stoppedLocal_eq_some_iff Hx.inj).1 hval.symm
    obtain ⟨halive, hv⟩ := (stoppedAt_eq_some_of_mem hreg (mem_image_of_mem e hl)).1 h1
    refine lt_of_not_ge fun hle => ?_
    cases hT : hitT (e '' W)ᶜ x with
    | top => rw [hT] at hle; exact absurd hle (not_le.2 (WithTop.coe_lt_top _))
    | coe t₁ =>
      have ht₁ : t₁ ≤ dyadic n k := WithTop.coe_le_coe.1 (hT ▸ hle)
      rcases ht₁.eq_or_lt with heq | hlt
      · rcases hit_or_none_of_hitT_eq hreg hT with h | h
        · exact halive t₁ ht₁ h
        · rw [heq, hv] at h
          exact absurd h (by simp)
      · obtain ⟨r, -, r2, h3⟩ := exists_hit_lt hT (tsub_pos_of_lt hlt)
        rw [add_tsub_cancel_of_le ht₁] at r2
        exact halive r r2.le h3
  · intro hq
    obtain ⟨v, hv⟩ := Hx.dyadic_some n k
    obtain ⟨lv, -, -, -, -, -, rfl, hlv, -⟩ := Hx.exists_holding hq hv
    refine ⟨lv, hlv, ?_⟩
    simp only [stoppedLocal, stoppedAt_of_lt_hitT hreg hq, hv]
    exact ((relabel_eq_some_iff Hx.inj).2 rfl).symm

/-- The positions off `S` are off `U`, so the exit from `U` takes place by the hitting time of `Sᶜ`. -/
lemma LocalTrajectory.exit_le {t₁ : ℝ≥0} (hT : hitT (e '' W)ᶜ x = t₁) :
    interpolatedExitTime pos U x ≤ t₁ := by
  rw [interpolatedExitTime_eq_of_interpolatesOn Hx.interp Hx.regular.hold U]
  refine le_of_forall_gt fun c hc => ?_
  obtain ⟨b, hb1, hb2⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 hc
  have hb1' : t₁ < b := ENNReal.coe_lt_coe.1 hb1
  obtain ⟨r, -, r2, p, hp, hpv⟩ := exists_hit_lt hT (tsub_pos_of_lt hb1')
  rw [add_tsub_cancel_of_le hb1'.le] at r2
  obtain ⟨w, s, t, hI, hmem⟩ := Hx.regular.hold r p hpv.symm
  have hys : y s = pos p := by
    rw [Hx.interp p w s t hI s ⟨le_rfl, hI.lt⟩, affinePiece]
    simp
  have hs : s ∈ {t : ℝ≥0 | x t ≠ none ∧ y t ∉ U} :=
    ⟨by rw [hI.left_eq_some]; exact Option.some_ne_none p, by rw [hys]; exact Hx.off p hp⟩
  calc _ ≤ (s : ℝ≥0∞) := iInf₂_le s hs
    _ ≤ r := ENNReal.coe_le_coe.2 hmem.1
    _ < b := ENNReal.coe_lt_coe.2 r2
    _ < c := hb2

/-- The infimum of the dead dyadic times is the hitting time. -/
lemma LocalTrajectory.deadTimeOf_eq_top (hT : hitT (e '' W)ᶜ x = ⊤) :
    deadTimeOf W (stoppedLocal (e '' W) e x) = ⊤ := by
  classical
  simp only [deadTimeOf, iInf_eq_top]
  intro n k
  have : stoppedLocal (e '' W) e x (dyadic n k) ∈ some '' W := by
    rw [Hx.alive_iff, hT]
    exact WithTop.coe_lt_top _
  simp [this]

lemma LocalTrajectory.deadTimeOf_eq {t₁ : ℝ≥0} (hT : hitT (e '' W)ᶜ x = t₁) :
    deadTimeOf W (stoppedLocal (e '' W) e x) = t₁ := by
  classical
  refine le_antisymm (le_of_forall_gt fun c hc => ?_) (le_iInf fun n => le_iInf fun k => ?_)
  · obtain ⟨b, hb1, hb2⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 hc
    obtain ⟨n, k, h1, h2⟩ := (eventually_exists_dyadic_mem (ENNReal.coe_lt_coe.1 hb1)).exists
    have hdead : stoppedLocal (e '' W) e x (dyadic n k) ∉ some '' W := by
      rw [Hx.alive_iff, hT, not_lt]
      exact WithTop.coe_le_coe.2 h1.le
    calc deadTimeOf W (stoppedLocal (e '' W) e x)
        ≤ (dyadic n k : ℝ≥0∞) := by
          refine iInf_le_of_le n (iInf_le_of_le k ?_)
          simp [hdead]
      _ < b := ENNReal.coe_lt_coe.2 h2
      _ < c := hb2
  · by_cases halive : stoppedLocal (e '' W) e x (dyadic n k) ∈ some '' W
    · simp [halive]
    · rw [Hx.alive_iff, hT, not_lt] at halive
      simp only [(show stoppedLocal (e '' W) e x (dyadic n k) ∉ some '' W from by
        rw [Hx.alive_iff, hT, not_lt]; exact halive), ↓reduceIte]
      exact ENNReal.coe_le_coe.2 (WithTop.coe_le_coe.1 halive)

/-- Before the hitting time of `Sᶜ`, the exit candidates of the stopped trajectory and of the trajectory agree. -/
lemma LocalTrajectory.exitCandidate_eq {q : ℝ≥0} (hq : (q : WithTop ℝ≥0) < hitT (e '' W)ᶜ x) {v : V} (hv : x q = some v) :
    exitCandidate (pos ∘ e) U (stoppedLocal (e '' W) e x) q = exitCandidate pos U x q := by
  classical
  obtain ⟨lv, lw, s, t, hI, hmem, rfl, hlv, htT⟩ := Hx.exists_holding hq hv
  have hI' := isHoldingInterval_stoppedLocal Hx.inj Hx.reg hI htT
  have hxi : stoppedLocal (e '' W) e x q = some lv := hI'.eq_some hmem
  unfold exitCandidate
  rw [hxi, hv, posAt_some, posAt_some, nextLimit_eq (pos ∘ e) Hx.reg' hI' hmem, nextLimit_eq pos Hx.reg hI hmem,
    entryLimit_eq Hx.reg' hI' hmem, entryLimit_eq Hx.reg hI hmem, exitLimit_eq Hx.reg' hI' hmem,
    exitLimit_eq Hx.reg hI hmem]
  rfl

/-- **The exit time `τ^n_U` is computed from the stopped trajectory.** -/
theorem LocalTrajectory.exitTimeOf_eq (hU : IsOpen U) :
    exitTimeOf (pos ∘ e) U W (stoppedLocal (e '' W) e x) = interpolatedExitTime pos U x := by
  classical
  have hrep := interpolatedExitTime_eq_exitTimeLimit hU Hx.regular Hx.cont Hx.interp
  apply le_antisymm
  · -- every candidate of `x` is at least the functional
    rw [hrep]
    refine le_iInf fun n => le_iInf fun k => ?_
    obtain ⟨v, hv⟩ := Hx.dyadic_some n k
    by_cases hq : ((dyadic n k : ℝ≥0) : WithTop ℝ≥0) < hitT (e '' W)ᶜ x
    · refine (min_le_right _ _).trans ?_
      refine iInf_le_of_le n (iInf_le_of_le k ?_)
      have halive := (Hx.alive_iff n k).2 hq
      simp only [halive, ↓reduceIte]
      rw [Hx.exitCandidate_eq hq hv]
    · refine (min_le_left _ _).trans ?_
      rw [not_lt] at hq
      cases hT : hitT (e '' W)ᶜ x with
      | top => rw [hT] at hq; exact absurd hq (not_le.2 (WithTop.coe_lt_top _))
      | coe t₁ =>
        rw [Hx.deadTimeOf_eq hT]
        obtain ⟨w, s, t, hI, hmem⟩ := Hx.regular.hold _ v hv
        have hle := hitT_le_of_holding hI hmem hq
        rw [hT] at hle
        have hts : t₁ ≤ s := WithTop.coe_le_coe.1 hle
        unfold exitCandidate
        split_ifs with hc
        · rw [entryLimit_eq Hx.reg hI hmem]
          exact ENNReal.coe_le_coe.2 (hts.trans le_self_add)
        · exact le_top
  · refine le_min ?_ ?_
    · cases hT : hitT (e '' W)ᶜ x with
      | top => rw [Hx.deadTimeOf_eq_top hT]; exact le_top
      | coe t₁ => rw [Hx.deadTimeOf_eq hT]; exact Hx.exit_le hT
    · refine le_iInf fun n => le_iInf fun k => ?_
      by_cases halive : stoppedLocal (e '' W) e x (dyadic n k) ∈ some '' W
      · simp only [halive, ↓reduceIte]
        obtain ⟨v, hv⟩ := Hx.dyadic_some n k
        rw [Hx.exitCandidate_eq ((Hx.alive_iff n k).1 halive) hv, hrep]
        exact iInf_le_of_le n (iInf_le_of_le k le_rfl)
      · simp [halive]

/-- The limit functional of the stopped trajectory is the path before the hitting time of `Sᶜ`. -/
lemma LocalTrajectory.interpolationLimit_eq {q : ℝ≥0} (hq : (q : WithTop ℝ≥0) < hitT (e '' W)ᶜ x)
    (hv : ∃ v, x q = some v) : interpolationLimit (pos ∘ e) (stoppedLocal (e '' W) e x) q = y q := by
  obtain ⟨v, hv⟩ := hv
  obtain ⟨lv, lw, s, t, hI, hmem, rfl, -, htT⟩ := Hx.exists_holding hq hv
  have hI' := isHoldingInterval_stoppedLocal Hx.inj Hx.reg hI htT
  rw [interpolationLimit, (tendsto_approx_of_isHoldingInterval (pos := pos ∘ e) Hx.reg' hI' hmem).limUnder_eq,
    Hx.interp _ _ s t hI q hmem]
  rfl

/-- The same at time `0` when the walk starts off `S`. -/
lemma LocalTrajectory.interpolationLimit_zero (hT : hitT (e '' W)ᶜ x = ((0 : ℝ≥0) : WithTop ℝ≥0)) :
    interpolationLimit (pos ∘ e) (stoppedLocal (e '' W) e x) 0 = y 0 := by
  obtain ⟨l, hl⟩ := Hx.start
  have hreg := Hx.reg
  have hconst : ∀ t, stoppedLocal (e '' W) e x t = some l := fun t => by
    rw [stoppedLocal_eq_some_iff Hx.inj, stoppedAt_of_hitT_le hreg hT zero_le, hl]
  have happ : ∀ n, approx (pos ∘ e) (stoppedLocal (e '' W) e x) n 0 = pos (e l) := by
    intro n
    simp only [approx, hconst, Option.isSome_some, ↓reduceIte, posAt_some, affinePiece, AffineMap.lineMap_same,
      AffineMap.const_apply, Function.comp_apply]
  have hlim : interpolationLimit (pos ∘ e) (stoppedLocal (e '' W) e x) 0 = pos (e l) := by
    rw [interpolationLimit]
    simp_rw [happ]
    exact tendsto_const_nhds.limUnder_eq
  obtain ⟨w, s, t, hI, hmem⟩ := Hx.regular.hold 0 (e l) hl
  have hs : s = 0 := le_antisymm hmem.1 zero_le
  subst hs
  rw [hlim, Hx.interp _ _ _ t hI 0 hmem, affinePiece]
  simp

omit Hx in
lemma dyadicBelow_zero (n : ℕ) : dyadicBelow n 0 = 0 := by
  simp [dyadicBelow, dyadic]

omit Hx in
lemma dyadicBelow_lt {m : ℝ≥0} (hm : 0 < m) (n : ℕ) : dyadicBelow n m < m := by
  have h2 : (0 : ℝ≥0) < 2 ^ n := by positivity
  have hx : 0 < m * 2 ^ n := by positivity
  have hc : 0 < ⌈m * 2 ^ n⌉₊ := Nat.ceil_pos.2 hx
  rw [dyadicBelow, dyadic, div_lt_iff₀ h2]
  have h1 : ((⌈m * 2 ^ n⌉₊ - 1 : ℕ) : ℝ≥0) + 1 = ⌈m * 2 ^ n⌉₊ := by
    exact_mod_cast Nat.sub_add_cancel hc
  have h3 := Nat.ceil_lt_add_one (R := ℝ≥0) hx.le
  rw [← h1] at h3
  exact lt_of_add_lt_add_right h3

omit Hx in
lemma tendsto_dyadicBelow (m : ℝ≥0) : Tendsto (fun n => dyadicBelow n m) atTop (𝓝 m) := by
  rcases eq_or_ne m 0 with rfl | hm
  · simp_rw [dyadicBelow_zero]
    exact tendsto_const_nhds
  have hpos : 0 < m := pos_iff_ne_zero.2 hm
  rw [← NNReal.tendsto_coe]
  have hpow : Tendsto (fun n : ℕ => ((m : ℝ) - ((1 / 2 : ℝ)) ^ n)) atTop (𝓝 ((m : ℝ) - 0)) :=
    tendsto_const_nhds.sub (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num))
  rw [sub_zero] at hpow
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le hpow tendsto_const_nhds (fun n => ?_)
    (fun n => (NNReal.coe_lt_coe.2 (dyadicBelow_lt hpos n)).le)
  have h2 : (0 : ℝ) < 2 ^ n := by positivity
  have hc : 0 < ⌈m * 2 ^ n⌉₊ := Nat.ceil_pos.2 (by positivity)
  have hle : (m : ℝ) * 2 ^ n ≤ (⌈m * 2 ^ n⌉₊ : ℝ) := by
    exact_mod_cast Nat.le_ceil (m * 2 ^ n)
  have hsub : ((⌈m * 2 ^ n⌉₊ - 1 : ℕ) : ℝ) = (⌈m * 2 ^ n⌉₊ : ℝ) - 1 := by
    rw [Nat.cast_sub hc]
    simp
  show (m : ℝ) - (1 / 2) ^ n ≤ ((dyadic n (⌈m * 2 ^ n⌉₊ - 1) : ℝ≥0) : ℝ)
  rw [coe_dyadic, le_div_iff₀ h2, hsub, sub_mul, ← mul_pow]
  norm_num
  linarith

end Pathwise

section Identity

variable {pos : V → Euc d} {U : Set (Euc d)} {W : Set L} {e : L → V} {x : Trajectory V} {Y : C(ℝ≥0, Euc d)}

/-- **The stopped interpolated path is a functional of the stopped trajectory.** -/
theorem LocalTrajectory.stopAt_eq_stoppedPathOf (Hx : LocalTrajectory pos U W e x Y) (hU : IsOpen U) (r : ℝ≥0) :
    stopAt Y (interpolatedExitTime pos U x) r = stoppedPathOf (pos ∘ e) U W (stoppedLocal (e '' W) e x) r := by
  rw [stoppedPathOf, Hx.exitTimeOf_eq hU]
  set τ := interpolatedExitTime pos U x with hτ
  set m := cutTime τ r with hm
  have hmin_ne : min (r : ℝ≥0∞) τ ≠ ⊤ := ne_top_of_le_ne_top ENNReal.coe_ne_top (min_le_left _ _)
  have hmle : (m : ℝ≥0∞) ≤ τ := by
    rw [hm, cutTime, ENNReal.coe_toNNReal hmin_ne]
    exact min_le_right _ _
  have hstop : stopAt Y τ r = Y m := by
    rw [stopAt_apply]
    by_cases hτtop : τ = ⊤
    · simp [hτtop, hm, cutTime]
    · simp only [hτtop, ↓reduceIte]
      congr 1
      rw [hm, cutTime]
      conv_rhs => rw [← ENNReal.coe_toNNReal hτtop, ← ENNReal.coe_min, ENNReal.toNNReal_coe]
  rw [hstop]
  have hval : ∀ n, interpolationLimit (pos ∘ e) (stoppedLocal (e '' W) e x) (dyadicBelow n m) = Y (dyadicBelow n m) := by
    intro n
    rcases eq_or_ne m 0 with hm0 | hm0
    · rw [hm0, dyadicBelow_zero]
      by_cases hT0 : hitT (e '' W)ᶜ x = ((0 : ℝ≥0) : WithTop ℝ≥0)
      · exact Hx.interpolationLimit_zero hT0
      · obtain ⟨l, hl⟩ := Hx.start
        refine Hx.interpolationLimit_eq ?_ ⟨_, hl⟩
        refine lt_of_le_of_ne ?_ (Ne.symm hT0)
        cases hitT (e '' W)ᶜ x with
        | top => exact le_top
        | coe a => exact WithTop.coe_le_coe.2 zero_le
    · have hlt := dyadicBelow_lt (pos_iff_ne_zero.2 hm0) n
      refine Hx.interpolationLimit_eq ?_ (Hx.dyadic_some n _)
      cases hT : hitT (e '' W)ᶜ x with
      | top => exact WithTop.coe_lt_top _
      | coe t₁ =>
        have h1 : ((dyadicBelow n m : ℝ≥0) : ℝ≥0∞) < t₁ :=
          (ENNReal.coe_lt_coe.2 hlt).trans_le (hmle.trans (Hx.exit_le hT))
        exact WithTop.coe_lt_coe.2 (ENNReal.coe_lt_coe.1 h1)
  have hlim : Tendsto (fun n => Y (dyadicBelow n m)) atTop (𝓝 (Y m)) :=
    Y.continuous.continuousAt.tendsto.comp (tendsto_dyadicBelow m)
  simp_rw [hval]
  exact hlim.limUnder_eq.symm

end Identity

end ParameterizedWalk
