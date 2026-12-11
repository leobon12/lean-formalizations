import ParameterizedWalk.Walk.Locality

/-!
# The exit time as a functional of the stopped trajectory, without a continuous version

Paper Theorem 1.10 has no continuous version of the interpolated walk (the singular set need not be totally disconnected), so PW-WP3C's `LocalTrajectory.exitTimeOf_eq` does not apply as it stands: its structure
`LocalTrajectory` contains a continuous interpolation. This file gives the same facts for a regular trajectory alone (the proofs follow PW-WP3C's `Walk/LocalPath.lean`, with the interpolation `interpolation pos x 0`):

* `interpolatedExitTime_eq_exitTimeLimit_of_regular`;
* `RegularLocal`: the pathwise inputs;
* `RegularLocal.exitTimeOf_eq`: `τ^n_U` is computed from the stopped trajectory;
* `RegularLocal.interpolationLimit_eq`: the interpolated position before `τ^n_U` is computed from the stopped trajectory.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal

universe u

namespace ParameterizedWalk

open BouRabeeGwynne ReflectedWalk Theorem16

variable {d : ℕ} {L V : Type u}

/-- The exit time of the unmodified interpolated walk is `exitTimeLimit`, for every regular trajectory, without a continuous interpolation. -/
theorem interpolatedExitTime_eq_exitTimeLimit_of_regular {pos : V → Euc d} {U : Set (Euc d)} (hU : IsOpen U) {x : ℝ≥0 → Option V}
    (hx : IsRegularTrajectory x) : interpolatedExitTime pos U x = exitTimeLimit pos U x := by
  have hyeq : interpolatedPosition pos x = interpolation pos x 0 := interpolatedPosition_eq_interpolation pos x
  apply le_antisymm
  · -- every finite candidate is an exit time
    refine le_iInf fun n => le_iInf fun k => ?_
    unfold exitCandidate
    split_ifs with hc
    · obtain ⟨hsome, hleaves⟩ := hc
      obtain ⟨v, hv⟩ := Option.isSome_iff_exists.1 hsome
      obtain ⟨w, s, t, hI, hmem⟩ := hx.hold _ v hv
      rw [hv, posAt_some, nextLimit_eq pos hx.rightRegular hI hmem] at hleaves ⊢
      rw [entryLimit_eq hx.rightRegular hI hmem, exitLimit_eq hx.rightRegular hI hmem]
      obtain ⟨hθ1, hθU⟩ := segmentExitParam_mem hU hleaves
      set θ := segmentExitParam U (pos v) (pos w) with hθdef
      have hst : s ≤ t := hI.lt.le
      have hsr : s ≤ s + (t - s) * θ := le_self_add
      have hrt : s + (t - s) * θ ≤ t := by
        calc s + (t - s) * θ ≤ s + (t - s) * 1 := by gcongr
          _ = t := by rw [mul_one, add_tsub_cancel_of_le hst]
      have hpar : (((s + (t - s) * θ : ℝ≥0) : ℝ) - s) / ((t : ℝ) - s) = (θ : ℝ) := by
        have hts : (t : ℝ) - s ≠ 0 := sub_ne_zero.2 (NNReal.coe_lt_coe.2 hI.lt).ne'
        rw [NNReal.coe_add, NNReal.coe_mul, NNReal.coe_sub hst]
        field_simp
        ring
      have hyr : interpolatedPosition pos x (s + (t - s) * θ) = AffineMap.lineMap (pos v) (pos w) (θ : ℝ) := by
        rw [hyeq, interpolation_eq_on_Icc hx.hold hI ⟨hsr, hrt⟩, affinePiece, hpar]
      have hxr : x (s + (t - s) * θ) ≠ none := by
        rcases eq_or_lt_of_le hrt with h | h
        · rw [h, hI.eq_some_right]
          exact Option.some_ne_none w
        · rw [hI.eq_some ⟨hsr, h⟩]
          exact Option.some_ne_none v
      exact iInf₂_le (f := fun (r : ℝ≥0) (_ : r ∈ {t : ℝ≥0 | x t ≠ none ∧ interpolatedPosition pos x t ∉ U}) => (r : ℝ≥0∞))
        (s + (t - s) * θ) ⟨hxr, by rw [hyr]; exact hθU⟩
    · exact le_top
  · -- every exit time bounds a candidate
    refine le_iInf₂ fun t ht => ?_
    obtain ⟨hxt, hyt⟩ := ht
    obtain ⟨v, hv⟩ := Option.ne_none_iff_exists'.1 hxt
    obtain ⟨w, s, t', hI, hmem⟩ := hx.hold t v hv
    obtain ⟨n, k, hk1, hk2⟩ : ∃ n k, s < dyadic n k ∧ dyadic n k < t' :=
      let ⟨n, hn⟩ := (eventually_exists_dyadic_mem hI.lt).exists
      ⟨n, hn⟩
    have hqmem : dyadic n k ∈ Ico s t' := ⟨hk1.le, hk2⟩
    have hq : x (dyadic n k) = some v := hI.eq_some hqmem
    refine iInf_le_of_le n (iInf_le_of_le k ?_)
    have hst' : s ≤ t' := hI.lt.le
    set θ : ℝ≥0 := (t - s) / (t' - s) with hθdef
    have hθ1 : θ ≤ 1 := by
      rw [hθdef]
      refine div_le_one_of_le₀ ?_ zero_le
      exact tsub_le_tsub_right hmem.2.le s
    have hθcoe : (θ : ℝ) = ((t : ℝ) - s) / ((t' : ℝ) - s) := by
      rw [hθdef, NNReal.coe_div, NNReal.coe_sub hmem.1, NNReal.coe_sub hst']
    have hline : AffineMap.lineMap (pos v) (pos w) (θ : ℝ) = interpolatedPosition pos x t := by
      rw [hθcoe, hyeq, interpolation_eq_of_mem hI hmem]
      rfl
    have hθU : AffineMap.lineMap (pos v) (pos w) (θ : ℝ) ∉ U := by
      rw [hline]
      exact hyt
    have hleaves : SegmentLeaves U (pos v) (pos w) := ⟨θ, hθ1, hθU⟩
    have hcond : (x (dyadic n k)).isSome ∧ SegmentLeaves U (posAt pos (x (dyadic n k)))
        (nextLimit pos x (dyadic n k)) := by
      rw [hq, posAt_some, nextLimit_eq pos hx.rightRegular hI hqmem]
      exact ⟨rfl, hleaves⟩
    unfold exitCandidate
    rw [ite_eq_left hcond, hq, posAt_some, nextLimit_eq pos hx.rightRegular hI hqmem,
      entryLimit_eq hx.rightRegular hI hqmem, exitLimit_eq hx.rightRegular hI hqmem]
    have hle : segmentExitParam U (pos v) (pos w) ≤ θ := segmentExitParam_le hθ1 hθU
    have hpos : t' - s ≠ 0 := (tsub_pos_of_lt hI.lt).ne'
    have hcalc : s + (t' - s) * θ = t := by
      rw [hθdef, mul_div_cancel₀ _ hpos, add_tsub_cancel_of_le hmem.1]
    rw [ENNReal.coe_le_coe, ← hcalc]
    gcongr

/-- The pathwise inputs: a regular trajectory of a walk, whose jumps from `e '' W` stay in the local vertices, positions off `e '' W` are off `U`, at a vertex at the dyadic times, started at a local vertex.
(PW-WP3C's `LocalTrajectory`, without a continuous interpolation.) -/
structure RegularLocal (pos : V → Euc d) (U : Set (Euc d)) (W : Set L) (e : L → V) (x : Trajectory V) : Prop where
  inj : Function.Injective e
  regular : IsRegularTrajectory x
  chain : HoldingIntervalsChain x
  jump : ∀ v w s t, IsHoldingInterval x v w s t → v ∈ e '' W → w ∈ range e
  off : ∀ v, v ∉ e '' W → pos v ∉ U
  dyadic_some : ∀ n k, ∃ v, x (dyadic n k) = some v
  start : ∃ l, x 0 = some (e l)

namespace RegularLocal

variable {pos : V → Euc d} {U : Set (Euc d)} {W : Set L} {e : L → V} {x : Trajectory V}
  (Hx : RegularLocal pos U W e x)

include Hx

lemma reg : RightRegular x := Hx.regular.rightRegular

lemma reg' : RightRegular (stoppedLocal (e '' W) e x) := rightRegular_stoppedLocal Hx.inj Hx.reg

/-- The holding interval through a time before the hitting time of `Sᶜ`. -/
lemma exists_holding {q : ℝ≥0} (hq : (q : WithTop ℝ≥0) < hitT (e '' W)ᶜ x) {v : V} (hv : x q = some v) :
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
lemma alive_iff (n k : ℕ) : stoppedLocal (e '' W) e x (dyadic n k) ∈ some '' W ↔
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
lemma exit_le {t₁ : ℝ≥0} (hT : hitT (e '' W)ᶜ x = t₁) : interpolatedExitTime pos U x ≤ t₁ := by
  refine le_of_forall_gt fun c hc => ?_
  obtain ⟨b, hb1, hb2⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 hc
  have hb1' : t₁ < b := ENNReal.coe_lt_coe.1 hb1
  obtain ⟨r, -, r2, p, hp, hpv⟩ := exists_hit_lt hT (tsub_pos_of_lt hb1')
  rw [add_tsub_cancel_of_le hb1'.le] at r2
  obtain ⟨w, s, t, hI, hmem⟩ := Hx.regular.hold r p hpv.symm
  have hys : interpolatedPosition pos x s = pos p := by
    rw [interpolatedPosition_eq_interpolation, interpolation_eq_of_mem hI ⟨le_rfl, hI.lt⟩, affinePiece]
    simp
  have hs : s ∈ {t : ℝ≥0 | x t ≠ none ∧ interpolatedPosition pos x t ∉ U} :=
    ⟨by rw [hI.left_eq_some]; exact Option.some_ne_none p, by rw [hys]; exact Hx.off p hp⟩
  calc _ ≤ (s : ℝ≥0∞) := iInf₂_le (f := fun (r : ℝ≥0) (_ : r ∈ {t : ℝ≥0 | x t ≠ none ∧ interpolatedPosition pos x t ∉ U}) => (r : ℝ≥0∞)) s hs
    _ ≤ r := ENNReal.coe_le_coe.2 hmem.1
    _ < b := ENNReal.coe_lt_coe.2 r2
    _ < c := hb2

/-- The infimum of the dead dyadic times is the hitting time. -/
lemma deadTimeOf_eq_top (hT : hitT (e '' W)ᶜ x = ⊤) : deadTimeOf W (stoppedLocal (e '' W) e x) = ⊤ := by
  classical
  simp only [deadTimeOf, iInf_eq_top]
  intro n k
  have : stoppedLocal (e '' W) e x (dyadic n k) ∈ some '' W := by
    rw [Hx.alive_iff, hT]
    exact WithTop.coe_lt_top _
  simp [this]

lemma deadTimeOf_eq {t₁ : ℝ≥0} (hT : hitT (e '' W)ᶜ x = t₁) : deadTimeOf W (stoppedLocal (e '' W) e x) = t₁ := by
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
lemma exitCandidate_eq {q : ℝ≥0} (hq : (q : WithTop ℝ≥0) < hitT (e '' W)ᶜ x) {v : V} (hv : x q = some v) :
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

/-- **The exit time `τ^n_U` is computed from the stopped trajectory**, without a continuous version. -/
theorem exitTimeOf_eq (hU : IsOpen U) :
    exitTimeOf (pos ∘ e) U W (stoppedLocal (e '' W) e x) = interpolatedExitTime pos U x := by
  classical
  have hrep := interpolatedExitTime_eq_exitTimeLimit_of_regular (pos := pos) hU Hx.regular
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

/-- Before the hitting time of `Sᶜ`, the interpolated position at a vertex time is computed from the stopped trajectory. -/
theorem interpolationLimit_eq {q : ℝ≥0} (hq : (q : WithTop ℝ≥0) < hitT (e '' W)ᶜ x) {v : V} (hv : x q = some v) :
    interpolationLimit (pos ∘ e) (stoppedLocal (e '' W) e x) q = interpolatedPosition pos x q := by
  obtain ⟨lv, lw, s, t, hI, hmem, rfl, -, htT⟩ := Hx.exists_holding hq hv
  have hI' := isHoldingInterval_stoppedLocal Hx.inj Hx.reg hI htT
  rw [interpolationLimit, (tendsto_approx_of_isHoldingInterval (pos := pos ∘ e) Hx.reg' hI' hmem).limUnder_eq,
    interpolatedPosition_eq_interpolation, interpolation_eq_of_mem hI hmem]
  rfl

/-- An interpolated position before the exit time of a set off which positions lie off `U` is before the hitting time. -/
lemma lt_hitT_of_lt_exit {q : ℝ≥0} (hq : (q : ℝ≥0∞) < interpolatedExitTime pos U x) : (q : WithTop ℝ≥0) < hitT (e '' W)ᶜ x := by
  cases hT : hitT (e '' W)ᶜ x with
  | top => exact WithTop.coe_lt_top _
  | coe t₁ =>
    have hle := Hx.exit_le hT
    exact WithTop.coe_lt_coe.2 (ENNReal.coe_lt_coe.1 (hq.trans_le hle))

/-- The stopped trajectory starts at the local vertex of the start. -/
lemma stoppedLocal_zero {l : L} (hl : x 0 = some (e l)) : stoppedLocal (e '' W) e x 0 = some l := by
  rw [stoppedLocal_eq_some_iff Hx.inj]
  cases hT : hitT (e '' W)ᶜ x with
  | top =>
    rw [stoppedAt_of_lt_hitT Hx.reg (by rw [hT]; exact WithTop.coe_lt_top _), hl]
  | coe t₁ =>
    rcases eq_or_ne t₁ 0 with rfl | ht₁
    · rw [stoppedAt_of_hitT_le Hx.reg hT le_rfl, hl]
    · have hlt : ((0 : ℝ≥0) : WithTop ℝ≥0) < hitT (e '' W)ᶜ x := by
        rw [hT]
        exact WithTop.coe_lt_coe.2 (pos_iff_ne_zero.2 ht₁)
      rw [stoppedAt_of_lt_hitT Hx.reg hlt, hl]

end RegularLocal

end ParameterizedWalk
