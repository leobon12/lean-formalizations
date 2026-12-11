import ParameterizedWalk.Coupling.StoppedLocal
import ParameterizedWalk.Frozen.StopTime

/-!
# The supremum of (1.18) is a measurable function of the stopped trajectory (PW-WP3D)

Blueprint W1 Setup 1.4 ("(1.18) depends only on the stopped path"), Theorem 1.10, W4 Theorem 7.D(c). Let `x` be a regular trajectory
of a walk, `τ = τ^n_U` the exit time of its interpolation, `ξ = stoppedLocal S e x` the trajectory stopped at the hitting time of `Sᶜ`,
`S = e '' W`, relabelled by the local vertices, and `c` a continuous path. No continuous version of the interpolation is needed.

* `iSup_stopped_eq_iSup_denseSeq`: the supremum over the times `t` with `x_{t ∧ τ} ≠ ∞` is a supremum along a dense sequence;
* `RegularLocal.ne_none_iff`, `RegularLocal.stoppedPathOf_eq`: `x_{t ∧ τ} ≠ ∞` and the interpolated position `X^n_{t ∧ τ}` are read off `ξ`;
* `stoppedSupOf`, `measurable_stoppedSupOf`: the supremum, as a measurable functional of `(ξ, c)` for the cylinder σ-algebras;
* `RegularLocal.iSup_stopped_eq_stoppedSupOf`: the pathwise identity.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal

universe u

namespace ParameterizedWalk

open BouRabeeGwynne ReflectedWalk Theorem16

variable {d : ℕ}

/-! ## The stopped time -/

lemma stopTime_le_exit (t : ℝ≥0) (τ : ℝ≥0∞) : (stopTime t τ : ℝ≥0∞) ≤ τ := by
  rw [stopTime]
  by_cases hτ : τ = ⊤
  · simp [hτ]
  · simp only [hτ, ↓reduceIte]
    rw [← ENNReal.coe_toNNReal hτ, ENNReal.toNNReal_coe]
    exact ENNReal.coe_le_coe.2 (min_le_right _ _)

lemma cutTime_eq_stopTime (τ : ℝ≥0∞) (t : ℝ≥0) : cutTime τ t = stopTime t τ := by
  rw [cutTime, stopTime]
  by_cases hτ : τ = ⊤
  · simp [hτ]
  · simp only [hτ, ↓reduceIte]
    conv_lhs => rw [← ENNReal.coe_toNNReal hτ, ← ENNReal.coe_min, ENNReal.toNNReal_coe]

lemma stopTime_of_lt {t : ℝ≥0} {τ : ℝ≥0∞} (h : (t : ℝ≥0∞) < τ) : stopTime t τ = t := by
  rw [stopTime]
  by_cases hτ : τ = ⊤
  · simp [hτ]
  · simp only [hτ, ↓reduceIte]
    refine min_eq_left ?_
    rw [← ENNReal.coe_le_coe, ENNReal.coe_toNNReal hτ]
    exact h.le

lemma stopTime_of_le {t : ℝ≥0} {τ : ℝ≥0∞} (hτ : τ ≠ ⊤) (h : τ.toNNReal ≤ t) : stopTime t τ = τ.toNNReal := by
  rw [stopTime]
  simp only [hτ, ↓reduceIte]
  exact min_eq_right h

/-! ## The supremum along a dense sequence -/

section Dense

variable {V : Type*} {pos : V → Euc d} {x : ℝ≥0 → Option V} {τ : ℝ≥0∞} {c : ℝ≥0 → Euc d}

/-- Along a dense sequence of times, the bound at the finite values of `x_{t ∧ τ}` gives the bound at all of them: the position at
`t ∧ τ` is right continuous along finite values, and `c` is continuous (blueprint W4 §7: "the suprema may be taken over rational times"). -/
theorem edist_stopped_le_of_denseSeq (hhold : HasCompleteHoldingIntervals x) (hc : Continuous c) {θ : ℝ≥0∞}
    (h : ∀ i, x (stopTime (TopologicalSpace.denseSeq ℝ≥0 i) τ) ≠ none →
      edist (interpolatedPosition pos x (stopTime (TopologicalSpace.denseSeq ℝ≥0 i) τ)) (c (TopologicalSpace.denseSeq ℝ≥0 i)) ≤ θ)
    {t : ℝ≥0} (ht : x (stopTime t τ) ≠ none) : edist (interpolatedPosition pos x (stopTime t τ)) (c t) ≤ θ := by
  have hu := TopologicalSpace.denseRange_denseSeq ℝ≥0
  by_cases hτt : (t : ℝ≥0∞) < τ
  · rw [stopTime_of_lt hτt] at ht ⊢
    obtain ⟨v, hv⟩ := Option.ne_none_iff_exists'.1 ht
    obtain ⟨w, a, b, hI, hmem⟩ := hhold t v hv
    obtain ⟨r, hr₁, hr₂⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 hτt
    have hr₁' : t < r := ENNReal.coe_lt_coe.1 hr₁
    set b' := min b r with hb'
    have htb' : t < b' := lt_min hmem.2 hr₁'
    have hclosed : IsClosed {q : ℝ≥0 | edist (affinePiece (pos v) (pos w) a b q) (c q) ≤ θ} :=
      isClosed_le ((continuous_affinePiece _ _ _ _).edist hc) continuous_const
    have hdense : Ioo t b' ⊆ closure (Ioo t b' ∩ range (TopologicalSpace.denseSeq ℝ≥0)) :=
      hu.open_subset_closure_inter isOpen_Ioo
    have hsub : Ioo t b' ∩ range (TopologicalSpace.denseSeq ℝ≥0) ⊆
        {q : ℝ≥0 | edist (affinePiece (pos v) (pos w) a b q) (c q) ≤ θ} := by
      rintro q ⟨⟨hq₁, hq₂⟩, i, rfl⟩
      have hqτ : ((TopologicalSpace.denseSeq ℝ≥0 i : ℝ≥0) : ℝ≥0∞) < τ :=
        (ENNReal.coe_lt_coe.2 (hq₂.trans_le (min_le_right _ _))).trans hr₂
      have hqI : TopologicalSpace.denseSeq ℝ≥0 i ∈ Ico a b := ⟨hmem.1.trans hq₁.le, hq₂.trans_le (min_le_left _ _)⟩
      have hi := h i
      rw [stopTime_of_lt hqτ, interpolatedPosition_eq_interpolation, interpolation_eq_of_mem hI hqI] at hi
      exact hi (by rw [hI.eq_some hqI]; simp)
    have hIoo : Ioo t b' ⊆ {q : ℝ≥0 | edist (affinePiece (pos v) (pos w) a b q) (c q) ≤ θ} :=
      hdense.trans (closure_minimal hsub hclosed)
    have hcl : t ∈ closure (Ioo t b') := by
      rw [closure_Ioo htb'.ne]
      exact ⟨le_rfl, htb'.le⟩
    have htmem := closure_minimal hIoo hclosed hcl
    rw [interpolatedPosition_eq_interpolation, interpolation_eq_of_mem hI hmem]
    exact htmem
  · have hτtop : τ ≠ ⊤ := fun hc' => hτt (by rw [hc']; exact ENNReal.coe_lt_top)
    set τ' := τ.toNNReal with hτ'
    have hτ'coe : (τ' : ℝ≥0∞) = τ := ENNReal.coe_toNNReal hτtop
    have hτ't : τ' ≤ t := by
      rw [← ENNReal.coe_le_coe, hτ'coe]
      exact not_lt.1 hτt
    rw [stopTime_of_le hτtop hτ't] at ht ⊢
    have hclosed : IsClosed {q : ℝ≥0 | edist (interpolatedPosition pos x τ') (c q) ≤ θ} :=
      isClosed_le (continuous_const.edist hc) continuous_const
    have hdense : Ioi τ' ⊆ closure (Ioi τ' ∩ range (TopologicalSpace.denseSeq ℝ≥0)) :=
      hu.open_subset_closure_inter isOpen_Ioi
    have hsub : Ioi τ' ∩ range (TopologicalSpace.denseSeq ℝ≥0) ⊆
        {q : ℝ≥0 | edist (interpolatedPosition pos x τ') (c q) ≤ θ} := by
      rintro q ⟨hq, i, rfl⟩
      have hi := h i
      rw [stopTime_of_le hτtop (le_of_lt hq)] at hi
      exact hi ht
    have hIoi : Ioi τ' ⊆ {q : ℝ≥0 | edist (interpolatedPosition pos x τ') (c q) ≤ θ} :=
      hdense.trans (closure_minimal hsub hclosed)
    have hcl : t ∈ closure (Ioi τ') := by
      rw [closure_Ioi]
      exact hτ't
    exact closure_minimal hIoi hclosed hcl

/-- **The supremum of (1.18) is a supremum along a dense sequence of times.** -/
theorem iSup_stopped_eq_iSup_denseSeq (hhold : HasCompleteHoldingIntervals x) (hc : Continuous c) :
    (⨆ t ∈ {t : ℝ≥0 | x (stopTime t τ) ≠ none}, edist (interpolatedPosition pos x (stopTime t τ)) (c t)) =
      ⨆ i : ℕ, ⨆ _ : x (stopTime (TopologicalSpace.denseSeq ℝ≥0 i) τ) ≠ none,
        edist (interpolatedPosition pos x (stopTime (TopologicalSpace.denseSeq ℝ≥0 i) τ)) (c (TopologicalSpace.denseSeq ℝ≥0 i)) := by
  apply le_antisymm
  · refine iSup₂_le fun t ht => edist_stopped_le_of_denseSeq hhold hc (fun i hi => ?_) ht
    exact le_iSup₂_of_le i hi le_rfl
  · refine iSup₂_le fun i hi => ?_
    exact le_iSup₂_of_le (TopologicalSpace.denseSeq ℝ≥0 i) hi le_rfl

end Dense

/-! ## The left limit of the position at a vertex time -/

section LeftLimit

variable {V : Type*} {pos : V → Euc d} {x : ℝ≥0 → Option V}

/-- At a positive vertex time, the interpolated position is the limit of the positions at the dyadic times before it: the time is
inside a holding interval, or at its left end, where the preceding holding interval ends. -/
theorem tendsto_interpolatedPosition_dyadicBelow (hhold : HasCompleteHoldingIntervals x) (hchain : HoldingIntervalsChain x) {r : ℝ≥0}
    (hr : 0 < r) {v : V} (hv : x r = some v) :
    Tendsto (fun n => interpolatedPosition pos x (dyadicBelow n r)) atTop (𝓝 (interpolatedPosition pos x r)) := by
  obtain ⟨w, s, b, hI, hmem⟩ := hhold r v hv
  have hbelow : ∀ {a : ℝ≥0}, a < r → ∀ᶠ n in atTop, a < dyadicBelow n r := fun ha =>
    (tendsto_dyadicBelow r).eventually (eventually_gt_nhds ha)
  have hvalr : interpolatedPosition pos x r = affinePiece (pos v) (pos w) s b r := by
    rw [interpolatedPosition_eq_interpolation, interpolation_eq_of_mem hI hmem]
  rcases hmem.1.eq_or_lt with hsr | hsr
  · -- the left end: the preceding holding interval
    subst hsr
    obtain ⟨u, s', hI'⟩ := hchain v w s b hI hr
    have hlim : Tendsto (fun n => affinePiece (pos u) (pos v) s' s (dyadicBelow n s)) atTop (𝓝 (pos v)) := by
      have h1 := (continuous_affinePiece (pos u) (pos v) s' s).continuousAt.tendsto.comp (tendsto_dyadicBelow s)
      rwa [affinePiece_right _ _ hI'.lt] at h1
    rw [hvalr, affinePiece_left]
    refine hlim.congr' ?_
    filter_upwards [hbelow hI'.lt] with n hn
    rw [interpolatedPosition_eq_interpolation, interpolation_eq_of_mem hI' ⟨hn.le, dyadicBelow_lt hr n⟩]
  · rw [hvalr]
    have hlim := (continuous_affinePiece (pos v) (pos w) s b).continuousAt.tendsto.comp (tendsto_dyadicBelow r)
    refine hlim.congr' ?_
    filter_upwards [hbelow hsr] with n hn
    rw [interpolatedPosition_eq_interpolation,
      interpolation_eq_of_mem hI ⟨hn.le, (dyadicBelow_lt hr n).trans hmem.2⟩]
    rfl

end LeftLimit

/-! ## Reading the position off the stopped trajectory -/

namespace RegularLocal

variable {L V : Type u} {pos : V → Euc d} {U : Set (Euc d)} {W : Set L} {e : L → V} {x : Trajectory V}
  (Hx : RegularLocal pos U W e x)

include Hx

/-- The value at the hitting time of `Sᶜ`, if it is a vertex, is a local vertex. -/
lemma mem_range_of_hitT {t₁ : ℝ≥0} (hT : hitT (e '' W)ᶜ x = t₁) {p : V} (hp : x t₁ = some p) : p ∈ range e := by
  have hpS : p ∉ e '' W := by
    rcases hit_or_none_of_hitT_eq Hx.reg hT with ⟨p', hp', hpv⟩ | h
    · rw [hp] at hpv
      exact Option.some.inj hpv ▸ hp'
    · rw [hp] at h
      exact absurd h (by simp)
  obtain ⟨w, s, b, hI, hmem⟩ := Hx.regular.hold t₁ p hp
  have hst : s = t₁ := by
    refine le_antisymm hmem.1 (not_lt.1 fun hlt => ?_)
    have h1 : hitT (e '' W)ᶜ x ≤ (s : WithTop ℝ≥0) :=
      hitT_le_of_mem_image ⟨p, hpS, by rw [hI.left_eq_some]⟩
    rw [hT] at h1
    exact absurd (WithTop.coe_le_coe.1 h1) (not_le.2 hlt)
  subst hst
  rcases eq_or_ne s 0 with rfl | hs
  · obtain ⟨l, hl⟩ := Hx.start
    rw [hp] at hl
    exact ⟨l, (Option.some.inj hl).symm⟩
  · obtain ⟨u, s', hI'⟩ := Hx.chain p w s b hI (pos_iff_ne_zero.2 hs)
    refine Hx.jump u p s' s hI' ?_
    by_contra hu
    have h1 : hitT (e '' W)ᶜ x ≤ (s' : WithTop ℝ≥0) :=
      hitT_le_of_mem_image ⟨u, hu, by rw [hI'.left_eq_some]⟩
    rw [hT] at h1
    exact absurd (WithTop.coe_le_coe.1 h1) (not_le.2 hI'.lt)

/-- **Before the exit time, `x` and the stopped trajectory are at a vertex at the same times.** -/
theorem ne_none_iff {r : ℝ≥0} (hr : (r : ℝ≥0∞) ≤ interpolatedExitTime pos U x) :
    stoppedLocal (e '' W) e x r ≠ none ↔ x r ≠ none := by
  classical
  have hrel : ∀ {o : Option V}, o = none → relabel e o = none := by
    rintro _ rfl
    rfl
  by_cases hlt : (r : WithTop ℝ≥0) < hitT (e '' W)ᶜ x
  · have hval : stoppedLocal (e '' W) e x r = relabel e (x r) := by
      simp only [stoppedLocal, stoppedAt_of_lt_hitT Hx.reg hlt]
    cases hxr : x r with
    | none => simp [hval, hxr, hrel]
    | some v =>
      obtain ⟨lv, -, -, -, -, -, rfl, -, -⟩ := Hx.exists_holding hlt hxr
      have : relabel e (x r) = some lv := (relabel_eq_some_iff Hx.inj).2 hxr
      simp [hval, this]
  · rw [not_lt] at hlt
    cases hT : hitT (e '' W)ᶜ x with
    | top => rw [hT] at hlt; exact absurd hlt (not_le.2 (WithTop.coe_lt_top _))
    | coe t₁ =>
      have h1 : t₁ ≤ r := WithTop.coe_le_coe.1 (hT ▸ hlt)
      have h2 : r ≤ t₁ := ENNReal.coe_le_coe.1 (hr.trans (Hx.exit_le hT))
      have hrt : r = t₁ := le_antisymm h2 h1
      subst hrt
      have hval : stoppedLocal (e '' W) e x r = relabel e (x r) := by
        simp only [stoppedLocal, stoppedAt_of_hitT_le Hx.reg hT le_rfl]
      cases hxr : x r with
      | none => simp [hval, hxr, hrel]
      | some p =>
        obtain ⟨l, rfl⟩ := Hx.mem_range_of_hitT hT hxr
        have : relabel e (x r) = some l := (relabel_eq_some_iff Hx.inj).2 hxr
        simp [hval, this]

/-- The limit functional of the stopped trajectory at time `0`, when the walk starts off `S`. -/
lemma interpolationLimit_zero_of_hitT (hT : hitT (e '' W)ᶜ x = ((0 : ℝ≥0) : WithTop ℝ≥0)) :
    interpolationLimit (pos ∘ e) (stoppedLocal (e '' W) e x) 0 = interpolatedPosition pos x 0 := by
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
  rw [hlim, interpolatedPosition_eq_interpolation, interpolation_eq_of_mem hI hmem, affinePiece_left]

/-- **The interpolated position at a finite value of `x_{t ∧ τ}` is read off the stopped trajectory.** -/
theorem stoppedPathOf_eq (hU : IsOpen U) {t : ℝ≥0} (ht : x (stopTime t (interpolatedExitTime pos U x)) ≠ none) :
    stoppedPathOf (pos ∘ e) U W (stoppedLocal (e '' W) e x) t =
      interpolatedPosition pos x (stopTime t (interpolatedExitTime pos U x)) := by
  rw [stoppedPathOf, Hx.exitTimeOf_eq hU, cutTime_eq_stopTime]
  set τ := interpolatedExitTime pos U x with hτ
  set r := stopTime t τ with hr
  have hrτ : (r : ℝ≥0∞) ≤ τ := stopTime_le_exit t τ
  obtain ⟨v, hv⟩ := Option.ne_none_iff_exists'.1 ht
  rcases eq_or_ne r 0 with hr0 | hr0
  · have hconst : ∀ n, interpolationLimit (pos ∘ e) (stoppedLocal (e '' W) e x) (dyadicBelow n r) =
        interpolatedPosition pos x r := by
      intro n
      rw [hr0, dyadicBelow_zero]
      by_cases hT0 : hitT (e '' W)ᶜ x = ((0 : ℝ≥0) : WithTop ℝ≥0)
      · exact Hx.interpolationLimit_zero_of_hitT hT0
      · have h0 : ((0 : ℝ≥0) : WithTop ℝ≥0) < hitT (e '' W)ᶜ x := by
          refine lt_of_le_of_ne ?_ (Ne.symm hT0)
          cases hitT (e '' W)ᶜ x with
          | top => exact le_top
          | coe a => exact WithTop.coe_le_coe.2 zero_le
        have hv0 : x 0 = some v := hr0 ▸ hv
        exact Hx.interpolationLimit_eq h0 hv0
    simp_rw [hconst]
    exact tendsto_const_nhds.limUnder_eq
  · have hrpos : 0 < r := pos_iff_ne_zero.2 hr0
    have hval : ∀ n, interpolationLimit (pos ∘ e) (stoppedLocal (e '' W) e x) (dyadicBelow n r) =
        interpolatedPosition pos x (dyadicBelow n r) := by
      intro n
      have hlt : ((dyadicBelow n r : ℝ≥0) : ℝ≥0∞) < τ := (ENNReal.coe_lt_coe.2 (dyadicBelow_lt hrpos n)).trans_le hrτ
      obtain ⟨u, hu⟩ := Hx.dyadic_some n (⌈r * 2 ^ n⌉₊ - 1)
      exact Hx.interpolationLimit_eq (Hx.lt_hitT_of_lt_exit hlt) hu
    simp_rw [hval]
    exact (tendsto_interpolatedPosition_dyadicBelow Hx.regular.hold Hx.chain hrpos hv).limUnder_eq

end RegularLocal

/-! ## The functional -/

section Functional

variable {L : Type u} [Countable L]

/-- The stopped trajectory is at a vertex at the time `t ∧ τ`, in a form that is jointly measurable. -/
def AliveAt (pos : L → Euc d) (U : Set (Euc d)) (W : Set L) (ξ : Trajectory L) (t : ℝ≥0) : Prop :=
  ∃ v, ValueAt ξ (cutTime (exitTimeOf pos U W ξ) t) v

omit [Countable L] in
lemma aliveAt_iff {pos : L → Euc d} {U : Set (Euc d)} {W : Set L} {ξ : Trajectory L} (hreg : RightRegular ξ) {t : ℝ≥0} :
    AliveAt pos U W ξ t ↔ ξ (cutTime (exitTimeOf pos U W ξ) t) ≠ none := by
  simp only [AliveAt, valueAt_iff hreg, Option.ne_none_iff_exists']

lemma measurableSet_aliveAt (pos : L → Euc d) {U : Set (Euc d)} (hU : IsOpen U) (W : Set L) (t : ℝ≥0) :
    MeasurableSet {ξ : Trajectory L | AliveAt pos U W ξ t} := by
  have hcut : Measurable fun ξ : Trajectory L => cutTime (exitTimeOf pos U W ξ) t :=
    ENNReal.measurable_toNNReal.comp (measurable_const.min (measurable_exitTimeOf pos hU W))
  have hset : {ξ : Trajectory L | AliveAt pos U W ξ t} =
      ⋃ v : L, (fun ξ : Trajectory L => (ξ, cutTime (exitTimeOf pos U W ξ) t)) ⁻¹' {p | ValueAt p.1 p.2 v} := by
    ext ξ
    simp [AliveAt]
  rw [hset]
  exact MeasurableSet.iUnion fun v => (measurable_id.prodMk hcut) (measurableSet_valueAt v)

open Classical in
/-- **The supremum of (1.18), as a functional of the stopped trajectory `ξ` and the path `c`.** -/
noncomputable def stoppedSupOf (pos : L → Euc d) (U : Set (Euc d)) (W : Set L) (ξ : Trajectory L) (c : ℝ≥0 → Euc d) : ℝ≥0∞ :=
  ⨆ i : ℕ, if AliveAt pos U W ξ (TopologicalSpace.denseSeq ℝ≥0 i) then
    edist (stoppedPathOf pos U W ξ (TopologicalSpace.denseSeq ℝ≥0 i)) (c (TopologicalSpace.denseSeq ℝ≥0 i)) else 0

/-- **The functional is measurable** for the cylinder σ-algebras. -/
theorem measurable_stoppedSupOf (pos : L → Euc d) {U : Set (Euc d)} (hU : IsOpen U) (W : Set L) :
    Measurable fun q : Trajectory L × (ℝ≥0 → Euc d) => stoppedSupOf pos U W q.1 q.2 := by
  classical
  refine Measurable.iSup fun i => Measurable.ite ?_ ?_ measurable_const
  · exact measurable_fst (measurableSet_aliveAt pos hU W _)
  · have h1 : Measurable fun q : Trajectory L × (ℝ≥0 → Euc d) =>
        stoppedPathOf pos U W q.1 (TopologicalSpace.denseSeq ℝ≥0 i) :=
      (measurable_stoppedPathOf pos hU W _).comp measurable_fst
    have h2 : Measurable fun q : Trajectory L × (ℝ≥0 → Euc d) => q.2 (TopologicalSpace.denseSeq ℝ≥0 i) :=
      (measurable_pi_apply _).comp measurable_snd
    exact h1.edist h2

end Functional

/-! ## The pathwise identity -/

/-- **The supremum of (1.18) is the functional of the stopped trajectory**, for a regular trajectory and a continuous path. -/
theorem RegularLocal.iSup_stopped_eq_stoppedSupOf {L V : Type u} [Countable L] {pos : V → Euc d} {U : Set (Euc d)} {W : Set L}
    {e : L → V} {x : Trajectory V} (Hx : RegularLocal pos U W e x) (hU : IsOpen U) {c : ℝ≥0 → Euc d} (hc : Continuous c) :
    (⨆ t ∈ {t : ℝ≥0 | x (stopTime t (interpolatedExitTime pos U x)) ≠ none},
        edist (interpolatedPosition pos x (stopTime t (interpolatedExitTime pos U x))) (c t)) =
      stoppedSupOf (pos ∘ e) U W (stoppedLocal (e '' W) e x) c := by
  classical
  rw [iSup_stopped_eq_iSup_denseSeq Hx.regular.hold hc, stoppedSupOf]
  refine iSup_congr fun i => ?_
  set q := TopologicalSpace.denseSeq ℝ≥0 i
  have hiff : AliveAt (pos ∘ e) U W (stoppedLocal (e '' W) e x) q ↔ x (stopTime q (interpolatedExitTime pos U x)) ≠ none := by
    rw [aliveAt_iff Hx.reg', Hx.exitTimeOf_eq hU, cutTime_eq_stopTime]
    exact Hx.ne_none_iff (stopTime_le_exit _ _)
  by_cases h : x (stopTime q (interpolatedExitTime pos U x)) ≠ none
  · simp only [hiff, h, ne_eq, not_false_eq_true, iSup_pos, ↓reduceIte]
    rw [Hx.stoppedPathOf_eq hU h]
  · simp only [hiff, h, ↓reduceIte, iSup_false]
    rfl

end ParameterizedWalk
