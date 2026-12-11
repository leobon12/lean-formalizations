import ParameterizedWalk.Path.HoldingIntervals
import ParameterizedWalk.Frozen.InterpolatesOn
import ParameterizedWalk.Frozen.InterpolatedExitTime

/-!
# The linear interpolation of a trajectory reflected off of `∞` and its continuity (PW-WP4A)

Blueprint W1 Setup 1.4(d),(f) and W2 Proposition 3.15: the interpolated walk `X^lin` is affine on every
holding interval `[s_k, s'_k)`, from the position `y_k` of the vertex to the position of the next vertex,
and at the `∞`-times it takes the values `i(ω_t)` of the ends (Proposition 3.14). This file is the
deterministic, pathwise part: for a trajectory `x : ℝ≥0 → Option V`, vertex positions `pos : V → Euc d`
and an arbitrary *extension* `Z : ℝ≥0 → Euc d` (its values are used at the `∞`-times only),

* `interpolation pos x Z` is the affine piece on the holding interval through `r`, and `Z r` elsewhere;
  the prototype's `interpolatedPosition pos x` is `interpolation pos x 0`
  (`interpolatedPosition_eq_interpolation`), and every `interpolation pos x Z` satisfies the prototype's
  `InterpolatesOn` (`interpolatesOn_interpolation`);
* **continuity** (`continuous_interpolation`, blueprint W2 Proposition 3.15, the argument of GMS
  `ContinuousInterpolation.continuous_interpolation`): if every vertex time is in a holding interval
  (`HasCompleteHoldingIntervals`), holding intervals starting at positive times are preceded by holding
  intervals ending there (`HoldingIntervalsChain`, blueprint W2 (G3)), and at every `∞`-time `t` the
  *ball condition* holds (`BallConditionAt`: near `t`, the values of `Z` at `∞`-times and both end
  positions of the holding intervals are close to `Z t` — what (G2) and (3.65) give in the proof of
  Proposition 3.15), then `interpolation pos x Z` is continuous;
* **uniqueness of continuous versions** (`eq_of_interpolatesOn`): two continuous paths that interpolate
  `x` coincide when the vertex times are dense; every continuous path interpolating `x` agrees with
  `interpolation pos x Z` at every vertex time (`InterpolatesOn.apply_eq_interpolation`);
* the exit time `interpolatedExitTime` of the prototype can be computed with any interpolating path
  (`interpolatedExitTime_eq_of_interpolatesOn`).

Template (ADAPT): `ReflectedGMS.ContinuousInterpolation` (`GMS/Process/ContinuousInterpolation.lean`),
planar `Plane = Euc 2`, ported to `Euc d` without the GMS cell structures. GMS works with a càdlàg
extension `Z` equal to the vertex positions at vertex times and an edge-jump hypothesis; here the
continuity at the start of a sojourn comes from `HoldingIntervalsChain` and the continuity at `∞`-times
from the ball condition, which is the form in which W2 Proposition 3.15 proves it.
-/

open Set Filter Topology Metric
open scoped NNReal ENNReal

namespace ParameterizedWalk

open BouRabeeGwynne

variable {d : ℕ} {V : Type*}

/-! ## Affine pieces -/

theorem continuous_affinePiece (a b : Euc d) (s t : ℝ≥0) :
    Continuous fun r => affinePiece a b s t r := by
  have h1 : Continuous fun r : ℝ≥0 => ((r : ℝ) - s) / ((t : ℝ) - s) :=
    (NNReal.continuous_coe.sub continuous_const).div_const _
  exact (AffineMap.lineMap_continuous (R := ℝ) (p := a) (q := b)).comp h1

@[simp] theorem affinePiece_left (a b : Euc d) (s t : ℝ≥0) : affinePiece a b s t s = a := by
  simp [affinePiece]

theorem affinePiece_right (a b : Euc d) {s t : ℝ≥0} (hst : s < t) :
    affinePiece a b s t t = b := by
  have hne : (t : ℝ) - s ≠ 0 := sub_ne_zero.2 (NNReal.coe_lt_coe.2 hst).ne'
  simp [affinePiece, div_self hne]

/-- The interpolation parameter of a time in `[s, t]` lies in `[0, 1]`. -/
theorem affineParam_mem {s t r : ℝ≥0} (hr : r ∈ Icc s t) (hst : s < t) :
    0 ≤ ((r : ℝ) - s) / ((t : ℝ) - s) ∧ ((r : ℝ) - s) / ((t : ℝ) - s) ≤ 1 := by
  have h1 : (s : ℝ) ≤ r := NNReal.coe_le_coe.2 hr.1
  have h2 : (r : ℝ) ≤ t := NNReal.coe_le_coe.2 hr.2
  have h3 : (s : ℝ) < t := NNReal.coe_lt_coe.2 hst
  refine ⟨div_nonneg (by linarith) (by linarith), ?_⟩
  rw [div_le_one (by linarith)]
  linarith

/-- The affine piece stays within `‖b - a‖` of its initial value. -/
theorem norm_affinePiece_sub_left_le (a b : Euc d) {s t r : ℝ≥0} (hr : r ∈ Icc s t)
    (hst : s < t) : ‖affinePiece a b s t r - a‖ ≤ ‖b - a‖ := by
  obtain ⟨h0, h1⟩ := affineParam_mem hr hst
  rw [affinePiece, AffineMap.lineMap_apply_module', add_sub_cancel_right, norm_smul,
    Real.norm_of_nonneg h0]
  exact mul_le_of_le_one_left (norm_nonneg _) h1

/-- The affine piece stays in every ball containing both of its end values. -/
theorem dist_affinePiece_lt {a b c : Euc d} {s t r : ℝ≥0} (hr : r ∈ Icc s t)
    (hst : s < t) {ε : ℝ} (ha : dist a c < ε) (hb : dist b c < ε) :
    dist (affinePiece a b s t r) c < ε := by
  obtain ⟨h0, h1⟩ := affineParam_mem hr hst
  rw [dist_eq_norm] at ha hb ⊢
  set θ : ℝ := ((r : ℝ) - s) / ((t : ℝ) - s) with hθ
  have hsplit : affinePiece a b s t r - c = (1 - θ) • (a - c) + θ • (b - c) := by
    rw [affinePiece, ← hθ, AffineMap.lineMap_apply_module]
    simp only [smul_sub, sub_smul, one_smul]
    abel
  have hle : ‖affinePiece a b s t r - c‖ ≤ (1 - θ) * ‖a - c‖ + θ * ‖b - c‖ := by
    rw [hsplit]
    refine (norm_add_le _ _).trans (le_of_eq ?_)
    rw [norm_smul, norm_smul, Real.norm_of_nonneg (sub_nonneg.2 h1), Real.norm_of_nonneg h0]
  have hm : max ‖a - c‖ ‖b - c‖ < ε := max_lt ha hb
  have e1 : (1 - θ) * ‖a - c‖ ≤ (1 - θ) * max ‖a - c‖ ‖b - c‖ :=
    mul_le_mul_of_nonneg_left (le_max_left _ _) (sub_nonneg.2 h1)
  have e2 : θ * ‖b - c‖ ≤ θ * max ‖a - c‖ ‖b - c‖ :=
    mul_le_mul_of_nonneg_left (le_max_right _ _) h0
  have e3 : (1 - θ) * max ‖a - c‖ ‖b - c‖ + θ * max ‖a - c‖ ‖b - c‖ = max ‖a - c‖ ‖b - c‖ := by
    ring
  linarith

/-! ## The interpolation -/

open Classical in
/-- **The interpolation of a trajectory** (blueprint W1 Setup 1.4(d), W2 Proposition 3.15): on the complete
holding interval `[s, t)` through `r`, at `v` and followed by `w`, the affine map from `pos v` to `pos w`;
at every other time (in particular at every `∞`-time) the value `Z r` of the extension. (GMS
`ContinuousInterpolation.interpolation`.) -/
noncomputable def interpolation (pos : V → Euc d) (x : ℝ≥0 → Option V) (Z : ℝ≥0 → Euc d)
    (r : ℝ≥0) : Euc d :=
  if h : ∃ p : V × V × ℝ≥0 × ℝ≥0,
      IsHoldingInterval x p.1 p.2.1 p.2.2.1 p.2.2.2 ∧ r ∈ Ico p.2.2.1 p.2.2.2 then
    affinePiece (pos h.choose.1) (pos h.choose.2.1) h.choose.2.2.1 h.choose.2.2.2 r
  else Z r

/-- The prototype's `interpolatedPosition` is the interpolation with the junk extension `0`. -/
theorem interpolatedPosition_eq_interpolation (pos : V → Euc d) (x : ℝ≥0 → Option V) :
    interpolatedPosition pos x = interpolation pos x 0 := by
  funext r
  rfl

variable {pos : V → Euc d} {x : ℝ≥0 → Option V} {Z : ℝ≥0 → Euc d}

theorem interpolation_eq_of_mem {v w : V} {s t r : ℝ≥0} (h : IsHoldingInterval x v w s t)
    (hr : r ∈ Ico s t) : interpolation pos x Z r = affinePiece (pos v) (pos w) s t r := by
  have hex : ∃ p : V × V × ℝ≥0 × ℝ≥0,
      IsHoldingInterval x p.1 p.2.1 p.2.2.1 p.2.2.2 ∧ r ∈ Ico p.2.2.1 p.2.2.2 :=
    ⟨(v, w, s, t), h, hr⟩
  have hp : hex.choose = (v, w, s, t) := by
    obtain ⟨h1, h2, h3, h4⟩ := IsHoldingInterval.unique hex.choose_spec.1 h hex.choose_spec.2 hr
    exact Prod.ext h1 (Prod.ext h2 (Prod.ext h3 h4))
  rw [interpolation, dite_eq_left hex, hp]

/-- At a time in no holding interval the interpolation is the extension. -/
theorem interpolation_eq_of_forall_not_mem {r : ℝ≥0}
    (hr : ∀ v w s t, IsHoldingInterval x v w s t → r ∉ Ico s t) : interpolation pos x Z r = Z r := by
  rw [interpolation, dite_eq_right]
  rintro ⟨p, hp, hpr⟩
  exact hr _ _ _ _ hp hpr

theorem interpolation_eq_of_none {r : ℝ≥0} (hr : x r = none) : interpolation pos x Z r = Z r := by
  refine interpolation_eq_of_forall_not_mem fun v w s t hI hmem => ?_
  have h1 := hI.eq_some hmem
  rw [hr] at h1
  simp at h1

/-- On the whole closed holding interval, including its right end, the interpolation is the affine
piece (GMS `interpolation_eq_on_Icc`). -/
theorem interpolation_eq_on_Icc (hhold : HasCompleteHoldingIntervals x) {v w : V}
    {s t r : ℝ≥0} (h : IsHoldingInterval x v w s t) (hr : r ∈ Icc s t) :
    interpolation pos x Z r = affinePiece (pos v) (pos w) s t r := by
  rcases eq_or_lt_of_le hr.2 with hrt | hrt
  · rw [hrt, affinePiece_right _ _ h.lt]
    obtain ⟨w'', s'', t'', h'', hmem''⟩ := hhold t w h.eq_some_right
    rw [interpolation_eq_of_mem h'' hmem'', h.left_eq_right h'' hmem'', affinePiece_left]
  · exact interpolation_eq_of_mem h ⟨hr.1, hrt⟩

/-- At the left end of a holding interval the interpolation is the position of the vertex. -/
theorem interpolation_eq_pos_of_left {v w : V} {s t : ℝ≥0} (h : IsHoldingInterval x v w s t) :
    interpolation pos x Z s = pos v := by
  rw [interpolation_eq_of_mem h ⟨le_rfl, h.lt⟩, affinePiece_left]

/-- Every interpolation satisfies the prototype's `InterpolatesOn`. -/
theorem interpolatesOn_interpolation : InterpolatesOn pos x (interpolation pos x Z) :=
  fun _ _ _ _ h _ hr => interpolation_eq_of_mem h hr

/-- A path interpolating `x` agrees with every `interpolation pos x Z` at every vertex time. -/
theorem InterpolatesOn.apply_eq_interpolation {y : ℝ≥0 → Euc d} (hy : InterpolatesOn pos x y)
    (hhold : HasCompleteHoldingIntervals x) {r : ℝ≥0} {v : V} (hr : x r = some v) :
    y r = interpolation pos x Z r := by
  obtain ⟨w, s, t, hI, hmem⟩ := hhold r v hr
  rw [hy v w s t hI r hmem, interpolation_eq_of_mem hI hmem]

/-- A path interpolating `x` is the position of the vertex at the left end of every holding interval. -/
theorem InterpolatesOn.apply_left {y : ℝ≥0 → Euc d} (hy : InterpolatesOn pos x y) {v w : V}
    {s t : ℝ≥0} (h : IsHoldingInterval x v w s t) : y s = pos v := by
  rw [hy v w s t h s ⟨le_rfl, h.lt⟩, affinePiece_left]

/-- **Uniqueness of continuous versions**: two continuous paths interpolating `x` coincide when the vertex
times are dense (blueprint W1 Setup 1.4(f): the modification of Proposition 3.14 is unique). -/
theorem eq_of_interpolatesOn {y₁ y₂ : ℝ≥0 → Euc d} (h₁ : Continuous y₁) (h₂ : Continuous y₂)
    (hy₁ : InterpolatesOn pos x y₁) (hy₂ : InterpolatesOn pos x y₂)
    (hhold : HasCompleteHoldingIntervals x) (hdense : Dense {t | ∃ v, x t = some v}) : y₁ = y₂ := by
  refine h₁.ext_on hdense h₂ fun r hr => ?_
  obtain ⟨v, hv⟩ := hr
  rw [hy₁.apply_eq_interpolation (Z := 0) hhold hv, hy₂.apply_eq_interpolation (Z := 0) hhold hv]

/-- The exit time `τ_U` of the prototype (`interpolatedExitTime`, passages through `∞` not counted) can be
computed with any path interpolating `x`. -/
theorem interpolatedExitTime_eq_of_interpolatesOn {y : ℝ≥0 → Euc d} (hy : InterpolatesOn pos x y)
    (hhold : HasCompleteHoldingIntervals x) (U : Set (Euc d)) :
    interpolatedExitTime pos U x = ⨅ t ∈ {t : ℝ≥0 | x t ≠ none ∧ y t ∉ U}, (t : ℝ≥0∞) := by
  have hset : {t : ℝ≥0 | x t ≠ none ∧ interpolatedPosition pos x t ∉ U} =
      {t : ℝ≥0 | x t ≠ none ∧ y t ∉ U} := by
    ext t
    simp only [mem_ofPred_eq]
    constructor
    · rintro ⟨hne, hU⟩
      obtain ⟨v, hv⟩ := Option.ne_none_iff_exists'.1 hne
      refine ⟨hne, ?_⟩
      rwa [hy.apply_eq_interpolation (Z := 0) hhold hv, ← interpolatedPosition_eq_interpolation]
    · rintro ⟨hne, hU⟩
      obtain ⟨v, hv⟩ := Option.ne_none_iff_exists'.1 hne
      refine ⟨hne, ?_⟩
      rwa [interpolatedPosition_eq_interpolation, ← hy.apply_eq_interpolation hhold hv]
  unfold interpolatedExitTime
  rw [hset]

/-! ## Continuity -/

/-- **The ball condition at an `∞`-time `t`** (blueprint W2, proof of Proposition 3.15): for every
`ε > 0`, at all times `r` near `t`, the extension at an `∞`-time `r` and both end positions of the
holding interval through a vertex time `r` are `ε`-close to `Z t`. -/
def BallConditionAt (pos : V → Euc d) (x : ℝ≥0 → Option V) (Z : ℝ≥0 → Euc d) (t : ℝ≥0) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ r in 𝓝 t, (x r = none → dist (Z r) (Z t) < ε) ∧
    ∀ v w s' t', IsHoldingInterval x v w s' t' → r ∈ Ico s' t' →
      dist (pos v) (Z t) < ε ∧ dist (pos w) (Z t) < ε

/-- The GMS form of the ball condition: an extension equal to the vertex positions at vertex times,
continuous at `t`, with small jumps near `t`. -/
theorem ballConditionAt_of_continuousAt {t : ℝ≥0} (hZ : ContinuousAt Z t)
    (hvert : ∀ r v, x r = some v → Z r = pos v)
    (hsmall : ∀ δ : ℝ, 0 < δ → ∀ᶠ r in 𝓝 t, ∀ v w s' t', IsHoldingInterval x v w s' t' →
      r ∈ Ico s' t' → dist (pos w) (pos v) < δ) :
    BallConditionAt pos x Z t := by
  intro ε hε
  have hZε := Metric.tendsto_nhds.1 hZ (ε / 2) (half_pos hε)
  filter_upwards [hZε, hsmall (ε / 2) (half_pos hε)] with r hr hsm
  refine ⟨fun _ => hr.trans (half_lt_self hε), fun v w s' t' hI hmem => ?_⟩
  have hv : dist (pos v) (Z t) < ε / 2 := by
    rw [← hvert r v (hI.eq_some hmem)]
    exact hr
  refine ⟨hv.trans (half_lt_self hε), ?_⟩
  calc dist (pos w) (Z t) ≤ dist (pos w) (pos v) + dist (pos v) (Z t) := dist_triangle _ _ _
    _ < ε / 2 + ε / 2 := add_lt_add (hsm v w s' t' hI hmem) hv
    _ = ε := add_halves ε

/-- Continuity at an `∞`-time from the ball condition. -/
theorem continuousAt_interpolation_of_none (hhold : HasCompleteHoldingIntervals x) {t : ℝ≥0}
    (ht : x t = none) (hball : BallConditionAt pos x Z t) :
    ContinuousAt (interpolation pos x Z) t := by
  show Tendsto (interpolation pos x Z) (𝓝 t) (𝓝 (interpolation pos x Z t))
  rw [interpolation_eq_of_none ht, Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [hball ε hε] with r hr
  rcases hxr : x r with _ | u
  · rw [interpolation_eq_of_none hxr]
    exact hr.1 hxr
  · obtain ⟨w, s', t', hI, hmem⟩ := hhold r u hxr
    rw [interpolation_eq_of_mem hI hmem]
    obtain ⟨hu, hw⟩ := hr.2 u w s' t' hI hmem
    exact dist_affinePiece_lt ⟨hmem.1, hmem.2.le⟩ hI.lt hu hw

/-- Continuity at a vertex time inside its holding interval or at its left end, given a preceding
holding interval when the left end is positive. -/
theorem continuousAt_interpolation_of_some (hhold : HasCompleteHoldingIntervals x)
    (hchain : HoldingIntervalsChain x) {p : ℝ≥0} {v : V} (hp : x p = some v) :
    ContinuousAt (interpolation pos x Z) p := by
  obtain ⟨w, s, t, hI, hmem⟩ := hhold p v hp
  have hEqOn : ∀ r ∈ Icc s t, interpolation pos x Z r = affinePiece (pos v) (pos w) s t r :=
    fun r hr => interpolation_eq_on_Icc hhold hI hr
  rcases eq_or_lt_of_le hmem.1 with hsp | hsp
  · -- `p` is the start of its sojourn
    subst hsp
    refine continuousAt_iff_continuous_left_right.2 ⟨?_, ?_⟩
    · rcases eq_or_ne s 0 with h0 | h0
      · rw [← continuousWithinAt_Iio_iff_Iic]
        have hIio : Iio s = ∅ := by
          rw [h0]
          exact Set.Iio_eq_empty_iff.2 (isMin_iff_forall_not_lt.2 fun _ => not_lt.2 zero_le)
        rw [hIio, ContinuousWithinAt, nhdsWithin_empty]
        exact tendsto_bot
      · obtain ⟨u, s'', hI''⟩ := hchain v w s t hI (pos_iff_ne_zero.2 h0)
        have hEq'' : ∀ r ∈ Icc s'' s,
            interpolation pos x Z r = affinePiece (pos u) (pos v) s'' s r :=
          fun r hr => interpolation_eq_on_Icc hhold hI'' hr
        refine (continuous_affinePiece (pos u) (pos v) s'' s).continuousWithinAt.congr_of_eventuallyEq
          ?_ (hEq'' s ⟨hI''.lt.le, le_rfl⟩)
        filter_upwards [Ioc_mem_nhdsLE hI''.lt] with r hr
        exact hEq'' r ⟨hr.1.le, hr.2⟩
    · refine (continuous_affinePiece (pos v) (pos w) s t).continuousWithinAt.congr_of_eventuallyEq
        ?_ (hEqOn s ⟨le_rfl, hI.lt.le⟩)
      filter_upwards [Ico_mem_nhdsGE hI.lt] with r hr
      exact hEqOn r ⟨hr.1, hr.2.le⟩
  · -- `p` is interior to its holding interval
    refine (continuous_affinePiece (pos v) (pos w) s t).continuousAt.congr_of_eventuallyEq ?_
    filter_upwards [Ioo_mem_nhds hsp hmem.2] with r hr
    exact hEqOn r ⟨hr.1.le, hr.2.le⟩

/-- **Continuity of the interpolation** (blueprint W2 Proposition 3.15; GMS
`ContinuousInterpolation.continuous_interpolation`): complete holding intervals, chained holding
intervals, and the ball condition at every `∞`-time. -/
theorem continuous_interpolation (hhold : HasCompleteHoldingIntervals x)
    (hchain : HoldingIntervalsChain x) (hball : ∀ t, x t = none → BallConditionAt pos x Z t) :
    Continuous (interpolation pos x Z) := by
  refine continuous_iff_continuousAt.2 fun p => ?_
  rcases hxp : x p with _ | v
  · exact continuousAt_interpolation_of_none hhold hxp (hball p hxp)
  · exact continuousAt_interpolation_of_some hhold hchain hxp

/-- The continuous interpolation as an element of `C(ℝ≥0, Euc d)`. -/
noncomputable def interpolationPath (pos : V → Euc d) (x : ℝ≥0 → Option V) (Z : ℝ≥0 → Euc d)
    (hcont : Continuous (interpolation pos x Z)) : C(ℝ≥0, Euc d) :=
  ⟨interpolation pos x Z, hcont⟩

end ParameterizedWalk
