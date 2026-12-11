import ParameterizedWalk.Path.Interpolation
import ParameterizedWalk.Path.PathSpaceLaws
import ReflectedWalk.Theorem16Statement
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable
import Mathlib.MeasureTheory.Constructions.Polish.StronglyMeasurable

/-!
# Measurability of the interpolated walk: dyadic approximation (PW-WP4A)

The interpolation of a trajectory is defined pathwise (a choice of holding interval; the values at the
`∞`-times come from the ends, blueprint W2 Proposition 3.14). Following GMS
(`ReflectedGMS.ContinuousInterpolation`, `GMS/Process/ContinuousInterpolationMeasurable.lean`), it is
nevertheless a measurable function of the sample, because it is the pointwise limit of explicit
**dyadic approximations** `approx pos x n r`, each of which depends on countably many coordinates of the
trajectory:

* the exit time of the sojourn through `r` is approximated by the first level-`n` dyadic time after `r`
  at which the trajectory differs from its value at `r` (`exitIndex`);
* the entry time by the last level-`n` dyadic time before `r` with a different value (`entryTime`);
* the following vertex by the value of the trajectory at the approximate exit time; at an `∞`-time `r`
  the approximation is the position of the vertex at the approximate exit time.

`tendsto_approx` (a strengthening of GMS `tendsto_approx`): for EVERY continuous path `y` interpolating a
regular trajectory `x` (`IsRegularTrajectory`: right regular, complete holding intervals, dense vertex
times), `approx pos x n r → y r` at every time `r`. At an `∞`-time this uses that `y` is the vertex
position at the left end of the holding interval through the approximate exit time, and that this left end
converges to `r` from the right; no assumption on the values at `∞`-times is needed. Consequences:

* `exists_measurable_ae_eq_of_interpolatesOn` / `aemeasurable_of_interpolatesOn`: every continuous
  version `Y : Ω → C(ℝ≥0, Euc d)` of the interpolated walk is a.e. equal to a measurable one (GMS
  `exists_measurable_interpolation`, for every version instead of one constructed version);
* `interpolationLimit pos x r = limUnder (approx pos x · r)` is a measurable functional of the
  trajectory for the product (cylinder) σ-algebra (`measurable_interpolationLimit`), and every continuous
  version is a.s. `interpolationLimit pos (trajectory)` (`ae_coeFn_eq_interpolationLimit`);
* **law transfer for the unstopped versions** (`map_eq_map_of_interpolatesOn`): two processes with the
  same trajectory law, with continuous versions of their interpolations, give the same law on
  `C(ℝ≥0, Euc d)` (input of ruling W16; the stopped form is packet WP4b).
-/

open MeasureTheory Set Filter Topology Metric
open scoped NNReal ENNReal

namespace ParameterizedWalk

open BouRabeeGwynne

variable {d : ℕ} {V : Type*}

/-! ## Regular trajectories -/

/-- The pathwise inputs of the measurability argument: right regularity, complete holding intervals and
density of the vertex times (GMS `PathInputs`, without the inputs used only for the GMS extension). -/
structure IsRegularTrajectory (x : ℝ≥0 → Option V) : Prop where
  rightRegular : RightRegular x
  hold : HasCompleteHoldingIntervals x
  dense : Dense {t | ∃ v, x t = some v}

lemma IsRegularTrajectory.of_rightRegular {x : ℝ≥0 → Option V} (hreg : RightRegular x)
    (hcut : AvoidsFiniteSetsNearInfinityTimes x) (hleave : LeavesEveryVertex x)
    (hdense : Dense {t | ∃ v, x t = some v}) : IsRegularTrajectory x :=
  ⟨hreg, hasCompleteHoldingIntervals_of_rightRegular hreg hcut hleave, hdense⟩

/-! ## Dyadic times -/

/-- The level-`n` dyadic time `k / 2^n`. -/
noncomputable def dyadic (n k : ℕ) : ℝ≥0 := (k : ℝ≥0) / 2 ^ n

theorem coe_dyadic (n k : ℕ) : (dyadic n k : ℝ) = (k : ℝ) / 2 ^ n := by
  simp [dyadic]

theorem dyadic_mono (n : ℕ) {k l : ℕ} (h : k ≤ l) : dyadic n k ≤ dyadic n l := by
  rw [← NNReal.coe_le_coe, coe_dyadic, coe_dyadic]
  have h2 : (0 : ℝ) < 2 ^ n := by positivity
  exact div_le_div_of_nonneg_right (by exact_mod_cast h) h2.le

/-- Eventually in `n`, every nonempty open interval contains a level-`n` dyadic time. -/
theorem eventually_exists_dyadic_mem {a b : ℝ≥0} (hab : a < b) :
    ∀ᶠ n in atTop, ∃ k, a < dyadic n k ∧ dyadic n k < b := by
  have hd : (0 : ℝ) < (b : ℝ) - a := sub_pos.2 (NNReal.coe_lt_coe.2 hab)
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one hd (by norm_num : (1 / 2 : ℝ) < 1)
  filter_upwards [eventually_ge_atTop N] with n hn
  have h2 : (0 : ℝ) < 2 ^ n := by positivity
  have hpow : (1 / 2 : ℝ) ^ n ≤ (1 / 2) ^ N :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) hn
  have ha0 : (0 : ℝ) ≤ (a : ℝ) * 2 ^ n := by positivity
  refine ⟨⌊(a : ℝ) * 2 ^ n⌋₊ + 1, ?_, ?_⟩
  · rw [← NNReal.coe_lt_coe, coe_dyadic, lt_div_iff₀ h2]
    push_cast
    exact Nat.lt_floor_add_one _
  · rw [← NNReal.coe_lt_coe, coe_dyadic, div_lt_iff₀ h2]
    push_cast
    have hfl := Nat.floor_le ha0
    have hone : (1 / 2 : ℝ) ^ n * 2 ^ n = 1 := by
      rw [← mul_pow]
      norm_num
    have h3 : 1 < (b : ℝ) * 2 ^ n - (a : ℝ) * 2 ^ n := by
      have h4 := mul_lt_mul_of_pos_right (lt_of_le_of_lt hpow hN) h2
      rw [hone, sub_mul] at h4
      exact h4
    linarith

/-! ## The approximations -/

/-- The index of the first level-`n` dyadic time after `r` at which the trajectory differs from its value
at `r` (`0` if there is none). -/
noncomputable def exitIndex (x : ℝ≥0 → Option V) (n : ℕ) (r : ℝ≥0) : ℕ :=
  sInf {k | r < dyadic n k ∧ x (dyadic n k) ≠ x r}

open Classical in
/-- The `k`-th candidate for the approximate entry time. -/
noncomputable def entryTerm (x : ℝ≥0 → Option V) (n : ℕ) (r : ℝ≥0) (k : ℕ) : ℝ≥0 :=
  if dyadic n k ≤ r ∧ x (dyadic n k) ≠ x r then dyadic n k else 0

/-- The last level-`n` dyadic time at or before `r` at which the trajectory differs from its value at `r`
(`0` if there is none). -/
noncomputable def entryTime (x : ℝ≥0 → Option V) (n : ℕ) (r : ℝ≥0) : ℝ≥0 :=
  ⨆ k : ℕ, entryTerm x n r k

/-- The position of an optional vertex, `0` at `∞`. -/
def posAt (pos : V → Euc d) (o : Option V) : Euc d := o.elim 0 pos

@[simp] theorem posAt_some (pos : V → Euc d) (v : V) : posAt pos (some v) = pos v := rfl

/-- **The level-`n` approximation of the interpolation at time `r`.** -/
noncomputable def approx (pos : V → Euc d) (x : ℝ≥0 → Option V) (n : ℕ) (r : ℝ≥0) : Euc d :=
  if (x r).isSome then
    affinePiece (posAt pos (x r)) (posAt pos (x (dyadic n (exitIndex x n r))))
      (entryTime x n r) (dyadic n (exitIndex x n r)) r
  else posAt pos (x (dyadic n (exitIndex x n r)))

theorem entryTerm_le (x : ℝ≥0 → Option V) (n : ℕ) (r : ℝ≥0) (k : ℕ) :
    entryTerm x n r k ≤ r := by
  rw [entryTerm]
  split_ifs with hk
  · exact hk.1
  · exact zero_le

theorem bddAbove_entryTerm (x : ℝ≥0 → Option V) (n : ℕ) (r : ℝ≥0) :
    BddAbove (range (entryTerm x n r)) := by
  refine ⟨r, ?_⟩
  rintro _ ⟨k, rfl⟩
  exact entryTerm_le x n r k

/-! ## Pathwise convergence -/

section Convergence

variable {pos : V → Euc d} {x : ℝ≥0 → Option V}

/-- At an `∞`-time `r` the approximate exit times are vertex times converging to `r` from the right. -/
theorem eventually_exitIndex_of_none (hx : IsRegularTrajectory x) {r : ℝ≥0} (hxr : x r = none)
    {η : ℝ≥0} (hη : 0 < η) :
    ∀ᶠ n in atTop, r < dyadic n (exitIndex x n r) ∧ dyadic n (exitIndex x n r) < r + η ∧
      ∃ u, x (dyadic n (exitIndex x n r)) = some u := by
  obtain ⟨p, ⟨u, hpu⟩, hp⟩ := hx.dense.exists_between (lt_add_of_pos_right r hη)
  obtain ⟨ε, hε, hεX⟩ := hx.rightRegular.1 p ⟨u, hpu⟩
  have hlt : p < min (p + ε) (r + η) := lt_min (lt_add_of_pos_right p hε) hp.2
  filter_upwards [eventually_exists_dyadic_mem hlt] with n hn
  obtain ⟨k, hk1, hk2⟩ := hn
  have hkX : x (dyadic n k) = some u :=
    (hεX _ ⟨hk1.le, hk2.trans_le (min_le_left _ _)⟩).trans hpu
  have hkS : k ∈ {k | r < dyadic n k ∧ x (dyadic n k) ≠ x r} := by
    refine ⟨hp.1.trans hk1, ?_⟩
    rw [hkX, hxr]
    exact Option.some_ne_none u
  have hmem := Nat.sInf_mem ⟨k, hkS⟩
  have hle := Nat.sInf_le hkS
  refine ⟨hmem.1, (dyadic_mono n hle).trans_lt (hk2.trans_le (min_le_right _ _)), ?_⟩
  have hne : x (dyadic n (exitIndex x n r)) ≠ none := fun hc => hmem.2 (hc.trans hxr.symm)
  exact Option.ne_none_iff_exists'.1 hne

/-- At a time `r` of the holding interval `[s, t)` at `v` followed by `w`, the approximate exit times
eventually lie in `[t, t + η)` and the trajectory is at `w` there. -/
theorem eventually_exitIndex_of_isHoldingInterval (hreg : RightRegular x) {v w : V} {s t r : ℝ≥0}
    (hI : IsHoldingInterval x v w s t) (hmem : r ∈ Ico s t) {η : ℝ≥0} (hη : 0 < η) :
    ∀ᶠ n in atTop, t ≤ dyadic n (exitIndex x n r) ∧ dyadic n (exitIndex x n r) < t + η ∧
      x (dyadic n (exitIndex x n r)) = some w := by
  have hxr : x r = some v := hI.eq_some hmem
  obtain ⟨ε, hε, hεX⟩ := hreg.1 t ⟨w, hI.eq_some_right⟩
  have hwv : some w ≠ some v := fun hwv => hI.ne (Option.some_injective _ hwv)
  have hlt : t < min (t + ε) (t + η) :=
    lt_min (lt_add_of_pos_right t hε) (lt_add_of_pos_right t hη)
  filter_upwards [eventually_exists_dyadic_mem hlt] with n hn
  obtain ⟨k, hk1, hk2⟩ := hn
  have hkX : x (dyadic n k) = some w :=
    (hεX _ ⟨hk1.le, hk2.trans_le (min_le_left _ _)⟩).trans hI.eq_some_right
  have hkS : k ∈ {k | r < dyadic n k ∧ x (dyadic n k) ≠ x r} := by
    refine ⟨hmem.2.trans hk1, ?_⟩
    rw [hkX, hxr]
    exact hwv
  have hmemS := Nat.sInf_mem ⟨k, hkS⟩
  have hle : dyadic n (exitIndex x n r) ≤ dyadic n k := dyadic_mono n (Nat.sInf_le hkS)
  have htle : t ≤ dyadic n (exitIndex x n r) := by
    by_contra hlt'
    apply hmemS.2
    exact (hI.eq_some ⟨hmem.1.trans hmemS.1.le, not_le.1 hlt'⟩).trans hxr.symm
  refine ⟨htle, hle.trans_lt (hk2.trans_le (min_le_right _ _)), ?_⟩
  exact (hεX _ ⟨htle, hle.trans_lt (hk2.trans_le (min_le_left _ _))⟩).trans hI.eq_some_right

/-- The approximate exit times converge to the right end of the holding interval. -/
theorem tendsto_exitTime_of_isHoldingInterval (hreg : RightRegular x) {v w : V} {s t r : ℝ≥0}
    (hI : IsHoldingInterval x v w s t) (hmem : r ∈ Ico s t) :
    Tendsto (fun n => dyadic n (exitIndex x n r)) atTop (𝓝 t) := by
  have hexit := fun η (hη : (0 : ℝ≥0) < η) => eventually_exitIndex_of_isHoldingInterval hreg hI hmem hη
  refine tendsto_order.2 ⟨fun a ha => ?_, fun b hb => ?_⟩
  · exact (hexit 1 one_pos).mono fun n hn => ha.trans_le hn.1
  · refine (hexit (b - t) (tsub_pos_of_lt hb)).mono fun n hn => ?_
    have h2 := hn.2.1
    rwa [add_tsub_cancel_of_le hb.le] at h2

/-- The approximate entry times converge to the left end of the holding interval. -/
theorem tendsto_entryTime_of_isHoldingInterval (hreg : RightRegular x) {v w : V} {s t r : ℝ≥0}
    (hI : IsHoldingInterval x v w s t) (hmem : r ∈ Ico s t) :
    Tendsto (fun n => entryTime x n r) atTop (𝓝 s) := by
  have hxr : x r = some v := hI.eq_some hmem
  have hentry_le : ∀ n, entryTime x n r ≤ s := by
    intro n
    refine ciSup_le fun k => ?_
    rw [entryTerm]
    split_ifs with hk
    · by_contra hlt
      exact hk.2 (by rw [hxr]; exact hI.eq_some ⟨(not_le.1 hlt).le, hk.1.trans_lt hmem.2⟩)
    · exact zero_le
  have hentry_lower : ∀ a < s, ∀ᶠ n in atTop, a < entryTime x n r := by
    intro a has
    rcases hI.left_maximal with h0 | hmax
    · rw [h0] at has
      exact absurd has (not_lt.2 zero_le)
    · obtain ⟨p, hp, hpv⟩ := hmax a has
      obtain ⟨ε', hε', hε'X⟩ : ∃ ε' : ℝ≥0, 0 < ε' ∧ ∀ q ∈ Ioo p (p + ε'), x q ≠ some v := by
        rcases hxp : x p with _ | u
        · exact hreg.2 p hxp v
        · obtain ⟨ε', hε', hε'X⟩ := hreg.1 p ⟨u, hxp⟩
          refine ⟨ε', hε', fun q hq => ?_⟩
          rw [hε'X q ⟨hq.1.le, hq.2⟩, hxp]
          intro huv
          exact hpv (by rw [hxp, huv])
      have hlt : p < min (p + ε') s := lt_min (lt_add_of_pos_right p hε') hp.2
      filter_upwards [eventually_exists_dyadic_mem hlt] with n hn
      obtain ⟨k, hk1, hk2⟩ := hn
      have hks : dyadic n k < s := hk2.trans_le (min_le_right _ _)
      have hcond : dyadic n k ≤ r ∧ x (dyadic n k) ≠ x r := by
        refine ⟨hks.le.trans hmem.1, ?_⟩
        rw [hxr]
        exact hε'X _ ⟨hk1, hk2.trans_le (min_le_left _ _)⟩
      have h1 : dyadic n k ≤ entryTime x n r := by
        calc dyadic n k = entryTerm x n r k := by rw [entryTerm, ite_eq_left hcond]
          _ ≤ entryTime x n r := le_ciSup (bddAbove_entryTerm x n r) k
      exact hp.1.trans (hk1.trans_le h1)
  exact tendsto_order.2 ⟨fun a ha => hentry_lower a ha,
    fun b hb => Eventually.of_forall fun n => (hentry_le n).trans_lt hb⟩

/-- At a time of the holding interval `[s, t)` at `v` followed by `w`, the dyadic approximations converge
to the affine piece. -/
theorem tendsto_approx_of_isHoldingInterval (hreg : RightRegular x) {v w : V} {s t r : ℝ≥0}
    (hI : IsHoldingInterval x v w s t) (hmem : r ∈ Ico s t) :
    Tendsto (fun n => approx pos x n r) atTop (𝓝 (affinePiece (pos v) (pos w) s t r)) := by
  have hxr : x r = some v := hI.eq_some hmem
  have hEr : Tendsto (fun n => (entryTime x n r : ℝ)) atTop (𝓝 (s : ℝ)) :=
    NNReal.tendsto_coe.2 (tendsto_entryTime_of_isHoldingInterval hreg hI hmem)
  have hTr : Tendsto (fun n => (dyadic n (exitIndex x n r) : ℝ)) atTop (𝓝 (t : ℝ)) :=
    NNReal.tendsto_coe.2 (tendsto_exitTime_of_isHoldingInterval hreg hI hmem)
  have hne : (t : ℝ) - s ≠ 0 := sub_ne_zero.2 (NNReal.coe_lt_coe.2 hI.lt).ne'
  have hθ : Tendsto (fun n => ((r : ℝ) - entryTime x n r) /
      ((dyadic n (exitIndex x n r) : ℝ) - entryTime x n r)) atTop
      (𝓝 (((r : ℝ) - s) / ((t : ℝ) - s))) :=
    (tendsto_const_nhds.sub hEr).div (hTr.sub hEr) hne
  have hlim :=
    ((AffineMap.lineMap_continuous (R := ℝ) (p := pos v) (q := pos w)).tendsto _).comp hθ
  refine hlim.congr' ?_
  filter_upwards [eventually_exitIndex_of_isHoldingInterval hreg hI hmem one_pos] with n hn
  have h1 : approx pos x n r = affinePiece (pos v) (pos w) (entryTime x n r)
      (dyadic n (exitIndex x n r)) r := by
    simp [approx, hxr, hn.2.2]
  rw [h1]
  rfl

/-- **The dyadic approximations converge to every continuous interpolating path**, at every time. -/
theorem tendsto_approx (hx : IsRegularTrajectory x) {y : ℝ≥0 → Euc d} (hy : Continuous y)
    (hint : InterpolatesOn pos x y) (r : ℝ≥0) :
    Tendsto (fun n => approx pos x n r) atTop (𝓝 (y r)) := by
  rcases hxr : x r with _ | v
  · -- an `∞`-time: the approximation is `y` at the left end of a holding interval just after `r`
    rw [Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨δ, hδ, hδy⟩ := Metric.continuous_iff.1 hy r ε hε
    set η : ℝ≥0 := ⟨δ, hδ.le⟩ with hηdef
    have hηδ : (η : ℝ) = δ := rfl
    have hη : (0 : ℝ≥0) < η := hδ
    filter_upwards [eventually_exitIndex_of_none hx hxr hη] with n hn
    obtain ⟨h1, h2, u, hu⟩ := hn
    have h3 : approx pos x n r = pos u := by
      simp [approx, hxr, hu]
    obtain ⟨w, s', t', hI, hmem⟩ := hx.hold _ u hu
    have hs' : r < s' := by
      by_contra hle
      have hle' : s' ≤ r := not_lt.1 hle
      have := hI.eq_some ⟨hle', h1.trans hmem.2⟩
      rw [hxr] at this
      simp at this
    rw [h3, ← hint.apply_left hI]
    refine hδy s' ?_
    rw [NNReal.dist_eq, abs_of_pos (sub_pos.2 (NNReal.coe_lt_coe.2 hs'))]
    have h4 : s' < r + η := hmem.1.trans_lt h2
    have h5 : (s' : ℝ) < (r : ℝ) + η := by exact_mod_cast h4
    linarith
  · -- a vertex time in the holding interval `[s, t)` at `v`, followed by `w`
    obtain ⟨w, s, t, hI, hmem⟩ := hx.hold r v hxr
    rw [hint v w s t hI r hmem]
    exact tendsto_approx_of_isHoldingInterval hx.rightRegular hI hmem

end Convergence

/-! ## Measurability of the approximations -/

section Measurability

open ReflectedWalk

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Every subset of the (discrete) state space `Option V` is measurable (RW's σ-algebra `⊤`). -/
theorem measurableSet_option (S : Set (Option V)) : MeasurableSet S :=
  MeasurableSpace.measurableSet_top

theorem measurableSet_eq_option [Countable V] {f g : Ω → Option V} (hf : Measurable f)
    (hg : Measurable g) : MeasurableSet {ω | f ω = g ω} := by
  have hset : {ω | f ω = g ω} = ⋃ o : Option V, f ⁻¹' {o} ∩ g ⁻¹' {o} := by
    ext ω
    simp only [mem_ofPred_eq, mem_iUnion, mem_inter_iff, mem_preimage, mem_singleton_iff]
    exact ⟨fun h => ⟨f ω, rfl, h.symm⟩, fun ⟨o, h1, h2⟩ => h1.trans h2.symm⟩
  rw [hset]
  exact MeasurableSet.iUnion fun o =>
    (hf (measurableSet_option {o})).inter (hg (measurableSet_option {o}))

/-- A hitting index over countably many measurable events is measurable (GMS `measurable_sInf_nat`). -/
theorem measurable_sInf_nat {p : ℕ → Set Ω} (hp : ∀ k, MeasurableSet (p k)) :
    Measurable fun ω => sInf {k | ω ∈ p k} := by
  refine measurable_to_countable' fun m => ?_
  have hset : (fun ω => sInf {k | ω ∈ p k}) ⁻¹' {m} =
      (p m ∩ ⋂ k : Fin m, (p k)ᶜ) ∪ ({_ω | m = 0} ∩ ⋂ k, (p k)ᶜ) := by
    ext ω
    simp only [mem_preimage, mem_singleton_iff, mem_union, mem_inter_iff, mem_iInter,
      mem_compl_iff, mem_ofPred_eq]
    constructor
    · intro h
      by_cases hne : {k | ω ∈ p k}.Nonempty
      · left
        have hm := Nat.sInf_mem hne
        rw [h] at hm
        refine ⟨hm, fun k => ?_⟩
        have hk : (k : ℕ) < sInf {k | ω ∈ p k} := by
          rw [h]
          exact k.isLt
        exact Nat.notMem_of_lt_sInf hk
      · right
        rw [Set.not_nonempty_iff_eq_empty] at hne
        rw [hne, Nat.sInf_empty] at h
        refine ⟨h.symm, fun k hk => ?_⟩
        have hk' : k ∈ {k | ω ∈ p k} := hk
        rw [hne] at hk'
        simp at hk'
    · rintro (⟨hm, hlt⟩ | ⟨h0, hnone⟩)
      · refine le_antisymm (Nat.sInf_le hm) ?_
        by_contra hlt'
        have hlt'' : sInf {k | ω ∈ p k} < m := not_le.1 hlt'
        have hmem : sInf {k | ω ∈ p k} ∈ {k | ω ∈ p k} := Nat.sInf_mem ⟨m, hm⟩
        exact hlt ⟨_, hlt''⟩ hmem
      · have hS : {k | ω ∈ p k} = ∅ := Set.eq_empty_of_forall_notMem fun k hk => hnone k hk
        rw [hS, Nat.sInf_empty, h0]
  rw [hset]
  exact ((hp m).inter (MeasurableSet.iInter fun k : Fin m => (hp k).compl)).union
    ((MeasurableSet.const (m = 0)).inter (MeasurableSet.iInter fun k : ℕ => (hp k).compl))

variable [Countable V] (X : ℝ≥0 → Ω → Option V) (hX : ∀ t, Measurable (X t))
include hX

theorem measurable_exitIndex (n : ℕ) (r : ℝ≥0) :
    Measurable fun ω => exitIndex (fun t => X t ω) n r := by
  have h := measurable_sInf_nat (p := fun k => {ω | r < dyadic n k ∧ X (dyadic n k) ω ≠ X r ω})
    fun k => by
      rw [Set.ofPred_and]
      exact (MeasurableSet.const _).inter (measurableSet_eq_option (hX _) (hX r)).compl
  exact h

theorem measurable_entryTime (n : ℕ) (r : ℝ≥0) :
    Measurable fun ω => entryTime (fun t => X t ω) n r := by
  change Measurable fun ω => ⨆ k, entryTerm (fun t => X t ω) n r k
  refine Measurable.iSup fun k => ?_
  have hset : MeasurableSet {ω | dyadic n k ≤ r ∧ X (dyadic n k) ω ≠ X r ω} := by
    rw [Set.ofPred_and]
    exact (MeasurableSet.const _).inter (measurableSet_eq_option (hX _) (hX r)).compl
  simp only [entryTerm]
  exact Measurable.ite hset measurable_const measurable_const

theorem measurable_exitValue (n : ℕ) (r : ℝ≥0) :
    Measurable fun ω => X (dyadic n (exitIndex (fun t => X t ω) n r)) ω := by
  have hF : Measurable fun q : Ω × ℕ => X (dyadic n q.2) q.1 :=
    measurable_from_prod_countable_left fun k => hX (dyadic n k)
  exact hF.comp (measurable_id.prodMk (measurable_exitIndex X hX n r))

omit [Countable V] hX in
theorem measurable_posAt (pos : V → Euc d) : Measurable (posAt pos) :=
  measurable_from_top

omit [Countable V] hX in
theorem measurable_affinePiece {A B : Ω → Euc d} {S T : Ω → ℝ≥0} (hA : Measurable A)
    (hB : Measurable B) (hS : Measurable S) (hT : Measurable T) (r : ℝ≥0) :
    Measurable fun ω => affinePiece (A ω) (B ω) (S ω) (T ω) r := by
  have hθ : Measurable fun ω => ((r : ℝ) - S ω) / ((T ω : ℝ) - S ω) :=
    (measurable_const.sub hS.coe_nnreal_real).div (hT.coe_nnreal_real.sub hS.coe_nnreal_real)
  simp only [affinePiece, AffineMap.lineMap_apply_module']
  exact (hθ.smul (hB.sub hA)).add hA

/-- **Each dyadic approximation is a measurable function of the sample.** -/
theorem measurable_approx (pos : V → Euc d) (n : ℕ) (r : ℝ≥0) :
    Measurable fun ω => approx pos (fun t => X t ω) n r := by
  have hsome : MeasurableSet {ω | (X r ω).isSome = true} :=
    hX r (measurableSet_option {o : Option V | o.isSome = true})
  have hval := (measurable_posAt pos).comp (measurable_exitValue X hX n r)
  simp only [approx]
  refine Measurable.ite hsome ?_ hval
  exact measurable_affinePiece ((measurable_posAt pos).comp (hX r)) hval
    (measurable_entryTime X hX n r)
    ((measurable_from_nat (f := fun k : ℕ => dyadic n k)).comp (measurable_exitIndex X hX n r)) r

end Measurability

/-! ## Every continuous version is a.e. measurable -/

section Versions

open ReflectedWalk

variable {Ω : Type*} [MeasurableSpace Ω] [Countable V]

/-- **Every continuous version of the interpolation is a.e. equal to a measurable one.** If almost
surely the trajectory is regular and `Y ω` interpolates it, then `Y` agrees a.e. with a measurable map
`Ω → C(ℝ≥0, Euc d)` (GMS `exists_measurable_interpolation`, here for an arbitrary version `Y`). -/
theorem exists_measurable_ae_eq_of_interpolatesOn (P : Measure Ω) (pos : V → Euc d)
    (X : ℝ≥0 → Ω → Option V) (hX : ∀ t, Measurable (X t)) (Y : Ω → C(ℝ≥0, Euc d))
    (hin : ∀ᵐ ω ∂P, IsRegularTrajectory (fun t => X t ω) ∧
      InterpolatesOn pos (fun t => X t ω) (Y ω)) :
    ∃ Y' : Ω → C(ℝ≥0, Euc d), Measurable Y' ∧ Y =ᵐ[P] Y' := by
  classical
  set G : Set Ω := (toMeasurable P {ω | ¬ (IsRegularTrajectory (fun t => X t ω) ∧
    InterpolatesOn pos (fun t => X t ω) (Y ω))})ᶜ with hGdef
  have hGm : MeasurableSet G := (measurableSet_toMeasurable _ _).compl
  have hGsub : ∀ ω ∈ G, IsRegularTrajectory (fun t => X t ω) ∧
      InterpolatesOn pos (fun t => X t ω) (Y ω) := by
    intro ω hω
    by_contra hbad
    exact hω (subset_toMeasurable _ _ hbad)
  have hGae : ∀ᵐ ω ∂P, ω ∈ G := by
    rw [ae_iff]
    have hset : {ω | ¬ ω ∈ G} = toMeasurable P {ω | ¬ (IsRegularTrajectory (fun t => X t ω) ∧
        InterpolatesOn pos (fun t => X t ω) (Y ω))} := by
      ext ω
      simp [hGdef]
    rw [hset, measure_toMeasurable]
    exact ae_iff.1 hin
  let Y' : Ω → C(ℝ≥0, Euc d) := fun ω => if ω ∈ G then Y ω else 0
  refine ⟨Y', ?_, ?_⟩
  · refine ContinuousMap.measurable_iff_eval.2 fun r => ?_
    have hY'r : (fun ω => Y' ω r) = fun ω => if ω ∈ G then Y ω r else 0 := by
      funext ω
      by_cases hω : ω ∈ G
      · simp only [Y', ite_eq_left hω]
      · simp only [Y', ite_eq_right hω, ContinuousMap.zero_apply]
    rw [hY'r]
    refine measurable_of_tendsto_metrizable
      (f := fun n ω => if ω ∈ G then approx pos (fun t => X t ω) n r else 0)
      (fun n => Measurable.ite hGm (measurable_approx X hX pos n r) measurable_const) ?_
    refine tendsto_pi_nhds.2 fun ω => ?_
    by_cases hω : ω ∈ G
    · simp only [ite_eq_left hω]
      exact tendsto_approx (hGsub ω hω).1 (Y ω).continuous (hGsub ω hω).2 r
    · simp only [ite_eq_right hω]
      exact tendsto_const_nhds
  · filter_upwards [hGae] with ω hω
    simp only [Y', ite_eq_left hω]

/-- **Every continuous version of the interpolation is a.e. measurable.** -/
theorem aemeasurable_of_interpolatesOn (P : Measure Ω) (pos : V → Euc d)
    (X : ℝ≥0 → Ω → Option V) (hX : ∀ t, Measurable (X t)) (Y : Ω → C(ℝ≥0, Euc d))
    (hin : ∀ᵐ ω ∂P, IsRegularTrajectory (fun t => X t ω) ∧
      InterpolatesOn pos (fun t => X t ω) (Y ω)) : AEMeasurable Y P := by
  obtain ⟨Y', hY', hYY'⟩ := exists_measurable_ae_eq_of_interpolatesOn P pos X hX Y hin
  exact ⟨Y', hY', hYY'⟩

omit [Countable V] in
/-- **Existence of a continuous version** from the almost sure continuity of an interpolation (e.g. by
`continuous_interpolation`): a map `Ω → C(ℝ≥0, Euc d)` that is almost surely that interpolation. -/
theorem exists_interpolatesOn_of_ae_continuous (P : Measure Ω) (pos : V → Euc d)
    (X : ℝ≥0 → Ω → Option V) (Z : Ω → ℝ≥0 → Euc d)
    (h : ∀ᵐ ω ∂P, Continuous (interpolation pos (fun t => X t ω) (Z ω))) :
    ∃ Y : Ω → C(ℝ≥0, Euc d), ∀ᵐ ω ∂P, ⇑(Y ω) = interpolation pos (fun t => X t ω) (Z ω) ∧
      InterpolatesOn pos (fun t => X t ω) (Y ω) := by
  classical
  refine ⟨fun ω => if hc : Continuous (interpolation pos (fun t => X t ω) (Z ω)) then ⟨_, hc⟩
    else 0, ?_⟩
  filter_upwards [h] with ω hω
  rw [dite_eq_left hω]
  exact ⟨rfl, interpolatesOn_interpolation⟩

omit [Countable V] in
/-- Two continuous versions of the interpolation of one process agree almost surely. -/
theorem ae_eq_of_interpolatesOn (P : Measure Ω) (pos : V → Euc d) (X : ℝ≥0 → Ω → Option V)
    {Y₁ Y₂ : Ω → C(ℝ≥0, Euc d)}
    (h₁ : ∀ᵐ ω ∂P, IsRegularTrajectory (fun t => X t ω) ∧
      InterpolatesOn pos (fun t => X t ω) (Y₁ ω))
    (h₂ : ∀ᵐ ω ∂P, InterpolatesOn pos (fun t => X t ω) (Y₂ ω)) : Y₁ =ᵐ[P] Y₂ := by
  filter_upwards [h₁, h₂] with ω hω₁ hω₂
  exact ContinuousMap.ext fun r => congrFun (eq_of_interpolatesOn (Y₁ ω).continuous
    (Y₂ ω).continuous hω₁.2 hω₂ hω₁.1.hold hω₁.1.dense) r

end Versions

/-! ## The interpolation as a measurable functional of the trajectory -/

section Functional

open ReflectedWalk

/-- The canonical functional of the trajectory: the limit of the dyadic approximations (junk where the
limit does not exist). By `tendsto_approx` it is the value of every continuous interpolating path. -/
noncomputable def interpolationLimit (pos : V → Euc d) (x : ℝ≥0 → Option V) (r : ℝ≥0) : Euc d :=
  limUnder atTop fun n => approx pos x n r

theorem interpolationLimit_eq {pos : V → Euc d} {x : ℝ≥0 → Option V} (hx : IsRegularTrajectory x)
    {y : ℝ≥0 → Euc d} (hy : Continuous y) (hint : InterpolatesOn pos x y) :
    interpolationLimit pos x = y :=
  funext fun r => (tendsto_approx hx hy hint r).limUnder_eq

variable [Countable V]

/-- **`interpolationLimit` is measurable** for the product (cylinder) σ-algebra of the trajectories
(the σ-algebra of `ReflectedWalk.ProcessFamily.law`), at every fixed time. -/
theorem measurable_interpolationLimit_apply (pos : V → Euc d) (r : ℝ≥0) :
    Measurable fun x : ℝ≥0 → Option V => interpolationLimit pos x r := by
  have hm : ∀ n, Measurable fun x : ℝ≥0 → Option V => approx pos x n r := fun n =>
    measurable_approx (fun t (x : ℝ≥0 → Option V) => x t) (fun t => measurable_pi_apply t) pos n r
  exact (StronglyMeasurable.limUnder (l := atTop) fun n => (hm n).stronglyMeasurable).measurable

/-- `interpolationLimit` as a measurable map between the product spaces. -/
theorem measurable_interpolationLimit (pos : V → Euc d) :
    Measurable fun x : ℝ≥0 → Option V => interpolationLimit pos x :=
  measurable_pi_iff.2 fun r => measurable_interpolationLimit_apply pos r

variable {Ω : Type*} [MeasurableSpace Ω]

omit [Countable V] in
/-- Every continuous version is almost surely the canonical functional of the trajectory. -/
theorem ae_coeFn_eq_interpolationLimit {P : Measure Ω} {pos : V → Euc d}
    {X : ℝ≥0 → Ω → Option V} {Y : Ω → C(ℝ≥0, Euc d)}
    (hin : ∀ᵐ ω ∂P, IsRegularTrajectory (fun t => X t ω) ∧
      InterpolatesOn pos (fun t => X t ω) (Y ω)) :
    (fun ω => ⇑(Y ω)) =ᵐ[P] fun ω => interpolationLimit pos (fun t => X t ω) := by
  filter_upwards [hin] with ω hω
  exact (interpolationLimit_eq hω.1 (Y ω).continuous hω.2).symm

/-- The law of a continuous version, seen in the product space, is the image of the trajectory law
under `interpolationLimit`. -/
theorem map_coeFn_map_eq_map_interpolationLimit {P : Measure Ω} {pos : V → Euc d}
    {X : ℝ≥0 → Ω → Option V} (hX : ∀ t, Measurable (X t)) {Y : Ω → C(ℝ≥0, Euc d)}
    (hin : ∀ᵐ ω ∂P, IsRegularTrajectory (fun t => X t ω) ∧
      InterpolatesOn pos (fun t => X t ω) (Y ω)) :
    (P.map Y).map (fun f : C(ℝ≥0, Euc d) => ⇑f) =
      (P.map fun ω t => X t ω).map (interpolationLimit pos) := by
  have hY : AEMeasurable Y P := aemeasurable_of_interpolatesOn P pos X hX Y hin
  have htraj : Measurable fun ω (t : ℝ≥0) => X t ω := measurable_pi_iff.2 hX
  rw [AEMeasurable.map_map_of_aemeasurable measurable_coeFn.aemeasurable hY,
    Measure.map_map (measurable_interpolationLimit pos) htraj]
  exact Measure.map_congr (ae_coeFn_eq_interpolationLimit hin)

/-- **Law transfer for continuous versions.** Two processes with the same trajectory law (for the
product σ-algebra), each with a continuous version of its interpolation, induce the same law on
`C(ℝ≥0, Euc d)`. -/
theorem map_eq_map_of_interpolatesOn {Ω' : Type*} [MeasurableSpace Ω'] {P : Measure Ω}
    {P' : Measure Ω'} {pos : V → Euc d} {X : ℝ≥0 → Ω → Option V} {X' : ℝ≥0 → Ω' → Option V}
    (hX : ∀ t, Measurable (X t)) (hX' : ∀ t, Measurable (X' t))
    (hlaw : P.map (fun ω t => X t ω) = P'.map (fun ω t => X' t ω))
    {Y : Ω → C(ℝ≥0, Euc d)} {Y' : Ω' → C(ℝ≥0, Euc d)}
    (hin : ∀ᵐ ω ∂P, IsRegularTrajectory (fun t => X t ω) ∧
      InterpolatesOn pos (fun t => X t ω) (Y ω))
    (hin' : ∀ᵐ ω ∂P', IsRegularTrajectory (fun t => X' t ω) ∧
      InterpolatesOn pos (fun t => X' t ω) (Y' ω)) :
    P.map Y = P'.map Y' := by
  refine measure_eq_of_map_coeFn_eq ?_
  rw [map_coeFn_map_eq_map_interpolationLimit hX hin,
    map_coeFn_map_eq_map_interpolationLimit hX' hin', hlaw]

end Functional

end ParameterizedWalk
