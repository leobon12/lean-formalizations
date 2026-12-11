import ParameterizedWalk.Joint.SamplingTime
import ParameterizedWalk.Path.WalkSojourns

/-!
# The window oscillation on a finite graph (Paper Lemma 6.E)

On a finite graph, a window of length `δ` containing two jumps is unlikely. The route differs from the blueprint's (which
controls all the holding times before `T` through their number): we use a union bound over the grid windows before a large
time, the Markov property at the grid times, and the strong Markov property at the first jump:

* `lawLeave_le`: the walk leaves `u` before time `r` with probability `≤ w(u) r`;
* `lawTwoStep_le`: from `x`, a vertex which is neither `x` nor a neighbour of `x` is reached before `r` with probability
  `≤ (R r)²`, `R` a bound of the rate;
* `measure_badAfter_le`: the same at any fixed time `a`, by the Markov property;
* `exists_hitT_ge_le`: `P_v(T ≥ t)` is small uniformly in `v`;
* `forall_exists_measure_windowExceeds_le`: Paper Lemma 6.E.
-/

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal NNReal
open Classical

set_option linter.unusedSectionVars false

namespace ParameterizedWalk

open ReflectedWalk ReflectedWalk.Theorem16

universe u

variable {V : Type u}

/-! ### Measurable events of a trajectory -/

section Events

/-- The path leaves `u` before time `r`, as seen on the dyadic times. -/
def leaveEvent (u : V) (r : ℝ≥0) : Set (Trajectory V) :=
  {γ | ∃ k j, dyadicTime k j < r ∧ γ (dyadicTime k j) ≠ some u}

/-- Before time `r`, the path visits a vertex which is neither `x` nor a neighbour of `x`, as seen on the dyadic times. -/
def twoStepEvent (G : ConductanceGraph V) (x : V) (r : ℝ≥0) : Set (Trajectory V) :=
  {γ | ∃ k j, dyadicTime k j < r ∧ ∃ y, γ (dyadicTime k j) = some y ∧ y ≠ x ∧ ¬ G.toSimpleGraph.Adj x y}

lemma measurableSet_trajectory_mem (t : ℝ≥0) (S : Set (Option V)) : MeasurableSet {γ : Trajectory V | γ t ∈ S} :=
  (measurable_pi_apply t : Measurable fun γ : Trajectory V => γ t) (MeasurableSpace.measurableSet_top (s := S))

lemma measurableSet_leaveEvent [Countable V] (u : V) (r : ℝ≥0) : MeasurableSet (leaveEvent u r) := by
  have : leaveEvent u r = ⋃ k, ⋃ j, ⋃ (_ : dyadicTime k j < r), {γ : Trajectory V | γ (dyadicTime k j) ≠ some u} := by
    ext γ
    simp [leaveEvent]
  rw [this]
  exact MeasurableSet.iUnion fun k => MeasurableSet.iUnion fun j => MeasurableSet.iUnion fun _ =>
    measurableSet_trajectory_mem (dyadicTime k j) {s | s ≠ some u}

lemma measurableSet_twoStepEvent [Countable V] (G : ConductanceGraph V) (x : V) (r : ℝ≥0) :
    MeasurableSet (twoStepEvent G x r) := by
  have : twoStepEvent G x r = ⋃ k, ⋃ j, ⋃ (_ : dyadicTime k j < r),
      {γ : Trajectory V | γ (dyadicTime k j) ∈ some '' {y | y ≠ x ∧ ¬ G.toSimpleGraph.Adj x y}} := by
    ext γ
    simp only [twoStepEvent, mem_ofPred_eq, mem_iUnion, exists_prop]
    constructor
    · rintro ⟨k, j, hlt, y, hy, h₁, h₂⟩
      exact ⟨k, j, hlt, y, ⟨h₁, h₂⟩, hy.symm⟩
    · rintro ⟨k, j, hlt, y, ⟨h₁, h₂⟩, hy⟩
      exact ⟨k, j, hlt, y, hy.symm, h₁, h₂⟩
  rw [this]
  exact MeasurableSet.iUnion fun k => MeasurableSet.iUnion fun j => MeasurableSet.iUnion fun _ =>
    measurableSet_trajectory_mem (dyadicTime k j) _

end Events

/-! ### The first jump -/

section FirstJump

variable [Countable V] {G : ConductanceGraph V} {w : V → ℝ} {hmin : G.EnergyMinimizer} {𝓧 : ProcessFamily V}
  (h : IsReflectedWalk G w hmin 𝓧)

include h

/-- `P_u(τ ≤ r) ≤ w(u) r`, `τ` the exit time from `u`. -/
theorem measure_exitTime_le (u : V) (r : ℝ≥0) :
    𝓧.P u {ω | exitTime 𝓧.X u ω ≤ (r : WithTop ℝ≥0)} ≤ ENNReal.ofReal (w u * r) := by
  obtain ⟨-, -, -, -, hexp, -⟩ := h u
  have hwpos : 0 < w u := rate_pos_of_isReflectedWalk h u
  obtain ⟨hm, -, -, hlaw, -⟩ := hexp
  have hmeas : MeasurableSet (Iic (r : WithTop ℝ≥0)) := measurableSet_Iic
  have h₁ : 𝓧.P u {ω | exitTime 𝓧.X u ω ≤ (r : WithTop ℝ≥0)} =
      (𝓧.P u).map (exitTime 𝓧.X u) (Iic (r : WithTop ℝ≥0)) := by
    rw [Measure.map_apply_of_aemeasurable hm hmeas]
    rfl
  rw [h₁, hlaw]
  have hmt : Measurable (toWithTop) := by
    unfold toWithTop
    exact WithTop.measurable_coe.comp measurable_real_toNNReal
  rw [Measure.map_apply hmt hmeas]
  have hsub : toWithTop ⁻¹' Iic (r : WithTop ℝ≥0) ⊆ Iic (r : ℝ) := by
    intro t ht
    have ht' : t.toNNReal ≤ r := WithTop.coe_le_coe.1 ht
    exact (Real.toNNReal_le_iff_le_coe.1 ht')
  have : IsProbabilityMeasure (expMeasure (w u)) := isProbabilityMeasure_expMeasure hwpos
  refine (measure_mono hsub).trans ?_
  have hcdf := cdf_expMeasure_eq (r := w u) hwpos (r : ℝ)
  rw [cdf_eq_real, ite_eq_left r.coe_nonneg] at hcdf
  have hval : expMeasure (w u) (Iic (r : ℝ)) = ENNReal.ofReal (1 - Real.exp (-(w u * r))) := by
    rw [← hcdf, ofReal_measureReal]
  rw [hval]
  refine ENNReal.ofReal_le_ofReal ?_
  have := Real.add_one_le_exp (-(w u * r))
  linarith

/-- `P_u(the path leaves u before r) ≤ w(u) r`. -/
theorem lawLeave_le (u : V) (r : ℝ≥0) : 𝓧.law u (leaveEvent u r) ≤ ENNReal.ofReal (w u * r) := by
  have htr : Measurable 𝓧.trajectory := measurable_pi_iff.2 𝓧.measurable_X
  rw [ProcessFamily.law, Measure.map_apply htr (measurableSet_leaveEvent u r)]
  refine (measure_mono ?_).trans (measure_exitTime_le h u r)
  rintro ω ⟨k, j, hlt, hne⟩
  have hle : exitTime 𝓧.X u ω ≤ ((dyadicTime k j : ℝ≥0) : WithTop ℝ≥0) :=
    hittingAfter_le_of_mem (u := 𝓧.X) (s := {s | s ≠ some u}) zero_le hne
  exact hle.trans (WithTop.coe_le_coe.2 hlt.le)

omit h in
/-- `{τ ≤ d}` belongs to the stopped σ-field of `τ` (up to null sets). -/
lemma aemeasurableSetStopped_le_const {P : Measure 𝓧.Ω} {τ : 𝓧.Ω → WithTop ℝ≥0}
    (hτ : IsAEStoppingTime 𝓧.naturalFiltration P τ) (d : ℝ≥0) :
    AEMeasurableSetStopped 𝓧.naturalFiltration P τ {ω | τ ω ≤ (d : WithTop ℝ≥0)} := by
  intro t
  obtain ⟨E, hE, hae⟩ := hτ (min d t)
  refine ⟨E, 𝓧.naturalFiltration.mono (min_le_right _ _) _ hE, EventuallyEq.trans ?_ hae⟩
  refine Filter.Eventually.of_forall fun ω => ?_
  apply propext
  change (τ ω ≤ d ∧ τ ω ≤ t) ↔ τ ω ≤ ((min d t : ℝ≥0) : WithTop ℝ≥0)
  rw [WithTop.coe_min]
  exact le_min_iff.symm

/-- **Two jumps before `r`** (the strong Markov property at the first jump): from `x`, the probability of visiting a vertex
which is neither `x` nor a neighbour of `x` before `r` is at most `(R r)²`, if `w ≤ R`. -/
theorem lawTwoStep_le [Finite V] [Nontrivial V] (hG : G.toSimpleGraph.Connected) {R : ℝ} (hR : ∀ u, w u ≤ R) (x : V)
    (r : ℝ≥0) : 𝓧.law x (twoStepEvent G x r) ≤ ENNReal.ofReal ((R * r) ^ 2) := by
  have := Fintype.ofFinite V
  obtain ⟨h0, -, hrc, hrci, -⟩ := h x
  have hτ : IsAEStoppingTime 𝓧.naturalFiltration (𝓧.P x) (exitTime 𝓧.X x) :=
    isAEStoppingTime_exitTime 𝓧.measurable_X hrc hrci x
  have hτm : AEMeasurable (exitTime 𝓧.X x) (𝓧.P x) := aemeasurable_exitTime 𝓧.measurable_X hrc hrci x
  have hRnn : 0 ≤ R := (rate_pos_of_isReflectedWalk h x).le.trans (hR x)
  have htr : Measurable 𝓧.trajectory := measurable_pi_iff.2 𝓧.measurable_X
  set F : Set 𝓧.Ω := {ω | exitTime 𝓧.X x ω ≤ (r : WithTop ℝ≥0)} with hFdef
  have hF : AEMeasurableSetStopped 𝓧.naturalFiltration (𝓧.P x) (exitTime 𝓧.X x) F :=
    aemeasurableSetStopped_le_const hτ r
  let Z : V → Set 𝓧.Ω := fun u => F ∩ stopEvent 𝓧.X (exitTime 𝓧.X x) u
  -- the atoms are null-measurable and disjoint
  have hZnull : ∀ u, NullMeasurableSet (Z u) (𝓧.P x) := by
    intro u
    have hst := hF.inter (aemeasurableSetStopped_stoppedValue_eq 𝓧.measurable_X hrc hrci hτ u)
    obtain ⟨E, hE, hae⟩ := hst r
    have hEm : MeasurableSet E := 𝓧.naturalFiltration.le r _ hE
    refine NullMeasurableSet.congr hEm.nullMeasurableSet (EventuallyEq.symm (EventuallyEq.trans ?_ hae))
    refine Filter.Eventually.of_forall fun ω => ?_
    apply propext
    constructor
    · rintro ⟨hω, -, hu⟩
      exact ⟨⟨hω, hu⟩, hω⟩
    · rintro ⟨⟨hω, hu⟩, -⟩
      refine ⟨hω, fun htop => ?_, hu⟩
      have hω' : exitTime 𝓧.X x ω ≤ (r : WithTop ℝ≥0) := hω
      rw [htop] at hω'
      exact absurd (top_le_iff.1 hω') WithTop.coe_ne_top
  have hZdisj : Pairwise (Function.onFun (AEDisjoint (𝓧.P x)) Z) := by
    intro u u' huu
    refine Disjoint.aedisjoint (Set.disjoint_left.2 fun ω hu hu' => huu ?_)
    have h₁ := hu.2.2
    have h₂ := hu'.2.2
    rw [h₁] at h₂
    exact Option.some.inj h₂
  have hsumZ : ∑ u, 𝓧.P x (Z u) ≤ ENNReal.ofReal (R * r) := by
    have h₁ := tsum_meas_le_meas_iUnion_of_disjoint₀ (𝓧.P x) hZnull hZdisj
    rw [tsum_fintype] at h₁
    refine h₁.trans ((measure_mono (iUnion_subset fun u => inter_subset_left)).trans ?_)
    refine (measure_exitTime_le h x r).trans (ENNReal.ofReal_le_ofReal ?_)
    exact mul_le_mul_of_nonneg_right (hR x) r.coe_nonneg
  -- the covering
  have hcover : ∀ᵐ ω ∂𝓧.P x, 𝓧.trajectory ω ∈ twoStepEvent G x r →
      ∃ u, ω ∈ Z u ∩ futureAt 𝓧.X (exitTime 𝓧.X x) ⁻¹' leaveEvent u r := by
    have hlf : ∀ v, {u | G.toSimpleGraph.Adj v u}.Finite := fun v => Set.toFinite _
    filter_upwards [ae_isWalkTrajectory h hG hlf x, h0] with ω hω hω₀
    rintro ⟨k, j, hlt, y, hy, hyx, hnadj⟩
    set γ := 𝓧.trajectory ω with hγ
    have hγ0 : γ 0 = some x := hω₀
    -- the first holding interval
    obtain ⟨u, s, t, hI, h0I⟩ := hω.regular.hold 0 x hγ0
    have hs : s = 0 := le_antisymm h0I.1 zero_le
    subst hs
    have hconst : ∀ q ∈ Ico (0 : ℝ≥0) t, γ q = some x := hI.2.1
    have hγt : γ t = some u := hI.2.2.1
    have hux : u ≠ x := hI.2.2.2.1
    have hadj : G.toSimpleGraph.Adj x u := hω.adj x u 0 t hI
    -- the first exit time is `t`
    have hexit : exitTime 𝓧.X x ω = (t : WithTop ℝ≥0) := by
      refine le_antisymm (hittingAfter_le_of_mem (u := 𝓧.X) (s := {s | s ≠ some x}) zero_le ?_) ?_
      · change γ t ≠ some x
        rw [hγt]
        exact fun e => hux (Option.some.inj e)
      · by_contra hcon
        rw [not_le] at hcon
        obtain ⟨c, hc, hct⟩ : ∃ c : ℝ≥0, exitTime 𝓧.X x ω = c ∧ c < t := by
          induction hE : exitTime 𝓧.X x ω using WithTop.recTopCoe with
          | top =>
            rw [hE] at hcon
            exact absurd hcon not_top_lt
          | coe c =>
            rw [hE] at hcon
            exact ⟨c, rfl, WithTop.coe_lt_coe.1 hcon⟩
        have hmem := mem_of_hittingAfter_eq_of_rightRegular (X := 𝓧.X) (ω := ω) (t₀ := 0) (j := c)
          ((rightRegular_iff_rightRegularAt).1 hω.regular.rightRegular) (admissibleTarget_ne x) hc
        exact hmem (hconst c ⟨zero_le, hct⟩)
    -- the dyadic time is after the first jump
    have hty : t < dyadicTime k j := by
      by_contra hcon
      rw [not_lt] at hcon
      rcases hcon.lt_or_eq with hlt' | heq
      · rw [hconst _ ⟨zero_le, hlt'⟩] at hy
        exact hyx (Option.some.inj hy).symm
      · rw [heq, hγt] at hy
        have : u = y := Option.some.inj hy
        exact hnadj (this ▸ hadj)
    have htr' : t < r := hty.trans hlt
    refine ⟨u, ⟨?_, ?_, ?_⟩, ?_⟩
    · change exitTime 𝓧.X x ω ≤ (r : WithTop ℝ≥0)
      rw [hexit]
      exact WithTop.coe_le_coe.2 htr'.le
    · rw [hexit]
      exact WithTop.coe_ne_top
    · rw [stoppedValue, hexit]
      exact hγt
    · -- the future path leaves `u` before `r`
      obtain ⟨ε, hε, hconstε⟩ := hω.regular.rightRegular.1 _ ⟨y, hy⟩
      have hd0 : dyadicTime k j - t < min r (dyadicTime k j - t + ε) :=
        lt_min (tsub_lt_of_lt hlt) (lt_add_of_pos_right _ hε)
      obtain ⟨k', j', h₁, h₂⟩ := exists_dyadicTime_mem_Ioo hd0
      refine ⟨k', j', h₂.trans_le (min_le_left _ _), ?_⟩
      change 𝓧.X (dyadicTime k' j' + (exitTime 𝓧.X x ω).untopA) ω ≠ some u
      rw [hexit]
      have hval : (((t : ℝ≥0) : WithTop ℝ≥0)).untopA = t := by
        rw [WithTop.untopA_eq_untop WithTop.coe_ne_top]
        rfl
      rw [hval]
      have hmem : dyadicTime k' j' + t ∈ Ico (dyadicTime k j) (dyadicTime k j + ε) := by
        have h₂' := h₂.trans_le (min_le_right _ _)
        constructor
        · have := tsub_le_iff_right.1 h₁.le
          exact this
        · calc dyadicTime k' j' + t < (dyadicTime k j - t + ε) + t := by gcongr
            _ = (dyadicTime k j - t + t) + ε := by ring
            _ = dyadicTime k j + ε := by rw [tsub_add_cancel_of_le hty.le]
      have hvalue : γ (dyadicTime k' j' + t) = some y := by rw [hconstε _ hmem, hy]
      change γ (dyadicTime k' j' + t) ≠ some u
      rw [hvalue]
      exact fun e => hnadj ((Option.some.inj e) ▸ hadj)
  -- assemble
  have hstep : ∀ u, 𝓧.P x (Z u ∩ futureAt 𝓧.X (exitTime 𝓧.X x) ⁻¹' leaveEvent u r) ≤
      𝓧.P x (Z u) * ENNReal.ofReal (R * r) := by
    intro u
    have := strongMarkov_completed h x hrci hτm hτ u hF (measurableSet_leaveEvent u r)
    rw [this]
    refine mul_le_mul_right (((lawLeave_le h u r).trans (ENNReal.ofReal_le_ofReal ?_))) _
    exact mul_le_mul_of_nonneg_right (hR u) r.coe_nonneg
  rw [ProcessFamily.law, Measure.map_apply htr (measurableSet_twoStepEvent G x r)]
  calc 𝓧.P x (𝓧.trajectory ⁻¹' twoStepEvent G x r)
      ≤ 𝓧.P x (⋃ u, Z u ∩ futureAt 𝓧.X (exitTime 𝓧.X x) ⁻¹' leaveEvent u r) := by
        refine measure_mono_ae ?_
        filter_upwards [hcover] with ω hω hmem
        obtain ⟨u, hu⟩ := hω hmem
        exact mem_iUnion.2 ⟨u, hu⟩
    _ ≤ ∑ u, 𝓧.P x (Z u ∩ futureAt 𝓧.X (exitTime 𝓧.X x) ⁻¹' leaveEvent u r) := by
        exact measure_iUnion_fintype_le _ _
    _ ≤ ∑ u, 𝓧.P x (Z u) * ENNReal.ofReal (R * r) := Finset.sum_le_sum fun u _ => hstep u
    _ = (∑ u, 𝓧.P x (Z u)) * ENNReal.ofReal (R * r) := by rw [Finset.sum_mul]
    _ ≤ ENNReal.ofReal (R * r) * ENNReal.ofReal (R * r) := mul_le_mul_left hsumZ _
    _ = ENNReal.ofReal ((R * r) ^ 2) := by
        rw [sq, ENNReal.ofReal_mul (mul_nonneg hRnn r.coe_nonneg)]

/-- **The Markov property at a fixed time**, in the form used below. -/
theorem measure_eq_some_inter_shifted (v x : V) (a : ℝ≥0) {B : Set (Trajectory V)} (hB : MeasurableSet B) :
    𝓧.P v ({ω | 𝓧.X a ω = some x} ∩ shiftedPath 𝓧.X a ⁻¹' B) = 𝓧.P v {ω | 𝓧.X a ω = some x} * 𝓧.law x B := by
  have hM := (h v).2.2.2.2.2.1 a x
  have hp := measurable_pastPath 𝓧.measurable_X a
  have hs := measurable_shiftedPath 𝓧.measurable_X a
  have hrect := DFunLike.congr_fun hM (univ ×ˢ B)
  rw [Measure.map_apply (hp.prodMk hs) (MeasurableSet.univ.prod hB), Measure.prod_prod,
    Measure.map_apply hp MeasurableSet.univ, Measure.restrict_apply ((hp.prodMk hs) (MeasurableSet.univ.prod hB))] at hrect
  simp only [preimage_univ, Measure.restrict_apply MeasurableSet.univ, univ_inter] at hrect
  have hset : (fun ω => (pastPath 𝓧.X a ω, shiftedPath 𝓧.X a ω)) ⁻¹' univ ×ˢ B = shiftedPath 𝓧.X a ⁻¹' B := by
    ext ω
    simp
  rw [hset] at hrect
  rw [inter_comm]
  exact hrect

/-- At a fixed time `a`, on the walk from any `v`: `P_v(X_{a+·} ∈ twoStep(X_a, r)) ≤ (R r)²`. -/
theorem measure_badAfter_le [Finite V] [Nontrivial V] (hG : G.toSimpleGraph.Connected) {R : ℝ} (hR : ∀ u, w u ≤ R)
    (v : V) (a r : ℝ≥0) :
    𝓧.P v {ω | ∃ x, 𝓧.X a ω = some x ∧ shiftedPath 𝓧.X a ω ∈ twoStepEvent G x r} ≤ ENNReal.ofReal ((R * r) ^ 2) := by
  have := Fintype.ofFinite V
  have hSm : ∀ x, MeasurableSet {ω | 𝓧.X a ω = some x} := fun x =>
    𝓧.measurable_X a (MeasurableSpace.measurableSet_top (s := {some x}))
  have hsum : ∑ x, 𝓧.P v {ω | 𝓧.X a ω = some x} ≤ 1 := by
    have hdisj : Pairwise (Function.onFun (AEDisjoint (𝓧.P v)) fun x => {ω | 𝓧.X a ω = some x}) := by
      intro x y hxy
      refine Disjoint.aedisjoint (Set.disjoint_left.2 fun ω hx hy => hxy ?_)
      have hx' : 𝓧.X a ω = some x := hx
      have hy' : 𝓧.X a ω = some y := hy
      rw [hx'] at hy'
      exact Option.some.inj hy'
    have h₁ := tsum_meas_le_meas_iUnion_of_disjoint₀ (𝓧.P v) (fun x => (hSm x).nullMeasurableSet) hdisj
    rw [tsum_fintype] at h₁
    exact h₁.trans prob_le_one
  have hcover : {ω | ∃ x, 𝓧.X a ω = some x ∧ shiftedPath 𝓧.X a ω ∈ twoStepEvent G x r} ⊆
      ⋃ x, {ω | 𝓧.X a ω = some x} ∩ shiftedPath 𝓧.X a ⁻¹' twoStepEvent G x r := by
    rintro ω ⟨x, hx, hb⟩
    exact mem_iUnion.2 ⟨x, hx, hb⟩
  calc _ ≤ 𝓧.P v (⋃ x, {ω | 𝓧.X a ω = some x} ∩ shiftedPath 𝓧.X a ⁻¹' twoStepEvent G x r) := measure_mono hcover
    _ ≤ ∑ x, 𝓧.P v ({ω | 𝓧.X a ω = some x} ∩ shiftedPath 𝓧.X a ⁻¹' twoStepEvent G x r) :=
        measure_iUnion_fintype_le _ _
    _ ≤ ∑ x, 𝓧.P v {ω | 𝓧.X a ω = some x} * ENNReal.ofReal ((R * r) ^ 2) := by
        refine Finset.sum_le_sum fun x _ => ?_
        rw [measure_eq_some_inter_shifted h v x a (measurableSet_twoStepEvent G x r)]
        exact mul_le_mul_right (lawTwoStep_le h hG hR x r) _
    _ = (∑ x, 𝓧.P v {ω | 𝓧.X a ω = some x}) * ENNReal.ofReal ((R * r) ^ 2) := by rw [Finset.sum_mul]
    _ ≤ 1 * ENNReal.ofReal ((R * r) ^ 2) := mul_le_mul_left hsum _
    _ = _ := one_mul _

/-- `P_v(T ≥ n) → 0`, uniformly in the vertex `v` of a finite graph, for `A` nonempty. -/
theorem exists_hitT_ge_le [Finite V] {A : Set V} (hA : A.Nonempty) {η : ℝ≥0∞} (hη : 0 < η) :
    ∀ᶠ n : ℕ in atTop, ∀ v, 𝓧.P v {ω | (((n : ℝ≥0)) : WithTop ℝ≥0) ≤ hitT A (𝓧.trajectory ω)} ≤ η := by
  refine (eventually_all.2 fun v => ?_)
  let S : ℕ → Set 𝓧.Ω := fun n => {ω | hitT A (𝓧.trajectory ω) < ((n : ℝ≥0) : WithTop ℝ≥0)}
  have hmono : Monotone S := fun m n hmn ω hω => by
    have hω' : hitT A (𝓧.trajectory ω) < ((m : ℝ≥0) : WithTop ℝ≥0) := hω
    exact lt_of_lt_of_le hω' (WithTop.coe_le_coe.2 (by exact_mod_cast hmn))
  have hunion : 𝓧.P v (⋃ n, S n) = 1 := by
    refine le_antisymm prob_le_one ?_
    have hae := ae_hitT_ne_top h hA v
    rw [← measure_univ (μ := 𝓧.P v)]
    refine measure_mono_ae ?_
    filter_upwards [hae] with ω hω _
    induction hT : hitT A (𝓧.trajectory ω) using WithTop.recTopCoe with
    | top => exact absurd hT hω
    | coe t =>
      obtain ⟨n, hn⟩ := exists_nat_gt t
      exact mem_iUnion.2 ⟨n, by
        change hitT A (𝓧.trajectory ω) < _
        rw [hT]
        exact WithTop.coe_lt_coe.2 hn⟩
  have hlim := tendsto_measure_iUnion_atTop (μ := 𝓧.P v) hmono
  rw [hunion] at hlim
  have hnull : ∀ n, NullMeasurableSet (S n) (𝓧.P v) := fun n => by
    obtain ⟨E, hE, hae⟩ := exists_pastSigma_hitT_lt h A v (n : ℝ≥0)
    exact NullMeasurableSet.congr (pastSigma_le 𝓧.measurable_X _ _ hE).nullMeasurableSet hae.symm
  have hcompl : ∀ n : ℕ, 𝓧.P v {ω | (((n : ℝ≥0)) : WithTop ℝ≥0) ≤ hitT A (𝓧.trajectory ω)} = 1 - 𝓧.P v (S n) := by
    intro n
    rw [← prob_compl_eq_one_sub₀ (hnull n)]
    congr 1
    ext ω
    simp [S]
  have hlim0 : Tendsto (fun n : ℕ => 𝓧.P v {ω | (((n : ℝ≥0)) : WithTop ℝ≥0) ≤ hitT A (𝓧.trajectory ω)}) atTop (𝓝 0) := by
    simp_rw [hcompl]
    have := ENNReal.Tendsto.sub tendsto_const_nhds hlim (Or.inl ENNReal.one_ne_top) (a := 1)
    simpa using this
  exact hlim0.eventually_le_const hη

end FirstJump

/-! ### Lemma 6.E -/

section Window

variable {E : Type*} [PseudoMetricSpace E] [Countable V] {G : ConductanceGraph V} {w : V → ℝ}
  {hmin : G.EnergyMinimizer} {𝓧 : ProcessFamily V}

/-- Pathwise: for a right regular path, if on `[a, a + δ]` a vertex at distance `> ε` from `γ a` is visited and neighbours
are at distance `≤ ε`, then the shifted path lies in the event `twoStepEvent` for `r = 2δ`. -/
lemma shifted_mem_twoStepEvent {pos : V → E} {ε : ℝ} (hε : 0 ≤ ε)
    (hadj : ∀ x y, G.toSimpleGraph.Adj x y → dist (pos y) (pos x) ≤ ε) {γ : Trajectory V}
    (hrc : ∀ t : ℝ≥0, (∃ x : V, γ t = some x) → ∃ ε : ℝ≥0, 0 < ε ∧ ∀ s ∈ Set.Ico t (t + ε), γ s = γ t)
    {a δ t : ℝ≥0} (hδ : 0 < δ) (ht : t ∈ Icc a (a + δ)) {y y₀ : V} (hy : γ t = some y) (hy₀ : γ a = some y₀)
    (hlt : ε < dist (pos y) (pos y₀)) : (fun s => γ (s + a)) ∈ twoStepEvent G y₀ (2 * δ) := by
  have hne : y ≠ y₀ := by
    rintro rfl
    rw [dist_self] at hlt
    exact absurd hlt (not_lt.2 hε)
  have hnadj : ¬ G.toSimpleGraph.Adj y₀ y := fun h => absurd (hadj y₀ y h) (not_le.2 hlt)
  obtain ⟨ε', hε', hconst⟩ := hrc t ⟨y, hy⟩
  have hlt₁ : t - a < 2 * δ := by
    have h₁ : t - a ≤ δ := tsub_le_iff_left.2 ht.2
    have h₂ : δ < 2 * δ := by
      rw [two_mul]
      exact lt_add_of_pos_right _ hδ
    exact h₁.trans_lt h₂
  obtain ⟨k, j, h₁, h₂⟩ := exists_dyadicTime_mem_Ioo (lt_min hlt₁ (lt_add_of_pos_right (t - a) hε'))
  refine ⟨k, j, h₂.trans_le (min_le_left _ _), y, ?_, hne, hnadj⟩
  have hmem : dyadicTime k j + a ∈ Ico t (t + ε') := by
    have hta : t - a + a = t := tsub_add_cancel_of_le ht.1
    constructor
    · calc t = t - a + a := hta.symm
        _ ≤ dyadicTime k j + a := by gcongr
    · have h₂' := h₂.trans_le (min_le_right _ _)
      calc dyadicTime k j + a < t - a + ε' + a := by gcongr
        _ = t - a + a + ε' := by ring
        _ = t + ε' := by rw [hta]
  change γ (dyadicTime k j + a) = some y
  rw [hconst _ hmem, hy]

/-- **Paper Lemma 6.E** (window for finite tilings; any rate): on a finite connected graph, with `A` a nonempty set of
vertices and neighbouring positions at distance `≤ ε`, `P_v[Win > ε] → 0` as `δ → 0`, uniformly in `v`. (The paper has
`ε = 2 ε_n`.) -/
theorem forall_exists_measure_windowExceeds_le [Finite V] [Nontrivial V] (h : IsReflectedWalk G w hmin 𝓧)
    (hG : G.toSimpleGraph.Connected) {pos : V → E} {A : Set V} (hA : A.Nonempty) {ε : ℝ} (hε : 0 ≤ ε)
    (hadj : ∀ x y, G.toSimpleGraph.Adj x y → dist (pos y) (pos x) ≤ ε) {η : ℝ} (hη : 0 < η) :
    ∃ δ₀ : ℝ≥0, 0 < δ₀ ∧ ∀ δ : ℝ≥0, 0 < δ → δ ≤ δ₀ → ∀ v,
      𝓧.P v {ω | WindowExceeds pos A δ ε (𝓧.trajectory ω)} ≤ ENNReal.ofReal η := by
  obtain ⟨R₀, hR₀⟩ : BddAbove (range w) := (Set.finite_range w).bddAbove
  have hRpos : 0 < max R₀ 1 := lt_max_of_lt_right one_pos
  set R : ℝ := max R₀ 1 with hRdef
  have hR : ∀ u, w u ≤ R := fun u => (hR₀ ⟨u, rfl⟩).trans (le_max_left _ _)
  obtain ⟨n, hn⟩ := (exists_hitT_ge_le (𝓧 := 𝓧) h hA (η := ENNReal.ofReal (η / 2))
    (ENNReal.ofReal_pos.2 (half_pos hη))).exists
  -- the choice of `δ₀`
  set c : ℝ := 8 * R ^ 2 * (n + 1) with hc
  have hcpos : 0 < c := by positivity
  refine ⟨min 1 (η / c).toNNReal, lt_min one_pos (Real.toNNReal_pos.2 (div_pos hη hcpos)), fun δ hδ hδ₀ v => ?_⟩
  have hδ1 : (δ : ℝ) ≤ 1 := by exact_mod_cast hδ₀.trans (min_le_left _ _)
  have hδc : (δ : ℝ) ≤ η / c := by
    have h₁ : δ ≤ (η / c).toNNReal := hδ₀.trans (min_le_right _ _)
    have h₂ := NNReal.coe_le_coe.2 h₁
    rwa [Real.coe_toNNReal _ (div_pos hη hcpos).le] at h₂
  have hδpos : (0 : ℝ) < δ := by exact_mod_cast hδ
  set K : ℕ := ⌈(n : ℝ≥0) / δ⌉₊ with hK
  have hKδ : (n : ℝ≥0) ≤ (K : ℝ≥0) * δ := by
    rw [← div_le_iff₀ hδ]
    exact Nat.le_ceil _
  -- the covering
  let Bad : ℕ → Set 𝓧.Ω := fun k =>
    {ω | ∃ x, 𝓧.X ((k : ℝ≥0) * δ) ω = some x ∧ shiftedPath 𝓧.X ((k : ℝ≥0) * δ) ω ∈ twoStepEvent G x (2 * δ)}
  have hcover : ∀ᵐ ω ∂𝓧.P v, WindowExceeds pos A δ ε (𝓧.trajectory ω) →
      (((n : ℝ≥0)) : WithTop ℝ≥0) ≤ hitT A (𝓧.trajectory ω) ∨ ∃ k ∈ Finset.range K, ω ∈ Bad k := by
    obtain ⟨-, -, hrc, -⟩ := h v
    filter_upwards [hrc] with ω hω hex
    have hT : 0 < hitT A (𝓧.trajectory ω) := by
      refine lt_of_le_of_ne zero_le fun heq => ?_
      exact not_windowExceeds_of_hitT_eq_zero hε heq.symm hex
    obtain ⟨k, hkT, t, ht, y, y₀, hy, hy₀, hlt⟩ := exists_stepExceeds_of_windowExceeds hδ hT hex
    by_cases hkK : k < K
    · right
      refine ⟨k, Finset.mem_range.2 hkK, y₀, hy₀, ?_⟩
      have ht' : t ∈ Icc ((k : ℝ≥0) * δ) ((k : ℝ≥0) * δ + δ) := by
        refine ⟨ht.1, ht.2.trans_eq ?_⟩
        push_cast
        ring
      exact shifted_mem_twoStepEvent hε hadj hω hδ ht' hy hy₀ hlt
    · left
      rw [not_lt] at hkK
      refine le_trans (WithTop.coe_le_coe.2 (hKδ.trans ?_)) hkT.le
      gcongr
  calc 𝓧.P v {ω | WindowExceeds pos A δ ε (𝓧.trajectory ω)}
      ≤ 𝓧.P v ({ω | (((n : ℝ≥0)) : WithTop ℝ≥0) ≤ hitT A (𝓧.trajectory ω)} ∪ ⋃ k ∈ Finset.range K, Bad k) := by
        refine measure_mono_ae ?_
        filter_upwards [hcover] with ω hω hmem
        rcases hω hmem with hl | ⟨k, hk, hb⟩
        · exact Or.inl hl
        · exact Or.inr (mem_biUnion hk hb)
    _ ≤ 𝓧.P v {ω | (((n : ℝ≥0)) : WithTop ℝ≥0) ≤ hitT A (𝓧.trajectory ω)} + 𝓧.P v (⋃ k ∈ Finset.range K, Bad k) :=
        measure_union_le _ _
    _ ≤ ENNReal.ofReal (η / 2) + ∑ k ∈ Finset.range K, ENNReal.ofReal ((R * ((2 * δ : ℝ≥0) : ℝ)) ^ 2) := by
        refine add_le_add (hn v) ((measure_biUnion_finset_le _ _).trans (Finset.sum_le_sum fun k _ => ?_))
        exact measure_badAfter_le h hG hR v _ _
    _ ≤ ENNReal.ofReal (η / 2) + ENNReal.ofReal (η / 2) := by
        refine add_le_add le_rfl ?_
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
          ← ENNReal.ofReal_mul (Nat.cast_nonneg K)]
        refine ENNReal.ofReal_le_ofReal ?_
        have hKle : (K : ℝ) ≤ n / δ + 1 := by
          have := Nat.ceil_lt_add_one (a := (n : ℝ≥0) / δ) zero_le
          have h₂ := NNReal.coe_lt_coe.2 this
          push_cast at h₂
          exact h₂.le
        have hval : (R * ((2 * δ : ℝ≥0) : ℝ)) ^ 2 = 4 * R ^ 2 * δ ^ 2 := by
          push_cast
          ring
        rw [hval]
        have hfield : ((n : ℝ) / δ + 1) * (4 * R ^ 2 * δ ^ 2) = 4 * R ^ 2 * δ * (n + δ) := by
          field_simp
        calc (K : ℝ) * (4 * R ^ 2 * δ ^ 2) ≤ ((n : ℝ) / δ + 1) * (4 * R ^ 2 * δ ^ 2) :=
              mul_le_mul_of_nonneg_right hKle (by positivity)
          _ = 4 * R ^ 2 * δ * (n + δ) := hfield
          _ ≤ 4 * R ^ 2 * δ * (n + 1) := by gcongr
          _ = (c / 2) * δ := by rw [hc]; ring
          _ ≤ (c / 2) * (η / c) := by gcongr
          _ = η / 2 := by field_simp
    _ = ENNReal.ofReal η := by
        rw [← ENNReal.ofReal_add (half_pos hη).le (half_pos hη).le, add_halves]

end Window

end ParameterizedWalk
