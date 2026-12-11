import PositiveQMetric.S18.O17LocCode
import PositiveQMetric.S18.AssemblyMeasurable
import PositiveQMetric.S17.B2_22
import PositiveQMetric.S18.T18WL
import LQGMetric.Meas.UM
import LQGMetric.Prob.PolishContinuousMap
import PositiveQMetric.S18.T18O3F4

/-!
# O17-Loc, measurability: the shell-window event is null-measurable

`t18o17ShellWin (D h) C z r M₀` quantifies over all pairs of arms (actual curves) and asks actual
connector curves. With the code form (`o17loc_allArm_iff_code`, `O17LocCode.lean`):

* the minimal constrained distance between two codes, `o17locConn`, is jointly lower
  semicontinuous in (metric, code, code) on `LSCMetric × C(I, ℝ^d)²` (A.2's
  `lowerSemicontinuous_constrainedSpeedInf` and its compact-parameter infimum), hence Borel
  (`o17loc_conn_lsc`);
* arm codes are Borel in (metric, centre, code, speed) (A.9's `measurableSet_metricSpeedBound`,
  closed box conditions) (`o17loc_measurableSet_arm`);
* so the "bad pair" relation `o17locBad` (two arm codes whose connection cost exceeds the
  budget) is Borel (`o17loc_measurableSet_bad`);
* the complement of the event is a countable union over windows `M` and bad index sets `T` of
  projections of Borel sets along the Polish space `ℝ^d × (ℕ → codes × speeds)`
  (`o17loc_not_shellWin_iff`), hence universally measurable (`LQGMetric.UMeasurableSet.setOf_exists`);
* for a Borel rule whose identity maps are a.s. continuous, the event is null-measurable
  (`o17loc_shellWin_nullMeasurable`), after modifying the rule off a conull measurable set (the
  pattern of `t18d1r4_nullMeasurable_event`).
-/

set_option autoImplicit false

noncomputable section

namespace PositiveQMetric

open Set Filter Topology MeasureTheory
open scoped _root_.ENNReal NNReal
open Assembly Interfaces HigherDimLQGMetric

local instance o17locLSCSC (d : ℕ) : SecondCountableTopology (LSCMetric (Space d)) :=
  TopologicalSpace.secondCountableTopology_induced _ _ _
local instance o17locCMS (d : ℕ) : MeasurableSpace C(unitInterval, Space d) := borel _
local instance o17locCBS (d : ℕ) : BorelSpace C(unitInterval, Space d) := ⟨rfl⟩
local instance o17locCPS (d : ℕ) : PolishSpace C(unitInterval, Space d) :=
  LQGMetric.polishSpace_continuousMap _ _

variable {d : ℕ}

/-! ## §1. The connection cost is lower semicontinuous, hence Borel -/

/-- **Joint lower semicontinuity of the connection cost** in (metric, code, code). -/
theorem o17loc_conn_lsc {K : Set (Space d)} (hK : IsCompact K) :
    LowerSemicontinuous (fun q : LSCMetric (Space d) ×
        (C(unitInterval, Space d) × C(unitInterval, Space d)) =>
      o17locConn q.1.toExtMetric K q.2.1 q.2.2) := by
  have hD : LowerSemicontinuous (fun p : LSCMetric (Space d) × (Space d × Space d) =>
      p.1.toExtMetric (p.2.1, p.2.2)) := S17.lowerSemicontinuous_lscMetric_eval
  have hcsi := Appendix.lowerSemicontinuous_constrainedSpeedInf
    (fun (M : LSCMetric (Space d)) (x y : Space d) => M.toExtMetric (x, y)) hD hK
  have hψ : Continuous (fun w : (LSCMetric (Space d) ×
      (C(unitInterval, Space d) × C(unitInterval, Space d))) × (unitInterval × unitInterval) =>
      (w.1.1, (w.1.2.1 w.2.1, w.1.2.2 w.2.2))) := by fun_prop
  have hf := hcsi.comp hψ
  have hinf := Appendix.lowerSemicontinuous_iInf_compact_parameter hf
  have e : (fun q : LSCMetric (Space d) ×
        (C(unitInterval, Space d) × C(unitInterval, Space d)) =>
      o17locConn q.1.toExtMetric K q.2.1 q.2.2) =
      (fun s => ⨅ t, ((fun p : LSCMetric (Space d) × (Space d × Space d) =>
        Appendix.constrainedSpeedInf
          ((fun (M : LSCMetric (Space d)) (x y : Space d) => M.toExtMetric (x, y)) p.1)
            K p.2.1 p.2.2) ∘
        (fun w : (LSCMetric (Space d) ×
          (C(unitInterval, Space d) × C(unitInterval, Space d))) × (unitInterval × unitInterval) =>
          (w.1.1, (w.1.2.1 w.2.1, w.1.2.2 w.2.2)))) (s, t)) := rfl
  rw [e]
  exact hinf

theorem o17loc_conn_measurable {K : Set (Space d)} (hK : IsCompact K) :
    Measurable (fun q : LSCMetric (Space d) ×
        (C(unitInterval, Space d) × C(unitInterval, Space d)) =>
      o17locConn q.1.toExtMetric K q.2.1 q.2.2) :=
  (o17loc_conn_lsc hK).measurable

/-- Evaluation of the metric is jointly Borel. -/
theorem o17loc_eval_measurable :
    Measurable (fun p : LSCMetric (Space d) × (Space d × Space d) => p.1.toExtMetric p.2) :=
  S17.lowerSemicontinuous_lscMetric_eval.measurable

/-! ## §2. Arm codes and the bad relation are Borel -/

theorem o17loc_isClosed_cbox_rel (s : ℝ) :
    IsClosed {q : Space d × Space d | q.2 ∈ HigherDimLFPP.DGZ.cbox q.1 s} := by
  have : {q : Space d × Space d | q.2 ∈ HigherDimLFPP.DGZ.cbox q.1 s} =
      ⋂ i : Fin d, {q : Space d × Space d | |q.2 i - q.1 i| ≤ s} := by
    ext q; simp only [HigherDimLFPP.DGZ.cbox, mem_iInter, mem_ofPred_eq]
  rw [this]
  exact isClosed_iInter fun i => isClosed_le (continuous_abs.comp
    (((PiLp.continuous_apply 2 _ i).comp continuous_snd).sub
      ((PiLp.continuous_apply 2 _ i).comp continuous_fst))) continuous_const

theorem o17loc_isOpen_obox_rel (s : ℝ) :
    IsOpen {q : Space d × Space d | q.2 ∈ HigherDimLFPP.DGZ.obox q.1 s} := by
  have : {q : Space d × Space d | q.2 ∈ HigherDimLFPP.DGZ.obox q.1 s} =
      ⋂ i : Fin d, {q : Space d × Space d | |q.2 i - q.1 i| < s} := by
    ext q; simp only [HigherDimLFPP.DGZ.obox, mem_iInter, mem_ofPred_eq]
  rw [this]
  exact isOpen_iInter_of_finite fun i => isOpen_lt (continuous_abs.comp
    (((PiLp.continuous_apply 2 _ i).comp continuous_snd).sub
      ((PiLp.continuous_apply 2 _ i).comp continuous_fst))) continuous_const

/-- **Arm codes are Borel** in (metric, centre, code, speed). -/
theorem o17loc_measurableSet_arm {Z : Type*} [MeasurableSpace Z]
    (D' : Z → LSCMetric (Space d)) (hD' : Measurable D')
    (x : Z → Space d) (hx : Measurable x) (P : Z → C(unitInterval, Space d)) (hP : Measurable P)
    (L : Z → ℝ≥0) (hL : Measurable L) {K : Set (Space d)} (hK : IsClosed K) (s : ℝ) :
    MeasurableSet {z | O17LocArm (D' z).toExtMetric (HigherDimLFPP.DGZ.cbox (x z) s)
      (HigherDimLFPP.DGZ.obox (x z) (64 * s)) K (P z) (L z)} := by
  have h1 : MeasurableSet {z | ∀ t, P z t ∈ K} := by
    have hc : IsClosed {Q : C(unitInterval, Space d) | ∀ t, Q t ∈ K} := by
      have : {Q : C(unitInterval, Space d) | ∀ t, Q t ∈ K} =
          ⋂ t, (fun Q : C(unitInterval, Space d) => Q t) ⁻¹' K := by
        ext Q; simp only [mem_ofPred_eq, mem_iInter, mem_preimage]
      rw [this]
      exact isClosed_iInter fun t => hK.preimage (continuous_eval_const t)
    exact hP hc.measurableSet
  have h2 : MeasurableSet {z | P z 0 ∈ HigherDimLFPP.DGZ.cbox (x z) s} := by
    have hm : Measurable (fun z => (x z, P z 0)) :=
      hx.prodMk ((continuous_eval_const 0).measurable.comp hP)
    exact hm (o17loc_isClosed_cbox_rel s).measurableSet
  have h3 : MeasurableSet {z | P z 1 ∉ HigherDimLFPP.DGZ.obox (x z) (64 * s)} := by
    have hm : Measurable (fun z => (x z, P z 1)) :=
      hx.prodMk ((continuous_eval_const 1).measurable.comp hP)
    exact (hm (o17loc_isOpen_obox_rel (64 * s)).measurableSet).compl
  have hDt : ∀ z, LowerSemicontinuous (fun xy : Space d × Space d =>
      (fun (z : Z) (x y : Space d) => (D' z).toExtMetric (x, y)) z xy.1 xy.2) := by
    intro z
    have e : (fun xy : Space d × Space d =>
        (fun (z : Z) (x y : Space d) => (D' z).toExtMetric (x, y)) z xy.1 xy.2) =
        fun xy => (D' z) xy := rfl
    rw [e]
    exact (D' z).lowerSemicontinuous
  have hDm : Measurable (fun zxy : Z × (Space d × Space d) =>
      (fun (z : Z) (x y : Space d) => (D' z).toExtMetric (x, y)) zxy.1 zxy.2.1 zxy.2.2) := by
    have hm : Measurable (fun zxy : Z × (Space d × Space d) => (D' zxy.1, zxy.2)) :=
      (hD'.comp measurable_fst).prodMk measurable_snd
    have h := o17loc_eval_measurable.comp hm
    have e : (fun zxy : Z × (Space d × Space d) =>
        (fun (z : Z) (x y : Space d) => (D' z).toExtMetric (x, y)) zxy.1 zxy.2.1 zxy.2.2) =
        ((fun p : LSCMetric (Space d) × (Space d × Space d) => p.1.toExtMetric p.2) ∘
          fun zxy : Z × (Space d × Space d) => (D' zxy.1, zxy.2)) := rfl
    rw [e]
    exact h
  have h4 : MeasurableSet {z | Appendix.MetricSpeedBound
      (fun x y => (D' z).toExtMetric (x, y)) (IccExtend zero_le_one (P z)) (L z) 0 1} :=
    Appendix.measurableSet_metricSpeedBound (fun (z : Z) (x y : Space d) => (D' z).toExtMetric (x, y))
      (fun z => IccExtend zero_le_one (P z)) L zero_le_one hDt hDm
      (fun z => (P z).continuous.Icc_extend')
      (fun t => (continuous_eval_const _).measurable.comp hP) hL
  exact h1.inter (h2.inter (h3.inter h4))

/-- The parameter space of one bad pair: two codes and two speeds. -/
abbrev O17LocW (d : ℕ) : Type :=
  (C(unitInterval, Space d) × C(unitInterval, Space d)) × (ℝ≥0 × ℝ≥0)

/-- **The bad relation** at scale `s`: at centre `x`, two arm codes whose connection cost
exceeds the budget `C (LP + LQ)`. -/
def o17locBad (D' : Distribution d → LSCMetric (Space d)) (K : Set (Space d)) (C s : ℝ) :
    Set (Distribution d × (Space d × O17LocW d)) :=
  {q | O17LocArm (D' q.1).toExtMetric (HigherDimLFPP.DGZ.cbox q.2.1 s)
      (HigherDimLFPP.DGZ.obox q.2.1 (64 * s)) K q.2.2.1.1 q.2.2.2.1 ∧
    O17LocArm (D' q.1).toExtMetric (HigherDimLFPP.DGZ.cbox q.2.1 s)
      (HigherDimLFPP.DGZ.obox q.2.1 (64 * s)) K q.2.2.1.2 q.2.2.2.2 ∧
    ENNReal.ofReal C * ((q.2.2.2.1 : ℝ≥0∞) + q.2.2.2.2) <
      o17locConn (D' q.1).toExtMetric K q.2.2.1.1 q.2.2.1.2}

theorem o17loc_measurableSet_bad (D' : Distribution d → LSCMetric (Space d))
    (hD' : Measurable D') {K : Set (Space d)} (hK : IsCompact K) (C s : ℝ) :
    MeasurableSet (o17locBad D' K C s) := by
  have hD1 : Measurable (fun q : Distribution d × (Space d × O17LocW d) => D' q.1) :=
    hD'.comp measurable_fst
  have hx : Measurable (fun q : Distribution d × (Space d × O17LocW d) => q.2.1) :=
    measurable_snd.fst
  have hP : Measurable (fun q : Distribution d × (Space d × O17LocW d) => q.2.2.1.1) :=
    measurable_snd.snd.fst.fst
  have hQ : Measurable (fun q : Distribution d × (Space d × O17LocW d) => q.2.2.1.2) :=
    measurable_snd.snd.fst.snd
  have hLP : Measurable (fun q : Distribution d × (Space d × O17LocW d) => q.2.2.2.1) :=
    measurable_snd.snd.snd.fst
  have hLQ : Measurable (fun q : Distribution d × (Space d × O17LocW d) => q.2.2.2.2) :=
    measurable_snd.snd.snd.snd
  have a1 := o17loc_measurableSet_arm _ hD1 _ hx _ hP _ hLP hK.isClosed s
  have a2 := o17loc_measurableSet_arm _ hD1 _ hx _ hQ _ hLQ hK.isClosed s
  have hleft : Measurable (fun q : Distribution d × (Space d × O17LocW d) =>
      ENNReal.ofReal C * ((q.2.2.2.1 : ℝ≥0∞) + q.2.2.2.2)) :=
    measurable_const.mul ((measurable_coe_nnreal_ennreal.comp hLP).add
      (measurable_coe_nnreal_ennreal.comp hLQ))
  have hright : Measurable (fun q : Distribution d × (Space d × O17LocW d) =>
      o17locConn (D' q.1).toExtMetric K q.2.2.1.1 q.2.2.1.2) := by
    have h := (o17loc_conn_measurable hK).comp (hD1.prodMk (hP.prodMk hQ))
    exact h
  exact a1.inter (a2.inter (measurableSet_lt hleft hright))

/-! ## §3. The failure of the shell window as a countable union of projections -/

theorem o17loc_capped_isCompact (z : Space d) (r : ℝ) : IsCompact (cappedConstraint z r) :=
  t18o3_isCompact_cubAnn z (r / 4) (4 * r)

/-- A default parameter. -/
def o17locW0 (d : ℕ) : O17LocW d :=
  ((ContinuousMap.const _ 0, ContinuousMap.const _ 0), (0, 0))

/-- **One shell fails iff a bad pair of codes exists** (`o17loc_allArm_iff_code`). -/
theorem o17loc_not_allArm_iff (D' : Distribution d → LSCMetric (Space d)) (h : Distribution d)
    (hval : Continuous (D' h).toExtMetric.val) (C : ℝ) (z : Space d) (r : ℝ) (x : Space d)
    (s : ℝ) :
    ¬ S15.AllArmAnnulus (D' h).toExtMetric (HigherDimLFPP.DGZ.cbox x s)
        (HigherDimLFPP.DGZ.obox x (64 * s)) univ (cappedConstraint z r) C ↔
      ∃ w : O17LocW d, (h, x, w) ∈ o17locBad D' (cappedConstraint z r) C s := by
  have hlsc : LowerSemicontinuous (fun q : Space d × Space d => (D' h).toExtMetric q) := by
    have e : (fun q : Space d × Space d => (D' h).toExtMetric q) = fun q => (D' h) q := rfl
    rw [e]
    exact (D' h).lowerSemicontinuous
  rw [o17loc_allArm_iff_code hlsc hval (o17loc_capped_isCompact z r) C]
  constructor
  · intro hn
    push_neg at hn
    obtain ⟨P, Q, LP, LQ, hP, hQ, hlt⟩ := hn
    refine ⟨((P, Q), (LP, LQ)), ?_⟩
    simp only [o17locBad, mem_ofPred_eq]
    exact ⟨hP, hQ, hlt⟩
  · rintro ⟨w, hw⟩ hall
    simp only [o17locBad, mem_ofPred_eq] at hw
    exact absurd hw.2.2 (not_lt.2 (hall _ _ _ _ hw.1 hw.2.1))

/-- **Counting**: fewer than half good shells in the window `range M` iff some index set `T`
of bad shells has `2 (M - #T) < M`. -/
theorem o17loc_not_window_iff {good : ℕ → Prop} {inst : DecidablePred good} {M : ℕ} :
    2 * ((Finset.range M).filter good).card < M ↔
      ∃ T : Finset ℕ, T ⊆ Finset.range M ∧ 2 * (M - T.card) < M ∧ ∀ i ∈ T, ¬ good i := by
  constructor
  · intro hlt
    refine ⟨Finset.range M \ (Finset.range M).filter good, Finset.sdiff_subset, ?_, ?_⟩
    · rw [Finset.card_sdiff_of_subset (Finset.filter_subset _ _), Finset.card_range]
      have hle : ((Finset.range M).filter good).card ≤ M := by
        have := Finset.card_le_card (Finset.filter_subset good (Finset.range M))
        rwa [Finset.card_range] at this
      omega
    · intro i hi hg
      rw [Finset.mem_sdiff, Finset.mem_filter] at hi
      exact hi.2 ⟨hi.1, hg⟩
  · rintro ⟨T, hT, hlt, hbad⟩
    have hsub : (Finset.range M).filter good ⊆ Finset.range M \ T := by
      intro i hi
      rw [Finset.mem_filter] at hi
      rw [Finset.mem_sdiff]
      exact ⟨hi.1, fun hiT => hbad i hiT hi.2⟩
    have h1 := Finset.card_le_card hsub
    rw [Finset.card_sdiff_of_subset hT, Finset.card_range] at h1
    omega

/-- The collar of centres. -/
def o17locCollar (z : Space d) (r : ℝ) : Set (Space d) :=
  {x | 2 * r ≤ cubicalRadius (x - z) ∧ cubicalRadius (x - z) ≤ 5 * r / 2}

/-- The window condition on `(M, T)`. -/
def o17locWin (M₀ : ℕ) (MT : ℕ × Finset ℕ) : Prop :=
  M₀ ≤ MT.1 ∧ MT.2 ⊆ Finset.range MT.1 ∧ 2 * (MT.1 - MT.2.card) < MT.1

/-- The Borel relation of one `(M, T)`: a centre in the collar and bad code pairs at every shell
of `T`. -/
def o17locRel (D' : Distribution d → LSCMetric (Space d)) (C : ℝ) (z : Space d) (r : ℝ)
    (MT : ℕ × Finset ℕ) : Set (Distribution d × (Space d × (ℕ → O17LocW d))) :=
  {q | q.2.1 ∈ o17locCollar z r ∧ ∀ i ∈ MT.2,
    (q.1, q.2.1, q.2.2 i) ∈ o17locBad D' (cappedConstraint z r) C (r / 64 ^ (MT.1 + 2 + i))}

/-- **The failure of the shell window, decomposed**: a window `(M, T)` and a point of the
Polish space `ℝ^d × (ℕ → codes × speeds)` in a Borel relation. -/
theorem o17loc_not_shellWin_iff (D' : Distribution d → LSCMetric (Space d)) (h : Distribution d)
    (hval : Continuous (D' h).toExtMetric.val) (C : ℝ) (z : Space d) (r : ℝ) (M₀ : ℕ) :
    ¬ t18o17ShellWin (D' h).toExtMetric C z r M₀ ↔
      ∃ MT : ℕ × Finset ℕ, o17locWin M₀ MT ∧ ∃ y, (h, y) ∈ o17locRel D' C z r MT := by
  constructor
  · intro hn
    simp only [t18o17ShellWin, not_forall, not_le] at hn
    obtain ⟨x, hx1, hx2, M, hM, hlt⟩ := hn
    obtain ⟨T, hT, hTlt, hTbad⟩ := o17loc_not_window_iff.1 hlt
    have hch : ∀ i : ℕ, ∃ w : O17LocW d,
        (∃ w', (h, x, w') ∈ o17locBad D' (cappedConstraint z r) C (r / 64 ^ (M + 2 + i))) →
          (h, x, w) ∈ o17locBad D' (cappedConstraint z r) C (r / 64 ^ (M + 2 + i)) := by
      intro i
      by_cases hb : ∃ w', (h, x, w') ∈ o17locBad D' (cappedConstraint z r) C
          (r / 64 ^ (M + 2 + i))
      · obtain ⟨w, hw⟩ := hb
        exact ⟨w, fun _ => hw⟩
      · exact ⟨o17locW0 d, fun hb' => absurd hb' hb⟩
    choose y2 hy2 using hch
    refine ⟨(M, T), ⟨hM, hT, hTlt⟩, (x, y2), ?_⟩
    simp only [o17locRel, o17locCollar, mem_ofPred_eq]
    refine ⟨⟨hx1, hx2⟩, fun i hi => hy2 i ?_⟩
    exact (o17loc_not_allArm_iff D' h hval C z r x _).1 (hTbad i hi)
  · rintro ⟨⟨M, T⟩, ⟨hM, hT, hlt⟩, ⟨x, y2⟩, hrel⟩ hW
    simp only [o17locRel, o17locCollar, mem_ofPred_eq] at hrel
    obtain ⟨⟨hx1, hx2⟩, hbad⟩ := hrel
    have hge := hW x hx1 hx2 M hM
    exact absurd hge (not_le.2 (o17loc_not_window_iff.2 ⟨T, hT, hlt, fun i hi hg =>
      (o17loc_not_allArm_iff D' h hval C z r x _).2 ⟨y2 i, hbad i hi⟩ hg⟩))

/-- The relation of one window is Borel. -/
theorem o17loc_measurableSet_rel (D' : Distribution d → LSCMetric (Space d))
    (hD' : Measurable D') (C : ℝ) (z : Space d) (r : ℝ) (MT : ℕ × Finset ℕ) :
    MeasurableSet (o17locRel D' C z r MT) := by
  have hcol : MeasurableSet {q : Distribution d × (Space d × (ℕ → O17LocW d)) |
      q.2.1 ∈ o17locCollar z r} := by
    have hc : IsClosed (o17locCollar z r) :=
      (isClosed_le continuous_const (t18o3_continuous_cr z)).inter
        (isClosed_le (t18o3_continuous_cr z) continuous_const)
    exact measurable_snd.fst hc.measurableSet
  have hbad : ∀ i, MeasurableSet {q : Distribution d × (Space d × (ℕ → O17LocW d)) |
      (q.1, q.2.1, q.2.2 i) ∈ o17locBad D' (cappedConstraint z r) C (r / 64 ^ (MT.1 + 2 + i))} := by
    intro i
    have hm : Measurable (fun q : Distribution d × (Space d × (ℕ → O17LocW d)) =>
        (q.1, q.2.1, q.2.2 i)) :=
      measurable_fst.prodMk (measurable_snd.fst.prodMk
        ((measurable_pi_apply i).comp measurable_snd.snd))
    exact hm (o17loc_measurableSet_bad D' hD' (o17loc_capped_isCompact z r) C _)
  have e : o17locRel D' C z r MT = {q : Distribution d × (Space d × (ℕ → O17LocW d)) |
      q.2.1 ∈ o17locCollar z r} ∩ ⋂ i ∈ MT.2, {q : Distribution d × (Space d × (ℕ → O17LocW d)) |
      (q.1, q.2.1, q.2.2 i) ∈ o17locBad D' (cappedConstraint z r) C (r / 64 ^ (MT.1 + 2 + i))} := by
    ext q
    simp only [o17locRel, mem_inter_iff, mem_iInter, mem_ofPred_eq]
  rw [e]
  exact hcol.inter (Finset.measurableSet_biInter _ fun i _ => hbad i)

/-- **Universal measurability of the shell window** for a Borel family of lower semicontinuous
metrics whose identity maps are continuous. -/
theorem o17loc_shellWin_umeas (D' : Distribution d → LSCMetric (Space d)) (hD' : Measurable D')
    (hval : ∀ h, Continuous (D' h).toExtMetric.val) (C : ℝ) (z : Space d) (r : ℝ) (M₀ : ℕ) :
    LQGMetric.UMeasurableSet {h | t18o17ShellWin (D' h).toExtMetric C z r M₀} := by
  have e : {h | t18o17ShellWin (D' h).toExtMetric C z r M₀} =
      (⋃ MT : ℕ × Finset ℕ, {h | o17locWin M₀ MT ∧ ∃ y, (h, y) ∈ o17locRel D' C z r MT})ᶜ := by
    ext h
    simp only [mem_ofPred_eq, mem_compl_iff, mem_iUnion]
    exact (not_iff_comm.1 (o17loc_not_shellWin_iff D' h (hval h) C z r M₀)).symm
  rw [e]
  refine (LQGMetric.UMeasurableSet.iUnion fun MT => ?_).compl
  by_cases hw : o17locWin M₀ MT
  · simp only [hw, true_and]
    exact LQGMetric.UMeasurableSet.setOf_exists (o17loc_measurableSet_rel D' hD' C z r MT)
  · simp only [hw, false_and, ofPred_false]
    exact LQGMetric.UMeasurableSet.empty

/-! ## §4. Null-measurability for a Borel rule -/

/-- **O17-Loc, measurability**: for a `PreStrong` rule with almost surely bounded balls, the
shell-window event is null-measurable for the law of the field, at every centre, radius,
constant and threshold. -/
theorem o17loc_shellWin_nullMeasurable (p : Parameters) {D : Rule p} (hDpre : PreStrong p D)
    (hBD : ∀ᵐ h ∂i11Law p, MetricBallsBoundedInput (D h).toExtMetric) (C : ℝ) (z : Space p.d)
    (r : ℝ) (M₀ : ℕ) :
    NullMeasurableSet {h | t18o17ShellWin (D h).toExtMetric C z r M₀} (i11Law p) := by
  set G₀ : Set (Distribution p.d) :=
    (toMeasurable (i11Law p) {h | ¬ MetricBallsBoundedInput (D h).toExtMetric})ᶜ with hG₀def
  have hG₀m : MeasurableSet G₀ := (measurableSet_toMeasurable _ _).compl
  have hG₀G : ∀ h ∈ G₀, MetricBallsBoundedInput (D h).toExtMetric := fun h hh => by
    by_contra hn
    exact hh (subset_toMeasurable _ _ hn)
  have hG₀ae : ∀ᵐ h ∂i11Law p, h ∈ G₀ := by
    have h0 : i11Law p (toMeasurable (i11Law p)
        {h | ¬ MetricBallsBoundedInput (D h).toExtMetric}) = 0 := by
      rw [measure_toMeasurable]
      exact ae_iff.1 hBD
    rw [ae_iff]
    simpa [hG₀def] using h0
  obtain ⟨h₀, hh₀⟩ := hG₀ae.exists
  classical
  let D' : Distribution p.d → LSCMetric (Space p.d) := fun h => if h ∈ G₀ then D h else D h₀
  have hD'm : Measurable D' :=
    Measurable.ite hG₀m (s18_measurable_rule hDpre.borel) measurable_const
  have hv : ∀ h, Continuous (D' h).toExtMetric.val := by
    intro h
    by_cases hh : h ∈ G₀
    · have e : D' h = D h := if_pos hh
      rw [e]; exact t18wl_continuous_val_of_mbb (D h) (hG₀G h hh)
    · have e : D' h = D h₀ := if_neg hh
      rw [e]; exact t18wl_continuous_val_of_mbb (D h₀) (hG₀G h₀ hh₀)
  have hU := o17loc_shellWin_umeas D' hD'm hv C z r M₀
  refine (hU.nullMeasurableSet (i11Law p)).congr (Filter.eventuallyEqSet_iff.2 ?_)
  filter_upwards [hG₀ae] with h hh
  have e : D' h = D h := if_pos hh
  show t18o17ShellWin (D' h).toExtMetric C z r M₀ ↔ t18o17ShellWin (D h).toExtMetric C z r M₀
  rw [e]

end PositiveQMetric

end

#print axioms PositiveQMetric.o17loc_conn_lsc
#print axioms PositiveQMetric.o17loc_measurableSet_arm
#print axioms PositiveQMetric.o17loc_measurableSet_bad
#print axioms PositiveQMetric.o17loc_not_shellWin_iff
#print axioms PositiveQMetric.o17loc_shellWin_umeas
#print axioms PositiveQMetric.o17loc_shellWin_nullMeasurable
