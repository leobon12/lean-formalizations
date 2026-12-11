import PositiveQMetric.S18.O1AnnMeasCode
import PositiveQMetric.S18.O17Loc

/-!
# O1-AnnMeas, part 2: one annulus success event is null-measurable (`O1AnnSuccNullMeasInput`, PROVED)

O1-Place's named input `O1AnnSuccNullMeasInput p E c a C₀ H` (`S18/O1PlaceLim.lean`): the success event
`O1AnnSucc` of one annulus, for `E_h` at its own raw unit `s_ρ(x₀) = c(ρ) e^{ξ h_ρ(x₀)}` with finitely many anchors,
is null-measurable for the law of the field.

Route (the speed-bounded curve codes of O17-Loc and O1-Meas):

* the code form (`o1annmeas_succ_iff`, part 1) turns the three clauses into conditions on
  (metric, code, speed) ∈ `LSCMetric × C(I, ℝ^d) × ℝ≥0`;
* arm codes are Borel (`o1annmeas_measurableSet_arm`: closed range and end conditions, A.9's
  `measurableSet_metricSpeedBound`); A.2's constrained speed infimum and the minimal constrained distance
  `o17locConn` are lower semicontinuous in (metric, code, code), hence Borel (`o1meas_csi_measurable`,
  `o17loc_conn_measurable`); the raw unit is measurable in the field (`measurable_sphereAvg_left`);
* the crossing test and the connector are "for every (code, speed)" of a Borel relation — co-analytic, hence
  universally measurable (`LQGMetric.UMeasurableSet.setOf_forall`); the anchored core is a countable intersection
  of Borel sets (`o1annmeas_umeas`);
* the rule is modified off a conull measurable set on which its coordinate maps are continuous (bounded balls,
  `t18wl_continuous_val_of_mbb`), the pattern of `t18d1r4_nullMeasurable_event` / `o17loc_shellWin_nullMeasurable`
  (`o1annmeas_nullMeasurable`);
* for a canonical `PreStrong` rule with `0 < Q`, balls are a.s. bounded (`o17loc_canonical_mbb`), so the input holds
  (`o1annmeas_holds`), and O1-Place's placement input of the coupling holds outright
  (`o1annmeas_placementInput`).

No measurable hull is used: the event itself is null-measurable.
-/

set_option autoImplicit false

noncomputable section

namespace PositiveQMetric

open Set Filter Topology MeasureTheory
open scoped _root_.ENNReal NNReal
open Assembly Interfaces HigherDimLQGMetric

local instance o1annmeasLSCSC (d : ℕ) : SecondCountableTopology (LSCMetric (Space d)) :=
  TopologicalSpace.secondCountableTopology_induced _ _ _
local instance o1annmeasCMS (d : ℕ) : MeasurableSpace C(unitInterval, Space d) := borel _
local instance o1annmeasCBS (d : ℕ) : BorelSpace C(unitInterval, Space d) := ⟨rfl⟩
local instance o1annmeasCPS (d : ℕ) : PolishSpace C(unitInterval, Space d) :=
  LQGMetric.polishSpace_continuousMap _ _

section Borel

variable {d : ℕ}

theorem o1annmeas_isClosed_band (x₀ : Space d) (ρ : ℝ) : IsClosed (o1annmeasBand x₀ ρ) :=
  (isClosed_le continuous_const (t18o3_continuous_cr x₀)).inter
    (isClosed_le (t18o3_continuous_cr x₀) continuous_const)

/-- **Arm codes are Borel** in (parameter, code, speed), for a measurable metric-valued map. -/
theorem o1annmeas_measurableSet_arm {Z : Type*} [MeasurableSpace Z]
    (D' : Z → LSCMetric (Space d)) (hD' : Measurable D') (x₀ : Space d) (ρ : ℝ)
    (P : Z → C(unitInterval, Space d)) (hP : Measurable P) (L : Z → ℝ≥0) (hL : Measurable L) :
    MeasurableSet {z | O1AnnMeasArm (D' z).toExtMetric x₀ ρ (P z) (L z)} := by
  have h1 : MeasurableSet {z | ∀ t, P z t ∈ o1annmeasBand x₀ ρ} := by
    have hc : IsClosed {Q : C(unitInterval, Space d) | ∀ t, Q t ∈ o1annmeasBand x₀ ρ} := by
      have : {Q : C(unitInterval, Space d) | ∀ t, Q t ∈ o1annmeasBand x₀ ρ} =
          ⋂ t, (fun Q : C(unitInterval, Space d) => Q t) ⁻¹' o1annmeasBand x₀ ρ := by
        ext Q; simp only [mem_ofPred_eq, mem_iInter, mem_preimage]
      rw [this]
      exact isClosed_iInter fun t => (o1annmeas_isClosed_band x₀ ρ).preimage (continuous_eval_const t)
    exact hP hc.measurableSet
  have h2 : MeasurableSet {z | (cubicalRadius (P z 0 - x₀) = ρ ∧ cubicalRadius (P z 1 - x₀) = 2 * ρ) ∨
      (cubicalRadius (P z 1 - x₀) = ρ ∧ cubicalRadius (P z 0 - x₀) = 2 * ρ)} := by
    have hc0 : Continuous (fun Q : C(unitInterval, Space d) => cubicalRadius (Q 0 - x₀)) :=
      (t18o3_continuous_cr x₀).comp (continuous_eval_const 0)
    have hc1 : Continuous (fun Q : C(unitInterval, Space d) => cubicalRadius (Q 1 - x₀)) :=
      (t18o3_continuous_cr x₀).comp (continuous_eval_const 1)
    have hc : IsClosed {Q : C(unitInterval, Space d) |
        (cubicalRadius (Q 0 - x₀) = ρ ∧ cubicalRadius (Q 1 - x₀) = 2 * ρ) ∨
          (cubicalRadius (Q 1 - x₀) = ρ ∧ cubicalRadius (Q 0 - x₀) = 2 * ρ)} :=
      ((isClosed_eq hc0 continuous_const).inter (isClosed_eq hc1 continuous_const)).union
        ((isClosed_eq hc1 continuous_const).inter (isClosed_eq hc0 continuous_const))
    exact hP hc.measurableSet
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
  have h3 : MeasurableSet {z | Appendix.MetricSpeedBound
      (fun x y => (D' z).toExtMetric (x, y)) (IccExtend zero_le_one (P z)) (L z) 0 1} :=
    Appendix.measurableSet_metricSpeedBound (fun (z : Z) (x y : Space d) => (D' z).toExtMetric (x, y))
      (fun z => IccExtend zero_le_one (P z)) L zero_le_one hDt hDm
      (fun z => (P z).continuous.Icc_extend')
      (fun t => (continuous_eval_const _).measurable.comp hP) hL
  exact h1.inter (h2.inter h3)

end Borel

section UMeas

variable {d : ℕ} {S : Type*} [MeasurableSpace S] [StandardBorelSpace S]

/-- The parameter space of one arm: a code and a speed bound. -/
abbrev O1AnnMeasW (d : ℕ) : Type := C(unitInterval, Space d) × ℝ≥0

/-- **Universal measurability of one annulus success event** for a Borel family of lower semicontinuous metrics
with continuous coordinate maps and a measurable unit, at any centre, radius and countable anchor set. -/
theorem o1annmeas_umeas (Em : S → LSCMetric (Space d)) (hEm : Measurable Em)
    (hval : ∀ s, Continuous (Em s).toExtMetric.val) (sf : S → ℝ) (hsf : Measurable sf)
    (x₀ : Space d) (ρ : ℝ) {Anc : Set (Space d)} (hAnc : Anc.Countable) (a C₀ H : ℝ) :
    LQGMetric.UMeasurableSet {s | O1AnnSucc (Em s).toExtMetric x₀ ρ Anc (sf s) a C₀ H} := by
  have hlsc : ∀ s, LowerSemicontinuous (fun q : Space d × Space d => (Em s).toExtMetric q) := fun s =>
    S17.lowerSemicontinuous_lscMetric_eval.comp (continuous_const.prodMk continuous_id)
  -- the arm relation on `S × (code, speed)`
  have harm : MeasurableSet {r : S × O1AnnMeasW d | O1AnnMeasArm (Em r.1).toExtMetric x₀ ρ r.2.1 r.2.2} :=
    o1annmeas_measurableSet_arm (fun r : S × O1AnnMeasW d => Em r.1) (hEm.comp measurable_fst) x₀ ρ
      (fun r => r.2.1) measurable_snd.fst (fun r => r.2.2) measurable_snd.snd
  have hL : Measurable (fun r : S × O1AnnMeasW d => ((r.2.2 : ℝ≥0) : ℝ≥0∞)) :=
    measurable_coe_nnreal_ennreal.comp measurable_snd.snd
  have hsf1 : Measurable (fun r : S × O1AnnMeasW d => sf r.1) := hsf.comp measurable_fst
  -- (1) the crossing test
  have h1 : LQGMetric.UMeasurableSet {s | ∀ (P : C(unitInterval, Space d)) (L : ℝ≥0),
      O1AnnMeasArm (Em s).toExtMetric x₀ ρ P L → ENNReal.ofReal (a * sf s) ≤ L} := by
    have hT : MeasurableSet {r : S × O1AnnMeasW d |
        O1AnnMeasArm (Em r.1).toExtMetric x₀ ρ r.2.1 r.2.2 → ENNReal.ofReal (a * sf r.1) ≤ r.2.2} := by
      have hle : MeasurableSet {r : S × O1AnnMeasW d | ENNReal.ofReal (a * sf r.1) ≤ r.2.2} :=
        measurableSet_le (ENNReal.measurable_ofReal.comp (measurable_const.mul hsf1)) hL
      have e : {r : S × O1AnnMeasW d |
          O1AnnMeasArm (Em r.1).toExtMetric x₀ ρ r.2.1 r.2.2 → ENNReal.ofReal (a * sf r.1) ≤ r.2.2} =
          {r : S × O1AnnMeasW d | O1AnnMeasArm (Em r.1).toExtMetric x₀ ρ r.2.1 r.2.2}ᶜ ∪
            {r : S × O1AnnMeasW d | ENNReal.ofReal (a * sf r.1) ≤ r.2.2} := by
        ext r
        simp only [mem_ofPred_eq, mem_union, mem_compl_iff]
        tauto
      rw [e]
      exact harm.compl.union hle
    have e : {s | ∀ (P : C(unitInterval, Space d)) (L : ℝ≥0),
        O1AnnMeasArm (Em s).toExtMetric x₀ ρ P L → ENNReal.ofReal (a * sf s) ≤ L} =
        {s | ∀ w : O1AnnMeasW d, (s, w) ∈ {r : S × O1AnnMeasW d |
          O1AnnMeasArm (Em r.1).toExtMetric x₀ ρ r.2.1 r.2.2 → ENNReal.ofReal (a * sf r.1) ≤ r.2.2}} := by
      ext s
      simp only [mem_ofPred_eq, Prod.forall]
    rw [e]
    exact LQGMetric.UMeasurableSet.setOf_forall hT
  -- (2) the anchored core
  have h2 : LQGMetric.UMeasurableSet {s | ∀ q ∈ Anc, ∀ q' ∈ Anc, ∃ n : ℕ,
      o17locCSI (Em s).toExtMetric (o1measExh (o1Work x₀ ρ) n) q q' ≤ ENNReal.ofReal (H * sf s)} := by
    refine LQGMetric.UMeasurableSet.of_measurableSet ?_
    have hn : ∀ (q q' : Space d) (n : ℕ), MeasurableSet {s : S |
        o17locCSI (Em s).toExtMetric (o1measExh (o1Work x₀ ρ) n) q q' ≤ ENNReal.ofReal (H * sf s)} := by
      intro q q' n
      have hc : Measurable (fun s : S => ((s, (q, q')) : S × (Space d × Space d))) :=
        measurable_id.prodMk measurable_const
      have h := (o1meas_csi_measurable Em hEm (o1meas_isCompact_exh (o1Work x₀ ρ) n)).comp hc
      have hm : Measurable (fun s : S =>
          o17locCSI (Em s).toExtMetric (o1measExh (o1Work x₀ ρ) n) q q') := h
      exact measurableSet_le hm (ENNReal.measurable_ofReal.comp (measurable_const.mul hsf))
    have e : {s | ∀ q ∈ Anc, ∀ q' ∈ Anc, ∃ n : ℕ,
        o17locCSI (Em s).toExtMetric (o1measExh (o1Work x₀ ρ) n) q q' ≤ ENNReal.ofReal (H * sf s)} =
        ⋂ q ∈ Anc, ⋂ q' ∈ Anc, ⋃ n : ℕ, {s : S |
          o17locCSI (Em s).toExtMetric (o1measExh (o1Work x₀ ρ) n) q q' ≤ ENNReal.ofReal (H * sf s)} := by
      ext s
      simp only [mem_ofPred_eq, mem_iInter, mem_iUnion]
    rw [e]
    exact MeasurableSet.biInter hAnc fun q _ => MeasurableSet.biInter hAnc fun q' _ =>
      MeasurableSet.iUnion fun n => hn q q' n
  -- (3) the connector
  have h3 : LQGMetric.UMeasurableSet {s | ∀ (P : C(unitInterval, Space d)) (L : ℝ≥0),
      O1AnnMeasArm (Em s).toExtMetric x₀ ρ P L → ∀ q ∈ Anc, ∃ n : ℕ,
        o17locConn (Em s).toExtMetric (o1measExh (o1Work x₀ ρ) n) P
            (ContinuousMap.const unitInterval q) ≤
          ENNReal.ofReal C₀ * L + ENNReal.ofReal (H * sf s)} := by
    have hcn : ∀ (q : Space d) (n : ℕ), MeasurableSet {r : S × O1AnnMeasW d |
        o17locConn (Em r.1).toExtMetric (o1measExh (o1Work x₀ ρ) n) r.2.1
            (ContinuousMap.const unitInterval q) ≤
          ENNReal.ofReal C₀ * r.2.2 + ENNReal.ofReal (H * sf r.1)} := by
      intro q n
      have hm : Measurable (fun r : S × O1AnnMeasW d =>
          o17locConn (Em r.1).toExtMetric (o1measExh (o1Work x₀ ρ) n) r.2.1
            (ContinuousMap.const unitInterval q)) := by
        have hc : Measurable (fun r : S × O1AnnMeasW d =>
            ((Em r.1, (r.2.1, ContinuousMap.const unitInterval q)) :
              LSCMetric (Space d) × (C(unitInterval, Space d) × C(unitInterval, Space d)))) :=
          (hEm.comp measurable_fst).prodMk (measurable_snd.fst.prodMk measurable_const)
        have h := (o17loc_conn_measurable (o1meas_isCompact_exh (o1Work x₀ ρ) n)).comp hc
        exact h
      have hb : Measurable (fun r : S × O1AnnMeasW d =>
          ENNReal.ofReal C₀ * ((r.2.2 : ℝ≥0) : ℝ≥0∞) + ENNReal.ofReal (H * sf r.1)) :=
        (measurable_const.mul hL).add (ENNReal.measurable_ofReal.comp (measurable_const.mul hsf1))
      exact measurableSet_le hm hb
    have hT : MeasurableSet {r : S × O1AnnMeasW d |
        O1AnnMeasArm (Em r.1).toExtMetric x₀ ρ r.2.1 r.2.2 → ∀ q ∈ Anc, ∃ n : ℕ,
          o17locConn (Em r.1).toExtMetric (o1measExh (o1Work x₀ ρ) n) r.2.1
              (ContinuousMap.const unitInterval q) ≤
            ENNReal.ofReal C₀ * r.2.2 + ENNReal.ofReal (H * sf r.1)} := by
      have e : {r : S × O1AnnMeasW d |
          O1AnnMeasArm (Em r.1).toExtMetric x₀ ρ r.2.1 r.2.2 → ∀ q ∈ Anc, ∃ n : ℕ,
            o17locConn (Em r.1).toExtMetric (o1measExh (o1Work x₀ ρ) n) r.2.1
                (ContinuousMap.const unitInterval q) ≤
              ENNReal.ofReal C₀ * r.2.2 + ENNReal.ofReal (H * sf r.1)} =
          {r : S × O1AnnMeasW d | O1AnnMeasArm (Em r.1).toExtMetric x₀ ρ r.2.1 r.2.2}ᶜ ∪
            ⋂ q ∈ Anc, ⋃ n : ℕ, {r : S × O1AnnMeasW d |
              o17locConn (Em r.1).toExtMetric (o1measExh (o1Work x₀ ρ) n) r.2.1
                  (ContinuousMap.const unitInterval q) ≤
                ENNReal.ofReal C₀ * r.2.2 + ENNReal.ofReal (H * sf r.1)} := by
        ext r
        simp only [mem_ofPred_eq, mem_union, mem_compl_iff, mem_iInter, mem_iUnion]
        tauto
      rw [e]
      exact harm.compl.union (MeasurableSet.biInter hAnc fun q _ =>
        MeasurableSet.iUnion fun n => hcn q n)
    have e : {s | ∀ (P : C(unitInterval, Space d)) (L : ℝ≥0),
        O1AnnMeasArm (Em s).toExtMetric x₀ ρ P L → ∀ q ∈ Anc, ∃ n : ℕ,
          o17locConn (Em s).toExtMetric (o1measExh (o1Work x₀ ρ) n) P
              (ContinuousMap.const unitInterval q) ≤
            ENNReal.ofReal C₀ * L + ENNReal.ofReal (H * sf s)} =
        {s | ∀ w : O1AnnMeasW d, (s, w) ∈ {r : S × O1AnnMeasW d |
          O1AnnMeasArm (Em r.1).toExtMetric x₀ ρ r.2.1 r.2.2 → ∀ q ∈ Anc, ∃ n : ℕ,
            o17locConn (Em r.1).toExtMetric (o1measExh (o1Work x₀ ρ) n) r.2.1
                (ContinuousMap.const unitInterval q) ≤
              ENNReal.ofReal C₀ * r.2.2 + ENNReal.ofReal (H * sf r.1)}} := by
      ext s
      simp only [mem_ofPred_eq, Prod.forall]
    rw [e]
    exact LQGMetric.UMeasurableSet.setOf_forall hT
  have e : {s | O1AnnSucc (Em s).toExtMetric x₀ ρ Anc (sf s) a C₀ H} =
      {s | ∀ (P : C(unitInterval, Space d)) (L : ℝ≥0),
        O1AnnMeasArm (Em s).toExtMetric x₀ ρ P L → ENNReal.ofReal (a * sf s) ≤ L} ∩
      ({s | ∀ q ∈ Anc, ∀ q' ∈ Anc, ∃ n : ℕ,
        o17locCSI (Em s).toExtMetric (o1measExh (o1Work x₀ ρ) n) q q' ≤ ENNReal.ofReal (H * sf s)} ∩
      {s | ∀ (P : C(unitInterval, Space d)) (L : ℝ≥0),
        O1AnnMeasArm (Em s).toExtMetric x₀ ρ P L → ∀ q ∈ Anc, ∃ n : ℕ,
          o17locConn (Em s).toExtMetric (o1measExh (o1Work x₀ ρ) n) P
              (ContinuousMap.const unitInterval q) ≤
            ENNReal.ofReal C₀ * L + ENNReal.ofReal (H * sf s)}) := by
    ext s
    simp only [mem_ofPred_eq, mem_inter_iff]
    exact o1annmeas_succ_iff _ (hlsc s) (hval s) x₀ ρ Anc (sf s) a C₀ H
  rw [e]
  exact h1.inter (h2.inter h3)

end UMeas

/-! ## The rule: null-measurability for the field law -/

/-- The raw unit is measurable in the field. -/
theorem o1annmeas_rawUnit_measurable (p : Parameters) (c : ℝ → ℝ) (ρ : ℝ) (x₀ : Space p.d) :
    Measurable (i11RawUnit p c ρ x₀) :=
  measurable_const.mul (Real.measurable_exp.comp (measurable_const.mul (measurable_sphereAvg_left ρ x₀)))

/-- **O1-AnnMeas, general form**: for a `PreStrong` rule whose balls are almost surely bounded, one annulus
success event (at its own raw unit, any centre and radius, countably many anchors) is null-measurable. -/
theorem o1annmeas_nullMeasurable_countable (p : Parameters) {E : Rule p} (hEpre : PreStrong p E)
    (hEB : ∀ᵐ h ∂i11Law p, MetricBallsBoundedInput (E h).toExtMetric) (c : ℝ → ℝ) (a C₀ H : ℝ)
    (x₀ : Space p.d) (ρ : ℝ) {Anc : Set (Space p.d)} (hAnc : Anc.Countable) :
    NullMeasurableSet
      {h | O1AnnSucc (i11Metric E h) x₀ ρ Anc (i11RawUnit p c ρ x₀ h) a C₀ H} (i11Law p) := by
  set G₀ : Set (Distribution p.d) :=
    (toMeasurable (i11Law p) {h | ¬ MetricBallsBoundedInput (E h).toExtMetric})ᶜ with hG₀def
  have hG₀m : MeasurableSet G₀ := (measurableSet_toMeasurable _ _).compl
  have hG₀G : ∀ h ∈ G₀, MetricBallsBoundedInput (E h).toExtMetric := fun h hh => by
    by_contra hn
    exact hh (subset_toMeasurable _ _ hn)
  have hG₀ae : ∀ᵐ h ∂i11Law p, h ∈ G₀ := by
    have h0 : i11Law p (toMeasurable (i11Law p)
        {h | ¬ MetricBallsBoundedInput (E h).toExtMetric}) = 0 := by
      rw [measure_toMeasurable]
      exact ae_iff.1 hEB
    rw [ae_iff]
    simpa [hG₀def] using h0
  obtain ⟨h₀, hh₀⟩ := hG₀ae.exists
  classical
  let E' : Distribution p.d → LSCMetric (Space p.d) := fun h => if h ∈ G₀ then E h else E h₀
  have hE'm : Measurable E' :=
    Measurable.ite hG₀m (s18_measurable_rule hEpre.borel) measurable_const
  have hv : ∀ h, Continuous (E' h).toExtMetric.val := by
    intro h
    by_cases hh : h ∈ G₀
    · have e : E' h = E h := by simp [E', hh]
      rw [e]; exact t18wl_continuous_val_of_mbb (E h) (hG₀G h hh)
    · have e : E' h = E h₀ := by simp [E', hh]
      rw [e]; exact t18wl_continuous_val_of_mbb (E h₀) (hG₀G h₀ hh₀)
  have hU := o1annmeas_umeas E' hE'm hv (i11RawUnit p c ρ x₀) (o1annmeas_rawUnit_measurable p c ρ x₀)
    x₀ ρ hAnc a C₀ H
  refine (hU.nullMeasurableSet (i11Law p)).congr (Filter.eventuallyEqSet_iff.2 ?_)
  filter_upwards [hG₀ae] with h hh
  have e : E' h = E h := by simp [E', hh]
  show O1AnnSucc (E' h).toExtMetric x₀ ρ Anc (i11RawUnit p c ρ x₀ h) a C₀ H ↔
    O1AnnSucc (E h).toExtMetric x₀ ρ Anc (i11RawUnit p c ρ x₀ h) a C₀ H
  rw [e]

/-- **O1-AnnMeas, the input's form with bounded balls**: `O1AnnSuccNullMeasInput` for a `PreStrong` rule whose
balls are almost surely bounded (no condition on `c` or on the constants). -/
theorem o1annmeas_nullMeasurable (p : Parameters) {E : Rule p} (hEpre : PreStrong p E)
    (hEB : ∀ᵐ h ∂i11Law p, MetricBallsBoundedInput (E h).toExtMetric) (c : ℝ → ℝ) (a C₀ H : ℝ) :
    O1AnnSuccNullMeasInput p E c a C₀ H :=
  fun x₀ ρ _ _ hAnc => o1annmeas_nullMeasurable_countable p hEpre hEB c a C₀ H x₀ ρ hAnc.countable

/-- **O1-AnnMeas, PROVED**: for a canonical `PreStrong` rule (`0 < Q`), one annulus success event at its own raw
unit with finitely many anchors is null-measurable for the field law — O1-Place's named input
`O1AnnSuccNullMeasInput p E c a C₀ H`, for every profile `c` and all constants. -/
theorem o1annmeas_holds (p : Parameters) (hQ : 0 < Q p) {E : Rule p} (hE : Canonical p E)
    (hEpre : PreStrong p E) (c : ℝ → ℝ) (a C₀ H : ℝ) : O1AnnSuccNullMeasInput p E c a C₀ H :=
  o1annmeas_nullMeasurable p hEpre (o17loc_canonical_mbb p hQ hE) c a C₀ H

/-- **The consumer, unconditional**: O1-Place's placement input of the coupling (`o1cfg_placementInput`) with its
named input discharged. -/
theorem o1annmeas_placementInput (p : Parameters) (hQ : 0 < Q p) {D E : Rule p} (hD : Canonical p D)
    (hDpre : PreStrong p D) (hE : Canonical p E) (hEpre : PreStrong p E) {c : ℝ → ℝ}
    (hc : I11RescalingProfile p E c) (ann : ℕ → Space p.d × ℝ) (hann : ∀ i, 0 < (ann i).2)
    (E0 : Finset (Space p.d)) (a C₀ H : ℝ) (R : Set ℝ) (hR : ∀ r ∈ R, 0 < r) :
    O1LimPlacementInput p (o1cfgAt p D E c ann E0 a C₀ H) R :=
  o1cfg_placementInput p hQ hD hDpre hE hEpre hc ann hann E0 a C₀ H R hR
    (o1annmeas_holds p hQ hE hEpre c a C₀ H)

end PositiveQMetric

end

#print axioms PositiveQMetric.o1annmeas_measurableSet_arm
#print axioms PositiveQMetric.o1annmeas_umeas
#print axioms PositiveQMetric.o1annmeas_rawUnit_measurable
#print axioms PositiveQMetric.o1annmeas_nullMeasurable_countable
#print axioms PositiveQMetric.o1annmeas_nullMeasurable
#print axioms PositiveQMetric.o1annmeas_holds
#print axioms PositiveQMetric.o1annmeas_placementInput
