import ChargeContinuity.A5Skel
import ChargeContinuity.A6Defs
import ChargeContinuity.SkelRDef

/-!
# `StA5`, part 10: the penalized distance is Borel in the metric and the two points; the events of `StR5`

* `exists_borel_wdist`: `(M, x, y) ↦ wdist M w U x y` agrees on all locally regular `M` with ONE Borel function (`U` open, `w > 0` continuous on `U` only);
* `nullMeasurableSet_gTest`: the event `𝓖(c')` (`Skel.GTest`) for a class of points `{x | (η, x) ∈ R}`, `R` measurable;
* `nullMeasurableSet_active`: the event `Skel.Active` for a random path.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology TopologicalSpace PositiveQMetric NonposCharge StrongConfluence.Tkt
open ChargeContinuity.Skel
open scoped ENNReal unitInterval

namespace ChargeContinuity.A5

variable {d : ℕ} {w : Space d → ℝ} {U : Set (Space d)}

theorem wdist_eq_iInf_exh (hU : IsOpen U) {D : ExtMetric (Space d)} (hD : Reg D) (x y : Space d) : wdist D w U x y = ⨅ n, wdist D w (exh hU n) x y := by
  refine le_antisymm (le_iInf fun n => A6.wdist_anti (exh_subset hU n) x y) ?_
  refine le_iInf₂ fun P u => le_iInf₂ fun v hP => le_iInf₂ fun hm h0 => le_iInf fun h1 => ?_
  obtain ⟨n, hn⟩ := exists_subset_exh hU (isCompact_Icc.image_of_continuousOn (Proofs.isCurve_continuousOn hD hP.curve)) hm.image_subset
  rw [← h0, ← h1]
  exact iInf_le_of_le n (A6.wdist_le hP fun t ht => hn (mem_image_of_mem P ht))

theorem exists_borel_wdist (hU : IsOpen U) (hw : ContinuousOn w U) (hpos : ∀ x ∈ U, 0 < w x) :
    ∃ g : LSCMetric (Space d) × (Space d × Space d) → ℝ≥0∞, Measurable g ∧ ∀ r, Reg r.1.toExtMetric → g r = wdist r.1.toExtMetric w U r.2.1 r.2.2 := by
  classical
  have h := fun n => A6.exists_ext (isCompact_exh hU n).isClosed (hw.mono (exh_subset hU n)) fun x hx => hpos x (exh_subset hU n hx)
  choose w' hw' hpos' heq using h
  let φ : ℕ → C(Space d, ℝ) := fun n => ⟨fun x => Real.log (w' n x), (hw' n).log fun x => (hpos' n x).ne'⟩
  have hφ : ∀ n, (fun x => Real.exp (φ n x)) = w' n := fun n => funext fun x => Real.exp_log (hpos' n x)
  refine ⟨fun r => ⨅ n, if r.2.1 ∈ exh hU n ∧ r.2.2 ∈ exh hU n then StrongConfluence.Lem.wd (exh hU n) r.1 (φ n) r.2 else ∞, .iInf fun n => ?_, fun r hD => ?_⟩
  · have hc := (isCompact_exh hU n).isClosed.measurableSet
    refine Measurable.ite ((hc.preimage (by fun_prop : Measurable fun r : LSCMetric (Space d) × (Space d × Space d) => r.2.1)).inter (hc.preimage (by fun_prop : Measurable fun r : LSCMetric (Space d) × (Space d × Space d) => r.2.2))) ?_ measurable_const
    have h1 : Measurable fun r : LSCMetric (Space d) × (Space d × Space d) => ((r.1, φ n), r.2) := (measurable_fst.prodMk measurable_const).prodMk measurable_snd
    have h2 := (StrongConfluence.Lem.measurable_wd (isCompact_exh hU n)).comp h1
    exact h2
  · rw [wdist_eq_iInf_exh hU hD]
    refine iInf_congr fun n => ?_
    rw [A6.wdist_eq_intDist hD (hw' n) (hpos' n) (heq n)]
    split_ifs with h1
    · rw [← hφ n]; exact StrongConfluence.Lem.wd_eq hD (φ n) h1.1 h1.2
    · by_contra h2
      exact h1 (mem_of_intDist_lt_top (lt_top_iff_ne_top.2 (Ne.symm h2)))

section R5
variable {Ω S : Type*} [MeasurableSpace Ω] [MeasurableSpace S] {P : Measure Ω} [IsFiniteMeasure P] {D E : Ω → LSCMetric (Space d)}

/-- **The event `𝓖(c')` is null-measurable**; the class of points is `{x | (η ω, x) ∈ R}`. -/
theorem nullMeasurableSet_gTest (hDm : AEMeasurable D P) (hEm : AEMeasurable E P) (hD : ∀ᵐ ω ∂P, Reg (D ω).toExtMetric) (hE : ∀ᵐ ω ∂P, Reg (E ω).toExtMetric)
    (hw : ContinuousOn w (annA d)) (hpos : ∀ x ∈ annA d, 0 < w x) {η : Ω → S} (hη : AEMeasurable η P) {R : Set (S × Space d)} (hR : MeasurableSet R) (c ε cap : ℝ) :
    NullMeasurableSet {ω | GTest (D ω).toExtMetric (E ω).toExtMetric w {x | (η ω, x) ∈ R} c ε cap} P := by
  have hA : IsOpen (annA d) := isOpen_oband _ _ _ _
  obtain ⟨g, hg, hgw⟩ := exists_borel_wdist hA hw hpos
  let T := ((LSCMetric (Space d) × LSCMetric (Space d)) × S) × (Space d × Space d)
  have h1 : Measurable fun q : T => g (q.1.1.1, q.2) := hg.comp (by fun_prop)
  have h2 : Measurable fun q : T => g (q.1.1.2, q.2) := hg.comp (by fun_prop)
  have hB : MeasurableSet {q : T | (q.1.2, q.2.1) ∈ R ∧ (q.1.2, q.2.2) ∈ R ∧ g (q.1.1.1, q.2) ≤ ENNReal.ofReal cap ∧ ENNReal.ofReal c * g (q.1.1.1, q.2) + ENNReal.ofReal ε < g (q.1.1.2, q.2)} :=
    (hR.preimage (by fun_prop : Measurable fun q : T => (q.1.2, q.2.1))).inter ((hR.preimage (by fun_prop : Measurable fun q : T => (q.1.2, q.2.2))).inter
      ((measurableSet_le h1 measurable_const).inter (measurableSet_lt ((h1.const_mul _).add_const _) h2)))
  refine (nullMeasurableSet_exists ((hDm.prodMk hEm).prodMk hη) hB).compl.congr ?_
  filter_upwards [hD, hE] with ω h3 h4
  refine propext ?_
  change (¬ ∃ t : Space d × Space d, _) ↔ GTest _ _ _ _ _ _ _
  have e1 := fun t : Space d × Space d => hgw (D ω, t) h3
  have e2 := fun t : Space d × Space d => hgw (E ω, t) h4
  constructor
  · intro h x hx y hy hc
    by_contra h5
    refine h ⟨(x, y), hx, hy, (e1 (x, y)).trans_le hc, ?_⟩
    change ENNReal.ofReal c * g (D ω, (x, y)) + ENNReal.ofReal ε < g (E ω, (x, y))
    rw [e1, e2]; exact not_le.1 h5
  · rintro h ⟨t, hx, hy, hc, hlt⟩
    have h5 : ENNReal.ofReal c * g (D ω, t) + ENNReal.ofReal ε < g (E ω, t) := hlt
    rw [e1, e2] at h5
    exact absurd (h t.1 hx t.2 hy ((e1 t).symm.trans_le hc)) (not_le.2 h5)

/-- **"active" is null-measurable** for a random path on `[0,1]` (for instance a selected path, `exists_sel`). -/
theorem nullMeasurableSet_active (hDm : AEMeasurable D P) (hEm : AEMeasurable E P) (hE : ∀ᵐ ω ∂P, Reg (E ω).toExtMetric) {f : Ω → C(I, Space d)} (hf : AEMeasurable f P) (v β : ℝ) (z : Space d) (r : ℝ) :
    NullMeasurableSet {ω | Active (D ω).toExtMetric (E ω).toExtMetric v β z r (ext (f ω)) 0 1} P := by
  have hI : IsOpen (insR z r) := isOpen_oband _ _ _ _
  let T := ((LSCMetric (Space d) × LSCMetric (Space d)) × C(I, Space d)) × (ℝ × ℝ)
  have ha : Measurable fun q : T => q.2.1 := by fun_prop
  have hb : Measurable fun q : T => q.2.2 := by fun_prop
  have hg : Measurable fun q : T => q.1.2 := by fun_prop
  have hl : Measurable fun q : T => q.1.1.1.toExtMetric.len (ext q.1.2) q.2.1 q.2.2 := by
    have h := measurable_cLen (rdist_metric (by fun_prop : Measurable fun q : T => q.1.1.1)) hg ha hb
    convert h using 1
    funext q; exact (cLen_metric _ _ _ _).symm
  have hi : Measurable fun q : T => ⨅ n, intDist q.1.1.2.toExtMetric (exh hI n) (ext q.1.2 q.2.1) (ext q.1.2 q.2.2) :=
    measurable_iInf_exh hI (by fun_prop : Measurable fun q : T => q.1.1.2) (measurable_ext hg ha) (measurable_ext hg hb)
  have hB : MeasurableSet {q : T | 0 ≤ q.2.1 ∧ q.2.1 ≤ q.2.2 ∧ q.2.2 ≤ 1 ∧ (∀ s ∈ Icc q.2.1 q.2.2, ext q.1.2 s ∈ Metric.closedBall z r) ∧ (∀ s ∈ Icc q.2.1 q.2.2, ext q.1.2 s ∈ insR z r) ∧
      ENNReal.ofReal β ≤ q.1.1.1.toExtMetric.len (ext q.1.2) q.2.1 q.2.2 ∧ ⨅ n, intDist q.1.1.2.toExtMetric (exh hI n) (ext q.1.2 q.2.1) (ext q.1.2 q.2.2) ≤ ENNReal.ofReal (1 + 14 * v) * q.1.1.1.toExtMetric.len (ext q.1.2) q.2.1 q.2.2} :=
    (measurableSet_le measurable_const ha).inter ((measurableSet_le ha hb).inter ((measurableSet_le hb measurable_const).inter ((measurableSet_subarc_closed Metric.isClosed_closedBall hg ha hb).inter
      ((measurableSet_subarc_open hI hg ha hb).inter ((measurableSet_le measurable_const hl).inter (measurableSet_le hi (hl.const_mul _)))))))
  refine (nullMeasurableSet_exists ((hDm.prodMk hEm).prodMk hf) hB).congr ?_
  filter_upwards [hE] with ω h
  refine propext ?_
  constructor
  · rintro ⟨t, h1, h2, h3, h4, h5, h6, h7⟩
    exact ⟨t.1, t.2, h1, h2, h3, fun s hs => ⟨h4 s hs, h5 s hs⟩, h6, (iInf_exh hI h _ _).symm.trans_le h7⟩
  · rintro ⟨a, b, h1, h2, h3, h4, h5, h6⟩
    exact ⟨(a, b), h1, h2, h3, fun s hs => (h4 hs).1, fun s hs => (h4 hs).2, h5, (iInf_exh hI h _ _).trans_le h6⟩

end R5

end ChargeContinuity.A5
