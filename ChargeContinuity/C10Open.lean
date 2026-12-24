import ChargeContinuity.SkelCDef
import ChargeContinuity.CanHiChaosOpen
import StrongConfluence.LemCode

/-!
# `StC10`, the deterministic half

* `prod_open_le`: for vague limits `μ_m → μ`, `ν_n → ν` and a bounded open set `O` of pairs, `(μ ⊗ ν)(O) ≤ liminf_m liminf_n (μ_m ⊗ ν_n)(O)`. The two depths are independent, so vague convergence of the products is not needed.
* `gd F a M q`: the infimum of `D(x,y;F)` over `x ∈ B̄(z,a)`, `y ∈ B̄(z',a)`, `q = (z,z')`; jointly lsc in the metric and in `q` (`lsc_gd`), so its superlevel sets are open in `q` and Borel in `(M,q)`; `ev_lt_gd`: as `a ↓ 0` they exhaust `{D(z,z';F) > c}`.
* `le_punD`: a weight which is changed in the two holes only does not matter for the punctured distance.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory TopologicalSpace Set Filter Topology
open PositiveQMetric StrongConfluence
open NonposCharge (intDist weylMet arcIntegral)
open scoped ENNReal

namespace ChargeContinuity.C10

variable {d : ℕ}

/-! ### Open sets of pairs -/

theorem lsc_slice (ν : Measure (Space d)) [IsLocallyFiniteMeasure ν] {O : Set (Space d × Space d)} (hO : IsOpen O) : LowerSemicontinuous fun x => ν (Prod.mk x ⁻¹' O) := by
  intro x t ht
  have h1 : IsOpen (Prod.mk x ⁻¹' O) := hO.preimage (by fun_prop)
  change t < ν (Prod.mk x ⁻¹' O) at ht
  rw [h1.measure_eq_iSup_isCompact] at ht
  simp only [lt_iSup_iff] at ht
  obtain ⟨C, hC, hCc, hlt⟩ := ht
  have h2 : ∀ᶠ x' in 𝓝 x, ∀ y ∈ C, (x', y) ∈ O := hCc.eventually_forall_of_forall_eventually fun y hy => hO.mem_nhds (hC hy)
  filter_upwards [h2] with x' h3
  exact hlt.trans_le (measure_mono fun y hy => h3 y hy)

/-- **Open sets under two vague limits.** -/
theorem prod_open_le {μs νs : ℕ → Measure (Space d)} (h1 : ∀ n, IsLocallyFiniteMeasure (μs n)) (h2 : ∀ n, IsLocallyFiniteMeasure (νs n)) {μ ν : Measure (Space d)}
    (hμ : LBMHigherDim.IsVagueLimitSeq μs μ) (hν : LBMHigherDim.IsVagueLimitSeq νs ν) {O : Set (Space d × Space d)} (hO : IsOpen O) (hb : Bornology.IsBounded O) :
    (μ.prod ν) O ≤ liminf (fun m => liminf (fun n => ((μs m).prod (νs n)) O) atTop) atTop := by
  have := hμ.1
  have := hν.1
  have hb1 : Bornology.IsBounded (Prod.fst '' O) := hb.image_fst
  have hb2 : Bornology.IsBounded (Prod.snd '' O) := hb.image_snd
  set φ : Space d → ℝ≥0∞ := fun x => ν (Prod.mk x ⁻¹' O) with hφ
  have hs : ∀ x, Prod.mk x ⁻¹' O ⊆ Prod.snd '' O := fun x y hy => ⟨(x, y), hy, rfl⟩
  have hfin : ∀ x, φ x ≠ ∞ := fun x => ((measure_mono (hs x)).trans_lt hb2.measure_lt_top).ne
  have hl : LowerSemicontinuous φ := lsc_slice ν hO
  have hm : Measurable fun x => (φ x).toReal := hl.measurable.ennreal_toReal
  have hlay : ∀ κ : Measure (Space d), ∫⁻ x, φ x ∂κ = ∫⁻ t in Ioi (0 : ℝ), κ {x | t < (φ x).toReal} := fun κ => by
    rw [← lintegral_eq_lintegral_meas_lt κ (ae_of_all _ fun x => ENNReal.toReal_nonneg) hm.aemeasurable]
    exact lintegral_congr fun x => (ENNReal.ofReal_toReal (hfin x)).symm
  have hopen : ∀ t : ℝ, 0 < t → IsOpen {x | t < (φ x).toReal} ∧ Bornology.IsBounded {x | t < (φ x).toReal} := fun t ht => by
    have e : {x | t < (φ x).toReal} = φ ⁻¹' Ioi (ENNReal.ofReal t) := Set.ext fun x => (ENNReal.ofReal_lt_iff_lt_toReal ht.le (hfin x)).symm
    refine ⟨by rw [e]; exact hl.isOpen_preimage _, hb1.subset fun x hx => ?_⟩
    rw [e] at hx
    obtain ⟨y, hy⟩ := nonempty_of_measure_ne_zero (μ := ν) ((bot_le.trans_lt (show ENNReal.ofReal t < ν (Prod.mk x ⁻¹' O) from hx)).ne')
    exact ⟨(x, y), hy, rfl⟩
  calc (μ.prod ν) O = ∫⁻ x, φ x ∂μ := Measure.prod_apply hO.measurableSet
    _ ≤ ∫⁻ t in Ioi (0 : ℝ), liminf (fun m => μs m {x | t < (φ x).toReal}) atTop := by
        rw [hlay μ]
        exact setLIntegral_mono' measurableSet_Ioi fun t ht => CanHi.vague_open_le h1 hμ (hopen t ht).1 (hopen t ht).2
    _ ≤ liminf (fun m => ∫⁻ x, φ x ∂(μs m)) atTop := by
        simp only [hlay]
        exact lintegral_liminf_le fun n => Antitone.measurable fun s t hst => measure_mono fun x hx => lt_of_le_of_lt hst hx
    _ ≤ _ := by
        refine liminf_le_liminf (Eventually.of_forall fun m => ?_)
        have h3 : ∀ n, ((μs m).prod (νs n)) O = ∫⁻ x, νs n (Prod.mk x ⁻¹' O) ∂(μs m) := fun n => by have := h2 n; exact Measure.prod_apply hO.measurableSet
        simp only [h3]
        refine le_trans (lintegral_mono fun x => ?_) (lintegral_liminf_le fun n => by have := h2 n; exact measurable_measure_prodMk_left hO.measurableSet)
        exact CanHi.vague_open_le h2 hν (hO.preimage (by fun_prop)) (hb2.subset (hs x))

/-! ### The distance of two small balls -/

/-- the shifts of the two centres -/
abbrev Sq (d : ℕ) (a : ℝ) : Type := (Metric.closedBall (0 : Space d) a ×ˢ Metric.closedBall (0 : Space d) a : Set (Space d × Space d))

instance (a : ℝ) : CompactSpace (Sq d a) := isCompact_iff_compactSpace.1 ((isCompact_closedBall _ _).prod (isCompact_closedBall _ _))

/-- `inf D(x,y;F)` over `x ∈ B̄(q.1,a)`, `y ∈ B̄(q.2,a)` -/
def gd (F : Set (Space d)) (a : ℝ) (M : LSCMetric (Space d)) (q : Space d × Space d) : ℝ≥0∞ := ⨅ e : Sq d a, intDist M.toExtMetric F (q.1 + e.1.1) (q.2 + e.1.2)

variable {F : Set (Space d)}

theorem lsc_gd (hF : IsCompact F) (a : ℝ) : LowerSemicontinuous fun p : LSCMetric (Space d) × (Space d × Space d) => gd F a p.1 p.2 := by
  refine Appendix.lowerSemicontinuous_iInf_compact_parameter (S := LSCMetric (Space d) × (Space d × Space d)) (T := Sq d a)
    (f := fun p => intDist p.1.1.toExtMetric F (p.1.2.1 + p.2.1.1) (p.1.2.2 + p.2.1.2)) ?_
  exact (NonposCharge.Proofs.lsc_internal_joint hF).comp
    (g := fun p : (LSCMetric (Space d) × (Space d × Space d)) × Sq d a => (p.1.1, (p.1.2.1 + p.2.1.1, p.1.2.2 + p.2.1.2))) (by fun_prop)

theorem measurable_gd (hF : IsCompact F) (a : ℝ) : Measurable fun p : LSCMetric (Space d) × (Space d × Space d) => gd F a p.1 p.2 := by
  have := Nrm.secondCountable_metrics (d := d)
  exact (lsc_gd hF a).measurable

/-- `(M,q) ↦ D(q;F)` is Borel -/
theorem measurable_intDist (hF : IsCompact F) : Measurable fun p : LSCMetric (Space d) × (Space d × Space d) => intDist p.1.toExtMetric F p.2.1 p.2.2 := by
  have := Nrm.secondCountable_metrics (d := d)
  exact (NonposCharge.Proofs.lsc_internal_joint hF).measurable

theorem isOpen_lt_gd (hF : IsCompact F) (a : ℝ) (M : LSCMetric (Space d)) (c : ℝ≥0∞) : IsOpen {q | c < gd F a M q} :=
  ((lsc_gd hF a).comp (g := fun q : Space d × Space d => (M, q)) (by fun_prop)).isOpen_preimage c

theorem gd_le (M : LSCMetric (Space d)) {a : ℝ} {z z' x y : Space d} (hx : x ∈ Metric.closedBall z a) (hy : y ∈ Metric.closedBall z' a) : gd F a M (z, z') ≤ intDist M.toExtMetric F x y := by
  refine (iInf_le _ ⟨(x - z, y - z'), ?_, ?_⟩).trans (by simp)
  · simpa [dist_eq_norm] using hx
  · simpa [dist_eq_norm] using hy

/-- **the superlevel sets exhaust** -/
theorem ev_lt_gd (hF : IsCompact F) (M : LSCMetric (Space d)) {a : ℕ → ℝ} (ha : Tendsto a atTop (𝓝 0)) {c : ℝ≥0∞} {cs : ℕ → ℝ≥0∞} (hcs : Tendsto cs atTop (𝓝 c)) {q : Space d × Space d}
    (hq : c < intDist M.toExtMetric F q.1 q.2) : ∀ᶠ j in atTop, cs j < gd F (a j) M q := by
  obtain ⟨e, h1, h2⟩ := exists_between hq
  have hl : LowerSemicontinuous fun p : Space d × Space d => intDist M.toExtMetric F p.1 p.2 := (NonposCharge.Proofs.lsc_internal_joint hF).comp (g := fun p : Space d × Space d => (M, p)) (by fun_prop)
  obtain ⟨ε, hε, hb⟩ := Metric.eventually_nhds_iff_ball.1 (hl q e h2)
  filter_upwards [hcs.eventually_lt_const h1, ha.eventually_lt_const hε] with j h3 h4
  refine h3.trans_le (le_iInf fun p => (hb (q.1 + p.1.1, q.2 + p.1.2) ?_).le)
  have h5 := mem_closedBall_zero_iff.1 p.2.1
  have h6 := mem_closedBall_zero_iff.1 p.2.2
  rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
  exact ⟨by simpa [dist_eq_norm] using h5.trans_lt h4, by simpa [dist_eq_norm] using h6.trans_lt h4⟩

/-! ### The punctured distance -/

/-- **The weight near the two points does not matter.** `M' = e^f M`, `e^f = w` off the two holes; if `M'` has distance `> c` between the two small balls in `F`, then the punctured `w`-weighted distance of `M` is `≥ c`. -/
theorem le_punD {M M' : LSCMetric (Space d)} (hM : Tkt.Reg M.toExtMetric) {f : Space d → ℝ} (hf : Continuous f) (hM' : ∀ x y, M' (x, y) = NonposCharge.weyl M.toExtMetric (fun x => Real.exp (f x)) (x, y))
    {w : Space d → ℝ} {a : ℝ} {z z' : Space d} (hw : ∀ x ∉ Metric.ball z (a / 2) ∪ Metric.ball z' (a / 2), Real.exp (f x) = w x) {c : ℝ≥0∞} (h : c < gd F a M' (z, z')) :
    c ≤ Skel.Sec3.punD M.toExtMetric w F z z' a := by
  have hc : Continuous fun x => Real.exp (f x) := Real.continuous_exp.comp hf
  have e : M'.toExtMetric = weylMet M.toExtMetric fun x => Real.exp (f x) := by
    refine ExtMetric.ext fun p => ?_
    rw [Tkt.weylMet_val hM hc (fun _ => Real.exp_pos _)]
    exact hM' p.1 p.2
  refine le_iInf₂ fun x hx => le_iInf₂ fun y hy => le_iInf₂ fun P u => le_iInf₂ fun v hP => le_iInf₂ fun hm h0 => le_iInf fun h1 => ?_
  rw [Skel.wlen, dite_eq_left hP, ← NonposCharge.Proofs.Cnt.arcIntegral_congr (w := fun x => Real.exp (f x)) hP.curve hP.finite fun t ht => hw _ (hm ht).2, ← Tkt.len_weylMet hM hc (fun _ => Real.exp_pos _) hP.curve hP.finite, ← e]
  have hP' : M'.toExtMetric.IsCurve P u v := by rw [e]; exact ((Tkt.weylMet_curve hM hc fun _ => Real.exp_pos _).2 ⟨hP.curve, hP.finite⟩).1
  have h2 := Tkt.intDist_le_len' hP' (fun t ht => (hm ht).1) le_rfl hP.curve.1 le_rfl
  rw [h0, h1] at h2
  exact (h.le.trans (gd_le M' hx hy)).trans h2

end ChargeContinuity.C10
