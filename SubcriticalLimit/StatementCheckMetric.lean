import SubcriticalLimit.StatementCheckQ
import AllChargeCovariance.StatementCheckForms
import AllChargeCovariance.GluScale
import NonposCharge.Proofs.S15Sca
import HigherDimLQGMetric.Sec4.Lemma41Uniform

/-!
# Tests of `StatementDefs.lean`: the metrics with median one

* `exists_isMedianMetric`: for `d ≥ 3` and every `0 < ζ ≤ c` the metric `D^ζ` with `med D^ζ_h(0,e₁) = 1` exists. So the two theorems are not void, at the critical parameter too.
* `isMedianMetric_unique`: any two are almost surely equal, for all pairs of points at once.
* `strong_iff_positiveQ`: for these `ζ` the strong metrics are the strong assignments of `PositiveQMetric`.
* `map_eq_normLGFLaw`, `medianOne_iff`: the median may be computed with any normalized field on any probability space.
* `MedianOne.isMedian`: one is a median: `P[D ≤ 1] ≥ 1/2` and `P[D ≥ 1] ≥ 1/2`.
* `ae_of_type`: probability spaces in `Type` are no restriction.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory TopologicalSpace Set Filter Topology
open PositiveQMetric AllChargeCovariance LQGMetric.MetricGeometry
open HigherDimLQGMetric (IsNormalizedLGF normLGFLaw IsLGFPlusCont)
open HigherDimLFPP (e₁)
open scoped ENNReal

namespace SubcriticalLimit.ST

variable {d : ℕ}

/-! ### The field -/

theorem map_eq_normLGFLaw (hd : 2 ≤ d) {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {h : Ω → Distribution d} (hh : IsNormalizedLGF h P) : P.map h = normLGFLaw d :=
  HigherDimLQGMetric.l9b_map_eq_normLGFLaw hd hh

theorem isProbabilityMeasure_law (hd : 2 ≤ d) : IsProbabilityMeasure (normLGFLaw d) := (HigherDimLQGMetric.normLGFLaw_spec_impl d hd).1

theorem isNormalizedLGF_law (hd : 2 ≤ d) : IsNormalizedLGF id (normLGFLaw d) := (HigherDimLQGMetric.normLGFLaw_spec_impl d hd).2.1

theorem isLGFPlusCont {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {h : Ω → Distribution d} (hh : IsNormalizedLGF h P) : IsLGFPlusCont h P := by
  refine ⟨hh.1.measurable, 0, measurable_const, ?_⟩
  have h0 : (fun ω => h ω - HigherDimLQGMetric.ofCont ((0 : Ω → C(Space d, ℝ)) ω)) = h := funext fun ω => by
    change h ω - Distribution.ofFun ⊤ (0 : Space d → ℝ) volume ⊤ = h ω
    rw [Distribution.ofFun_zero, sub_zero]
  rw [h0]; exact hh.1

/-- **Probability spaces in `Type` are no restriction**, and one may work with the law on the space of distributions: a property which holds for the law holds for every normalized field on every probability space, in every universe. -/
theorem ae_of_type (hd : 2 ≤ d) {p : Distribution d → Prop} (hp : ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (h : Ω → Distribution d), IsNormalizedLGF h P → ∀ᵐ ω ∂P, p (h ω))
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (h : Ω → Distribution d) (hh : IsNormalizedLGF h P) : ∀ᵐ ω ∂P, p (h ω) := by
  have := isProbabilityMeasure_law hd
  refine ae_of_ae_map hh.1.measurable.aemeasurable ?_
  rw [map_eq_normLGFLaw hd hh]
  exact hp _ id (isNormalizedLGF_law hd)

/-! ### The median -/

theorem measurable_eval (p : Space d × Space d) : Measurable fun D : LSCMetric (Space d) => D p := by
  let : MeasurableSpace (Appendix.EpigraphFun (Space d × Space d)) := borel _
  have : BorelSpace (Appendix.EpigraphFun (Space d × Space d)) := ⟨rfl⟩
  have h1 : LowerSemicontinuous fun F : Appendix.EpigraphFun (Space d × Space d) => F p :=
    Appendix.EpigraphFun.lowerSemicontinuous_eval.comp (continuous_id.prodMk continuous_const)
  exact h1.measurable.comp LSCMetric.measurable_toEpigraph

theorem measurable_unit {D : Distribution d → LSCMetric (Space d)} (hD : Measurable D) : Measurable fun g => D g (0, e₁ d) := (measurable_eval _).comp hD

theorem medianOne_iff (hd : 2 ≤ d) {D : Distribution d → LSCMetric (Space d)} (hD : Measurable D) {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {h : Ω → Distribution d}
    (hh : IsNormalizedLGF h P) : MedianOne D ↔ NonposCharge.lowerMed P (fun ω => D (h ω) (0, e₁ d)) = 1 := by
  have h1 := NonposCharge.lowerMed_comp hh.1.measurable measurable_id ((map_eq_normLGFLaw hd hh).trans Measure.map_id.symm) (measurable_unit hD)
  exact Iff.of_eq (congrArg (· = 1) h1.symm)

theorem _root_.SubcriticalLimit.MedianOne.isMedian (hd : 2 ≤ d) {D : Distribution d → LSCMetric (Space d)} (hD : Measurable D) (h : MedianOne D) :
    2⁻¹ ≤ normLGFLaw d {g | D g (0, e₁ d) ≤ 1} ∧ 2⁻¹ ≤ normLGFLaw d {g | 1 ≤ D g (0, e₁ d)} := by
  have := isProbabilityMeasure_law hd
  have h1 := NonposCharge.isQuantileOf_lowerMed (P := normLGFLaw d) (measurable_unit hD)
  rw [show NonposCharge.lowerMed (normLGFLaw d) (fun g => D g (0, e₁ d)) = 1 from h] at h1
  exact ⟨h1.1, by simpa only [ENNReal.one_sub_inv_two] using h1.2⟩

theorem e₁_ne_zero (hd : 0 < d) : (0 : Space d) ≠ e₁ d := fun h => by
  have h1 := congrArg (fun x : Space d => x ⟨0, hd⟩) h
  simp [e₁] at h1

/-! ### Uniqueness and existence -/

theorem strong_iff (hd : 3 ≤ d) (K : NoiseKernel d) {ζ : ℝ} (hζ : ζ ∈ Ioc 0 (zetaC d)) (D : Distribution d → LSCMetric (Space d)) : IsStrongMetric ζ (Q d ζ) D ↔ IsStrongMetric ζ (setCharge K ζ) D := by
  rw [Q_eq_setCharge hd K hζ.1 (Q_pos (by omega) hζ)]

/-- **For `0 < ζ ≤ c` the strong metrics here are those of `PositiveQMetric`**, Definition 1.1 there (reference [1] of the paper). -/
theorem strong_iff_positiveQ (hd : 3 ≤ d) {ζ : ℝ} (hζ : ζ ∈ Ioc 0 (zetaC d)) (D : Distribution d → LSCMetric (Space d)) : IsStrongMetric ζ (Q d ζ) D ↔ PositiveQMetric.IsStrongAssignment d ζ (Q d ζ) D := by
  let K : NoiseKernel d := ⟨_, HigherDimLQGMetric.wns_isLFPPKernel⟩
  have h := Q_pos (d := d) (by omega) hζ
  have he := Q_eq_setCharge hd K hζ.1 h
  rw [he] at h ⊢
  exact AllChargeCovariance.ST.isStrongMetric_iff_of_pos hd K hζ.1 h D

/-- **Any two metrics `D^ζ` with median one are almost surely equal.** -/
theorem isMedianMetric_unique (hd : 3 ≤ d) {ζ : ℝ} (hζ : ζ ∈ Ioc 0 (zetaC d)) {D E : Distribution d → LSCMetric (Space d)} (hD : IsMedianMetric d ζ D) (hE : IsMedianMetric d ζ E)
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (h : Ω → Distribution d) (hh : IsNormalizedLGF h P) : ∀ᵐ ω ∂P, ∀ x y : Space d, E (h ω) (x, y) = D (h ω) (x, y) := by
  obtain ⟨K⟩ : Nonempty (NoiseKernel d) := ⟨⟨_, HigherDimLQGMetric.wns_isLFPPKernel⟩⟩
  obtain ⟨c, hc, hu⟩ := AllChargeCovariance.ST.isStrongMetric_unique hd K hζ.1 ((strong_iff hd K hζ D).1 hD.strong) ((strong_iff hd K hζ E).1 hE.strong)
  have := isProbabilityMeasure_law (d := d) (by omega)
  have h1 := hu (normLGFLaw d) id (isLGFPlusCont (isNormalizedLGF_law (by omega)))
  have h2 : NonposCharge.lowerMed (normLGFLaw d) (fun g => E g (0, e₁ d)) = ENNReal.ofReal c * NonposCharge.lowerMed (normLGFLaw d) (fun g => D g (0, e₁ d)) := by
    rw [← NonposCharge.lowerMed_mul (ENNReal.ofReal_pos.2 hc).ne' ENNReal.ofReal_ne_top]
    exact NonposCharge.lowerMed_congr (by filter_upwards [h1] with g hg using hg _ _)
  rw [show NonposCharge.lowerMed (normLGFLaw d) (fun g => E g (0, e₁ d)) = 1 from hE.median, show NonposCharge.lowerMed (normLGFLaw d) (fun g => D g (0, e₁ d)) = 1 from hD.median, mul_one] at h2
  filter_upwards [hu P h (isLGFPlusCont hh)] with ω hω x y
  rw [hω, ← h2, one_mul]

/-- A strong metric with positive charge has finite distance of `0` and `e₁`, almost surely. -/
theorem ae_unit_lt_top (hd : 3 ≤ d) (K : NoiseKernel d) {ζ : ℝ} (hζ : 0 < ζ) (hq : 0 < setCharge K ζ) {D : Distribution d → LSCMetric (Space d)} (hD : IsStrongMetric ζ (setCharge K ζ) D) :
    ∀ᵐ g ∂normLGFLaw d, D g (0, e₁ d) < ∞ := by
  let p : Assembly.Parameters := ⟨d, hd, ⟨ζ, hζ⟩, s07Mollifier d⟩
  have hQ : setCharge K ζ = Assembly.Q p := AllChargeCovariance.ST.setCharge_eq_Q p K hq
  have hU : 0 < STMTREC.upperExponent p := by
    have h : STMTREC.upperExponent p = ((Assembly.Q p : ℝ) : EReal) := StatementProvider.upperExponentBody_eq p
    rw [h]; exact_mod_cast hQ ▸ hq
  obtain ⟨q, hqe, -, -, D₀, hD₀, -, -, -, -, -, hG⟩ := STMTREC.theorem12 p hU
  have hqQ : q.1 = Assembly.Q p := EReal.coe_injective (hqe.symm.trans (StatementProvider.upperExponentBody_eq p))
  have hS : Assembly.Strong p D₀ := ⟨hQ ▸ hq, hD₀.1, by unfold Assembly.ExactCovariance; rw [← hqQ]; exact hD₀.2⟩
  have h0 : IsStrongMetric ζ (setCharge K ζ) D₀ := by
    refine (AllChargeCovariance.ST.isStrongMetric_iff_of_pos hd K hζ hq D₀).2 ?_
    have h := (S01.strong_iff_isStrongAssignment p D₀).1 hS
    rwa [← hQ] at h
  obtain ⟨c, -, hu⟩ := AllChargeCovariance.ST.isStrongMetric_unique hd K hζ h0 hD
  have hn := isNormalizedLGF_law (d := d) (by omega)
  have := isProbabilityMeasure_law (d := d) (by omega)
  filter_upwards [hu _ id (isLGFPlusCont hn), (hG _ id hn).2 ⊤ isConnected_univ 0 (e₁ d) trivial trivial] with g h1 h2
  rw [show D g (0, e₁ d) = _ from h1 0 (e₁ d)]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ((edist_le_internalEDist _ _ _).trans_lt h2)

/-- `c · D` is a strong metric with the same parameters. -/
theorem exists_scale {ζ q : ℝ} {D : Distribution d → LSCMetric (Space d)} (hD : IsStrongMetric ζ q D) {c : ℝ} (hc : 0 < c) :
    ∃ E : Distribution d → LSCMetric (Space d), IsStrongMetric ζ q E ∧ ∀ g p, E g p = ENNReal.ofReal c * D g p := by
  obtain ⟨E, hE, he⟩ := NonposCharge.Proofs.IsStrongExpMetric.exists_scale hD.strong hc
  refine ⟨E, ⟨hE, fun hq Ω _ P _ g hg U hU K₁ K₂ a1 a2 a3 a4 a5 a6 a7 a8 a9 => ?_⟩, he⟩
  filter_upwards [hD.continuum_finite hq P g hg U hU K₁ K₂ a1 a2 a3 a4 a5 a6 a7 a8 a9] with ω hω
  simp only [iInf_lt_iff] at hω ⊢
  obtain ⟨x, hx, y, hy, h⟩ := hω
  refine ⟨x, hx, y, hy, ?_⟩
  have h1 : (E (g ω)).toExtMetric = (D (g ω)).toExtMetric.scale c hc := ExtMetric.ext fun p => he _ _
  rw [h1, AllChargeCovariance.Glu.intDist_scale]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top h

/-- **The metric `D^ζ` with median one exists for every `0 < ζ ≤ c`.** -/
theorem exists_isMedianMetric (hd : 3 ≤ d) {ζ : ℝ} (hζ : ζ ∈ Ioc 0 (zetaC d)) : ∃ D : Distribution d → LSCMetric (Space d), IsMedianMetric d ζ D := by
  obtain ⟨K⟩ : Nonempty (NoiseKernel d) := ⟨⟨_, HigherDimLQGMetric.wns_isLFPPKernel⟩⟩
  have hQ := Q_pos (d := d) (by omega) hζ
  obtain ⟨D, hD⟩ := AllChargeCovariance.ST.exists_isStrongMetric hd K hζ.1
  have := isProbabilityMeasure_law (d := d) (by omega)
  have hlt := NonposCharge.lowerMed_lt_top (ae_unit_lt_top hd K hζ.1 (Q_eq_setCharge hd K hζ.1 hQ ▸ hQ) hD)
  have hpos := NonposCharge.lowerMed_pos (P := normLGFLaw d) (measurable_unit hD.strong.measurable) (Eventually.of_forall fun g =>
    pos_iff_ne_zero.2 fun h => e₁_ne_zero (by omega) (((D g).toExtMetric.eq_zero_iff _ _).1 h))
  set m := NonposCharge.lowerMed (normLGFLaw d) (fun g => D g (0, e₁ d))
  have hr : 0 < m.toReal := ENNReal.toReal_pos hpos.ne' hlt.ne
  obtain ⟨E, hE, he⟩ := exists_scale hD (inv_pos.2 hr)
  refine ⟨E, (strong_iff hd K hζ E).2 hE, ?_⟩
  simp only [MedianOne, he]
  rw [NonposCharge.lowerMed_mul (ENNReal.ofReal_pos.2 (inv_pos.2 hr)).ne' ENNReal.ofReal_ne_top, ENNReal.ofReal_inv_of_pos hr, ENNReal.ofReal_toReal hlt.ne]
  exact ENNReal.inv_mul_cancel hpos.ne' hlt.ne

end SubcriticalLimit.ST
