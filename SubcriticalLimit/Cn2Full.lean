import SubcriticalLimit.Cn2Shift
import SubcriticalLimit.Cn2Median
import SubcriticalLimit.StatementCheckMetric
import HigherDimLQGMetric.Sec10.Lemma103

/-!
# Lemma 10.1: full support of `D^ζ_h(0, e₁)` for `0 < ζ ≤ c`, the unique median, and `m(ζ) → m(c)`

No hypothesis on finiteness is needed at `ζ = c`. At positive charge (`Q_d(c) = √(2d) > 0`) Theorem 1.2 of `PositiveQMetric` gives, for deterministic points `x, y` of a connected open set `U`,
`D_h(x, y; U) < ∞` almost surely (`ae_internal_lt_top`); Theorem A (all pairs of points at once) is not used.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory TopologicalSpace Set Filter Topology
open PositiveQMetric AllChargeCovariance LQGMetric.MetricGeometry
open HigherDimLQGMetric
open NonposCharge (lowerMed IsQuantileOf)
open HigherDimLFPP (e₁)
open scoped ENNReal

namespace SubcriticalLimit.Cn2

variable {d : ℕ}

/-- At positive charge, the internal distance of two deterministic points in a deterministic connected open set is almost surely finite. -/
theorem ae_internal_lt_top (hd : 3 ≤ d) {ζ : ℝ} (hζ : ζ ∈ Ioc 0 (zetaC d)) {D : Distribution d → LSCMetric (Space d)} (hD : IsStrongMetric ζ (Q d ζ) D)
    (U : Opens (Space d)) (hU : IsConnected (U : Set (Space d))) {x y : Space d} (hx : x ∈ U) (hy : y ∈ U) :
    ∀ᵐ g ∂normLGFLaw d, internalEDist ((D g).toExtMetric.pt '' (U : Set (Space d))) ((D g).toExtMetric.pt x) ((D g).toExtMetric.pt y) < ∞ := by
  obtain ⟨K⟩ : Nonempty (NoiseKernel d) := ⟨⟨_, HigherDimLQGMetric.wns_isLFPPKernel⟩⟩
  have hq := ST.Q_pos (d := d) (by omega) hζ
  have he := ST.Q_eq_setCharge hd K hζ.1 hq
  rw [he] at hq hD
  let p : Assembly.Parameters := ⟨d, hd, ⟨ζ, hζ.1⟩, s07Mollifier d⟩
  have hQ : setCharge K ζ = Assembly.Q p := AllChargeCovariance.ST.setCharge_eq_Q p K hq
  have hU' : 0 < STMTREC.upperExponent p := by
    have h : STMTREC.upperExponent p = ((Assembly.Q p : ℝ) : EReal) := StatementProvider.upperExponentBody_eq p
    rw [h]; exact_mod_cast hQ ▸ hq
  obtain ⟨q, hqe, -, -, D₀, hD₀, -, -, -, -, -, hG⟩ := STMTREC.theorem12 p hU'
  have hqQ : q.1 = Assembly.Q p := EReal.coe_injective (hqe.symm.trans (StatementProvider.upperExponentBody_eq p))
  have hS : Assembly.Strong p D₀ := ⟨hQ ▸ hq, hD₀.1, by unfold Assembly.ExactCovariance; rw [← hqQ]; exact hD₀.2⟩
  have h0 : IsStrongMetric ζ (setCharge K ζ) D₀ := by
    refine (AllChargeCovariance.ST.isStrongMetric_iff_of_pos hd K hζ.1 hq D₀).2 ?_
    have h := (S01.strong_iff_isStrongAssignment p D₀).1 hS
    rwa [← hQ] at h
  obtain ⟨c, hc, hu⟩ := AllChargeCovariance.ST.isStrongMetric_unique hd K hζ.1 h0 hD
  have hn := ST.isNormalizedLGF_law (d := d) (by omega)
  have := ST.isProbabilityMeasure_law (d := d) (by omega)
  filter_upwards [hu _ id (ST.isLGFPlusCont hn), (hG _ id hn).2 U hU x y hx hy] with g h1 h2
  have h3 : (D g).toExtMetric = (D₀ g).toExtMetric.scale c hc := ExtMetric.ext fun p => h1 p.1 p.2
  rw [h3]
  refine (AllChargeCovariance.Glu.intDist_scale (D₀ g).toExtMetric hc (U : Set (Space d)) x y).trans_lt ?_
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top h2

/-- The tube `U = B(e₁/2, 3/4)` of Lemma 10.1. -/
theorem ae_tubeDist_lt_top (hd : 3 ≤ d) {ζ : ℝ} (hζ : ζ ∈ Ioc 0 (zetaC d)) {D : Distribution d → LSCMetric (Space d)} (hD : IsStrongMetric ζ (Q d ζ) D) :
    ∀ᵐ g ∂normLGFLaw d, tubeDist (D g).toExtMetric < ∞ :=
  ae_internal_lt_top hd hζ hD ⟨s8bDom d, s8b_isOpen_dom⟩ ⟨⟨0, s8b_zero_mem_dom (by omega)⟩, s8b_isPreconnected_dom⟩ (s8b_zero_mem_dom (by omega)) (s8b_e₁_mem_dom (by omega))

/-- **Lemma 10.1**: the law of `D_h(0, e₁)` has full support in `(0, ∞)`, `0 < ζ ≤ c`. -/
theorem N2 (hd : 3 ≤ d) {ζ : ℝ} (hζ : ζ ∈ Ioc 0 (zetaC d)) {D : Distribution d → LSCMetric (Space d)} (hD : IsStrongMetric ζ (Q d ζ) D) {a b : ℝ≥0∞} (ha : 0 < a) (hab : a < b) :
    0 < normLGFLaw d {g | D g (0, e₁ d) ∈ Ioo a b} := by
  have hn := ST.isNormalizedLGF_law (d := d) (by omega)
  have hLGF := ST.isLGFPlusCont hn
  have := ST.isProbabilityMeasure_law (d := d) (by omega)
  -- almost surely some rational shift puts the distance in `(a, b)`
  have hgood : ∀ᵐ g ∂normLGFLaw d, ∃ q : ℚ, D (shiftNorm g ((q : ℝ) • s8bBump d)) (0, e₁ d) ∈ Ioo a b := by
    filter_upwards [NonposCharge.Proofs.axioms_locallyRegular hd hζ.1 hD.strong _ id hLGF, hD.strong.weyl _ id hLGF, ae_tubeDist_lt_top hd hζ hD] with g h1 h2 h3
    obtain ⟨q, hq⟩ := exists_shift_mem (by omega) hζ.1 h1 h3 ha hab
    refine ⟨q, ?_⟩
    rw [s8b_shiftNorm_eq, show D (addFun g (s8bShift d q)) (0, e₁ d) = _ from h2 _ _ _, weyl_eq_psi h1]
    exact hq
  obtain ⟨q, hq⟩ : ∃ q : ℚ, normLGFLaw d {g | D (shiftNorm g ((q : ℝ) • s8bBump d)) (0, e₁ d) ∈ Ioo a b} ≠ 0 := by
    by_contra hcon
    push Not at hcon
    obtain ⟨g, ⟨q, hq⟩, hg⟩ := (hgood.and (ae_all_iff.2 fun q => measure_eq_zero_iff_ae_notMem.1 (hcon q))).exists
    exact hg q hq
  -- Cameron–Martin
  have hA : MeasurableSet {g | D g (0, e₁ d) ∈ Ioo a b} := ST.measurable_unit hD.strong.measurable measurableSet_Ioo
  obtain ⟨C, hF⟩ := s8b_exists_isCMBounded_smul (d := d) (by omega) (q : ℝ)
  have hmS : Measurable fun g : Distribution d => shiftNorm g ((q : ℝ) • s8bBump d) := (measurable_addConst_left _).comp (measurable_addFun_left _)
  refine pos_iff_ne_zero.2 fun h0 => hq ?_
  have h1 := (map_shiftNorm_ac (by omega) hn _ hF).1
  rw [Measure.map_id] at h1
  have h2 := h1 h0
  exact (Measure.map_apply hmS hA).symm.trans h2

/-! ### The median -/

theorem fullSupport (hd : 3 ≤ d) {ζ : ℝ} (hζ : ζ ∈ Ioc 0 (zetaC d)) {D : Distribution d → LSCMetric (Space d)} (hD : IsStrongMetric ζ (Q d ζ) D) :
    FullSupport (normLGFLaw d) fun g => D g (0, e₁ d) := fun _ _ ha hab => N2 hd hζ hD ha hab

/-- `med D_h(0, e₁)`, the lower median, as in `MedianOne`. -/
def med (D : Distribution d → LSCMetric (Space d)) : ℝ≥0∞ := lowerMed (normLGFLaw d) fun g => D g (0, e₁ d)

/-- The lower median is positive and finite. -/
theorem med_mem (hd : 3 ≤ d) {ζ : ℝ} (hζ : ζ ∈ Ioc 0 (zetaC d)) {D : Distribution d → LSCMetric (Space d)} (hD : IsStrongMetric ζ (Q d ζ) D) : med D ∈ Ioo 0 ∞ := by
  have := ST.isProbabilityMeasure_law (d := d) (by omega)
  refine ⟨NonposCharge.lowerMed_pos (ST.measurable_unit hD.strong.measurable) (Eventually.of_forall fun g => pos_iff_ne_zero.2 fun h => ST.e₁_ne_zero (by omega) (((D g).toExtMetric.eq_zero_iff _ _).1 h)),
    NonposCharge.lowerMed_lt_top ?_⟩
  filter_upwards [ae_tubeDist_lt_top hd hζ hD] with g hg
  exact (edist_le_internalEDist _ _ _).trans_lt hg

/-- **The lower median is the unique median**: `P[D ≤ m] ≥ 1/2` and `P[D ≥ m] ≥ 1/2` only for `m = med D`. -/
theorem med_unique (hd : 3 ≤ d) {ζ : ℝ} (hζ : ζ ∈ Ioc 0 (zetaC d)) {D : Distribution d → LSCMetric (Space d)} (hD : IsStrongMetric ζ (Q d ζ) D) {m : ℝ≥0∞} :
    (2⁻¹ ≤ normLGFLaw d {g | D g (0, e₁ d) ≤ m} ∧ 2⁻¹ ≤ normLGFLaw d {g | m ≤ D g (0, e₁ d)}) ↔ m = med D := by
  have := ST.isProbabilityMeasure_law (d := d) (by omega)
  have hX := ST.measurable_unit hD.strong.measurable
  constructor
  · exact fun h => (fullSupport hd hζ hD).median_unique hX ⟨h.1, by rw [ENNReal.one_sub_inv_two]; exact h.2⟩
  · rintro rfl
    have h := NonposCharge.isQuantileOf_lowerMed (P := normLGFLaw d) hX
    exact ⟨h.1, ENNReal.one_sub_inv_two.symm.le.trans h.2⟩

/-- **`m(ζ) → m(c)` as `ζ ↑ c`, from convergence in distribution** of the unit distances. `D ζ` is any normalization, for example the mean-log normalization of Section 10. -/
theorem med_tendsto_of_distribution (hd : 3 ≤ d) {D : ℝ → Distribution d → LSCMetric (Space d)} (hD : IsStrongMetric (zetaC d) (Q d (zetaC d)) (D (zetaC d))) [IsProbabilityMeasure (normLGFLaw d)]
    (hlim : TendstoInDistribution (fun ζ g => D ζ g (0, e₁ d)) (𝓝[<] zetaC d) (fun g => D (zetaC d) g (0, e₁ d)) (fun _ => normLGFLaw d) (normLGFLaw d)) :
    Tendsto (fun ζ => med (D ζ)) (𝓝[<] zetaC d) (𝓝 (med (D (zetaC d)))) :=
  lowerMed_tendsto_of_distribution (ST.measurable_unit hD.strong.measurable) (fullSupport hd ⟨ST.zetaC_pos (by omega), le_rfl⟩ hD) hlim

/-- **`m(ζ) → m(c)` as `ζ ↑ c`, from almost sure convergence of a modification**: `M ζ g` is the unit distance of the modification, almost surely equal to `D ζ g (0, e₁)` for every
fixed `ζ ∈ (0, c]`, and almost surely `M ζ g → M c g` as `ζ ↑ c` through all real parameters. -/
theorem med_tendsto (hd : 3 ≤ d) {D : ℝ → Distribution d → LSCMetric (Space d)} (hD : ∀ ζ ∈ Ioc 0 (zetaC d), IsStrongMetric ζ (Q d ζ) (D ζ)) {M : ℝ → Distribution d → ℝ≥0∞}
    (hM : ∀ ζ ∈ Ioc 0 (zetaC d), ∀ᵐ g ∂normLGFLaw d, D ζ g (0, e₁ d) = M ζ g) (hlim : ∀ᵐ g ∂normLGFLaw d, Tendsto (fun ζ => M ζ g) (𝓝[<] zetaC d) (𝓝 (M (zetaC d) g))) :
    Tendsto (fun ζ => med (D ζ)) (𝓝[<] zetaC d) (𝓝 (med (D (zetaC d)))) := by
  have := ST.isProbabilityMeasure_law (d := d) (by omega)
  have hc : zetaC d ∈ Ioc 0 (zetaC d) := ⟨ST.zetaC_pos (by omega), le_rfl⟩
  have hev : ∀ᶠ ζ in 𝓝[<] zetaC d, ζ ∈ Ioc 0 (zetaC d) := by
    filter_upwards [Ioo_mem_nhdsLT hc.1] with ζ hζ using ⟨hζ.1, hζ.2.le⟩
  have h := lowerMed_tendsto_of_ae (P := normLGFLaw d) (l := 𝓝[<] zetaC d) (Y := M) (hev.mono fun ζ hζ => (ST.measurable_unit (hD ζ hζ).strong.measurable).aemeasurable.congr (hM ζ hζ))
    (ST.measurable_unit (hD _ hc).strong.measurable) (fullSupport hd hc (hD _ hc)) (by filter_upwards [hlim, hM _ hc] with g h1 h2; rw [h2]; exact h1)
  refine h.congr' ?_
  filter_upwards [hev] with ζ hζ
  exact (NonposCharge.lowerMed_congr (hM ζ hζ)).symm

/-- **The form of Section 10**, for a family `E ζ g` of elements of `ContMetric d`: `m(ζ) → m(c)` in `ℝ`, `m(c) > 0`, and the reciprocals converge. -/
theorem med_tendsto_real (hd : 3 ≤ d) {D : ℝ → Distribution d → LSCMetric (Space d)} (hD : ∀ ζ ∈ Ioc 0 (zetaC d), IsStrongMetric ζ (Q d ζ) (D ζ)) {E : ℝ → Distribution d → ContMetric d}
    (hE : ∀ ζ ∈ Ioc 0 (zetaC d), ∀ᵐ g ∂normLGFLaw d, D ζ g (0, e₁ d) = ENNReal.ofReal ((E ζ g).1 (0, e₁ d)))
    (hlim : ∀ᵐ g ∂normLGFLaw d, Tendsto (fun ζ => (E ζ g).1 (0, e₁ d)) (𝓝[<] zetaC d) (𝓝 ((E (zetaC d) g).1 (0, e₁ d)))) :
    0 < (med (D (zetaC d))).toReal ∧ Tendsto (fun ζ => (med (D ζ)).toReal) (𝓝[<] zetaC d) (𝓝 (med (D (zetaC d))).toReal) ∧
      Tendsto (fun ζ => (med (D ζ)).toReal⁻¹) (𝓝[<] zetaC d) (𝓝 (med (D (zetaC d))).toReal⁻¹) := by
  have hc : zetaC d ∈ Ioc 0 (zetaC d) := ⟨ST.zetaC_pos (by omega), le_rfl⟩
  have h1 := med_mem hd hc (hD _ hc)
  have h2 := med_tendsto hd hD hE (hlim.mono fun g hg => ENNReal.tendsto_ofReal hg)
  have h3 : 0 < (med (D (zetaC d))).toReal := ENNReal.toReal_pos h1.1.ne' h1.2.ne
  have h4 := (ENNReal.tendsto_toReal h1.2.ne).comp h2
  exact ⟨h3, h4, h4.inv₀ h3.ne'⟩

end SubcriticalLimit.Cn2
