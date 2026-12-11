import SupercriticalLQGUniqueness.Uniqueness.Objects.BoundaryUnionRate.SubadditiveSum
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
import Mathlib.Tactic

/-!
# SV-19.17: discounted local shell costs

Lemma 13.37, paper p. 88, text lines 4657–4663. The measurable space here may
be the completed local field space: all measurability conclusions use precisely
the supplied sigma algebra and measure. No independence of the shell costs is
required. Their moment estimate is the output of SV-19.16, not a literature
assumption or a replacement for its geometric proof.
-/

noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal NNReal
open SupercriticalLQGUniqueness.Uniqueness.Objects.BoundaryUnionRate

namespace PositiveQMetric

/-- SV-19.17: choose the arm charge only after the moment order and growth
rate have been fixed. This explicit choice works for every real growth rate. -/
theorem s19_exists_discount_charge {c p B : ℝ} (hc : 0 < c) (hp : 0 < p) :
    ∃ ε : ℝ, 0 < ε ∧ 0 < ε / (c + ε) ∧ ε / (c + ε) < 1 ∧
      (ε / (c + ε)) ^ p * Real.exp B < 1 := by
  let q := Real.exp (-(|B| + 1) / p)
  have hq : 0 < q := Real.exp_pos _
  have hq1 : q < 1 := by
    apply Real.exp_lt_one_iff.mpr
    exact div_neg_of_neg_of_pos (by linarith [abs_nonneg B]) hp
  refine ⟨c * q / (1 - q), div_pos (mul_pos hc hq) (sub_pos.mpr hq1), ?_⟩
  have heq : (c * q / (1 - q)) / (c + c * q / (1 - q)) = q := by
    apply (div_eq_iff (add_pos hc
      (div_pos (mul_pos hc hq) (sub_pos.mpr hq1))).ne').mpr
    field_simp [(sub_pos.mpr hq1).ne']
    ring
  rw [heq]
  refine ⟨hq, hq1, ?_⟩
  dsimp [q]
  rw [Real.rpow_def_of_pos (Real.exp_pos _), Real.log_exp, ← Real.exp_add]
  apply Real.exp_lt_one_iff.mpr
  have he : -(|B| + 1) / p * p = -(|B| + 1) := div_mul_cancel₀ _ hp.ne'
  rw [he]
  linarith [le_abs_self B]

/-- The actual discounted series in Lemma 13.37, before any path is chosen. -/
def s19_discountedShellCost {Ω : Type*} (q : ℝ≥0∞) (H : ℕ → Ω → ℝ≥0∞)
    (ω : Ω) : ℝ≥0∞ := ∑' j, q ^ j * H j ω

/-- Countable summation preserves completed-local a.e. measurability. -/
theorem s19_discountedShellCost_aemeasurable {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (q : ℝ≥0∞) (H : ℕ → Ω → ℝ≥0∞)
    (hH : ∀ j, AEMeasurable (H j) μ) :
    AEMeasurable (s19_discountedShellCost q H) μ := by
  exact AEMeasurable.tsum (fun j => (hH j).const_mul (q ^ j))

/-- SV-19.17: the discounted envelope has a finite positive moment, under
the shell moment bound from SV-19.16. This is valid on any local measure space. -/
theorem s19_discountedShellCost_moment {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (H : ℕ → Ω → ℝ≥0∞) (hH : ∀ j, AEMeasurable (H j) μ)
    {p : ℝ} (hp : 0 < p) (hp1 : p ≤ 1) {q K growth : ℝ≥0∞}
    (hK : K < ∞) (hsmall : q ^ p * growth < 1)
    (hmoment : ∀ j, (∫⁻ ω, (H j ω) ^ p ∂μ) ≤ K * growth ^ j) :
    (∫⁻ ω, (s19_discountedShellCost q H ω) ^ p ∂μ) ≤
      K * (1 - q ^ p * growth)⁻¹ ∧
      (∫⁻ ω, (s19_discountedShellCost q H ω) ^ p ∂μ) < ∞ := by
  have hbound : (∫⁻ ω, (s19_discountedShellCost q H ω) ^ p ∂μ) ≤
      K * (1 - q ^ p * growth)⁻¹ := by
    calc
      _ ≤ ∑' j, ∫⁻ ω, (q ^ j * H j ω) ^ p ∂μ :=
        lintegral_tsum_rpow_le_tsum_lintegral_rpow μ
            (fun j ω => q ^ j * H j ω) (fun j => (hH j).const_mul _) hp hp1
      _ ≤ ∑' j, K * (q ^ p * growth) ^ j := by
        apply ENNReal.tsum_le_tsum
        intro j
        rw [show (fun ω => (q ^ j * H j ω) ^ p) =
          (fun ω => (q ^ j) ^ p * (H j ω) ^ p) by funext ω; rw [ENNReal.mul_rpow_of_nonneg _ _ hp.le]]
        rw [lintegral_const_mul'' _ ((hH j).pow_const p)]
        calc
          _ ≤ (q ^ j) ^ p * (K * growth ^ j) := by gcongr; exact hmoment j
          _ = K * (q ^ p * growth) ^ j := by
            rw [← ENNReal.rpow_natCast q j, ← ENNReal.rpow_mul,
              mul_comm (j : ℝ) p, ENNReal.rpow_mul, ENNReal.rpow_natCast, mul_pow]
            ring
      _ = _ := by rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric]
  refine ⟨hbound, hbound.trans_lt ?_⟩
  exact ENNReal.mul_lt_top hK (ENNReal.inv_lt_top.mpr (tsub_pos_iff_lt.mpr hsmall))

/-- SV-19.17: a finite positive moment makes the envelope finite a.s. -/
theorem s19_discountedShellCost_ae_lt_top {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (H : ℕ → Ω → ℝ≥0∞) (hH : ∀ j, AEMeasurable (H j) μ)
    {p : ℝ} (hp : 0 < p) (hp1 : p ≤ 1) {q K growth : ℝ≥0∞}
    (hK : K < ∞) (hsmall : q ^ p * growth < 1)
    (hmoment : ∀ j, (∫⁻ ω, (H j ω) ^ p ∂μ) ≤ K * growth ^ j) :
    ∀ᵐ ω ∂μ, s19_discountedShellCost q H ω < ∞ := by
  have hfin := (s19_discountedShellCost_moment μ H hH hp hp1 hK hsmall hmoment).2
  have hae := ae_lt_top' ((s19_discountedShellCost_aemeasurable μ q H hH).pow_const p)
    hfin.ne
  filter_upwards [hae] with ω hω
  by_contra h
  have ht : s19_discountedShellCost q H ω = ∞ := top_unique (not_lt.mp h)
  rw [ht, ENNReal.top_rpow_of_pos hp] at hω
  exact lt_irrefl _ hω

/-- The restoration envelope `A=1+(1-q)H`, distinct from the span bound. -/
def s19_restorationEnvelope {Ω : Type*} (q : ℝ≥0∞) (H : ℕ → Ω → ℝ≥0∞)
    (ω : Ω) : ℝ≥0∞ := 1 + (1 - q) * s19_discountedShellCost q H ω

/-- The restoration envelope preserves exactly the supplied (possibly
completed local) sigma algebra. -/
theorem s19_restorationEnvelope_aemeasurable {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (q : ℝ≥0∞) (H : ℕ → Ω → ℝ≥0∞)
    (hH : ∀ j, AEMeasurable (H j) μ) :
    AEMeasurable (s19_restorationEnvelope q H) μ :=
  ((s19_discountedShellCost_aemeasurable μ q H hH).const_mul (1 - q)).const_add 1

/-- SV-19.17: the preselected restoration envelope is positive and finite
almost surely. There are no path or future discount-depth arguments. -/
theorem s19_restorationEnvelope_ae_pos_finite {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (H : ℕ → Ω → ℝ≥0∞) (hH : ∀ j, AEMeasurable (H j) μ)
    {p : ℝ} (hp : 0 < p) (hp1 : p ≤ 1) {q K growth : ℝ≥0∞}
    (hK : K < ∞) (hsmall : q ^ p * growth < 1)
    (hmoment : ∀ j, (∫⁻ ω, (H j ω) ^ p ∂μ) ≤ K * growth ^ j) :
    ∀ᵐ ω ∂μ, 0 < s19_restorationEnvelope q H ω ∧ s19_restorationEnvelope q H ω < ∞ := by
  filter_upwards [s19_discountedShellCost_ae_lt_top μ H hH hp hp1 hK hsmall hmoment]
    with ω hω
  constructor
  · exact zero_lt_one.trans_le (le_add_right le_rfl)
  · exact ENNReal.add_lt_top.mpr ⟨ENNReal.one_lt_top,
      ENNReal.mul_lt_top (lt_of_le_of_lt tsub_le_self ENNReal.one_lt_top) hω⟩

/-- SV-19.17 in the blueprint's real `q,B` notation and exponential moment
bound. It is an adapter to the more general geometric-growth theorem above. -/
theorem s19_ae_summable_discounted_shell_cost {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (H : ℕ → Ω → ℝ≥0∞) (hH : ∀ j, AEMeasurable (H j) μ)
    {p q B : ℝ} (hp : 0 < p) (hp1 : p ≤ 1) (hq : 0 ≤ q)
    {K : ℝ≥0∞} (hK : K < ∞) (hsmall : q ^ p * Real.exp B < 1)
    (hmoment : ∀ j, (∫⁻ ω, (H j ω) ^ p ∂μ) ≤
      K * ENNReal.ofReal (Real.exp (B * (j : ℝ)))) :
    ∀ᵐ ω ∂μ, (∑' j, ENNReal.ofReal (q ^ j) * H j ω) < ∞ := by
  have hs : (ENNReal.ofReal q) ^ p * ENNReal.ofReal (Real.exp B) < 1 := by
    rw [ENNReal.ofReal_rpow_of_nonneg hq hp.le,
      ← ENNReal.ofReal_mul (Real.rpow_nonneg hq p), ← ENNReal.ofReal_one]
    exact ENNReal.ofReal_lt_ofReal_iff zero_lt_one |>.mpr hsmall
  have hm (j : ℕ) : (∫⁻ ω, (H j ω) ^ p ∂μ) ≤
      K * ENNReal.ofReal (Real.exp B) ^ j := by
    have he : ENNReal.ofReal (Real.exp (B * (j : ℝ))) =
        ENNReal.ofReal (Real.exp B) ^ j := by
      rw [mul_comm B, Real.exp_nat_mul,
        ENNReal.ofReal_pow (Real.exp_pos B).le]
    simpa only [he] using hmoment j
  simpa only [s19_discountedShellCost, ENNReal.ofReal_pow hq] using
    s19_discountedShellCost_ae_lt_top μ H hH hp hp1 hK hs hm

#print axioms s19_exists_discount_charge
#print axioms s19_discountedShellCost_aemeasurable
#print axioms s19_discountedShellCost_moment
#print axioms s19_discountedShellCost_ae_lt_top
#print axioms s19_restorationEnvelope_aemeasurable
#print axioms s19_restorationEnvelope_ae_pos_finite
#print axioms s19_ae_summable_discounted_shell_cost

end PositiveQMetric
