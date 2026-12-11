import PositiveQMetric.S13.CrossingLaw
import PositiveQMetric.S13.Escape
import HigherDimLQGContinuity.Norm.Scaling
import Mathlib.Probability.Moments.Variance
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# The common positive crossing law gives escape in probability

Blueprint SV-13.7, paper Lemma 13.1, text lines 2795–2798. The sole field
estimate is the centered Gaussian spherical-average variance bound, reused
from the dimension-independent field part of the continuity library.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped ENNReal
open HigherDimLQGMetric

namespace PositiveQMetric.S13

/-- A positive random variable has arbitrarily small lower-threshold probability. -/
theorem exists_pos_lower_threshold {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsFiniteMeasure P] {Z : Ω → ℝ≥0∞} (hZ : Measurable Z)
    (hpos : ∀ᵐ ω ∂P, 0 < Z ω) {δ : ℝ} (hδ : 0 < δ) :
    ∃ a : ℝ, 0 < a ∧ P {ω | Z ω ≤ ENNReal.ofReal a} ≤ ENNReal.ofReal δ := by
  let a : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1)
  let S : ℕ → Set Ω := fun n => {ω | Z ω ≤ ENNReal.ofReal (a n)}
  have ha : Tendsto (fun n => ENNReal.ofReal (a n)) atTop (𝓝 0) := by
    simpa [a] using ENNReal.tendsto_ofReal (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  have hS : ∀ n, MeasurableSet (S n) := fun n => measurableSet_le hZ measurable_const
  have hmono : Antitone S := by
    intro n m hnm ω hω
    refine hω.trans (ENNReal.ofReal_le_ofReal ?_)
    exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hnm 1)
  have hnull : P (⋂ n, S n) = 0 := by
    apply measure_mono_null _ (show P {ω | Z ω = 0} = 0 from
      by simpa only [not_ne_iff] using ae_iff.mp (hpos.mono fun ω hω => hω.ne'))
    intro ω hω
    exact le_zero_iff.mp (ge_of_tendsto ha (Eventually.of_forall fun n => mem_iInter.mp hω n))
  have hlim : Tendsto (fun n => P (S n)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, hnull] using
      tendsto_measure_iInter_atTop (μ := P) (fun n => (hS n).nullMeasurableSet)
        hmono ⟨0, measure_ne_top P _⟩
  obtain ⟨n, hn⟩ := (hlim.eventually (gt_mem_nhds (ENNReal.ofReal_pos.mpr hδ))).exists
  exact ⟨a n, by dsimp [a]; positivity, hn.le⟩

/-- The coarse spherical average divided by log radius tends to zero in
probability. The quantitative lower-tail form is what the escape proof uses. -/
theorem eventually_sphereAvg_lower_tail {d : ℕ} (hd : 2 ≤ d) {Q δ : ℝ}
    (hQ : 0 < Q) (hδ : 0 < δ) :
    ∀ᶠ r : ℝ in atTop, normLGFLaw d
      {h | sphereAvg h r 0 < -(Q / 2) * Real.log r} ≤ ENNReal.ofReal δ := by
  let := (normLGFLaw_spec_holds d hd).1
  obtain ⟨K, hK⟩ := HigherDimLQGContinuity.exists_variance_sphereAvg_le hd
  have ht : Tendsto (fun r : ℝ => 8 / (Q ^ 2 * Real.log r)) atTop (𝓝 0) := by
    exact (Real.tendsto_log_atTop.const_mul_atTop (sq_pos_of_pos hQ)).const_div_atTop 8
  filter_upwards [eventually_gt_atTop 1,
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop K),
    ht.eventually (ge_mem_nhds hδ)] with r hr hrK hrδ
  have hlog : 0 < Real.log r := Real.log_pos hr
  obtain ⟨hg, hmean⟩ := HigherDimLQGContinuity.hasGaussianLaw_sphereAvg_normLGFLaw hd
    (zero_lt_one.trans hr)
  have hv : Var[fun h : DistRd d => sphereAvg h r 0; normLGFLaw d] ≤ 2 * Real.log r := by
    have hv := hK r (zero_lt_one.trans hr)
    rw [abs_of_pos hlog] at hv
    linarith
  have hincl : {h : DistRd d | sphereAvg h r 0 < -(Q / 2) * Real.log r} ⊆
      {h | Q / 2 * Real.log r ≤ |sphereAvg h r 0 - (∫ g, sphereAvg g r 0 ∂normLGFLaw d)|} := by
    intro h hh
    change Q / 2 * Real.log r ≤ |sphereAvg h r 0 - (∫ g, sphereAvg g r 0 ∂normLGFLaw d)|
    rw [hmean, sub_zero]
    have hb := neg_le_abs (sphereAvg h r 0)
    dsimp only [mem_ofPred_eq] at hh ⊢
    linarith
  refine (measure_mono hincl).trans
    ((meas_ge_le_variance_div_sq hg.memLp_two (by positivity)).trans
      (ENNReal.ofReal_le_ofReal ?_))
  calc Var[fun h : DistRd d => sphereAvg h r 0; normLGFLaw d] / (Q / 2 * Real.log r) ^ 2
      ≤ (2 * Real.log r) / (Q / 2 * Real.log r) ^ 2 := div_le_div_of_nonneg_right hv (sq_nonneg _)
    _ = 8 / (Q ^ 2 * Real.log r) := by field_simp; ring
    _ ≤ δ := hrδ

/-- SV-13.7: strong shell crossings diverge in probability at infinity.
The covariance premise is the source clause at each deterministic radius. -/
theorem strong_cross_diverges (p : Assembly.Parameters) (D : Assembly.Rule p)
    (hD : Assembly.PreStrong p D) {Q : ℝ} (hQ : 0 < Q)
    (hcov : ∀ r : Scale, ∀ᵐ h ∂normLGFLaw p.d, ∀ x y : Space p.d,
      D h (r.1 • x, r.1 • y) = D (addConst (affineComp r.1 0 h)
        (Q * Real.log r.1)) (x, y)) :
    ∀ (M : ℕ) (δ : ℝ), 0 < δ → ∀ᶠ r : ℝ in atTop,
      normLGFLaw p.d {h | cross (D h).toExtMetric 0 r (2 * r) ≤ M} ≤ ENNReal.ofReal δ := by
  have hd : 2 ≤ p.d := by have := p.dimension; omega
  have hξ : 0 < p.ξ.1 := p.ξ.2
  let μ := normLGFLaw p.d
  let := (normLGFLaw_spec_holds p.d hd).1
  have hbase : IsNormalizedLGF id μ := (normLGFLaw_spec_holds p.d hd).2.1
  intro M δ hδ
  obtain ⟨a, ha, hPa⟩ := exists_pos_lower_threshold μ
    (measurable_cross_rule p D hD.borel 0 1 2)
    ((ae_cross_pos_finite p D hD μ id hbase.1.isLGFPlusCont 0 one_pos one_lt_two).mono
      fun h hh => hh.1) (half_pos hδ)
  have hpower : Tendsto (fun r : ℝ => a * r ^ (p.ξ.1 * Q / 2)) atTop atTop :=
    (tendsto_rpow_atTop (by positivity : 0 < p.ξ.1 * Q / 2)).const_mul_atTop ha
  filter_upwards [eventually_gt_atTop 1,
    eventually_sphereAvg_lower_tail hd hQ (half_pos hδ),
    hpower.eventually (eventually_ge_atTop (M : ℝ))] with r hr hfield hMr
  let u : Distribution p.d → ℝ := fun h =>
    r ^ (p.ξ.1 * Q) * Real.exp (p.ξ.1 * sphereAvg h r 0)
  have hu : ∀ h, 0 < u h := fun h =>
    mul_pos (Real.rpow_pos_of_pos (zero_lt_one.trans hr) _) (Real.exp_pos _)
  have hlaw := normalized_cross_identDistrib p D hD Q μ id hbase
    ⟨r, zero_lt_one.trans hr⟩ 0 1 2 (by simpa only [add_zero, id_eq] using hcov ⟨r, zero_lt_one.trans hr⟩)
  have hsmall : μ {h | cross (D h).toExtMetric 0 r (2 * r) / ENNReal.ofReal (u h) ≤
      ENNReal.ofReal a} ≤ ENNReal.ofReal (δ / 2) := by
    have heq := hlaw.measure_mem_eq (s := Iic (ENNReal.ofReal a)) measurableSet_Iic
    simpa only [mul_one, mul_comm r 2, id_eq, Set.preimage, mem_Iic, u] using heq.le.trans hPa
  have hincl : {h | cross (D h).toExtMetric 0 r (2 * r) ≤ (M : ℝ≥0∞)} ⊆
      {h | sphereAvg h r 0 < -(Q / 2) * Real.log r} ∪
      {h | cross (D h).toExtMetric 0 r (2 * r) / ENNReal.ofReal (u h) ≤ ENNReal.ofReal a} := by
    intro h hcross
    by_cases hf : sphereAvg h r 0 < -(Q / 2) * Real.log r
    · exact Or.inl hf
    right
    have hunit : r ^ (p.ξ.1 * Q / 2) ≤ u h := by
      dsimp [u]
      rw [Real.rpow_def_of_pos (zero_lt_one.trans hr),
        Real.rpow_def_of_pos (zero_lt_one.trans hr), ← Real.exp_add]
      apply Real.exp_le_exp.mpr
      have hmul := mul_le_mul_of_nonneg_left (le_of_not_gt hf) p.ξ.2.le
      nlinarith
    apply (ENNReal.div_le_iff (ENNReal.ofReal_pos.mpr (hu h)).ne' ENNReal.ofReal_ne_top).mpr
    refine hcross.trans ?_
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul ha.le]
    exact ENNReal.ofReal_le_ofReal (hMr.trans (mul_le_mul_of_nonneg_left hunit ha.le))
  refine (measure_mono hincl).trans ((measure_union_le _ _).trans ?_)
  calc μ {h | sphereAvg h r 0 < -(Q / 2) * Real.log r} +
        μ {h | cross (D h).toExtMetric 0 r (2 * r) / ENNReal.ofReal (u h) ≤ ENNReal.ofReal a}
      ≤ ENNReal.ofReal (δ / 2) + ENNReal.ofReal (δ / 2) := add_le_add hfield hsmall
    _ = ENNReal.ofReal δ := by rw [← ENNReal.ofReal_add (half_pos hδ).le (half_pos hδ).le]; congr 1; ring

/-- SV-13.7: the requested sparse radii, with the a.s. onset quantified
outside all curves and endpoints that will use the barriers. -/
theorem ae_strong_sparse_crossings (p : Assembly.Parameters) (D : Assembly.Rule p)
    (hD : Assembly.PreStrong p D) {Q : ℝ} (hQ : 0 < Q)
    (hcov : ∀ r : Scale, ∀ᵐ h ∂normLGFLaw p.d, ∀ x y : Space p.d,
      D h (r.1 • x, r.1 • y) = D (addConst (affineComp r.1 0 h)
        (Q * Real.log r.1)) (x, y)) :
    ∃ R : ℕ → ℝ, Tendsto R atTop atTop ∧
      (∀ j, 0 < R j ∧ 4 * R j < R (j + 1)) ∧
      ∀ᵐ h ∂normLGFLaw p.d, ∀ᶠ j : ℕ in atTop,
        (j : ℝ≥0∞) < cross (D h).toExtMetric 0 (R j) (2 * R j) :=
  sparse_escape_subsequence (normLGFLaw p.d)
    (fun r h => cross (D h).toExtMetric 0 r (2 * r)) (strong_cross_diverges p D hD hQ hcov)

end PositiveQMetric.S13

#print axioms PositiveQMetric.S13.exists_pos_lower_threshold
#print axioms PositiveQMetric.S13.eventually_sphereAvg_lower_tail
#print axioms PositiveQMetric.S13.strong_cross_diverges
#print axioms PositiveQMetric.S13.ae_strong_sparse_crossings
