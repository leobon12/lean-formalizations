import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Deterministic diagonal approximation

SV-15.7, Proposition 13.11, paper pp. 62–63, text lines 3335–3341.
The value space may be the metric code together with any finite number of
compactified rational evaluations. All approximants live on the same original
probability space. The cutoffs for the two assignments may differ.
-/

noncomputable section
open Set Filter MeasureTheory
open scoped Topology ENNReal NNReal

namespace PositiveQMetric.S15

/-- A deterministic cutoff with prescribed positive error and failure budget. -/
theorem exists_approximation_cutoff {Ω T : Type*} [MeasurableSpace Ω] [PseudoMetricSpace T]
    (μ : Measure Ω) {X : ℕ → Ω → T} {D : Ω → T}
    (h : TendstoInMeasure μ X atTop D) {ε η : ℝ} (hε : 0 < ε) (hη : 0 < η) :
    ∃ n : ℕ, μ {ω | ε ≤ dist (X n ω) (D ω)} < ENNReal.ofReal η := by
  have ht := (tendstoInMeasure_iff_dist.mp h) ε hε
  exact (ht.eventually (gt_mem_nhds (ENNReal.ofReal_pos.mpr hη))).exists

/-- Choose the two LFPP indices deterministically and independently of the
sample, with combined failure at most `1/(j+1)`. -/
theorem deterministic_pair_diagonal {Ω T S : Type*} [MeasurableSpace Ω]
    [PseudoMetricSpace T] [PseudoMetricSpace S]
    (μ : Measure Ω) (X : ℕ → ℕ → Ω → T) (Y : ℕ → ℕ → Ω → S)
    (D : ℕ → Ω → T) (E : ℕ → Ω → S)
    (hX : ∀ j, TendstoInMeasure μ (X j) atTop (D j))
    (hY : ∀ j, TendstoInMeasure μ (Y j) atTop (E j)) :
    ∃ n m : ℕ → ℕ, ∀ j,
      μ {ω | (1 : ℝ) / (j + 1) ≤
        dist (X j (n j) ω, Y j (m j) ω) (D j ω, E j ω)} ≤
          ENNReal.ofReal ((1 : ℝ) / (j + 1)) := by
  classical
  have hε (j : ℕ) : 0 < (1 : ℝ) / (j + 1) := by positivity
  have hη (j : ℕ) : 0 < (1 : ℝ) / (2 * (j + 1)) := by positivity
  choose n hn using fun j => exists_approximation_cutoff μ (hX j) (hε j) (hη j)
  choose m hm using fun j => exists_approximation_cutoff μ (hY j) (hε j) (hη j)
  refine ⟨n, m, fun j => ?_⟩
  have hsub : {ω | (1 : ℝ) / (j + 1) ≤
        dist (X j (n j) ω, Y j (m j) ω) (D j ω, E j ω)} ⊆
      {ω | (1 : ℝ) / (j + 1) ≤ dist (X j (n j) ω) (D j ω)} ∪
      {ω | (1 : ℝ) / (j + 1) ≤ dist (Y j (m j) ω) (E j ω)} := by
    intro ω hω
    simpa only [Prod.dist_eq, le_max_iff, mem_union, mem_ofPred_eq] using hω
  calc
    μ _ ≤ μ ({ω | (1 : ℝ) / (j + 1) ≤ dist (X j (n j) ω) (D j ω)} ∪
        {ω | (1 : ℝ) / (j + 1) ≤ dist (Y j (m j) ω) (E j ω)}) := measure_mono hsub
    _ ≤ μ {ω | (1 : ℝ) / (j + 1) ≤ dist (X j (n j) ω) (D j ω)} +
        μ {ω | (1 : ℝ) / (j + 1) ≤ dist (Y j (m j) ω) (E j ω)} := measure_union_le _ _
    _ ≤ ENNReal.ofReal ((1 : ℝ) / (2 * (j + 1))) +
        ENNReal.ofReal ((1 : ℝ) / (2 * (j + 1))) := add_le_add (hn j).le (hm j).le
    _ = ENNReal.ofReal ((1 : ℝ) / (j + 1)) := by
      rw [← ENNReal.ofReal_add (hη j).le (hη j).le]
      congr 1
      field_simp
      ring

/-- A bounded Lipschitz test does not see a perturbation whose distance tends
to zero in probability. Subsequence extraction is used only with bounded DCT. -/
theorem integral_test_error_tendsto_zero {Ω T : Type*} [MeasurableSpace Ω]
    [PseudoMetricSpace T] [MeasurableSpace T] [BorelSpace T]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (X Y : ℕ → Ω → T)
    (hX : ∀ n, AEMeasurable (X n) μ) (hY : ∀ n, AEMeasurable (Y n) μ)
    (hd : TendstoInMeasure μ (fun n ω => dist (X n ω) (Y n ω)) atTop 0)
    (f : T → ℝ) {M : ℝ} (hM : ∀ x y, dist (f x) (f y) ≤ M)
    {L : ℝ≥0} (hf : LipschitzWith L f) :
    Tendsto (fun n => ∫ ω, (f (Y n ω) - f (X n ω)) ∂μ) atTop (𝓝 0) := by
  apply Filter.tendsto_of_subseq_tendsto
  intro ns hns
  obtain ⟨ms, _, hms⟩ := (hd.comp hns).exists_seq_tendsto_ae
  refine ⟨ms, ?_⟩
  have hbound : ∀ n, ∀ᵐ ω ∂μ,
      ‖f (Y (ns (ms n)) ω) - f (X (ns (ms n)) ω)‖ ≤ M := by
    intro n
    exact ae_of_all _ fun ω => by
      simpa only [Real.dist_eq, Real.norm_eq_abs] using
        (hM (Y (ns (ms n)) ω) (X (ns (ms n)) ω))
  have ht := tendsto_integral_of_dominated_convergence (fun _ => M)
    (fun n => ((hf.continuous.measurable.comp_aemeasurable (hY _)).sub
      (hf.continuous.measurable.comp_aemeasurable (hX _))).aestronglyMeasurable)
    (integrable_const M) hbound (show ∀ᵐ ω ∂μ,
      Tendsto (fun n => f (Y (ns (ms n)) ω) - f (X (ns (ms n)) ω)) atTop (𝓝 0) from ?_)
  · simpa only [integral_zero, Pi.sub_apply, Function.comp_apply] using ht
  · filter_upwards [hms] with ω hω
    rw [tendsto_zero_iff_norm_tendsto_zero]
    apply squeeze_zero (fun n => norm_nonneg _)
      (fun n => ?_) (show Tendsto
        (fun n => (L : ℝ) * dist (X (ns (ms n)) ω) (Y (ns (ms n)) ω)) atTop (𝓝 0) by
        simpa using tendsto_const_nhds.mul hω)
    simpa only [Real.norm_eq_abs, ← Real.dist_eq, dist_comm] using
      hf.dist_le_mul (Y (ns (ms n)) ω) (X (ns (ms n)) ω)

/-- The diagonal error bound tends to zero in probability. No summability of
the probabilities `1/(j+1)` is asserted or needed. -/
theorem diagonal_error_in_probability {Ω T : Type*} [MeasurableSpace Ω]
    [PseudoMetricSpace T] (μ : Measure Ω) (X Y : ℕ → Ω → T)
    (hbound : ∀ n, μ {ω | (1 : ℝ) / (n + 1) ≤ dist (X n ω) (Y n ω)} ≤
      ENNReal.ofReal ((1 : ℝ) / (n + 1))) :
    TendstoInMeasure μ (fun n ω => dist (X n ω) (Y n ω)) atTop 0 := by
  have hr : Tendsto (fun n : ℕ => (1 : ℝ) / (n + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  rw [tendstoInMeasure_iff_dist]
  intro ε hε
  have hevent : ∀ᶠ n in atTop,
      μ {ω | ε ≤ dist (dist (X n ω) (Y n ω)) (0 : ℝ)} ≤
        ENNReal.ofReal ((1 : ℝ) / (n + 1)) := by
    filter_upwards [hr.eventually (gt_mem_nhds hε)] with n hn
    apply le_trans (measure_mono ?_) (hbound n)
    intro ω hω
    simp only [Real.dist_eq, sub_zero, abs_of_nonneg dist_nonneg] at hω
    exact hn.le.trans hω
  have hupper : Tendsto (fun n : ℕ => ENNReal.ofReal ((1 : ℝ) / (n + 1)))
      atTop (𝓝 0) := by
    simpa only [Function.comp_def, ENNReal.ofReal_zero] using ENNReal.tendsto_ofReal hr
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper
    (Filter.Eventually.of_forall fun n =>
      (zero_le : (0 : ℝ≥0∞) ≤ μ {ω | ε ≤ dist (dist (X n ω) (Y n ω)) 0})) hevent

/-- A vanishing metric coupling error preserves every subsequential weak
limit, including joint limits with retained coordinates. -/
theorem weak_limit_of_error_in_probability
    {Ω Ω' T : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    [PseudoMetricSpace T] [MeasurableSpace T] [BorelSpace T]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (ν : Measure Ω') [IsProbabilityMeasure ν]
    (X Y : ℕ → Ω → T) (Z : Ω' → T)
    (hXZ : TendstoInDistribution X atTop Z (fun _ => μ) ν)
    (hY : ∀ n, AEMeasurable (Y n) μ)
    (hd : TendstoInMeasure μ (fun n ω => dist (X n ω) (Y n ω)) atTop 0) :
    TendstoInDistribution Y atTop Z (fun _ => μ) ν := by
  rcases isEmpty_or_nonempty T with hT | hT
  · exact tendstoInDistribution_of_isEmpty
  let x₀ : T := Classical.choice hT
  refine {
    forall_aemeasurable := hY
    aemeasurable_limit := hXZ.aemeasurable_limit
    tendsto := ?_ }
  apply tendsto_iff_forall_lipschitz_integral_tendsto.mpr
  rintro f ⟨M, hM⟩ ⟨L, hf⟩
  have hint (U : Ω → T) (hU : AEMeasurable U μ) : Integrable (fun ω => f (U ω)) μ := by
    apply Integrable.of_bound (hf.continuous.measurable.comp_aemeasurable hU).aestronglyMeasurable
      (‖f x₀‖ + M)
    filter_upwards [] with ω
    have hh := hM (U ω) x₀
    rw [Real.dist_eq] at hh
    have habs := abs_add_le (f (U ω) - f x₀) (f x₀)
    rw [sub_add_cancel] at habs
    simp only [Real.norm_eq_abs, Function.comp_apply]
    linarith
  have hdiff := integral_test_error_tendsto_zero μ X Y hXZ.forall_aemeasurable hY hd f hM hf
  have hold := (tendsto_iff_forall_lipschitz_integral_tendsto.mp hXZ.tendsto)
    f ⟨M, hM⟩ ⟨L, hf⟩
  have heq (n : ℕ) :
      (∫ x, f x ∂μ.map (Y n)) =
        (∫ ω, (f (Y n ω) - f (X n ω)) ∂μ) + ∫ x, f x ∂μ.map (X n) := by
    rw [integral_map (hY n) hf.continuous.aestronglyMeasurable,
      integral_map (hXZ.forall_aemeasurable n) hf.continuous.aestronglyMeasurable,
      integral_sub (hint _ (hY n)) (hint _ (hXZ.forall_aemeasurable n))]
    ring
  have hnew := hdiff.add hold
  simpa only [ProbabilityMeasure.coe_mk, zero_add, ← heq] using hnew

end PositiveQMetric.S15

#print axioms PositiveQMetric.S15.deterministic_pair_diagonal
#print axioms PositiveQMetric.S15.integral_test_error_tendsto_zero
#print axioms PositiveQMetric.S15.diagonal_error_in_probability
#print axioms PositiveQMetric.S15.weak_limit_of_error_in_probability
