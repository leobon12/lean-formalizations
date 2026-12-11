import PositiveQMetric.Lit.ESCountable
import PositiveQMetric.Lit.ESZeroVariance
import PositiveQMetric.S15.SmallBall

/-!
# Cell resampling and conditional variance (SV-15.5)

The variance calculation in Proposition 13.10, paper text lines 3299–3324.
The hypotheses below expose measurable reconstruction and the actual resampling
estimate; these are supplied by SV-15.4. They are not replacements for that step.
All integrability statements concern one probability fiber at a time.
-/

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology

namespace PositiveQMetric.S15

/-- The sum-of-squares bound in SV-15.5; extended values are allowed. -/
theorem tsum_sq_le_total_mul_bound {ι : Type*}
    (m : ι → ℝ≥0∞) (X U : ℝ≥0∞) (htotal : ∑' i, m i = X)
    (hbound : ∀ i, m i ≤ U) :
    ∑' i, (m i) ^ 2 ≤ X * U := by
  calc
    ∑' i, (m i) ^ 2 ≤ ∑' i, m i * U := by
      apply ENNReal.tsum_le_tsum
      intro i
      rw [pow_two]
      exact mul_le_mul_right (hbound i) _
    _ = (∑' i, m i) * U := ENNReal.tsum_mul_right
    _ = X * U := by rw [htotal]

/-- The quantitative one-fiber resampling inequality in SV-15.5, after
measurable reconstruction has been established. `m i` is the occupation mass
of cell `i`, and `U` bounds every cell mass. -/
theorem variance_le_of_cell_resampling
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {E : ℕ → Type*} [∀ i, MeasurableSpace (E i)]
    {Z Z' : ∀ i, Ω → E i}
    (hZ : ∀ i, Measurable (Z i)) (hZ' : ∀ i, Measurable (Z' i))
    (hind : iIndep (LQGMetric.esCopySigma Z Z') P)
    (hlaw : ∀ i, P.map (Z' i) = P.map (Z i))
    {f : (∀ i, E i) → ℝ} (hf : Measurable f)
    {X U : Ω → ℝ} (hX : MemLp X 2 P)
    (hfactor : X =ᵐ[P] fun ω => f (fun i => Z i ω))
    (hX0 : ∀ᵐ ω ∂P, 0 ≤ X ω) (hU : AEStronglyMeasurable U P)
    (hUbound : ∀ᵐ ω ∂P, 0 ≤ U ω ∧ U ω ≤ X ω)
    (m : ℕ → Ω → ℝ≥0∞)
    (htotal : ∀ᵐ ω ∂P, ∑' i, m i ω = ENNReal.ofReal (X ω))
    (hbound : ∀ᵐ ω ∂P, ∀ i, m i ω ≤ ENNReal.ofReal (U ω))
    {c : ℝ} (hc : 0 ≤ c)
    (hresample : ∀ i, ∀ᵐ ω ∂P,
      ENNReal.ofReal (max
        (f (Function.update (fun j => Z j ω) i (Z' i ω)) - X ω) 0) ≤
          ENNReal.ofReal c * m i ω) :
    Var[X; P] ≤ c ^ 2 * ∫ ω, X ω * U ω ∂P := by
  classical
  let F := fun ω => f (fun i => Z i ω)
  let A := fun i ω => ENNReal.ofReal (max
    (f (Function.update (fun j => Z j ω) i (Z' i ω)) - F ω) 0 ^ 2)
  have hF : MemLp F 2 P := (memLp_congr_ae hfactor).1 hX
  have hFm : Measurable F := hf.comp (measurable_pi_iff.mpr hZ)
  have hAm : ∀ i, AEMeasurable (A i) P := by
    intro i
    have hupdate : Measurable fun ω =>
        Function.update (fun j => Z j ω) i (Z' i ω) := by
      apply measurable_pi_iff.mpr
      intro j
      by_cases hji : j = i
      · subst j
        simpa using hZ' i
      · simpa [Function.update_of_ne hji] using hZ j
    exact (((hf.comp hupdate).sub hFm).max measurable_const).pow_const 2 |>.ennreal_ofReal
      |>.aemeasurable
  have henergy : ∀ᵐ ω ∂P, ∑' i, A i ω ≤
      ENNReal.ofReal (c ^ 2) * ENNReal.ofReal (X ω * U ω) := by
    filter_upwards [htotal, hbound, hX0, hfactor,
      ae_all_iff.mpr hresample] with ω ht hb hx heq hr
    calc
      ∑' i, A i ω ≤ ∑' i, (ENNReal.ofReal c) ^ 2 * (m i ω) ^ 2 := by
        apply ENNReal.tsum_le_tsum
        intro i
        dsimp [A, F]
        rw [ENNReal.ofReal_pow (le_max_right _ _) 2, ← mul_pow]
        apply pow_le_pow_left' _ 2
        simpa only [← heq] using hr i
      _ = (ENNReal.ofReal c) ^ 2 * ∑' i, (m i ω) ^ 2 := ENNReal.tsum_mul_left
      _ ≤ (ENNReal.ofReal c) ^ 2 *
          (ENNReal.ofReal (X ω) * ENNReal.ofReal (U ω)) :=
        mul_le_mul_right (tsum_sq_le_total_mul_bound (fun i => m i ω) _ _ ht hb) _
      _ = ENNReal.ofReal (c ^ 2) * ENNReal.ofReal (X ω * U ω) := by
        rw [ENNReal.ofReal_pow hc, ENNReal.ofReal_mul hx]
  have hprod : Integrable (fun ω => X ω * U ω) P := by
    apply hX.integrable_sq.mono' (hX.aestronglyMeasurable.mul hU)
    filter_upwards [hX0, hUbound] with ω hx hu
    simp only [Pi.mul_apply]
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hx hu.1)]
    nlinarith
  have hprod0 : ∀ᵐ ω ∂P, 0 ≤ X ω * U ω := by
    filter_upwards [hX0, hUbound] with ω hx hu
    exact mul_nonneg hx hu.1
  have hvar : ENNReal.ofReal (Var[X; P]) ≤
      ENNReal.ofReal (c ^ 2 * ∫ ω, X ω * U ω ∂P) := by
    calc
      ENNReal.ofReal (Var[X; P]) = evariance F P := by
        rw [hX.ofReal_variance_eq, evariance_congr hfactor]
      _ ≤ ∑' i, ∫⁻ ω, A i ω ∂P :=
        Lit.efronStein_countable hZ hZ' hind hlaw hf hF
      _ = ∫⁻ ω, ∑' i, A i ω ∂P := (lintegral_tsum hAm).symm
      _ ≤ ∫⁻ ω, ENNReal.ofReal (c ^ 2) * ENNReal.ofReal (X ω * U ω) ∂P :=
        lintegral_mono_ae henergy
      _ = ENNReal.ofReal (c ^ 2) * ∫⁻ ω, ENNReal.ofReal (X ω * U ω) ∂P :=
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _ = ENNReal.ofReal (c ^ 2) * ENNReal.ofReal (∫ ω, X ω * U ω ∂P) := by
        rw [ofReal_integral_eq_lintegral_ofReal hprod hprod0]
      _ = ENNReal.ofReal (c ^ 2 * ∫ ω, X ω * U ω ∂P) :=
        (ENNReal.ofReal_mul (sq_nonneg c)).symm
  exact (ENNReal.ofReal_le_ofReal_iff
    (mul_nonneg (sq_nonneg c) (integral_nonneg_of_ae hprod0))).1 hvar

/-- SV-15.5: on a fixed conditional probability fiber, a finite deterministic
bound suffices for `L²`. Measurable reconstruction, independent cell copies,
resampling control, and vanishing occupation envelopes imply constancy. -/
theorem cell_resampling_forces_constancy
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {E : ℕ → Type*} [∀ i, MeasurableSpace (E i)]
    {Z Z' : ℕ → ∀ i, Ω → E i}
    (hZ : ∀ n i, Measurable (Z n i)) (hZ' : ∀ n i, Measurable (Z' n i))
    (hind : ∀ n, iIndep (LQGMetric.esCopySigma (Z n) (Z' n)) P)
    (hlaw : ∀ n i, P.map (Z' n i) = P.map (Z n i))
    {f : ℕ → (∀ i, E i) → ℝ} (hf : ∀ n, Measurable (f n))
    {X : Ω → ℝ} (hXm : AEStronglyMeasurable X P)
    {B : ℝ} (hXbound : ∀ᵐ ω ∂P, X ω ∈ Set.Icc 0 B)
    (hfactor : ∀ n, X =ᵐ[P] fun ω => f n (fun i => Z n i ω))
    {U : ℕ → Ω → ℝ} (hU : ∀ n, AEStronglyMeasurable (U n) P)
    (hUbound : ∀ n, ∀ᵐ ω ∂P, 0 ≤ U n ω ∧ U n ω ≤ X ω)
    (hUlim : ∀ᵐ ω ∂P, Tendsto (fun n => U n ω) atTop (𝓝 0))
    (m : ℕ → ℕ → Ω → ℝ≥0∞)
    (htotal : ∀ n, ∀ᵐ ω ∂P, ∑' i, m n i ω = ENNReal.ofReal (X ω))
    (hbound : ∀ n, ∀ᵐ ω ∂P, ∀ i, m n i ω ≤ ENNReal.ofReal (U n ω))
    {c : ℝ} (hc : 0 ≤ c)
    (hresample : ∀ n i, ∀ᵐ ω ∂P,
      ENNReal.ofReal (max
        (f n (Function.update (fun j => Z n j ω) i (Z' n i ω)) - X ω) 0) ≤
          ENNReal.ofReal c * m n i ω) :
    Var[X; P] = 0 ∧ ∀ᵐ ω ∂P, X ω = ∫ η, X η ∂P := by
  have hX : MemLp X 2 P := memLp_of_bounded hXbound hXm 2
  have hX0 : ∀ᵐ ω ∂P, 0 ≤ X ω := hXbound.mono fun _ h => h.1
  have hvar : ∀ n, Var[X; P] ≤ c ^ 2 * ∫ ω, X ω * U n ω ∂P := fun n =>
    variance_le_of_cell_resampling (hZ n) (hZ' n) (hind n) (hlaw n) (hf n)
      hX (hfactor n) hX0 (hU n) (hUbound n) (m n) (htotal n) (hbound n) hc
      (hresample n)
  have hzero := Lit.variance_eq_zero_of_dominated_influences hX hX0 hU hUbound hUlim hvar
  exact ⟨hzero, ae_eq_integral_of_variance_eq_zero hX hzero⟩

/-- The measurable countable ball supremum in SV-15.5 supplies precisely the
nonnegative dominated envelopes and pointwise limit used in the variance proof.
Only the countably many ball evaluations are required to be measurable. -/
theorem small_ball_envelope_properties
    {Ω S ι : Type*} [MeasurableSpace Ω]
    [MetricSpace S] [MeasurableSpace S] [BorelSpace S] [Countable ι]
    {P : Measure Ω} (μ : Ω → Measure S) (X : Ω → ℝ)
    (z : ι → S) (r : ℕ → ℝ) (hr : Tendsto r atTop (𝓝 0))
    (hmeas : ∀ n i, Measurable fun ω => μ ω (Metric.ball (z i) (r n)))
    (hX0 : ∀ᵐ ω ∂P, 0 ≤ X ω)
    (htotal : ∀ᵐ ω ∂P, μ ω Set.univ = ENNReal.ofReal (X ω))
    (hgeometry : ∀ᵐ ω ∂P, IsFiniteMeasure (μ ω) ∧ NullSingletonClass (μ ω) ∧
      ∃ K : Set S, IsCompact K ∧ μ ω Kᶜ = 0) :
    (∀ n, Measurable fun ω => (⨆ i, μ ω (Metric.ball (z i) (r n))).toReal) ∧
    (∀ n, ∀ᵐ ω ∂P,
      0 ≤ (⨆ i, μ ω (Metric.ball (z i) (r n))).toReal ∧
      (⨆ i, μ ω (Metric.ball (z i) (r n))).toReal ≤ X ω) ∧
    (∀ᵐ ω ∂P, Tendsto
      (fun n => (⨆ i, μ ω (Metric.ball (z i) (r n))).toReal) atTop (𝓝 0)) := by
  refine ⟨fun n => (Measurable.iSup (hmeas n)).ennreal_toReal, ?_, ?_⟩
  · intro n
    filter_upwards [hX0, htotal] with ω hx ht
    refine ⟨ENNReal.toReal_nonneg, ?_⟩
    have hle : (⨆ i, μ ω (Metric.ball (z i) (r n))) ≤ μ ω Set.univ :=
      iSup_le fun i => measure_mono (Set.subset_univ _)
    have hfin : μ ω Set.univ ≠ ∞ := by rw [ht]; exact ENNReal.ofReal_ne_top
    have hreal := ENNReal.toReal_mono hfin hle
    simpa only [ht, ENNReal.toReal_ofReal hx] using hreal
  · filter_upwards [hgeometry] with ω hω
    obtain ⟨hfin, hna, K, hK, houtside⟩ := hω
    have : IsFiniteMeasure (μ ω) := hfin
    have : NullSingletonClass (μ ω) := hna
    have hlim := small_ball_iSup_tendsto_zero (μ ω) K hK houtside z r hr
    simpa only [ENNReal.toReal_zero, Function.comp_def] using
      (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp hlim

/-- The full generic one-fiber SV-15.5 calculation for actual occupation
measures and cells. The geometric reconstruction and resampling hypotheses are
exactly the conclusions to be supplied by SV-15.4. No unconditional moment is used. -/
theorem occupation_cell_resampling_forces_constancy
    {Ω S ι : Type*} [MeasurableSpace Ω]
    [MetricSpace S] [MeasurableSpace S] [BorelSpace S] [Countable ι]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {E : ℕ → Type*} [∀ i, MeasurableSpace (E i)]
    {Z Z' : ℕ → ∀ i, Ω → E i}
    (hZ : ∀ n i, Measurable (Z n i)) (hZ' : ∀ n i, Measurable (Z' n i))
    (hind : ∀ n, iIndep (LQGMetric.esCopySigma (Z n) (Z' n)) P)
    (hlaw : ∀ n i, P.map (Z' n i) = P.map (Z n i))
    {f : ℕ → (∀ i, E i) → ℝ} (hf : ∀ n, Measurable (f n))
    {X : Ω → ℝ} (hXm : AEStronglyMeasurable X P)
    {B : ℝ} (hXbound : ∀ᵐ ω ∂P, X ω ∈ Set.Icc 0 B)
    (hfactor : ∀ n, X =ᵐ[P] fun ω => f n (fun i => Z n i ω))
    (μ : Ω → Measure S)
    (htotal : ∀ᵐ ω ∂P, μ ω Set.univ = ENNReal.ofReal (X ω))
    (hgeometry : ∀ᵐ ω ∂P, IsFiniteMeasure (μ ω) ∧ NullSingletonClass (μ ω) ∧
      ∃ K : Set S, IsCompact K ∧ μ ω Kᶜ = 0)
    (z : ι → S) (r : ℕ → ℝ) (hr : Tendsto r atTop (𝓝 0))
    (hmeas : ∀ n j, Measurable fun ω => μ ω (Metric.ball (z j) (r n)))
    (cells : ℕ → ℕ → Set S) (hcellmeas : ∀ n i, MeasurableSet (cells n i))
    (hdisj : ∀ n, Pairwise (Function.onFun Disjoint (cells n)))
    (hnull : ∀ n, ∀ᵐ ω ∂P, μ ω (⋃ i, cells n i)ᶜ = 0)
    (hcover : ∀ n i, ∃ j, cells n i ⊆ Metric.ball (z j) (r n))
    {c : ℝ} (hc : 0 ≤ c)
    (hresample : ∀ n i, ∀ᵐ ω ∂P,
      ENNReal.ofReal (max
        (f n (Function.update (fun j => Z n j ω) i (Z' n i ω)) - X ω) 0) ≤
          ENNReal.ofReal c * μ ω (cells n i)) :
    Var[X; P] = 0 ∧ ∀ᵐ ω ∂P, X ω = ∫ η, X η ∂P := by
  let U := fun n ω => (⨆ j, μ ω (Metric.ball (z j) (r n))).toReal
  have hX0 : ∀ᵐ ω ∂P, 0 ≤ X ω := hXbound.mono fun _ h => h.1
  obtain ⟨hUm, hUb, hUl⟩ :=
    small_ball_envelope_properties μ X z r hr hmeas hX0 htotal hgeometry
  apply cell_resampling_forces_constancy hZ hZ' hind hlaw hf hXm hXbound hfactor
    (U := U) (fun n => (hUm n).aestronglyMeasurable) hUb hUl
    (fun n i ω => μ ω (cells n i)) ?_ ?_ hc hresample
  · intro n
    filter_upwards [htotal, hnull n] with ω ht hn
    rw [← measure_iUnion (hdisj n) (hcellmeas n)]
    have hh := measure_add_measure_compl (μ := μ ω) (MeasurableSet.iUnion (hcellmeas n))
    simpa only [hn, add_zero, ht] using hh
  · intro n
    filter_upwards [htotal] with ω ht i
    obtain ⟨j, hj⟩ := hcover n i
    have hle : (⨆ j, μ ω (Metric.ball (z j) (r n))) ≤ μ ω Set.univ :=
      iSup_le fun j => measure_mono (Set.subset_univ _)
    have hfin : (⨆ j, μ ω (Metric.ball (z j) (r n))) ≠ ∞ := by
      apply ne_of_lt
      exact lt_of_le_of_lt hle (by rw [ht]; exact ENNReal.ofReal_lt_top)
    change μ ω (cells n i) ≤ ENNReal.ofReal
      ((⨆ j, μ ω (Metric.ball (z j) (r n))).toReal)
    rw [ENNReal.ofReal_toReal hfin]
    exact (measure_mono hj : μ ω (cells n i) ≤ μ ω (Metric.ball (z j) (r n))).trans
      (le_iSup (fun j => μ ω (Metric.ball (z j) (r n))) j)

end PositiveQMetric.S15
