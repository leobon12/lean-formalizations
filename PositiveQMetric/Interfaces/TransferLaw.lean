import PositiveQMetric.Appendix.A12Field
import PositiveQMetric.Field.Mollifier
import Mathlib.MeasureTheory.Measure.HasOuterApproxClosed
import Mathlib.MeasureTheory.Measure.Regular
import Mathlib.MeasureTheory.Integral.Indicator
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Probability.Kernel.CondDistrib

/-!
# XFER-1: measure-theoretic core of the enhanced-limit projection (assembly note 7)

Three general facts, independent of the random-metric setting.

* **Field stability** (`xfer_tendsto_symmDiff_of_ae_tendsto`,
  `xfer_tendsto_symmDiff_of_pairings`). If random elements `X n → X₀` almost surely, all with
  the same law, then `P(X n ∈ A ∆ X₀ ∈ A) → 0` for EVERY measurable `A`. For a pseudo-metrizable
  Borel space this uses inner closed / outer open regularity of the common law; for
  distributions with the cylinder σ-field, a.s. convergence of all test pairings suffices,
  through A.1's countable generating test coordinates (`lemmaA1_countable_test_coordinates`).
  No topology on the distribution space is used.
* **Uniqueness of the joint limit law** (`xfer_map_prod_eq_of_stable`). Two couplings whose
  prelimit pairs `(X n, Y n)` have the same joint law for every `n`, whose first coordinates
  are field-stable and whose second coordinates converge almost surely in a pseudo-metrizable
  Borel space have the same joint limit law of `(X₀, Y₀)`.
* **Disintegration transfer** (`xfer_ae_map_of_standardBorel`). On a standard Borel
  probability space, an almost-sure property of `g ω` holds almost everywhere for the image
  law `P.map g`, for an ARBITRARY (not necessarily measurable) property: the conditional
  law of `ω` given `g ω = x` (Mathlib's `condDistrib`) is concentrated on the fibre.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory TopologicalSpace
open scoped ENNReal NNReal symmDiff BoundedContinuousFunction

namespace PositiveQMetric.Interfaces

/-! ## Field stability -/

/-- If `X n → X₀` almost surely in a pseudo-metrizable Borel space and all laws agree, then
`P(X n ∈ B ∆ X₀ ∈ B) → 0` for every Borel set `B`. -/
theorem xfer_tendsto_symmDiff_of_ae_tendsto {Ω Y : Type*} [MeasurableSpace Ω]
    [TopologicalSpace Y] [PseudoMetrizableSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    (P : Measure Ω) [IsFiniteMeasure P] (X : ℕ → Ω → Y) (X₀ : Ω → Y)
    (hX : ∀ n, Measurable (X n)) (hX₀ : Measurable X₀)
    (hlaw : ∀ n, P.map (X n) = P.map X₀)
    (hconv : ∀ᵐ ω ∂P, Tendsto (fun n => X n ω) atTop (𝓝 (X₀ ω)))
    {B : Set Y} (hB : MeasurableSet B) :
    Tendsto (fun n => P ((X n ⁻¹' B) ∆ (X₀ ⁻¹' B))) atTop (𝓝 0) := by
  set μ : Measure Y := P.map X₀ with hμ
  have hμfin : IsFiniteMeasure μ := by rw [hμ]; infer_instance
  rw [ENNReal.tendsto_nhds_zero]
  intro e he
  set δ : ℝ≥0∞ := e / 8 with hδ
  have hδ0 : δ ≠ 0 := (ENNReal.div_pos he.ne' (by norm_num)).ne'
  obtain ⟨F, hFB, hFc, hF⟩ := hB.exists_isClosed_sdiff_lt (μ := μ) (measure_ne_top μ B) hδ0
  obtain ⟨U, hBU, hUo, -, hU⟩ := hB.exists_isOpen_sdiff_lt (μ := μ) (measure_ne_top μ B) hδ0
  have hFm : MeasurableSet F := hFc.measurableSet
  have hUm : MeasurableSet U := hUo.measurableSet
  -- the two vanishing events
  let E : ℕ → Set Ω := fun n =>
    {ω | X n ω ∈ F ∧ X₀ ω ∉ U} ∪ {ω | X₀ ω ∈ F ∧ X n ω ∉ U}
  have hEm : ∀ n, MeasurableSet (E n) := fun n =>
    (((hX n) hFm).inter (hX₀ hUm).compl).union ((hX₀ hFm).inter ((hX n) hUm).compl)
  have hEae : ∀ᵐ ω ∂P, ∀ᶠ n in atTop, ω ∈ E n ↔ ω ∈ (∅ : Set Ω) := by
    filter_upwards [hconv] with ω hω
    have h1 : ∀ᶠ n in atTop, ¬ (X n ω ∈ F ∧ X₀ ω ∉ U) := by
      by_cases hx : X₀ ω ∈ U
      · exact Eventually.of_forall fun n h => h.2 hx
      · have hxF : X₀ ω ∉ F := fun h => hx (hBU (hFB h))
        filter_upwards [hω.eventually (hFc.isOpen_compl.mem_nhds hxF)] with n hn h
        exact hn h.1
    have h2 : ∀ᶠ n in atTop, ¬ (X₀ ω ∈ F ∧ X n ω ∉ U) := by
      by_cases hx : X₀ ω ∈ F
      · filter_upwards [hω.eventually (hUo.mem_nhds (hBU (hFB hx)))] with n hn h
        exact h.2 hn
      · exact Eventually.of_forall fun n h => hx h.1
    filter_upwards [h1, h2] with n hn1 hn2
    simp only [mem_empty_iff_false, iff_false]
    rintro (h | h)
    · exact hn1 h
    · exact hn2 h
  have hElim : Tendsto (fun n => P (E n)) atTop (𝓝 0) := by
    have := tendsto_measure_of_ae_tendsto_indicator_of_isFiniteMeasure (μ := P) atTop
      MeasurableSet.empty hEm hEae
    simpa using this
  have hEev : ∀ᶠ n in atTop, P (E n) ≤ 4 * δ := by
    have h4 : (0 : ℝ≥0∞) < 4 * δ := by
      rw [ENNReal.mul_pos_iff]; exact ⟨by norm_num, pos_iff_ne_zero.mpr hδ0⟩
    exact (hElim.eventually (gt_mem_nhds h4)).mono fun _ h => h.le
  filter_upwards [hEev] with n hn
  -- the four regularity terms
  have hmapX : ∀ S : Set Y, MeasurableSet S → P (X n ⁻¹' S) = μ S := fun S hS => by
    rw [← Measure.map_apply (hX n) hS, hlaw n]
  have hmapX₀ : ∀ S : Set Y, MeasurableSet S → P (X₀ ⁻¹' S) = μ S := fun S hS => by
    rw [hμ, Measure.map_apply hX₀ hS]
  have hsub : (X n ⁻¹' B) ∆ (X₀ ⁻¹' B) ⊆
      ((X n ⁻¹' (B \ F) ∪ X₀ ⁻¹' (B \ F)) ∪ (X n ⁻¹' (U \ B) ∪ X₀ ⁻¹' (U \ B))) ∪ E n := by
    intro ω hω
    rcases Set.mem_symmDiff.mp hω with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · simp only [mem_preimage] at h1 h2
      by_cases hF1 : X n ω ∈ F
      · by_cases hU1 : X₀ ω ∈ U
        · exact Or.inl (Or.inr (Or.inr ⟨hU1, h2⟩))
        · exact Or.inr (Or.inl ⟨hF1, hU1⟩)
      · exact Or.inl (Or.inl (Or.inl ⟨h1, hF1⟩))
    · simp only [mem_preimage] at h1 h2
      by_cases hF1 : X₀ ω ∈ F
      · by_cases hU1 : X n ω ∈ U
        · exact Or.inl (Or.inr (Or.inl ⟨hU1, h2⟩))
        · exact Or.inr (Or.inr ⟨hF1, hU1⟩)
      · exact Or.inl (Or.inl (Or.inr ⟨h1, hF1⟩))
  have hBF : MeasurableSet (B \ F) := hB.diff hFm
  have hUB : MeasurableSet (U \ B) := hUm.diff hB
  calc P ((X n ⁻¹' B) ∆ (X₀ ⁻¹' B))
      ≤ P (((X n ⁻¹' (B \ F) ∪ X₀ ⁻¹' (B \ F)) ∪ (X n ⁻¹' (U \ B) ∪ X₀ ⁻¹' (U \ B))) ∪ E n) :=
        measure_mono hsub
    _ ≤ ((P (X n ⁻¹' (B \ F)) + P (X₀ ⁻¹' (B \ F))) +
          (P (X n ⁻¹' (U \ B)) + P (X₀ ⁻¹' (U \ B)))) + P (E n) := by
        refine (measure_union_le _ _).trans (add_le_add_left ?_ _)
        refine (measure_union_le _ _).trans (add_le_add (measure_union_le _ _)
          (measure_union_le _ _))
    _ = ((μ (B \ F) + μ (B \ F)) + (μ (U \ B) + μ (U \ B))) + P (E n) := by
        rw [hmapX _ hBF, hmapX₀ _ hBF, hmapX _ hUB, hmapX₀ _ hUB]
    _ ≤ ((δ + δ) + (δ + δ)) + 4 * δ := by
        gcongr
    _ = e := by
        have : ((δ + δ) + (δ + δ)) + 4 * δ = 8 * δ := by ring
        rw [this, hδ, ENNReal.mul_div_cancel (by norm_num) (by norm_num)]

/-- Distributions with the cylinder σ-field: almost-sure convergence of every test pairing and
equality of all laws give `P(X n ∈ A ∆ X₀ ∈ A) → 0` for every measurable `A`. A.1's countable
generating test coordinates reduce this to the Polish product `ℕ × ℕ → ℝ`. -/
theorem xfer_tendsto_symmDiff_of_pairings {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsFiniteMeasure P] (X : ℕ → Ω → Distribution d) (X₀ : Ω → Distribution d)
    (hX : ∀ n, Measurable (X n)) (hX₀ : Measurable X₀)
    (hlaw : ∀ n, P.map (X n) = P.map X₀)
    (hconv : ∀ᵐ ω ∂P, ∀ ψ : Test d, Tendsto (fun n => X n ω ψ) atTop (𝓝 (X₀ ω ψ)))
    {A : Set (Distribution d)} (hA : MeasurableSet A) :
    Tendsto (fun n => P ((X n ⁻¹' A) ∆ (X₀ ⁻¹' A))) atTop (𝓝 0) := by
  let T : Distribution d → (ℕ × ℕ → ℝ) := fun h j =>
    h (HigherDimLQGMetric.distGen (⊤ : TopologicalSpace.Opens (HigherDimLFPP.Rd d)) j)
  have hcomap := (Appendix.lemmaA1_countable_test_coordinates
    (⊤ : TopologicalSpace.Opens (HigherDimLFPP.Rd d))).1
  have hT : Measurable T := by
    intro s hs
    change MeasurableSet[HigherDimLQGMetric.DistOn.measurableSpace _] _
    rw [hcomap]
    exact ⟨s, hs, rfl⟩
  have hA' : MeasurableSet[MeasurableSpace.comap T MeasurableSpace.pi] A := by
    have : MeasurableSet[HigherDimLQGMetric.DistOn.measurableSpace _] A := hA
    rwa [hcomap] at this
  obtain ⟨B, hB, rfl⟩ := hA'
  have hmain := xfer_tendsto_symmDiff_of_ae_tendsto P (fun n ω => T (X n ω)) (fun ω => T (X₀ ω))
    (fun n => hT.comp (hX n)) (hT.comp hX₀)
    (fun n => by
      change Measure.map (T ∘ X n) P = Measure.map (T ∘ X₀) P
      rw [← Measure.map_map hT (hX n), ← Measure.map_map hT hX₀, hlaw n])
    (hconv.mono fun ω hω => tendsto_pi_nhds.mpr fun j => hω _) hB
  exact hmain

/-! ## Uniqueness of the joint limit law -/

/-- The prelimit integral of `1_A(X n) f(Y n)` converges to that of `1_A(X₀) f(Y₀)`, for a
field-stable first coordinate and an almost surely convergent second coordinate. -/
theorem xfer_tendsto_integral_indicator {Ω S E : Type*} [MeasurableSpace Ω] [MeasurableSpace S]
    [TopologicalSpace E] [MeasurableSpace E] [OpensMeasurableSpace E]
    (P : Measure Ω) [IsFiniteMeasure P] (X : ℕ → Ω → S) (X₀ : Ω → S) (Y : ℕ → Ω → E) (Y₀ : Ω → E)
    (hX : ∀ n, Measurable (X n)) (hX₀ : Measurable X₀) (hY : ∀ n, Measurable (Y n))
    (_hY₀ : Measurable Y₀)
    {A : Set S} (hA : MeasurableSet A)
    (hstab : Tendsto (fun n => P ((X n ⁻¹' A) ∆ (X₀ ⁻¹' A))) atTop (𝓝 0))
    (hconv : ∀ᵐ ω ∂P, Tendsto (fun n => Y n ω) atTop (𝓝 (Y₀ ω))) (f : E →ᵇ ℝ) :
    Tendsto (fun n => ∫ ω, (X n ⁻¹' A).indicator (fun ω => f (Y n ω)) ω ∂P) atTop
      (𝓝 (∫ ω, (X₀ ⁻¹' A).indicator (fun ω => f (Y₀ ω)) ω ∂P)) := by
  -- the comparison sequence with the limiting first coordinate
  have hb : Tendsto (fun n => ∫ ω, (X₀ ⁻¹' A).indicator (fun ω => f (Y n ω)) ω ∂P) atTop
      (𝓝 (∫ ω, (X₀ ⁻¹' A).indicator (fun ω => f (Y₀ ω)) ω ∂P)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => ‖f‖) (fun n => ?_)
      (integrable_const _) (fun n => Eventually.of_forall fun ω => ?_) ?_
    · exact ((f.continuous.measurable.comp (hY n)).indicator (hX₀ hA)).aestronglyMeasurable
    · by_cases hω : ω ∈ X₀ ⁻¹' A
      · rw [indicator_of_mem hω]; exact f.norm_coe_le_norm _
      · rw [indicator_of_notMem hω, norm_zero]; exact norm_nonneg _
    · filter_upwards [hconv] with ω hω
      by_cases hωA : ω ∈ X₀ ⁻¹' A
      · simp only [indicator_of_mem hωA]
        exact (f.continuous.tendsto _).comp hω
      · simp only [indicator_of_notMem hωA]
        exact tendsto_const_nhds
  -- the difference is controlled by the mismatch probability
  have hdiff : ∀ n, dist (∫ ω, (X n ⁻¹' A).indicator (fun ω => f (Y n ω)) ω ∂P)
      (∫ ω, (X₀ ⁻¹' A).indicator (fun ω => f (Y n ω)) ω ∂P) ≤
        ‖f‖ * (P ((X n ⁻¹' A) ∆ (X₀ ⁻¹' A))).toReal := by
    intro n
    have hi1 : Integrable (fun ω => (X n ⁻¹' A).indicator (fun ω => f (Y n ω)) ω) P := by
      refine Integrable.indicator ?_ (hX n hA)
      exact (integrable_const ‖f‖).mono'
        (f.continuous.measurable.comp (hY n)).aestronglyMeasurable
        (Eventually.of_forall fun ω => f.norm_coe_le_norm _)
    have hi2 : Integrable (fun ω => (X₀ ⁻¹' A).indicator (fun ω => f (Y n ω)) ω) P := by
      refine Integrable.indicator ?_ (hX₀ hA)
      exact (integrable_const ‖f‖).mono'
        (f.continuous.measurable.comp (hY n)).aestronglyMeasurable
        (Eventually.of_forall fun ω => f.norm_coe_le_norm _)
    have hsm : MeasurableSet ((X n ⁻¹' A) ∆ (X₀ ⁻¹' A)) := (hX n hA).symmDiff (hX₀ hA)
    rw [dist_eq_norm, ← integral_sub hi1 hi2]
    calc ‖∫ ω, ((X n ⁻¹' A).indicator (fun ω => f (Y n ω)) ω -
            (X₀ ⁻¹' A).indicator (fun ω => f (Y n ω)) ω) ∂P‖
        ≤ ∫ ω, ((X n ⁻¹' A) ∆ (X₀ ⁻¹' A)).indicator (fun _ => ‖f‖) ω ∂P := by
          refine norm_integral_le_of_norm_le ((integrable_const ‖f‖).indicator hsm)
            (Eventually.of_forall fun ω => ?_)
          by_cases h1 : ω ∈ X n ⁻¹' A <;> by_cases h2 : ω ∈ X₀ ⁻¹' A
          · rw [indicator_of_mem h1, indicator_of_mem h2, sub_self, norm_zero]
            exact indicator_nonneg (fun _ _ => norm_nonneg _) _
          · rw [indicator_of_mem h1, indicator_of_notMem h2, sub_zero,
              indicator_of_mem (Set.mem_symmDiff.mpr (Or.inl ⟨h1, h2⟩))]
            exact f.norm_coe_le_norm _
          · rw [indicator_of_notMem h1, indicator_of_mem h2, zero_sub, norm_neg,
              indicator_of_mem (Set.mem_symmDiff.mpr (Or.inr ⟨h2, h1⟩))]
            exact f.norm_coe_le_norm _
          · rw [indicator_of_notMem h1, indicator_of_notMem h2, sub_self, norm_zero]
            exact indicator_nonneg (fun _ _ => norm_nonneg _) _
      _ = ‖f‖ * (P ((X n ⁻¹' A) ∆ (X₀ ⁻¹' A))).toReal := by
          rw [integral_indicator_const _ hsm, smul_eq_mul, mul_comm, measureReal_def]
  have hsmall : Tendsto (fun n => ‖f‖ * (P ((X n ⁻¹' A) ∆ (X₀ ⁻¹' A))).toReal) atTop (𝓝 0) := by
    have := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hstab
    simpa using this.const_mul ‖f‖
  exact tendsto_of_tendsto_of_dist hb (squeeze_zero (fun n => dist_nonneg)
    (fun n => (dist_comm _ _).le.trans (hdiff n)) hsmall) |>.congr' (Eventually.of_forall
      fun _ => rfl)

/-- The restricted image law integrates `f` as the indicator integral. -/
theorem xfer_integral_map_restrict {Ω S E : Type*} [MeasurableSpace Ω] [MeasurableSpace S]
    [TopologicalSpace E] [MeasurableSpace E] [OpensMeasurableSpace E]
    (P : Measure Ω) (X : Ω → S) (Y : Ω → E) (hX : Measurable X) (hY : Measurable Y)
    {A : Set S} (hA : MeasurableSet A) (f : E →ᵇ ℝ) :
    ∫ x, f x ∂((P.restrict (X ⁻¹' A)).map Y) =
      ∫ ω, (X ⁻¹' A).indicator (fun ω => f (Y ω)) ω ∂P := by
  rw [integral_map hY.aemeasurable f.continuous.aestronglyMeasurable,
    integral_indicator (hX hA)]

/-- The indicator integral depends only on the joint law of `(X, Y)`. -/
theorem xfer_integral_indicator_eq_map {Ω S E : Type*} [MeasurableSpace Ω] [MeasurableSpace S]
    [TopologicalSpace E] [MeasurableSpace E] [OpensMeasurableSpace E]
    (P : Measure Ω) (X : Ω → S) (Y : Ω → E) (hX : Measurable X) (hY : Measurable Y)
    {A : Set S} (hA : MeasurableSet A) (f : E →ᵇ ℝ) :
    ∫ ω, (X ⁻¹' A).indicator (fun ω => f (Y ω)) ω ∂P =
      ∫ z, ({z : S × E | z.1 ∈ A}).indicator (fun z => f z.2) z ∂(P.map (fun ω => (X ω, Y ω))) := by
  have hG : Measurable fun z : S × E => ({z : S × E | z.1 ∈ A}).indicator (fun z => f z.2) z :=
    (f.continuous.measurable.comp measurable_snd).indicator (measurable_fst hA)
  rw [integral_map (hX.prodMk hY).aemeasurable hG.aestronglyMeasurable]
  rfl

/-- A rectangle under the joint law is a set under the restricted image law. -/
theorem xfer_map_prod_rect {Ω S E : Type*} [MeasurableSpace Ω] [MeasurableSpace S]
    [MeasurableSpace E] (P : Measure Ω) (X : Ω → S) (Y : Ω → E) (hX : Measurable X)
    (hY : Measurable Y) {A : Set S} (hA : MeasurableSet A) {B : Set E} (hB : MeasurableSet B) :
    P.map (fun ω => (X ω, Y ω)) (A ×ˢ B) = ((P.restrict (X ⁻¹' A)).map Y) B := by
  rw [Measure.map_apply (hX.prodMk hY) (hA.prod hB), Measure.map_apply hY hB,
    Measure.restrict_apply (hY hB), mk_preimage_prod, inter_comm]

/-- **Uniqueness of the joint limit law.** Two couplings with the same joint law of
`(X n, Y n)` for every `n`, field-stable first coordinates and almost surely convergent second
coordinates (in a pseudo-metrizable Borel space) have the same joint law of `(X₀, Y₀)`. -/
theorem xfer_map_prod_eq_of_stable {Ω₁ Ω₂ S E : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    [MeasurableSpace S] [TopologicalSpace E] [PseudoMetrizableSpace E] [MeasurableSpace E]
    [BorelSpace E]
    (P₁ : Measure Ω₁) [IsProbabilityMeasure P₁] (P₂ : Measure Ω₂) [IsProbabilityMeasure P₂]
    (X₁ : ℕ → Ω₁ → S) (X₁₀ : Ω₁ → S) (Y₁ : ℕ → Ω₁ → E) (Y₁₀ : Ω₁ → E)
    (X₂ : ℕ → Ω₂ → S) (X₂₀ : Ω₂ → S) (Y₂ : ℕ → Ω₂ → E) (Y₂₀ : Ω₂ → E)
    (hX₁ : ∀ n, Measurable (X₁ n)) (hX₁₀ : Measurable X₁₀) (hY₁ : ∀ n, Measurable (Y₁ n))
    (hY₁₀ : Measurable Y₁₀)
    (hX₂ : ∀ n, Measurable (X₂ n)) (hX₂₀ : Measurable X₂₀) (hY₂ : ∀ n, Measurable (Y₂ n))
    (hY₂₀ : Measurable Y₂₀)
    (hstab₁ : ∀ A : Set S, MeasurableSet A →
      Tendsto (fun n => P₁ ((X₁ n ⁻¹' A) ∆ (X₁₀ ⁻¹' A))) atTop (𝓝 0))
    (hstab₂ : ∀ A : Set S, MeasurableSet A →
      Tendsto (fun n => P₂ ((X₂ n ⁻¹' A) ∆ (X₂₀ ⁻¹' A))) atTop (𝓝 0))
    (hconv₁ : ∀ᵐ ω ∂P₁, Tendsto (fun n => Y₁ n ω) atTop (𝓝 (Y₁₀ ω)))
    (hconv₂ : ∀ᵐ ω ∂P₂, Tendsto (fun n => Y₂ n ω) atTop (𝓝 (Y₂₀ ω)))
    (hlaw : ∀ n, P₁.map (fun ω => (X₁ n ω, Y₁ n ω)) = P₂.map (fun ω => (X₂ n ω, Y₂ n ω))) :
    P₁.map (fun ω => (X₁₀ ω, Y₁₀ ω)) = P₂.map (fun ω => (X₂₀ ω, Y₂₀ ω)) := by
  -- agreement on measurable rectangles
  have hrect : ∀ A : Set S, MeasurableSet A → ∀ B : Set E, MeasurableSet B →
      P₁.map (fun ω => (X₁₀ ω, Y₁₀ ω)) (A ×ˢ B) = P₂.map (fun ω => (X₂₀ ω, Y₂₀ ω)) (A ×ˢ B) := by
    intro A hA B hB
    -- the restricted image laws on `E`
    let m₁ : Measure E := (P₁.restrict (X₁₀ ⁻¹' A)).map Y₁₀
    let m₂ : Measure E := (P₂.restrict (X₂₀ ⁻¹' A)).map Y₂₀
    have hm : m₁ = m₂ := by
      apply ext_of_forall_integral_eq_of_IsFiniteMeasure
      intro f
      rw [xfer_integral_map_restrict P₁ X₁₀ Y₁₀ hX₁₀ hY₁₀ hA f,
        xfer_integral_map_restrict P₂ X₂₀ Y₂₀ hX₂₀ hY₂₀ hA f]
      have h₁ := xfer_tendsto_integral_indicator P₁ X₁ X₁₀ Y₁ Y₁₀ hX₁ hX₁₀ hY₁ hY₁₀ hA
        (hstab₁ A hA) hconv₁ f
      have h₂ := xfer_tendsto_integral_indicator P₂ X₂ X₂₀ Y₂ Y₂₀ hX₂ hX₂₀ hY₂ hY₂₀ hA
        (hstab₂ A hA) hconv₂ f
      -- the prelimit integrals agree
      have heq : ∀ n, ∫ ω, (X₁ n ⁻¹' A).indicator (fun ω => f (Y₁ n ω)) ω ∂P₁ =
          ∫ ω, (X₂ n ⁻¹' A).indicator (fun ω => f (Y₂ n ω)) ω ∂P₂ := by
        intro n
        rw [xfer_integral_indicator_eq_map P₁ (X₁ n) (Y₁ n) (hX₁ n) (hY₁ n) hA f,
          xfer_integral_indicator_eq_map P₂ (X₂ n) (Y₂ n) (hX₂ n) (hY₂ n) hA f, hlaw n]
      simp_rw [heq] at h₁
      exact tendsto_nhds_unique h₁ h₂
    rw [xfer_map_prod_rect P₁ X₁₀ Y₁₀ hX₁₀ hY₁₀ hA hB,
      xfer_map_prod_rect P₂ X₂₀ Y₂₀ hX₂₀ hY₂₀ hA hB]
    exact congrArg (fun m : Measure E => m B) hm
  -- rectangles generate the product σ-field
  refine ext_of_generate_finite _ generateFrom_prod.symm isPiSystem_prod ?_ ?_
  · rintro _ ⟨A, hA, B, hB, rfl⟩
    exact hrect A hA B hB
  · rw [Measure.map_apply (hX₁₀.prodMk hY₁₀) MeasurableSet.univ,
      Measure.map_apply (hX₂₀.prodMk hY₂₀) MeasurableSet.univ]
    simp

/-! ## Transfer of an arbitrary almost-sure property through a standard Borel space -/

/-- On a standard Borel space, an almost-sure property of `g ω` holds almost everywhere for
the image law, with no measurability assumption on the property. Proof: disintegrate `P` along
`g` (`condDistrib`); almost every conditional law lives on the fibre `{g = x}` and avoids a
measurable null set containing the bad outcomes, so the fibre has a good point. -/
theorem xfer_ae_map_of_standardBorel {Ω X : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω]
    [Nonempty Ω] [MeasurableSpace X] [MeasurableEq X]
    (P : Measure Ω) [IsFiniteMeasure P] {g : Ω → X} (hg : Measurable g) {Q : X → Prop}
    (hQ : ∀ᵐ ω ∂P, Q (g ω)) : ∀ᵐ x ∂P.map g, Q x := by
  obtain ⟨N, hNsub, hNm, hN0⟩ := exists_measurable_superset_of_null (ae_iff.mp hQ)
  have hcomp := compProd_map_condDistrib (μ := P) (Y := (id : Ω → Ω)) hg.aemeasurable
    aemeasurable_id
  have hS : ∀ᵐ z ∂(P.map g) ⊗ₘ condDistrib id g P, z.1 = g z.2 ∧ z.2 ∉ N := by
    rw [hcomp]
    have hmeas : MeasurableSet {z : X × Ω | z.1 = g z.2 ∧ z.2 ∉ N} :=
      (measurableSet_eq_fun measurable_fst (hg.comp measurable_snd)).inter
        (measurable_snd hNm.compl)
    rw [ae_map_iff (hg.prodMk measurable_id).aemeasurable hmeas]
    filter_upwards [measure_eq_zero_iff_ae_notMem.mp hN0] with ω hω
    exact ⟨rfl, hω⟩
  filter_upwards [Measure.ae_ae_of_ae_compProd hS] with x hx
  obtain ⟨ω, hω1, hω2⟩ := hx.exists
  have : Q (g ω) := by
    by_contra hc
    exact hω2 (hNsub hc)
  rwa [← hω1] at this

end PositiveQMetric.Interfaces

#print axioms PositiveQMetric.Interfaces.xfer_tendsto_symmDiff_of_ae_tendsto
#print axioms PositiveQMetric.Interfaces.xfer_tendsto_symmDiff_of_pairings
#print axioms PositiveQMetric.Interfaces.xfer_tendsto_integral_indicator
#print axioms PositiveQMetric.Interfaces.xfer_map_prod_eq_of_stable
#print axioms PositiveQMetric.Interfaces.xfer_ae_map_of_standardBorel
