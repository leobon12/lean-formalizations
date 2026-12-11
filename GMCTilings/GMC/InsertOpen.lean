import GMCTilings.GMC.InsertBC

/-!
# (4.b), (4.c) on bounded open sets

Monotone convergence along cutoffs `ψ_k ↑ 1_U` in `IsCovField.lintegral_bc_gmc`, `IsCovField.lintegral_bc_gmc_mul`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Filter Topology Set Metric
open scoped ENNReal NNReal BoundedContinuousFunction

namespace GMCTilings

open HigherDimLQGMetric
open HigherDimLFPP (Rd)

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {h : Ω → DistRd d}

/-- Cutoffs increasing to the indicator of a bounded open set. -/
theorem exists_cutoff_seq (hd : 1 ≤ d) {U : Set (Rd d)} (hU : IsOpen U) (hUb : Bornology.IsBounded U) :
    ∃ ψ : ℕ → Rd d → ℝ, (∀ k, Continuous (ψ k)) ∧ (∀ k, HasCompactSupport (ψ k)) ∧ (∀ k x, 0 ≤ ψ k x) ∧ (∀ x, Monotone fun k => ψ k x) ∧
      ∀ x, Tendsto (fun k => ENNReal.ofReal (ψ k x)) atTop (𝓝 (U.indicator 1 x)) := by
  have hUc : (Uᶜ).Nonempty := by
    have : Nontrivial (Rd d) := by
      have : NeZero d := ⟨by omega⟩
      infer_instance
    obtain ⟨R, hR⟩ := hUb.subset_closedBall (0 : Rd d)
    obtain ⟨x, hx⟩ := NormedSpace.exists_lt_norm ℝ (Rd d) R
    exact ⟨x, fun hxU => absurd (by simpa using hR hxU) (not_le.2 hx)⟩
  let f : ℕ → Rd d → ℝ := fun k x => min 1 (((k : ℝ) + 1) * Metric.infDist x Uᶜ)
  have hfsupp : ∀ k x, x ∉ U → f k x = 0 := by
    intro k x hx
    have : Metric.infDist x Uᶜ = 0 := Metric.infDist_zero_of_mem hx
    simp [f, this]
  refine ⟨f, fun k => continuous_const.min (continuous_const.mul (Metric.continuous_infDist_pt _)), fun k => ?_,
    fun k x => le_min zero_le_one (mul_nonneg (by positivity) Metric.infDist_nonneg), fun x i j hij => ?_, fun x => ?_⟩
  · refine HasCompactSupport.of_support_subset_isCompact (K := closure U) (hUb.isCompact_closure) ?_
    intro x hx
    by_contra hn
    exact hx (hfsupp k x fun h => hn (subset_closure h))
  · refine min_le_min le_rfl (mul_le_mul_of_nonneg_right ?_ Metric.infDist_nonneg)
    have : (i : ℝ) ≤ j := by exact_mod_cast hij
    linarith
  · by_cases hx : x ∈ U
    · have hpos : 0 < Metric.infDist x Uᶜ := by
        have hcl : IsClosed Uᶜ := hU.isClosed_compl
        exact (hcl.notMem_iff_infDist_pos hUc).1 (by simpa using hx)
      rw [indicator_of_mem hx]
      refine tendsto_const_nhds.congr' ?_
      obtain ⟨N, hN⟩ := exists_nat_gt (Metric.infDist x Uᶜ)⁻¹
      filter_upwards [eventually_ge_atTop N] with k hk
      have h1 : (N : ℝ) ≤ k := by exact_mod_cast hk
      have h2 : 1 ≤ ((k : ℝ) + 1) * Metric.infDist x Uᶜ := by
        rw [inv_lt_iff_one_lt_mul₀ hpos] at hN
        nlinarith
      simp [f, min_eq_left h2]
    · rw [indicator_of_notMem hx]
      simp [hfsupp _ x hx]

/-- The masses along the cutoffs. -/
theorem tendsto_ofReal_integral_cutoff {μ : Measure (Rd d)} [IsLocallyFiniteMeasure μ] {U : Set (Rd d)} (hU : IsOpen U) {ψ : ℕ → Rd d → ℝ}
    (hc : ∀ k, Continuous (ψ k)) (hs : ∀ k, HasCompactSupport (ψ k)) (h0 : ∀ k x, 0 ≤ ψ k x) (hm : ∀ x, Monotone fun k => ψ k x)
    (hl : ∀ x, Tendsto (fun k => ENNReal.ofReal (ψ k x)) atTop (𝓝 (U.indicator 1 x))) :
    Tendsto (fun k => ENNReal.ofReal (∫ x, ψ k x ∂μ)) atTop (𝓝 (μ U)) := by
  have e : ∀ k, ENNReal.ofReal (∫ x, ψ k x ∂μ) = ∫⁻ x, ENNReal.ofReal (ψ k x) ∂μ := fun k =>
    ofReal_integral_eq_lintegral_ofReal ((hc k).integrable_of_hasCompactSupport (hs k)) (ae_of_all _ (h0 k))
  simp_rw [e]
  have hlim := lintegral_tendsto_of_tendsto_of_monotone (μ := μ) (f := fun k x => ENNReal.ofReal (ψ k x)) (F := U.indicator 1)
    (fun k => (hc k).measurable.ennreal_ofReal.aemeasurable) (ae_of_all _ fun x i j hij => ENNReal.ofReal_le_ofReal (hm x hij))
    (ae_of_all _ hl)
  rwa [lintegral_indicator_one hU.measurableSet] at hlim

theorem monotone_integral_cutoff {μ : Measure (Rd d)} [IsLocallyFiniteMeasure μ] {ψ : ℕ → Rd d → ℝ}
    (hc : ∀ k, Continuous (ψ k)) (hs : ∀ k, HasCompactSupport (ψ k)) (hm : ∀ x, Monotone fun k => ψ k x) :
    Monotone fun k => ∫ x, ψ k x ∂μ := fun _ _ hij =>
  integral_mono ((hc _).integrable_of_hasCompactSupport (hs _)) ((hc _).integrable_of_hasCompactSupport (hs _)) fun x => hm x hij

theorem lintegral_bc_ne_top [IsProbabilityMeasure P] {E : Type*} [TopologicalSpace E] (f : E →ᵇ ℝ≥0) (X : Ω → E) :
    ∫⁻ ω, (f (X ω) : ℝ≥0∞) ∂P ≠ ⊤ := by
  have hb : ∫⁻ ω, (f (X ω) : ℝ≥0∞) ∂P ≤ ∫⁻ _, ((nndist f 0 : ℝ≥0) : ℝ≥0∞) ∂P :=
    lintegral_mono fun ω => ENNReal.coe_le_coe.2 (BoundedContinuousFunction.NNReal.upper_bound f (X ω))
  refine ne_top_of_le_ne_top ?_ hb
  simp

/-- **(4.b)** on a bounded open set, for bounded continuous functions of finitely many pairings. -/
theorem IsCovField.lintegral_bc_gmc_open (hd : 3 ≤ d) (hh : IsCovField h P) {β : ℝ} (hβ : β ^ 2 + 2 < d) {J : Type*} [Fintype J] (τ : J → TestRd d)
    (f : (J → ℝ) →ᵇ ℝ≥0) {U : Set (Rd d)} (hU : IsOpen U) (hUb : Bornology.IsBounded U) :
    ∫⁻ ω, (f (fun i => h ω (τ i)) : ℝ≥0∞) * gmc β (h ω) U ∂P =
      ∫⁻ z in U, ENNReal.ofReal (qK β z) * ∫⁻ ω, (f ((fun i => h ω (τ i)) + fun i => β * covLim (τ i) z) : ℝ≥0∞) ∂P := by
  have hd1 : 1 ≤ d := by omega
  have hd2 : 2 ≤ d := by omega
  have := hh.isProb
  have hX : Measurable fun ω => (fun i => h ω (τ i) : J → ℝ) := measurable_pi_iff.2 fun i => hh.measurable_apply (τ i)
  have hfm : Measurable fun x => (f x : ℝ≥0∞) := f.continuous.measurable.coe_nnreal_ennreal
  obtain ⟨ψ, hc, hs, h0, hm, hl⟩ := exists_cutoff_seq hd1 hU hUb
  have hq : Continuous (qK (d := d) β) := by
    unfold qK
    exact Real.continuous_exp.comp (continuous_const.sub (continuous_const.mul (continuous_sphPot hd2)))
  set G : Rd d → ℝ≥0∞ := fun z => ENNReal.ofReal (qK β z) * ∫⁻ ω, (f ((fun i => h ω (τ i)) + fun i => β * covLim (τ i) z) : ℝ≥0∞) ∂P with hG
  have hGm : Measurable G := by
    refine hq.measurable.ennreal_ofReal.mul ?_
    have : Measurable fun q : Rd d × Ω => (f ((fun i => h q.2 (τ i)) + fun i => β * covLim (τ i) q.1) : ℝ≥0∞) := by
      refine hfm.comp ((hX.comp measurable_snd).add (measurable_pi_iff.2 fun i => ?_))
      exact ((continuous_covLim hd2 (τ i)).measurable.comp measurable_fst).const_mul β
    exact this.lintegral_prod_right'
  have hLHS : Tendsto (fun k => ∫⁻ ω, (f (fun i => h ω (τ i)) : ℝ≥0∞) * ENNReal.ofReal (∫ x, ψ k x ∂gmc β (h ω)) ∂P) atTop
      (𝓝 (∫⁻ ω, (f (fun i => h ω (τ i)) : ℝ≥0∞) * gmc β (h ω) U ∂P)) := by
    refine lintegral_tendsto_of_tendsto_of_monotone (fun k => ?_) (ae_of_all _ fun ω i j hij => ?_) (ae_of_all _ fun ω => ?_)
    · exact ((hfm.comp hX).mul (hh.measurable_integral_gmc β (hc k) (hs k)).ennreal_ofReal).aemeasurable
    · have := isLocallyFiniteMeasure_gmc β (h ω)
      exact mul_le_mul' le_rfl (ENNReal.ofReal_le_ofReal (monotone_integral_cutoff hc hs hm hij))
    · have := isLocallyFiniteMeasure_gmc β (h ω)
      exact ENNReal.Tendsto.const_mul (tendsto_ofReal_integral_cutoff hU hc hs h0 hm hl) (Or.inr ENNReal.coe_ne_top)
  have hRHS : Tendsto (fun k => ∫⁻ z, ENNReal.ofReal (ψ k z * qK β z) * ∫⁻ ω, (f ((fun i => h ω (τ i)) + fun i => β * covLim (τ i) z) : ℝ≥0∞) ∂P) atTop
      (𝓝 (∫⁻ z in U, G z)) := by
    have e : ∀ k z, ENNReal.ofReal (ψ k z * qK β z) * ∫⁻ ω, (f ((fun i => h ω (τ i)) + fun i => β * covLim (τ i) z) : ℝ≥0∞) ∂P =
        ENNReal.ofReal (ψ k z) * G z := fun k z => by
      rw [ENNReal.ofReal_mul (h0 k z), mul_assoc]
    simp_rw [e]
    have hlim := lintegral_tendsto_of_tendsto_of_monotone (μ := (volume : Measure (Rd d))) (f := fun k z => ENNReal.ofReal (ψ k z) * G z)
      (F := fun z => U.indicator 1 z * G z) (fun k => ((hc k).measurable.ennreal_ofReal.mul hGm).aemeasurable)
      (ae_of_all _ fun z i j hij => mul_le_mul' (ENNReal.ofReal_le_ofReal (hm z hij)) le_rfl) (ae_of_all _ fun z => ?_)
    · have e2 : ∫⁻ z, U.indicator 1 z * G z = ∫⁻ z in U, G z := by
        rw [← lintegral_indicator hU.measurableSet]
        refine lintegral_congr fun z => ?_
        by_cases hz : z ∈ U
        · simp [hz]
        · simp [hz]
      rwa [e2] at hlim
    · exact ENNReal.Tendsto.mul_const (hl z) (Or.inr (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (lintegral_bc_ne_top f _)))
  refine tendsto_nhds_unique hLHS (hRHS.congr fun k => ?_)
  exact (hh.lintegral_bc_gmc hd hβ τ f (hc k) (hs k) (h0 k)).symm

/-- **(4.c)** on bounded open sets, for bounded continuous functions of finitely many pairings. -/
theorem IsCovField.lintegral_bc_gmc_mul_open (hd : 3 ≤ d) (hh : IsCovField h P) {β : ℝ} (hβ : β ^ 2 + 2 < d) {J : Type*} [Fintype J] (τ : J → TestRd d)
    (f : (J → ℝ) →ᵇ ℝ≥0) {U₁ U₂ : Set (Rd d)} (hU₁ : IsOpen U₁) (hU₁b : Bornology.IsBounded U₁) (hU₂ : IsOpen U₂) (hU₂b : Bornology.IsBounded U₂) :
    ∫⁻ ω, (f (fun i => h ω (τ i)) : ℝ≥0∞) * (gmc β (h ω) U₁ * gmc β (h ω) U₂) ∂P =
      ∫⁻ p in U₁ ×ˢ U₂, ENNReal.ofReal (q2K β p.1 p.2) *
        ∫⁻ ω, (f ((fun i => h ω (τ i)) + fun i => β * covLim (τ i) p.1 + β * covLim (τ i) p.2) : ℝ≥0∞) ∂P := by
  have hd1 : 1 ≤ d := by omega
  have hd2 : 2 ≤ d := by omega
  have := hh.isProb
  have hX : Measurable fun ω => (fun i => h ω (τ i) : J → ℝ) := measurable_pi_iff.2 fun i => hh.measurable_apply (τ i)
  have hfm : Measurable fun x => (f x : ℝ≥0∞) := f.continuous.measurable.coe_nnreal_ennreal
  obtain ⟨ψ₁, hc₁, hs₁, h0₁, hm₁, hl₁⟩ := exists_cutoff_seq hd1 hU₁ hU₁b
  obtain ⟨ψ₂, hc₂, hs₂, h0₂, hm₂, hl₂⟩ := exists_cutoff_seq hd1 hU₂ hU₂b
  have hq : Measurable fun p : Rd d × Rd d => q2K β p.1 p.2 := by
    unfold q2K
    have hc := (continuous_sphPot (d := d) hd2).measurable
    refine Real.measurable_exp.comp ?_
    exact ((((measurable_const.sub ((hc.comp measurable_fst).const_mul _))).sub ((hc.comp measurable_snd).const_mul _))).add
      ((measurable_fst.sub measurable_snd).norm.log.neg.const_mul _)
  set G : Rd d × Rd d → ℝ≥0∞ := fun p => ENNReal.ofReal (q2K β p.1 p.2) *
    ∫⁻ ω, (f ((fun i => h ω (τ i)) + fun i => β * covLim (τ i) p.1 + β * covLim (τ i) p.2) : ℝ≥0∞) ∂P with hG
  have hGm : Measurable G := by
    refine hq.ennreal_ofReal.mul ?_
    have : Measurable fun q : (Rd d × Rd d) × Ω => (f ((fun i => h q.2 (τ i)) + fun i => β * covLim (τ i) q.1.1 + β * covLim (τ i) q.1.2) : ℝ≥0∞) := by
      refine hfm.comp ((hX.comp measurable_snd).add (measurable_pi_iff.2 fun i => ?_))
      exact (((continuous_covLim hd2 (τ i)).measurable.comp (measurable_fst.comp measurable_fst)).const_mul β).add
        (((continuous_covLim hd2 (τ i)).measurable.comp (measurable_snd.comp measurable_fst)).const_mul β)
    exact this.lintegral_prod_right'
  have hLHS : Tendsto (fun k => ∫⁻ ω, (f (fun i => h ω (τ i)) : ℝ≥0∞) *
      ENNReal.ofReal ((∫ x, ψ₁ k x ∂gmc β (h ω)) * ∫ x, ψ₂ k x ∂gmc β (h ω)) ∂P) atTop
      (𝓝 (∫⁻ ω, (f (fun i => h ω (τ i)) : ℝ≥0∞) * (gmc β (h ω) U₁ * gmc β (h ω) U₂) ∂P)) := by
    refine lintegral_tendsto_of_tendsto_of_monotone (fun k => ?_) (ae_of_all _ fun ω i j hij => ?_) (ae_of_all _ fun ω => ?_)
    · exact ((hfm.comp hX).mul ((hh.measurable_integral_gmc β (hc₁ k) (hs₁ k)).mul
        (hh.measurable_integral_gmc β (hc₂ k) (hs₂ k))).ennreal_ofReal).aemeasurable
    · have := isLocallyFiniteMeasure_gmc β (h ω)
      refine mul_le_mul' le_rfl (ENNReal.ofReal_le_ofReal ?_)
      exact mul_le_mul (monotone_integral_cutoff hc₁ hs₁ hm₁ hij) (monotone_integral_cutoff hc₂ hs₂ hm₂ hij)
        (integral_nonneg (h0₂ i)) (integral_nonneg (h0₁ j))
    · have := isLocallyFiniteMeasure_gmc β (h ω)
      have h1 := tendsto_ofReal_integral_cutoff (μ := gmc β (h ω)) hU₁ hc₁ hs₁ h0₁ hm₁ hl₁
      have h2 := tendsto_ofReal_integral_cutoff (μ := gmc β (h ω)) hU₂ hc₂ hs₂ h0₂ hm₂ hl₂
      have h3 := ENNReal.Tendsto.mul h1 (Or.inr (hU₂b.measure_lt_top.ne)) h2 (Or.inr (hU₁b.measure_lt_top.ne))
      refine ENNReal.Tendsto.const_mul (h3.congr fun k => ?_) (Or.inr ENNReal.coe_ne_top)
      rw [ENNReal.ofReal_mul (integral_nonneg (h0₁ k))]
  have hRHS : Tendsto (fun k => ∫⁻ p : Rd d × Rd d, ENNReal.ofReal (ψ₁ k p.1 * ψ₂ k p.2 * q2K β p.1 p.2) *
      ∫⁻ ω, (f ((fun i => h ω (τ i)) + fun i => β * covLim (τ i) p.1 + β * covLim (τ i) p.2) : ℝ≥0∞) ∂P) atTop
      (𝓝 (∫⁻ p in U₁ ×ˢ U₂, G p)) := by
    have e : ∀ k (p : Rd d × Rd d), ENNReal.ofReal (ψ₁ k p.1 * ψ₂ k p.2 * q2K β p.1 p.2) *
        ∫⁻ ω, (f ((fun i => h ω (τ i)) + fun i => β * covLim (τ i) p.1 + β * covLim (τ i) p.2) : ℝ≥0∞) ∂P =
        ENNReal.ofReal (ψ₁ k p.1) * ENNReal.ofReal (ψ₂ k p.2) * G p := fun k p => by
      rw [ENNReal.ofReal_mul (mul_nonneg (h0₁ k _) (h0₂ k _)), ENNReal.ofReal_mul (h0₁ k _), mul_assoc]
    simp_rw [e]
    have hlim := lintegral_tendsto_of_tendsto_of_monotone (μ := (volume : Measure (Rd d × Rd d)))
      (f := fun k p => ENNReal.ofReal (ψ₁ k p.1) * ENNReal.ofReal (ψ₂ k p.2) * G p)
      (F := fun p => U₁.indicator 1 p.1 * U₂.indicator 1 p.2 * G p)
      (fun k => ((((hc₁ k).measurable.comp measurable_fst).ennreal_ofReal.mul ((hc₂ k).measurable.comp measurable_snd).ennreal_ofReal).mul hGm).aemeasurable)
      (ae_of_all _ fun p i j hij => mul_le_mul' (mul_le_mul' (ENNReal.ofReal_le_ofReal (hm₁ p.1 hij)) (ENNReal.ofReal_le_ofReal (hm₂ p.2 hij))) le_rfl)
      (ae_of_all _ fun p => ?_)
    · have e2 : ∫⁻ p : Rd d × Rd d, U₁.indicator 1 p.1 * U₂.indicator 1 p.2 * G p = ∫⁻ p in U₁ ×ˢ U₂, G p := by
        rw [← lintegral_indicator (hU₁.measurableSet.prod hU₂.measurableSet)]
        refine lintegral_congr fun p => ?_
        by_cases h1 : p.1 ∈ U₁ <;> by_cases h2 : p.2 ∈ U₂ <;> simp [h1, h2, indicator, mem_prod]
      rwa [e2] at hlim
    · have hne : ∀ x (U : Set (Rd d)), U.indicator (1 : Rd d → ℝ≥0∞) x ≠ ⊤ := fun x U => by
        by_cases hx : x ∈ U <;> simp [hx]
      have h3 := ENNReal.Tendsto.mul (hl₁ p.1) (Or.inr (hne _ _)) (hl₂ p.2) (Or.inr (hne _ _))
      exact ENNReal.Tendsto.mul_const h3 (Or.inr (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (lintegral_bc_ne_top f _)))
  refine tendsto_nhds_unique hLHS (hRHS.congr fun k => ?_)
  exact (hh.lintegral_bc_gmc_mul hd hβ τ f (hc₁ k) (hs₁ k) (h0₁ k) (hc₂ k) (hs₂ k) (h0₂ k)).symm

end GMCTilings
