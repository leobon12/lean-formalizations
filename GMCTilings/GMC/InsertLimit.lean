import GMCTilings.GMC.Tilt

/-!
# The left sides of (4.b), (4.c): `L¹` limits

`u · μ^δ(ψ) → u · μ(ψ)` and `u · μ^δ(ψ₁) μ^δ(ψ₂) → u · μ(ψ₁) μ(ψ₂)` in `L¹`, for bounded `u`, by the `L²` rate of `IsCovField.exists_tendsto_gmcInt`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Filter Topology Set Metric
open scoped ENNReal NNReal

namespace GMCTilings

open HigherDimLQGMetric
open HigherDimLFPP (Rd)

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {h : Ω → DistRd d}

/-- A bounded factor preserves `L¹` convergence of nonnegative functions, written with `ℝ≥0∞`. -/
theorem tendsto_lintegral_mul_ofReal [IsProbabilityMeasure P] {ι : Type*} {l : Filter ι} {u : Ω → ℝ≥0} (hu : Measurable u) {M : ℝ≥0}
    (hM : ∀ ω, u ω ≤ M) {F : ι → Ω → ℝ} {F₀ : Ω → ℝ} (hF : ∀ᶠ i in l, Integrable (F i) P) (hF₀ : Integrable F₀ P)
    (hF0 : ∀ᶠ i in l, ∀ ω, 0 ≤ F i ω) (hF₀0 : ∀ ω, 0 ≤ F₀ ω) (hL : Tendsto (fun i => ∫⁻ ω, ‖F i ω - F₀ ω‖ₑ ∂P) l (𝓝 0)) :
    Tendsto (fun i => ∫⁻ ω, (u ω : ℝ≥0∞) * ENNReal.ofReal (F i ω) ∂P) l (𝓝 (∫⁻ ω, (u ω : ℝ≥0∞) * ENNReal.ofReal (F₀ ω) ∂P)) := by
  have hum : Measurable fun ω => (u ω : ℝ) := hu.coe_nnreal_real
  have hub : ∀ ω, ‖(u ω : ℝ)‖ ≤ M := fun ω => by simpa using hM ω
  have hint : ∀ {f : Ω → ℝ}, Integrable f P → Integrable (fun ω => (u ω : ℝ) * f ω) P := fun hf =>
    hf.bdd_mul hum.aestronglyMeasurable (ae_of_all _ hub)
  have key : ∀ {f : Ω → ℝ}, Integrable f P → (∀ ω, 0 ≤ f ω) →
      ∫⁻ ω, (u ω : ℝ≥0∞) * ENNReal.ofReal (f ω) ∂P = ENNReal.ofReal (∫ ω, (u ω : ℝ) * f ω ∂P) := by
    intro f hf hf0
    rw [ofReal_integral_eq_lintegral_ofReal (hint hf) (ae_of_all _ fun ω => mul_nonneg (NNReal.coe_nonneg _) (hf0 ω))]
    refine lintegral_congr fun ω => ?_
    rw [ENNReal.ofReal_mul (NNReal.coe_nonneg _), ENNReal.ofReal_coe_nnreal]
  rw [key hF₀ hF₀0]
  have hlim : Tendsto (fun i => ∫ ω, (u ω : ℝ) * F i ω ∂P) l (𝓝 (∫ ω, (u ω : ℝ) * F₀ ω ∂P)) := by
    refine tendsto_integral_of_L1 _ (hint hF₀).aestronglyMeasurable (hF.mono fun i hi => hint hi) ?_
    have hL' : Tendsto (fun i => (M : ℝ≥0∞) * ∫⁻ ω, ‖F i ω - F₀ ω‖ₑ ∂P) l (𝓝 0) := by
      simpa using ENNReal.Tendsto.const_mul (a := (M : ℝ≥0∞)) hL (Or.inr ENNReal.coe_ne_top)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hL' (fun _ => bot_le) fun i => ?_
    simp only
    rw [← lintegral_const_mul' _ _ ENNReal.coe_ne_top]
    refine lintegral_mono fun ω => ?_
    simp only
    rw [← mul_sub, enorm_mul]
    refine mul_le_mul' ?_ le_rfl
    rw [Real.enorm_eq_ofReal_abs, abs_of_nonneg (NNReal.coe_nonneg _), ENNReal.ofReal_coe_nnreal]
    exact_mod_cast hM ω
  have := ENNReal.tendsto_ofReal hlim
  refine this.congr' ?_
  filter_upwards [hF, hF0] with i hi hi0
  exact (key hi hi0).symm

theorem lintegral_enorm_mul_le {a b : Ω → ℝ} (ha : AEStronglyMeasurable a P) (hb : AEStronglyMeasurable b P) :
    ∫⁻ ω, ‖a ω * b ω‖ₑ ∂P ≤ eLpNorm a 2 P * eLpNorm b 2 P := by
  have : ENNReal.HolderTriple 2 2 1 := ⟨by rw [ENNReal.inv_two_add_inv_two, inv_one]⟩
  have := eLpNorm_smul_le_mul_eLpNorm (p := 2) (q := 2) (r := 1) hb ha
  rwa [eLpNorm_one_eq_lintegral_enorm] at this

/-- `μ^δ(ψ)` is in `L²`. -/
theorem IsCovField.memLp_gmcInt (hd : 2 ≤ d) (hh : IsCovField h P) (β : ℝ) {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) {ψ : Rd d → ℝ}
    (hψ : Continuous ψ) (hψc : HasCompactSupport ψ) : MemLp (fun ω => gmcInt β (h ω) δ ψ) 2 P := by
  have hm : Measurable fun ω => gmcInt β (h ω) δ ψ := (measurable_gmcInt β hδ ψ hψ.measurable).comp hh.measurable
  rw [memLp_two_iff_integrable_sq hm.aestronglyMeasurable]
  refine (hh.integral_gmcInt_mul hd β hδ hδ1 hδ hδ1 hψ hψc hψ hψc).1.congr (ae_of_all _ fun ω => ?_)
  simp only
  ring

/-- The `L²` limit at a test function: `μ^δ(ψ) → μ(ψ)` with a rate. -/
theorem IsCovField.exists_eLpNorm_gmcInt_sub_le (hd : 3 ≤ d) (hh : IsCovField h P) {β : ℝ} (hβ : β ^ 2 + 2 < d) {ψ : Rd d → ℝ} (hψ : Continuous ψ)
    (hψc : HasCompactSupport ψ) : ∃ A : ℝ, 0 < A ∧ ∀ δ, 0 < δ → δ ≤ 1 →
      eLpNorm (fun ω => gmcInt β (h ω) δ ψ - ∫ x, ψ x ∂gmc β (h ω)) 2 P ≤ ENNReal.ofReal (A * δ) := by
  obtain ⟨A, hA, -, hrate⟩ := hh.exists_tendsto_gmcInt hd hβ hψ hψc
  refine ⟨A, hA, hrate _ ?_⟩
  filter_upwards [hh.ae_exists_isGMCLimit hd hβ] with ω hω
  exact ((gmc_isGMCLimit hω).isGMCLimitOn univ).tendsto ψ hψ hψc (subset_univ _)

theorem IsCovField.measurable_integral_gmc (hh : IsCovField h P) (β : ℝ) {ψ : Rd d → ℝ} (hψ : Continuous ψ) (hψc : HasCompactSupport ψ) :
    Measurable fun ω => ∫ x, ψ x ∂gmc β (h ω) := (GMCTilings.measurable_integral_gmc β hψ hψc).comp hh.measurable

/-- `μ(ψ)` is in `L²`. -/
theorem IsCovField.memLp_integral_gmc (hd : 3 ≤ d) (hh : IsCovField h P) {β : ℝ} (hβ : β ^ 2 + 2 < d) {ψ : Rd d → ℝ} (hψ : Continuous ψ)
    (hψc : HasCompactSupport ψ) : MemLp (fun ω => ∫ x, ψ x ∂gmc β (h ω)) 2 P := by
  have hd2 : 2 ≤ d := by omega
  have := hh.isProb
  obtain ⟨A, hA, hrate⟩ := hh.exists_eLpNorm_gmcInt_sub_le hd hβ hψ hψc
  have h1 := hh.memLp_gmcInt hd2 β one_pos le_rfl hψ hψc
  have hm := hh.measurable_integral_gmc β hψ hψc
  have h2 : MemLp (fun ω => gmcInt β (h ω) 1 ψ - ∫ x, ψ x ∂gmc β (h ω)) 2 P :=
    ⟨(h1.1.sub hm.aestronglyMeasurable), (hrate 1 one_pos le_rfl).trans_lt ENNReal.ofReal_lt_top⟩
  refine (h1.sub h2).ae_eq (ae_of_all _ fun ω => ?_)
  simp

/-- `L¹` convergence, one point. -/
theorem IsCovField.tendsto_lintegral_enorm_gmcInt_sub (hd : 3 ≤ d) (hh : IsCovField h P) {β : ℝ} (hβ : β ^ 2 + 2 < d) {ψ : Rd d → ℝ}
    (hψ : Continuous ψ) (hψc : HasCompactSupport ψ) :
    Tendsto (fun δ => ∫⁻ ω, ‖gmcInt β (h ω) δ ψ - ∫ x, ψ x ∂gmc β (h ω)‖ₑ ∂P) (𝓝[>] 0) (𝓝 0) := by
  have := hh.isProb
  obtain ⟨A, hA, hrate⟩ := hh.exists_eLpNorm_gmcInt_sub_le hd hβ hψ hψc
  have hm := hh.measurable_integral_gmc β hψ hψc
  have hlim : Tendsto (fun δ : ℝ => ENNReal.ofReal (A * δ)) (𝓝[>] 0) (𝓝 0) := by
    have : Tendsto (fun δ : ℝ => A * δ) (𝓝[>] 0) (𝓝 0) := by
      have h0 : Tendsto (fun δ : ℝ => A * δ) (𝓝 0) (𝓝 (A * 0)) := tendsto_id.const_mul A
      rw [mul_zero] at h0
      exact h0.mono_left nhdsWithin_le_nhds
    simpa using ENNReal.tendsto_ofReal this
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim (Eventually.of_forall fun _ => bot_le) ?_
  have hI : ∀ᶠ δ : ℝ in 𝓝[>] 0, δ ∈ Ioc (0 : ℝ) 1 := Ioc_mem_nhdsGT one_pos
  filter_upwards [hI] with δ hδ
  have hmI : Measurable fun ω => gmcInt β (h ω) δ ψ := (measurable_gmcInt β hδ.1 ψ hψ.measurable).comp hh.measurable
  rw [← eLpNorm_one_eq_lintegral_enorm]
  exact (eLpNorm_le_eLpNorm_of_exponent_le (by norm_num) (hmI.sub hm).aestronglyMeasurable).trans (hrate δ hδ.1 hδ.2)

/-- `L¹` convergence, two points. -/
theorem IsCovField.tendsto_lintegral_enorm_gmcInt_mul_sub (hd : 3 ≤ d) (hh : IsCovField h P) {β : ℝ} (hβ : β ^ 2 + 2 < d) {ψ₁ ψ₂ : Rd d → ℝ}
    (hψ₁ : Continuous ψ₁) (hψ₁c : HasCompactSupport ψ₁) (hψ₂ : Continuous ψ₂) (hψ₂c : HasCompactSupport ψ₂) :
    Tendsto (fun δ => ∫⁻ ω, ‖gmcInt β (h ω) δ ψ₁ * gmcInt β (h ω) δ ψ₂ - (∫ x, ψ₁ x ∂gmc β (h ω)) * ∫ x, ψ₂ x ∂gmc β (h ω)‖ₑ ∂P)
      (𝓝[>] 0) (𝓝 0) := by
  have hd2 : 2 ≤ d := by omega
  have := hh.isProb
  obtain ⟨A₁, hA₁, hrate₁⟩ := hh.exists_eLpNorm_gmcInt_sub_le hd hβ hψ₁ hψ₁c
  obtain ⟨A₂, hA₂, hrate₂⟩ := hh.exists_eLpNorm_gmcInt_sub_le hd hβ hψ₂ hψ₂c
  have hL₁ := hh.memLp_integral_gmc hd hβ hψ₁ hψ₁c
  have hL₂ := hh.memLp_integral_gmc hd hβ hψ₂ hψ₂c
  have hm₁ := hh.measurable_integral_gmc β hψ₁ hψ₁c
  have hm₂ := hh.measurable_integral_gmc β hψ₂ hψ₂c
  set N₁ := eLpNorm (fun ω => ∫ x, ψ₁ x ∂gmc β (h ω)) 2 P with hN₁
  set N₂ := eLpNorm (fun ω => ∫ x, ψ₂ x ∂gmc β (h ω)) 2 P with hN₂
  have hlim : Tendsto (fun δ : ℝ => ENNReal.ofReal (A₁ * δ) * (ENNReal.ofReal A₂ + N₂) + N₁ * ENNReal.ofReal (A₂ * δ)) (𝓝[>] 0) (𝓝 0) := by
    have hl : ∀ A : ℝ, Tendsto (fun δ : ℝ => ENNReal.ofReal (A * δ)) (𝓝[>] 0) (𝓝 0) := fun A => by
      have h0 : Tendsto (fun δ : ℝ => A * δ) (𝓝 0) (𝓝 (A * 0)) := tendsto_id.const_mul A
      rw [mul_zero] at h0
      simpa using ENNReal.tendsto_ofReal (h0.mono_left nhdsWithin_le_nhds)
    have h1 := ENNReal.Tendsto.mul_const (b := ENNReal.ofReal A₂ + N₂) (hl A₁) (Or.inr (ENNReal.add_ne_top.2 ⟨ENNReal.ofReal_ne_top, hL₂.2.ne⟩))
    have h2 := ENNReal.Tendsto.const_mul (a := N₁) (hl A₂) (Or.inr hL₁.2.ne)
    simpa using h1.add h2
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim (Eventually.of_forall fun _ => bot_le) ?_
  have hI : ∀ᶠ δ : ℝ in 𝓝[>] 0, δ ∈ Ioc (0 : ℝ) 1 := Ioc_mem_nhdsGT one_pos
  filter_upwards [hI] with δ hδ
  have hmI₁ : Measurable fun ω => gmcInt β (h ω) δ ψ₁ := (measurable_gmcInt β hδ.1 ψ₁ hψ₁.measurable).comp hh.measurable
  have hmI₂ : Measurable fun ω => gmcInt β (h ω) δ ψ₂ := (measurable_gmcInt β hδ.1 ψ₂ hψ₂.measurable).comp hh.measurable
  have hb : ∀ ω, ‖gmcInt β (h ω) δ ψ₁ * gmcInt β (h ω) δ ψ₂ - (∫ x, ψ₁ x ∂gmc β (h ω)) * ∫ x, ψ₂ x ∂gmc β (h ω)‖ₑ ≤
      ‖(gmcInt β (h ω) δ ψ₁ - ∫ x, ψ₁ x ∂gmc β (h ω)) * gmcInt β (h ω) δ ψ₂‖ₑ +
        ‖(∫ x, ψ₁ x ∂gmc β (h ω)) * (gmcInt β (h ω) δ ψ₂ - ∫ x, ψ₂ x ∂gmc β (h ω))‖ₑ := fun ω => by
    refine le_trans (le_of_eq ?_) (enorm_add_le _ _)
    congr 1
    ring
  refine (lintegral_mono hb).trans ?_
  have hm3 : Measurable fun ω => ‖(gmcInt β (h ω) δ ψ₁ - ∫ x, ψ₁ x ∂gmc β (h ω)) * gmcInt β (h ω) δ ψ₂‖ₑ :=
    ((hmI₁.sub hm₁).mul hmI₂).enorm
  rw [lintegral_add_left hm3]
  refine add_le_add ?_ ?_
  · refine (lintegral_enorm_mul_le (hmI₁.sub hm₁).aestronglyMeasurable hmI₂.aestronglyMeasurable).trans (mul_le_mul' (hrate₁ δ hδ.1 hδ.2) ?_)
    have e : (fun ω => gmcInt β (h ω) δ ψ₂) = (fun ω => gmcInt β (h ω) δ ψ₂ - ∫ x, ψ₂ x ∂gmc β (h ω)) + fun ω => ∫ x, ψ₂ x ∂gmc β (h ω) := by
      ext ω
      simp
    rw [e]
    refine (eLpNorm_add_le (hmI₂.sub hm₂).aestronglyMeasurable hm₂.aestronglyMeasurable (by norm_num)).trans (add_le_add ?_ le_rfl)
    refine (hrate₂ δ hδ.1 hδ.2).trans (ENNReal.ofReal_le_ofReal ?_)
    nlinarith [hδ.1, hδ.2]
  · exact (lintegral_enorm_mul_le hm₁.aestronglyMeasurable (hmI₂.sub hm₂).aestronglyMeasurable).trans (mul_le_mul' le_rfl (hrate₂ δ hδ.1 hδ.2))

end GMCTilings
