import GMCTilings.Normalizer.Rescale
import GMCTilings.Voronoi.CellMass

/-!
# Poisson comparison (T3, Proposition 4.4, Step 2)

T3 couples two Poisson processes by superposing `PPP(Λ₁ ∧ Λ₂)` with independent remainders. Here the same comparison is an inequality between expectations of a bounded functional, by superposition (`superpose_le`, `superpose_ge`), with
no coupling space.

`rootW R A M μ` is the expectation of the truncated local root functional under `PPP(M)`. `rootW_le_of_ratio` compares it for intensities and masses with a uniformly close ratio.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Set Metric
open scoped ENNReal NNReal

namespace GMCTilings.Normalizer

open BouRabeeGwynne GMCTilings.Voronoi GMCTilings.Poisson

/-- `1 - e^{-t}`: the probability that a process of mass `t` is not empty. -/
noncomputable def nzProb (t : ℝ) : ℝ≥0∞ := ENNReal.ofReal (1 - Real.exp (-t))

lemma nzProb_le_one (t : ℝ) : nzProb t ≤ 1 := by
  unfold nzProb
  rw [ENNReal.ofReal_le_one]
  linarith [Real.exp_pos (-t)]

lemma nzProb_mono {s t : ℝ} (h : s ≤ t) : nzProb s ≤ nzProb t := by
  refine ENNReal.ofReal_le_ofReal ?_
  have := Real.exp_le_exp.2 (neg_le_neg h)
  linarith

section Super

variable {X : Type*} [MeasurableSpace X]

/-- The probability that a Poisson process with intensity `M` is not empty. -/
lemma pppLaw_ne_zero_le {M : Config X} [IsFiniteMeasure M] {t : ℝ} (ht : (M univ).toReal ≤ t) :
    pppLaw M {N | N univ = 0}ᶜ ≤ nzProb t := by
  have hP := isPoissonLaw_pppLaw M
  have hprob := hP.prob
  have hm : MeasurableSet {N : Config X | N univ = 0} := (Measure.measurable_coe MeasurableSet.univ) (measurableSet_singleton 0)
  rw [prob_compl_eq_one_sub hm, hP.void MeasurableSet.univ (measure_ne_top _ _)]
  refine le_trans (le_of_eq ?_) (nzProb_mono ht)
  unfold nzProb
  rw [ENNReal.ofReal_sub _ (Real.exp_pos _).le, ENNReal.ofReal_one]

/-- The superposition as an iterated integral. -/
lemma lintegral_pppLaw_add {M₀ M₁ : Config X} [IsFiniteMeasure M₀] [IsFiniteMeasure M₁] {Φ : Config X → ℝ≥0∞} (hΦ : Measurable Φ) :
    ∫⁻ N, Φ N ∂pppLaw (M₀ + M₁) = ∫⁻ N₀, ∫⁻ N₁, Φ (N₀ + N₁) ∂pppLaw M₁ ∂pppLaw M₀ := by
  have h₀ := isPoissonLaw_pppLaw M₀
  have h₁ := isPoissonLaw_pppLaw M₁
  have hp₀ := h₀.prob
  have hp₁ := h₁.prob
  have hadd := h₀.add h₁
  have huniq := (GMCTilings.Poisson.pppLaw_spec (M₀ + M₁)).2 _ hadd
  rw [← huniq, lintegral_map hΦ measurable_config_add,
    lintegral_prod (fun a : Config X × Config X => Φ (a.1 + a.2)) (hΦ.comp measurable_config_add).aemeasurable]

/-- Adding a process of small mass: upper bound. -/
theorem superpose_le {M₀ M₁ : Config X} [IsFiniteMeasure M₀] [IsFiniteMeasure M₁] {Φ : Config X → ℝ≥0∞} (hΦ : Measurable Φ) {A : ℝ≥0∞}
    (hA : ∀ N, Φ N ≤ A) {t : ℝ} (ht : (M₁ univ).toReal ≤ t) :
    ∫⁻ N, Φ N ∂pppLaw (M₀ + M₁) ≤ ∫⁻ N, Φ N ∂pppLaw M₀ + A * nzProb t := by
  have hp₀ := (isPoissonLaw_pppLaw M₀).prob
  have hp₁ := (isPoissonLaw_pppLaw M₁).prob
  have hm : MeasurableSet {N : Config X | N univ = 0}ᶜ := ((Measure.measurable_coe MeasurableSet.univ) (measurableSet_singleton 0)).compl
  rw [lintegral_pppLaw_add hΦ]
  have hb : ∀ N₀, ∫⁻ N₁, Φ (N₀ + N₁) ∂pppLaw M₁ ≤ Φ N₀ + A * nzProb t := by
    intro N₀
    calc ∫⁻ N₁, Φ (N₀ + N₁) ∂pppLaw M₁
        ≤ ∫⁻ N₁, (Φ N₀ + {N : Config X | N univ = 0}ᶜ.indicator (fun _ => A) N₁) ∂pppLaw M₁ := by
          refine lintegral_mono fun N₁ => ?_
          by_cases h : N₁ univ = 0
          · have h0 : N₁ = 0 := Measure.measure_univ_eq_zero.1 h
            simp [h0]
          · rw [indicator_of_mem (show N₁ ∈ {N : Config X | N univ = 0}ᶜ from h)]
            exact (hA _).trans le_add_self
      _ = Φ N₀ + A * pppLaw M₁ {N | N univ = 0}ᶜ := by
          rw [lintegral_add_left measurable_const, lintegral_indicator hm, setLIntegral_const]
          simp
      _ ≤ _ := by
          gcongr
          exact pppLaw_ne_zero_le ht
  refine (lintegral_mono hb).trans (le_of_eq ?_)
  rw [lintegral_add_right _ measurable_const]
  simp

/-- Adding a process of small mass: lower bound. -/
theorem superpose_ge {M₀ M₁ : Config X} [IsFiniteMeasure M₀] [IsFiniteMeasure M₁] {Φ : Config X → ℝ≥0∞} (hΦ : Measurable Φ) {A : ℝ≥0∞}
    (hA : ∀ N, Φ N ≤ A) {t : ℝ} (ht : (M₁ univ).toReal ≤ t) :
    ∫⁻ N, Φ N ∂pppLaw M₀ ≤ ∫⁻ N, Φ N ∂pppLaw (M₀ + M₁) + A * nzProb t := by
  have hp₀ := (isPoissonLaw_pppLaw M₀).prob
  have hp₁ := (isPoissonLaw_pppLaw M₁).prob
  have hm : MeasurableSet {N : Config X | N univ = 0}ᶜ := ((Measure.measurable_coe MeasurableSet.univ) (measurableSet_singleton 0)).compl
  rw [lintegral_pppLaw_add hΦ]
  have hb : ∀ N₀, Φ N₀ ≤ ∫⁻ N₁, Φ (N₀ + N₁) ∂pppLaw M₁ + A * nzProb t := by
    intro N₀
    calc Φ N₀ = ∫⁻ _, Φ N₀ ∂pppLaw M₁ := by simp
      _ ≤ ∫⁻ N₁, (Φ (N₀ + N₁) + {N : Config X | N univ = 0}ᶜ.indicator (fun _ => A) N₁) ∂pppLaw M₁ := by
          refine lintegral_mono fun N₁ => ?_
          by_cases h : N₁ univ = 0
          · have h0 : N₁ = 0 := Measure.measure_univ_eq_zero.1 h
            simp [h0]
          · rw [indicator_of_mem (show N₁ ∈ {N : Config X | N univ = 0}ᶜ from h)]
            exact (hA _).trans le_add_self
      _ = ∫⁻ N₁, Φ (N₀ + N₁) ∂pppLaw M₁ + A * pppLaw M₁ {N | N univ = 0}ᶜ := by
          rw [lintegral_add_right _ (measurable_const.indicator hm), lintegral_indicator hm, setLIntegral_const]
      _ ≤ _ := by
          gcongr
          exact pppLaw_ne_zero_le ht
  have hmo : Measurable fun N₀ : Config X => ∫⁻ N₁, Φ (N₀ + N₁) ∂pppLaw M₁ := (hΦ.comp measurable_config_add).lintegral_prod_right'
  refine (lintegral_mono hb).trans (le_of_eq ?_)
  rw [lintegral_add_right _ measurable_const]
  simp

end Super

variable {d : ℕ}

/-! ### The truncated local functional -/

/-- The expectation of the truncated local root functional under `PPP(M)`. -/
noncomputable def rootW (R : ℝ) (A : ℝ≥0∞) (M μ : Config (Euc d)) : ℝ≥0∞ := ∫⁻ N, min A (rootL R N μ) ∂pppLaw M

/-- The ratio is antitone in the mass. -/
theorem rootL_le_smul (R : ℝ) (N : Config (Euc d)) {μ μ' : Config (Euc d)} [IsLocallyFiniteMeasure μ] [IsLocallyFiniteMeasure μ'] {c : ℝ≥0∞} (hc0 : c ≠ 0)
    (hct : c ≠ ⊤) (hμ : μ' ≤ c • μ) : rootL R N μ ≤ c * rootL R N μ' := by
  unfold rootL
  rw [← lintegral_const_mul' _ _ hct, locPart_of_isLocallyFinite μ, locPart_of_isLocallyFinite μ']
  refine lintegral_mono fun v => ?_
  by_cases hv : v ∈ rootEvent R N
  · rw [indicator_of_mem hv, indicator_of_mem hv]
    have h1 : μ' (cellL N v) ≤ c * μ (cellL N v) := (hμ _)
    set x := μ (cellL N v)
    set y := μ' (cellL N v)
    set a := piClip univ N v
    have h2 : x⁻¹ ≤ c * y⁻¹ := by
      have h3 : (c * x)⁻¹ ≤ y⁻¹ := ENNReal.inv_le_inv.2 h1
      rw [ENNReal.mul_inv (Or.inl hc0) (Or.inl hct)] at h3
      calc x⁻¹ = c * (c⁻¹ * x⁻¹) := by rw [← mul_assoc, ENNReal.mul_inv_cancel hc0 hct, one_mul]
        _ ≤ c * y⁻¹ := by gcongr
    simp only [div_eq_mul_inv]
    calc a * x⁻¹ ≤ a * (c * y⁻¹) := by gcongr
      _ = c * (a * y⁻¹) := by ring
  · rw [indicator_of_notMem hv, indicator_of_notMem hv]
    simp

theorem measurable_rootW_integrand (R : ℝ) (A : ℝ≥0∞) (μ : Config (Euc d)) : Measurable fun N : Config (Euc d) => min A (rootL R N μ) :=
  measurable_const.min (measurable_rootL (P := Config (Euc d)) R measurable_id measurable_const)

/-- **The comparison.** -/
theorem rootW_le_of_ratio (R : ℝ) (A : ℝ≥0∞) {M M' μ μ' : Config (Euc d)} [IsFiniteMeasure M] [IsFiniteMeasure M'] [IsLocallyFiniteMeasure μ]
    [IsLocallyFiniteMeasure μ'] {κ c' c : ℝ} (hκ0 : 0 < κ) (hκ1 : κ ≤ 1) (hc'1 : 1 ≤ c') (hc1 : 1 ≤ c)
    (h1 : ENNReal.ofReal κ • M ≤ M') (h2 : M' ≤ ENNReal.ofReal c' • M) (hμ : μ' ≤ ENNReal.ofReal c • μ) :
    rootW R A M μ ≤ ENNReal.ofReal c * (rootW R A M' μ' + A * nzProb ((c' - κ) * (M univ).toReal)) + A * nzProb ((c' - κ) * (M univ).toReal) := by
  set t := (c' - κ) * (M univ).toReal with ht
  set M₀ : Config (Euc d) := ENNReal.ofReal κ • M with hM₀
  have hc0 : ENNReal.ofReal c ≠ 0 := (ENNReal.ofReal_pos.2 (by linarith)).ne'
  have hM1 : M = M₀ + ENNReal.ofReal (1 - κ) • M := by
    rw [hM₀, ← add_smul, ← ENNReal.ofReal_add hκ0.le (by linarith)]
    simp
  have hM1fin : IsFiniteMeasure (ENNReal.ofReal (1 - κ) • M) := by
    refine ⟨?_⟩
    simp only [Measure.smul_apply, smul_eq_mul]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)
  have hM₀fin : IsFiniteMeasure M₀ := by
    refine ⟨?_⟩
    simp only [hM₀, Measure.smul_apply, smul_eq_mul]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)
  have hM2 : M' = M₀ + (M' - M₀) := by
    rw [add_comm]
    exact (Measure.sub_add_cancel_of_le h1).symm
  have hM2fin : IsFiniteMeasure (M' - M₀) := by
    refine ⟨(Measure.sub_le (μ := M') (ν := M₀) univ).trans_lt (measure_lt_top _ _)⟩
  have hm0 : 0 ≤ (M univ).toReal := ENNReal.toReal_nonneg
  have hmass1 : ((ENNReal.ofReal (1 - κ) • M) univ).toReal ≤ t := by
    simp only [Measure.smul_apply, smul_eq_mul, ENNReal.toReal_mul]
    rw [ENNReal.toReal_ofReal (by linarith), ht]
    exact mul_le_mul_of_nonneg_right (by linarith) hm0
  have hmass2 : ((M' - M₀) univ).toReal ≤ t := by
    rw [Measure.sub_apply MeasurableSet.univ h1]
    have hfin1 : M₀ univ ≠ ⊤ := measure_ne_top _ _
    have hfin2 : M' univ ≠ ⊤ := measure_ne_top _ _
    rw [ENNReal.toReal_sub_of_le (h1 univ) hfin2]
    have e1 : (M₀ univ).toReal = κ * (M univ).toReal := by
      simp only [hM₀, Measure.smul_apply, smul_eq_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal hκ0.le]
    have e2 : (M' univ).toReal ≤ c' * (M univ).toReal := by
      have h3 := ENNReal.toReal_mono (by
        simp only [Measure.smul_apply, smul_eq_mul]
        exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)) (h2 univ)
      simpa only [Measure.smul_apply, smul_eq_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by linarith : 0 ≤ c')] using h3
    rw [e1, ht]
    nlinarith
  have hΦ := measurable_rootW_integrand (d := d) R A μ
  have hΦ' := measurable_rootW_integrand (d := d) R A μ'
  have hA : ∀ {ν : Config (Euc d)} (N : Config (Euc d)), min A (rootL R N ν) ≤ A := fun _ => min_le_left _ _
  have s1 : rootW R A M μ ≤ ∫⁻ N, min A (rootL R N μ) ∂pppLaw M₀ + A * nzProb t := by
    unfold rootW
    conv_lhs => rw [hM1]
    exact superpose_le hΦ (hA) hmass1
  have s2 : ∫⁻ N, min A (rootL R N μ') ∂pppLaw M₀ ≤ rootW R A M' μ' + A * nzProb t := by
    unfold rootW
    conv_rhs => rw [hM2]
    exact superpose_ge hΦ' (hA) hmass2
  have s3 : ∫⁻ N, min A (rootL R N μ) ∂pppLaw M₀ ≤ ENNReal.ofReal c * ∫⁻ N, min A (rootL R N μ') ∂pppLaw M₀ := by
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_mono fun N => ?_
    have h3 := rootL_le_smul R N hc0 ENNReal.ofReal_ne_top hμ
    have hc1' : 1 ≤ ENNReal.ofReal c := ENNReal.one_le_ofReal.2 hc1
    rcases le_total A (rootL R N μ') with hle | hle
    · rw [min_eq_left hle]
      calc min A (rootL R N μ) ≤ A := min_le_left _ _
        _ = 1 * A := (one_mul _).symm
        _ ≤ _ := by gcongr
    · rw [min_eq_right hle]
      exact (min_le_right _ _).trans h3
  calc rootW R A M μ ≤ ∫⁻ N, min A (rootL R N μ) ∂pppLaw M₀ + A * nzProb t := s1
    _ ≤ ENNReal.ofReal c * ∫⁻ N, min A (rootL R N μ') ∂pppLaw M₀ + A * nzProb t := by gcongr
    _ ≤ _ := by gcongr

end GMCTilings.Normalizer
