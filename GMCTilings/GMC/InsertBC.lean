import GMCTilings.GMC.InsertWeights
import GMCTilings.GMC.NegLimit

/-!
# (4.b), (4.c) for bounded continuous functions of finitely many pairings

`IsCovField.lintegral_bc_gmc`, `IsCovField.lintegral_bc_gmc_mul`: the limit `δ ↓ 0` in the Cameron–Martin formula (T3, proof of Lemma 4.D).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Filter Topology Set Metric
open scoped ENNReal NNReal BoundedContinuousFunction

namespace GMCTilings

open HigherDimLQGMetric
open HigherDimLFPP (Rd)

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {h : Ω → DistRd d}

/-- The limit of the right sides, by dominated convergence twice. -/
theorem tendsto_lintegral_weight_shift [IsProbabilityMeasure P] {Y : Type*} [MeasurableSpace Y] {ν : Measure Y} {J : Type*} [Fintype J]
    {X : Ω → J → ℝ} (hX : Measurable X) (f : (J → ℝ) →ᵇ ℝ≥0) {w : ℝ → Y → ℝ≥0∞} {w₀ : Y → ℝ≥0∞} {a : ℝ → Y → J → ℝ} {a₀ : Y → J → ℝ}
    (W : Y → ℝ≥0∞) (hw : ∀ᶠ δ in 𝓝[>] (0 : ℝ), Measurable (w δ)) (ha : ∀ᶠ δ in 𝓝[>] (0 : ℝ), Measurable (a δ))
    (hW : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ᵐ y ∂ν, w δ y ≤ W y) (hWi : ∫⁻ y, W y ∂ν ≠ ⊤) (hw₀ : ∀ y, w₀ y ≠ ⊤)
    (hlimw : ∀ᵐ y ∂ν, Tendsto (fun δ => w δ y) (𝓝[>] 0) (𝓝 (w₀ y)))
    (hlima : ∀ᵐ y ∂ν, Tendsto (fun δ => a δ y) (𝓝[>] 0) (𝓝 (a₀ y))) :
    Tendsto (fun δ => ∫⁻ y, w δ y * ∫⁻ ω, (f (X ω + a δ y) : ℝ≥0∞) ∂P ∂ν) (𝓝[>] 0)
      (𝓝 (∫⁻ y, w₀ y * ∫⁻ ω, (f (X ω + a₀ y) : ℝ≥0∞) ∂P ∂ν)) := by
  set M : ℝ≥0 := nndist f 0 with hM
  have hfM : ∀ x, (f x : ℝ≥0∞) ≤ M := fun x => by
    exact_mod_cast BoundedContinuousFunction.NNReal.upper_bound f x
  have hfm : Measurable fun x => (f x : ℝ≥0∞) := f.continuous.measurable.coe_nnreal_ennreal
  have hin : ∀ b : J → ℝ, ∫⁻ ω, (f (X ω + b) : ℝ≥0∞) ∂P ≤ M := fun b => by
    calc ∫⁻ ω, (f (X ω + b) : ℝ≥0∞) ∂P ≤ ∫⁻ _, (M : ℝ≥0∞) ∂P := lintegral_mono fun ω => hfM _
      _ = M := by simp
  refine tendsto_lintegral_filter_of_dominated_convergence (fun y => W y * M) ?_ ?_ ?_ ?_
  · filter_upwards [hw, ha] with δ h1 h2
    refine h1.mul ?_
    have : Measurable fun q : Y × Ω => (f (X q.2 + a δ q.1) : ℝ≥0∞) :=
      hfm.comp ((hX.comp measurable_snd).add (h2.comp measurable_fst))
    exact this.lintegral_prod_right'
  · filter_upwards [hW] with δ hδ
    filter_upwards [hδ] with y hy
    exact mul_le_mul' hy (hin _)
  · rw [lintegral_mul_const' _ _ ENNReal.coe_ne_top]
    exact ENNReal.mul_ne_top hWi ENNReal.coe_ne_top
  · filter_upwards [hlimw, hlima] with y h1 h2
    have hin2 : Tendsto (fun δ => ∫⁻ ω, (f (X ω + a δ y) : ℝ≥0∞) ∂P) (𝓝[>] 0) (𝓝 (∫⁻ ω, (f (X ω + a₀ y) : ℝ≥0∞) ∂P)) := by
      refine tendsto_lintegral_filter_of_dominated_convergence (fun _ => (M : ℝ≥0∞)) ?_ (Eventually.of_forall fun _ => ae_of_all _ fun ω => hfM _) (by simp)
        (ae_of_all _ fun ω => ?_)
      · exact Eventually.of_forall fun δ => hfm.comp (hX.add_const _)
      · have hc : Continuous fun x => (f x : ℝ≥0∞) := ENNReal.continuous_coe.comp f.continuous
        exact hc.continuousAt.tendsto.comp (tendsto_const_nhds.add h2)
    exact ENNReal.Tendsto.mul h1 (Or.inr (ne_top_of_le_ne_top ENNReal.coe_ne_top (hin _))) hin2 (Or.inr (hw₀ y))

/-- Tonelli at fixed `δ`, one point. -/
theorem IsCovField.lintegral_mul_ofReal_gmcInt (hd : 1 ≤ d) (hh : IsCovField h P) (β : ℝ) {δ : ℝ} (hδ : 0 < δ) {ψ : Rd d → ℝ}
    (hψ : Continuous ψ) (hψc : HasCompactSupport ψ) (hψ0 : ∀ x, 0 ≤ ψ x) {Φ : (TestRd d → ℝ) → ℝ≥0∞} (hΦ : Measurable Φ) :
    ∫⁻ ω, Φ (fun φ => h ω φ) * ENNReal.ofReal (gmcInt β (h ω) δ ψ) ∂P =
      ∫⁻ z, ENNReal.ofReal (ψ z * nnK β δ z) * ∫⁻ ω, Φ (fun φ => h ω φ + β * covBil φ (mollTest δ z)) ∂P := by
  have := hh.isProb
  have hX : Measurable fun ω => (fun φ => h ω φ : TestRd d → ℝ) := measurable_pi_iff.2 fun φ => hh.measurable_apply φ
  have hΦX := hΦ.comp hX
  have hD := hh.measurable_gmcDens β hδ
  have hint : ∀ ω, ENNReal.ofReal (gmcInt β (h ω) δ ψ) = ∫⁻ z, ENNReal.ofReal (ψ z * gmcDens β (h ω) δ z) := fun ω =>
    ofReal_integral_eq_lintegral_ofReal (integrable_mul_gmcDens β (h ω) hδ hψ hψc)
      (ae_of_all _ fun z => mul_nonneg (hψ0 z) (gmcDens_pos β _ hδ z).le)
  have hψm : Measurable fun p : Ω × Rd d => ψ p.2 := hψ.measurable.comp measurable_snd
  have hjoint : Measurable fun p : Ω × Rd d => Φ (fun φ => h p.1 φ) * ENNReal.ofReal (ψ p.2 * gmcDens β (h p.1) δ p.2) :=
    (hΦX.comp measurable_fst).mul (hψm.mul hD).ennreal_ofReal
  calc ∫⁻ ω, Φ (fun φ => h ω φ) * ENNReal.ofReal (gmcInt β (h ω) δ ψ) ∂P
      = ∫⁻ ω, (∫⁻ z, Φ (fun φ => h ω φ) * ENNReal.ofReal (ψ z * gmcDens β (h ω) δ z)) ∂P := by
        refine lintegral_congr fun ω => ?_
        rw [hint, lintegral_const_mul]
        exact (hψ.mul (continuous_gmcDens β (h ω) hδ)).measurable.ennreal_ofReal
    _ = ∫⁻ z, ∫⁻ ω, Φ (fun φ => h ω φ) * ENNReal.ofReal (ψ z * gmcDens β (h ω) δ z) ∂P :=
        lintegral_lintegral_swap hjoint.aemeasurable
    _ = _ := by
        refine lintegral_congr fun z => ?_
        have hn : 0 ≤ nnK β δ z := (Real.exp_pos _).le
        have e : ∀ ω, Φ (fun φ => h ω φ) * ENNReal.ofReal (ψ z * gmcDens β (h ω) δ z) =
            ENNReal.ofReal (ψ z) * (Φ (fun φ => h ω φ) * ENNReal.ofReal (gmcDens β (h ω) δ z)) := fun ω => by
          rw [ENNReal.ofReal_mul (hψ0 z)]
          ring
        simp_rw [e]
        have hm : Measurable fun ω => Φ (fun φ => h ω φ) * ENNReal.ofReal (gmcDens β (h ω) δ z) :=
          hΦX.mul (hD.comp (measurable_id.prodMk measurable_const)).ennreal_ofReal
        rw [lintegral_const_mul _ hm, hh.lintegral_mul_gmcDens hd β hδ z hΦ, ENNReal.ofReal_mul (hψ0 z), mul_assoc]

/-- Tonelli at fixed `δ`, two points. -/
theorem IsCovField.lintegral_mul_ofReal_gmcInt_mul (hd : 1 ≤ d) (hh : IsCovField h P) (β : ℝ) {δ : ℝ} (hδ : 0 < δ) {ψ₁ ψ₂ : Rd d → ℝ}
    (hψ₁ : Continuous ψ₁) (hψ₁c : HasCompactSupport ψ₁) (hψ₁0 : ∀ x, 0 ≤ ψ₁ x) (hψ₂ : Continuous ψ₂) (hψ₂c : HasCompactSupport ψ₂)
    (hψ₂0 : ∀ x, 0 ≤ ψ₂ x) {Φ : (TestRd d → ℝ) → ℝ≥0∞} (hΦ : Measurable Φ) :
    ∫⁻ ω, Φ (fun φ => h ω φ) * ENNReal.ofReal (gmcInt β (h ω) δ ψ₁ * gmcInt β (h ω) δ ψ₂) ∂P =
      ∫⁻ p : Rd d × Rd d, ENNReal.ofReal (ψ₁ p.1 * ψ₂ p.2 * Real.exp (aK β δ δ p.1 p.2)) *
        ∫⁻ ω, Φ (fun φ => h ω φ + (β * covBil φ (mollTest δ p.1) + β * covBil φ (mollTest δ p.2))) ∂P := by
  have := hh.isProb
  have hX : Measurable fun ω => (fun φ => h ω φ : TestRd d → ℝ) := measurable_pi_iff.2 fun φ => hh.measurable_apply φ
  have hΦX := hΦ.comp hX
  have hD := hh.measurable_gmcDens β hδ
  have hI0 : ∀ ω (ψ : Rd d → ℝ), (∀ x, 0 ≤ ψ x) → 0 ≤ gmcInt β (h ω) δ ψ := fun ω ψ hψ0 =>
    integral_nonneg fun z => mul_nonneg (hψ0 z) (gmcDens_pos β _ hδ z).le
  have hint : ∀ ω (ψ : Rd d → ℝ), Continuous ψ → HasCompactSupport ψ → (∀ x, 0 ≤ ψ x) →
      ENNReal.ofReal (gmcInt β (h ω) δ ψ) = ∫⁻ z, ENNReal.ofReal (ψ z * gmcDens β (h ω) δ z) := fun ω ψ hψ hψc hψ0 =>
    ofReal_integral_eq_lintegral_ofReal (integrable_mul_gmcDens β (h ω) hδ hψ hψc)
      (ae_of_all _ fun z => mul_nonneg (hψ0 z) (gmcDens_pos β _ hδ z).le)
  have hint2 : ∀ ω, ENNReal.ofReal (gmcInt β (h ω) δ ψ₁ * gmcInt β (h ω) δ ψ₂) =
      ∫⁻ p : Rd d × Rd d, ENNReal.ofReal (ψ₁ p.1 * gmcDens β (h ω) δ p.1) * ENNReal.ofReal (ψ₂ p.2 * gmcDens β (h ω) δ p.2) := fun ω => by
    rw [ENNReal.ofReal_mul (hI0 ω ψ₁ hψ₁0), hint ω ψ₁ hψ₁ hψ₁c hψ₁0, hint ω ψ₂ hψ₂ hψ₂c hψ₂0, Measure.volume_eq_prod]
    exact (lintegral_prod_mul (hψ₁.mul (continuous_gmcDens β (h ω) hδ)).measurable.ennreal_ofReal.aemeasurable
      (hψ₂.mul (continuous_gmcDens β (h ω) hδ)).measurable.ennreal_ofReal.aemeasurable).symm
  have hDp : ∀ (ψ : Rd d → ℝ), Continuous ψ → ∀ (f : Rd d × Rd d → Rd d), Measurable f →
      Measurable fun q : Ω × (Rd d × Rd d) => ψ (f q.2) * gmcDens β (h q.1) δ (f q.2) := fun ψ hψ f hf =>
    (hψ.measurable.comp (hf.comp measurable_snd)).mul
      (hD.comp (measurable_fst.prodMk (hf.comp measurable_snd)))
  have hjoint : Measurable fun q : Ω × (Rd d × Rd d) => Φ (fun φ => h q.1 φ) *
      (ENNReal.ofReal (ψ₁ q.2.1 * gmcDens β (h q.1) δ q.2.1) * ENNReal.ofReal (ψ₂ q.2.2 * gmcDens β (h q.1) δ q.2.2)) :=
    (hΦX.comp measurable_fst).mul ((hDp ψ₁ hψ₁ _ measurable_fst).ennreal_ofReal.mul (hDp ψ₂ hψ₂ _ measurable_snd).ennreal_ofReal)
  calc ∫⁻ ω, Φ (fun φ => h ω φ) * ENNReal.ofReal (gmcInt β (h ω) δ ψ₁ * gmcInt β (h ω) δ ψ₂) ∂P
      = ∫⁻ ω, (∫⁻ p : Rd d × Rd d, Φ (fun φ => h ω φ) *
          (ENNReal.ofReal (ψ₁ p.1 * gmcDens β (h ω) δ p.1) * ENNReal.ofReal (ψ₂ p.2 * gmcDens β (h ω) δ p.2))) ∂P := by
        refine lintegral_congr fun ω => ?_
        rw [hint2, lintegral_const_mul]
        exact ((hDp ψ₁ hψ₁ _ measurable_fst).ennreal_ofReal.mul (hDp ψ₂ hψ₂ _ measurable_snd).ennreal_ofReal).comp
          (measurable_const.prodMk measurable_id)
    _ = ∫⁻ p : Rd d × Rd d, ∫⁻ ω, Φ (fun φ => h ω φ) *
          (ENNReal.ofReal (ψ₁ p.1 * gmcDens β (h ω) δ p.1) * ENNReal.ofReal (ψ₂ p.2 * gmcDens β (h ω) δ p.2)) ∂P :=
        lintegral_lintegral_swap hjoint.aemeasurable
    _ = _ := by
        refine lintegral_congr fun p => ?_
        have e : ∀ ω, Φ (fun φ => h ω φ) *
            (ENNReal.ofReal (ψ₁ p.1 * gmcDens β (h ω) δ p.1) * ENNReal.ofReal (ψ₂ p.2 * gmcDens β (h ω) δ p.2)) =
            ENNReal.ofReal (ψ₁ p.1 * ψ₂ p.2) * (Φ (fun φ => h ω φ) * ENNReal.ofReal (gmcDens β (h ω) δ p.1 * gmcDens β (h ω) δ p.2)) := fun ω => by
          rw [ENNReal.ofReal_mul (hψ₁0 _), ENNReal.ofReal_mul (hψ₂0 _), ENNReal.ofReal_mul (hψ₁0 _),
            ENNReal.ofReal_mul (gmcDens_pos β _ hδ _).le]
          ring
        simp_rw [e]
        have hm : Measurable fun ω => Φ (fun φ => h ω φ) * ENNReal.ofReal (gmcDens β (h ω) δ p.1 * gmcDens β (h ω) δ p.2) :=
          hΦX.mul ((hD.comp (measurable_id.prodMk measurable_const)).mul (hD.comp (measurable_id.prodMk measurable_const))).ennreal_ofReal
        rw [lintegral_const_mul _ hm, hh.lintegral_mul_gmcDens_mul hd β hδ hδ p.1 p.2 hΦ,
          ENNReal.ofReal_mul (mul_nonneg (hψ₁0 _) (hψ₂0 _)), mul_assoc]

theorem continuous_covBil_mollTest_right (hd : 2 ≤ d) (φ : TestRd d) {δ : ℝ} (hδ : 0 < δ) :
    Continuous fun z : Rd d => covBil φ (mollTest δ z) := by
  have hd1 : 1 ≤ d := by omega
  have hc := continuous_markovLogPot hd1 φ
  have h1 := continuous_mollField_right (distOfFun (markovLogPot φ)) hδ
  have h2 : Continuous fun z : Rd d => mollField (distOfFun (markovLogPot φ)) δ z - sphA φ - (∫ x, φ x) * sphA (mollTest δ z) +
      (∫ x, φ x) * kappaSphere d :=
    ((h1.sub continuous_const).sub (continuous_const.mul (continuous_sphA_mollTest hd hδ))).add continuous_const
  refine h2.congr fun z => ?_
  unfold mollField covBil
  rw [distOfFun_apply hc.locallyIntegrable, markov_logCovRd_comm hd1, logCovRd_eq_integral_mul_pot, integral_mollTest hδ]
  ring

/-- **(4.b)** for a bounded continuous function of finitely many pairings and a test function. -/
theorem IsCovField.lintegral_bc_gmc (hd : 3 ≤ d) (hh : IsCovField h P) {β : ℝ} (hβ : β ^ 2 + 2 < d) {J : Type*} [Fintype J] (τ : J → TestRd d)
    (f : (J → ℝ) →ᵇ ℝ≥0) {ψ : Rd d → ℝ} (hψ : Continuous ψ) (hψc : HasCompactSupport ψ) (hψ0 : ∀ x, 0 ≤ ψ x) :
    ∫⁻ ω, (f (fun i => h ω (τ i)) : ℝ≥0∞) * ENNReal.ofReal (∫ x, ψ x ∂gmc β (h ω)) ∂P =
      ∫⁻ z, ENNReal.ofReal (ψ z * qK β z) * ∫⁻ ω, (f ((fun i => h ω (τ i)) + fun i => β * covLim (τ i) z) : ℝ≥0∞) ∂P := by
  have hd1 : 1 ≤ d := by omega
  have hd2 : 2 ≤ d := by omega
  have := hh.isProb
  have hX : Measurable fun ω => (fun i => h ω (τ i) : J → ℝ) := measurable_pi_iff.2 fun i => hh.measurable_apply (τ i)
  have hfm : Measurable f := f.continuous.measurable
  set Φ : (TestRd d → ℝ) → ℝ≥0∞ := fun x => (f (fun i => x (τ i)) : ℝ≥0∞) with hΦdef
  have hΦ : Measurable Φ := hfm.coe_nnreal_ennreal.comp (measurable_pi_iff.2 fun i => measurable_pi_apply _)
  have hI : ∀ᶠ δ : ℝ in 𝓝[>] 0, δ ∈ Ioc (0 : ℝ) 1 := Ioc_mem_nhdsGT one_pos
  have hL := tendsto_lintegral_mul_ofReal (P := P) (hfm.comp hX) (M := nndist f 0) (fun ω => BoundedContinuousFunction.NNReal.upper_bound f _)
    (F := fun δ ω => gmcInt β (h ω) δ ψ) (F₀ := fun ω => ∫ x, ψ x ∂gmc β (h ω)) (l := 𝓝[>] 0)
    (hI.mono fun δ hδ => (hh.integral_gmcInt hd2 β hδ.1 hδ.2 hψ hψc).1) ((hh.memLp_integral_gmc hd hβ hψ hψc).integrable (by norm_num))
    (hI.mono fun δ hδ ω => integral_nonneg fun z => mul_nonneg (hψ0 z) (gmcDens_pos β _ hδ.1 z).le)
    (fun ω => integral_nonneg hψ0) (hh.tendsto_lintegral_enorm_gmcInt_sub hd hβ hψ hψc)
  obtain ⟨R₀, hR₀⟩ := hψc.isCompact.isBounded.subset_closedBall (0 : Rd d)
  have hR := tendsto_lintegral_weight_shift (P := P) (ν := volume) hX f
    (w := fun δ z => ENNReal.ofReal (ψ z * nnK β δ z)) (w₀ := fun z => ENNReal.ofReal (ψ z * qK β z))
    (a := fun δ z i => β * covBil (τ i) (mollTest δ z)) (a₀ := fun z i => β * covLim (τ i) z)
    (fun z => ENNReal.ofReal (ψ z * Real.exp (β ^ 2 * kappaSphere d + β ^ 2 * (2 ^ d + Real.log (R₀ + 2)))))
    (hI.mono fun δ hδ => ?_) (hI.mono fun δ hδ => ?_) (hI.mono fun δ hδ => ae_of_all _ fun z => ?_) ?_ (fun _ => ENNReal.ofReal_ne_top)
    (ae_of_all _ fun z => ENNReal.tendsto_ofReal ((tendsto_nnK hd2 β z).const_mul _))
    (ae_of_all _ fun z => tendsto_pi_nhds.2 fun i => (tendsto_covBil_mollTest hd2 (τ i) z).const_mul β)
  · refine tendsto_nhds_unique (hL.congr' ?_) hR
    filter_upwards [hI] with δ hδ
    exact hh.lintegral_mul_ofReal_gmcInt hd1 β hδ.1 hψ hψc hψ0 hΦ
  · have : Continuous fun z : Rd d => nnK β δ z := by
      unfold nnK
      exact Real.continuous_exp.comp (continuous_const.sub (continuous_const.mul (continuous_sphA_mollTest hd2 hδ.1)))
    exact (hψ.mul this).measurable.ennreal_ofReal
  · exact measurable_pi_iff.2 fun i => ((continuous_covBil_mollTest_right hd2 (τ i) hδ.1).measurable.const_mul β)
  · refine ENNReal.ofReal_le_ofReal ?_
    by_cases hz : ‖z‖ ≤ R₀
    · exact mul_le_mul_of_nonneg_left (nnK_le hd2 β hδ.1 hδ.2 hz) (hψ0 z)
    · have : z ∉ tsupport ψ := fun hm => hz (by simpa using hR₀ hm)
      rw [image_eq_zero_of_notMem_tsupport this]
      simp
  · exact ((hψ.mul continuous_const).integrable_of_hasCompactSupport hψc.mul_right).lintegral_lt_top.ne

/-- **(4.c)** for a bounded continuous function of finitely many pairings and two test functions. -/
theorem IsCovField.lintegral_bc_gmc_mul (hd : 3 ≤ d) (hh : IsCovField h P) {β : ℝ} (hβ : β ^ 2 + 2 < d) {J : Type*} [Fintype J] (τ : J → TestRd d)
    (f : (J → ℝ) →ᵇ ℝ≥0) {ψ₁ ψ₂ : Rd d → ℝ} (hψ₁ : Continuous ψ₁) (hψ₁c : HasCompactSupport ψ₁) (hψ₁0 : ∀ x, 0 ≤ ψ₁ x)
    (hψ₂ : Continuous ψ₂) (hψ₂c : HasCompactSupport ψ₂) (hψ₂0 : ∀ x, 0 ≤ ψ₂ x) :
    ∫⁻ ω, (f (fun i => h ω (τ i)) : ℝ≥0∞) * ENNReal.ofReal ((∫ x, ψ₁ x ∂gmc β (h ω)) * ∫ x, ψ₂ x ∂gmc β (h ω)) ∂P =
      ∫⁻ p : Rd d × Rd d, ENNReal.ofReal (ψ₁ p.1 * ψ₂ p.2 * q2K β p.1 p.2) *
        ∫⁻ ω, (f ((fun i => h ω (τ i)) + fun i => β * covLim (τ i) p.1 + β * covLim (τ i) p.2) : ℝ≥0∞) ∂P := by
  have hd1 : 1 ≤ d := by omega
  have hd2 : 2 ≤ d := by omega
  have hdR : (3 : ℝ) ≤ d := by exact_mod_cast hd
  have := hh.isProb
  have hX : Measurable fun ω => (fun i => h ω (τ i) : J → ℝ) := measurable_pi_iff.2 fun i => hh.measurable_apply (τ i)
  have hfm : Measurable f := f.continuous.measurable
  set Φ : (TestRd d → ℝ) → ℝ≥0∞ := fun x => (f (fun i => x (τ i)) : ℝ≥0∞) with hΦdef
  have hΦ : Measurable Φ := hfm.coe_nnreal_ennreal.comp (measurable_pi_iff.2 fun i => measurable_pi_apply _)
  have hI : ∀ᶠ δ : ℝ in 𝓝[>] 0, δ ∈ Ioc (0 : ℝ) 1 := Ioc_mem_nhdsGT one_pos
  have hm₁ := hh.memLp_integral_gmc hd hβ hψ₁ hψ₁c
  have hm₂ := hh.memLp_integral_gmc hd hβ hψ₂ hψ₂c
  have : ENNReal.HolderTriple 2 2 1 := ⟨by rw [ENNReal.inv_two_add_inv_two, inv_one]⟩
  have hL := tendsto_lintegral_mul_ofReal (P := P) (hfm.comp hX) (M := nndist f 0) (fun ω => BoundedContinuousFunction.NNReal.upper_bound f _)
    (F := fun δ ω => gmcInt β (h ω) δ ψ₁ * gmcInt β (h ω) δ ψ₂) (F₀ := fun ω => (∫ x, ψ₁ x ∂gmc β (h ω)) * ∫ x, ψ₂ x ∂gmc β (h ω)) (l := 𝓝[>] 0)
    (hI.mono fun δ hδ => (hh.integral_gmcInt_mul hd2 β hδ.1 hδ.2 hδ.1 hδ.2 hψ₁ hψ₁c hψ₂ hψ₂c).1) (hm₁.integrable_mul hm₂)
    (hI.mono fun δ hδ ω => mul_nonneg (integral_nonneg fun z => mul_nonneg (hψ₁0 z) (gmcDens_pos β _ hδ.1 z).le)
      (integral_nonneg fun z => mul_nonneg (hψ₂0 z) (gmcDens_pos β _ hδ.1 z).le))
    (fun ω => mul_nonneg (integral_nonneg hψ₁0) (integral_nonneg hψ₂0)) (hh.tendsto_lintegral_enorm_gmcInt_mul_sub hd hβ hψ₁ hψ₁c hψ₂ hψ₂c)
  obtain ⟨R₁, hR₁⟩ := hψ₁c.isCompact.isBounded.subset_closedBall (0 : Rd d)
  obtain ⟨R₂, hR₂⟩ := hψ₂c.isCompact.isBounded.subset_closedBall (0 : Rd d)
  set R := max (max R₁ R₂) 0 with hRdef
  have hR0 : 0 ≤ R := le_max_right _ _
  have hψ₁R : ∀ x, ¬ ‖x‖ ≤ R → ψ₁ x = 0 := fun x hx => image_eq_zero_of_notMem_tsupport fun hm =>
    hx ((by simpa using hR₁ hm : ‖x‖ ≤ R₁).trans ((le_max_left _ _).trans (le_max_left _ _)))
  have hψ₂R : ∀ x, ¬ ‖x‖ ≤ R → ψ₂ x = 0 := fun x hx => image_eq_zero_of_notMem_tsupport fun hm =>
    hx ((by simpa using hR₂ hm : ‖x‖ ≤ R₂).trans ((le_max_right _ _).trans (le_max_left _ _)))
  have hR := tendsto_lintegral_weight_shift (P := P) (ν := (volume : Measure (Rd d × Rd d))) hX f
    (w := fun δ p => ENNReal.ofReal (ψ₁ p.1 * ψ₂ p.2 * Real.exp (aK β δ δ p.1 p.2)))
    (w₀ := fun p => ENNReal.ofReal (ψ₁ p.1 * ψ₂ p.2 * q2K β p.1 p.2))
    (a := fun δ p i => β * covBil (τ i) (mollTest δ p.1) + β * covBil (τ i) (mollTest δ p.2))
    (a₀ := fun p i => β * covLim (τ i) p.1 + β * covLim (τ i) p.2)
    (fun p => ENNReal.ofReal (ψ₁ p.1 * ψ₂ p.2 * (cAK d β R * rz (β ^ 2) (p.1 - p.2))))
    (hI.mono fun δ hδ => ?_) (hI.mono fun δ hδ => ?_) (hI.mono fun δ hδ => ?_) ?_ (fun _ => ENNReal.ofReal_ne_top) ?_ ?_
  · refine tendsto_nhds_unique (hL.congr' ?_) hR
    filter_upwards [hI] with δ hδ
    exact hh.lintegral_mul_ofReal_gmcInt_mul hd1 β hδ.1 hψ₁ hψ₁c hψ₁0 hψ₂ hψ₂c hψ₂0 hΦ
  · have h1 := continuous_sphA_mollTest hd2 hδ.1
    have h2 := continuous_logCovRd_mollTest (d := d) hd1 hδ.1
    have : Continuous fun p : Rd d × Rd d => aK β δ δ p.1 p.2 := by
      unfold aK
      exact ((continuous_const.sub (continuous_const.mul (h1.comp continuous_fst))).sub (continuous_const.mul (h1.comp continuous_snd))).add
        (continuous_const.mul h2)
    exact (((hψ₁.comp continuous_fst).mul (hψ₂.comp continuous_snd)).mul (Real.continuous_exp.comp this)).measurable.ennreal_ofReal
  · refine measurable_pi_iff.2 fun i => ?_
    exact (((continuous_covBil_mollTest_right hd2 (τ i) hδ.1).comp continuous_fst).measurable.const_mul β).add
      (((continuous_covBil_mollTest_right hd2 (τ i) hδ.1).comp continuous_snd).measurable.const_mul β)
  · filter_upwards [ae_fst_ne_snd hd1] with p hp
    refine ENNReal.ofReal_le_ofReal ?_
    have hprod : 0 ≤ ψ₁ p.1 * ψ₂ p.2 := mul_nonneg (hψ₁0 _) (hψ₂0 _)
    by_cases h1 : ‖p.1‖ ≤ R
    · by_cases h2 : ‖p.2‖ ≤ R
      · exact mul_le_mul_of_nonneg_left (exp_aK_self_le hd2 β hδ.1 hδ.2 h1 h2 hp) hprod
      · simp [hψ₂R _ h2]
    · simp [hψ₁R _ h1]
  · -- integrability of the dominating function
    obtain ⟨A₁, hA₁⟩ := hψ₁.bounded_above_of_compact_support hψ₁c
    obtain ⟨A₂, hA₂⟩ := hψ₂.bounded_above_of_compact_support hψ₂c
    have hT := integrable_triKer (d := d) (α₁ := 0) (α₂ := 0) (α₃ := β ^ 2) (R := R) hd1 le_rfl (sq_nonneg β) (by linarith)
      (by norm_num; omega) (z := 0) (by simpa using hR0)
    have hmeas : Measurable fun p : Rd d × Rd d => ψ₁ p.1 * ψ₂ p.2 * (cAK d β R * rz (β ^ 2) (p.1 - p.2)) :=
      ((hψ₁.comp continuous_fst).mul (hψ₂.comp continuous_snd)).measurable.mul
        (measurable_const.mul ((measurable_rz _).comp (measurable_fst.sub measurable_snd)))
    have hint : Integrable fun p : Rd d × Rd d => ψ₁ p.1 * ψ₂ p.2 * (cAK d β R * rz (β ^ 2) (p.1 - p.2)) := by
      refine (hT.const_mul (A₁ * A₂ * cAK d β R)).mono' hmeas.aestronglyMeasurable (ae_of_all _ fun p => ?_)
      have hnn : 0 ≤ ψ₁ p.1 * ψ₂ p.2 * (cAK d β R * rz (β ^ 2) (p.1 - p.2)) :=
        mul_nonneg (mul_nonneg (hψ₁0 _) (hψ₂0 _)) (mul_nonneg (cAK_pos d β R).le (rz_nonneg _ _))
      rw [Real.norm_of_nonneg hnn]
      by_cases hmem : p ∈ closedBall (0 : Rd d) R ×ˢ closedBall (0 : Rd d) R
      · unfold triKer
        rw [indicator_of_mem hmem]
        have e : rz (0 : ℝ) (p.1 - (0 : Rd d)) * rz (0 : ℝ) (p.2 - (0 : Rd d)) * rz (β ^ 2) (p.1 - p.2) = rz (β ^ 2) (p.1 - p.2) := by
          simp [rz]
        rw [e]
        have h1 : |ψ₁ p.1| ≤ A₁ := by simpa using hA₁ p.1
        have h2 : |ψ₂ p.2| ≤ A₂ := by simpa using hA₂ p.2
        rw [abs_of_nonneg (hψ₁0 _)] at h1
        rw [abs_of_nonneg (hψ₂0 _)] at h2
        have hc := mul_nonneg (cAK_pos d β R).le (rz_nonneg (β ^ 2) (p.1 - p.2))
        calc ψ₁ p.1 * ψ₂ p.2 * (cAK d β R * rz (β ^ 2) (p.1 - p.2))
            ≤ A₁ * A₂ * (cAK d β R * rz (β ^ 2) (p.1 - p.2)) :=
              mul_le_mul_of_nonneg_right (mul_le_mul h1 h2 (hψ₂0 _) ((hψ₁0 _).trans h1)) hc
          _ = _ := by ring
      · have h0 : ψ₁ p.1 * ψ₂ p.2 = 0 := by
          have : ¬ (‖p.1‖ ≤ R ∧ ‖p.2‖ ≤ R) := by simpa [mem_prod] using hmem
          by_cases h1 : ‖p.1‖ ≤ R
          · have h2 : ¬ ‖p.2‖ ≤ R := fun h2 => this ⟨h1, h2⟩
            simp [hψ₂R _ h2]
          · simp [hψ₁R _ h1]
        have hA : 0 ≤ A₁ * A₂ * cAK d β R := by
          have h3 : 0 ≤ A₁ := by simpa using (norm_nonneg _).trans (hA₁ 0)
          have h4 : 0 ≤ A₂ := by simpa using (norm_nonneg _).trans (hA₂ 0)
          exact mul_nonneg (mul_nonneg h3 h4) (cAK_pos d β R).le
        rw [h0, zero_mul]
        exact mul_nonneg hA (triKer_nonneg _ _ _ _ _ _)
    exact hint.lintegral_lt_top.ne
  · filter_upwards [ae_fst_ne_snd hd1] with p hp
    exact ENNReal.tendsto_ofReal ((tendsto_exp_aK hd2 β hp).const_mul _)
  · refine ae_of_all _ fun p => tendsto_pi_nhds.2 fun i => ?_
    exact ((tendsto_covBil_mollTest hd2 (τ i) p.1).const_mul β).add ((tendsto_covBil_mollTest hd2 (τ i) p.2).const_mul β)

end GMCTilings
