import MinkowskiContent.Identify.CondExp
import MinkowskiContent.Identify.Levy

/-!
# The mollifier limit `δ ↓ 0` at a fixed scale `t`, and the existence of `c_K` (packet MC-7)

* Abstract lemmas: from `L¹` convergence along a countably generated filter, an a.s. convergent subsequence along every
  sequence (`exists_subseq_ae_tendsto_of_lintegral`); **a deterministic factor is forced to converge**: if
  `b_i J_i → Y` in `L¹`, `J_i → J₀ ≠ 0` pointwise, then `b_i → β` and `Y = β J₀` a.s.
  (`exists_tendsto_of_lintegral_mul`); `L¹` and pointwise limits agree (`ae_eq_of_tendsto_lintegral`).
* `E[µ^δ(f) | 𝓖_t] = e^{−γ²t/2} cKFun(e^t δ) · condMassN δ` with `condMassN δ = e^{−γX₁(0)} ∫ f e^{γ (X_t+G)^{(δ)}}`
  → `condMass0 = e^{−γX₁(0)} ∫ f e^{γ(X_t+G)}` pointwise (mollification of a continuous function), and the left side
  → `E[µ(f) | 𝓖_t]` in `L¹` (LBM's `L¹` convergence `µ^δ(f) → µ(f)`, conditional expectation is an `L¹` contraction).
* **`tendsto_cKFun`**: `cKFun d γ s → cK d γ` as `s ↓ 0` (the abstract lemma on CD's standard white noise with one bump).
* **`condExp_integral_canonGMC_ae_eq`**: `E[µ(f) | 𝓖_t] = e^{−γ²t/2} c_K condMass0` a.s.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warn.classDefReducibility false

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal
open HigherDimLFPP (Rd WN IsWhiteNoise)
open HigherDimLQGMetric (DistRd TestRd ofCont)
open ConformalDimension.Chaos (hbar)
open MinkowskiContent.Field
open GMCTilings (mollField mollTest gmcDens gmcInt gmcConst)
open LBMHigherDim (canonGMC)

namespace MinkowskiContent.Identify

/-! ## Abstract limit lemmas -/

section Abstract

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- `L¹` convergence along `ℓ` gives, along every sequence tending to `ℓ`, an a.s. convergent subsequence. -/
theorem exists_subseq_ae_tendsto_of_lintegral {ι : Type*} {ℓ : Filter ι} {Z : ι → Ω → ℝ} {Y : Ω → ℝ}
    (hZm : ∀ᶠ i in ℓ, AEStronglyMeasurable (Z i) P) (hYm : AEStronglyMeasurable Y P)
    (hL : Tendsto (fun i => ∫⁻ ω, ENNReal.ofReal |Z i ω - Y ω| ∂P) ℓ (𝓝 0))
    {s : ℕ → ι} (hs : Tendsto s atTop ℓ) :
    ∃ ns : ℕ → ℕ, StrictMono ns ∧ ∀ᵐ ω ∂P, Tendsto (fun j => Z (s (ns j)) ω) atTop (𝓝 (Y ω)) := by
  obtain ⟨K, hK⟩ := eventually_atTop.1 (hs.eventually hZm)
  set s' : ℕ → ι := fun k => s (k + K) with hs'
  have hs't : Tendsto s' atTop ℓ := hs.comp (tendsto_add_atTop_nat K)
  have h1 : Tendsto (fun k => eLpNorm (Z (s' k) - Y) 1 P) atTop (𝓝 0) := by
    have e : ∀ k, eLpNorm (Z (s' k) - Y) 1 P = ∫⁻ ω, ENNReal.ofReal |Z (s' k) ω - Y ω| ∂P := by
      intro k
      rw [eLpNorm_one_eq_lintegral_enorm]
      simp_rw [Pi.sub_apply, Real.enorm_eq_ofReal_abs]
    simp_rw [e]
    exact hL.comp hs't
  obtain ⟨ns, hns, hae⟩ := (tendstoInMeasure_of_tendsto_eLpNorm one_ne_zero
    (fun k => hK (k + K) (Nat.le_add_left _ _)) hYm h1).exists_seq_tendsto_ae
  exact ⟨fun j => ns j + K, fun i j hij => Nat.add_lt_add_right (hns hij) K, hae⟩

/-- **A deterministic factor is forced to converge**: if `b_i J_i → Y` in `L¹` along `ℓ` and `J_i → J₀` pointwise with
`J₀ ≠ 0`, then `b_i → β` for some `β` and `Y = β J₀` a.s. -/
theorem exists_tendsto_of_lintegral_mul [IsProbabilityMeasure P] {ι : Type*} {ℓ : Filter ι}
    [ℓ.IsCountablyGenerated] [ℓ.NeBot] {b : ι → ℝ} {J : ι → Ω → ℝ} {J₀ Y : Ω → ℝ}
    (hJm : ∀ᶠ i in ℓ, AEStronglyMeasurable (J i) P) (hYm : AEStronglyMeasurable Y P)
    (hL : Tendsto (fun i => ∫⁻ ω, ENNReal.ofReal |b i * J i ω - Y ω| ∂P) ℓ (𝓝 0))
    (hJ : ∀ ω, Tendsto (fun i => J i ω) ℓ (𝓝 (J₀ ω))) (hJ₀ : ∀ ω, J₀ ω ≠ 0) :
    ∃ β, Tendsto b ℓ (𝓝 β) ∧ Y =ᵐ[P] fun ω => β * J₀ ω := by
  have key : ∀ s : ℕ → ι, Tendsto s atTop ℓ → ∃ ns : ℕ → ℕ, StrictMono ns ∧
      ∀ᵐ ω ∂P, Tendsto (fun j => b (s (ns j))) atTop (𝓝 (Y ω / J₀ ω)) := by
    intro s hs
    obtain ⟨ns, hns, hae⟩ := exists_subseq_ae_tendsto_of_lintegral (Z := fun i ω => b i * J i ω)
      (hJm.mono fun i hi => hi.const_mul (b i)) hYm hL hs
    refine ⟨ns, hns, ?_⟩
    filter_upwards [hae] with ω hω
    have hJs : Tendsto (fun j => J (s (ns j)) ω) atTop (𝓝 (J₀ ω)) :=
      (hJ ω).comp (hs.comp hns.tendsto_atTop)
    refine (hω.div hJs (hJ₀ ω)).congr' ?_
    filter_upwards [hJs.eventually_ne (hJ₀ ω)] with j hj
    exact mul_div_cancel_right₀ _ hj
  obtain ⟨s₀, hs₀⟩ := ℓ.exists_seq_tendsto
  obtain ⟨ns₀, -, hae₀⟩ := key s₀ hs₀
  obtain ⟨ω₀, hω₀⟩ := hae₀.exists
  have hY : ∀ᵐ ω ∂P, Y ω / J₀ ω = Y ω₀ / J₀ ω₀ := by
    filter_upwards [hae₀] with ω hω
    exact tendsto_nhds_unique hω hω₀
  refine ⟨Y ω₀ / J₀ ω₀, tendsto_of_subseq_tendsto fun s hs => ?_, ?_⟩
  · obtain ⟨ns, -, hae⟩ := key s hs
    obtain ⟨ω, hω, hω'⟩ := (hae.and hY).exists
    exact ⟨ns, hω' ▸ hω⟩
  · filter_upwards [hY] with ω hω
    rw [← hω, div_mul_cancel₀ _ (hJ₀ ω)]

/-- `L¹` and pointwise (a.s.) limits agree. -/
theorem ae_eq_of_tendsto_lintegral {ι : Type*} {ℓ : Filter ι} [ℓ.IsCountablyGenerated] [ℓ.NeBot]
    {Z : ι → Ω → ℝ} {Y Z₀ : Ω → ℝ} (hZm : ∀ᶠ i in ℓ, AEStronglyMeasurable (Z i) P)
    (hYm : AEStronglyMeasurable Y P)
    (hL : Tendsto (fun i => ∫⁻ ω, ENNReal.ofReal |Z i ω - Y ω| ∂P) ℓ (𝓝 0))
    (hZ : ∀ᵐ ω ∂P, Tendsto (fun i => Z i ω) ℓ (𝓝 (Z₀ ω))) : Y =ᵐ[P] Z₀ := by
  obtain ⟨s₀, hs₀⟩ := ℓ.exists_seq_tendsto
  obtain ⟨ns, hns, hae⟩ := exists_subseq_ae_tendsto_of_lintegral hZm hYm hL hs₀
  filter_upwards [hae, hZ] with ω h1 h2
  exact tendsto_nhds_unique h1 (h2.comp (hs₀.comp hns.tendsto_atTop))

end Abstract

/-! ## Mollification of continuous functions -/

section Moll

variable {d : ℕ}

theorem mollField_ofCont_eq (g : C(Rd d, ℝ)) (δ : ℝ) (x : Rd d) :
    mollField (ofCont g) δ x = ∫ y, mollTest δ x y * g y :=
  HigherDimLQGMetric.ofCont_apply g (mollTest δ x)

theorem tendsto_mollField_ofCont (g : C(Rd d, ℝ)) (x : Rd d) :
    Tendsto (fun δ => mollField (ofCont g) δ x) (𝓝[>] 0) (𝓝 (g x)) := by
  refine Metric.tendsto_nhds.2 fun ε hε => ?_
  obtain ⟨ρ, hρ, hρg⟩ := Metric.continuous_iff.1 g.continuous x (ε / 2) (half_pos hε)
  filter_upwards [Ioo_mem_nhdsGT hρ] with δ hδ
  rw [Real.dist_eq, mollField_ofCont_eq]
  have h := GMCTilings.abs_integral_mollTest_sub_le hδ.1
    (HigherDimLQGMetric.integrable_testOn_mul (mollTest δ x) g.continuous) (c := g x) (ε := ε / 2)
    (fun y hy => (Real.dist_eq _ _ ▸ hρg y (by rw [dist_eq_norm]; exact hy.trans hδ.2)).le)
  linarith

/-- For `x` in a compact `K` and `δ ∈ (0, 1]`, the mollification of `g` is bounded by `sup_{K + B̄(0,1)} |g|`. -/
theorem exists_abs_mollField_ofCont_le (g : C(Rd d, ℝ)) {K : Set (Rd d)} (hK : IsCompact K) :
    ∃ M : ℝ, ∀ δ : ℝ, 0 < δ → δ ≤ 1 → ∀ x ∈ K, |mollField (ofCont g) δ x| ≤ M := by
  obtain ⟨M, hM⟩ := (hK.cthickening (r := 1)).exists_bound_of_continuousOn g.continuous.continuousOn
  refine ⟨M, fun δ hδ hδ1 x hx => ?_⟩
  have h := GMCTilings.abs_integral_mollTest_sub_le hδ
    (HigherDimLQGMetric.integrable_testOn_mul (mollTest δ x) g.continuous) (c := 0) (ε := M)
    (fun y hy => by
      rw [sub_zero, ← Real.norm_eq_abs]
      refine hM y (Metric.mem_cthickening_of_dist_le y x 1 K hx ?_)
      rw [dist_eq_norm]; linarith)
  rwa [sub_zero, ← mollField_ofCont_eq] at h

/-- `∫ f e^{γ g^{(δ)}} → ∫ f e^{γ g}` as `δ ↓ 0` (`f` continuous with compact support, `g` continuous). -/
theorem tendsto_integral_exp_mollField (g : C(Rd d, ℝ)) (γ : ℝ) {f : Rd d → ℝ} (hf : Continuous f)
    (hfc : HasCompactSupport f) :
    Tendsto (fun δ => ∫ x, f x * Real.exp (γ * mollField (ofCont g) δ x)) (𝓝[>] 0)
      (𝓝 (∫ x, f x * Real.exp (γ * g x))) := by
  obtain ⟨M, hM⟩ := exists_abs_mollField_ofCont_le g hfc.isCompact
  refine tendsto_integral_filter_of_dominated_convergence (fun x => |f x| * Real.exp (|γ| * M)) ?_ ?_ ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with δ hδ
    exact (hf.mul ((GMCTilings.continuous_mollField_right (ofCont g) hδ).const_mul γ).rexp).aestronglyMeasurable
  · filter_upwards [Ioc_mem_nhdsGT one_pos] with δ hδ
    refine ae_of_all _ fun x => ?_
    by_cases hx : x ∈ tsupport f
    · rw [norm_mul, Real.norm_eq_abs, Real.norm_of_nonneg (Real.exp_pos _).le]
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (abs_nonneg _)
      calc γ * mollField (ofCont g) δ x ≤ |γ * mollField (ofCont g) δ x| := le_abs_self _
        _ = |γ| * |mollField (ofCont g) δ x| := abs_mul _ _
        _ ≤ |γ| * M := mul_le_mul_of_nonneg_left (hM δ hδ.1 hδ.2 x hx) (abs_nonneg _)
    · rw [image_eq_zero_of_notMem_tsupport hx]
      simp only [zero_mul, norm_zero, abs_zero, le_refl]
  · exact (hf.abs.mul continuous_const).integrable_of_hasCompactSupport hfc.abs.mul_right
  · exact ae_of_all _ fun x => ((tendsto_mollField_ofCont g x).const_mul γ).rexp.const_mul (f x)

end Moll

/-! ## The conditional mass and its mollifier limit -/

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {W : WN d → Ω → ℝ}

/-- `e^{−γX₁(0)} ∫ f e^{γ (X_t + G)^{(δ)}}`. -/
def condMassN [NeZero d] (P : Measure Ω) (W : WN d → Ω → ℝ) (γ t δ : ℝ) (f : Rd d → ℝ) (ω : Ω) : ℝ :=
  Real.exp (-(γ * xAvg P W ω)) * ∫ x, f x * Real.exp (γ * mollField (ofCont (cShift P W t ω)) δ x)

/-- `e^{−γX₁(0)} ∫ f e^{γ (X_t + G)}`. -/
def condMass0 [NeZero d] (P : Measure Ω) (W : WN d → Ω → ℝ) (γ t : ℝ) (f : Rd d → ℝ) (ω : Ω) : ℝ :=
  Real.exp (-(γ * xAvg P W ω)) * ∫ x, f x * Real.exp (γ * cShift P W t ω x)

theorem condMass_eq_mul [NeZero d] (γ t δ : ℝ) (f : Rd d → ℝ) (ω : Ω) :
    condMass P W γ t δ f ω = gmcConst d γ * δ ^ (γ ^ 2 / 2) * condMassN P W γ t δ f ω := by
  unfold condMass condMassN gmcInt gmcDens
  have e : (fun x => f x * (gmcConst d γ * δ ^ (γ ^ 2 / 2) *
      Real.exp (γ * mollField (ofCont (cShift P W t ω)) δ x))) =
      fun x => gmcConst d γ * δ ^ (γ ^ 2 / 2) * (f x * Real.exp (γ * mollField (ofCont (cShift P W t ω)) δ x)) := by
    funext x; ring
  rw [e, integral_const_mul]
  ring

theorem tendsto_condMassN [NeZero d] (γ t : ℝ) {f : Rd d → ℝ} (hf : Continuous f) (hfc : HasCompactSupport f)
    (ω : Ω) : Tendsto (fun δ => condMassN P W γ t δ f ω) (𝓝[>] 0) (𝓝 (condMass0 P W γ t f ω)) :=
  (tendsto_integral_exp_mollField (cShift P W t ω) γ hf hfc).const_mul _

theorem condMass0_pos [NeZero d] (γ t : ℝ) {f : Rd d → ℝ} (hf : Continuous f) (hfc : HasCompactSupport f)
    (hf0 : ∀ x, 0 ≤ f x) {x₀ : Rd d} (hx₀ : f x₀ ≠ 0) (ω : Ω) : 0 < condMass0 P W γ t f ω := by
  refine mul_pos (Real.exp_pos _) ?_
  exact (hf.mul ((cShift P W t ω).continuous.const_mul γ).rexp).integral_pos_of_hasCompactSupport_nonneg_nonzero
    hfc.mul_right (fun x => mul_nonneg (hf0 x) (Real.exp_pos _).le)
    (mul_ne_zero hx₀ (Real.exp_pos _).ne')

theorem measurable_condMassN [NeZero d] (hW : IsWhiteNoise P W) (γ : ℝ) {t δ : ℝ} (hδ : 0 < δ)
    {f : Rd d → ℝ} (hf : Measurable f) : Measurable (condMassN P W γ t δ f) := by
  have hm : Measurable fun q : Ω × Rd d => f q.2 * Real.exp (γ * mollField (ofCont (cShift P W t q.1)) δ q.2) :=
    (hf.comp measurable_snd).mul (((GMCTilings.measurable_mollField_uncurry hδ).comp
      (((HigherDimLQGMetric.Measurable.ofCont (measurable_cShift t)).comp measurable_fst).prodMk
        measurable_snd)).const_mul γ).exp
  exact (((measurable_xAvg hW).const_mul γ).neg.exp).mul hm.stronglyMeasurable.integral_prod_right'.measurable

/-! ## `L¹` convergence of the conditional expectations -/

/-- Conditional expectation given `𝓖_t` is an `L¹` contraction (lintegral form). -/
theorem lintegral_abs_condExp_sub_le [NeZero d] (hW : IsWhiteNoise P W) (t : ℝ) {g₁ g₂ : Ω → ℝ}
    (h₁ : Integrable g₁ P) (h₂ : Integrable g₂ P) :
    ∫⁻ ω, ENNReal.ofReal |P[g₁ | gSigma P W t] ω - P[g₂ | gSigma P W t] ω| ∂P ≤
      ∫⁻ ω, ENNReal.ofReal |g₁ ω - g₂ ω| ∂P := by
  have := hW.isProbabilityMeasure
  have hsub := condExp_sub h₁ h₂ (gSigma P W t)
  calc ∫⁻ ω, ENNReal.ofReal |P[g₁ | gSigma P W t] ω - P[g₂ | gSigma P W t] ω| ∂P
      = ∫⁻ ω, ENNReal.ofReal |P[g₁ - g₂ | gSigma P W t] ω| ∂P := by
        refine lintegral_congr_ae ?_
        filter_upwards [hsub] with ω h
        rw [h, Pi.sub_apply]
    _ = ENNReal.ofReal (∫ ω, |P[g₁ - g₂ | gSigma P W t] ω| ∂P) :=
        (ofReal_integral_eq_lintegral_ofReal integrable_condExp.abs (ae_of_all _ fun _ => abs_nonneg _)).symm
    _ ≤ ENNReal.ofReal (∫ ω, |(g₁ - g₂) ω| ∂P) := ENNReal.ofReal_le_ofReal (integral_abs_condExp_le _)
    _ = ∫⁻ ω, ENNReal.ofReal |g₁ ω - g₂ ω| ∂P :=
        ofReal_integral_eq_lintegral_ofReal (h₁.sub h₂).abs (ae_of_all _ fun _ => abs_nonneg _)

/-- **`L¹` convergence**: `e^{−γ²t/2} cKFun(e^t δ) condMassN δ → E[µ(f) | 𝓖_t]` as `δ ↓ 0`. -/
theorem tendsto_lintegral_condMassN_sub [NeZero d] (hd : 2 ≤ d) (hW : IsWhiteNoise P W) {γ : ℝ} (hγ : 0 < γ)
    (hγd : γ ^ 2 < 2 * d) {f : Rd d → ℝ} (hf : Continuous f) (hfc : HasCompactSupport f) (hf0 : ∀ x, 0 ≤ f x)
    {η : ℝ} (hη : 0 < η) (hfη : ∀ x, f x ≠ 0 → η ≤ |‖x‖ - 1|) {t : ℝ} (ht : 0 ≤ t)
    (htη : Real.exp (-t) ≤ η / 8) :
    Tendsto (fun δ => ∫⁻ ω, ENNReal.ofReal |Real.exp (-(γ ^ 2 / 2 * t)) * cKFun d γ (Real.exp t * δ) *
        condMassN P W γ t δ f ω - P[fun ω => ∫ x, f x ∂(canonGMC γ (hbar P W ω)) | gSigma P W t] ω| ∂P)
      (𝓝[>] 0) (𝓝 0) := by
  have := hW.isProbabilityMeasure
  have hh := ConformalDimension.Chaos.isNormalizedLGF_hbar hd hW
  have hμi := LBMHigherDim.integrable_integral_canonGMC hd hh hγ hγd hf hfc hf0
  have hL := LBMHigherDim.tendsto_lintegral_abs_gmcInt_sub_canon hd hh hγ hγd hf hfc hf0
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hL (Eventually.of_forall fun _ => bot_le) ?_
  filter_upwards [Ioc_mem_nhdsGT (show (0 : ℝ) < min (η / 4) 1 by positivity)] with δ hδ
  have hδ0 : 0 < δ := hδ.1
  have hδη : δ ≤ η / 4 := hδ.2.trans (min_le_left _ _)
  have hδ1 : δ ≤ 1 := hδ.2.trans (min_le_right _ _)
  obtain ⟨-, hce⟩ := condExp_gmcInt_hbar hd hW γ hf hfc hf0 hη hfη ht htη hδ0 hδη hδ1
  have hLi := integrable_gmcInt_hbar hd hW γ hf hfc hδ0 hδ1
  have hrw : ∀ ω, Real.exp (-(γ ^ 2 / 2 * t)) * cKFun d γ (Real.exp t * δ) * condMassN P W γ t δ f ω =
      (mgfX d γ (Real.exp t * δ)).toReal * condMass P W γ t δ f ω := by
    intro ω
    rw [condMass_eq_mul, ← gmcConst_mul_rpow_mul_mgfX γ t hδ0]
    ring
  calc ∫⁻ ω, ENNReal.ofReal |Real.exp (-(γ ^ 2 / 2 * t)) * cKFun d γ (Real.exp t * δ) * condMassN P W γ t δ f ω -
        P[fun ω => ∫ x, f x ∂(canonGMC γ (hbar P W ω)) | gSigma P W t] ω| ∂P
      = ∫⁻ ω, ENNReal.ofReal |P[fun ω => gmcInt γ (hbar P W ω) δ f | gSigma P W t] ω -
          P[fun ω => ∫ x, f x ∂(canonGMC γ (hbar P W ω)) | gSigma P W t] ω| ∂P := by
        refine lintegral_congr_ae ?_
        filter_upwards [hce] with ω hω
        rw [hrw ω, hω]
    _ ≤ _ := lintegral_abs_condExp_sub_le hW t hLi hμi

/-! ## Existence of `c_K` -/

/-- The bump `max(0, 1 − |x − x₀|)`, `x₀ = 3 e₀`, supported in the shell `2 ≤ |x| ≤ 4`. -/
def bump0 (d : ℕ) [NeZero d] (x : Rd d) : ℝ := max 0 (1 - ‖x - EuclideanSpace.single (0 : Fin d) (3 : ℝ)‖)

theorem continuous_bump0 [NeZero d] : Continuous (bump0 d) := by
  unfold bump0; fun_prop

theorem bump0_nonneg [NeZero d] (x : Rd d) : 0 ≤ bump0 d x := le_max_left _ _

theorem hasCompactSupport_bump0 [NeZero d] : HasCompactSupport (bump0 d) := by
  refine HasCompactSupport.intro (isCompact_closedBall (EuclideanSpace.single (0 : Fin d) (3 : ℝ)) 1)
    fun x hx => ?_
  rw [Metric.mem_closedBall, dist_eq_norm, not_le] at hx
  unfold bump0
  exact max_eq_left (by linarith)

theorem bump0_center [NeZero d] : bump0 d (EuclideanSpace.single (0 : Fin d) (3 : ℝ)) = 1 := by
  simp [bump0]

theorem bump0_support [NeZero d] (x : Rd d) (hx : bump0 d x ≠ 0) : 1 ≤ |‖x‖ - 1| := by
  have h1 : ‖x - EuclideanSpace.single (0 : Fin d) (3 : ℝ)‖ < 1 := by
    by_contra hn
    exact hx (max_eq_left (by linarith))
  have h3 : ‖EuclideanSpace.single (0 : Fin d) (3 : ℝ)‖ = 3 := by
    rw [PiLp.norm_single]; norm_num
  have h2 : |‖x‖ - ‖EuclideanSpace.single (0 : Fin d) (3 : ℝ)‖| ≤ ‖x - EuclideanSpace.single (0 : Fin d) (3 : ℝ)‖ :=
    abs_norm_sub_norm_le _ _
  rw [h3] at h2
  have h4 : 2 < ‖x‖ := by linarith [neg_abs_le (‖x‖ - 3)]
  rw [abs_of_pos (by linarith)]
  linarith

theorem tendsto_const_mul_nhdsGT {c : ℝ} (hc : 0 < c) :
    Tendsto (fun s : ℝ => c * s) (𝓝[>] 0) (𝓝[>] 0) := by
  refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
  · exact ((continuous_const.mul continuous_id).tendsto' (0 : ℝ) 0 (by simp)).mono_left nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin] with s hs
    exact mul_pos hc hs

theorem exp_neg_eight_le : Real.exp (-8) ≤ (1 : ℝ) / 8 := by
  have h := Real.add_one_le_exp (8 : ℝ)
  rw [Real.exp_neg, one_div]
  exact inv_anti₀ (by norm_num) (by linarith)

/-- **`c_K(s) → c_K` as `s ↓ 0`.** -/
theorem tendsto_cKFun [NeZero d] (hd : 2 ≤ d) {γ : ℝ} (hγ : 0 < γ) (hγd : γ ^ 2 < 2 * d) :
    Tendsto (cKFun d γ) (𝓝[>] 0) (𝓝 (cK d γ)) := by
  -- the standard white noise
  have hW := ConformalDimension.Field.isWhiteNoise_stdWN (d := d)
  have := hW.isProbabilityMeasure
  set P := LQGDimension.ExistAsm.stdP
  set W := ConformalDimension.Field.stdWN d
  have hL := tendsto_lintegral_condMassN_sub hd hW hγ hγd continuous_bump0 hasCompactSupport_bump0 bump0_nonneg
    one_pos (fun x hx => bump0_support x hx) (t := 8) (by norm_num) exp_neg_eight_le
  obtain ⟨β, hβ, -⟩ := exists_tendsto_of_lintegral_mul (P := P) (ℓ := 𝓝[>] (0 : ℝ))
    (b := fun δ => Real.exp (-(γ ^ 2 / 2 * 8)) * cKFun d γ (Real.exp 8 * δ))
    (J := fun δ => condMassN P W γ 8 δ (bump0 d)) (J₀ := condMass0 P W γ 8 (bump0 d))
    (by
      filter_upwards [self_mem_nhdsWithin] with δ hδ
      exact (measurable_condMassN hW γ hδ continuous_bump0.measurable).aestronglyMeasurable)
    (stronglyMeasurable_condExp.mono ((gSigma_le hW 8))).aestronglyMeasurable
    hL (fun ω => tendsto_condMassN γ 8 continuous_bump0 hasCompactSupport_bump0 ω)
    (fun ω => (condMass0_pos γ 8 continuous_bump0 hasCompactSupport_bump0 bump0_nonneg
      (x₀ := EuclideanSpace.single (0 : Fin d) (3 : ℝ)) (by rw [bump0_center]; norm_num) ω).ne')
  have hs := tendsto_const_mul_nhdsGT (Real.exp_pos (-8))
  have hcomp := (hβ.comp hs).const_mul (Real.exp (γ ^ 2 / 2 * 8))
  have hc : Tendsto (cKFun d γ) (𝓝[>] 0) (𝓝 (Real.exp (γ ^ 2 / 2 * 8) * β)) := by
    refine hcomp.congr fun s => ?_
    simp only [Function.comp_apply]
    rw [← mul_assoc, ← mul_assoc, ← Real.exp_add, ← Real.exp_add]
    simp
  exact tendsto_nhds_limUnder ⟨_, hc⟩

/-- **`E[µ(f) | 𝓖_t] = e^{−γ²t/2} c_K e^{−γX₁(0)} ∫ f e^{γ(X_t + G)}`** almost surely. -/
theorem condExp_integral_canonGMC_ae_eq [NeZero d] (hd : 2 ≤ d) (hW : IsWhiteNoise P W) {γ : ℝ} (hγ : 0 < γ)
    (hγd : γ ^ 2 < 2 * d) {f : Rd d → ℝ} (hf : Continuous f) (hfc : HasCompactSupport f) (hf0 : ∀ x, 0 ≤ f x)
    {η : ℝ} (hη : 0 < η) (hfη : ∀ x, f x ≠ 0 → η ≤ |‖x‖ - 1|) {t : ℝ} (ht : 0 ≤ t)
    (htη : Real.exp (-t) ≤ η / 8) :
    P[fun ω => ∫ x, f x ∂(canonGMC γ (hbar P W ω)) | gSigma P W t] =ᵐ[P]
      fun ω => Real.exp (-(γ ^ 2 / 2 * t)) * cK d γ * condMass0 P W γ t f ω := by
  have := hW.isProbabilityMeasure
  refine ae_eq_of_tendsto_lintegral (ℓ := 𝓝[>] (0 : ℝ))
    (Z := fun δ ω => Real.exp (-(γ ^ 2 / 2 * t)) * cKFun d γ (Real.exp t * δ) * condMassN P W γ t δ f ω) ?_
    (stronglyMeasurable_condExp.mono (gSigma_le hW t)).aestronglyMeasurable
    (tendsto_lintegral_condMassN_sub hd hW hγ hγd hf hfc hf0 hη hfη ht htη) (ae_of_all _ fun ω => ?_)
  · filter_upwards [self_mem_nhdsWithin] with δ hδ
    exact ((measurable_condMassN hW γ hδ hf.measurable).const_mul _).aestronglyMeasurable
  · have hs := tendsto_const_mul_nhdsGT (Real.exp_pos t)
    exact (((tendsto_cKFun hd hγ hγd).comp hs).const_mul _).mul (tendsto_condMassN γ t hf hfc ω)

end MinkowskiContent.Identify
