import LBMHigherDim.GMC.L1Phase.UnifMoment

/-!
# The Gram–Schmidt martingale is closed in the whole subcritical range (packet LBM-GMC1)

Blueprint L1, Theorem L1.7 (i)–(iii) in the `L¹` phase `d ≤ γ² < 2d`, for the Gram–Schmidt martingale. **Route
(deviation from steps 1–5 of the blueprint, same statements):** uniform positive moments of order `q > 1` of GMCTilings'
mollified approximations (`IsCovField.exists_lintegral_gmcInt_rpow_le`, from LBM-MOM's Kahane-based Thm L1.17 / Prop
L1.18) pass to the Gram–Schmidt martingale `M_{(n)}(F)` because `M_{(n)}(F) = lim_{δ→0} E[µ^δ(f) | ℱ_n]` (GMC2B's
`IsCovField.condExp_gmcInt`, `tendsto_projMass`), conditional expectation contracts `Lᵠ`
(`eLpNorm_condExp_le_eLpNorm`) and Fatou. An `Lᵠ`-bounded martingale (`q > 1`) is uniformly integrable, hence closed.

* `lintegral_enorm_rpow_eq`, `lintegral_enorm_condExp_rpow_le`: `Lᵠ` contraction in `lintegral` form;
* `uniformIntegrable_of_lintegral_rpow_le`: bounded in `Lᵠ`, `q > 1` ⇒ uniformly integrable (`L¹`);
* `projMass_lt_top`;
* `IsCovField.exists_lintegral_wickMass_rpow_le`: `sup_n E M_{(n)}(F)^q < ∞` (`F ≥ 0` in `C_c`, `γ² q < 2d`);
* **`IsCovField.wickGMC_L1`**: for `γ² < 2d` and `F ≥ 0` in `C_c`: `∫ F d𝔐_γ(h)` is integrable, `M_{(n)}(F) =
  E[∫ F d𝔐_γ(h) | ℱ_n]`, and `E ∫ F d𝔐_γ(h) = ∫ F` (the analogue of GMC2's `IsCovField.wickGMC_L2`);
* **`integral_integral_canonGMC_of_sq_lt_two_mul`**: `E ∫ f dΨ_α(h) = ∫ f w_α` for `α² < 2d`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Filter Topology Set Metric
open scoped ENNReal NNReal

namespace LBMHigherDim

open HigherDimLQGMetric GMCTilings
open HigherDimLFPP (Rd)

variable {d : ℕ}

section General

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- `∫⁻ ‖f‖ₑ^q = ‖f‖_{Lᵠ}^q` (`q > 0`). -/
theorem lintegral_enorm_rpow_eq {f : Ω → ℝ} {q : ℝ} (hq : 0 < q) :
    ∫⁻ ω, ‖f ω‖ₑ ^ q ∂μ = eLpNorm f (ENNReal.ofReal q) μ ^ q := by
  rw [eLpNorm_eq_eLpNorm' (by simpa using hq) ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hq.le,
    lintegral_rpow_enorm_eq_rpow_eLpNorm' hq]


/-- **Bounded in `Lᵠ` (`q > 1`) ⇒ uniformly integrable** (in `L¹`). -/
theorem uniformIntegrable_of_lintegral_rpow_le [IsFiniteMeasure μ] {ι : Type*} {f : ι → Ω → ℝ}
    (hf : ∀ i, AEStronglyMeasurable (f i) μ) {q : ℝ} (hq : 1 < q) {M : ℝ≥0∞} (hM : M ≠ ⊤)
    (h : ∀ i, ∫⁻ ω, ‖f i ω‖ₑ ^ q ∂μ ≤ M) : UniformIntegrable f 1 μ := by
  refine uniformIntegrable_of le_rfl ENNReal.one_ne_top hf fun ε hε => ?_
  have hq1 : 0 < q - 1 := by linarith
  obtain ⟨C₀, hC₀, hC⟩ := exists_div_le_ennreal hM hε
  set C : ℝ≥0 := C₀ ^ (1 / (q - 1)) with hCdef
  have hCpos : 0 < C := NNReal.rpow_pos hC₀
  have hCq : (C : ℝ≥0∞) ^ (q - 1) = C₀ := by
    rw [hCdef, ENNReal.coe_rpow_of_nonneg _ (by positivity), ← ENNReal.rpow_mul,
      one_div_mul_cancel hq1.ne', ENNReal.rpow_one]
  refine ⟨C, fun i => ?_⟩
  rw [eLpNorm_one_eq_lintegral_enorm]
  have hpt : ∀ ω, ‖({x | C ≤ ‖f i x‖₊}.indicator (f i)) ω‖ₑ ≤ ‖f i ω‖ₑ ^ q / C₀ := by
    intro ω
    by_cases hω : ω ∈ {x | C ≤ ‖f i x‖₊}
    · rw [indicator_of_mem hω, ← hCq]
      have hCa : (C : ℝ≥0∞) ≤ ‖f i ω‖ₑ := by
        simpa [enorm_eq_nnnorm] using hω
      have ha0 : ‖f i ω‖ₑ ≠ 0 := (lt_of_lt_of_le (by simpa using hCpos) hCa).ne'
      have hatop : ‖f i ω‖ₑ ≠ ⊤ := enorm_ne_top
      rw [ENNReal.le_div_iff_mul_le (Or.inl (by
        exact (ENNReal.rpow_pos (by simpa using hCpos) ENNReal.coe_ne_top).ne')) (Or.inl
        (ENNReal.rpow_ne_top_of_nonneg hq1.le ENNReal.coe_ne_top))]
      calc ‖f i ω‖ₑ * (C : ℝ≥0∞) ^ (q - 1) ≤ ‖f i ω‖ₑ * ‖f i ω‖ₑ ^ (q - 1) := by
            gcongr
        _ = ‖f i ω‖ₑ ^ q := by
            conv_lhs => arg 1; rw [← ENNReal.rpow_one ‖f i ω‖ₑ]
            rw [← ENNReal.rpow_add _ _ ha0 hatop]
            congr 1
            ring
    · rw [indicator_of_notMem hω, enorm_zero]
      exact bot_le
  calc ∫⁻ ω, ‖({x | C ≤ ‖f i x‖₊}.indicator (f i)) ω‖ₑ ∂μ ≤ ∫⁻ ω, ‖f i ω‖ₑ ^ q / C₀ ∂μ :=
        lintegral_mono hpt
    _ = (∫⁻ ω, ‖f i ω‖ₑ ^ q ∂μ) / C₀ := by
        simp_rw [div_eq_mul_inv]
        rw [lintegral_mul_const' _ _ (by simpa using hC₀.ne')]
    _ ≤ M / C₀ := by gcongr; exact h i
    _ ≤ ε := hC

end General

/-- **`Lᵠ` contraction of conditional expectations** in `lintegral` form (`q ≥ 1`). -/
theorem lintegral_enorm_condExp_rpow_le {Ω' : Type*} {m m0 : MeasurableSpace Ω'} {μ' : Measure Ω'} (f : Ω' → ℝ)
    {q : ℝ} (hq : 1 ≤ q) :
    ∫⁻ ω, ‖μ'[f | m] ω‖ₑ ^ q ∂μ' ≤ ∫⁻ ω, ‖f ω‖ₑ ^ q ∂μ' := by
  have hq0 : 0 < q := by linarith
  rw [lintegral_enorm_rpow_eq hq0, lintegral_enorm_rpow_eq hq0]
  exact ENNReal.rpow_le_rpow (eLpNorm_condExp_le_eLpNorm f (by simpa using hq)) hq0.le

/-- `E[µ^δ(f) | ℱ_n]` is finite. -/
theorem projMass_lt_top (hd : 2 ≤ d) (β : ℝ) (n : ℕ) {δ : ℝ} (hδ : 0 < δ) {f : Rd d → ℝ} (hf : Continuous f)
    (hfc : HasCompactSupport f) (g : DistRd d) : projMass β n δ f g < ⊤ := by
  unfold projMass famMass
  set c : ℝ := Real.exp (∑ i ∈ Finset.range n, g (gsTest d i) ^ 2 / 2)
  have hF : Continuous fun x => f x * nnK β δ x := hf.mul (continuous_nnK hd β hδ)
  have hFc : HasCompactSupport fun x => f x * nnK β δ x := hfc.mul_right
  calc ∫⁻ x, ENNReal.ofReal (f x * nnK β δ x) * ENNReal.ofReal (Real.exp (β * g (gsProj d n (mollTest δ x)) -
        β ^ 2 / 2 * Copy.covBil (gsProj d n (mollTest δ x)) (gsProj d n (mollTest δ x))))
      ≤ ∫⁻ x, ENNReal.ofReal (f x * nnK β δ x) * ENNReal.ofReal c := by
        refine lintegral_mono fun x => ?_
        gcongr
        exact Real.exp_le_exp.2 (wick_gsProj_le hd β n g _)
    _ = (∫⁻ x, ENNReal.ofReal (f x * nnK β δ x)) * ENNReal.ofReal c := lintegral_mul_const' _ _ ENNReal.ofReal_ne_top
    _ < ⊤ := ENNReal.mul_lt_top (hF.integrable_of_hasCompactSupport hFc).lintegral_lt_top ENNReal.ofReal_lt_top

section Field

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {h : Ω → DistRd d}

/-- **Transfer of `q`-th moments to the Gram–Schmidt martingale**: if `E µ^δ(f)^q ≤ K` for every `δ ∈ (0,1]`, then
`E M_{(n)}(f w_β)^q ≤ K` for every `n` (`f ≥ 0` in `C_c`, `q ≥ 1`). -/
theorem _root_.GMCTilings.IsCovField.lintegral_wickMass_rpow_le_of (hd : 2 ≤ d) (hh : IsCovField h P)
    {β q : ℝ} (hq : 1 ≤ q) {f : Rd d → ℝ} (hf : Continuous f) (hfc : HasCompactSupport f) (hf0 : ∀ x, 0 ≤ f x)
    {K : ℝ≥0∞} (hbd : ∀ δ, 0 < δ → δ ≤ 1 → ∫⁻ ω, ENNReal.ofReal (gmcInt β (h ω) δ f) ^ q ∂P ≤ K) (n : ℕ) :
    ∫⁻ ω, wickMass β n (h ω) (fun x => f x * gmcWeight d β x) ^ q ∂P ≤ K := by
  have hq0 : 0 ≤ q := by linarith
  set δs : ℕ → ℝ := fun k => 1 / ((k : ℝ) + 1) with hδs
  have hδpos : ∀ k, 0 < δs k := fun k => by simp only [hδs]; positivity
  have hδ1 : ∀ k, δs k ≤ 1 := fun k => by
    simp only [hδs]
    rw [div_le_one (by positivity)]
    linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
  have hδ0 : Tendsto δs atTop (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall hδpos⟩
    exact tendsto_one_div_add_atTop_nhds_zero_nat
  -- each conditional mass has `q`-th moment at most `K`
  have hstep : ∀ k, ∫⁻ ω, projMass β n (δs k) f (h ω) ^ q ∂P ≤ K := by
    intro k
    have hce := hh.condExp_gmcInt hd β n (hδpos k) (hδ1 k) hf hfc hf0
    calc ∫⁻ ω, projMass β n (δs k) f (h ω) ^ q ∂P
        = ∫⁻ ω, ‖P[fun ω => gmcInt β (h ω) (δs k) f | gsSigma d h n] ω‖ₑ ^ q ∂P := by
          refine lintegral_congr_ae ?_
          filter_upwards [hce] with ω hω
          rw [hω, Real.enorm_eq_ofReal ENNReal.toReal_nonneg,
            ENNReal.ofReal_toReal (projMass_lt_top hd β n (hδpos k) hf hfc (h ω)).ne]
      _ ≤ ∫⁻ ω, ‖gmcInt β (h ω) (δs k) f‖ₑ ^ q ∂P := lintegral_enorm_condExp_rpow_le _ hq
      _ = ∫⁻ ω, ENNReal.ofReal (gmcInt β (h ω) (δs k) f) ^ q ∂P := by
          refine lintegral_congr fun ω => ?_
          rw [Real.enorm_eq_ofReal (show 0 ≤ gmcInt β (h ω) (δs k) f from integral_nonneg fun x =>
            mul_nonneg (hf0 x) (gmcDens_pos β (h ω) (hδpos k) x).le)]
      _ ≤ K := hbd _ (hδpos k) (hδ1 k)
  -- Fatou
  have hmeas : ∀ k, AEMeasurable (fun ω => projMass β n (δs k) f (h ω) ^ q) P := fun k =>
    (((measurable_projMass_gsSigma hd β n (hδpos k) hf).mono (hh.gsSigma_le n) le_rfl).pow_const q).aemeasurable
  calc ∫⁻ ω, wickMass β n (h ω) (fun x => f x * gmcWeight d β x) ^ q ∂P
      = ∫⁻ ω, liminf (fun k => projMass β n (δs k) f (h ω) ^ q) atTop ∂P := by
        refine lintegral_congr fun ω => ?_
        have ht := ((ENNReal.continuous_rpow_const (y := q)).tendsto _).comp
          ((tendsto_projMass hd β n hf hfc hf0 (h ω)).comp hδ0)
        exact ht.liminf_eq.symm
    _ ≤ liminf (fun k => ∫⁻ ω, projMass β n (δs k) f (h ω) ^ q ∂P) atTop := lintegral_liminf_le' hmeas
    _ ≤ K := liminf_le_of_frequently_le' (Frequently.of_forall hstep)

/-- **Uniform positive moments of the Gram–Schmidt martingale** (`F = f w_β`, `f ≥ 0` in `C_c`, `1 ≤ q`, `β² q < 2d`). -/
theorem _root_.GMCTilings.IsCovField.exists_lintegral_wickMass_rpow_le (hd : 2 ≤ d) (hh : IsCovField h P)
    {β q : ℝ} (hq : 1 ≤ q) (hqβ : β ^ 2 * q < 2 * d) {f : Rd d → ℝ} (hf : Continuous f) (hfc : HasCompactSupport f)
    (hf0 : ∀ x, 0 ≤ f x) :
    ∃ K : ℝ≥0∞, K < ⊤ ∧ ∀ n, ∫⁻ ω, wickMass β n (h ω) (fun x => f x * gmcWeight d β x) ^ q ∂P ≤ K := by
  obtain ⟨K, hK, hbd⟩ := hh.exists_lintegral_gmcInt_rpow_le hd hq hqβ hf hfc hf0
  exact ⟨K, hK, hh.lintegral_wickMass_rpow_le_of hd hq hf hfc hf0 hbd⟩

/-- `γ² < 2d` ⇒ some `q > 1` has `γ² q < 2d`. -/
theorem exists_one_lt_of_sq_lt_two_mul {γ : ℝ} (hγ : γ ^ 2 < 2 * d) : ∃ q : ℝ, 1 < q ∧ γ ^ 2 * q < 2 * d := by
  set t := 2 * (d : ℝ) - γ ^ 2 with ht
  have ht0 : 0 < t := by rw [ht]; linarith
  have hg : 0 ≤ γ ^ 2 := sq_nonneg γ
  refine ⟨1 + t / (2 * (γ ^ 2 + 1)), by have : 0 < t / (2 * (γ ^ 2 + 1)) := by positivity
                                        linarith, ?_⟩
  have h1 : γ ^ 2 * (t / (2 * (γ ^ 2 + 1))) ≤ t / 2 := by
    rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  nlinarith

/-- **The Gram–Schmidt martingale is closed for every `γ² < 2d`** (Theorem L1.7 (i)–(iii) for the Gram–Schmidt
approximation; the analogue of `IsCovField.wickGMC_L2`): for `F ≥ 0` in `C_c`, with `Y_n = M_{(n)}(F)`: the limit
`∫ F d𝔐_γ(h)` is integrable, `Y_n = E[∫ F d𝔐_γ(h) | ℱ_n]`, and `E ∫ F d𝔐_γ(h) = ∫ F`. -/
theorem _root_.GMCTilings.IsCovField.wickGMC_L1 (hd : 2 ≤ d) (hh : IsCovField h P) {γ : ℝ} (hγ : γ ^ 2 < 2 * d)
    {F : Rd d → ℝ} (hF : Continuous F) (hFc : HasCompactSupport F) (hF0 : ∀ x, 0 ≤ F x) :
    Integrable (fun ω => ∫ x, F x ∂(wickGMC γ (h ω))) P ∧
    (∀ n, (fun ω => (wickMass γ n (h ω) F).toReal) =ᵐ[P]
      P[fun ω => ∫ x, F x ∂(wickGMC γ (h ω)) | gsSigma d h n]) ∧
    ∫ ω, (∫ x, F x ∂(wickGMC γ (h ω))) ∂P = ∫ x, F x := by
  obtain ⟨q, hq1, hqγ⟩ := exists_one_lt_of_sq_lt_two_mul hγ
  -- `F = f w_γ`
  set f : Rd d → ℝ := fun x => F x / gmcWeight d γ x with hfdef
  have hf : Continuous f := hF.div (continuous_gmcWeight hd γ) fun x => (gmcWeight_pos d γ x).ne'
  have hfc : HasCompactSupport f := hFc.mono' fun x hx => subset_tsupport _ fun h0 =>
    hx (by simp only [hfdef, h0, zero_div])
  have hf0 : ∀ x, 0 ≤ f x := fun x => div_nonneg (hF0 x) (gmcWeight_pos d γ x).le
  have hFf : (fun x => f x * gmcWeight d γ x) = F := by
    funext x
    simp only [hfdef]
    rw [div_mul_cancel₀ _ (gmcWeight_pos d γ x).ne']
  obtain ⟨K, hK, hKbd⟩ := hh.exists_lintegral_wickMass_rpow_le hd hq1.le hqγ hf hfc hf0
  rw [hFf] at hKbd
  set Y : ℕ → Ω → ℝ := fun n ω => (wickMass γ n (h ω) F).toReal with hY
  have hmart := hh.martingale_wickMass hd γ hF hFc hF0
  have hYm : ∀ n, AEStronglyMeasurable (Y n) P := fun n =>
    ((hmart.1 n).mono ((gsFiltration hh).le n)).aestronglyMeasurable
  have hYq : ∀ n, ∫⁻ ω, ‖Y n ω‖ₑ ^ q ∂P ≤ K := fun n => by
    refine le_of_eq_of_le (lintegral_congr fun ω => ?_) (hKbd n)
    rw [hY, Real.enorm_eq_ofReal ENNReal.toReal_nonneg, ENNReal.ofReal_toReal (wickMass_lt_top hF hFc γ n _).ne]
  have hUI := uniformIntegrable_of_lintegral_rpow_le hYm hq1 hK.ne hYq
  set L := (gsFiltration hh).limitProcess Y P with hL
  have hfin : ∫⁻ x, ENNReal.ofReal (F x) ≠ ⊤ :=
    (hF.integrable_of_hasCompactSupport hFc).lintegral_lt_top.ne
  have hbdd1 : ∀ n, eLpNorm (Y n) 1 P ≤ (∫⁻ x, ENNReal.ofReal (F x)).toNNReal := by
    intro n
    rw [eLpNorm_one_eq_lintegral_enorm]
    have e : ∀ ω, ‖Y n ω‖ₑ = wickMass γ n (h ω) F := fun ω => by
      rw [Real.enorm_eq_ofReal ENNReal.toReal_nonneg, ENNReal.ofReal_toReal (wickMass_lt_top hF hFc γ n _).ne]
    simp_rw [e]
    rw [hh.lintegral_wickMass hd γ n hF.measurable hF0, ENNReal.coe_toNNReal hfin]
  have hlimae := hmart.submartingale.ae_tendsto_limitProcess hbdd1
  have hid : L =ᵐ[P] fun ω => ∫ x, F x ∂(wickGMC γ (h ω)) := by
    filter_upwards [hlimae, hh.ae_isVagueLimitSeq_gsWick hd γ] with ω h1 h2
    refine tendsto_nhds_unique h1 ((h2.2 F hF hFc).congr fun n => ?_)
    exact integral_gsWick_eq_toReal_wickMass γ n (h ω) hF.measurable hF0
  have hLint : Integrable L P := (hmart.submartingale.memLp_limitProcess hbdd1).integrable le_rfl
  have hcond := hmart.ae_eq_condExp_limitProcess hUI
  refine ⟨hLint.congr hid, fun n => (hcond n).trans (condExp_congr_ae hid), ?_⟩
  have h0 : ∫ ω, Y 0 ω ∂P = ∫ x, F x := by
    have e0 : ∀ ω, Y 0 ω = ∫ x, F x := fun ω => by
      simp only [hY, wickMass, wickDensity_zero, mul_one]
      rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ hF0) hF.aestronglyMeasurable]
    simp_rw [e0]
    simp
  rw [← integral_congr_ae hid, ← h0, integral_congr_ae (hcond 0), integral_condExp]

end Field

end LBMHigherDim
