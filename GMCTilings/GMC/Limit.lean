import GMCTilings.GMC.Insert

/-!
# Identification of limits; first moments; no atoms

* `IsGMCLimitOn.restrict_eq`: limits on an open set are unique there.
* `IsCovField.integral_gmcInt`: `E μ^δ(f) = ∫ f n_δ`.
* `IsCovField.ae_gmc_insW`: almost surely `μ_{H - a log|·-z|, β} = |· - z|^{-aβ} μ_{H,β}`, with no atom at `z` (T1 Proposition 1.I(c), T3 Lemma 4.D's shift rule).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Filter Topology Set Metric
open scoped ENNReal CompactlySupported

namespace GMCTilings

open HigherDimLQGMetric
open HigherDimLFPP (Rd)

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {h : Ω → DistRd d}

/-- **Uniqueness on `U`.** Two limits on an open set `U` agree on `U`. -/
theorem IsGMCLimitOn.restrict_eq {β : ℝ} {g : DistRd d} {U : Set (Rd d)} (hU : IsOpen U) {μ₁ μ₂ : Measure (Rd d)}
    (h₁ : IsGMCLimitOn β g U μ₁) (h₂ : IsGMCLimitOn β g U μ₂) : μ₁.restrict U = μ₂.restrict U := by
  -- an increasing union of compacts
  obtain ⟨F, hFc, hFU, hFun, hFm⟩ := hU.exists_iUnion_isClosed
  let K : ℕ → Set (Rd d) := fun n => F n ∩ closedBall 0 n
  have hKc : ∀ n, IsCompact (K n) := fun n => (isCompact_closedBall _ _).inter_left (hFc n)
  have hKU : ∀ n, K n ⊆ U := fun n => inter_subset_left.trans (hFU n)
  have hKm : Monotone K := fun i j hij => inter_subset_inter (hFm hij) (closedBall_subset_closedBall (by exact_mod_cast hij))
  have hKun : ⋃ n, K n = U := by
    ext x
    simp only [mem_iUnion, K, mem_inter_iff, mem_closedBall_zero_iff]
    constructor
    · rintro ⟨n, h1, _⟩
      exact hFU n h1
    · intro hx
      rw [← hFun] at hx
      obtain ⟨n, hn⟩ := mem_iUnion.1 hx
      obtain ⟨m, hm⟩ := exists_nat_ge ‖x‖
      refine ⟨max n m, hFm (le_max_left _ _) hn, hm.trans ?_⟩
      exact_mod_cast le_max_right n m
  -- on each compact
  have hK : ∀ n, μ₁.restrict (K n) = μ₂.restrict (K n) := by
    intro n
    obtain ⟨χ, hχ, hχc, hχU, hχ1, hχr⟩ := exists_cutoff hU (hKc n) (hKU n)
    let w : Rd d → ℝ≥0∞ := fun x => ENNReal.ofReal (χ x)
    have hwm : Measurable w := hχ.measurable.ennreal_ofReal
    have hfin : ∀ {μ : Measure (Rd d)}, IsGMCLimitOn β g U μ → IsFiniteMeasure (μ.withDensity w) := by
      intro μ hμ
      refine ⟨?_⟩
      rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
      have h1 : ∫⁻ x, w x ∂μ ≤ ∫⁻ x, (tsupport χ).indicator 1 x ∂μ := by
        refine lintegral_mono fun x => ?_
        by_cases hx : x ∈ tsupport χ
        · rw [indicator_of_mem hx]
          simp only [Pi.one_apply, w]
          exact ENNReal.ofReal_le_one.2 (hχr x).2
        · simp only [w, image_eq_zero_of_notMem_tsupport hx, ENNReal.ofReal_zero]
          exact bot_le
      refine h1.trans_lt ?_
      rw [lintegral_indicator_one (isClosed_tsupport _).measurableSet]
      exact hμ.finite_compact _ hχc.isCompact hχU
    have := hfin h₁
    have := hfin h₂
    have heq : μ₁.withDensity w = μ₂.withDensity w := by
      refine Measure.ext_of_integral_eq_on_compactlySupported fun f => ?_
      have e : ∀ {μ : Measure (Rd d)}, ∫ x, f x ∂(μ.withDensity w) = ∫ x, f x * χ x ∂μ := by
        intro μ
        rw [integral_withDensity_eq_integral_toReal_smul hwm (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
        refine integral_congr_ae (ae_of_all _ fun x => ?_)
        simp only [w, ENNReal.toReal_ofReal (hχr x).1, smul_eq_mul]
        ring
      rw [e, e]
      have hfχ : Continuous fun x => f x * χ x := f.continuous.mul hχ
      have hfχc : HasCompactSupport fun x => f x * χ x := hχc.mul_left
      have hfχU : tsupport (fun x => f x * χ x) ⊆ U := (tsupport_mul_subset_right).trans hχU
      exact tendsto_nhds_unique (h₁.tendsto _ hfχ hfχc hfχU) (h₂.tendsto _ hfχ hfχc hfχU)
    -- `w = 1` on `K n`
    have hr : ∀ {μ : Measure (Rd d)}, (μ.withDensity w).restrict (K n) = μ.restrict (K n) := by
      intro μ
      rw [restrict_withDensity (hKc n).measurableSet]
      have hw1 : w =ᵐ[μ.restrict (K n)] fun _ => 1 := by
        filter_upwards [ae_restrict_mem (hKc n).measurableSet] with x hx
        simp [w, hχ1 x hx]
      rw [withDensity_congr_ae hw1]
      exact withDensity_one
    rw [← hr (μ := μ₁), ← hr (μ := μ₂), heq]
  -- pass to the union
  refine Measure.ext fun A hA => ?_
  rw [Measure.restrict_apply hA, Measure.restrict_apply hA, ← hKun, inter_iUnion]
  have hAm : Monotone fun n => A ∩ K n := fun i j hij => inter_subset_inter_right _ (hKm hij)
  rw [hAm.measure_iUnion, hAm.measure_iUnion]
  refine iSup_congr fun n => ?_
  have := congrArg (fun ν => ν A) (hK n)
  simpa [Measure.restrict_apply hA] using this

/-! ### First moments -/

theorem nnK_pos (β δ : ℝ) (x : Rd d) : 0 < nnK β δ x := Real.exp_pos _

/-- The upper bound of `n_δ` on bounded sets. -/
theorem nnK_le (hd : 2 ≤ d) (β : ℝ) {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) {R : ℝ} {x : Rd d} (hx : ‖x‖ ≤ R) :
    nnK β δ x ≤ Real.exp (β ^ 2 * kappaSphere d + β ^ 2 * (2 ^ d + Real.log (R + 2))) := by
  unfold nnK
  refine Real.exp_le_exp.2 ?_
  have h1 := abs_le.1 (abs_sphA_mollTest_le hd hδ hδ1 x)
  have hxl : Real.log (‖x‖ + 2) ≤ Real.log (R + 2) := Real.log_le_log (by positivity) (by linarith)
  have hβ : 0 ≤ β ^ 2 := sq_nonneg β
  have h2 : -sphA (mollTest δ x) ≤ 2 ^ d + Real.log (R + 2) := by linarith [h1.1]
  have h3 := mul_le_mul_of_nonneg_left h2 hβ
  linarith

/-- The lower bound of `n_δ` on bounded sets. -/
theorem le_nnK (hd : 2 ≤ d) (β : ℝ) {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) {R : ℝ} {x : Rd d} (hx : ‖x‖ ≤ R) :
    Real.exp (β ^ 2 * kappaSphere d - β ^ 2 * (2 ^ d + Real.log (R + 2))) ≤ nnK β δ x := by
  unfold nnK
  refine Real.exp_le_exp.2 ?_
  have h1 := abs_le.1 (abs_sphA_mollTest_le hd hδ hδ1 x)
  have hxl : Real.log (‖x‖ + 2) ≤ Real.log (R + 2) := Real.log_le_log (by positivity) (by linarith)
  have hβ : 0 ≤ β ^ 2 := sq_nonneg β
  have h2 : sphA (mollTest δ x) ≤ 2 ^ d + Real.log (R + 2) := by linarith [h1.2]
  have h3 := mul_le_mul_of_nonneg_left h2 hβ
  linarith

/-- **`E μ^δ(f) = ∫ f n_δ`.** -/
theorem IsCovField.integral_gmcInt (hd : 2 ≤ d) (hh : IsCovField h P) (β : ℝ) {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) {f : Rd d → ℝ}
    (hf : Continuous f) (hfc : HasCompactSupport f) :
    Integrable (fun ω => gmcInt β (h ω) δ f) P ∧ Integrable (fun x => f x * nnK β δ x) ∧
      ∫ ω, gmcInt β (h ω) δ f ∂P = ∫ x, f x * nnK β δ x := by
  have hd1 : 1 ≤ d := by omega
  have := hh.isProb
  let F : Ω × Rd d → ℝ := fun z => f z.2 * gmcDens β (h z.1) δ z.2
  have hFm : Measurable F := (hf.measurable.comp measurable_snd).mul (hh.measurable_gmcDens β hδ)
  have hE : ∀ x, ∫ ω, F (ω, x) ∂P = f x * nnK β δ x := by
    intro x
    simp only [F]
    rw [integral_const_mul, hh.integral_gmcDens hd1 β hδ]
  have hEn : ∀ x, ∫ ω, ‖F (ω, x)‖ ∂P = |f x| * nnK β δ x := by
    intro x
    simp only [F, norm_mul, Real.norm_eq_abs, abs_of_pos (gmcDens_pos β _ hδ _)]
    rw [integral_const_mul, hh.integral_gmcDens hd1 β hδ]
  obtain ⟨R₁, hR₁⟩ := hfc.isCompact.isBounded.subset_closedBall (0 : Rd d)
  set C := Real.exp (β ^ 2 * kappaSphere d + β ^ 2 * (2 ^ d + Real.log (R₁ + 2))) with hC
  have hbd : ∀ x, |f x| * nnK β δ x ≤ C * |f x| := by
    intro x
    by_cases h1 : x ∈ tsupport f
    · have h3 : ‖x‖ ≤ R₁ := by simpa [mem_closedBall_zero_iff] using hR₁ h1
      rw [mul_comm C]
      exact mul_le_mul_of_nonneg_left (nnK_le hd β hδ hδ1 h3) (abs_nonneg _)
    · rw [image_eq_zero_of_notMem_tsupport h1]
      simp
  have hfi : Integrable f := hf.integrable_of_hasCompactSupport hfc
  have hkerm : StronglyMeasurable fun x => ∫ ω, ‖F (ω, x)‖ ∂P := (hFm.norm.stronglyMeasurable).integral_prod_left
  have hint : Integrable F (P.prod (volume : Measure (Rd d))) := by
    rw [integrable_prod_iff' hFm.aestronglyMeasurable]
    refine ⟨ae_of_all _ fun x => ?_, ?_⟩
    · simp only [F]
      exact (hh.integrable_gmcDens β x).const_mul _
    · refine Integrable.mono' (hfi.abs.const_mul C) hkerm.aestronglyMeasurable (ae_of_all _ fun x => ?_)
      rw [hEn, Real.norm_of_nonneg (mul_nonneg (abs_nonneg _) (nnK_pos _ _ _).le)]
      exact hbd x
  have hkeri : Integrable fun x => f x * nnK β δ x := hint.integral_prod_right.congr (ae_of_all _ fun x => hE x)
  refine ⟨hint.integral_prod_left, hkeri, ?_⟩
  have := integral_integral_swap (f := fun ω x => F (ω, x)) (μ := P) (ν := (volume : Measure (Rd d))) hint
  exact this.trans (integral_congr_ae (ae_of_all _ hE))

/-- Fatou at the limit `δ ↓ 0`. -/
theorem lintegral_ofReal_limit_le [IsProbabilityMeasure P] {Y : ℝ → Ω → ℝ} {L : Ω → ℝ}
    (hm : ∀ δ, 0 < δ → Measurable (Y δ)) (hlim : ∀ᵐ ω ∂P, Tendsto (fun δ => Y δ ω) (𝓝[>] 0) (𝓝 (L ω))) {c : ℝ≥0∞}
    (hb : ∀ δ, 0 < δ → δ ≤ 1 → ∫⁻ ω, ENNReal.ofReal (Y δ ω) ∂P ≤ c) : ∫⁻ ω, ENNReal.ofReal (L ω) ∂P ≤ c := by
  let a : ℕ → ℝ := fun n => ((n : ℝ) + 1)⁻¹
  have ha : ∀ n, 0 < a n := fun n => by positivity
  have ha1 : ∀ n, a n ≤ 1 := fun n => inv_le_one_of_one_le₀ (by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)])
  have hseq : Tendsto a atTop (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun n => ha n⟩
    simpa [a] using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
  have h1 : ∫⁻ ω, ENNReal.ofReal (L ω) ∂P ≤ ∫⁻ ω, liminf (fun n => ENNReal.ofReal (Y (a n) ω)) atTop ∂P := by
    refine lintegral_mono_ae ?_
    filter_upwards [hlim] with ω hω
    have h2 : Tendsto (fun n => ENNReal.ofReal (Y (a n) ω)) atTop (𝓝 (ENNReal.ofReal (L ω))) :=
      ENNReal.continuous_ofReal.continuousAt.tendsto.comp (hω.comp hseq)
    exact h2.liminf_eq.ge
  refine h1.trans ((lintegral_liminf_le fun n => (hm _ (ha n)).ennreal_ofReal).trans ?_)
  refine liminf_le_of_frequently_le' (Frequently.of_forall fun n => hb _ (ha n) (ha1 n))

/-! ### The scaling of Riesz kernels -/

/-- `∫_{B̄(0,1)} ‖w‖^{-κ} dw`. -/
noncomputable def cBall (d : ℕ) (κ : ℝ) : ℝ := ∫ w in closedBall (0 : Rd d) 1, rz κ w

theorem cBall_nonneg (d : ℕ) (κ : ℝ) : 0 ≤ cBall d κ := integral_nonneg fun _ => rz_nonneg κ _

theorem integral_closedBall_rz {r : ℝ} (hr : 0 < r) (κ : ℝ) :
    ∫ w in closedBall (0 : Rd d) r, rz κ w = r ^ ((d : ℝ) - κ) * cBall d κ := by
  have h1 := Measure.setIntegral_comp_smul_of_pos (volume : Measure (Rd d)) (rz κ) (closedBall 0 1) hr
  rw [_root_.smul_closedBall _ _ zero_le_one, smul_zero, Real.norm_of_nonneg hr.le, mul_one, finrank_rd, smul_eq_mul] at h1
  have h2 : ∫ x in closedBall (0 : Rd d) 1, rz κ (r • x) = r ^ (-κ) * cBall d κ := by
    unfold cBall
    rw [← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    simp only [rz, norm_smul, Real.norm_of_nonneg hr.le]
    exact Real.mul_rpow hr.le (norm_nonneg _)
  rw [h2] at h1
  have hp : (0 : ℝ) < r ^ d := pow_pos hr d
  have e : r ^ ((d : ℝ) - κ) = r ^ d * r ^ (-κ) := by
    rw [sub_eq_add_neg, Real.rpow_add hr, Real.rpow_natCast]
  rw [e, mul_assoc, h1]
  field_simp

/-- The translated Riesz kernel over a ball of radius `ϱ` around a point `ϱ`-close to `y`. -/
theorem integral_ball_rz_sub_le (hd : 1 ≤ d) {κ : ℝ} (hκ : κ < d) {ϱ : ℝ} (hϱ : 0 < ϱ) {z y : Rd d} (hy : ‖y - z‖ ≤ ϱ) :
    IntegrableOn (fun x => rz κ (x - y)) (closedBall z ϱ) ∧
    ∫ x in closedBall z ϱ, rz κ (x - y) ≤ (2 * ϱ) ^ ((d : ℝ) - κ) * cBall d κ := by
  have hcut : Integrable (rzCut κ (2 * ϱ) : Rd d → ℝ) := integrable_rzCut hd hκ _
  have heq : ∀ x ∈ closedBall z ϱ, rz κ (x - y) = rzCut κ (2 * ϱ) (x - y) := by
    intro x hx
    have hmem : x - y ∈ closedBall (0 : Rd d) (2 * ϱ) := by
      rw [mem_closedBall_zero_iff]
      have h1 : ‖x - z‖ ≤ ϱ := by rwa [mem_closedBall, dist_eq_norm] at hx
      have e : x - y = (x - z) - (y - z) := by abel
      rw [e]
      have := norm_sub_le (x - z) (y - z)
      linarith
    rw [rzCut, indicator_of_mem hmem]
  have hi : IntegrableOn (fun x => rz κ (x - y)) (closedBall z ϱ) :=
    ((hcut.comp_sub_right y).integrableOn).congr_fun (fun x hx => (heq x hx).symm) measurableSet_closedBall
  refine ⟨hi, ?_⟩
  rw [setIntegral_congr_fun measurableSet_closedBall heq]
  have h2 : ∫ x in closedBall z ϱ, rzCut κ (2 * ϱ) (x - y) ≤ ∫ x, rzCut κ (2 * ϱ) (x - y) :=
    setIntegral_le_integral (hcut.comp_sub_right y) (ae_of_all _ fun _ => rzCut_nonneg _ _ _)
  refine h2.trans (le_of_eq ?_)
  rw [integral_sub_right_eq_self (fun w => rzCut κ (2 * ϱ) w) y, rzCut,
    integral_indicator measurableSet_closedBall, integral_closedBall_rz (by positivity)]

/-! ### The insertion, identified -/

/-- The field with an insertion is measurable. -/
theorem measurable_add_distOfFun {h : Ω → DistRd d} (hh : Measurable h) (f : Rd d → ℝ) :
    Measurable fun ω => h ω + distOfFun f := by
  rw [measurable_distOn_iff]
  intro φ
  simp only [add_apply]
  exact ((measurable_distOn_apply φ).comp hh).add_const _

/-- The mean of the weighted mass: a bound by the weight. -/
theorem IsCovField.lintegral_gmcInt_insW_le (hd : 3 ≤ d) (hh : IsCovField h P) {β a : ℝ} (hθ : 0 ≤ β * a) (hθd : β * a < d)
    (z : Rd d)
    {χ : Rd d → ℝ} (hχ : Continuous χ) (hχc : HasCompactSupport χ) (hχ0 : ∀ x, 0 ≤ χ x) {R : ℝ}
    (hχR : tsupport χ ⊆ closedBall 0 R) {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    ∫⁻ ω, ENNReal.ofReal (gmcInt β (h ω + distOfFun (logIns a z)) δ χ) ∂P ≤
      ENNReal.ofReal (Real.exp (β ^ 2 * kappaSphere d + β ^ 2 * (2 ^ d + Real.log (R + 2))) * Real.exp (β * a * cPotUp d) *
        ∫ x, χ x * rz (β * a) (x - z)) := by
  have hd1 : 1 ≤ d := by omega
  have hd2 : 2 ≤ d := by omega
  have hf := locallyIntegrable_logIns hd1 a z
  simp_rw [gmcInt_add_distOfFun β _ hf]
  have hwc : Continuous fun x => insW β a z δ x :=
    (continuousOn_insW hd1 β a z).comp_continuous (f := fun x : Rd d => (δ, x)) (by fun_prop) (fun x => ⟨hδ, mem_univ _⟩)
  set f' : Rd d → ℝ := fun x => χ x * Real.exp (β * mollFun (logIns a z) δ x) with hf'
  have hf'c : Continuous f' := hχ.mul hwc.rexp
  have hf'C : HasCompactSupport f' := hχc.mul_right
  obtain ⟨hi, hki, he⟩ := hh.integral_gmcInt hd2 β hδ hδ1 hf'c hf'C
  have hnn : ∀ ω, 0 ≤ gmcInt β (h ω) δ f' := fun ω =>
    gmcInt_nonneg β (h ω) hδ fun x => mul_nonneg (hχ0 x) (Real.exp_pos _).le
  rw [← ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ hnn), he]
  refine ENNReal.ofReal_le_ofReal ?_
  set Cn := Real.exp (β ^ 2 * kappaSphere d + β ^ 2 * (2 ^ d + Real.log (R + 2))) with hCn
  set Cw := Real.exp (β * a * cPotUp d) with hCw
  have hw := isWeight_insW (R₀ := R) (δ₀ := 1) (β := β) (a := a) hd1 hθ z
  have hzeta : Integrable fun x => χ x * rz (β * a) (x - z) := by
    have hl := locallyIntegrable_comp_sub (locallyIntegrable_rz hd1 hθd) z
    exact hl.integrable_smul_left_of_hasCompactSupport hχ hχc
  have hbd : ∀ᵐ x : Rd d, f' x * nnK β δ x ≤ (Cn * Cw) * (χ x * rz (β * a) (x - z)) := by
    filter_upwards [ae_ne_point hd1 z] with x hx
    by_cases hxs : x ∈ tsupport χ
    · have hxR : ‖x‖ ≤ R := by simpa [mem_closedBall_zero_iff] using hχR hxs
      have h1 := hw.exp_le δ x hδ hδ1 hxR hx
      have h2 := nnK_le hd2 β hδ hδ1 hxR
      simp only [hf']
      have h3 : Real.exp (β * mollFun (logIns a z) δ x) ≤ Cw * rz (β * a) (x - z) := h1
      calc χ x * Real.exp (β * mollFun (logIns a z) δ x) * nnK β δ x
          ≤ χ x * (Cw * rz (β * a) (x - z)) * Cn :=
            mul_le_mul (mul_le_mul_of_nonneg_left h3 (hχ0 x)) h2 (nnK_pos _ _ _).le
              (mul_nonneg (hχ0 x) (mul_nonneg (Real.exp_pos _).le (rz_nonneg _ _)))
        _ = _ := by ring
    · simp only [hf', image_eq_zero_of_notMem_tsupport hxs, zero_mul, mul_zero, le_refl]
  have h4 := integral_mono_ae hki (hzeta.const_mul (Cn * Cw)) hbd
  rw [integral_const_mul] at h4
  exact h4

/-- No atom at `z`: the mean mass of a small ball around `z` tends to `0`. -/
theorem IsCovField.ae_gmc_insW_singleton (hd : 3 ≤ d) (hh : IsCovField h P) {β a : ℝ} (hθ : 0 ≤ β * a)
    (hβ : β ^ 2 + β * a < 1) (z : Rd d) : ∀ᵐ ω ∂P, gmc β (h ω + distOfFun (logIns a z)) {z} = 0 := by
  have hd1 : 1 ≤ d := by omega
  have := hh.isProb
  have hdR : (3 : ℝ) ≤ d := by exact_mod_cast hd
  have hθd : β * a < d := by nlinarith [sq_nonneg β]
  set G : Ω → DistRd d := fun ω => h ω + distOfFun (logIns a z) with hG
  have hGm : Measurable G := measurable_add_distOfFun hh.measurable _
  have hmeas : Measurable fun ω => gmc β (G ω) {z} :=
    (Measure.measurable_coe (measurableSet_singleton z)).comp ((measurable_gmc β).comp hGm)
  have hex := hh.ae_exists_isGMCLimit_insW hd hθ hβ z
  set R := ‖z‖ + 1 with hR
  set Cn := Real.exp (β ^ 2 * kappaSphere d + β ^ 2 * (2 ^ d + Real.log (R + 2))) with hCn
  set Cw := Real.exp (β * a * cPotUp d) with hCw
  -- the bound at scale `r`
  have hscale : ∀ r : ℝ, 0 < r → r ≤ 1 → ∫⁻ ω, gmc β (G ω) {z} ∂P ≤
      ENNReal.ofReal (Cn * Cw * ((2 * r) ^ ((d : ℝ) - β * a) * cBall d (β * a))) := by
    intro r hr hr1
    obtain ⟨χ, hχ, hχc, hχU, hχ1, hχr⟩ := exists_cutoff (U := ball z r) (K := {z}) isOpen_ball isCompact_singleton
      (by simpa using hr)
    have hχR : tsupport χ ⊆ closedBall 0 R := by
      intro x hx
      have h1 := hχU hx
      rw [mem_ball, dist_eq_norm] at h1
      rw [mem_closedBall_zero_iff]
      have := norm_le_norm_add_norm_sub' x z
      rw [hR]
      linarith
    -- Fatou
    have hYm : ∀ δ, 0 < δ → Measurable fun ω => gmcInt β (G ω) δ χ := fun δ hδ =>
      (measurable_gmcInt β hδ χ hχ.measurable).comp hGm
    have hlim : ∀ᵐ ω ∂P, Tendsto (fun δ => gmcInt β (G ω) δ χ) (𝓝[>] 0) (𝓝 (∫ x, χ x ∂(gmc β (G ω)))) := by
      filter_upwards [hex] with ω hω
      exact (tendsto_gmcInt_iff β _ χ _).1 ((gmc_isGMCLimit hω).2 χ hχ hχc)
    have h1 := lintegral_ofReal_limit_le hYm hlim (c := ENNReal.ofReal (Cn * Cw * ∫ x, χ x * rz (β * a) (x - z)))
      fun δ hδ hδ1 => hh.lintegral_gmcInt_insW_le hd hθ hθd z hχ hχc (fun x => (hχr x).1) hχR hδ hδ1
    -- the mass of the point
    have h2 : ∀ᵐ ω ∂P, gmc β (G ω) {z} ≤ ENNReal.ofReal (∫ x, χ x ∂(gmc β (G ω))) := by
      refine ae_of_all _ fun ω => ?_
      have := isLocallyFiniteMeasure_gmc β (G ω)
      have hi : Integrable χ (gmc β (G ω)) := hχ.integrable_of_hasCompactSupport hχc
      rw [ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun x => (hχr x).1)]
      calc gmc β (G ω) {z} = ∫⁻ x, ({z} : Set (Rd d)).indicator 1 x ∂(gmc β (G ω)) :=
            (lintegral_indicator_one (measurableSet_singleton z)).symm
        _ ≤ _ := by
            refine lintegral_mono fun x => ?_
            by_cases hx : x ∈ ({z} : Set (Rd d))
            · rw [indicator_of_mem hx]
              have : χ x = 1 := hχ1 x hx
              simp [this]
            · rw [indicator_of_notMem hx]
              exact bot_le
    refine (lintegral_mono_ae h2).trans (h1.trans (ENNReal.ofReal_le_ofReal ?_))
    have hzeta : ∫ x, χ x * rz (β * a) (x - z) ≤ (2 * r) ^ ((d : ℝ) - β * a) * cBall d (β * a) := by
      have hb := integral_ball_rz_sub_le hd1 hθd hr (z := z) (y := z) (by simpa using hr.le)
      have e : ∫ x, χ x * rz (β * a) (x - z) = ∫ x in closedBall z r, χ x * rz (β * a) (x - z) := by
        refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => ?_).symm
        have hxs : x ∉ tsupport χ := fun h' => hx (ball_subset_closedBall (hχU h'))
        rw [image_eq_zero_of_notMem_tsupport hxs, zero_mul]
      rw [e]
      refine le_trans ?_ hb.2
      refine setIntegral_mono_on ?_ hb.1 measurableSet_closedBall fun x _ => ?_
      · have hl := locallyIntegrable_comp_sub (locallyIntegrable_rz hd1 hθd) z
        exact (hl.integrable_smul_left_of_hasCompactSupport hχ hχc).integrableOn
      · have := (hχr x).2
        have h3 := rz_nonneg (β * a) (x - z)
        nlinarith
    exact mul_le_mul_of_nonneg_left hzeta (by positivity)
  -- letting `r ↓ 0`
  have h0 : ∫⁻ ω, gmc β (G ω) {z} ∂P = 0 := by
    have hp : 0 < (d : ℝ) - β * a := by linarith
    let r : ℕ → ℝ := fun n => (1 / 2) ^ (n + 1)
    have hr : ∀ n, 0 < r n := fun n => by positivity
    have hr1 : ∀ n, r n ≤ 1 := fun n => pow_le_one₀ (by norm_num) (by norm_num)
    have hrlim : Tendsto r atTop (𝓝 0) :=
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)).comp (tendsto_add_atTop_nat 1)
    have h3 : Tendsto (fun n => (2 * r n) ^ ((d : ℝ) - β * a)) atTop (𝓝 0) := by
      have h4 := (hrlim.const_mul 2).rpow_const (p := (d : ℝ) - β * a) (Or.inr hp.le)
      simpa [Real.zero_rpow hp.ne'] using h4
    have h5 : Tendsto (fun n => ENNReal.ofReal (Cn * Cw * ((2 * r n) ^ ((d : ℝ) - β * a) * cBall d (β * a)))) atTop (𝓝 0) := by
      have h6 := ((h3.mul_const (cBall d (β * a))).const_mul (Cn * Cw))
      simp only [zero_mul, mul_zero] at h6
      have h7 := ENNReal.continuous_ofReal.continuousAt.tendsto.comp h6
      rw [ENNReal.ofReal_zero] at h7
      exact h7
    exact le_antisymm (ge_of_tendsto' h5 fun n => hscale (r n) (hr n) (hr1 n)) bot_le
  have := (lintegral_eq_zero_iff hmeas).1 h0
  exact this

theorem distOfFun_logIns_zero (hd : 1 ≤ d) (z : Rd d) : distOfFun (logIns 0 z) = (0 : DistRd d) := by
  ext φ
  rw [distOfFun_apply (locallyIntegrable_logIns hd 0 z)]
  simp [logIns]

/-- `E μ({z}) = 0`: no atom at a deterministic point. -/
theorem IsCovField.ae_gmc_singleton (hd : 3 ≤ d) (hh : IsCovField h P) {β : ℝ} (hβ : β ^ 2 < 1) (z : Rd d) :
    ∀ᵐ ω ∂P, gmc β (h ω) {z} = 0 := by
  have hd1 : 1 ≤ d := by omega
  have := hh.ae_gmc_insW_singleton hd (β := β) (a := 0) (by simp) (by simpa using hβ) z
  simpa [distOfFun_logIns_zero hd1 z] using this

/-- **Proposition 1.I(c), identification:** almost surely `μ_{H - a log|·-z|, β} = |·-z|^{-aβ} μ_{H,β}`, with no atoms at `z`. -/
theorem IsCovField.ae_gmc_insW (hd : 3 ≤ d) (hh : IsCovField h P) {β a : ℝ} (hθ : 0 ≤ β * a) (hβ : β ^ 2 + β * a < 1)
    (hβ1 : β ^ 2 < 1) (z : Rd d) :
    ∀ᵐ ω ∂P, IsGMCLimit β (h ω) (gmc β (h ω)) ∧
      IsGMCLimit β (h ω + distOfFun (logIns a z)) (gmc β (h ω + distOfFun (logIns a z))) ∧
      gmc β (h ω) {z} = 0 ∧ gmc β (h ω + distOfFun (logIns a z)) {z} = 0 ∧
      gmc β (h ω + distOfFun (logIns a z)) =
        (gmc β (h ω)).withDensity fun x => ENNReal.ofReal (Real.exp (β * logIns a z x)) := by
  have hd1 : 1 ≤ d := by omega
  have hdR : (3 : ℝ) ≤ d := by exact_mod_cast hd
  have h1 := hh.ae_exists_isGMCLimit hd (β := β) (by linarith)
  have h2 := hh.ae_exists_isGMCLimit_insW hd hθ hβ z
  have h3 := hh.ae_gmc_singleton hd hβ1 z
  have h4 := hh.ae_gmc_insW_singleton hd hθ hβ z
  filter_upwards [h1, h2, h3, h4] with ω e1 e2 e3 e4
  have l1 := gmc_isGMCLimit e1
  have l2 := gmc_isGMCLimit e2
  refine ⟨l1, l2, e3, e4, ?_⟩
  set w : Rd d → ℝ≥0∞ := fun x => ENNReal.ofReal (Real.exp (β * logIns a z x)) with hw
  have hwm : Measurable w := ((measurable_logIns a z).const_mul β).exp.ennreal_ofReal
  have hU : IsOpen ({z}ᶜ : Set (Rd d)) := isOpen_compl_singleton
  have hon := (l1.isGMCLimitOn {z}ᶜ).addFun hU (measurable_logIns a z) (locallyIntegrable_logIns hd1 a z)
    (continuousOn_logIns a z)
  have hres := (l2.isGMCLimitOn {z}ᶜ).restrict_eq hU hon
  have hG : (gmc β (h ω + distOfFun (logIns a z))).restrict {z}ᶜ = gmc β (h ω + distOfFun (logIns a z)) :=
    Measure.restrict_eq_self_of_ae_mem (by
      rw [ae_iff]
      simpa using e4)
  have hW : ((gmc β (h ω)).withDensity w).restrict {z}ᶜ = (gmc β (h ω)).withDensity w :=
    Measure.restrict_eq_self_of_ae_mem (by
      rw [ae_iff]
      have h5 : (gmc β (h ω)).withDensity w {z} = 0 := by
        rw [withDensity_apply _ (measurableSet_singleton z)]
        have : (gmc β (h ω)).restrict {z} = 0 := Measure.restrict_eq_zero.2 e3
        rw [this, lintegral_zero_measure]
      simpa using h5)
  rw [← hG, hres, hW]

end GMCTilings
