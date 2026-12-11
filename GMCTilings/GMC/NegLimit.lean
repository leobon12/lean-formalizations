import GMCTilings.GMC.NegFinite

/-!
# Lemma 4.E: negative moments of the chaos

`IsCovField.lintegral_integral_gmc_rpow_neg_lt_top`: for `φ₀ ≥ 0`, not zero, `E (∫ φ₀ dμ_{H,β})^{-q} < ∞` for every `q > 0`. The bound comes from the finite-dimensional step `lintegral_sf_rpow_neg_le`, through a
discretization of `φ₀ dx` by a simple function, uniformly in `δ` (T3's proof, with `E₂`, `E₃` controlled by Lemma 4.0).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Filter Topology Set Metric
open scoped ENNReal RealInnerProductSpace NNReal

namespace GMCTilings

open HigherDimLQGMetric
open HigherDimLFPP (Rd)

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {h : Ω → DistRd d}

/-- The field, in exact-variance form, over a finite set of points. -/
noncomputable def discS (β δ : ℝ) (g : DistRd d) (I : Finset (Rd d)) (p : Rd d → ℝ) : ℝ :=
  ∑ y ∈ I, p y * Real.exp (β * g (mollTest δ y) - β ^ 2 * covBil (mollTest δ y) (mollTest δ y) / 2)

/-- **The discrete negative moment.** -/
theorem IsCovField.lintegral_discS_rpow_neg_le (hh : IsCovField h P) (β δ : ℝ) (I : Finset (Rd d)) {p : Rd d → ℝ}
    (hp : ∀ y, 0 ≤ p y) {q p₀ e₂ e₃ : ℝ} (hq : 0 < q) (hp₀ : 0 < p₀) (h1 : p₀ ≤ ∑ y ∈ I, p y)
    (h2 : ∑ y ∈ I, ∑ y' ∈ I, p y * p y' * Real.exp (β ^ 2 * covBil (mollTest δ y) (mollTest δ y')) ≤ e₂)
    (h3 : ∑ y ∈ I, ∑ y' ∈ I, p y * p y' *
      (|β ^ 2 * covBil (mollTest δ y) (mollTest δ y')| * Real.exp (β ^ 2 * covBil (mollTest δ y) (mollTest δ y'))) ≤ e₃) :
    ∫⁻ ω, ENNReal.ofReal (discS β δ (h ω) I p ^ (-q)) ∂P ≤ ENNReal.ofReal (negB q p₀ e₂ e₃) := by
  classical
  have := hh.isProb
  let X : Ω → (I → ℝ) := fun ω => I.restrict fun y => h ω (mollTest δ y)
  have hX : HasGaussianLaw X P :=
    (hh.gaussian.comp_right (fun y : Rd d => mollTest δ y)).hasGaussianLaw I
  obtain ⟨v₀, hv, hmap⟩ := LQGMetric.Pitt.exists_gram_map_eq hX
  have hmean : (fun i : I => ∫ ω, X ω i ∂P) = 0 := by
    funext i
    exact hh.centered _
  rw [hmean] at hmap
  simp only [zero_add] at hmap
  have hmX : Measurable X := measurable_pi_iff.2 fun i => hh.measurable_apply _
  let v : I → EuclideanSpace ℝ I := fun i => β • v₀ i
  let p' : I → ℝ := fun i => p i
  have hinner : ∀ i j : I, ⟪v i, v j⟫ = β ^ 2 * covBil (mollTest δ (i : Rd d)) (mollTest δ (j : Rd d)) := by
    intro i j
    have h4 := hv i j
    simp only [X, Finset.restrict_def] at h4
    simp only [v, inner_smul_left, inner_smul_right, conj_trivial]
    rw [h4, hh.cov]
    ring
  have hnorm : ∀ i : I, ‖v i‖ ^ 2 = β ^ 2 * covBil (mollTest δ (i : Rd d)) (mollTest δ (i : Rd d)) := by
    intro i
    rw [← real_inner_self_eq_norm_sq, hinner]
  let G : (I → ℝ) → ℝ≥0∞ := fun y => ENNReal.ofReal ((∑ i : I, p i * Real.exp (β * y i -
    β ^ 2 * covBil (mollTest δ (i : Rd d)) (mollTest δ (i : Rd d)) / 2)) ^ (-q))
  have hGm : Measurable G := by
    refine ENNReal.measurable_ofReal.comp (Measurable.pow_const ?_ _)
    exact Finset.measurable_sum _ fun i _ => by fun_prop
  have e1 : ∀ ω, discS β δ (h ω) I p = ∑ i : I, p i * Real.exp (β * X ω i -
      β ^ 2 * covBil (mollTest δ (i : Rd d)) (mollTest δ (i : Rd d)) / 2) := by
    intro ω
    unfold discS
    exact (Finset.sum_coe_sort I fun y => p y * Real.exp (β * h ω (mollTest δ y) -
      β ^ 2 * covBil (mollTest δ y) (mollTest δ y) / 2)).symm
  have e2 : ∀ ω, ENNReal.ofReal (discS β δ (h ω) I p ^ (-q)) = G (X ω) := fun ω => by
    rw [e1]
  simp_rw [e2]
  rw [← lintegral_map hGm hmX, hmap, lintegral_map hGm (by fun_prop)]
  have e3 : ∀ ζ, G (LQGMetric.Pitt.gramCLM v₀ ζ) = ENNReal.ofReal (sf v p' ζ ^ (-q)) := by
    intro ζ
    simp only [G, sf, wf, LQGMetric.Pitt.gramCLM_apply, p']
    congr 2
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hnorm i]
    simp only [v, inner_smul_left, conj_trivial]
  simp_rw [e3]
  have hP0 : ∀ i, 0 ≤ p' i := fun i => hp _
  have hsum : p₀ ≤ ∑ i, p' i := by
    simp only [p']
    rw [Finset.sum_coe_sort I p]
    exact h1
  have he2 : e2f v p' ≤ e₂ := by
    unfold e2f
    simp_rw [hinner]
    refine le_trans (le_of_eq ?_) h2
    simp only [p']
    rw [← Finset.sum_coe_sort I fun y => ∑ y' ∈ I, p y * p y' * Real.exp (β ^ 2 * covBil (mollTest δ y) (mollTest δ y'))]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_coe_sort I fun y' => p i * p y' * Real.exp (β ^ 2 * covBil (mollTest δ (i : Rd d)) (mollTest δ y'))]
  have he3 : e3f v p' ≤ e₃ := by
    unfold e3f
    simp_rw [hinner]
    refine le_trans (le_of_eq ?_) h3
    simp only [p']
    rw [← Finset.sum_coe_sort I fun y => ∑ y' ∈ I, p y * p y' * (|β ^ 2 * covBil (mollTest δ y) (mollTest δ y')| *
      Real.exp (β ^ 2 * covBil (mollTest δ y) (mollTest δ y')))]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_coe_sort I fun y' => p i * p y' * (|β ^ 2 * covBil (mollTest δ (i : Rd d)) (mollTest δ y')| *
      Real.exp (β ^ 2 * covBil (mollTest δ (i : Rd d)) (mollTest δ y')))]
  exact lintegral_sf_rpow_neg_le hP0 hq hp₀ hsum he2 he3

/-! ### Continuity and bounds of the regularized covariance -/

theorem mollTest_translate {δ : ℝ} (hδ : 0 < δ) (v y : Rd d) : mollTest δ v y = mollTest δ 0 (y - v) := by
  rw [mollTest_apply_eq hδ, mollTest_apply_eq hδ, sub_zero]

theorem markovLogPot_mollTest_translate {δ : ℝ} (hδ : 0 < δ) (v a : Rd d) :
    markovLogPot (mollTest δ v) a = markovLogPot (mollTest δ 0) (a - v) := by
  unfold markovLogPot
  rw [← integral_sub_right_eq_self (fun z => -Real.log ‖a - v - z‖ * mollTest δ 0 z) v]
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  simp only
  rw [mollTest_translate hδ v y, sub_sub_sub_cancel_right]

theorem logCovRd_mollTest_eq {δ : ℝ} (hδ : 0 < δ) (u v : Rd d) :
    logCovRd (mollTest δ u) (mollTest δ v) = ∫ b, mollTest δ 0 b * markovLogPot (mollTest δ 0) (b + u - v) := by
  rw [logCovRd_eq_integral_mul_pot, ← integral_sub_right_eq_self
    (fun b => mollTest δ 0 b * markovLogPot (mollTest δ 0) (b + u - v)) u]
  refine integral_congr_ae (ae_of_all _ fun a => ?_)
  simp only
  rw [mollTest_translate hδ u a, markovLogPot_mollTest_translate hδ v a, sub_add_cancel]

theorem continuous_logCovRd_mollTest (hd : 1 ≤ d) {δ : ℝ} (hδ : 0 < δ) :
    Continuous fun p : Rd d × Rd d => logCovRd (mollTest δ p.1) (mollTest δ p.2) := by
  have hQ := continuous_markovLogPot hd (mollTest δ (0 : Rd d))
  simp_rw [logCovRd_mollTest_eq hδ]
  rw [← continuousOn_univ]
  refine continuousOn_integral_of_compact_support (f := fun (p : Rd d × Rd d) b =>
    mollTest δ 0 b * markovLogPot (mollTest δ 0) (b + p.1 - p.2)) (mollTest δ (0 : Rd d)).hasCompactSupport ?_ ?_
  · refine Continuous.continuousOn ?_
    exact ((mollTest δ (0 : Rd d)).continuous.comp continuous_snd).mul (hQ.comp (by fun_prop))
  · intro p b _ hb
    simp [image_eq_zero_of_notMem_tsupport hb]

theorem continuous_sphA_mollTest (hd : 2 ≤ d) {δ : ℝ} (hδ : 0 < δ) : Continuous fun x : Rd d => sphA (mollTest δ x) := by
  have hc := continuous_sphPot (d := d) hd
  have h1 := continuous_mollField_right (distOfFun (sphPot d)) hδ
  refine h1.congr fun x => ?_
  unfold mollField
  rw [distOfFun_apply hc.locallyIntegrable, sphA_eq_integral hd]

theorem continuous_covBil_mollTest (hd : 2 ≤ d) {δ : ℝ} (hδ : 0 < δ) :
    Continuous fun p : Rd d × Rd d => covBil (mollTest δ p.1) (mollTest δ p.2) := by
  have hd1 : 1 ≤ d := by omega
  simp_rw [covBil_mollTest hδ hδ]
  have h1 := continuous_sphA_mollTest (d := d) hd hδ
  exact ((((continuous_logCovRd_mollTest hd1 hδ).sub (h1.comp continuous_fst)).sub (h1.comp continuous_snd))).add continuous_const

/-- The lower bound of the regularized form on bounded sets. -/
theorem logCovRd_mollTest_ge (hd : 1 ≤ d) {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) {R : ℝ} {x y : Rd d} (hx : ‖x‖ ≤ R) (hy : ‖y‖ ≤ R) :
    -Real.log (2 * R + 3) ≤ logCovRd (mollTest δ x) (mollTest δ y) := by
  have hR : 0 ≤ R := (norm_nonneg _).trans hx
  have hlog : 0 ≤ Real.log (2 * R + 3) := Real.log_nonneg (by linarith)
  rw [logCovRd_eq_integral_mul_pot]
  have hc := continuous_markovLogPot hd (mollTest δ y)
  have hi : Integrable fun u => mollTest δ x u * markovLogPot (mollTest δ y) u :=
    ((mollTest δ x).continuous.mul hc).integrable_of_hasCompactSupport (mollTest δ x).hasCompactSupport.mul_right
  have hbd : ∀ u, mollTest δ x u * (-Real.log (2 * R + 3)) ≤ mollTest δ x u * markovLogPot (mollTest δ y) u := by
    intro u
    by_cases hu : δ ≤ ‖u - x‖
    · rw [mollTest_eq_zero hδ hu]
      simp
    · refine mul_le_mul_of_nonneg_left ?_ (mollTest_nonneg hδ x u)
      have hu' : ‖u - x‖ < δ := not_le.1 hu
      unfold markovLogPot
      have hb2 : ∀ v, mollTest δ y v * (-Real.log (2 * R + 3)) ≤ -Real.log ‖u - v‖ * mollTest δ y v := by
        intro v
        by_cases hv : δ ≤ ‖v - y‖
        · rw [mollTest_eq_zero hδ hv]
          simp
        · have hv' : ‖v - y‖ < δ := not_le.1 hv
          have hn : ‖u - v‖ ≤ 2 * R + 3 := by
            have e : u - v = (u - x) + (x - y) + (y - v) := by abel
            rw [e]
            have h1 := norm_add₃_le (a := u - x) (b := x - y) (c := y - v)
            have h2 := norm_sub_le x y
            rw [norm_sub_rev y v] at h1
            linarith
          have h3 : Real.log ‖u - v‖ ≤ Real.log (2 * R + 3) := by
            by_cases h0 : ‖u - v‖ = 0
            · rw [h0, Real.log_zero]
              exact hlog
            · exact Real.log_le_log (lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)) hn
          rw [mul_comm]
          exact mul_le_mul_of_nonneg_right (by linarith) (mollTest_nonneg hδ y v)
      have h4 := integral_mono ((integrable_mollTest δ y).mul_const _) (integrable_mul_log hd _ u) hb2
      rwa [integral_mul_const, integral_mollTest hδ, one_mul] at h4
  have h7 := integral_mono ((integrable_mollTest δ x).mul_const _) hi hbd
  rwa [integral_mul_const, integral_mollTest hδ, one_mul] at h7

/-- The constant of the lower bound of the covariance. -/
noncomputable def cCovLow (d : ℕ) (R : ℝ) : ℝ := Real.log (2 * R + 3) + 2 * (2 ^ d + Real.log (R + 2)) + |kappaSphere d|

/-- **Lemma 4.0(a), lower bound.** -/
theorem le_covBil_mollTest (hd : 2 ≤ d) {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) {R : ℝ} {x y : Rd d} (hx : ‖x‖ ≤ R) (hy : ‖y‖ ≤ R) :
    -cCovLow d R ≤ covBil (mollTest δ x) (mollTest δ y) := by
  have hd1 : 1 ≤ d := by omega
  rw [covBil_mollTest hδ hδ]
  have h1 := logCovRd_mollTest_ge hd1 hδ hδ1 hx hy
  have h2 := abs_le.1 (abs_sphA_mollTest_le hd hδ hδ1 x)
  have h3 := abs_le.1 (abs_sphA_mollTest_le hd hδ hδ1 y)
  have hxl : Real.log (‖x‖ + 2) ≤ Real.log (R + 2) := Real.log_le_log (by positivity) (by linarith)
  have hyl : Real.log (‖y‖ + 2) ≤ Real.log (R + 2) := Real.log_le_log (by positivity) (by linarith)
  have h5 := neg_abs_le (kappaSphere d)
  unfold cCovLow
  linarith [h2.2, h3.2]

/-! ### Discretization -/

/-- The integral against a function of a simple function is a finite sum. -/
theorem integral_mul_comp_simple (T : SimpleFunc (Rd d) (Rd d)) {φ : Rd d → ℝ} (hφ : Integrable φ) (g : Rd d → ℝ) :
    ∫ x, φ x * g (T x) = ∑ y ∈ T.range, (∫ x in T ⁻¹' {y}, φ x) * g y := by
  have hpt : ∀ x, φ x * g (T x) = ∑ y ∈ T.range, (T ⁻¹' {y}).indicator φ x * g y := by
    intro x
    rw [Finset.sum_eq_single (T x)]
    · have : x ∈ T ⁻¹' {T x} := rfl
      rw [indicator_of_mem this]
    · intro y _ hy
      have : x ∉ T ⁻¹' {y} := fun h' => hy h'.symm
      rw [indicator_of_notMem this, zero_mul]
    · intro h'
      exact absurd (SimpleFunc.mem_range_self T x) h'
  simp_rw [hpt]
  have hint : ∀ y ∈ T.range, Integrable fun x => (T ⁻¹' {y}).indicator φ x * g y := fun y _ =>
    (hφ.indicator (T.measurableSet_fiber y)).mul_const _
  rw [integral_finsetSum _ hint]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [integral_mul_const, integral_indicator (T.measurableSet_fiber y)]

/-- The weights of the discretization are nonnegative. -/
theorem simple_weight_nonneg (T : SimpleFunc (Rd d) (Rd d)) {φ : Rd d → ℝ} (hφ : ∀ x, 0 ≤ φ x) (y : Rd d) :
    0 ≤ ∫ x in T ⁻¹' {y}, φ x := integral_nonneg hφ

/-- A double sum as an iterated integral. -/
theorem double_sum_eq (T : SimpleFunc (Rd d) (Rd d)) {φ : Rd d → ℝ} (hφ : Integrable φ) (f : Rd d → Rd d → ℝ) :
    ∑ y ∈ T.range, ∑ y' ∈ T.range, (∫ x in T ⁻¹' {y}, φ x) * (∫ x in T ⁻¹' {y'}, φ x) * f y y' =
      ∫ x, φ x * ∫ x', φ x' * f (T x) (T x') := by
  have h1 : ∀ y, ∫ x', φ x' * f y (T x') = ∑ y' ∈ T.range, (∫ x in T ⁻¹' {y'}, φ x) * f y y' := fun y =>
    integral_mul_comp_simple T hφ (f y)
  rw [integral_mul_comp_simple T hφ (fun y => ∫ x', φ x' * f y (T x'))]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [h1, Finset.mul_sum]
  refine Finset.sum_congr rfl fun y' _ => ?_
  ring

/-- The double integral at the discretization converges. -/
theorem tendsto_double_simple {φ : Rd d → ℝ} (hφ : Continuous φ) (hφc : HasCompactSupport φ) {y₀ : Rd d}
    (h₀ : y₀ ∈ tsupport φ) {f : Rd d × Rd d → ℝ} (hf : Continuous f) :
    Tendsto (fun n => ∫ x, φ x * ∫ x', φ x' * f (SimpleFunc.approxOn id measurable_id (tsupport φ) y₀ h₀ n x,
        SimpleFunc.approxOn id measurable_id (tsupport φ) y₀ h₀ n x')) atTop
      (𝓝 (∫ x, φ x * ∫ x', φ x' * f (x, x'))) := by
  set K := tsupport φ with hK
  have hKc : IsCompact K := hφc
  set T : ℕ → SimpleFunc (Rd d) (Rd d) := fun n => SimpleFunc.approxOn id measurable_id K y₀ h₀ n with hT
  have hTm : ∀ n x, T n x ∈ K := fun n x => SimpleFunc.approxOn_mem measurable_id h₀ n x
  have hTl : ∀ x ∈ K, Tendsto (fun n => T n x) atTop (𝓝 x) := fun x hx =>
    SimpleFunc.tendsto_approxOn measurable_id h₀ (subset_closure hx)
  obtain ⟨M, hM⟩ := (hKc.prod hKc).exists_bound_of_continuousOn hf.continuousOn
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM (y₀, y₀) ⟨h₀, h₀⟩)
  have hφi : Integrable φ := hφ.integrable_of_hasCompactSupport hφc
  have hmeasS : ∀ n (G : Rd d → ℝ), AEStronglyMeasurable (fun x => φ x * G (T n x)) := by
    intro n G
    have : Measurable fun x => G (T n x) := ((T n).map G).measurable
    exact (hφ.measurable.mul this).aestronglyMeasurable
  have hinnerBound : ∀ n (y : Rd d), y ∈ K → ‖∫ x', φ x' * f (y, T n x')‖ ≤ M * ∫ x', |φ x'| := by
    intro n y hy
    rw [← integral_const_mul]
    refine norm_integral_le_of_norm_le (hφi.abs.const_mul M) (ae_of_all _ fun x' => ?_)
    rw [norm_mul, Real.norm_eq_abs, mul_comm]
    exact mul_le_mul_of_nonneg_right (hM _ ⟨hy, hTm n x'⟩) (abs_nonneg _)
  refine tendsto_integral_of_dominated_convergence (fun x => |φ x| * (M * ∫ x', |φ x'|)) (fun n => ?_)
    (hφi.abs.mul_const _) (fun n => ae_of_all _ fun x => ?_) (ae_of_all _ fun x => ?_)
  · exact hmeasS n fun y => ∫ x', φ x' * f (y, T n x')
  · rw [norm_mul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (hinnerBound n _ (hTm n x)) (abs_nonneg _)
  · by_cases hx : x ∈ K
    · refine Tendsto.const_mul _ ?_
      refine tendsto_integral_of_dominated_convergence (fun x' => |φ x'| * M) (fun n => ?_)
        (hφi.abs.mul_const _) (fun n => ae_of_all _ fun x' => ?_) (ae_of_all _ fun x' => ?_)
      · exact hmeasS n fun y => f (T n x, y)
      · rw [norm_mul, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_left (hM _ ⟨hTm n x, hTm n x'⟩) (abs_nonneg _)
      · by_cases hx' : x' ∈ K
        · exact Tendsto.const_mul _ ((hf.tendsto _).comp ((hTl x hx).prodMk_nhds (hTl x' hx')))
        · simp [image_eq_zero_of_notMem_tsupport hx']
    · simp [image_eq_zero_of_notMem_tsupport hx]

/-- The single integral at the discretization converges. -/
theorem tendsto_single_simple {φ : Rd d → ℝ} (hφ : Continuous φ) (hφc : HasCompactSupport φ) {y₀ : Rd d}
    (h₀ : y₀ ∈ tsupport φ) {g : Rd d → ℝ} (hg : Continuous g) :
    Tendsto (fun n => ∫ x, φ x * g (SimpleFunc.approxOn id measurable_id (tsupport φ) y₀ h₀ n x)) atTop
      (𝓝 (∫ x, φ x * g x)) := by
  set K := tsupport φ with hK
  have hKc : IsCompact K := hφc
  set T : ℕ → SimpleFunc (Rd d) (Rd d) := fun n => SimpleFunc.approxOn id measurable_id K y₀ h₀ n with hT
  have hTm : ∀ n x, T n x ∈ K := fun n x => SimpleFunc.approxOn_mem measurable_id h₀ n x
  have hTl : ∀ x ∈ K, Tendsto (fun n => T n x) atTop (𝓝 x) := fun x hx =>
    SimpleFunc.tendsto_approxOn measurable_id h₀ (subset_closure hx)
  obtain ⟨M, hM⟩ := hKc.exists_bound_of_continuousOn hg.continuousOn
  have hφi : Integrable φ := hφ.integrable_of_hasCompactSupport hφc
  refine tendsto_integral_of_dominated_convergence (fun x => |φ x| * M) (fun n => ?_)
    (hφi.abs.mul_const _) (fun n => ae_of_all _ fun x => ?_) (ae_of_all _ fun x => ?_)
  · have : Measurable fun x => g (T n x) := ((T n).map g).measurable
    exact (hφ.measurable.mul this).aestronglyMeasurable
  · rw [norm_mul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (hM _ (hTm n x)) (abs_nonneg _)
  · by_cases hx : x ∈ K
    · exact Tendsto.const_mul _ ((hg.tendsto _).comp (hTl x hx))
    · simp [image_eq_zero_of_notMem_tsupport hx]

/-- The uniform bound of a double integral with a Riesz singularity. -/
theorem double_integral_le (hd : 1 ≤ d) {φ : Rd d → ℝ} (hφ : Continuous φ) (hφc : HasCompactSupport φ) (hφ0 : ∀ x, 0 ≤ φ x)
    {A₀ R : ℝ} (hA₀ : ∀ x, φ x ≤ A₀) (hφR : tsupport φ ⊆ closedBall 0 R) {f : Rd d → Rd d → ℝ} (hf0 : ∀ x x', 0 ≤ f x x')
    {c₁ c₂ κ : ℝ} (hc₂ : 0 ≤ c₂) (hκ : κ < d)
    (hfb : ∀ x x', ‖x‖ ≤ R → ‖x'‖ ≤ R → x ≠ x' → f x x' ≤ c₁ + c₂ * rz κ (x' - x)) :
    ∫ x, φ x * ∫ x', φ x' * f x x' ≤
      (∫ x, φ x) * (A₀ * (c₁ * (volume (closedBall (0 : Rd d) R)).toReal + c₂ * cRz d κ R)) := by
  have hφi : Integrable φ := hφ.integrable_of_hasCompactSupport hφc
  have hA00 : 0 ≤ A₀ := (hφ0 0).trans (hA₀ 0)
  set V := (volume (closedBall (0 : Rd d) R)).toReal with hV
  set B := A₀ * (c₁ * V + c₂ * cRz d κ R) with hB
  have hind : Integrable ((closedBall (0 : Rd d) R).indicator fun _ => (1 : ℝ)) := by
    rw [integrable_indicator_iff measurableSet_closedBall]
    exact integrableOn_const (hs := (isCompact_closedBall (0 : Rd d) R).measure_lt_top.ne)
  have hinner : ∀ x, ‖x‖ ≤ R → ∫ x', φ x' * f x x' ≤ B := by
    intro x hx
    have hg : Integrable fun x' => A₀ * (c₁ * (closedBall (0 : Rd d) R).indicator (fun _ => (1 : ℝ)) x' +
        c₂ * rzCut κ (2 * R) (x' - x)) :=
      ((hind.const_mul c₁).add ((integrable_rzCut_sub hd hκ R x).const_mul c₂)).const_mul A₀
    have hle : ∀ᵐ x', φ x' * f x x' ≤ A₀ * (c₁ * (closedBall (0 : Rd d) R).indicator (fun _ => (1 : ℝ)) x' +
        c₂ * rzCut κ (2 * R) (x' - x)) := by
      filter_upwards [ae_ne_point hd x] with x' hx'
      by_cases hmem : x' ∈ closedBall (0 : Rd d) R
      · have hx'R : ‖x'‖ ≤ R := by simpa [mem_closedBall_zero_iff] using hmem
        rw [indicator_of_mem hmem, mul_one, ← rz_sub_eq_rzCut hx'R hx]
        exact mul_le_mul (hA₀ x') (hfb x x' hx hx'R (Ne.symm hx')) (hf0 _ _) hA00
      · have hs : x' ∉ tsupport φ := fun h' => hmem (hφR h')
        rw [image_eq_zero_of_notMem_tsupport hs, indicator_of_notMem hmem, zero_mul, mul_zero, zero_add]
        exact mul_nonneg hA00 (mul_nonneg hc₂ (rzCut_nonneg _ _ _))
    have h1 := integral_mono_of_nonneg (ae_of_all _ fun x' => mul_nonneg (hφ0 x') (hf0 x x')) hg hle
    refine h1.trans (le_of_eq ?_)
    rw [integral_const_mul, integral_add (hind.const_mul c₁) ((integrable_rzCut_sub hd hκ R x).const_mul c₂),
      integral_const_mul, integral_const_mul, integral_rzCut_sub, integral_indicator measurableSet_closedBall,
      setIntegral_const]
    simp only [smul_eq_mul, mul_one]
    rfl
  have hle : ∀ x, φ x * ∫ x', φ x' * f x x' ≤ φ x * B := by
    intro x
    by_cases hmem : x ∈ closedBall (0 : Rd d) R
    · exact mul_le_mul_of_nonneg_left (hinner x (by simpa [mem_closedBall_zero_iff] using hmem)) (hφ0 x)
    · have hs : x ∉ tsupport φ := fun h' => hmem (hφR h')
      simp [image_eq_zero_of_notMem_tsupport hs]
  have h2 := integral_mono_of_nonneg
    (ae_of_all _ fun x => mul_nonneg (hφ0 x) (integral_nonneg fun x' => mul_nonneg (hφ0 x') (hf0 x x')))
    (hφi.mul_const B) (ae_of_all _ hle)
  rwa [integral_mul_const] at h2

/-- `|t| e^t ≤ c + e^{2t}` for `t ≥ -c`. -/
theorem abs_mul_exp_le {t c : ℝ} (ht : -c ≤ t) : |t| * Real.exp t ≤ c + Real.exp (2 * t) := by
  rcases le_total 0 t with h0 | h0
  · rw [abs_of_nonneg h0]
    have hc : 0 ≤ c ∨ c < 0 := le_or_gt 0 c
    have h1 := Real.add_one_le_exp t
    have h2 : Real.exp (2 * t) = Real.exp t * Real.exp t := by rw [two_mul, Real.exp_add]
    have h3 := Real.exp_pos t
    rcases hc with hc | hc
    · rw [h2]
      nlinarith
    · -- `c < 0` and `t ≥ -c > 0`: `t e^t + |c| ≤ e^{2t}`
      rw [h2]
      have h4 : -c ≤ t := ht
      nlinarith [Real.add_one_le_exp t]
  · rw [abs_of_nonpos h0]
    have h1 : Real.exp t ≤ 1 := Real.exp_le_one_iff.2 h0
    have h2 : -t * Real.exp t ≤ -t := by nlinarith [Real.exp_pos t]
    have h3 := Real.exp_pos (2 * t)
    linarith

/-! ### The negative moment at scale `δ` -/

/-- The exact-variance density. -/
noncomputable def exactN (β δ : ℝ) (g : DistRd d) (x : Rd d) : ℝ :=
  Real.exp (β * g (mollTest δ x) - β ^ 2 * covBil (mollTest δ x) (mollTest δ x) / 2)

theorem exactN_pos (β δ : ℝ) (g : DistRd d) (x : Rd d) : 0 < exactN β δ g x := Real.exp_pos _

theorem continuous_exactN (hd : 2 ≤ d) (β : ℝ) {δ : ℝ} (hδ : 0 < δ) (g : DistRd d) : Continuous (exactN β δ g) := by
  unfold exactN
  have hG := continuous_covBil_mollTest (d := d) hd hδ
  have hp : Continuous fun x : Rd d => ((x, x) : Rd d × Rd d) := continuous_id.prodMk continuous_id
  have h1 := hG.comp hp
  have h2 : Continuous fun x : Rd d => g (mollTest δ x) := continuous_mollField_right g hδ
  exact ((continuous_const.mul h2).sub ((continuous_const.mul h1).div_const 2)).rexp

/-- `D_δ = n_δ N_δ`. -/
theorem gmcDens_eq_mul (hd : 1 ≤ d) (β : ℝ) (g : DistRd d) {δ : ℝ} (hδ : 0 < δ) (x : Rd d) :
    gmcDens β g δ x = nnK β δ x * exactN β δ g x := by
  unfold gmcDens mollField gmcConst nnK exactN
  rw [covBil_mollTest_self hd hδ, Real.rpow_def_of_pos hδ, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
  congr 1
  ring

/-- The bound of `E₂`. -/
noncomputable def e2Bar (d : ℕ) (β p A₀ R : ℝ) : ℝ := p * (A₀ * (0 * (volume (closedBall (0 : Rd d) R)).toReal +
  Real.exp (β ^ 2 * cCov d R) * cRz d (β ^ 2) R))

/-- The bound of `E₃`. -/
noncomputable def e3Bar (d : ℕ) (β p A₀ R : ℝ) : ℝ := p * (A₀ * (β ^ 2 * cCovLow d R * (volume (closedBall (0 : Rd d) R)).toReal +
  Real.exp (2 * β ^ 2 * cCov d R) * cRz d (2 * β ^ 2) R))

/-- **The negative moment at scale `δ`, uniformly in `δ`.** -/
theorem IsCovField.lintegral_exactS_rpow_neg_le (hd : 3 ≤ d) (hh : IsCovField h P) (β : ℝ) {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    {φ : Rd d → ℝ} (hφ : Continuous φ) (hφc : HasCompactSupport φ) (hφ0 : ∀ x, 0 ≤ φ x) {A₀ R : ℝ} (hA₀ : ∀ x, φ x ≤ A₀)
    (hφR : tsupport φ ⊆ closedBall 0 R) (hp : 0 < ∫ x, φ x) {q : ℝ} (hq : 0 < q) (hβ : 2 * β ^ 2 < d) :
    ∫⁻ ω, ENNReal.ofReal ((∫ x, φ x * exactN β δ (h ω) x) ^ (-q)) ∂P ≤
      ENNReal.ofReal (negB q (∫ x, φ x) (e2Bar d β (∫ x, φ x) A₀ R + 1) (e3Bar d β (∫ x, φ x) A₀ R + 1)) := by
  have hd1 : 1 ≤ d := by omega
  have hd2 : 2 ≤ d := by omega
  have := hh.isProb
  have hβ0 : 0 ≤ β ^ 2 := sq_nonneg β
  have hφi : Integrable φ := hφ.integrable_of_hasCompactSupport hφc
  -- a point of the support
  obtain ⟨x₁, hx₁⟩ : ∃ x, φ x ≠ 0 := by
    by_contra hn
    push Not at hn
    have : ∫ x, φ x = 0 := by simp [hn]
    linarith
  have hy₀ : x₁ ∈ tsupport φ := subset_tsupport φ hx₁
  have hR0 : 0 ≤ R := by
    have := hφR hy₀
    rw [mem_closedBall_zero_iff] at this
    exact (norm_nonneg _).trans this
  set T : ℕ → SimpleFunc (Rd d) (Rd d) := fun n => SimpleFunc.approxOn id measurable_id (tsupport φ) x₁ hy₀ n with hT
  let pw : ℕ → Rd d → ℝ := fun n y => ∫ x in T n ⁻¹' {y}, φ x
  have hpw : ∀ n y, 0 ≤ pw n y := fun n y => simple_weight_nonneg (T n) hφ0 y
  -- the kernels
  let f₂ : Rd d × Rd d → ℝ := fun p => Real.exp (β ^ 2 * covBil (mollTest δ p.1) (mollTest δ p.2))
  let f₃ : Rd d × Rd d → ℝ := fun p => |β ^ 2 * covBil (mollTest δ p.1) (mollTest δ p.2)| *
    Real.exp (β ^ 2 * covBil (mollTest δ p.1) (mollTest δ p.2))
  have hcC := continuous_covBil_mollTest (d := d) hd2 hδ
  have hf₂c : Continuous f₂ := (continuous_const.mul hcC).rexp
  have hf₃c : Continuous f₃ := (continuous_const.mul hcC).abs.mul (continuous_const.mul hcC).rexp
  have hlim₂ := tendsto_double_simple hφ hφc hy₀ hf₂c
  have hlim₃ := tendsto_double_simple hφ hφc hy₀ hf₃c
  -- the uniform bounds
  have hb₂ : ∫ x, φ x * ∫ x', φ x' * f₂ (x, x') ≤ e2Bar d β (∫ x, φ x) A₀ R := by
    refine double_integral_le hd1 hφ hφc hφ0 hA₀ hφR (f := fun x x' => f₂ (x, x')) (fun x x' => (Real.exp_pos _).le)
      (κ := β ^ 2) (c₁ := 0) (Real.exp_pos _).le (by linarith) fun x x' hx hx' hne => ?_
    have hr : 0 < ‖x' - x‖ := norm_pos_iff.2 (sub_ne_zero.2 (Ne.symm hne))
    have h1 := covBil_mollTest_le hd2 hδ hδ1 hx hx' hne
    rw [norm_sub_rev x x'] at h1
    have h2 := mul_le_mul_of_nonneg_left h1 hβ0
    rw [zero_add]
    refine (Real.exp_le_exp.2 (h2.trans (le_of_eq (?_ : _ = β ^ 2 * cCov d R + Real.log ‖x' - x‖ * (-β ^ 2))))).trans (le_of_eq ?_)
    · ring
    · rw [Real.exp_add]
      unfold rz
      rw [Real.rpow_def_of_pos hr]
  have hb₃ : ∫ x, φ x * ∫ x', φ x' * f₃ (x, x') ≤ e3Bar d β (∫ x, φ x) A₀ R := by
    refine double_integral_le hd1 hφ hφc hφ0 hA₀ hφR (f := fun x x' => f₃ (x, x'))
      (fun x x' => mul_nonneg (abs_nonneg _) (Real.exp_pos _).le) (κ := 2 * β ^ 2) (c₁ := β ^ 2 * cCovLow d R)
      (Real.exp_pos _).le hβ fun x x' hx hx' hne => ?_
    have hr : 0 < ‖x' - x‖ := norm_pos_iff.2 (sub_ne_zero.2 (Ne.symm hne))
    have h1 := covBil_mollTest_le hd2 hδ hδ1 hx hx' hne
    rw [norm_sub_rev x x'] at h1
    have hl := le_covBil_mollTest hd2 hδ hδ1 hx hx'
    have hl2 : -(β ^ 2 * cCovLow d R) ≤ β ^ 2 * covBil (mollTest δ x) (mollTest δ x') := by
      have := mul_le_mul_of_nonneg_left hl hβ0
      linarith
    refine (abs_mul_exp_le hl2).trans (add_le_add_right ?_ _)
    have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 2 * β ^ 2)
    have e : 2 * (β ^ 2 * covBil (mollTest δ x) (mollTest δ x')) = 2 * β ^ 2 * covBil (mollTest δ x) (mollTest δ x') := by ring
    rw [e]
    refine (Real.exp_le_exp.2 (h2.trans (le_of_eq (?_ : _ = 2 * β ^ 2 * cCov d R + Real.log ‖x' - x‖ * (-(2 * β ^ 2)))))).trans
      (le_of_eq ?_)
    · ring
    · rw [Real.exp_add]
      unfold rz
      rw [Real.rpow_def_of_pos hr]
  -- eventually the discrete kernels are below the bounds
  have hev₂ : ∀ᶠ n in atTop, ∫ x, φ x * ∫ x', φ x' * f₂ (T n x, T n x') ≤ e2Bar d β (∫ x, φ x) A₀ R + 1 :=
    hlim₂.eventually (ge_mem_nhds (by linarith))
  have hev₃ : ∀ᶠ n in atTop, ∫ x, φ x * ∫ x', φ x' * f₃ (T n x, T n x') ≤ e3Bar d β (∫ x, φ x) A₀ R + 1 :=
    hlim₃.eventually (ge_mem_nhds (by linarith))
  -- the discrete bound
  have hdisc : ∀ᶠ n in atTop, ∫⁻ ω, ENNReal.ofReal (discS β δ (h ω) (T n).range (pw n) ^ (-q)) ∂P ≤
      ENNReal.ofReal (negB q (∫ x, φ x) (e2Bar d β (∫ x, φ x) A₀ R + 1) (e3Bar d β (∫ x, φ x) A₀ R + 1)) := by
    filter_upwards [hev₂, hev₃] with n h₂ h₃
    refine hh.lintegral_discS_rpow_neg_le β δ (T n).range (hpw n) hq hp ?_ ?_ ?_
    · have := integral_mul_comp_simple (T n) hφi (fun _ => (1 : ℝ))
      simp only [mul_one] at this
      exact this.le
    · have := double_sum_eq (T n) hφi (fun y y' => f₂ (y, y'))
      exact this.le.trans h₂
    · have := double_sum_eq (T n) hφi (fun y y' => f₃ (y, y'))
      exact this.le.trans h₃
  -- Fatou
  have hdS : ∀ n ω, discS β δ (h ω) (T n).range (pw n) = ∫ x, φ x * exactN β δ (h ω) (T n x) := fun n ω =>
    (integral_mul_comp_simple (T n) hφi (exactN β δ (h ω))).symm
  have hSpos : ∀ ω, 0 < ∫ x, φ x * exactN β δ (h ω) x := by
    intro ω
    refine Continuous.integral_pos_of_hasCompactSupport_nonneg_nonzero (x := x₁)
      (hφ.mul (continuous_exactN hd2 β hδ (h ω))) hφc.mul_right
      (fun x => mul_nonneg (hφ0 x) (exactN_pos _ _ _ _).le) (mul_ne_zero hx₁ (exactN_pos _ _ _ _).ne')
  have hlim : ∀ ω, Tendsto (fun n => ENNReal.ofReal (discS β δ (h ω) (T n).range (pw n) ^ (-q))) atTop
      (𝓝 (ENNReal.ofReal ((∫ x, φ x * exactN β δ (h ω) x) ^ (-q)))) := by
    intro ω
    simp_rw [hdS]
    have h1 := tendsto_single_simple hφ hφc hy₀ (continuous_exactN hd2 β hδ (h ω))
    have h2 := (Real.continuousAt_rpow_const _ (-q) (Or.inl (hSpos ω).ne')).tendsto.comp h1
    exact ENNReal.continuous_ofReal.continuousAt.tendsto.comp h2
  have hmeas : ∀ n, Measurable fun ω => ENNReal.ofReal (discS β δ (h ω) (T n).range (pw n) ^ (-q)) := by
    intro n
    refine ENNReal.measurable_ofReal.comp (Measurable.pow_const ?_ _)
    unfold discS
    refine Finset.measurable_sum _ fun y _ => measurable_const.mul ?_
    exact ((hh.measurable_apply _).const_mul β |>.sub_const _).exp
  calc ∫⁻ ω, ENNReal.ofReal ((∫ x, φ x * exactN β δ (h ω) x) ^ (-q)) ∂P
      = ∫⁻ ω, liminf (fun n => ENNReal.ofReal (discS β δ (h ω) (T n).range (pw n) ^ (-q))) atTop ∂P :=
        lintegral_congr fun ω => (hlim ω).liminf_eq.symm
    _ ≤ liminf (fun n => ∫⁻ ω, ENNReal.ofReal (discS β δ (h ω) (T n).range (pw n) ^ (-q)) ∂P) atTop :=
        lintegral_liminf_le hmeas
    _ ≤ _ := liminf_le_of_frequently_le' hdisc.frequently

/-- **Lemma 4.E:** for `φ ≥ 0`, not zero: `E (∫ φ dμ_{H,β})^{-q} < ∞`, for every `q > 0`. -/
theorem IsCovField.lintegral_integral_gmc_rpow_neg_ne_top (hd : 3 ≤ d) (hh : IsCovField h P) {β : ℝ} (hβ : β ^ 2 + 2 < d)
    (h2β : 2 * β ^ 2 < d) {φ : Rd d → ℝ} (hφ : Continuous φ) (hφc : HasCompactSupport φ) (hφ0 : ∀ x, 0 ≤ φ x) (hp : 0 < ∫ x, φ x) {q : ℝ}
    (hq : 0 < q) : ∫⁻ ω, ENNReal.ofReal (∫ x, φ x ∂(gmc β (h ω))) ^ (-q) ∂P ≠ ⊤ := by
  have hd1 : 1 ≤ d := by omega
  have hd2 : 2 ≤ d := by omega
  have := hh.isProb
  obtain ⟨A₀, hA₀'⟩ := hφ.bounded_above_of_compact_support hφc
  have hA₀ : ∀ x, φ x ≤ A₀ := fun x => (le_abs_self _).trans (hA₀' x)
  obtain ⟨R₀, hR₀⟩ := hφc.isCompact.isBounded.subset_closedBall (0 : Rd d)
  set c₀ := Real.exp (β ^ 2 * kappaSphere d - β ^ 2 * (2 ^ d + Real.log (R₀ + 2))) with hc₀
  have hc₀pos : 0 < c₀ := Real.exp_pos _
  set B := ENNReal.ofReal (c₀ ^ (-q)) * ENNReal.ofReal (negB q (∫ x, φ x) (e2Bar d β (∫ x, φ x) A₀ R₀ + 1)
    (e3Bar d β (∫ x, φ x) A₀ R₀ + 1)) with hB
  have hBfin : B ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
  refine ne_top_of_le_ne_top hBfin ?_
  -- the bound for `μ^δ(φ)`
  have hSδ : ∀ δ, 0 < δ → δ ≤ 1 → ∫⁻ ω, ENNReal.ofReal (gmcInt β (h ω) δ φ) ^ (-q) ∂P ≤ B := by
    intro δ hδ hδ1
    have h1 := hh.lintegral_exactS_rpow_neg_le hd β hδ hδ1 hφ hφc hφ0 hA₀ hR₀ hp hq h2β
    have hle : ∀ ω, ENNReal.ofReal (gmcInt β (h ω) δ φ) ^ (-q) ≤
        ENNReal.ofReal (c₀ ^ (-q)) * ENNReal.ofReal ((∫ x, φ x * exactN β δ (h ω) x) ^ (-q)) := by
      intro ω
      have hSpos : 0 < ∫ x, φ x * exactN β δ (h ω) x := by
        obtain ⟨x₁, hx₁⟩ : ∃ x, φ x ≠ 0 := by
          by_contra hn
          push Not at hn
          have : ∫ x, φ x = 0 := by simp [hn]
          linarith
        exact Continuous.integral_pos_of_hasCompactSupport_nonneg_nonzero (x := x₁)
          (hφ.mul (continuous_exactN hd2 β hδ (h ω))) hφc.mul_right
          (fun x => mul_nonneg (hφ0 x) (exactN_pos _ _ _ _).le) (mul_ne_zero hx₁ (exactN_pos _ _ _ _).ne')
      have hge : c₀ * ∫ x, φ x * exactN β δ (h ω) x ≤ gmcInt β (h ω) δ φ := by
        unfold gmcInt
        rw [← integral_const_mul]
        refine integral_mono (((hφ.mul (continuous_exactN hd2 β hδ (h ω))).integrable_of_hasCompactSupport
          hφc.mul_right).const_mul c₀) (integrable_mul_gmcDens β _ hδ hφ hφc) fun x => ?_
        rw [gmcDens_eq_mul hd1 β _ hδ]
        by_cases hx : x ∈ tsupport φ
        · have hxR : ‖x‖ ≤ R₀ := by simpa [mem_closedBall_zero_iff] using hR₀ hx
          have h2 := le_nnK hd2 β hδ hδ1 hxR
          have h3 := exactN_pos β δ (h ω) x
          have h4 := hφ0 x
          calc c₀ * (φ x * exactN β δ (h ω) x) = φ x * (c₀ * exactN β δ (h ω) x) := by ring
            _ ≤ φ x * (nnK β δ x * exactN β δ (h ω) x) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h2 h3.le) h4
        · simp [image_eq_zero_of_notMem_tsupport hx]
      have hprod : 0 < c₀ * ∫ x, φ x * exactN β δ (h ω) x := mul_pos hc₀pos hSpos
      have hanti : ENNReal.ofReal (gmcInt β (h ω) δ φ) ^ (-q) ≤ ENNReal.ofReal (c₀ * ∫ x, φ x * exactN β δ (h ω) x) ^ (-q) := by
        rw [ENNReal.rpow_neg, ENNReal.rpow_neg]
        exact ENNReal.inv_le_inv.2 (ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal hge) hq.le)
      refine hanti.trans ?_
      rw [ENNReal.ofReal_rpow_of_pos hprod, Real.mul_rpow hc₀pos.le hSpos.le, ENNReal.ofReal_mul (by positivity)]
    refine (lintegral_mono hle).trans ?_
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    exact mul_le_mul_right h1 _
  -- Fatou as `δ ↓ 0`
  let a : ℕ → ℝ := fun n => ((n : ℝ) + 1)⁻¹
  have ha : ∀ n, 0 < a n := fun n => by positivity
  have ha1 : ∀ n, a n ≤ 1 := fun n => inv_le_one_of_one_le₀ (by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)])
  have hseq : Tendsto a atTop (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun n => ha n⟩
    simpa [a] using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
  have hex := hh.ae_exists_isGMCLimit hd hβ
  have hmeas : ∀ n, Measurable fun ω => ENNReal.ofReal (gmcInt β (h ω) (a n) φ) ^ (-q) := fun n =>
    (((measurable_gmcInt β (ha n) φ hφ.measurable).comp hh.measurable).ennreal_ofReal).pow_const _
  have h1 : ∫⁻ ω, ENNReal.ofReal (∫ x, φ x ∂(gmc β (h ω))) ^ (-q) ∂P ≤
      ∫⁻ ω, liminf (fun n => ENNReal.ofReal (gmcInt β (h ω) (a n) φ) ^ (-q)) atTop ∂P := by
    refine lintegral_mono_ae ?_
    filter_upwards [hex] with ω hω
    have h2 := (tendsto_gmcInt_iff β _ φ _).1 ((gmc_isGMCLimit hω).2 φ hφ hφc)
    have h3 := (ENNReal.continuous_ofReal.continuousAt.tendsto.comp (h2.comp hseq))
    have h4 := (ENNReal.continuous_rpow_const (y := -q)).continuousAt.tendsto.comp h3
    exact h4.liminf_eq.ge
  refine h1.trans ((lintegral_liminf_le hmeas).trans ?_)
  exact liminf_le_of_frequently_le' (Frequently.of_forall fun n => hSδ _ (ha n) (ha1 n))

end GMCTilings
