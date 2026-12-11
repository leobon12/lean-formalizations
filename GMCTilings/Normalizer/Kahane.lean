import GMCTilings.GMC.NegLimit
import GMCTilings.GMC.Limit
import LQGMetric.Dimension.GMCMomentNeg2Lap

/-!
# Lemma 4.1, Step 1: Kahane's comparison in the continuum

* `logCovRd_mollTest_scale`, `covBil_scale_le`: the mollified covariance under `x ↦ a x + x₀`.
* `kahane_laplace_factor`: Kahane's inequality with the common factor `e^{g - c/2}`, `g ∼ N(0,c)`, kept.
* `IsCovField.kahane_laplace`: the same for integrals against `φ dξ`, through W4's discretization by simple functions.

T3 compares `H` at `x + aξ` with `τ + Ĥ` for `Ĥ = H(·/16)`, because its covariance bounds are on `V₀`. W4's bounds hold on all bounded sets, so here the reference field is `H` itself.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Filter Topology Set Metric
open scoped ENNReal NNReal

namespace GMCTilings.Normalizer

open HigherDimLQGMetric
open HigherDimLFPP (Rd)

variable {d : ℕ}

/-! ### Scaling -/

lemma mollTest_mul_apply {a s : ℝ} (ha : 0 < a) (hs : 0 < s) (x v b : Rd d) :
    mollTest (a * s) (a • v + x) (a • b + x) = (a ^ d)⁻¹ * mollTest s v b := by
  rw [mollTest_apply_eq (mul_pos ha hs), mollTest_apply_eq hs, mul_pow, mul_inv, mul_assoc]
  congr 3
  have e : a • b + x - (a • v + x) = a • (b - v) := by rw [smul_sub]; abel
  rw [e, smul_smul, mul_inv, mul_comm a⁻¹, mul_assoc, inv_mul_cancel₀ ha.ne', mul_one]

theorem markovLogPot_mollTest_scale' (hd : 1 ≤ d) {a s : ℝ} (ha : 0 < a) (hs : 0 < s) (x v y : Rd d) :
    markovLogPot (mollTest (a * s) (a • v + x)) (a • y + x) = -Real.log a + markovLogPot (mollTest s v) y := by
  unfold markovLogPot
  have h1 := integral_comp_affinePt (fun w => -Real.log ‖a • y + x - w‖ * mollTest (a * s) (a • v + x) w) ha x
  have hpow : (a ^ d) ≠ 0 := (pow_pos ha d).ne'
  have e1 : ∫ w, -Real.log ‖a • y + x - w‖ * mollTest (a * s) (a • v + x) w =
      a ^ d * ∫ b, -Real.log ‖a • y + x - (a • b + x)‖ * mollTest (a * s) (a • v + x) (a • b + x) := by
    rw [h1]
    field_simp
  rw [e1, ← integral_const_mul]
  have hint : Integrable fun b => -Real.log ‖y - b‖ * mollTest s v b := integrable_mul_log hd (mollTest s v) y
  have e2 : -Real.log a + ∫ b, -Real.log ‖y - b‖ * mollTest s v b =
      ∫ b, (-Real.log a * mollTest s v b + -Real.log ‖y - b‖ * mollTest s v b) := by
    rw [integral_add ((integrable_testOn (mollTest s v)).const_mul _) hint, integral_const_mul, integral_mollTest hs, mul_one]
  rw [e2]
  refine integral_congr_ae ?_
  filter_upwards [ae_ne_point hd y] with b hb
  have hab : y - b ≠ 0 := sub_ne_zero.2 (Ne.symm hb)
  have e3 : a • y + x - (a • b + x) = a • (y - b) := by rw [smul_sub]; abel
  rw [e3, norm_smul, Real.norm_of_nonneg ha.le, Real.log_mul ha.ne' (norm_ne_zero_iff.2 hab), mollTest_mul_apply ha hs]
  field_simp
  ring

/-- `B(ρ_{as}(x₀ + au - ·), ρ_{as}(x₀ + av - ·)) = -log a + B(ρ_s(u - ·), ρ_s(v - ·))`. -/
theorem logCovRd_mollTest_scale (hd : 1 ≤ d) {a s : ℝ} (ha : 0 < a) (hs : 0 < s) (x u v : Rd d) :
    logCovRd (mollTest (a * s) (a • u + x)) (mollTest (a * s) (a • v + x)) =
      -Real.log a + logCovRd (mollTest s u) (mollTest s v) := by
  rw [logCovRd_eq_integral_mul_pot, logCovRd_eq_integral_mul_pot]
  have h1 := integral_comp_affinePt (fun w => mollTest (a * s) (a • u + x) w * markovLogPot (mollTest (a * s) (a • v + x)) w) ha x
  have hpow : (a ^ d) ≠ 0 := (pow_pos ha d).ne'
  have e1 : ∫ w, mollTest (a * s) (a • u + x) w * markovLogPot (mollTest (a * s) (a • v + x)) w =
      a ^ d * ∫ b, mollTest (a * s) (a • u + x) (a • b + x) * markovLogPot (mollTest (a * s) (a • v + x)) (a • b + x) := by
    rw [h1]
    field_simp
  rw [e1, ← integral_const_mul]
  have hpc := continuous_markovLogPot hd (mollTest s v)
  have hint : Integrable fun b => mollTest s u b * markovLogPot (mollTest s v) b :=
    ((mollTest s u).continuous.mul hpc).integrable_of_hasCompactSupport (mollTest s u).hasCompactSupport.mul_right
  have e2 : -Real.log a + ∫ b, mollTest s u b * markovLogPot (mollTest s v) b =
      ∫ b, (-Real.log a * mollTest s u b + mollTest s u b * markovLogPot (mollTest s v) b) := by
    rw [integral_add ((integrable_testOn (mollTest s u)).const_mul _) hint, integral_const_mul, integral_mollTest hs, mul_one]
  rw [e2]
  refine integral_congr_ae (ae_of_all _ fun b => ?_)
  simp only
  rw [mollTest_mul_apply ha hs, markovLogPot_mollTest_scale' hd ha hs]
  field_simp

/-- The constant of the comparison of the covariances. -/
noncomputable def cScale (d : ℕ) (R : ℝ) : ℝ := 4 * (2 ^ d + Real.log (R + 2))

theorem cScale_nonneg (d : ℕ) {R : ℝ} (hR : 0 ≤ R) : 0 ≤ cScale d R := by
  unfold cScale
  have : 0 ≤ Real.log (R + 2) := Real.log_nonneg (by linarith)
  positivity

/-- **The comparison of the covariances.** -/
theorem covBil_scale_le (hd : 2 ≤ d) {a s : ℝ} (ha : 0 < a) (hs : 0 < s) (has : a * s ≤ 1) (hs1 : s ≤ 1) {R : ℝ} {x u v : Rd d}
    (h1 : ‖a • u + x‖ ≤ R) (h2 : ‖a • v + x‖ ≤ R) (h3 : ‖u‖ ≤ R) (h4 : ‖v‖ ≤ R) :
    covBil (mollTest (a * s) (a • u + x)) (mollTest (a * s) (a • v + x)) ≤
      covBil (mollTest s u) (mollTest s v) + (-Real.log a + cScale d R) := by
  have hd1 : 1 ≤ d := by omega
  have hR : ∀ {y : Rd d}, ‖y‖ ≤ R → Real.log (‖y‖ + 2) ≤ Real.log (R + 2) := fun {y} hy =>
    Real.log_le_log (by positivity) (by linarith)
  rw [covBil_mollTest (mul_pos ha hs) (mul_pos ha hs), covBil_mollTest hs hs, logCovRd_mollTest_scale hd1 ha hs]
  have b1 := abs_le.1 (abs_sphA_mollTest_le hd (mul_pos ha hs) has (a • u + x))
  have b2 := abs_le.1 (abs_sphA_mollTest_le hd (mul_pos ha hs) has (a • v + x))
  have b3 := abs_le.1 (abs_sphA_mollTest_le hd hs hs1 u)
  have b4 := abs_le.1 (abs_sphA_mollTest_le hd hs hs1 v)
  have l1 := hR h1
  have l2 := hR h2
  have l3 := hR h3
  have l4 := hR h4
  unfold cScale
  linarith [b1.1, b2.1, b3.2, b4.2]

/-! ### Kahane's inequality, keeping the factor -/

section Factor

open LQGMetric LQGMetric.Kahane

variable {ι : Type*} [Fintype ι] {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω'] {P : Measure Ω} {P' : Measure Ω'}

/-- **Kahane's inequality for the Laplace transform, with the factor `e^{g - c/2}`.** -/
theorem kahane_laplace_factor [Nonempty ι] {t : ℝ} (ht : 0 ≤ t) {p : ι → ℝ} (hp : ∀ i, 0 < p i)
    {X : Ω → ι → ℝ} {Y : Ω' → ι → ℝ} (hX : HasGaussianLaw X P) (hY : HasGaussianLaw Y P')
    (hXm : ∀ i, ∫ ω, X ω i ∂P = 0) (hYm : ∀ i, ∫ ω, Y ω i ∂P' = 0) (c : ℝ≥0)
    (hcov : ∀ i j, cov[fun ω => X ω i, fun ω => X ω j; P] ≤ cov[fun ω => Y ω i, fun ω => Y ω j; P'] + c) :
    ∫ ω, Real.exp (-(t * ∑ i, p i * Real.exp (X ω i - Var[fun ω => X ω i; P] / 2))) ∂P ≤
      ∫ z, Real.exp (-(t * (Real.exp (z.2 - c / 2) * ∑ i, p i * Real.exp (Y z.1 i - Var[fun ω => Y ω i; P'] / 2))))
        ∂(P'.prod (gaussianReal 0 c)) := by
  have := hY.isProbabilityMeasure
  have hK := Kahane.kahane_convexity (DGMC.kahaneFun_exp_neg ht) hp hX
    (Kahane.hasGaussianLaw_shiftVec hY c) hXm (Kahane.integral_shiftVec hY hYm c)
    fun i j => by rw [Kahane.cov_shiftVec hY hYm c]; exact hcov i j
  refine hK.trans (le_of_eq ?_)
  show _ = ∫ z, _ ∂(Kahane.shiftMeas P' c)
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  simp only
  congr 3
  simp_rw [Kahane.variance_shiftVec hY hYm c]
  simp only [Finset.mul_sum, Kahane.shiftVec]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mul_left_comm, ← Real.exp_add]
  congr 2
  ring

end Factor

/-! ### The continuum -/

section Continuum

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {h : Ω → DistRd d}

lemma measurable_exactN (hh : IsCovField h P) (β δ : ℝ) (x : Rd d) : Measurable fun ω => exactN β δ (h ω) x := by
  unfold exactN
  exact (((hh.measurable_apply _).const_mul β).sub_const _).exp

/-- The integrand of Kahane's inequality, at a discretization. -/
theorem kahane_laplace_simple (hh : IsCovField h P) (β : ℝ) (T : SimpleFunc (Rd d) (Rd d)) {φ : Rd d → ℝ} (hφi : Integrable φ)
    (hφ0 : ∀ x, 0 ≤ φ x) (hp : 0 < ∫ x, φ x) {s t a : ℝ} {x : Rd d} (c : ℝ≥0)
    (hc : ∀ u ∈ T.range, ∀ v ∈ T.range, β ^ 2 * covBil (mollTest s (a • u + x)) (mollTest s (a • v + x)) ≤
      β ^ 2 * covBil (mollTest t u) (mollTest t v) + c) {τ : ℝ} (hτ : 0 ≤ τ) :
    ∫ ω, Real.exp (-(τ * ∫ ξ, φ ξ * exactN β s (h ω) (a • T ξ + x))) ∂P ≤
      ∫ z, Real.exp (-(τ * (Real.exp (z.2 - c / 2) * ∫ ξ, φ ξ * exactN β t (h z.1) (T ξ)))) ∂(P.prod (gaussianReal 0 c)) := by
  classical
  have := hh.isProb
  let pw : Rd d → ℝ := fun y => ∫ ξ in T ⁻¹' {y}, φ ξ
  have hpw : ∀ y, 0 ≤ pw y := fun y => simple_weight_nonneg T hφ0 y
  have hsum : ∑ y ∈ T.range, pw y = ∫ ξ, φ ξ := by
    have := integral_mul_comp_simple T hφi (fun _ => (1 : ℝ))
    simp only [mul_one] at this
    exact this.symm
  set I : Finset (Rd d) := T.range.filter fun y => 0 < pw y with hI
  have hIne : I.Nonempty := by
    by_contra hne
    rw [Finset.not_nonempty_iff_eq_empty] at hne
    have : ∑ y ∈ T.range, pw y = 0 := Finset.sum_eq_zero fun y hy => by
      by_contra h0
      have hpos : 0 < pw y := lt_of_le_of_ne (hpw y) (Ne.symm h0)
      have hmem : y ∈ I := Finset.mem_filter.2 ⟨hy, hpos⟩
      simp [hne] at hmem
    linarith
  have hsumI : ∀ g : Rd d → ℝ, ∑ y ∈ T.range, pw y * g y = ∑ i : I, pw i * g i := by
    intro g
    rw [Finset.sum_coe_sort I (fun y => pw y * g y), hI, Finset.sum_filter]
    refine Finset.sum_congr rfl fun y _ => ?_
    by_cases hy : 0 < pw y
    · simp [hy]
    · simp [le_antisymm (not_lt.1 hy) (hpw y)]
  have : Nonempty I := hIne.to_subtype
  -- the two vectors
  let X : Ω → I → ℝ := fun ω i => h ω (β • mollTest s (a • (i : Rd d) + x))
  let Y : Ω → I → ℝ := fun ω i => h ω (β • mollTest t (i : Rd d))
  have hX : HasGaussianLaw X P :=
    (hh.gaussian.comp_right (fun y : Rd d => β • mollTest s (a • y + x))).hasGaussianLaw I
  have hY : HasGaussianLaw Y P :=
    (hh.gaussian.comp_right (fun y : Rd d => β • mollTest t y)).hasGaussianLaw I
  have hXm : ∀ i, ∫ ω, X ω i ∂P = 0 := fun i => hh.centered _
  have hYm : ∀ i, ∫ ω, Y ω i ∂P = 0 := fun i => hh.centered _
  have hsmul : ∀ (ω : Ω) (ψ : TestRd d), h ω (β • ψ) = β * h ω ψ := fun ω ψ => by simp
  have hcovX : ∀ ψ ψ' : TestRd d, cov[fun ω => h ω (β • ψ), fun ω => h ω (β • ψ'); P] = β ^ 2 * covBil ψ ψ' := by
    intro ψ ψ'
    simp_rw [hsmul]
    rw [covariance_const_mul_left, covariance_const_mul_right, hh.cov]
    ring
  have hvar : ∀ ψ : TestRd d, Var[fun ω => h ω (β • ψ); P] = β ^ 2 * covBil ψ ψ := by
    intro ψ
    rw [← covariance_self (hh.memLp_apply (β • ψ)).aemeasurable, hcovX]
  have hK := kahane_laplace_factor hτ (p := fun i : I => pw i) (fun i => (Finset.mem_filter.1 i.2).2) hX hY hXm hYm c
    (fun i j => by
      simp only [X, Y]
      rw [hcovX, hcovX]
      exact hc _ (Finset.mem_filter.1 i.2).1 _ (Finset.mem_filter.1 j.2).1)
  have hexN : ∀ (δ : ℝ) (g : DistRd d) (u : Rd d), Real.exp (g (β • mollTest δ u) - β ^ 2 * covBil (mollTest δ u) (mollTest δ u) / 2) =
      exactN β δ g u := fun δ g u => by
    unfold exactN
    simp
  have e1 : ∀ ω, ∑ i : I, pw i * Real.exp (X ω i - Var[fun ω => X ω i; P] / 2) = ∫ ξ, φ ξ * exactN β s (h ω) (a • T ξ + x) := by
    intro ω
    rw [integral_mul_comp_simple T hφi (fun y => exactN β s (h ω) (a • y + x)), hsumI]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [X]
    rw [hvar, hexN]
  have e2 : ∀ ω, ∑ i : I, pw i * Real.exp (Y ω i - Var[fun ω => Y ω i; P] / 2) = ∫ ξ, φ ξ * exactN β t (h ω) (T ξ) := by
    intro ω
    rw [integral_mul_comp_simple T hφi (fun y => exactN β t (h ω) y), hsumI]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Y]
    rw [hvar, hexN]
  simp_rw [e1, e2] at hK
  exact hK

/-- Dominated convergence for a Laplace transform. -/
lemma tendsto_integral_exp_neg {Q' : Type*} [MeasurableSpace Q'] {Q : Measure Q'} [IsProbabilityMeasure Q] {S : ℕ → Q' → ℝ} {S' : Q' → ℝ}
    (hm : ∀ n, Measurable (S n)) (h0 : ∀ n ω, 0 ≤ S n ω) (hlim : ∀ ω, Tendsto (fun n => S n ω) atTop (𝓝 (S' ω))) {τ : ℝ} (hτ : 0 ≤ τ) :
    Tendsto (fun n => ∫ ω, Real.exp (-(τ * S n ω)) ∂Q) atTop (𝓝 (∫ ω, Real.exp (-(τ * S' ω)) ∂Q)) := by
  refine tendsto_integral_of_dominated_convergence (fun _ => 1) (fun n => ?_) (integrable_const _) (fun n => ae_of_all _ fun ω => ?_)
    (ae_of_all _ fun ω => ?_)
  · exact ((hm n).const_mul τ).neg.exp.aestronglyMeasurable
  · rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    exact Real.exp_le_one_iff.2 (neg_nonpos.2 (mul_nonneg hτ (h0 n ω)))
  · exact Real.continuous_exp.continuousAt.tendsto.comp (((hlim ω).const_mul τ).neg)

/-- The limit along any discretization. -/
theorem kahane_laplace_of_approx (hd : 2 ≤ d) (hh : IsCovField h P) (β : ℝ) {φ : Rd d → ℝ} (hφi : Integrable φ)
    (hφ0 : ∀ x, 0 ≤ φ x) (hp : 0 < ∫ x, φ x) {s t a : ℝ} (hs : 0 < s) (ht : 0 < t) {x : Rd d} (c : ℝ≥0) {K : Set (Rd d)}
    (hc : ∀ u ∈ K, ∀ v ∈ K, β ^ 2 * covBil (mollTest s (a • u + x)) (mollTest s (a • v + x)) ≤
      β ^ 2 * covBil (mollTest t u) (mollTest t v) + c) {τ : ℝ} (hτ : 0 ≤ τ) (T : ℕ → SimpleFunc (Rd d) (Rd d))
    (hTm : ∀ n, ∀ y ∈ (T n).range, y ∈ K)
    (hT : ∀ g : Rd d → ℝ, Continuous g → Tendsto (fun n => ∫ ξ, φ ξ * g (T n ξ)) atTop (𝓝 (∫ ξ, φ ξ * g ξ))) :
    ∫ ω, Real.exp (-(τ * ∫ ξ, φ ξ * exactN β s (h ω) (a • ξ + x))) ∂P ≤
      ∫ z, Real.exp (-(τ * (Real.exp (z.2 - c / 2) * ∫ ξ, φ ξ * exactN β t (h z.1) ξ))) ∂(P.prod (gaussianReal 0 c)) := by
  have := hh.isProb
  have hdisc := fun n => kahane_laplace_simple hh β (T n) hφi hφ0 hp (s := s) (t := t) (a := a) (x := x) c
    (fun u hu v hv => hc u (hTm n u hu) v (hTm n v hv)) hτ
  have hcont : ∀ ω, Continuous fun y : Rd d => exactN β s (h ω) (a • y + x) := fun ω =>
    (continuous_exactN hd β hs (h ω)).comp ((continuous_const_smul a).add continuous_const)
  have hlimX : ∀ ω, Tendsto (fun n => ∫ ξ, φ ξ * exactN β s (h ω) (a • T n ξ + x)) atTop (𝓝 (∫ ξ, φ ξ * exactN β s (h ω) (a • ξ + x))) :=
    fun ω => hT (fun y => exactN β s (h ω) (a • y + x)) (hcont ω)
  have hlimY : ∀ ω, Tendsto (fun n => ∫ ξ, φ ξ * exactN β t (h ω) (T n ξ)) atTop (𝓝 (∫ ξ, φ ξ * exactN β t (h ω) ξ)) :=
    fun ω => hT (exactN β t (h ω)) (continuous_exactN hd β ht (h ω))
  have hnn : ∀ (n : ℕ) (g : Rd d → ℝ), (∀ y, 0 ≤ g y) → 0 ≤ ∫ ξ, φ ξ * g (T n ξ) := fun n g hg =>
    integral_nonneg fun ξ => mul_nonneg (hφ0 ξ) (hg _)
  have hmX : ∀ n, Measurable fun ω => ∫ ξ, φ ξ * exactN β s (h ω) (a • T n ξ + x) := by
    intro n
    have e : (fun ω => ∫ ξ, φ ξ * exactN β s (h ω) (a • T n ξ + x)) =
        fun ω => ∑ y ∈ (T n).range, (∫ ξ in T n ⁻¹' {y}, φ ξ) * exactN β s (h ω) (a • y + x) := by
      funext ω
      exact integral_mul_comp_simple (T n) hφi (fun y => exactN β s (h ω) (a • y + x))
    rw [e]
    exact Finset.measurable_sum _ fun y _ => measurable_const.mul (measurable_exactN hh _ _ _)
  have hmY : ∀ n, Measurable fun ω => ∫ ξ, φ ξ * exactN β t (h ω) (T n ξ) := by
    intro n
    have e : (fun ω => ∫ ξ, φ ξ * exactN β t (h ω) (T n ξ)) =
        fun ω => ∑ y ∈ (T n).range, (∫ ξ in T n ⁻¹' {y}, φ ξ) * exactN β t (h ω) y := by
      funext ω
      exact integral_mul_comp_simple (T n) hφi (fun y => exactN β t (h ω) y)
    rw [e]
    exact Finset.measurable_sum _ fun y _ => measurable_const.mul (measurable_exactN hh _ _ _)
  have hL := tendsto_integral_exp_neg (Q := P) (S := fun n ω => ∫ ξ, φ ξ * exactN β s (h ω) (a • T n ξ + x))
    (S' := fun ω => ∫ ξ, φ ξ * exactN β s (h ω) (a • ξ + x)) hmX
    (fun n ω => hnn n (fun y => exactN β s (h ω) (a • y + x)) fun y => (exactN_pos _ _ _ _).le) hlimX hτ
  have hm2 : Measurable fun z : Ω × ℝ => Real.exp (z.2 - c / 2) := (measurable_snd.sub_const _).exp
  have hR := tendsto_integral_exp_neg (Q := P.prod (gaussianReal 0 c))
    (S := fun n z => Real.exp (z.2 - c / 2) * ∫ ξ, φ ξ * exactN β t (h z.1) (T n ξ))
    (S' := fun z => Real.exp (z.2 - c / 2) * ∫ ξ, φ ξ * exactN β t (h z.1) ξ)
    (fun n => hm2.mul ((hmY n).comp measurable_fst))
    (fun n z => mul_nonneg (Real.exp_pos _).le (hnn n (exactN β t (h z.1)) fun y => (exactN_pos _ _ _ _).le))
    (fun z => (hlimY z.1).const_mul _) hτ
  exact le_of_tendsto_of_tendsto' hL hR hdisc

/-- The exact-variance integral is measurable in `ω`. -/
theorem measurable_integral_exactN (hd : 2 ≤ d) (hh : IsCovField h P) (β : ℝ) {φ : Rd d → ℝ} (hφ : Continuous φ) (hφc : HasCompactSupport φ)
    {s : ℝ} (hs : 0 < s) (a : ℝ) (x : Rd d) : Measurable fun ω => ∫ ξ, φ ξ * exactN β s (h ω) (a • ξ + x) := by
  by_cases hne : ∃ x₁, φ x₁ ≠ 0
  · obtain ⟨x₁, hx₁⟩ := hne
    have hy₀ : x₁ ∈ tsupport φ := subset_tsupport φ hx₁
    have hφi : Integrable φ := hφ.integrable_of_hasCompactSupport hφc
    have hm : ∀ n : ℕ, Measurable fun ω => ∫ ξ, φ ξ * exactN β s (h ω) (a • (SimpleFunc.approxOn id measurable_id (tsupport φ) x₁ hy₀ n) ξ + x) := by
      intro n
      have e : (fun ω => ∫ ξ, φ ξ * exactN β s (h ω) (a • (SimpleFunc.approxOn id measurable_id (tsupport φ) x₁ hy₀ n) ξ + x)) =
          fun ω => ∑ y ∈ (SimpleFunc.approxOn id measurable_id (tsupport φ) x₁ hy₀ n).range,
            (∫ ξ in (SimpleFunc.approxOn id measurable_id (tsupport φ) x₁ hy₀ n) ⁻¹' {y}, φ ξ) * exactN β s (h ω) (a • y + x) := by
        funext ω
        exact integral_mul_comp_simple _ hφi (fun y => exactN β s (h ω) (a • y + x))
      rw [e]
      exact Finset.measurable_sum _ fun y _ => measurable_const.mul (measurable_exactN hh _ _ _)
    refine measurable_of_tendsto_metrizable hm (tendsto_pi_nhds.2 fun ω => ?_)
    exact tendsto_single_simple hφ hφc hy₀ (g := fun y => exactN β s (h ω) (a • y + x))
      ((continuous_exactN hd β hs (h ω)).comp ((continuous_const_smul a).add continuous_const))
  · push Not at hne
    simp [hne]

/-- Kahane's comparison in the continuum. -/
theorem kahane_laplace (hd : 2 ≤ d) (hh : IsCovField h P) (β : ℝ) {φ : Rd d → ℝ} (hφ : Continuous φ) (hφc : HasCompactSupport φ)
    (hφ0 : ∀ x, 0 ≤ φ x) (hp : 0 < ∫ x, φ x) {s t a : ℝ} (hs : 0 < s) (ht : 0 < t) {x : Rd d} (c : ℝ≥0)
    (hc : ∀ u ∈ tsupport φ, ∀ v ∈ tsupport φ, β ^ 2 * covBil (mollTest s (a • u + x)) (mollTest s (a • v + x)) ≤
      β ^ 2 * covBil (mollTest t u) (mollTest t v) + c) {τ : ℝ} (hτ : 0 ≤ τ) :
    ∫ ω, Real.exp (-(τ * ∫ ξ, φ ξ * exactN β s (h ω) (a • ξ + x))) ∂P ≤
      ∫ z, Real.exp (-(τ * (Real.exp (z.2 - c / 2) * ∫ ξ, φ ξ * exactN β t (h z.1) ξ))) ∂(P.prod (gaussianReal 0 c)) := by
  obtain ⟨x₁, hx₁⟩ : ∃ x, φ x ≠ 0 := by
    by_contra hn
    push Not at hn
    have : ∫ x, φ x = 0 := by simp [hn]
    linarith
  have hy₀ : x₁ ∈ tsupport φ := subset_tsupport φ hx₁
  refine kahane_laplace_of_approx hd hh β (hφ.integrable_of_hasCompactSupport hφc) hφ0 hp hs ht c hc hτ
    (fun n => SimpleFunc.approxOn id measurable_id (tsupport φ) x₁ hy₀ n) (fun n y hy => ?_)
    (fun g hg => tendsto_single_simple hφ hφc hy₀ hg)
  obtain ⟨ξ, rfl⟩ := SimpleFunc.mem_range.1 hy
  exact SimpleFunc.approxOn_mem measurable_id hy₀ n ξ

end Continuum

end GMCTilings.Normalizer
