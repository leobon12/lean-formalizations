import LBMHigherDim.GMC.Moments.BallBoundGS
import LBMHigherDim.Field.GMCScaling
import LBMHigherDim.GMC.Moments.GaussField

/-!
# Lemma A.1 (a): the ball bound at a fixed point (blueprint L1, Lemma A.1 (a); GMC-7; slice L3's input F1)

For a normalized LGF `h`, `0 < α < √(2d)` and a point `x`, a.s. for every `ε' > 0` there is `C` with
`Ψ_α(h)(B(x,r)) ≤ C r^{d + α²/2 − ε'}` (`r ∈ (0,1]`), and, for `β < Q_α = d/α + α/2`,
`µ_{h − β log|·−x|, α}(B(x,r)) ≤ C r^{d + α²/2 − αβ − ε'}` (`gmcLog α β x`).

Proof (blueprint): Proposition 3.10 at the dyadic scales `c = 2^{−n}` (FIELD's `ae_canonGMC_image_sim`), the law
invariance of `h^ϕ` (FIELD's `IsNormalizedLGF.map_simNorm`), the first moment (Prop L1.18, `q = 1`), the variance bound
`Var h_c(x) ≤ log(1/c) + V_x` (from `IsNormalizedLGF.covariance_sphereAvg_eq`), Gaussian exponential moments, Markov and
Borel–Cantelli; then the annuli `B(x, 2^{−k}r) ∖ B(x, 2^{−k−1}r)` for the logarithmic singularity.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped ENNReal NNReal

namespace LBMHigherDim

open HigherDimLQGMetric
open HigherDimLFPP (Rd)

variable {d : ℕ}

/-! ### Deterministic: dyadic bounds at a point give all radii -/

/-- If `ν(B(x,2^{−n})) ≤ (2^{−n})^b` for `n ≥ n₀` (`b ≥ 0`) and `ν(B(x,1)) < ∞`, then `ν(B(x,r)) ≤ C r^b` on `(0,1]`. -/
theorem exists_ball_le_of_dyadic {ν : Measure (Rd d)} {x : Rd d} {b : ℝ} (hb : 0 ≤ b) (hfin : ν (ball x 1) ≠ ⊤)
    {n₀ : ℕ} (hdy : ∀ n, n₀ ≤ n → ν (ball x ((1 / 2 : ℝ) ^ n)) ≤ ENNReal.ofReal (((1 / 2 : ℝ) ^ n) ^ b)) :
    ∃ C : ℝ, ∀ r ∈ Ioc (0 : ℝ) 1, ν (ball x r) ≤ ENNReal.ofReal (C * r ^ b) := by
  set T := (ν (ball x 1)).toReal
  have hτ : (0 : ℝ) < (1 / 2) ^ n₀ := by positivity
  refine ⟨max (2 ^ b) (T / ((1 / 2 : ℝ) ^ n₀) ^ b), fun r hr => ?_⟩
  obtain ⟨hr0, hr1⟩ := hr
  obtain ⟨n, hn1, hn2⟩ := exists_nat_pow_near_of_lt_one hr0 hr1 (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
  rcases le_or_gt n₀ n with hn | hn
  · refine (measure_mono (ball_subset_ball hn2)).trans ((hdy n hn).trans (ENNReal.ofReal_le_ofReal ?_))
    have h2 : (1 / 2 : ℝ) ^ n ≤ 2 * r := by
      have : (1 / 2 : ℝ) ^ n = 2 * (1 / 2) ^ (n + 1) := by rw [pow_succ]; ring
      rw [this]; linarith
    calc ((1 / 2 : ℝ) ^ n) ^ b ≤ (2 * r) ^ b := Real.rpow_le_rpow (by positivity) h2 hb
      _ = 2 ^ b * r ^ b := Real.mul_rpow (by norm_num) hr0.le
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
  · have hrl : (1 / 2 : ℝ) ^ n₀ ≤ r := by
      calc (1 / 2 : ℝ) ^ n₀ ≤ (1 / 2) ^ (n + 1) := pow_le_pow_of_le_one (by norm_num) (by norm_num) hn
        _ ≤ r := hn1.le
    refine (measure_mono (ball_subset_ball hr1)).trans ?_
    conv_lhs => rw [← ENNReal.ofReal_toReal hfin]
    refine ENNReal.ofReal_le_ofReal ?_
    have hra : ((1 / 2 : ℝ) ^ n₀) ^ b ≤ r ^ b := Real.rpow_le_rpow hτ.le hrl hb
    have hpos : 0 < ((1 / 2 : ℝ) ^ n₀) ^ b := by positivity
    calc T = T / ((1 / 2 : ℝ) ^ n₀) ^ b * ((1 / 2 : ℝ) ^ n₀) ^ b := by field_simp
      _ ≤ T / ((1 / 2 : ℝ) ^ n₀) ^ b * r ^ b := mul_le_mul_of_nonneg_left hra (by positivity)
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)

/-- The image of `B(0,1)` under `y ↦ x + c y` is `B(x, c)` (`c > 0`). -/
theorem image_dilation_ball_one (x : Rd d) {c : ℝ} (hc : 0 < c) :
    (fun y => x + c • (LinearIsometryEquiv.refl ℝ (Rd d)) y) '' ball 0 1 = ball x c := by
  ext y
  simp only [LinearIsometryEquiv.coe_refl, id, mem_image, mem_ball, dist_zero_right]
  constructor
  · rintro ⟨u, hu, rfl⟩
    rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hc.le]
    nlinarith [norm_nonneg u]
  · intro hy
    refine ⟨c⁻¹ • (y - x), ?_, ?_⟩
    · rw [norm_smul, Real.norm_of_nonneg (inv_pos.2 hc).le, ← dist_eq_norm, inv_mul_lt_iff₀ hc, mul_one]
      exact hy
    · rw [smul_smul, mul_inv_cancel₀ hc.ne', one_smul, add_sub_cancel]

/-! ### Probabilistic inputs -/

section Prob

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {h : Ω → DistRd d}

/-- **Law invariance of the rescaled GMC** (Lemma 3.3): `E F(Ψ_α(h^ϕ)) = E F(Ψ_α(h))` for measurable `F`. -/
theorem lintegral_canonGMC_simNorm (hd : 2 ≤ d) (hh : IsNormalizedLGF h P) (α : ℝ) {c : ℝ} (hc : 0 < c)
    (U : Rd d ≃ₗᵢ[ℝ] Rd d) (z : Rd d) {F : MeasureTheory.Measure (Rd d) → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ ω, F (canonGMC α (simNorm c U z (h ω))) ∂P = ∫⁻ ω, F (canonGMC α (h ω)) ∂P := by
  have hG : Measurable fun g : DistRd d => F (canonGMC α g) := hF.comp (measurable_canonGMC' α)
  have hm : Measurable fun ω => simNorm c U z (h ω) := (measurable_simNorm c U z).comp hh.1.measurable
  have e1 := lintegral_map hG hm (μ := P)
  have e2 := lintegral_map hG hh.1.measurable (μ := P)
  rw [hh.map_simNorm hd hc U z] at e1
  exact e1.symm.trans e2

/-- **Variance of the sphere average** (Lemma 3.9 / F6): `Var h_c(x) ≤ log(1/c) + V_x` for `c ∈ (0,1]`. -/
theorem variance_sphereAvg_le (hd : 2 ≤ d) (hh : IsNormalizedLGF h P) {c : ℝ} (hc : 0 < c) (hc1 : c ≤ 1)
    (x : Rd d) :
    Var[fun ω => sphereAvg (h ω) c x; P] ≤
      -Real.log c + (2 ^ d + 2 * (2 ^ d + Real.log (‖x‖ + 2)) + |sphEnergy d|) := by
  have hG := (hh.isGaussianProcess_sphereAvg hd hc).hasGaussianLaw_eval x
  rw [← covariance_self hG.aemeasurable, hh.covariance_sphereAvg_eq hd hc x x, sub_self, smul_zero]
  have hA := sphPotAvg_le hd (0 : Rd d)
  have hB := abs_le.1 (abs_sphPotOff_le hd hc.le hc1 (le_refl ‖x‖))
  have hE := le_abs_self (sphEnergy d)
  linarith [hB.1]

/-- **Gaussian exponential moment of the sphere average**: `E e^{t h_c(x)} ≤ e^{t²(log(1/c) + V_x)/2}`. -/
theorem integral_exp_mul_sphereAvg_le (hd : 2 ≤ d) (hh : IsNormalizedLGF h P) {c : ℝ} (hc : 0 < c) (hc1 : c ≤ 1)
    (x : Rd d) (t : ℝ) :
    ∫ ω, Real.exp (t * sphereAvg (h ω) c x) ∂P ≤
      Real.exp ((-Real.log c + (2 ^ d + 2 * (2 ^ d + Real.log (‖x‖ + 2)) + |sphEnergy d|)) * t ^ 2 / 2) := by
  have hG := (hh.isGaussianProcess_sphereAvg hd hc).hasGaussianLaw_eval x
  rw [integral_exp_mul_of_hasGaussianLaw hG (hh.integral_sphereAvg hd hc x) t]
  refine Real.exp_le_exp.2 ?_
  have := variance_sphereAvg_le hd hh hc hc1 x
  have ht : 0 ≤ t ^ 2 := sq_nonneg t
  nlinarith

/-- **Markov for the Gaussian factor**: for `t ∈ (0,1]`, `T > 0`, `p > 0`,
`P(T ≤ e^{α h_t(x)}) ≤ e^{(log(1/t) + V_x)(pα)²/2} / T^p`. -/
theorem measure_le_exp_sphereAvg_le (hd : 2 ≤ d) (hh : IsNormalizedLGF h P) {c : ℝ} (hc : 0 < c) (hc1 : c ≤ 1)
    (x : Rd d) (α : ℝ) {T p : ℝ} (hT : 0 < T) (hp : 0 < p) :
    P {ω | T ≤ Real.exp (α * sphereAvg (h ω) c x)} ≤
      ENNReal.ofReal (Real.exp ((-Real.log c + (2 ^ d + 2 * (2 ^ d + Real.log (‖x‖ + 2)) + |sphEnergy d|)) *
        (p * α) ^ 2 / 2) / T ^ p) := by
  have hG := (hh.isGaussianProcess_sphereAvg hd hc).hasGaussianLaw_eval x
  have hi := integrable_exp_mul_of_hasGaussianLaw hG (p * α)
  have hEm : AEMeasurable (fun ω => ENNReal.ofReal (Real.exp (p * α * sphereAvg (h ω) c x))) P :=
    (Real.measurable_exp.comp_aemeasurable (hG.aemeasurable.const_mul (p * α))).ennreal_ofReal
  have hsub : {ω | T ≤ Real.exp (α * sphereAvg (h ω) c x)} ⊆
      {ω | ENNReal.ofReal (T ^ p) ≤ ENNReal.ofReal (Real.exp (p * α * sphereAvg (h ω) c x))} := by
    intro ω hω
    simp only [mem_setOf_eq] at hω ⊢
    refine ENNReal.ofReal_le_ofReal ?_
    have : Real.exp (p * α * sphereAvg (h ω) c x) = Real.exp (α * sphereAvg (h ω) c x) ^ p := by
      rw [← Real.exp_mul]; ring_nf
    rw [this]
    exact Real.rpow_le_rpow hT.le hω hp.le
  have hTp : 0 < T ^ p := Real.rpow_pos_of_pos hT p
  refine (measure_mono hsub).trans ?_
  refine (meas_ge_le_lintegral_div hEm (by simpa using hTp) ENNReal.ofReal_ne_top).trans ?_
  rw [← ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall fun ω => (Real.exp_pos _).le),
    ← ENNReal.ofReal_div_of_pos hTp]
  refine ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right ?_ hTp.le)
  exact integral_exp_mul_sphereAvg_le hd hh hc hc1 x (p * α)

end Prob

/-! ### The dyadic bound at a point -/

theorem exp_div_rpow_eq {t V s q ε : ℝ} (ht : 0 < t) :
    Real.exp ((-Real.log t + V) * s) / (t ^ (-(ε / 2))) ^ q = Real.exp (V * s) * t ^ (q * (ε / 2) - s) := by
  rw [← Real.rpow_mul ht.le, Real.rpow_def_of_pos ht, Real.rpow_def_of_pos ht, ← Real.exp_sub, ← Real.exp_add]
  congr 1; ring

theorem pow_rpow_comm (n : ℕ) (e : ℝ) : ((1 / 2 : ℝ) ^ n) ^ e = ((1 / 2 : ℝ) ^ e) ^ n := by
  rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), ← Real.rpow_mul (by norm_num),
    mul_comm]

section Dyadic

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {h : Ω → DistRd d}

/-- **The dyadic bound at a point** (proof of Lemma A.1 (a)): a.s. `Ψ_α(h)(B(x,2^{−n})) ≤ (2^{−n})^{d + α²/2 − ε}` for all
large `n`. -/
theorem ae_canonGMC_ball_dyadic_le (hd : 2 ≤ d) {α : ℝ} (hin : CanonIsGMCOfInput.{0} d α) (hmom : MomGMCFacts d α)
    (hα : 0 < α) (hα' : α < Real.sqrt (2 * d)) (hh : IsNormalizedLGF h P) (x : Rd d) {ε : ℝ} (hε : 0 < ε) :
    ∀ᵐ ω ∂P, ∃ n₀ : ℕ, ∀ n, n₀ ≤ n → canonGMC α (h ω) (ball x ((1 / 2 : ℝ) ^ n)) ≤
      ENNReal.ofReal (((1 / 2 : ℝ) ^ n) ^ ((d : ℝ) + α ^ 2 / 2 - ε)) := by
  set a : ℝ := (d : ℝ) + α ^ 2 / 2 with ha
  set t : ℕ → ℝ := fun n => (1 / 2 : ℝ) ^ n with ht
  have ht0 : ∀ n, 0 < t n := fun n => by positivity
  have ht1 : ∀ n, t n ≤ 1 := fun n => pow_le_one₀ (by norm_num) (by norm_num)
  set U := LinearIsometryEquiv.refl ℝ (Rd d)
  set Z : ℕ → Ω → ℝ≥0∞ := fun n ω => canonGMC α (simNorm (t n) U x (h ω)) (ball 0 1) with hZdef
  have hscale : ∀ᵐ ω ∂P, ∀ n, canonGMC α (h ω) (ball x (t n)) =
      ENNReal.ofReal (t n ^ a * Real.exp (α * sphereAvg (h ω) (t n) x)) * Z n ω := by
    rw [ae_all_iff]; intro n
    filter_upwards [ae_canonGMC_image_sim hin hd hh (ht0 n) U x] with ω hω
    have := hω (ball 0 1) measurableSet_ball
    rwa [image_dilation_ball_one x (ht0 n)] at this
  have hβd : α ^ 2 * 1 < 2 * d := by
    have : α ^ 2 < Real.sqrt (2 * d) ^ 2 := by gcongr
    rw [Real.sq_sqrt (by positivity)] at this; linarith
  obtain ⟨K, hK0, hK⟩ := exists_lintegral_canonGMC_ball_rpow_le hmom hh le_rfl hβd 0
  have hm1 : ∫⁻ ω, canonGMC α (h ω) (ball 0 1) ∂P ≤ ENNReal.ofReal K := by
    obtain ⟨-, hb⟩ := hK 0 (by simp) 1 one_pos le_rfl
    simpa using hb
  have hZ : ∀ n, ∫⁻ ω, Z n ω ∂P ≤ ENNReal.ofReal K := fun n => by
    simp only [hZdef]
    rw [lintegral_canonGMC_simNorm hd hh α (ht0 n) U x (F := fun ν => ν (ball 0 1))
      (Measure.measurable_coe measurableSet_ball)]
    exact hm1
  have hZm : ∀ n, AEMeasurable (Z n) P := fun n =>
    ((Measure.measurable_coe measurableSet_ball).comp ((measurable_canonGMC' α).comp
      ((measurable_simNorm _ U x).comp hh.1.measurable))).aemeasurable
  set T : ℕ → ℝ := fun n => t n ^ (-(ε / 2)) with hTdef
  have hT0 : ∀ n, 0 < T n := fun n => Real.rpow_pos_of_pos (ht0 n) _
  set p : ℝ := ε / (2 * α ^ 2) with hpdef
  have hp : 0 < p := by positivity
  set V : ℝ := 2 ^ d + 2 * (2 ^ d + Real.log (‖x‖ + 2)) + |sphEnergy d| with hVdef
  set e : ℝ := p * (ε / 2) - (p * α) ^ 2 / 2 with hedef
  have he : 0 < e := by
    have : e = ε ^ 2 / (8 * α ^ 2) := by simp only [hedef, hpdef]; field_simp; ring
    rw [this]; positivity
  set B : ℕ → Set Ω := fun n =>
    {ω | ENNReal.ofReal (T n) ≤ Z n ω} ∪ {ω | T n ≤ Real.exp (α * sphereAvg (h ω) (t n) x)} with hBdef
  have hB : ∀ n, P (B n) ≤ ENNReal.ofReal (K * ((1 / 2 : ℝ) ^ (ε / 2)) ^ n) +
      ENNReal.ofReal (Real.exp (V * ((p * α) ^ 2 / 2)) * ((1 / 2 : ℝ) ^ e) ^ n) := by
    intro n
    refine (measure_union_le _ _).trans (add_le_add ?_ ?_)
    · refine (meas_ge_le_lintegral_div (hZm n) (by simpa using hT0 n) ENNReal.ofReal_ne_top).trans ?_
      calc (∫⁻ ω, Z n ω ∂P) / ENNReal.ofReal (T n) ≤ ENNReal.ofReal K / ENNReal.ofReal (T n) := by
            gcongr; exact hZ n
        _ = ENNReal.ofReal (K / T n) := (ENNReal.ofReal_div_of_pos (hT0 n)).symm
        _ = ENNReal.ofReal (K * ((1 / 2 : ℝ) ^ (ε / 2)) ^ n) := by
            congr 1
            rw [div_eq_mul_inv, hTdef, ← Real.rpow_neg (ht0 n).le, neg_neg, ht, pow_rpow_comm]
    · refine (measure_le_exp_sphereAvg_le hd hh (ht0 n) (ht1 n) x α (hT0 n) hp).trans
        (ENNReal.ofReal_le_ofReal (le_of_eq ?_))
      have e1 : Real.exp ((-Real.log (t n) + V) * (p * α) ^ 2 / 2) =
          Real.exp ((-Real.log (t n) + V) * ((p * α) ^ 2 / 2)) := by congr 1; ring
      rw [e1, hTdef, exp_div_rpow_eq (ht0 n), ht, pow_rpow_comm]
  have hθ1 : (1 / 2 : ℝ) ^ (ε / 2) < 1 := Real.rpow_lt_one (by norm_num) (by norm_num) (by positivity)
  have hθ2 : (1 / 2 : ℝ) ^ e < 1 := Real.rpow_lt_one (by norm_num) (by norm_num) he
  have hsum : ∑' n, P (B n) ≠ ⊤ := by
    refine ne_top_of_le_ne_top ?_ (ENNReal.tsum_le_tsum hB)
    rw [ENNReal.tsum_add, ← ENNReal.ofReal_tsum_of_nonneg (fun n => by positivity)
      ((summable_geometric_of_lt_one (by positivity) hθ1).mul_left K),
      ← ENNReal.ofReal_tsum_of_nonneg (fun n => by positivity)
      ((summable_geometric_of_lt_one (by positivity) hθ2).mul_left _)]
    exact ENNReal.add_ne_top.2 ⟨ENNReal.ofReal_ne_top, ENNReal.ofReal_ne_top⟩
  filter_upwards [ae_eventually_notMem hsum, hscale] with ω hω hsc
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.1 hω
  refine ⟨n₀, fun n hn => ?_⟩
  have hnot := hn₀ n hn
  simp only [hBdef, mem_union, mem_setOf_eq, not_or, not_le] at hnot
  obtain ⟨hZn, hEn⟩ := hnot
  rw [hsc n]
  have htpa : 0 < t n ^ a := Real.rpow_pos_of_pos (ht0 n) a
  calc ENNReal.ofReal (t n ^ a * Real.exp (α * sphereAvg (h ω) (t n) x)) * Z n ω
      ≤ ENNReal.ofReal (t n ^ a * T n) * ENNReal.ofReal (T n) :=
        mul_le_mul' (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hEn.le htpa.le)) hZn.le
    _ = ENNReal.ofReal (t n ^ a * T n * T n) := (ENNReal.ofReal_mul (by positivity [hT0 n])).symm
    _ = ENNReal.ofReal (t n ^ (a - ε)) := by
        congr 1
        rw [hTdef, mul_assoc, ← Real.rpow_add (ht0 n), ← Real.rpow_add (ht0 n)]
        congr 1; ring

end Dyadic

/-! ### Lemma A.1 (a) for `Ψ_α(h)` -/

section A1

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {h : Ω → DistRd d}

/-- **Lemma A.1 (a), `β = 0`, radii up to `2`** (GMC-7): for every point `x`, a.s., for every `ε' ∈ (0,1]` there is
`C` with `Ψ_α(h)(B(x,r)) ≤ C r^{d + α²/2 − ε'}` for `r ∈ (0,2]`. -/
theorem ae_canonGMC_ball_le_rpow_at_two (hd : 2 ≤ d) {α : ℝ} (hL1 : (d : ℝ) ≤ α ^ 2 → CanonL1PhaseInput.{0} d α)
    (hα : 0 < α) (hα' : α < Real.sqrt (2 * d)) (hh : IsNormalizedLGF h P) (x : Rd d) :
    ∀ᵐ ω ∂P, ∀ ε' : ℝ, 0 < ε' → ε' ≤ 1 → ∃ C : ℝ, 0 ≤ C ∧ ∀ r ∈ Ioc (0 : ℝ) 2,
      canonGMC α (h ω) (ball x r) ≤ ENNReal.ofReal (C * r ^ ((d : ℝ) + α ^ 2 / 2 - ε')) := by
  have hin : CanonIsGMCOfInput.{0} d α := canonIsGMCOfInput_of_subcritical hd hL1
  have hmom := momGMCFacts hd hL1
  have hall : ∀ᵐ ω ∂P, ∀ j : ℕ, ∃ n₀ : ℕ, ∀ n, n₀ ≤ n → canonGMC α (h ω) (ball x ((1 / 2 : ℝ) ^ n)) ≤
      ENNReal.ofReal (((1 / 2 : ℝ) ^ n) ^ ((d : ℝ) + α ^ 2 / 2 - 1 / ((j : ℝ) + 1))) := by
    rw [ae_all_iff]; intro j
    exact ae_canonGMC_ball_dyadic_le hd hin hmom hα hα' hh x (by positivity)
  filter_upwards [hall] with ω hω ε' hε' hε'1
  have hlf := isLocallyFiniteMeasure_canonGMC hd α (h ω)
  obtain ⟨j, hj⟩ := exists_nat_one_div_lt hε'
  obtain ⟨n₀, hn₀⟩ := hω j
  have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hj1 : 1 / ((j : ℝ) + 1) ≤ 1 := by rw [div_le_one (by positivity)]; linarith [j.cast_nonneg (α := ℝ)]
  have hb : 0 ≤ (d : ℝ) + α ^ 2 / 2 - 1 / ((j : ℝ) + 1) := by nlinarith [sq_nonneg α]
  obtain ⟨C, hC⟩ := exists_ball_le_of_dyadic hb measure_ball_lt_top.ne hn₀
  set M := (canonGMC α (h ω) (ball x 2)).toReal
  refine ⟨max (max C 0) M, by positivity, fun r hr => ?_⟩
  have hexp : (d : ℝ) + α ^ 2 / 2 - ε' ≤ (d : ℝ) + α ^ 2 / 2 - 1 / ((j : ℝ) + 1) := by linarith
  rcases le_or_gt r 1 with hr1 | hr1
  · refine (hC r ⟨hr.1, hr1⟩).trans (ENNReal.ofReal_le_ofReal ?_)
    calc C * r ^ ((d : ℝ) + α ^ 2 / 2 - 1 / ((j : ℝ) + 1)) ≤ max C 0 * r ^ ((d : ℝ) + α ^ 2 / 2 - 1 / ((j : ℝ) + 1)) :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity [hr.1])
      _ ≤ max C 0 * r ^ ((d : ℝ) + α ^ 2 / 2 - ε') :=
          mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge hr.1 hr1 hexp) (le_max_right _ _)
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity [hr.1])
  · refine (measure_mono (ball_subset_ball hr.2)).trans ?_
    conv_lhs => rw [← ENNReal.ofReal_toReal (measure_ball_lt_top (μ := canonGMC α (h ω))).ne]
    refine ENNReal.ofReal_le_ofReal ?_
    have hra : 1 ≤ r ^ ((d : ℝ) + α ^ 2 / 2 - ε') := Real.one_le_rpow hr1.le (by nlinarith [sq_nonneg α, hd2])
    calc M ≤ M * r ^ ((d : ℝ) + α ^ 2 / 2 - ε') := le_mul_of_one_le_right ENNReal.toReal_nonneg hra
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity [hr.1])

/-- **Lemma A.1 (a), `β = 0`** (GMC-7; blueprint L1, Lemma A.1 (a) at the point `x`): a.s., for every `ε' > 0` there is
`C` with `Ψ_α(h)(B(x,r)) ≤ C r^{d + α²/2 − ε'}` for `r ∈ (0,1]`. For `d ≥ 2`, `0 < α < √(2d)`, given the `L¹`-phase
input when `α² ≥ d`. -/
theorem ae_canonGMC_ball_le_rpow_at (hd : 2 ≤ d) {α : ℝ} (hL1 : (d : ℝ) ≤ α ^ 2 → CanonL1PhaseInput.{0} d α)
    (hα : 0 < α) (hα' : α < Real.sqrt (2 * d)) (hh : IsNormalizedLGF h P) (x : Rd d) :
    ∀ᵐ ω ∂P, ∀ ε' : ℝ, 0 < ε' → ∃ C : ℝ, ∀ r ∈ Ioc (0 : ℝ) 1,
      canonGMC α (h ω) (ball x r) ≤ ENNReal.ofReal (C * r ^ ((d : ℝ) + α ^ 2 / 2 - ε')) := by
  filter_upwards [ae_canonGMC_ball_le_rpow_at_two hd hL1 hα hα' hh x] with ω hω ε' hε'
  obtain ⟨C, hC0, hC⟩ := hω (min ε' 1) (lt_min hε' one_pos) (min_le_right _ _)
  refine ⟨C, fun r hr => (hC r ⟨hr.1, hr.2.trans one_le_two⟩).trans (ENNReal.ofReal_le_ofReal ?_)⟩
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge hr.1 hr.2 (by linarith [min_le_left ε' 1])) hC0

end A1

/-! ### Lemma A.1 (a) with the logarithmic singularity -/

/-- The annulus identity `(r 2^{−k−1})^{−γ} (2 r 2^{−k})^b = 2^γ 2^b r^{b−γ} (2^{−(b−γ)})^k`. -/
theorem annulus_rpow_eq {r γ b : ℝ} (hr : 0 < r) (k : ℕ) :
    (r * (1 / 2 : ℝ) ^ (k + 1)) ^ (-γ) * (2 * r * (1 / 2 : ℝ) ^ k) ^ b =
      2 ^ γ * 2 ^ b * r ^ (b - γ) * ((1 / 2 : ℝ) ^ (b - γ)) ^ k := by
  have h2 : (0 : ℝ) < (1 / 2) ^ k := by positivity
  rw [pow_succ, ← mul_assoc, Real.mul_rpow (by positivity) (by norm_num), Real.mul_rpow hr.le h2.le,
    Real.mul_rpow (by positivity) h2.le, Real.mul_rpow (by norm_num) hr.le, ← pow_rpow_comm,
    Real.rpow_sub hr, Real.rpow_sub h2, Real.rpow_neg hr.le, Real.rpow_neg h2.le,
    show ((1 / 2 : ℝ)) ^ (-γ) = 2 ^ γ by rw [Real.rpow_neg (by norm_num), one_div, Real.inv_rpow (by norm_num), inv_inv]]
  field_simp

section A1log

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {h : Ω → DistRd d}

/-- **Lemma A.1 (a)** (GMC-7; slice L3's input F1): for `β < Q_α = d/α + α/2` and every point `x`, a.s., for every
`ε' > 0` there is `C` with `µ_{h − β log|·−x|, α}(B(x,r)) ≤ C r^{d + α²/2 − αβ − ε'}` for `r ∈ (0,1]`
(`µ_{h − β log|·−x|, α} = gmcLog α β x h`). For `d ≥ 2`, `0 < α < √(2d)`, given the `L¹`-phase input when `α² ≥ d`. -/
theorem ae_gmcLog_ball_le_rpow (hd : 2 ≤ d) {α : ℝ} (hL1 : (d : ℝ) ≤ α ^ 2 → CanonL1PhaseInput.{0} d α)
    (hα : 0 < α) (hα' : α < Real.sqrt (2 * d)) (hh : IsNormalizedLGF h P) {β : ℝ} (hβ : β < gmcQ d α)
    (x : Rd d) :
    ∀ᵐ ω ∂P, ∀ ε' : ℝ, 0 < ε' → ∃ C : ℝ, ∀ r ∈ Ioc (0 : ℝ) 1,
      gmcLog α β x (h ω) (ball x r) ≤ ENNReal.ofReal (C * r ^ ((d : ℝ) + α ^ 2 / 2 - α * β - ε')) := by
  filter_upwards [ae_canonGMC_ball_le_rpow_at_two hd hL1 hα hα' hh x] with ω hω ε' hε'
  set μ := canonGMC α (h ω) with hμ
  set γ := α * β with hγ
  set a : ℝ := (d : ℝ) + α ^ 2 / 2 with ha
  have haγ : 0 < a - γ := by
    have : a = α * gmcQ d α := by simp only [ha, gmcQ]; field_simp
    rw [this, hγ, ← mul_sub]; exact mul_pos hα (by linarith)
  set f : Rd d → ℝ≥0∞ := ({x}ᶜ : Set (Rd d)).indicator fun y => ENNReal.ofReal (‖y - x‖ ^ (-γ)) with hf
  have hgl : ∀ s : Set (Rd d), MeasurableSet s → gmcLog α β x (h ω) s = ∫⁻ y in s, f y ∂μ := fun s hs => by
    rw [gmcLog, withDensity_apply _ hs]
  rcases le_or_gt β 0 with hβ0 | hβ0
  · -- `β ≤ 0`: the density is at most `r^{−γ}` on `B(x,r)`
    have hγ0 : γ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hα.le hβ0
    obtain ⟨C, hC0, hC⟩ := hω (min ε' 1) (lt_min hε' one_pos) (min_le_right _ _)
    refine ⟨C, fun r hr => ?_⟩
    rw [hgl _ measurableSet_ball]
    calc ∫⁻ y in ball x r, f y ∂μ ≤ ∫⁻ _y in ball x r, ENNReal.ofReal (r ^ (-γ)) ∂μ := by
          refine setLIntegral_mono measurable_const fun y hy => ?_
          by_cases hyx : y = x
          · rw [hf, indicator_of_notMem (by simp [hyx])]; exact zero_le
          · rw [hf, indicator_of_mem (by simpa using hyx)]
            refine ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow (norm_nonneg _) ?_ (by linarith))
            rw [mem_ball, dist_eq_norm] at hy; exact hy.le
      _ = ENNReal.ofReal (r ^ (-γ)) * μ (ball x r) := by rw [setLIntegral_const]
      _ ≤ ENNReal.ofReal (r ^ (-γ)) * ENNReal.ofReal (C * r ^ (a - min ε' 1)) :=
          mul_le_mul_of_nonneg_left (hC r ⟨hr.1, hr.2.trans one_le_two⟩) zero_le
      _ = ENNReal.ofReal (C * r ^ (a - γ - min ε' 1)) := by
          rw [← ENNReal.ofReal_mul (by positivity [hr.1])]
          congr 1
          rw [mul_left_comm, ← Real.rpow_add hr.1]; congr 2; ring
      _ ≤ ENNReal.ofReal (C * r ^ (a - γ - ε')) := ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_exponent_ge hr.1 hr.2 (by linarith [min_le_left ε' 1])) hC0)
  · -- `β > 0`: the annuli `B̄(x, r 2^{−k}) ∖ B̄(x, r 2^{−k−1})`
    have hγ0 : 0 < γ := mul_pos hα hβ0
    set ε'' := min (min ε' 1) ((a - γ) / 2) with hε''
    have hε''0 : 0 < ε'' := lt_min (lt_min hε' one_pos) (by linarith)
    have hε''1 : ε'' ≤ 1 := (min_le_left _ _).trans (min_le_right _ _)
    obtain ⟨C, hC0, hC⟩ := hω ε'' hε''0 hε''1
    set b := a - ε'' with hb
    set δ := b - γ with hδ
    have hδ0 : 0 < δ := by have := min_le_right (min ε' 1) ((a - γ) / 2); simp only [hδ]; linarith
    set θ := (1 / 2 : ℝ) ^ δ
    have hθ1 : θ < 1 := Real.rpow_lt_one (by norm_num) (by norm_num) hδ0
    have hθ0 : 0 ≤ θ := by positivity
    refine ⟨C * 2 ^ γ * 2 ^ b / (1 - θ), fun r hr => ?_⟩
    obtain ⟨hr0, hr1⟩ := hr
    set A : ℕ → Set (Rd d) := fun k => closedBall x (r * (1 / 2) ^ k) \ closedBall x (r * (1 / 2) ^ (k + 1))
    have hcover : ball x r ⊆ {x} ∪ ⋃ k, A k := by
      intro y hy
      by_cases hyx : y = x
      · exact Or.inl hyx
      refine Or.inr (mem_iUnion.2 ?_)
      have hd0 : 0 < dist y x := dist_pos.2 hyx
      rw [mem_ball] at hy
      obtain ⟨k, hk1, hk2⟩ := exists_nat_pow_near_of_lt_one (div_pos hd0 hr0) ((div_le_one hr0).2 hy.le)
        (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
      refine ⟨k, ?_, ?_⟩
      · rw [mem_closedBall]; rwa [div_le_iff₀' hr0] at hk2
      · rw [mem_closedBall, not_le]; rwa [lt_div_iff₀' hr0] at hk1
    have hfx : f x = 0 := by rw [hf, indicator_of_notMem (by simp)]
    have hAk : ∀ k, ∫⁻ y in A k, f y ∂μ ≤
        ENNReal.ofReal (C * 2 ^ γ * 2 ^ b * r ^ δ * θ ^ k) := by
      intro k
      have hρ : 0 < r * (1 / 2 : ℝ) ^ (k + 1) := by positivity
      calc ∫⁻ y in A k, f y ∂μ ≤ ∫⁻ _y in A k, ENNReal.ofReal ((r * (1 / 2) ^ (k + 1)) ^ (-γ)) ∂μ := by
            refine setLIntegral_mono measurable_const fun y hy => ?_
            have hy2 : r * (1 / 2) ^ (k + 1) < ‖y - x‖ := by
              have := hy.2; rw [mem_closedBall, not_le, dist_eq_norm] at this; exact this
            have hyx : y ≠ x := fun e => by rw [e, sub_self, norm_zero] at hy2; linarith
            rw [hf, indicator_of_mem (by simpa using hyx)]
            exact ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow_of_nonpos hρ hy2.le (by linarith))
        _ = ENNReal.ofReal ((r * (1 / 2) ^ (k + 1)) ^ (-γ)) * μ (A k) := by rw [setLIntegral_const]
        _ ≤ ENNReal.ofReal ((r * (1 / 2) ^ (k + 1)) ^ (-γ)) * μ (ball x (2 * r * (1 / 2) ^ k)) := by
            refine mul_le_mul_of_nonneg_left (measure_mono fun y hy => ?_) zero_le
            have := hy.1; rw [mem_closedBall] at this; rw [mem_ball]
            have : 0 < r * (1 / 2 : ℝ) ^ k := by positivity
            linarith
        _ ≤ ENNReal.ofReal ((r * (1 / 2) ^ (k + 1)) ^ (-γ)) * ENNReal.ofReal (C * (2 * r * (1 / 2) ^ k) ^ b) := by
            refine mul_le_mul_of_nonneg_left (hC _ ⟨by positivity, ?_⟩) zero_le
            have : (1 / 2 : ℝ) ^ k ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
            nlinarith
        _ = ENNReal.ofReal (C * 2 ^ γ * 2 ^ b * r ^ δ * θ ^ k) := by
            rw [← ENNReal.ofReal_mul (by positivity)]
            congr 1
            rw [mul_left_comm, annulus_rpow_eq hr0 k]
            ring
    rw [hgl _ measurableSet_ball]
    calc ∫⁻ y in ball x r, f y ∂μ ≤ ∫⁻ y in {x} ∪ ⋃ k, A k, f y ∂μ := lintegral_mono_set hcover
      _ ≤ ∫⁻ y in {x}, f y ∂μ + ∫⁻ y in ⋃ k, A k, f y ∂μ := lintegral_union_le _ _ _
      _ = ∫⁻ y in ⋃ k, A k, f y ∂μ := by rw [lintegral_singleton, hfx, zero_mul, zero_add]
      _ ≤ ∑' k, ∫⁻ y in A k, f y ∂μ := lintegral_iUnion_le _ _
      _ ≤ ∑' k, ENNReal.ofReal (C * 2 ^ γ * 2 ^ b * r ^ δ * θ ^ k) := ENNReal.tsum_le_tsum hAk
      _ = ENNReal.ofReal (C * 2 ^ γ * 2 ^ b * r ^ δ * (1 - θ)⁻¹) := by
          rw [← ENNReal.ofReal_tsum_of_nonneg (fun k => by positivity)
            ((summable_geometric_of_lt_one hθ0 hθ1).mul_left _), tsum_mul_left, tsum_geometric_of_lt_one hθ0 hθ1]
      _ ≤ ENNReal.ofReal (C * 2 ^ γ * 2 ^ b / (1 - θ) * r ^ (a - γ - ε')) := by
          refine ENNReal.ofReal_le_ofReal ?_
          have hθ' : 0 < 1 - θ := by linarith
          have hle : ε'' ≤ ε' := (min_le_left _ _).trans (min_le_left _ _)
          have hrδ : r ^ δ ≤ r ^ (a - γ - ε') := Real.rpow_le_rpow_of_exponent_ge hr0 hr1 (by
            rw [hδ, hb]; linarith)
          calc C * 2 ^ γ * 2 ^ b * r ^ δ * (1 - θ)⁻¹ = C * 2 ^ γ * 2 ^ b / (1 - θ) * r ^ δ := by ring
            _ ≤ C * 2 ^ γ * 2 ^ b / (1 - θ) * r ^ (a - γ - ε') := mul_le_mul_of_nonneg_left hrδ (by positivity)

end A1log

end LBMHigherDim
