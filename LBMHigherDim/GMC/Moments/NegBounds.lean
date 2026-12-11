import LBMHigherDim.GMC.Moments.NegClock
import LBMHigherDim.GMC.Moments.ExitTail
import LBMHigherDim.GMC.Moments.PointBound

/-!
# Bounds for the assembly of NEG (blueprint L1B, Theorem L1B.10)

* `lintegral_annClock_rpow_neg_le_geom`: for the LBM measure, `E ⊗ E_0[Δ_n^{−p}] ≤ K₀ K₁^n` with finite `K₀, K₁`;
* `isLocallyFiniteMeasure_withDensity_logDens`, `ae_isLocallyFiniteMeasure_gmcLog`: a.s. `µ_{h − β log|·|}` is locally
  finite (Lemma A.1 (a) at `0`, `ae_gmcLog_ball_le_rpow`, and the bounded density away from `0`).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped ENNReal NNReal

namespace LBMHigherDim

open BouRabeeGwynne ParameterizedWalk HigherDimLQGMetric
open HigherDimLFPP (Rd)

variable {d : ℕ}

/-- The constants of Lemma L1B.9 (a) are geometric in `n`. -/
theorem annR_const_eq (κ c₀ β p : ℝ) (hκ : 0 < κ) (n : ℕ) :
    (κ * ((annR n : ℝ≥0) : ℝ) ^ 2) ^ (-p) *
        Real.exp ((p ^ 2 + p) * (β * Real.log (1 / ((annR n : ℝ≥0) : ℝ)) + c₀) / 2) =
      ((κ / 16) ^ (-p) * Real.exp ((p ^ 2 + p) * (β * Real.log 4 + c₀) / 2)) *
        ((1 / 4 : ℝ) ^ (-p) * Real.exp ((p ^ 2 + p) * β * Real.log 2 / 2)) ^ n := by
  rw [coe_annR]
  have h4 : (0 : ℝ) < (1 / 4) ^ n := by positivity
  have e1 : κ * (1 / 4 * (1 / 2) ^ n) ^ 2 = (κ / 16) * (1 / 4) ^ n := by
    rw [mul_pow, ← pow_mul, mul_comm n 2, pow_mul]; norm_num; ring
  have e2 : Real.log (1 / (1 / 4 * (1 / 2 : ℝ) ^ n)) = Real.log 4 + n * Real.log 2 := by
    rw [one_div, mul_inv, Real.log_mul (by norm_num) (by positivity), ← inv_pow, Real.log_pow,
      show ((1 : ℝ) / 4)⁻¹ = 4 by norm_num, show ((1 : ℝ) / 2)⁻¹ = 2 by norm_num]
  rw [e1, e2, Real.mul_rpow (by positivity) h4.le, mul_pow]
  have e3 : ((1 / 4 : ℝ) ^ n) ^ (-p) = ((1 / 4 : ℝ) ^ (-p)) ^ n := by
    rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), ← Real.rpow_mul (by norm_num),
      mul_comm]
  have e4 : Real.exp ((p ^ 2 + p) * (β * (Real.log 4 + n * Real.log 2) + c₀) / 2) =
      Real.exp ((p ^ 2 + p) * (β * Real.log 4 + c₀) / 2) * Real.exp ((p ^ 2 + p) * β * Real.log 2 / 2) ^ n := by
    rw [← Real.exp_nat_mul, ← Real.exp_add]; congr 1; ring
  rw [e3, e4]
  ring

/-- `µ φ_a` is locally finite as soon as `µ` is and `(µ φ_a)(B(0,1)) < ∞` (the density is bounded away from `0`). -/
theorem isLocallyFiniteMeasure_withDensity_logDens {ν : Measure (Euc d)} [IsLocallyFiniteMeasure ν] (a : ℝ)
    (h0 : ν.withDensity (logDens d a) (ball 0 1) ≠ ⊤) : IsLocallyFiniteMeasure (ν.withDensity (logDens d a)) := by
  refine ⟨fun x => ?_⟩
  by_cases hx : ‖x‖ < 1
  · exact ⟨ball 0 1, isOpen_ball.mem_nhds (mem_ball_zero_iff.2 hx), h0.lt_top⟩
  · rw [not_lt] at hx
    refine ⟨ball x (1 / 2), ball_mem_nhds x (by norm_num), ?_⟩
    set R : ℝ := ‖x‖ + 1 / 2
    set M : ℝ := (1 / 2 : ℝ) ^ (-a) + R ^ (-a)
    have hb : ∀ y ∈ ball x (1 / 2), logDens d a y ≤ ENNReal.ofReal M := by
      intro y hy
      rw [mem_ball, dist_eq_norm] at hy
      have h1 : 1 / 2 ≤ ‖y‖ := by
        have := norm_sub_norm_le x y
        rw [norm_sub_rev] at hy
        linarith
      have h2 : ‖y‖ ≤ R := by
        have := norm_le_norm_sub_add y x
        show ‖y‖ ≤ ‖x‖ + 1 / 2
        linarith
      have hy0 : y ≠ 0 := by intro h; rw [h, norm_zero] at h1; linarith
      unfold logDens
      rw [indicator_of_mem (by simpa using hy0), sub_zero]
      refine ENNReal.ofReal_le_ofReal ?_
      have hyp : 0 < ‖y‖ := by linarith
      rcases le_or_gt 0 a with ha | ha
      · have := Real.rpow_le_rpow_of_nonpos (by norm_num : (0 : ℝ) < 1 / 2) h1 (by linarith : -a ≤ 0)
        have : 0 ≤ R ^ (-a) := Real.rpow_nonneg (by linarith) _
        linarith
      · have := Real.rpow_le_rpow hyp.le h2 (by linarith : 0 ≤ -a)
        have : 0 ≤ (1 / 2 : ℝ) ^ (-a) := Real.rpow_nonneg (by norm_num) _
        linarith
    rw [withDensity_apply _ measurableSet_ball]
    calc ∫⁻ y in ball x (1 / 2), logDens d a y ∂ν ≤ ∫⁻ _y in ball x (1 / 2), ENNReal.ofReal M ∂ν :=
          setLIntegral_mono measurable_const hb
      _ = ENNReal.ofReal M * ν (ball x (1 / 2)) := setLIntegral_const _ _
      _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top
          ((measure_mono ball_subset_closedBall).trans_lt (isCompact_closedBall x _).measure_lt_top)

section LBM

variable {γ : ℝ}

/-- a.s. on the canonical field and `P_0`-a.s., `Δ_n ≥ 0` for every `n`. -/
theorem ae_annClock_nonneg (hγ : Subcritical d γ) :
    ∀ᵐ z ∂((normLGFLaw d).prod (bm (0 : Euc d))), ∀ n, 0 ≤ annClock (lbmGMC d γ z.1) n z.2 := by
  have hd := hγ.two_le
  filter_upwards [ae_clockExists_lbmGMC_prod hγ] with z hz n
  haveI : IsLocallyFiniteMeasure (lbmGMC d γ z.1) := isLocallyFiniteMeasure_canonGMC hd _ _
  exact ge_of_tendsto' (tendsto_annApprox_all hz) fun k =>
    GMCTilings.clockApprox_nonneg _ (GMCTilings.dyadic_pos k) _ _

/-- **Lemma L1B.9 (a) for the LBM measure**: `E ⊗ E_0[Δ_n^{−p}] ≤ K₀ K₁^n`. -/
theorem lintegral_annClock_rpow_neg_le_geom (hγ : Subcritical d γ) {p : ℝ} (hp : 0 < p) :
    ∃ K₀ K₁ : ℝ≥0∞, K₀ ≠ ⊤ ∧ K₁ ≠ ⊤ ∧ ∀ n, ∫⁻ z, ENNReal.ofReal (annClock (lbmGMC d γ z.1) n z.2) ^ (-p)
      ∂((normLGFLaw d).prod (bm (0 : Euc d))) ≤ K₀ * K₁ ^ n := by
  have hd := hγ.two_le
  have := isProbabilityMeasure_normLGFLaw hd
  have hn := isNormalizedLGF_normLGFLaw hd
  have hgmc : IsGMCOf (normLGFLaw d) (GMCTilings.alpha d γ) id Set.univ
      (fun g => canonGMC (GMCTilings.alpha d γ) (id g)) :=
    canonIsGMCOfInput_of_subcritical hd hγ.l1Phase hn
  have hμ := isGMCLimitOf_canonGMC hgmc
  have hX := isLogCorrFamily_sphereAvg (momFieldFacts hd) hn (GMCTilings.alpha d γ)
  have hlf : ∀ g : DistRd d, IsLocallyFiniteMeasure (canonGMC (GMCTilings.alpha d γ) (id g)) :=
    fun g => isLocallyFiniteMeasure_canonGMC hd _ _
  have hμm : Measurable fun g : DistRd d => canonGMC (GMCTilings.alpha d γ) (id g) := measurable_lbmGMC d γ
  obtain ⟨c₀, κ, hc₀, hκ, H⟩ := hμ.lintegral_annClock_rpow_neg_le hd hX hlf hμm (ae_clockExists_lbmGMC_prod hγ)
    (fun n => (ae_annClock_nonneg hγ).mono fun z hz => hz n)
  set EY := ∫⁻ z, ENNReal.ofReal (halfClock (lbmGMC d γ z.1) z.2) ^ (-p) ∂((normLGFLaw d).prod (bm (0 : Euc d)))
    with hEY
  have hEYt : EY ≠ ⊤ := (lintegral_halfClock_rpow_neg_lt_top hγ hp).ne
  set β' := GMCTilings.alpha d γ ^ 2
  refine ⟨ENNReal.ofReal ((κ / 16) ^ (-p) * Real.exp ((p ^ 2 + p) * (β' * Real.log 4 + c₀) / 2)) * EY,
    ENNReal.ofReal ((1 / 4 : ℝ) ^ (-p) * Real.exp ((p ^ 2 + p) * β' * Real.log 2 / 2)),
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top hEYt, ENNReal.ofReal_ne_top, fun n => ?_⟩
  have h := H n hp
  have hpos : 0 < κ * ((annR n : ℝ≥0) : ℝ) ^ 2 := by have := annR_pos n; positivity
  rw [ENNReal.ofReal_rpow_of_pos hpos, ← ENNReal.ofReal_mul (Real.rpow_nonneg hpos.le _),
    annR_const_eq κ c₀ β' p hκ n, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow (by positivity)] at h
  change _ ≤ ENNReal.ofReal _ * ENNReal.ofReal _ ^ n * EY at h
  refine h.trans (le_of_eq ?_)
  ring

/-- a.s. `µ_{h − β log|·|, α} = gmcLog α β 0 h` is locally finite, for `β < Q`. -/
theorem ae_isLocallyFiniteMeasure_gmcLog (hγ : Subcritical d γ) {β : ℝ} (hβ : β < GMCTilings.coupling d γ) :
    ∀ᵐ g ∂(normLGFLaw d), IsLocallyFiniteMeasure
      ((lbmGMC d γ g).withDensity (logDens d (GMCTilings.alpha d γ * β))) := by
  have hd := hγ.two_le
  have := isProbabilityMeasure_normLGFLaw hd
  filter_upwards [ae_gmcLog_ball_le_rpow hd hγ.l1Phase hγ.alpha_pos hγ.alpha_lt_sqrt
    (isNormalizedLGF_normLGFLaw hd) (hβ.trans_le hγ.coupling_le_gmcQ) 0] with g hg
  have : IsLocallyFiniteMeasure (lbmGMC d γ g) := isLocallyFiniteMeasure_canonGMC hd _ _
  obtain ⟨C, hC⟩ := hg 1 one_pos
  have h1 := hC 1 ⟨one_pos, le_rfl⟩
  exact isLocallyFiniteMeasure_withDensity_logDens _ (ne_top_of_le_ne_top ENNReal.ofReal_ne_top h1)

end LBM

end LBMHigherDim
