import LBMHigherDim.GMC.Moments.ClockDeltaMoment

/-!
# The clock of `h − β log|·|` dominates the annulus clock (blueprint L1B, proof of Theorem L1B.10, first display)

For `ν̄ = ν.withDensity φ` with `c ≤ φ ≤ M` near the path piece, the mollified clocks compare pointwise
(`mollDens_withDensity_ge`, `clockApprox_withDensity_ge`); on the annulus piece of scale `ρ = 2^{−n}` (`5ρ/8 ≤ |B| ≤ 7ρ/8`)
the density `|y|^{−αβ}` of `gmcLog` is `≥ (ρ/2)^{|αβ|}`, hence `F̄_t ≥ (ρ/2)^{|αβ|} Δ_n` when `τ_ρ ≤ t`
(`ofReal_mul_annClock_le_pcafClock`).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped ENNReal NNReal

namespace LBMHigherDim

open BouRabeeGwynne ParameterizedWalk HigherDimLQGMetric
open HigherDimLFPP (Rd)

variable {d : ℕ}

/-- `c · ν_δ(x) ≤ (ν φ)_δ(x)` when `c ≤ φ ≤ M` on `B̄(x, δ)`. -/
theorem mollDens_withDensity_ge (ν : Measure (Euc d)) [IsLocallyFiniteMeasure ν] {φ : Euc d → ℝ≥0∞}
    (hφ : Measurable φ) (hφt : ∀ y, φ y < ⊤) {δ : ℝ} (hδ : 0 < δ) {x : Euc d} {c M : ℝ} (hc : 0 ≤ c)
    (hlow : ∀ y ∈ closedBall x δ, ENNReal.ofReal c ≤ φ y) (hup : ∀ y ∈ closedBall x δ, φ y ≤ ENNReal.ofReal M) :
    c * GMCTilings.mollDens ν δ x ≤ GMCTilings.mollDens (ν.withDensity φ) δ x := by
  unfold GMCTilings.mollDens
  rw [integral_withDensity_eq_integral_toReal_smul hφ (Eventually.of_forall hφt), ← integral_const_mul]
  obtain ⟨Mt, hMt0, hMt⟩ := GMCTilings.exists_mollTest_le (d := d) hδ
  have hcont : Continuous fun y => GMCTilings.mollTest δ x y := (GMCTilings.mollTest δ x).continuous
  have hzero : ∀ y ∉ closedBall x δ, GMCTilings.mollTest δ x y = 0 := fun y hy => by
    refine GMCTilings.mollTest_eq_zero hδ ?_
    rw [mem_closedBall, dist_eq_norm, not_le] at hy
    exact hy.le
  have hint : Integrable (fun y => (φ y).toReal • GMCTilings.mollTest δ x y) ν := by
    have hb : Integrable ((closedBall x δ).indicator fun _ => max M 0 * Mt) ν :=
      (integrableOn_const (isCompact_closedBall x δ).measure_lt_top.ne).integrable_indicator
        isClosed_closedBall.measurableSet
    refine hb.mono' ((hφ.ennreal_toReal.smul hcont.measurable).aestronglyMeasurable)
      (Eventually.of_forall fun y => ?_)
    by_cases hy : y ∈ closedBall x δ
    · rw [indicator_of_mem hy, smul_eq_mul, norm_mul, Real.norm_of_nonneg ENNReal.toReal_nonneg,
        Real.norm_of_nonneg (GMCTilings.mollTest_nonneg hδ _ _)]
      have h1 : (φ y).toReal ≤ max M 0 := by
        have := hup y hy
        exact (ENNReal.toReal_le_of_le_ofReal (le_max_right _ _) (this.trans (ENNReal.ofReal_le_ofReal
          (le_max_left _ _))))
      exact mul_le_mul h1 (hMt x y) (GMCTilings.mollTest_nonneg hδ _ _) (le_max_right _ _)
    · rw [indicator_of_notMem hy, hzero y hy, smul_zero, norm_zero]
  refine integral_mono_of_nonneg (Eventually.of_forall fun y => mul_nonneg hc (GMCTilings.mollTest_nonneg hδ _ _))
    hint (Eventually.of_forall fun y => ?_)
  by_cases hy : y ∈ closedBall x δ
  · simp only [smul_eq_mul]
    refine mul_le_mul_of_nonneg_right ?_ (GMCTilings.mollTest_nonneg hδ _ _)
    exact (ENNReal.ofReal_le_iff_le_toReal (hφt y).ne).1 (hlow y hy)
  · simp only [hzero y hy, mul_zero, smul_zero, le_refl]

/-- `c · A^δ_ℓ[ν](ω) ≤ A^δ_ℓ[ν φ](ω)` when `c ≤ φ ≤ M` within `δ` of the path on `[0, ℓ]`. -/
theorem clockApprox_withDensity_ge (ν : Measure (Euc d)) [IsLocallyFiniteMeasure ν] {φ : Euc d → ℝ≥0∞}
    (hφ : Measurable φ) (hφt : ∀ y, φ y < ⊤) [IsLocallyFiniteMeasure (ν.withDensity φ)] {δ : ℝ} (hδ : 0 < δ)
    (ω : BrownianPath d) (ℓ : ℝ≥0) {c M : ℝ} (hc : 0 ≤ c)
    (hlow : ∀ u ≤ ℓ, ∀ y ∈ closedBall (ω u) δ, ENNReal.ofReal c ≤ φ y)
    (hup : ∀ u ≤ ℓ, ∀ y ∈ closedBall (ω u) δ, φ y ≤ ENNReal.ofReal M) :
    c * GMCTilings.clockApprox ν δ ω ℓ ≤ GMCTilings.clockApprox (ν.withDensity φ) δ ω ℓ := by
  rw [GMCTilings.clockApprox_eq_timeIntegral, GMCTilings.clockApprox_eq_timeIntegral]
  unfold ParameterizedWalk.timeIntegral
  rw [← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_mono_on ℓ.coe_nonneg ?_ ?_ fun u hu => ?_
  · exact (continuous_const.mul (GMCTilings.continuous_mollDens_comp ν hδ ω |>.comp
      continuous_real_toNNReal)).intervalIntegrable _ _
  · exact ((GMCTilings.continuous_mollDens_comp (ν.withDensity φ) hδ ω).comp
      continuous_real_toNNReal).intervalIntegrable _ _
  · have hu' : u.toNNReal ≤ ℓ := Real.toNNReal_le_iff_le_coe.2 hu.2
    exact mollDens_withDensity_ge ν hφ hφt hδ hc (hlow _ hu') (hup _ hu')

/-- `y^{−a}` on `[ρ/2, ρ]`, `ρ ≤ 1`: between `(ρ/2)^{|a|}` and `(ρ/2)^{−|a|}`. -/
theorem rpow_neg_annulus_bounds {a ρ y : ℝ} (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) (hy1 : ρ / 2 ≤ y) (hy2 : y ≤ ρ) :
    (ρ / 2) ^ |a| ≤ y ^ (-a) ∧ y ^ (-a) ≤ (ρ / 2) ^ (-|a|) := by
  have hy0 : 0 < y := by linarith
  have hρ2 : 0 < ρ / 2 := by linarith
  have hρ21 : ρ / 2 ≤ 1 := by linarith
  rcases le_or_gt 0 a with ha | ha
  · rw [abs_of_nonneg ha]
    constructor
    · calc (ρ / 2) ^ a ≤ 1 := Real.rpow_le_one hρ2.le hρ21 ha
        _ ≤ y ^ (-a) := Real.one_le_rpow_of_pos_of_le_one_of_nonpos hy0 (hy2.trans hρ1) (by linarith)
    · exact Real.rpow_le_rpow_of_nonpos hρ2 hy1 (by linarith)
  · rw [abs_of_neg ha, neg_neg]
    constructor
    · exact Real.rpow_le_rpow hρ2.le hy1 (by linarith)
    · calc y ^ (-a) ≤ 1 := Real.rpow_le_one hy0.le (hy2.trans hρ1) (by linarith)
        _ ≤ (ρ / 2) ^ a := Real.one_le_rpow_of_pos_of_le_one_of_nonpos hρ2 hρ21 ha.le

/-- The density of `gmcLog α β 0`. -/
noncomputable def logDens (d : ℕ) (a : ℝ) : Euc d → ℝ≥0∞ :=
  ({0}ᶜ : Set (Euc d)).indicator fun x => ENNReal.ofReal (‖x - 0‖ ^ (-a))

theorem gmcLog_eq_withDensity (α β : ℝ) (g : DistRd d) :
    gmcLog α β 0 g = (canonGMC α g).withDensity (logDens d (α * β)) := rfl

theorem measurable_logDens (a : ℝ) : Measurable (logDens d a) := by
  unfold logDens
  refine Measurable.indicator ?_ (measurableSet_singleton 0).compl
  exact ENNReal.measurable_ofReal.comp ((continuous_norm.comp (continuous_id.sub continuous_const)).measurable.pow_const _)

theorem logDens_lt_top (a : ℝ) (y : Euc d) : logDens d a y < ⊤ := by
  unfold logDens
  by_cases hy : y ∈ ({0}ᶜ : Set (Euc d))
  · rw [indicator_of_mem hy]; exact ENNReal.ofReal_lt_top
  · rw [indicator_of_notMem hy]; exact ENNReal.zero_lt_top

theorem logDens_annulus {a ρ : ℝ} (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) {y : Euc d} (hy1 : ρ / 2 ≤ ‖y‖) (hy2 : ‖y‖ ≤ ρ) :
    ENNReal.ofReal ((ρ / 2) ^ |a|) ≤ logDens d a y ∧ logDens d a y ≤ ENNReal.ofReal ((ρ / 2) ^ (-|a|)) := by
  have hy0 : y ≠ 0 := by
    intro h; rw [h, norm_zero] at hy1; linarith
  have hb := rpow_neg_annulus_bounds (a := a) hρ hρ1 hy1 hy2
  unfold logDens
  rw [indicator_of_mem (by simpa using hy0), sub_zero]
  exact ⟨ENNReal.ofReal_le_ofReal hb.1, ENNReal.ofReal_le_ofReal hb.2⟩

/-- On `ClockExists`, `A^{2^{−k}}_ℓ[ν](θ_T b) → Δ_n`. -/
theorem tendsto_annApprox_all {ν : Measure (Euc d)} [IsLocallyFiniteMeasure ν] {n : ℕ} {b : BrownianPath d}
    (hex : GMCTilings.ClockExists ν b) :
    Tendsto (fun k : ℕ => GMCTilings.clockApprox ν ((1 / 2) ^ k) (annW n b) (annL n b)) atTop
      (𝓝 (annClock ν n b)) := by
  have h1 := tendsto_clockApprox_pcafClock hex (annT n b + annL n b)
  have h2 := tendsto_clockApprox_pcafClock hex (annT n b)
  refine (h1.sub h2).congr fun k => ?_
  rw [GMCTilings.clockApprox_add ν (GMCTilings.dyadic_pos _) b (annT n b) (annL n b)]
  simp [annW]

/-- **The clock of `h − β log|·|` dominates the annulus clock** (blueprint L1B, proof of Theorem L1B.10):
if `τ_ρ ≤ t`, `ρ = 2^{−n}`, then `F̄_t ≥ (ρ/2)^{|a|} Δ_n` (for the density `|y|^{−a}`). -/
theorem GoodAnn.ofReal_mul_annClock_le {ν : Measure (Euc d)} [IsLocallyFiniteMeasure ν] (a : ℝ)
    [IsLocallyFiniteMeasure (ν.withDensity (logDens d a))] {n : ℕ} {b : BrownianPath d} (hb : GoodAnn n b)
    (hex : GMCTilings.ClockExists ν b) {t : ℝ≥0} (ht : (exitBall ((1 / 2) ^ n) b).toNNReal ≤ t) :
    ENNReal.ofReal (((1 / 2 : ℝ) ^ n / 2) ^ |a| * annClock ν n b) ≤
      pcafClock (ν.withDensity (logDens d a)) b t := by
  have hρ := rho_pos n
  have hρ1 : ((1 : ℝ) / 2) ^ n ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  set c : ℝ := ((1 / 2 : ℝ) ^ n / 2) ^ |a| with hc_def
  have hc0 : 0 ≤ c := by positivity
  have key : ∀ k, n + 3 ≤ k → c * GMCTilings.clockApprox ν ((1 / 2) ^ k) (annW n b) (annL n b) ≤
      GMCTilings.clockApprox (ν.withDensity (logDens d a)) ((1 / 2) ^ k) b t := by
    intro k hk
    have hδ : (0 : ℝ) < (1 / 2) ^ k := by positivity
    have hδρ : ((1 : ℝ) / 2) ^ k ≤ (1 / 2) ^ n / 8 := by
      calc ((1 : ℝ) / 2) ^ k ≤ (1 / 2) ^ (n + 3) := pow_le_pow_of_le_one (by norm_num) (by norm_num) hk
        _ = (1 / 2) ^ n / 8 := by rw [pow_add]; ring
    have hann : ∀ u ≤ annL n b, ∀ y ∈ closedBall (annW n b u) ((1 / 2) ^ k),
        (1 / 2) ^ n / 2 ≤ ‖y‖ ∧ ‖y‖ ≤ (1 / 2) ^ n := by
      intro u hu y hy
      rw [mem_closedBall, dist_eq_norm] at hy
      have h1 := hb.le_annulus_norm hu
      have h2 := hb.annulus_norm_le hu
      have h3 : ‖annW n b u‖ - ‖y‖ ≤ ‖y - annW n b u‖ := by rw [norm_sub_rev]; exact norm_sub_norm_le _ _
      have h4 : ‖y‖ ≤ ‖y - annW n b u‖ + ‖annW n b u‖ := norm_le_norm_sub_add _ _
      constructor <;> linarith
    have hcmp := clockApprox_withDensity_ge ν (measurable_logDens a) (logDens_lt_top a) hδ (annW n b) (annL n b)
      (c := c) (M := ((1 / 2 : ℝ) ^ n / 2) ^ (-|a|)) hc0
      (fun u hu y hy => (logDens_annulus hρ hρ1 (hann u hu y hy).1 (hann u hu y hy).2).1)
      (fun u hu y hy => (logDens_annulus hρ hρ1 (hann u hu y hy).1 (hann u hu y hy).2).2)
    have hmono := GMCTilings.monotone_clockApprox (ν.withDensity (logDens d a)) hδ b
    have hadd := GMCTilings.clockApprox_add (ν.withDensity (logDens d a)) hδ b (annT n b) (annL n b)
    have hnn := GMCTilings.clockApprox_nonneg (ν.withDensity (logDens d a)) hδ b (annT n b)
    calc c * GMCTilings.clockApprox ν ((1 / 2) ^ k) (annW n b) (annL n b)
        ≤ GMCTilings.clockApprox (ν.withDensity (logDens d a)) ((1 / 2) ^ k) (annW n b) (annL n b) := hcmp
      _ ≤ GMCTilings.clockApprox (ν.withDensity (logDens d a)) ((1 / 2) ^ k) b (annT n b + annL n b) := by
          rw [hadd]; unfold annW; linarith
      _ ≤ _ := hmono (hb.annT_add_annL_le.trans ht)
  have hlim : Tendsto (fun k : ℕ => ENNReal.ofReal (c * GMCTilings.clockApprox ν ((1 / 2) ^ k) (annW n b) (annL n b)))
      atTop (𝓝 (ENNReal.ofReal (c * annClock ν n b))) :=
    (ENNReal.continuous_ofReal.tendsto _).comp ((tendsto_annApprox_all hex).const_mul c)
  rw [← hlim.limsup_eq]
  show _ ≤ limsup (fun k : ℕ => ENNReal.ofReal (GMCTilings.clockApprox (ν.withDensity (logDens d a))
    ((1 / 2) ^ k) b t)) atTop
  exact limsup_le_limsup (eventually_atTop.2 ⟨n + 3, fun k hk => ENNReal.ofReal_le_ofReal (key k hk)⟩)

end LBMHigherDim
