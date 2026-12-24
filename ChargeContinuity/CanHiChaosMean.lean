import ChargeContinuity.CanHiChaosMart
import LBMHigherDim.GMC.L1Phase.Closed

/-!
# No mass is lost for `β² < 2d`: the mean of the chaos is the volume (paper, page 7)

* `exists_moment`: for some `q > 1` the `q`-th moments of the masses are bounded (moment bounds of `LBMHigherDim` for log-correlated families), so the martingales are closed.
* `measurable_chaosK`: the chaos is a random measure.
* `lintegral_chaosK`: `E μ(A) = |A|` for every Borel set `A`, for every starting depth `k ≥ 0`.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open PositiveQMetric NonposCharge NonposCharge.Proofs
open scoped ENNReal NNReal

namespace ChargeContinuity.CanHi

section Gen
variable {d : ℕ} {Ω : Type*} (m : MeasurableSpace Ω) {u : ℕ → Space d → Ω → ℝ}

theorem gen_continuous (hc : ∀ n ω, Continuous fun x => u n x ω) (β : ℝ) (c : ℕ → ℝ) (n : ℕ) (ω : Ω) : Continuous fun x => Real.exp (-β * u n x ω - c n) :=
  Real.continuous_exp.comp ((continuous_const.mul (hc n ω)).sub continuous_const)

/-- the vague limit of densities which are measurable for `m` is measurable for `m` -/
theorem gen_vagueLim (hc : ∀ n ω, Continuous fun x => u n x ω) (hm : ∀ n x, Measurable (u n x)) (β : ℝ) (c : ℕ → ℝ) :
    Measurable fun ω => LBMHigherDim.vagueLim fun n => (volume : Measure (Space d)).withDensity fun x => ENNReal.ofReal (Real.exp (-β * u n x ω - c n)) := by
  refine LBMHigherDim.measurable_vagueLim (μs := fun n ω => (volume : Measure (Space d)).withDensity fun x => ENNReal.ofReal (Real.exp (-β * u n x ω - c n)))
    (fun n ω => IsLocallyFiniteMeasure.withDensity_ofReal (gen_continuous hc β c n ω)) fun n f hf _ => ?_
  have h : ∀ ω, ∫ y, f y ∂((volume : Measure (Space d)).withDensity fun x => ENNReal.ofReal (Real.exp (-β * u n x ω - c n))) = ∫ y, Real.exp (-β * u n y ω - c n) * f y := fun ω => by
    rw [integral_withDensity_eq_integral_toReal_smul (gen_continuous hc β c n ω).measurable.ennreal_ofReal (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
    exact integral_congr_ae (ae_of_all _ fun x => by simp only [ENNReal.toReal_ofReal (Real.exp_pos _).le, smul_eq_mul])
  simp only [h]
  have h2 : Measurable fun p : Ω × Space d => Real.exp (-β * u n p.2 p.1 - c n) * f p.2 :=
    (((gen_uncurry m (hc n) (hm n)).const_mul (-β)).sub_const _).exp.mul (hf.measurable.comp measurable_snd)
  exact h2.stronglyMeasurable.integral_prod_right'.measurable

end Gen

variable {d : ℕ} [NeZero d] {K : NoiseKernel d} {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}

/-- **The chaos is a random measure.** -/
theorem measurable_chaosK (S : Setup K P) (β k : ℝ) : Measurable (chaosK S β k) :=
  gen_vagueLim mΩ (u := fun n x ω => S.H k (k + n) x ω) (fun n => S.continuous_H (le_add_nat k n)) (fun n => S.measurable_H (le_add_nat k n)) β fun n => β ^ 2 / 2 * (n * Real.log 2)

theorem measurable_chaos (S : Setup K P) (β : ℝ) : Measurable (chaos S β) := by
  have h : chaos S β = chaosK S β 0 := funext fun ω => (chaosK_zero S β ω).symm
  rw [h]; exact measurable_chaosK S β 0

theorem two_inv_pow_mem (n : ℕ) : (0 : ℝ) < (2 : ℝ)⁻¹ ^ n ∧ (2 : ℝ)⁻¹ ^ n ≤ 1 := ⟨by positivity, pow_le_one₀ (by norm_num) (by norm_num)⟩

/-- the mass of a closed ball in the words of `LBMHigherDim` -/
theorem chaosMass_eq (S : Setup K P) (β k : ℝ) (n : ℕ) (A : Set (Space d)) (ω : Ω) :
    LBMHigherDim.chaosMass (volume.restrict A) (fun x y : Space d => β ^ 2 * covInt K (x - y) ((2 : ℝ) ^ (-lev k ((2 : ℝ)⁻¹ ^ n))) ((2 : ℝ) ^ (-k))) (fun x => -β * S.H k (lev k ((2 : ℝ)⁻¹ ^ n)) x ω) =
      ∫⁻ x in A, ENNReal.ofReal (densR S β k n x ω) := by
  unfold LBMHigherDim.chaosMass LBMHigherDim.chaosMassAt
  refine lintegral_congr fun x => ?_
  rw [LBMHigherDim.IsCGField.wick, id, lev_two, densR, ← bandCov_eq_covInt S (le_add_nat k n), bandCov_self S (le_add_nat k n)]
  congr 2; ring

theorem exists_moment (S : Setup K P) {β k : ℝ} (hk : 0 ≤ k) (hβ : β ^ 2 < 2 * d) {f : Space d → ℝ} (hf : Continuous f) (hfc : HasCompactSupport f) :
    ∃ q : ℝ, 1 < q ∧ ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ n, ∫⁻ ω, massK S β k n (fun x => ENNReal.ofReal (f x)) ω ^ q ∂P ≤ C := by
  obtain ⟨q, hq1, hqβ⟩ := LBMHigherDim.exists_one_lt_of_sq_lt_two_mul hβ
  obtain ⟨R, hR⟩ := hfc.isCompact.isBounded.subset_closedBall (0 : Space d)
  obtain ⟨M, hM⟩ := hfc.exists_bound_of_continuous hf
  obtain ⟨C, hC, h⟩ := (isLogCorrFamily_band S β hk).exists_lintegral_chaosMass_closedBall_rpow_le hq1.le hqβ R
  have hq0 : 0 ≤ q := by linarith
  refine ⟨q, hq1, ENNReal.ofReal M ^ q * C, ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg hq0 ENNReal.ofReal_ne_top) hC.ne, fun n => ?_⟩
  refine le_trans ?_ (mul_le_mul_right (h ((2 : ℝ)⁻¹ ^ n) (two_inv_pow_mem n).1 (two_inv_pow_mem n).2) _)
  rw [← lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg hq0 ENNReal.ofReal_ne_top)]
  refine lintegral_mono fun ω => ?_
  rw [chaosMass_eq, ← ENNReal.mul_rpow_of_nonneg _ _ hq0]
  refine ENNReal.rpow_le_rpow ?_ hq0
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← lintegral_indicator measurableSet_closedBall]
  refine lintegral_mono fun x => ?_
  by_cases hx : x ∈ Metric.closedBall (0 : Space d) R
  · rw [indicator_of_mem hx]
    exact mul_le_mul_left (ENNReal.ofReal_le_ofReal ((le_abs_self _).trans (hM x))) _
  · have h0 : f x = 0 := image_eq_zero_of_notMem_tsupport fun h => hx (hR h)
    simp only [h0, ENNReal.ofReal_zero, zero_mul, zero_le]

/-- **The martingale is closed**: the mass of a test function in the limit is integrable and has the mean `∫ f`. -/
theorem integral_chaosK (S : Setup K P) {β k : ℝ} (hk : 0 ≤ k) (hβ : β ^ 2 < 2 * d) {f : Space d → ℝ} (hf : Continuous f) (hfc : HasCompactSupport f) (hf0 : ∀ x, 0 ≤ f x) :
    Integrable (fun ω => ∫ x, f x ∂(chaosK S β k ω)) P ∧ ∫ ω, ∫ x, f x ∂(chaosK S β k ω) ∂P = ∫ x, f x := by
  have := S.isProbabilityMeasure
  obtain ⟨q, hq, C, hC, hb⟩ := exists_moment S hk hβ hf hfc
  have hmart := martingale_massK S β k hf hfc hf0
  set Y : ℕ → Ω → ℝ := fun n ω => (massK S β k n (fun x => ENNReal.ofReal (f x)) ω).toReal with hY
  have hUI := LBMHigherDim.uniformIntegrable_of_lintegral_rpow_le (μ := P) (f := Y) (fun n => ((hmart.1 n).mono ((filK S k).le n)).aestronglyMeasurable) hq hC fun n => by
    refine le_of_eq_of_le (lintegral_congr fun ω => ?_) (hb n)
    rw [hY, Real.enorm_eq_ofReal ENNReal.toReal_nonneg, ENNReal.ofReal_toReal (massK_lt_top S β k n hf hfc hf0 ω).ne]
  have hlim := hmart.submartingale.ae_tendsto_limitProcess (eLpNorm_massK_le S β k hf hfc hf0)
  have hid : (filK S k).limitProcess Y P =ᵐ[P] fun ω => ∫ x, f x ∂(chaosK S β k ω) := by
    filter_upwards [hlim, ae_isVagueLimitSeq_apxK S β k] with ω h1 h2
    exact tendsto_nhds_unique h1 ((h2.2 f hf hfc).congr fun n => integral_apxK S β k n hf hf0 ω)
  have hLi := (hmart.submartingale.memLp_limitProcess (eLpNorm_massK_le S β k hf hfc hf0)).integrable le_rfl
  refine ⟨hLi.congr hid, ?_⟩
  have h0 : ∫ ω, Y 0 ω ∂P = ∫ x, f x := by
    have e0 : ∀ ω, Y 0 ω = ∫ x, f x := fun ω => by
      simp only [hY, massK, densR, Nat.cast_zero, add_zero, S.band_self, mul_zero, zero_mul, sub_zero, Real.exp_zero, ENNReal.ofReal_one, mul_one]
      rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ hf0) hf.aestronglyMeasurable]
    simp [e0]
  rw [← integral_congr_ae hid, ← h0, integral_congr_ae (hmart.ae_eq_condExp_limitProcess hUI 0), integral_condExp]

omit [NeZero d] in
/-- a locally finite measure is determined by the test functions `f ≥ 0` -/
theorem ext_of_test {μ ν : Measure (Space d)} [IsLocallyFiniteMeasure ν] (h : ∀ f : Space d → ℝ, Continuous f → HasCompactSupport f → (∀ x, 0 ≤ f x) → ∫⁻ x, ENNReal.ofReal (f x) ∂μ = ∫⁻ x, ENNReal.ofReal (f x) ∂ν) :
    μ = ν := by
  have h1 : ∀ U : Set (Space d), IsOpen U → μ U = ν U := by
    have key : ∀ μ ν : Measure (Space d), (∀ f : Space d → ℝ, Continuous f → HasCompactSupport f → (∀ x, 0 ≤ f x) → ∫⁻ x, ENNReal.ofReal (f x) ∂μ = ∫⁻ x, ENNReal.ofReal (f x) ∂ν) →
        ∀ C U : Set (Space d), IsCompact C → IsOpen U → C ⊆ U → μ C ≤ ν U := fun μ ν h C U hC hU hCU => by
      obtain ⟨f, hf1, hf0, hfc, hf⟩ := exists_continuous_one_zero_of_isCompact hC hU.isClosed_compl (disjoint_compl_right_iff_subset.2 hCU)
      calc μ C = ∫⁻ x, C.indicator 1 x ∂μ := (lintegral_indicator_one hC.measurableSet).symm
        _ ≤ ∫⁻ x, ENNReal.ofReal (f x) ∂μ := lintegral_mono fun x => by
            by_cases hx : x ∈ C
            · rw [indicator_of_mem hx, hf1 hx]; simp
            · rw [indicator_of_notMem hx]; exact zero_le
        _ = ∫⁻ x, ENNReal.ofReal (f x) ∂ν := h f f.continuous hfc fun x => (hf x).1
        _ ≤ ∫⁻ x, U.indicator 1 x ∂ν := lintegral_mono fun x => by
            by_cases hx : x ∈ U
            · rw [indicator_of_mem hx]; exact ENNReal.ofReal_le_one.2 (hf x).2
            · rw [hf0 hx]; simp
        _ = ν U := lintegral_indicator_one hU.measurableSet
    have hloc : ∀ x : Space d, μ (Metric.closedBall x 1) < ∞ := fun x =>
      (key μ ν h _ _ (isCompact_closedBall x 1) Metric.isOpen_ball (Metric.closedBall_subset_ball one_lt_two)).trans_lt Metric.isBounded_ball.measure_lt_top
    have : IsLocallyFiniteMeasure μ := ⟨fun x => ⟨_, Metric.closedBall_mem_nhds x one_pos, hloc x⟩⟩
    intro U hU
    refine le_antisymm ?_ ?_
    · rw [hU.measure_eq_iSup_isCompact μ]
      exact iSup₂_le fun C hC => iSup_le fun hCc => key μ ν h C U hCc hU hC
    · rw [hU.measure_eq_iSup_isCompact ν]
      exact iSup₂_le fun C hC => iSup_le fun hCc => key ν μ (fun f a b c => (h f a b c).symm) C U hCc hU hC
  have hs : ∀ n : ℕ, μ (Metric.ball 0 n) ≠ ∞ := fun n => by rw [h1 _ Metric.isOpen_ball]; exact Metric.isBounded_ball.measure_lt_top.ne
  exact Measure.ext_of_generateFrom_of_iUnion {U | IsOpen U} (fun n : ℕ => Metric.ball 0 n) BorelSpace.measurable_eq isPiSystem_isOpen (Metric.iUnion_ball_nat 0) (fun n => (Metric.isOpen_ball : IsOpen (Metric.ball (0 : Space d) (n : ℝ)))) hs fun U hU => h1 U hU

/-- **`E μ(A) = |A|`** for Borel sets `A`, every starting depth. -/
theorem lintegral_chaosK (S : Setup K P) {β k : ℝ} (hk : 0 ≤ k) (hβ : β ^ 2 < 2 * d) {A : Set (Space d)} (hA : MeasurableSet A) : ∫⁻ ω, chaosK S β k ω A ∂P = volume A := by
  have hm := measurable_chaosK S β k
  have h : P.bind (chaosK S β k) = volume := ext_of_test fun f hf hfc hf0 => by
    obtain ⟨h1, h2⟩ := integral_chaosK S hk hβ hf hfc hf0
    have h3 : ∀ ω, ∫⁻ x, ENNReal.ofReal (f x) ∂(chaosK S β k ω) = ENNReal.ofReal (∫ x, f x ∂(chaosK S β k ω)) := fun ω =>
      (ofReal_integral_eq_lintegral_ofReal (LBMHigherDim.integrable_of_cc hf hfc) (ae_of_all _ hf0)).symm
    rw [Measure.lintegral_bind hm.aemeasurable hf.measurable.ennreal_ofReal.aemeasurable, lintegral_congr h3, ← ofReal_integral_eq_lintegral_ofReal h1 (ae_of_all _ fun ω => integral_nonneg hf0), h2,
      ofReal_integral_eq_lintegral_ofReal (LBMHigherDim.integrable_of_cc hf hfc) (ae_of_all _ hf0)]
  rw [← Measure.bind_apply hA hm.aemeasurable, h]

end ChargeContinuity.CanHi
