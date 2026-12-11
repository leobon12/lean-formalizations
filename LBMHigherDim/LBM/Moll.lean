import LBMHigherDim.LBM.Instances
import LBMHigherDim.PCAF.RevuzStep

/-!
# The mollifier instance (I1) of target (a3) (`lbm_a3_moll`; Theorem 5.12 (B2) for `µ * ρ_ε`)

For `ν ∈ 𝒦_pb` and `ε_k ↓ 0`: the densities `ν * ρ_{ε_k}` are continuous and nonnegative, `(ν * ρ_{ε_k}) dy → ν` vaguely
(`isVagueLimitSeq_mollMeas`: `∫ k d(ν * ρ_ε) = ∫ (k * ρ_ε) dν` by Tonelli, `k * ρ_ε → k` pointwise with a compactly
supported bound), and they have a uniform local power ball bound (`mollMeas_ball_le`: `ν(B(x, 2r))` if `ε ≤ r`;
`‖ρ_ε‖_∞ |B(x,r)| ν(B(x, 2ε)) ≲ r^d ε^{a−d} ≤ r^a` if `r < ε`, for `a ≤ d`), hence uniform Kato control.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Filter Topology Set Metric
open scoped ENNReal NNReal

namespace LBMHigherDim

open BouRabeeGwynne ParameterizedWalk

attribute [local irreducible] GMCTilings.mollTest

variable {d : ℕ}

/-- A smaller exponent keeps a local power ball bound (radii `≤ 1`). -/
theorem IsLocalPowerBound.mono_exp {ν : Measure (Euc d)} {a a' : ℝ} (hν : IsLocalPowerBound ν a) (h : a' ≤ a) :
    IsLocalPowerBound ν a' := by
  intro R hR
  obtain ⟨C, hC⟩ := hν R hR
  refine ⟨max C 0, fun x hx r hr => (hC x hx r hr).trans (ENNReal.ofReal_le_ofReal ?_)⟩
  have h1 : r ^ a ≤ r ^ a' := Real.rpow_le_rpow_of_exponent_ge hr.1 hr.2 h
  have h2 : 0 ≤ r ^ a := by have := hr.1.le; positivity
  nlinarith [le_max_left C 0, le_max_right C 0]

/-- A local power ball bound extends to radii `≤ ρ₀` (masses of balls are finite). -/
theorem exists_powerBound_le {ν : Measure (Euc d)} [IsLocallyFiniteMeasure ν] {a : ℝ} (ha : 0 ≤ a)
    (hν : IsLocalPowerBound ν a) {R : ℝ} (hR : 0 < R) {ρ₀ : ℝ} (hρ₀ : 1 ≤ ρ₀) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ closedBall (0 : Euc d) R, ∀ ρ : ℝ, 0 < ρ → ρ ≤ ρ₀ →
      ν (ball x ρ) ≤ ENNReal.ofReal (C * ρ ^ a) := by
  obtain ⟨C, hC⟩ := hν R hR
  set M : ℝ := (ν (closedBall (0 : Euc d) (R + ρ₀))).toReal
  have hMfin : ν (closedBall (0 : Euc d) (R + ρ₀)) ≠ ⊤ := measure_closedBall_lt_top.ne
  refine ⟨max (max C 0) M, le_max_of_le_left (le_max_right _ _), fun x hx ρ hρ hρρ => ?_⟩
  have hρa : 0 ≤ ρ ^ a := by positivity
  rcases le_or_gt ρ 1 with h1 | h1
  · refine (hC x hx ρ ⟨hρ, h1⟩).trans (ENNReal.ofReal_le_ofReal ?_)
    nlinarith [le_max_left (max C 0) M, le_max_left C 0]
  · have hsub : ball x ρ ⊆ closedBall (0 : Euc d) (R + ρ₀) := by
      intro v hv
      rw [mem_ball] at hv
      rw [mem_closedBall] at hx ⊢
      calc dist v 0 ≤ dist v x + dist x 0 := dist_triangle _ _ _
        _ ≤ ρ₀ + R := by linarith
        _ = R + ρ₀ := by ring
    have h1a : 1 ≤ ρ ^ a := Real.one_le_rpow h1.le ha
    calc ν (ball x ρ) ≤ ν (closedBall (0 : Euc d) (R + ρ₀)) := measure_mono hsub
      _ = ENNReal.ofReal M := (ENNReal.ofReal_toReal hMfin).symm
      _ ≤ _ := ENNReal.ofReal_le_ofReal (by nlinarith [le_max_right (max C 0) M, ENNReal.toReal_nonneg (a :=
            ν (closedBall (0 : Euc d) (R + ρ₀)))])

theorem lintegral_ofReal_mollTest {ε : ℝ} (hε : 0 < ε) (w : Euc d) :
    ∫⁻ y, ENNReal.ofReal (GMCTilings.mollTest ε w y) = 1 := by
  rw [← ofReal_integral_eq_lintegral_ofReal
    ((GMCTilings.mollTest ε w).continuous.integrable_of_hasCompactSupport (GMCTilings.mollTest ε w).hasCompactSupport)
    (Eventually.of_forall fun y => GMCTilings.mollTest_nonneg hε w y), GMCTilings.integral_mollTest hε w,
    ENNReal.ofReal_one]

theorem lintegral_const_mul_ofReal_mollTest {ε : ℝ} (hε : 0 < ε) (w : Euc d) (c : ℝ≥0∞) :
    ∫⁻ y, c * ENNReal.ofReal (GMCTilings.mollTest ε w y) = c := by
  have hm : Measurable fun y => ENNReal.ofReal (GMCTilings.mollTest ε w y) :=
    (GMCTilings.mollTest ε w).continuous.measurable.ennreal_ofReal
  rw [lintegral_const_mul c hm, lintegral_ofReal_mollTest hε w, mul_one]

theorem mollTest_eq_zero_of_le {ε : ℝ} (hε : 0 < ε) {w y : Euc d} (h : ε ≤ dist y w) :
    GMCTilings.mollTest ε w y = 0 :=
  GMCTilings.mollTest_eq_zero hε (by rwa [← dist_eq_norm])

/-- `∫ 1_{B(x,r)} d(ν * ρ_ε) = ∫ (∫_{B(x,r)} ρ_ε(w, y) dy) ν(dw)`. -/
theorem mollMeas_ball_eq {ν : Measure (Euc d)} [IsLocallyFiniteMeasure ν] {ε : ℝ} (hε : 0 < ε) (x : Euc d) (r : ℝ) :
    PCAF.mollMeas ν ε (ball x r) = ∫⁻ w, (∫⁻ y in ball x r, ENNReal.ofReal (GMCTilings.mollTest ε w y)) ∂ν := by
  rw [← lintegral_indicator_one measurableSet_ball,
    PCAF.lintegral_mollMeas hε (measurable_one.indicator measurableSet_ball)]
  refine lintegral_congr fun w => ?_
  rw [← lintegral_indicator measurableSet_ball]
  refine lintegral_congr fun y => ?_
  by_cases hy : y ∈ ball x r <;> simp [hy]

/-- The real inequality of the regime `r < ε`. -/
theorem key_small_radius {a r ε : ℝ} (had : a ≤ d) (hr : 0 < r) (hrε : r < ε) :
    (ε ^ d)⁻¹ * r ^ d * (2 * ε) ^ a ≤ 2 ^ a * r ^ a := by
  have hε : 0 < ε := hr.trans hrε
  set t := r / ε with ht
  have ht0 : 0 < t := div_pos hr hε
  have ht1 : t ≤ 1 := (div_le_one hε).2 hrε.le
  have hr' : r = t * ε := by rw [ht, div_mul_cancel₀ _ hε.ne']
  have hεd : (ε ^ d) ≠ 0 := pow_ne_zero _ hε.ne'
  have e1 : (ε ^ d)⁻¹ * r ^ d = t ^ (d : ℝ) := by
    rw [hr', mul_pow, Real.rpow_natCast]; field_simp
  have e2 : r ^ a = t ^ a * ε ^ a := by rw [hr', Real.mul_rpow ht0.le hε.le]
  rw [e1, e2, Real.mul_rpow (by norm_num) hε.le]
  have h3 : t ^ (d : ℝ) ≤ t ^ a := Real.rpow_le_rpow_of_exponent_ge ht0 ht1 had
  have h4 : 0 ≤ (2 : ℝ) ^ a * ε ^ a := by positivity
  nlinarith

/-- **Uniform ball bound for the mollified measures** (`a ≤ d`, `ε ≤ E`). -/
theorem mollMeas_ball_le (hd : 2 ≤ d) {ν : Measure (Euc d)} [IsLocallyFiniteMeasure ν] {a C E R : ℝ} (ha : 0 ≤ a)
    (had : a ≤ d) (hC : 0 ≤ C)
    (hb : ∀ x ∈ closedBall (0 : Euc d) R, ∀ ρ : ℝ, 0 < ρ → ρ ≤ 2 * E + 2 → ν (ball x ρ) ≤ ENNReal.ofReal (C * ρ ^ a))
    {Mρ : ℝ} (hMρ0 : 0 ≤ Mρ) (hMρ : ∀ ε : ℝ, 0 < ε → ∀ x y : Euc d, GMCTilings.mollTest ε x y ≤ Mρ * (ε ^ d)⁻¹)
    {ε : ℝ} (hε : 0 < ε) (hεE : ε ≤ E) {x : Euc d} (hx : x ∈ closedBall (0 : Euc d) R) {r : ℝ}
    (hr : r ∈ Ioc (0 : ℝ) 1) :
    PCAF.mollMeas ν ε (ball x r) ≤
      ENNReal.ofReal (max (C * 2 ^ a) (Mρ * (volume (ball (0 : Euc d) 1)).toReal * C * 2 ^ a) * r ^ a) := by
  have : Nonempty (Fin d) := ⟨⟨0, by omega⟩⟩
  have : Nontrivial (Euc d) := inferInstance
  have hra : 0 ≤ r ^ a := by have := hr.1.le; positivity
  set V : ℝ := (volume (ball (0 : Euc d) 1)).toReal with hV
  have hV0 : 0 ≤ V := ENNReal.toReal_nonneg
  have hVfin : volume (ball (0 : Euc d) 1) ≠ ⊤ := measure_ball_lt_top.ne
  rw [mollMeas_ball_eq hε x r]
  rcases le_or_gt ε r with hεr | hrε
  · calc ∫⁻ w, (∫⁻ y in ball x r, ENNReal.ofReal (GMCTilings.mollTest ε w y)) ∂ν
        ≤ ∫⁻ w, (ball x (2 * r)).indicator 1 w ∂ν := by
          refine lintegral_mono fun w => ?_
          by_cases hw : w ∈ ball x (2 * r)
          · rw [indicator_of_mem hw, Pi.one_apply]
            exact (setLIntegral_le_lintegral _ _).trans (lintegral_ofReal_mollTest hε w).le
          · refine le_of_eq ?_
            rw [indicator_of_notMem hw]
            refine (setLIntegral_congr_fun measurableSet_ball fun y hy => ?_).trans (lintegral_zero)
            rw [mem_ball] at hw hy
            push_neg at hw
            rw [mollTest_eq_zero_of_le hε (by linarith [dist_triangle w y x, dist_comm y w]), ENNReal.ofReal_zero]
      _ = ν (ball x (2 * r)) := lintegral_indicator_one measurableSet_ball
      _ ≤ ENNReal.ofReal (C * (2 * r) ^ a) := hb x hx (2 * r) (by linarith [hr.1]) (by linarith [hr.2])
      _ ≤ _ := by
          refine ENNReal.ofReal_le_ofReal ?_
          rw [Real.mul_rpow (by norm_num) hr.1.le]
          nlinarith [le_max_left (C * 2 ^ a) (Mρ * V * C * 2 ^ a)]
  · set B : ℝ≥0∞ := ENNReal.ofReal (Mρ * (ε ^ d)⁻¹) * volume (ball x r) with hB
    calc ∫⁻ w, (∫⁻ y in ball x r, ENNReal.ofReal (GMCTilings.mollTest ε w y)) ∂ν
        ≤ ∫⁻ w, (ball x (2 * ε)).indicator (fun _ => B) w ∂ν := by
          refine lintegral_mono fun w => ?_
          by_cases hw : w ∈ ball x (2 * ε)
          · rw [indicator_of_mem hw, hB, ← setLIntegral_const]
            exact setLIntegral_mono measurable_const fun y _ => ENNReal.ofReal_le_ofReal (hMρ ε hε w y)
          · refine le_of_eq ?_
            rw [indicator_of_notMem hw]
            refine (setLIntegral_congr_fun measurableSet_ball fun y hy => ?_).trans (lintegral_zero)
            rw [mem_ball] at hw hy
            push_neg at hw
            rw [mollTest_eq_zero_of_le hε (by linarith [dist_triangle w y x, dist_comm y w]), ENNReal.ofReal_zero]
      _ = B * ν (ball x (2 * ε)) := lintegral_indicator_const measurableSet_ball B
      _ ≤ B * ENNReal.ofReal (C * (2 * ε) ^ a) := by
          gcongr
          exact hb x hx (2 * ε) (by linarith) (by linarith)
      _ = ENNReal.ofReal (Mρ * V * C * ((ε ^ d)⁻¹ * r ^ d * (2 * ε) ^ a)) := by
          have hA : 0 ≤ Mρ * (ε ^ d)⁻¹ := mul_nonneg hMρ0 (inv_nonneg.2 (pow_nonneg hε.le _))
          have hA' : 0 ≤ Mρ * (ε ^ d)⁻¹ * (r ^ d * V) := mul_nonneg hA (mul_nonneg (pow_nonneg hr.1.le _) hV0)
          rw [hB, Measure.addHaar_ball _ _ hr.1.le, finrank_euclideanSpace_fin, ← ENNReal.ofReal_toReal hVfin,
            ← ENNReal.ofReal_mul (pow_nonneg hr.1.le _), ← ENNReal.ofReal_mul hA, ← ENNReal.ofReal_mul hA']
          congr 1; ring
      _ ≤ _ := by
          refine ENNReal.ofReal_le_ofReal ?_
          have hk := key_small_radius had hr.1 hrε
          have hMVC : 0 ≤ Mρ * V * C := mul_nonneg (mul_nonneg hMρ0 hV0) hC
          calc Mρ * V * C * ((ε ^ d)⁻¹ * r ^ d * (2 * ε) ^ a) ≤ Mρ * V * C * (2 ^ a * r ^ a) :=
                mul_le_mul_of_nonneg_left hk hMVC
            _ = Mρ * V * C * 2 ^ a * r ^ a := by ring
            _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) hra

/-- `∫ k(y) ρ_ε(w, y) dy → k(w)` for continuous `k` (pointwise in `w`). -/
theorem tendsto_lintegral_mul_mollTest {f : Euc d → ℝ} (hf : Continuous f) (w : Euc d) {εs : ℕ → ℝ}
    (hε : ∀ k, 0 < εs k) (hlim : Tendsto εs atTop (𝓝 0)) :
    Tendsto (fun k => ∫⁻ y, ENNReal.ofReal (f y) * ENNReal.ofReal (GMCTilings.mollTest (εs k) w y)) atTop
      (𝓝 (ENNReal.ofReal (f w))) := by
  -- on `B(w, ε)` the integrand is controlled by `f w ± δ`
  have hloc : ∀ δ : ℝ, 0 < δ → ∀ᶠ k in atTop, ∀ y, GMCTilings.mollTest (εs k) w y ≠ 0 → |f y - f w| < δ := by
    intro δ hδ
    obtain ⟨η, hη, hηf⟩ := Metric.continuousAt_iff.1 hf.continuousAt δ hδ
    filter_upwards [hlim.eventually (gt_mem_nhds hη)] with k hk y hy
    have hy' : dist y w < εs k := by
      by_contra hc; push_neg at hc; exact hy (mollTest_eq_zero_of_le (hε k) hc)
    have := hηf (hy'.trans hk)
    rwa [Real.dist_eq] at this
  rw [tendsto_order]
  constructor
  · intro a ha
    have hcont : Tendsto (fun δ : ℝ => ENNReal.ofReal (f w - δ)) (𝓝 0) (𝓝 (ENNReal.ofReal (f w))) := by
      have hc : Continuous fun δ : ℝ => ENNReal.ofReal (f w - δ) :=
        ENNReal.continuous_ofReal.comp ((continuous_const : Continuous fun _ : ℝ => f w).sub continuous_id)
      simpa using hc.tendsto (0 : ℝ)
    obtain ⟨δ, hδa, hδ⟩ := ((hcont.mono_left nhdsWithin_le_nhds).eventually (lt_mem_nhds ha)).and
      self_mem_nhdsWithin |>.exists (f := 𝓝[>] (0 : ℝ))
    filter_upwards [hloc δ hδ] with k hk
    refine lt_of_lt_of_le hδa ?_
    calc ENNReal.ofReal (f w - δ) = ∫⁻ y, ENNReal.ofReal (f w - δ) * ENNReal.ofReal (GMCTilings.mollTest (εs k) w y) :=
          (lintegral_const_mul_ofReal_mollTest (hε k) w _).symm
      _ ≤ _ := lintegral_mono fun y => by
          by_cases hy : GMCTilings.mollTest (εs k) w y = 0
          · rw [hy, ENNReal.ofReal_zero, mul_zero, mul_zero]
          · gcongr
            have := hk y hy
            rw [abs_lt] at this
            linarith
  · intro b hb
    have hcont : Tendsto (fun δ : ℝ => ENNReal.ofReal (f w + δ)) (𝓝 0) (𝓝 (ENNReal.ofReal (f w))) := by
      have hc : Continuous fun δ : ℝ => ENNReal.ofReal (f w + δ) :=
        ENNReal.continuous_ofReal.comp ((continuous_const : Continuous fun _ : ℝ => f w).add continuous_id)
      simpa using hc.tendsto (0 : ℝ)
    obtain ⟨δ, hδb, hδ⟩ := ((hcont.mono_left nhdsWithin_le_nhds).eventually (gt_mem_nhds hb)).and
      self_mem_nhdsWithin |>.exists (f := 𝓝[>] (0 : ℝ))
    filter_upwards [hloc δ hδ] with k hk
    refine lt_of_le_of_lt ?_ hδb
    calc ∫⁻ y, ENNReal.ofReal (f y) * ENNReal.ofReal (GMCTilings.mollTest (εs k) w y)
        ≤ ∫⁻ y, ENNReal.ofReal (f w + δ) * ENNReal.ofReal (GMCTilings.mollTest (εs k) w y) := lintegral_mono fun y => by
          by_cases hy : GMCTilings.mollTest (εs k) w y = 0
          · rw [hy, ENNReal.ofReal_zero, mul_zero, mul_zero]
          · gcongr
            have := hk y hy
            rw [abs_lt] at this
            linarith
      _ = ENNReal.ofReal (f w + δ) := lintegral_const_mul_ofReal_mollTest (hε k) w _

/-- `∫ k d(ν * ρ_{ε_k}) → ∫ k dν` for `k ∈ C_c` (`k ↦ ofReal k`). -/
theorem tendsto_lintegral_mollMeas_of_cc {ν : Measure (Euc d)} [IsLocallyFiniteMeasure ν] {f : Euc d → ℝ}
    (hf : Continuous f) (hfc : HasCompactSupport f) {εs : ℕ → ℝ} (hε : ∀ k, 0 < εs k)
    (hlim : Tendsto εs atTop (𝓝 0)) :
    Tendsto (fun k => ∫⁻ y, ENNReal.ofReal (f y) ∂(PCAF.mollMeas ν (εs k))) atTop
      (𝓝 (∫⁻ y, ENNReal.ofReal (f y) ∂ν)) := by
  have e : ∀ k, ∫⁻ y, ENNReal.ofReal (f y) ∂(PCAF.mollMeas ν (εs k)) =
      ∫⁻ w, (∫⁻ y, ENNReal.ofReal (f y) * ENNReal.ofReal (GMCTilings.mollTest (εs k) w y)) ∂ν := fun k =>
    PCAF.lintegral_mollMeas (hε k) hf.measurable.ennreal_ofReal
  simp_rw [e]
  obtain ⟨Rf, hRf⟩ := hfc.isCompact.isBounded.subset_closedBall 0
  obtain ⟨S, hS⟩ := hfc.exists_bound_of_continuous hf
  refine tendsto_lintegral_filter_of_dominated_convergence
    ((closedBall (0 : Euc d) (Rf + 1)).indicator fun _ => ENNReal.ofReal S) (Eventually.of_forall fun k => ?_) ?_ ?_
    (Eventually.of_forall fun w => tendsto_lintegral_mul_mollTest hf w hε hlim)
  · exact Measurable.lintegral_prod_right' (f := fun p : Euc d × Euc d =>
      ENNReal.ofReal (f p.2) * ENNReal.ofReal (GMCTilings.mollTest (εs k) p.1 p.2))
      ((hf.measurable.ennreal_ofReal.comp measurable_snd).mul (GMCTilings.measurable_ofReal_mollTest (hε k)))
  · filter_upwards [hlim.eventually (ge_mem_nhds one_pos)] with k hk
    refine Eventually.of_forall fun w => ?_
    by_cases hw : w ∈ closedBall (0 : Euc d) (Rf + 1)
    · rw [indicator_of_mem hw]
      calc ∫⁻ y, ENNReal.ofReal (f y) * ENNReal.ofReal (GMCTilings.mollTest (εs k) w y)
          ≤ ∫⁻ y, ENNReal.ofReal S * ENNReal.ofReal (GMCTilings.mollTest (εs k) w y) := lintegral_mono fun y => by
            gcongr; exact (le_abs_self _).trans (by simpa [Real.norm_eq_abs] using hS y)
        _ = ENNReal.ofReal S := lintegral_const_mul_ofReal_mollTest (hε k) w _
    · rw [indicator_of_notMem hw]
      refine le_of_eq ((lintegral_congr fun y => ?_).trans lintegral_zero)
      by_cases hy : GMCTilings.mollTest (εs k) w y = 0
      · rw [hy, ENNReal.ofReal_zero, mul_zero]
      · have hyw : dist y w < εs k := by
          by_contra hc; push_neg at hc; exact hy (mollTest_eq_zero_of_le (hε k) hc)
        have hyf : y ∉ tsupport f := by
          intro hy'
          have h1 := hRf hy'
          rw [mem_closedBall, dist_zero_right] at h1
          apply hw
          rw [mem_closedBall, dist_zero_right]
          calc ‖w‖ ≤ ‖w - y‖ + ‖y‖ := norm_le_norm_sub_add w y
            _ ≤ 1 + Rf := by rw [← dist_eq_norm, dist_comm]; linarith
            _ = Rf + 1 := by ring
        rw [image_eq_zero_of_notMem_tsupport hyf, ENNReal.ofReal_zero, zero_mul]
  · rw [lintegral_indicator_const measurableSet_closedBall]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top measure_closedBall_lt_top.ne

/-- **Vague convergence of the mollified measures.** -/
theorem isVagueLimitSeq_mollMeas {ν : Measure (Euc d)} (hlf : IsLocallyFiniteMeasure ν) {εs : ℕ → ℝ}
    (hε : ∀ k, 0 < εs k) (hlim : Tendsto εs atTop (𝓝 0)) :
    IsVagueLimitSeq (fun k => PCAF.mollMeas ν (εs k)) ν := by
  refine ⟨hlf, fun f hf hfc => ?_⟩
  have hl : ∀ k, IsLocallyFiniteMeasure (PCAF.mollMeas ν (εs k)) := fun k =>
    IsLocallyFiniteMeasure.withDensity_ofReal (GMCTilings.continuous_mollDens ν (hε k))
  have e : ∀ (μ : Measure (Euc d)) [IsLocallyFiniteMeasure μ], ∫ x, f x ∂μ =
      (∫⁻ x, ENNReal.ofReal (f x) ∂μ).toReal - (∫⁻ x, ENNReal.ofReal (-f x) ∂μ).toReal := fun μ _ =>
    integral_eq_lintegral_pos_part_sub_lintegral_neg_part (integrable_of_cc hf hfc)
  simp_rw [e]
  have hfin : ∀ g : Euc d → ℝ, Continuous g → HasCompactSupport g → ∫⁻ x, ENNReal.ofReal (g x) ∂ν ≠ ⊤ :=
    fun g hg hgc => (integrable_of_cc hg hgc).lintegral_lt_top.ne
  exact ((ENNReal.tendsto_toReal (hfin f hf hfc)).comp (tendsto_lintegral_mollMeas_of_cc hf hfc hε hlim)).sub
    ((ENNReal.tendsto_toReal (hfin _ hf.neg hfc.neg)).comp (tendsto_lintegral_mollMeas_of_cc hf.neg hfc.neg hε hlim))

/-- **The mollifier instance (I1) for a fixed `ν ∈ 𝒦_pb`.** -/
theorem moll_approx_of_isKatoPB (hd : 2 ≤ d) {ν : Measure (Euc d)} (hν : IsKatoPB ν) (εs : ℕ → ℝ)
    (hpos : ∀ k, 0 < εs k) (hlim : Tendsto εs atTop (𝓝 0)) :
    (∀ k, Continuous (mollOf ν (εs k))) ∧ (∀ k y, 0 ≤ mollOf ν (εs k) y) ∧
      IsVagueLimitSeq (fun k => volume.withDensity fun y => ENNReal.ofReal (mollOf ν (εs k) y)) ν ∧
      HasUniformKato (fun k => volume.withDensity fun y => ENNReal.ofReal (mollOf ν (εs k) y)) := by
  obtain ⟨hlf, a, hda, hpow⟩ := hν
  have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have ha' : (d : ℝ) - 2 < min a d := lt_min hda (by linarith)
  have ha'0 : 0 ≤ min a d := by linarith
  have hpow' := hpow.mono_exp (min_le_left a d)
  have hv : IsVagueLimitSeq (fun k => PCAF.mollMeas ν (εs k)) ν := isVagueLimitSeq_mollMeas hlf hpos hlim
  have hl : ∀ k, IsLocallyFiniteMeasure (PCAF.mollMeas ν (εs k)) := fun k =>
    IsLocallyFiniteMeasure.withDensity_ofReal (GMCTilings.continuous_mollDens ν (hpos k))
  obtain ⟨E, hE⟩ := hlim.bddAbove_range
  have hE' : ∀ k, εs k ≤ E := fun k => hE ⟨k, rfl⟩
  have hE0 : 0 ≤ E := (hpos 0).le.trans (hE' 0)
  obtain ⟨Mρ, hMρ0, hMρ⟩ := GMCTilings.exists_mollTest_le_inv d
  refine ⟨fun k => GMCTilings.continuous_mollDens ν (hpos k),
    fun k y => integral_nonneg fun z => GMCTilings.mollTest_nonneg (hpos k) y z, hv, ?_⟩
  refine hasUniformKato_of_uniformBound hd ha' (fun R hR => ?_) (fun R => exists_mass_bound_of_vague hl hv R)
  obtain ⟨C, hC0, hC⟩ := exists_powerBound_le ha'0 hpow' hR (ρ₀ := 2 * E + 2) (by linarith)
  exact ⟨_, fun k x hx r hr => mollMeas_ball_le hd ha'0 (min_le_right a d) hC0 hC hMρ0 hMρ (hpos k) (hE' k) hx hr⟩

/-- **Target `lbm_a3_moll`** (instance (I1)). -/
theorem lbm_a3_moll_of {γ : ℝ} (hγ : Subcritical d γ) (hF : MomFieldFacts d)
    (hL1 : (d : ℝ) ≤ GMCTilings.alpha d γ ^ 2 → CanonL1PhaseInput.{0} d (GMCTilings.alpha d γ))
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {h : Ω → HigherDimLQGMetric.DistRd d}
    (hh : HigherDimLQGMetric.IsNormalizedLGF h P) :
    ∀ᵐ ω ∂P, ∀ εs : ℕ → ℝ, (∀ k, 0 < εs k) → Tendsto εs atTop (𝓝 0) →
      (∀ k, Continuous (mollOf (lbmGMC d γ (h ω)) (εs k))) ∧ (∀ k y, 0 ≤ mollOf (lbmGMC d γ (h ω)) (εs k) y) ∧
      IsVagueLimitSeq (fun k => volume.withDensity fun y => ENNReal.ofReal (mollOf (lbmGMC d γ (h ω)) (εs k) y))
        (lbmGMC d γ (h ω)) ∧
      HasUniformKato (fun k => volume.withDensity fun y => ENNReal.ofReal (mollOf (lbmGMC d γ (h ω)) (εs k) y)) := by
  filter_upwards [ae_isKatoPB_lbmGMC hγ hF hL1 hh] with ω hω εs hpos hlim
  exact moll_approx_of_isKatoPB hγ.two_le hω εs hpos hlim

end LBMHigherDim
