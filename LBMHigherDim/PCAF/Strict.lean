import LBMHigherDim.PCAF.Exists
import ParameterizedWalk.Brownian.PCAFConstruction

/-!
# The clock is a PCAF in the strict sense (blueprint L2, Theorem L2.10(a), (b))

* `ae_tendstoUniformly_killedClock`: under `P_x`, `x ∈ B(0,R)`, the killed dyadic approximations `A^{2^{-k}}_{·∧τ_R}` converge
  uniformly on `[0,∞)` almost surely (Cauchy estimate + Chebyshev + Borel–Cantelli);
* `ae_clockExists`: `P_x(Λ) = 1` for EVERY `x` (`Λ = ClockExists ν`, locally uniform convergence of the dyadic approximations);
* `isStrictPCAF_pcafClock_of`: `pcafClock ν` is a PCAF in the strict sense with defining set `Λ` (Definition 5.4 corrected).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.unusedSectionVars false

open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal

namespace LBMHigherDim.PCAF

open BouRabeeGwynne ParameterizedWalk GMCTilings

variable {d : ℕ} {ν : Measure (Euc d)} {R : ℝ}

/-- The supremum of a continuous `ℝ≥0∞`-valued path is a supremum over rational times. -/
theorem iSup_eq_iSup_rat {g : ℝ≥0 → ℝ≥0∞} (hg : Continuous g) : ⨆ t, g t = ⨆ q : ℚ, g (q : ℝ).toNNReal := by
  refine le_antisymm (iSup_le fun t => ?_) (iSup_le fun q => le_iSup g _)
  obtain ⟨n, hn⟩ := exists_nat_ge t
  obtain ⟨q, -, hq⟩ := exists_seq_rat_tendsto hn
  exact le_of_tendsto' ((hg.tendsto t).comp hq) fun i => le_iSup (fun q : ℚ => g (q : ℝ).toNNReal) (q i)

/-- The sup of the squared difference of two killed clocks. -/
noncomputable def killedDiff (ν : Measure (Euc d)) (ε ε' R : ℝ) (ω : BrownianPath d) : ℝ≥0∞ :=
  ⨆ t, ENNReal.ofReal (((killedClock ν ε R ω t).toReal - (killedClock ν ε' R ω t).toReal) ^ 2)

theorem measurable_killedDiff [IsLocallyFiniteMeasure ν] {ε ε' : ℝ} (hε : 0 < ε) (hε' : 0 < ε') :
    Measurable (killedDiff ν ε ε' R) := by
  have hc : ∀ ω, Continuous fun t => ENNReal.ofReal (((killedClock ν ε R ω t).toReal -
      (killedClock ν ε' R ω t).toReal) ^ 2) := fun ω =>
    ENNReal.continuous_ofReal.comp (((ENNReal.continuousOn_toReal.comp_continuous (continuous_killedClock hε ω)
      fun t => killedClock_ne_top ω t).sub (ENNReal.continuousOn_toReal.comp_continuous
        (continuous_killedClock hε' ω) fun t => killedClock_ne_top ω t)).pow 2)
  have e : killedDiff ν ε ε' R = fun ω => ⨆ q : ℚ, ENNReal.ofReal (((killedClock ν ε R ω (q : ℝ).toNNReal).toReal -
      (killedClock ν ε' R ω (q : ℝ).toNNReal).toReal) ^ 2) := funext fun ω => iSup_eq_iSup_rat (hc ω)
  rw [e]
  exact Measurable.iSup fun q => ((((measurable_killedClock hε _).ennreal_toReal).sub
    ((measurable_killedClock hε' _).ennreal_toReal)).pow_const 2).ennreal_ofReal

/-- **Almost sure uniform convergence of the killed dyadic approximations** (Theorem L2.10(a)). -/
theorem ae_tendstoUniformly_killedClock (hd : 2 ≤ d) (hMk : BMMarkovPlus d) (hOcc : BMOccupation d)
    (hG : GreenBallFacts d) (hν : IsKatoPB ν) (hR : 0 < R) {x : Euc d} (hx : x ∈ ball (0 : Euc d) R) :
    ∀ᵐ ω ∂(bm x), ∃ ℓ : ℝ≥0 → ℝ,
      TendstoUniformly (fun (k : ℕ) t => clockApprox ν ((1 / 2) ^ k) ω (stopTimeAt R t ω)) ℓ atTop := by
  have := hν.1
  obtain ⟨C, c, hC, hc, hest⟩ := exists_lintegral_iSup_sq_killedClock_sub_le hd hMk hOcc hG hν hR
  set ε : ℕ → ℝ := fun k => (1 / 2 : ℝ) ^ k with hεdef
  have hε0 : ∀ k, 0 < ε k := fun k => by positivity
  have hε1 : ∀ k, ε k ≤ 1 := fun k => pow_le_one₀ (by norm_num) (by norm_num)
  set r : ℝ := (1 / 2 : ℝ) ^ c with hr
  have hr0 : 0 < r := by positivity
  have hr1 : r < 1 := Real.rpow_lt_one (by norm_num) (by norm_num) hc
  set q : ℝ := Real.sqrt r with hq
  have hq0 : 0 < q := Real.sqrt_pos.mpr hr0
  have hq1 : q < 1 := (Real.sqrt_lt' one_pos).mpr (by rw [one_pow]; exact hr1)
  have hεc : ∀ k, ε k ^ c = r ^ k := fun k => by
    simp only [hεdef, hr]
    rw [← Real.rpow_natCast (1 / 2 : ℝ) k, ← Real.rpow_mul (by norm_num), ← Real.rpow_natCast ((1 / 2 : ℝ) ^ c) k,
      ← Real.rpow_mul (by norm_num), mul_comm]
  -- Chebyshev
  set s : ℕ → Set (BrownianPath d) := fun k => {ω | ENNReal.ofReal (q ^ k) ≤ killedDiff ν (ε k) (ε (k + 1)) R ω}
  have hs : ∀ k, bm x (s k) ≤ ENNReal.ofReal (2 * C * q ^ k) := by
    intro k
    have hm := measurable_killedDiff (ν := ν) (R := R) (hε0 k) (hε0 (k + 1))
    have hq' : ENNReal.ofReal (q ^ k) ≠ 0 := by simp [pow_pos hq0]
    calc bm x (s k) ≤ (∫⁻ ω, killedDiff ν (ε k) (ε (k + 1)) R ω ∂(bm x)) / ENNReal.ofReal (q ^ k) :=
          meas_ge_le_lintegral_div hm.aemeasurable hq' ENNReal.ofReal_ne_top
      _ ≤ ENNReal.ofReal (C * (ε k ^ c + ε (k + 1) ^ c)) / ENNReal.ofReal (q ^ k) := by
          gcongr; exact hest _ _ (hε0 k) (hε1 k) (hε0 (k + 1)) (hε1 (k + 1)) x hx
      _ ≤ ENNReal.ofReal (2 * C * q ^ k) := by
          rw [← ENNReal.ofReal_div_of_pos (pow_pos hq0 k)]
          refine ENNReal.ofReal_le_ofReal ?_
          rw [hεc, hεc, div_le_iff₀ (pow_pos hq0 k)]
          have hrk : r ^ k = q ^ k * q ^ k := by rw [← mul_pow, hq, Real.mul_self_sqrt hr0.le]
          have hrk1 : r ^ (k + 1) ≤ r ^ k := pow_le_pow_of_le_one hr0.le hr1.le (Nat.le_succ k)
          have hqk : 0 ≤ q ^ k := by positivity
          nlinarith [mul_le_mul_of_nonneg_left hrk1 hC]
  have hsum : ∑' k, bm x (s k) ≠ ⊤ := by
    refine ne_top_of_le_ne_top ?_ (ENNReal.tsum_le_tsum hs)
    have : ∑' k : ℕ, ENNReal.ofReal (2 * C * q ^ k) = ENNReal.ofReal (2 * C / (1 - q)) := by
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun k => by positivity)]
      · rw [tsum_mul_left, tsum_geometric_of_lt_one hq0.le hq1, div_eq_mul_inv]
      · exact (summable_geometric_of_lt_one hq0.le hq1).mul_left _
    rw [this]; exact ENNReal.ofReal_ne_top
  filter_upwards [ae_eventually_notMem hsum] with ω hω
  -- eventually `sup_t |Δ_k| ≤ (√q)^k`
  obtain ⟨k₀, hk₀⟩ := eventually_atTop.mp hω
  refine exists_tendstoUniformly_of_tail_geometric (Real.sqrt_nonneg q)
    ((Real.sqrt_lt' one_pos).mpr (by rw [one_pow]; exact hq1)) (k₀ := k₀) fun k hk t => ?_
  have h1 : killedDiff ν (ε k) (ε (k + 1)) R ω < ENNReal.ofReal (q ^ k) := lt_of_not_ge (hk₀ k hk)
  have h2 : ENNReal.ofReal (((killedClock ν (ε k) R ω t).toReal - (killedClock ν (ε (k + 1)) R ω t).toReal) ^ 2) <
      ENNReal.ofReal (q ^ k) := lt_of_le_of_lt (le_iSup (fun t => ENNReal.ofReal
        (((killedClock ν (ε k) R ω t).toReal - (killedClock ν (ε (k + 1)) R ω t).toReal) ^ 2)) t) h1
  rw [ENNReal.ofReal_lt_ofReal_iff (pow_pos hq0 k)] at h2
  have e : ∀ j, (killedClock ν (ε j) R ω t).toReal = clockApprox ν ((1 / 2) ^ j) ω (stopTimeAt R t ω) := fun j =>
    ENNReal.toReal_ofReal (clockApprox_nonneg ν (hε0 j) _ _)
  rw [e, e] at h2
  calc |clockApprox ν ((1 / 2) ^ k) ω (stopTimeAt R t ω) - clockApprox ν ((1 / 2) ^ (k + 1)) ω (stopTimeAt R t ω)|
      = Real.sqrt ((clockApprox ν ((1 / 2) ^ k) ω (stopTimeAt R t ω) -
          clockApprox ν ((1 / 2) ^ (k + 1)) ω (stopTimeAt R t ω)) ^ 2) := (Real.sqrt_sq_eq_abs _).symm
    _ ≤ Real.sqrt (q ^ k) := Real.sqrt_le_sqrt h2.le
    _ = Real.sqrt q ^ k := by
        rw [show q ^ k = (Real.sqrt q ^ k) ^ 2 by rw [← pow_mul, mul_comm, pow_mul, Real.sq_sqrt hq0.le]]
        exact Real.sqrt_sq (by positivity)

/-- **`P_x(Λ) = 1` for every `x`** (Theorem L2.10(a),(b)): the dyadic approximations converge locally uniformly. -/
theorem ae_clockExists (hd : 2 ≤ d) (hMk : BMMarkovPlus d) (hOcc : BMOccupation d) (hG : GreenBallFacts d)
    (hν : IsKatoPB ν) (x : Euc d) : ∀ᵐ ω ∂(bm x), ClockExists ν ω := by
  have := hν.1
  set N₀ : ℕ := ⌈‖x‖⌉₊ + 1 with hN₀
  have hRpos : ∀ n : ℕ, (0 : ℝ) < (n + N₀ : ℕ) := fun n => by positivity
  have hxR : ∀ n : ℕ, x ∈ ball (0 : Euc d) ((n + N₀ : ℕ) : ℝ) := by
    intro n
    rw [mem_ball, dist_zero_right]
    have h1 : ‖x‖ ≤ ⌈‖x‖⌉₊ := Nat.le_ceil _
    have h2 : (⌈‖x‖⌉₊ : ℝ) < (n + N₀ : ℕ) := by rw [hN₀]; push_cast; linarith [(n.cast_nonneg : (0 : ℝ) ≤ n)]
    linarith
  have hall : ∀ᵐ ω ∂(bm x), ∀ n : ℕ, ∃ ℓ : ℝ≥0 → ℝ, TendstoUniformly
      (fun (k : ℕ) t => clockApprox ν ((1 / 2) ^ k) ω (stopTimeAt ((n + N₀ : ℕ) : ℝ) t ω)) ℓ atTop :=
    ae_all_iff.mpr fun n => ae_tendstoUniformly_killedClock hd hMk hOcc hG hν (hRpos n) (hxR n)
  filter_upwards [hall] with ω hω
  rw [ClockExists, exists_tendstoLocallyUniformly_iff fun k => continuous_clockApprox ν (dyadic_pos k) ω]
  intro T m
  obtain ⟨B, hB⟩ := (Metric.isBounded_iff_subset_closedBall (0 : Euc d)).mp
    ((isCompact_Icc (a := (0 : ℝ≥0)) (b := T)).image ω.continuous).isBounded
  set n : ℕ := ⌈B⌉₊ with hn
  have hτ : ((T : ℝ≥0) : ℝ≥0∞) ≤ exitBall ((n + N₀ : ℕ) : ℝ) ω := by
    refine le_exitBall_of_forall fun s hs => ?_
    have hsT : s ∈ Icc (0 : ℝ≥0) T := ⟨bot_le, (ENNReal.coe_lt_coe.mp hs).le⟩
    have := hB (mem_image_of_mem ω hsT)
    rw [mem_closedBall, dist_zero_right] at this
    rw [mem_ball, dist_zero_right]
    have h1 : B ≤ n := Nat.le_ceil _
    have h2 : (n : ℝ) < (n + N₀ : ℕ) := by push_cast; rw [hN₀]; push_cast; linarith [(⌈‖x‖⌉₊.cast_nonneg : (0 : ℝ) ≤ _)]
    linarith
  obtain ⟨ℓ, hℓ⟩ := hω n
  rw [Metric.tendstoUniformly_iff] at hℓ
  have hη : (0 : ℝ) < 1 / (2 * ((m : ℝ) + 1)) := by positivity
  obtain ⟨K, hK⟩ := eventually_atTop.mp (hℓ _ hη)
  refine ⟨K, fun j k q hj hk hq0 hqT => ?_⟩
  have hqT' : (((q : ℝ).toNNReal : ℝ≥0) : ℝ≥0∞) ≤ exitBall ((n + N₀ : ℕ) : ℝ) ω := by
    refine le_trans ?_ hτ
    refine ENNReal.coe_le_coe.mpr (Real.toNNReal_le_iff_le_coe.mpr ?_)
    have : (q : ℝ) ≤ (T : ℝ) := by exact_mod_cast hqT
    simpa using this
  have e : ∀ i, clockApprox ν ((1 / 2) ^ i) ω (stopTimeAt ((n + N₀ : ℕ) : ℝ) (q : ℝ).toNNReal ω) =
      clockApprox ν ((1 / 2) ^ i) ω (q : ℝ).toNNReal := fun i => by rw [stopTimeAt_of_ge hqT']
  have h1 := hK j hj (q : ℝ).toNNReal
  have h2 := hK k hk (q : ℝ).toNNReal
  rw [e, Real.dist_eq] at h1 h2
  rw [abs_sub_comm] at h1
  have : (1 : ℝ) / ((m : ℝ) + 1) = 2 * (1 / (2 * ((m : ℝ) + 1))) := by field_simp
  rw [this]
  calc |clockApprox ν ((1 / 2) ^ j) ω (q : ℝ).toNNReal - clockApprox ν ((1 / 2) ^ k) ω (q : ℝ).toNNReal|
      ≤ |clockApprox ν ((1 / 2) ^ j) ω (q : ℝ).toNNReal - ℓ ((q : ℝ).toNNReal)| +
        |ℓ ((q : ℝ).toNNReal) - clockApprox ν ((1 / 2) ^ k) ω (q : ℝ).toNNReal| := abs_sub_le _ _ _
    _ ≤ _ := by linarith

/-- **Theorem L2.10(b)**: for `ν ∈ 𝒦_pb` the limsup clock is a PCAF in the strict sense, with defining set
`Λ = ClockExists ν`. -/
theorem isStrictPCAF_pcafClock_of (hd : 2 ≤ d) (hMk : BMMarkovPlus d) (hOcc : BMOccupation d) (hG : GreenBallFacts d)
    (hν : IsKatoPB ν) : IsStrictPCAF (pcafClock ν) := by
  have := hν.1
  refine ⟨measurable_pcafClock_pathSigmaPlus, ⟨{ω | ClockExists ν ω}, measurableSet_clockExists, fun x => ?_,
    fun s ω (hω : ClockExists ν ω) => hω.shift s, fun ω (hω : ClockExists ν ω) =>
      ⟨pcafClock_zero ω, monotone_pcafClock ω, ClockExists.continuous_pcafClock hω,
      ClockExists.pcafClock_ne_top hω, fun s t => ClockExists.pcafClock_add hω s t⟩⟩⟩
  have h := ae_clockExists hd hMk hOcc hG hν x
  rw [ae_iff] at h
  exact h

end LBMHigherDim.PCAF
