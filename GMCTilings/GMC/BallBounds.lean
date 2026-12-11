import GMCTilings.GMC.BallNeg
import GMCTilings.GMC.Grid

/-!
# Lemma 3.B: almost sure ball bounds for the field

`IsBallBound μ e ℓ R`: `c r^ℓ ≤ μ(B(z,r)) ≤ C r^e` for `|z| ≤ R`, `0 < r ≤ 1`. The dyadic scales are controlled by the union bound over a grid, with Lemma 3.A(a) (`k = 2d`) and Lemma 3.A(b); here the argument runs directly on
every ball `B̄(0,R)`, with no recentring.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Filter Topology Set Metric
open scoped ENNReal

namespace GMCTilings

open HigherDimLQGMetric
open HigherDimLFPP (Rd)

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {h : Ω → DistRd d}

/-- The ball bounds of Lemma 3.B on `B̄(0, R)`. -/
def IsBallBound (μ : Measure (Rd d)) (e : ℝ) (ℓ : ℕ) (R : ℝ) : Prop :=
  ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ z : Rd d, ‖z‖ ≤ R → ∀ r, 0 < r → r ≤ 1 →
    μ (ball z r) ≤ ENNReal.ofReal (C * r ^ e) ∧ ENNReal.ofReal (c * r ^ ℓ) ≤ μ (ball z r)

/-- **From dyadic scales to all scales.** -/
theorem isBallBound_of_dyadic {μ : Measure (Rd d)} [IsLocallyFiniteMeasure μ] {e : ℝ} (he : 0 ≤ e) {ℓ : ℕ} {R : ℝ}
    {S S' : ℕ → Finset (Rd d)} (hS : ∀ n, ∀ z : Rd d, ‖z‖ ≤ R → ∃ l ∈ S n, ‖z - l‖ ≤ (1 / 2) ^ (n + 2))
    (hS' : ∀ n, ∀ z : Rd d, ‖z‖ ≤ R → ∃ l ∈ S' n, ‖z - l‖ ≤ (1 / 2) ^ (n + 6)) {n₀ : ℕ}
    (hup : ∀ n, n₀ ≤ n → ∀ l ∈ S n, μ (closedBall l ((1 / 2) ^ (n + 1))) ≤ ENNReal.ofReal (((1 / 2 : ℝ) ^ (n + 1)) ^ e))
    (hlow : ∀ n, n₀ ≤ n → ∀ l ∈ S' n, ENNReal.ofReal (((1 / 2 : ℝ) ^ (n + 5)) ^ ℓ) ≤ μ (closedBall l ((1 / 2) ^ (n + 5)))) :
    IsBallBound μ e ℓ R := by
  set r₀ : ℝ := (1 / 2) ^ (n₀ + 2) with hr₀
  have hr₀pos : 0 < r₀ := by positivity
  have hr₀1 : r₀ ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  set M := μ (closedBall (0 : Rd d) (R + 1)) with hM
  have hMfin : M ≠ ⊤ := (isCompact_closedBall _ _).measure_lt_top.ne
  set c : ℝ := (1 / 8) ^ ℓ * r₀ ^ ℓ with hc
  have hcpos : 0 < c := by positivity
  set C : ℝ := 4 ^ e + M.toReal * (r₀ ^ e)⁻¹ + 1 with hC
  have hrpe : 0 < r₀ ^ e := Real.rpow_pos_of_pos hr₀pos e
  have hCpos : 0 < C := by
    have h1 : 0 < (4 : ℝ) ^ e := Real.rpow_pos_of_pos (by norm_num) e
    have h2 : 0 ≤ M.toReal * (r₀ ^ e)⁻¹ := by positivity
    linarith
  -- the small scales
  have hsmall : ∀ z : Rd d, ‖z‖ ≤ R → ∀ r, 0 < r → r ≤ r₀ →
      μ (ball z r) ≤ ENNReal.ofReal (4 ^ e * r ^ e) ∧ ENNReal.ofReal ((1 / 8) ^ ℓ * r ^ ℓ) ≤ μ (ball z r) := by
    intro z hz r hr hrr₀
    obtain ⟨m, hm1, hm2⟩ := exists_nat_pow_near_of_lt_one hr (hrr₀.trans hr₀1) (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
    have hm : n₀ + 2 ≤ m := by
      by_contra hlt
      have hlt' : m + 1 ≤ n₀ + 2 := by omega
      have : ((1 : ℝ) / 2) ^ (n₀ + 2) ≤ (1 / 2) ^ (m + 1) := pow_le_pow_of_le_one (by norm_num) (by norm_num) hlt'
      linarith
    obtain ⟨n, rfl⟩ : ∃ n, m = n + 2 := ⟨m - 2, by omega⟩
    have hn : n₀ ≤ n := by omega
    have hp1 : ((1 : ℝ) / 2) ^ (n + 1) = 4 * (1 / 2) ^ (n + 2 + 1) := by ring
    have hp5 : ((1 : ℝ) / 2) ^ (n + 5) = (1 / 8) * (1 / 2) ^ (n + 2) := by ring
    have hp6 : ((1 : ℝ) / 2) ^ (n + 6) = (1 / 16) * (1 / 2) ^ (n + 2) := by ring
    have hp2 : ((1 : ℝ) / 2) ^ (n + 2) = 2 * (1 / 2) ^ (n + 2 + 1) := by ring
    constructor
    · obtain ⟨l, hl, hzl⟩ := hS n z hz
      have hsub : ball z r ⊆ closedBall l ((1 / 2) ^ (n + 1)) := by
        intro y hy
        rw [mem_ball, dist_eq_norm] at hy
        rw [mem_closedBall, dist_eq_norm]
        have e1 : y - l = (y - z) + (z - l) := by abel
        rw [e1]
        have h1 := norm_add_le (y - z) (z - l)
        have h2 : ((1 : ℝ) / 2) ^ (n + 1) = 2 * (1 / 2) ^ (n + 2) := by ring
        linarith
      refine (measure_mono hsub).trans ((hup n hn l hl).trans (ENNReal.ofReal_le_ofReal ?_))
      have h3 : ((1 : ℝ) / 2) ^ (n + 1) ≤ 4 * r := by
        rw [hp1]
        linarith
      calc (((1 : ℝ) / 2) ^ (n + 1)) ^ e ≤ (4 * r) ^ e := Real.rpow_le_rpow (by positivity) h3 he
        _ = _ := Real.mul_rpow (by norm_num) hr.le
    · obtain ⟨l, hl, hzl⟩ := hS' n z hz
      have hsub : closedBall l ((1 / 2) ^ (n + 5)) ⊆ ball z r := by
        intro y hy
        rw [mem_closedBall, dist_eq_norm] at hy
        rw [mem_ball, dist_eq_norm]
        have e1 : y - z = (y - l) - (z - l) := by abel
        rw [e1]
        have h1 := norm_sub_le (y - l) (z - l)
        have h4 : (0 : ℝ) < (1 / 2) ^ (n + 2 + 1) := by positivity
        rw [hp5] at hy
        rw [hp6] at hzl
        rw [hp2] at hy hzl
        linarith
      refine le_trans ?_ ((hlow n hn l hl).trans (measure_mono hsub))
      refine ENNReal.ofReal_le_ofReal ?_
      have h5 : (1 / 8) * r ≤ (1 / 2) ^ (n + 5) := by
        rw [hp5]
        linarith
      calc (1 / 8 : ℝ) ^ ℓ * r ^ ℓ = ((1 / 8) * r) ^ ℓ := (mul_pow _ _ _).symm
        _ ≤ _ := pow_le_pow_left₀ (by positivity) h5 ℓ
  refine ⟨C, c, hCpos, hcpos, fun z hz r hr hr1 => ?_⟩
  have hrℓ : r ^ ℓ ≤ 1 := pow_le_one₀ hr.le hr1
  rcases le_or_gt r r₀ with hrr₀ | hrr₀
  · obtain ⟨h1, h2⟩ := hsmall z hz r hr hrr₀
    constructor
    · refine h1.trans (ENNReal.ofReal_le_ofReal ?_)
      refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hr.le _)
      have h3 : 0 ≤ M.toReal * (r₀ ^ e)⁻¹ := by positivity
      linarith
    · refine le_trans (ENNReal.ofReal_le_ofReal ?_) h2
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      have : r₀ ^ ℓ ≤ 1 := pow_le_one₀ hr₀pos.le hr₀1
      calc c = (1 / 8) ^ ℓ * r₀ ^ ℓ := rfl
        _ ≤ (1 / 8) ^ ℓ * 1 := mul_le_mul_of_nonneg_left this (by positivity)
        _ = _ := mul_one _
  · constructor
    · have hsub : ball z r ⊆ closedBall (0 : Rd d) (R + 1) := by
        intro y hy
        rw [mem_ball, dist_eq_norm] at hy
        rw [mem_closedBall_zero_iff]
        have := norm_le_norm_add_norm_sub' y z
        linarith
      refine (measure_mono hsub).trans ?_
      refine (le_of_eq (ENNReal.ofReal_toReal hMfin).symm).trans (ENNReal.ofReal_le_ofReal ?_)
      have hre : r₀ ^ e ≤ r ^ e := Real.rpow_le_rpow hr₀pos.le hrr₀.le he
      have h4 : M.toReal * (r₀ ^ e)⁻¹ * r ^ e ≥ M.toReal := by
        have h5 : 1 ≤ (r₀ ^ e)⁻¹ * r ^ e := by
          rw [← div_eq_inv_mul, one_le_div hrpe]
          exact hre
        have h6 : 0 ≤ M.toReal := ENNReal.toReal_nonneg
        calc M.toReal = M.toReal * 1 := (mul_one _).symm
          _ ≤ M.toReal * ((r₀ ^ e)⁻¹ * r ^ e) := mul_le_mul_of_nonneg_left h5 h6
          _ = _ := by ring
      have h7 : 0 ≤ r ^ e := Real.rpow_nonneg hr.le _
      have h8 : 0 ≤ (4 ^ e + 1) * r ^ e := by positivity
      calc M.toReal ≤ M.toReal * (r₀ ^ e)⁻¹ * r ^ e := h4
        _ ≤ (4 ^ e + 1) * r ^ e + M.toReal * (r₀ ^ e)⁻¹ * r ^ e := by linarith
        _ = _ := by rw [hC]; ring
    · obtain ⟨_, h2⟩ := hsmall z hz r₀ hr₀pos le_rfl
      have hmono : μ (ball z r₀) ≤ μ (ball z r) := measure_mono (ball_subset_ball hrr₀.le)
      refine le_trans (ENNReal.ofReal_le_ofReal ?_) (h2.trans hmono)
      have hcc : 0 ≤ (1 / 8 : ℝ) ^ ℓ * r₀ ^ ℓ := by positivity
      calc c * r ^ ℓ ≤ c * 1 := mul_le_mul_of_nonneg_left hrℓ hcpos.le
        _ = _ := mul_one _

/-! ### Borel–Cantelli at the dyadic scales -/

theorem rpow_half_pow (n : ℕ) (ξ : ℝ) : (((1 : ℝ) / 2) ^ n) ^ ξ = (((1 : ℝ) / 2) ^ ξ) ^ n := by
  rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), ← Real.rpow_mul (by norm_num), mul_comm]

/-- A geometric sum of `ofReal`. -/
theorem tsum_ofReal_geom_ne_top {A ξ : ℝ} (hA : 0 ≤ A) (hξ : 0 < ξ) :
    ∑' n : ℕ, ENNReal.ofReal (A * (((1 : ℝ) / 2) ^ ξ) ^ n) ≠ ⊤ := by
  have hb : ((1 : ℝ) / 2) ^ ξ < 1 := Real.rpow_lt_one (by norm_num) (by norm_num) hξ
  have hs : Summable fun n : ℕ => A * (((1 : ℝ) / 2) ^ ξ) ^ n :=
    (summable_geometric_of_lt_one (by positivity) hb).mul_left A
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => by positivity) hs]
  exact ENNReal.ofReal_ne_top

theorem term_arith {K ϱ a b : ℝ} (k : ℕ) (hϱ : 0 < ϱ) :
    K * (2 * ϱ) ^ a / (ϱ ^ b) ^ k = (K * 2 ^ a) * ϱ ^ (a - b * k) := by
  rw [Real.mul_rpow (by norm_num) hϱ.le, Real.rpow_sub hϱ, ← Real.rpow_mul_natCast hϱ.le]
  have : ϱ ^ (b * (k : ℝ)) ≠ 0 := (Real.rpow_pos_of_pos hϱ _).ne'
  field_simp

/-- The exponent of the moment in the upper bound, `k = 2d`. -/
theorem eE_two_mul (d : ℕ) (β : ℝ) : eE d β 0 (2 * d) = 2 * (d : ℝ) ^ 2 - β ^ 2 * ((d : ℝ) * (2 * (d : ℝ) - 1)) := by
  unfold eE
  push_cast
  ring

/-- **The upper tail at dyadic scales** (Lemma 3.B, Step 1). -/
theorem IsCovField.ae_eventually_upper (hd : 3 ≤ d) (hh : IsCovField h P) {β : ℝ} (hβ : β ^ 2 * (2 * (d : ℝ) - 1) < 1 / 4) {R : ℝ}
    (hR : 0 ≤ R) {S : ℕ → Finset (Rd d)} (hScard : ∀ n, ((S n).card : ℝ) ≤ cGrid d R * (((1 / 2 : ℝ) ^ (n + 2))⁻¹) ^ d)
    (hSn : ∀ n, ∀ l ∈ S n, ‖l‖ ≤ R + (1 / 2) ^ (n + 2)) :
    ∀ᵐ ω ∂P, ∀ᶠ n in atTop, ∀ l ∈ S n,
      gmc β (h ω) (closedBall l ((1 / 2) ^ (n + 1))) ≤ ENNReal.ofReal (((1 / 2 : ℝ) ^ (n + 1)) ^ ((d : ℝ) - 5 / 8)) := by
  have hdR : (3 : ℝ) ≤ d := by exact_mod_cast hd
  have := hh.isProb
  have hβ0 : 0 ≤ β ^ 2 := sq_nonneg β
  have hβ1 : β ^ 2 < 1 := by
    have : 5 * β ^ 2 ≤ β ^ 2 * (2 * (d : ℝ) - 1) := by nlinarith
    linarith
  have hβ2 : β ^ 2 + 2 < d := by linarith
  set k : ℕ := 2 * d with hk
  have hkβ : (k : ℝ) * β ^ 2 < d := by
    rw [hk]
    push_cast
    have hd0 : (0 : ℝ) < d := by linarith
    nlinarith
  set R' := R + 2 with hR'
  set K := kK d β R' 0 k with hK
  have hK0 : 0 ≤ K := kK_nonneg d β R' k 0
  set e := (d : ℝ) - 5 / 8 with he
  set ξ := (d : ℝ) * (1 / 4 - β ^ 2 * (2 * (d : ℝ) - 1)) with hξ
  have hξpos : 0 < ξ := mul_pos (by linarith) (by linarith)
  -- the event at scale `n`
  let U : ℕ → Set Ω := fun n => ⋃ l ∈ S n, {ω | ENNReal.ofReal (((1 / 2 : ℝ) ^ (n + 1)) ^ e) ≤ gmc β (h ω) (closedBall l ((1 / 2) ^ (n + 1)))}
  set A := cGrid d R * 2 ^ d * (K * 2 ^ eE d β 0 k) with hA
  have hcG : 0 ≤ cGrid d R := by
    unfold cGrid
    positivity
  have hA0 : 0 ≤ A := by positivity
  have hbound : ∀ n, P (U n) ≤ ENNReal.ofReal ((A * (((1 : ℝ) / 2) ^ ξ) ^ 1) * (((1 : ℝ) / 2) ^ ξ) ^ n) := by
    intro n
    set ϱ : ℝ := (1 / 2) ^ (n + 1) with hϱ
    have hϱpos : 0 < ϱ := by positivity
    have hϱ2 : 2 * ϱ ≤ 1 := by
      have e1 : 2 * ϱ = (1 / 2) ^ n := by
        rw [hϱ, pow_succ]
        ring
      rw [e1]
      exact pow_le_one₀ (by norm_num) (by norm_num)
    have hpt : ∀ l ∈ S n, P {ω | ENNReal.ofReal (ϱ ^ e) ≤ gmc β (h ω) (closedBall l ϱ)} ≤
        ENNReal.ofReal (K * (2 * ϱ) ^ eE d β 0 k) / ENNReal.ofReal (ϱ ^ e) ^ k := by
      intro l hl
      have hlR := hSn n l hl
      have hsub : closedBall l (2 * ϱ) ⊆ closedBall 0 R' := by
        intro y hy
        rw [mem_closedBall, dist_eq_norm] at hy
        rw [mem_closedBall_zero_iff]
        have h1 := norm_le_norm_add_norm_sub' y l
        have h2 : ((1 : ℝ) / 2) ^ (n + 2) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
        rw [hR']
        linarith
      have hmom := hh.lintegral_gmc_closedBall_pow_le hd hβ2 (r := ϱ) (z := l) hϱpos hϱ2 hsub hkβ
      have hmeas : Measurable fun ω => gmc β (h ω) (closedBall l ϱ) ^ k :=
        ((Measure.measurable_coe measurableSet_closedBall).comp ((measurable_gmc β).comp hh.measurable)).pow_const k
      have hε : ENNReal.ofReal (ϱ ^ e) ^ k ≠ 0 := by
        refine pow_ne_zero _ ?_
        simp only [ne_eq, ENNReal.ofReal_eq_zero, not_le]
        positivity
      have hε' : ENNReal.ofReal (ϱ ^ e) ^ k ≠ ⊤ := ENNReal.pow_ne_top ENNReal.ofReal_ne_top
      have hsub2 : {ω | ENNReal.ofReal (ϱ ^ e) ≤ gmc β (h ω) (closedBall l ϱ)} ⊆
          {ω | ENNReal.ofReal (ϱ ^ e) ^ k ≤ gmc β (h ω) (closedBall l ϱ) ^ k} := fun ω hω => by
        have hω' : ENNReal.ofReal (ϱ ^ e) ≤ gmc β (h ω) (closedBall l ϱ) := hω
        exact pow_le_pow_left₀ bot_le hω' k
      refine (measure_mono hsub2).trans ((meas_ge_le_lintegral_div hmeas.aemeasurable hε hε').trans ?_)
      exact ENNReal.div_le_div_right hmom _
    -- the arithmetic of one term
    have hterm : ENNReal.ofReal (K * (2 * ϱ) ^ eE d β 0 k) / ENNReal.ofReal (ϱ ^ e) ^ k =
        ENNReal.ofReal ((K * 2 ^ eE d β 0 k) * ϱ ^ (eE d β 0 k - e * k)) := by
      rw [← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_div_of_pos (by positivity)]
      congr 1
      exact term_arith k hϱpos
    have hexp : eE d β 0 k - e * k = ξ + d := by
      rw [hk, eE_two_mul, he, hξ]
      push_cast
      ring
    have hcard : ((S n).card : ℝ) ≤ cGrid d R * 2 ^ d * (ϱ⁻¹) ^ d := by
      refine (hScard n).trans (le_of_eq ?_)
      have e2 : ((1 / 2 : ℝ) ^ (n + 2))⁻¹ = 2 * ϱ⁻¹ := by
        rw [hϱ, pow_succ _ (n + 1)]
        field_simp
      rw [e2, mul_pow]
      ring
    have hUle : P (U n) ≤ ∑ l ∈ S n, P {ω | ENNReal.ofReal (ϱ ^ e) ≤ gmc β (h ω) (closedBall l ϱ)} :=
      measure_biUnion_finset_le _ _
    refine hUle.trans ((Finset.sum_le_sum hpt).trans ?_)
    rw [Finset.sum_const, nsmul_eq_mul, hterm, hexp]
    have hcE : ((S n).card : ℝ≥0∞) = ENNReal.ofReal ((S n).card : ℝ) := (ENNReal.ofReal_natCast _).symm
    rw [hcE, ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have hpow : ϱ ^ (ξ + (d : ℝ)) = ϱ ^ ξ * ϱ ^ d := by
      rw [Real.rpow_add hϱpos, Real.rpow_natCast]
    rw [hpow]
    have hϱd : (ϱ⁻¹) ^ d * ϱ ^ d = 1 := by
      rw [← mul_pow, inv_mul_cancel₀ hϱpos.ne', one_pow]
    have hK2 : 0 ≤ K * 2 ^ eE d β 0 k := by positivity
    calc ((S n).card : ℝ) * (K * 2 ^ eE d β 0 k * (ϱ ^ ξ * ϱ ^ d))
        ≤ (cGrid d R * 2 ^ d * (ϱ⁻¹) ^ d) * (K * 2 ^ eE d β 0 k * (ϱ ^ ξ * ϱ ^ d)) :=
          mul_le_mul_of_nonneg_right hcard (by positivity)
      _ = A * ϱ ^ ξ := by
          rw [hA]
          calc _ = cGrid d R * 2 ^ d * (K * 2 ^ eE d β 0 k) * ϱ ^ ξ * ((ϱ⁻¹) ^ d * ϱ ^ d) := by ring
            _ = _ := by rw [hϱd, mul_one]
      _ = _ := by
          rw [hϱ, rpow_half_pow, pow_succ]
          ring
  have hsum : ∑' n, P (U n) ≠ ⊤ :=
    ne_top_of_le_ne_top (tsum_ofReal_geom_ne_top (by positivity) hξpos) (ENNReal.tsum_le_tsum hbound)
  filter_upwards [ae_eventually_notMem hsum] with ω hω
  filter_upwards [hω] with n hn l hl
  by_contra hcon
  refine hn (mem_iUnion₂.2 ⟨l, hl, ?_⟩)
  exact (not_le.1 hcon).le

/-- **The lower tail at dyadic scales** (Lemma 3.B, Step 1). -/
theorem IsNormalizedLGF.ae_eventually_lower (hd : 3 ≤ d) (hh : IsNormalizedLGF h P) {β : ℝ} (hβ : β ^ 2 < 1 / 2) {R : ℝ} (hR : 0 ≤ R)
    {S : ℕ → Finset (Rd d)} (hScard : ∀ n, ((S n).card : ℝ) ≤ cGrid d R * (((1 / 2 : ℝ) ^ (n + 6))⁻¹) ^ d)
    (hSn : ∀ n, ∀ l ∈ S n, ‖l‖ ≤ R + 1) :
    ∀ᵐ ω ∂P, ∀ᶠ n in atTop, ∀ l ∈ S n,
      ENNReal.ofReal (((1 / 2 : ℝ) ^ (n + 5)) ^ (2 * d + 1)) ≤ gmc β (h ω) (closedBall l ((1 / 2) ^ (n + 5))) := by
  have hdR : (3 : ℝ) ≤ d := by exact_mod_cast hd
  have := hh.1.gaussian.isProbabilityMeasure
  obtain ⟨C₂, hC₂0, hC₂⟩ := IsNormalizedLGF.exists_lintegral_gmc_closedBall_inv_le hd hh (β := β) (by linarith) (R + 1)
  have hβ0 : 0 ≤ β ^ 2 := sq_nonneg β
  set ζ := 1 - 3 * β ^ 2 / 2 with hζ
  have hζpos : 0 < ζ := by linarith
  have hcG : 0 ≤ cGrid d R := by
    unfold cGrid
    positivity
  set A := cGrid d R * 2 ^ d * C₂ with hA
  have hA0 : 0 ≤ A := by positivity
  let L : ℕ → Set Ω := fun n => ⋃ l ∈ S n, {ω | gmc β (h ω) (closedBall l ((1 / 2) ^ (n + 5))) < ENNReal.ofReal (((1 / 2 : ℝ) ^ (n + 5)) ^ (2 * d + 1))}
  have hbound : ∀ n, P (L n) ≤ ENNReal.ofReal ((A * (((1 : ℝ) / 2) ^ ζ) ^ 5) * (((1 : ℝ) / 2) ^ ζ) ^ n) := by
    intro n
    set τ : ℝ := (1 / 2) ^ (n + 5) with hτ
    have hτpos : 0 < τ := by positivity
    have hτ1 : τ ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    set a := ENNReal.ofReal (τ ^ (2 * d + 1)) with ha
    have ha0 : a ≠ 0 := by
      simp only [ha, ne_eq, ENNReal.ofReal_eq_zero, not_le]
      positivity
    have hat : a ≠ ⊤ := ENNReal.ofReal_ne_top
    have hainv0 : a⁻¹ ≠ 0 := ENNReal.inv_ne_zero.2 hat
    have hainvt : a⁻¹ ≠ ⊤ := ENNReal.inv_ne_top.2 ha0
    have hpt : ∀ l ∈ S n, P {ω | gmc β (h ω) (closedBall l τ) < a} ≤ a * ENNReal.ofReal (C₂ * τ ^ (-((d : ℝ) + 3 * β ^ 2 / 2))) := by
      intro l hl
      have hmom := hC₂ l (hSn n l hl) τ hτpos hτ1
      have hmeas : Measurable fun ω => (gmc β (h ω) (closedBall l τ))⁻¹ :=
        ((Measure.measurable_coe measurableSet_closedBall).comp ((measurable_gmc β).comp hh.1.measurable)).inv
      have hsub : {ω | gmc β (h ω) (closedBall l τ) < a} ⊆ {ω | a⁻¹ ≤ (gmc β (h ω) (closedBall l τ))⁻¹} := fun ω hω => by
        have hω' : gmc β (h ω) (closedBall l τ) < a := hω
        exact ENNReal.inv_le_inv.2 hω'.le
      refine (measure_mono hsub).trans ((meas_ge_le_lintegral_div hmeas.aemeasurable hainv0 hainvt).trans ?_)
      rw [div_eq_mul_inv, inv_inv, mul_comm]
      exact mul_le_mul_right hmom _
    have hcard : ((S n).card : ℝ) ≤ cGrid d R * 2 ^ d * (τ⁻¹) ^ d := by
      refine (hScard n).trans (le_of_eq ?_)
      have e2 : ((1 / 2 : ℝ) ^ (n + 6))⁻¹ = 2 * τ⁻¹ := by
        rw [hτ, pow_succ _ (n + 5)]
        field_simp
      rw [e2, mul_pow]
      ring
    have hUle : P (L n) ≤ ∑ l ∈ S n, P {ω | gmc β (h ω) (closedBall l τ) < a} := measure_biUnion_finset_le _ _
    refine hUle.trans ((Finset.sum_le_sum hpt).trans ?_)
    rw [Finset.sum_const, nsmul_eq_mul, ha, ← ENNReal.ofReal_mul (by positivity)]
    have hcE : ((S n).card : ℝ≥0∞) = ENNReal.ofReal ((S n).card : ℝ) := (ENNReal.ofReal_natCast _).symm
    rw [hcE, ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have hexp : (τ⁻¹) ^ d * (τ ^ (2 * d + 1) * τ ^ (-((d : ℝ) + 3 * β ^ 2 / 2))) = τ ^ ζ := by
      have e1 : (τ⁻¹) ^ d = τ ^ (-(d : ℝ)) := by
        rw [Real.rpow_neg hτpos.le, Real.rpow_natCast, inv_pow]
      have e3 : τ ^ (2 * d + 1) = τ ^ ((2 * (d : ℝ) + 1)) := by
        rw [← Real.rpow_natCast]
        push_cast
        rfl
      rw [e1, e3, ← Real.rpow_add hτpos, ← Real.rpow_add hτpos, hζ]
      congr 1
      ring
    calc ((S n).card : ℝ) * (τ ^ (2 * d + 1) * (C₂ * τ ^ (-((d : ℝ) + 3 * β ^ 2 / 2))))
        ≤ (cGrid d R * 2 ^ d * (τ⁻¹) ^ d) * (τ ^ (2 * d + 1) * (C₂ * τ ^ (-((d : ℝ) + 3 * β ^ 2 / 2)))) :=
          mul_le_mul_of_nonneg_right hcard (by positivity)
      _ = A * ((τ⁻¹) ^ d * (τ ^ (2 * d + 1) * τ ^ (-((d : ℝ) + 3 * β ^ 2 / 2)))) := by
          rw [hA]
          ring
      _ = A * τ ^ ζ := by rw [hexp]
      _ = _ := by
          rw [hτ, rpow_half_pow, add_comm n 5, pow_add]
          ring
  have hsum : ∑' n, P (L n) ≠ ⊤ :=
    ne_top_of_le_ne_top (tsum_ofReal_geom_ne_top (by positivity) hζpos) (ENNReal.tsum_le_tsum hbound)
  filter_upwards [ae_eventually_notMem hsum] with ω hω
  filter_upwards [hω] with n hn l hl
  by_contra hcon
  exact hn (mem_iUnion₂.2 ⟨l, hl, not_le.1 hcon⟩)

/-- `β² (2d - 1) < 1/4` gives the smallness that the moments use. -/
theorem beta_sq_lt_of (hd : 3 ≤ d) {β : ℝ} (hβ : β ^ 2 * (2 * (d : ℝ) - 1) < 1 / 4) : β ^ 2 < 1 / 20 := by
  have hdR : (3 : ℝ) ≤ d := by exact_mod_cast hd
  have h0 := sq_nonneg β
  nlinarith

/-- **Lemma 3.B for `H`.** Almost surely, on every ball: `c r^{2d+1} ≤ μ_{H,β}(B(z,r)) ≤ C r^{d - 5/8}`. -/
theorem IsNormalizedLGF.ae_isBallBound (hd : 3 ≤ d) (hh : IsNormalizedLGF h P) {β : ℝ} (hβ : β ^ 2 * (2 * (d : ℝ) - 1) < 1 / 4) :
    ∀ᵐ ω ∂P, ∀ R : ℕ, IsBallBound (gmc β (h ω)) ((d : ℝ) - 5 / 8) (2 * d + 1) R := by
  have hd2 : 2 ≤ d := by omega
  have hdR : (3 : ℝ) ≤ d := by exact_mod_cast hd
  have hC := IsNormalizedLGF.isCovField hd2 hh
  rw [ae_all_iff]
  intro R
  have hR0 : (0 : ℝ) ≤ R := Nat.cast_nonneg R
  have hgrid : ∀ m : ℕ, ∃ S : Finset (Rd d), (S.card : ℝ) ≤ cGrid d R * (((1 / 2 : ℝ) ^ m)⁻¹) ^ d ∧
      (∀ l ∈ S, ‖l‖ ≤ (R : ℝ) + (1 / 2) ^ m) ∧ ∀ z : Rd d, ‖z‖ ≤ (R : ℝ) → ∃ l ∈ S, ‖z - l‖ ≤ (1 / 2) ^ m := fun m =>
    exists_grid d (by positivity) (pow_le_one₀ (by norm_num) (by norm_num)) hR0
  choose G hG1 hG2 hG3 using hgrid
  have hβ1 := beta_sq_lt_of hd hβ
  have hup := hC.ae_eventually_upper hd hβ hR0 (S := fun n => G (n + 2)) (fun n => hG1 (n + 2)) (fun n => hG2 (n + 2))
  have hlow := IsNormalizedLGF.ae_eventually_lower hd hh (β := β) (by linarith) hR0 (S := fun n => G (n + 6)) (fun n => hG1 (n + 6))
    (fun n l hl => (hG2 (n + 6) l hl).trans (by
      have : ((1 : ℝ) / 2) ^ (n + 6) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
      linarith))
  filter_upwards [hup, hlow] with ω h1 h2
  obtain ⟨n₁, hn₁⟩ := eventually_atTop.1 h1
  obtain ⟨n₂, hn₂⟩ := eventually_atTop.1 h2
  have := isLocallyFiniteMeasure_gmc β (h ω)
  refine isBallBound_of_dyadic (e := (d : ℝ) - 5 / 8) (by linarith) (R := R) (S := fun n => G (n + 2)) (S' := fun n => G (n + 6))
    (fun n z hz => hG3 (n + 2) z hz) (fun n z hz => hG3 (n + 6) z hz) (n₀ := max n₁ n₂) (fun n hn l hl => ?_)
    (fun n hn l hl => ?_)
  · exact hn₁ n ((le_max_left _ _).trans hn) l hl
  · exact hn₂ n ((le_max_right _ _).trans hn) l hl

end GMCTilings
