import ParameterizedWalk.Brownian.DecayIntegrals
import Mathlib

/-!
# Riesz-kernel estimates for measures with a global power ball bound (blueprint L2A, Lemma L2A.6(b), (c))

For a measure `σ` with `σ(B(z,r)) ≤ A r^s` for all `z`, `r > 0` (ParameterizedWalk's `GlobalDecay σ A s`) and the Riesz kernel
`rz e x z = |x − z|^{−e}`:

* `lintegral_compl_ball_rz_le`: `∫_{|x−z| ≥ ρ} |x−z|^{−c} σ(dz) ≤ C ρ^{s−c}` for `c > s` (outer shells);
* `lintegral_rz_le`: `∫ |x−z|^{−c} σ(dz) ≤ C` for `0 ≤ c < s`, `σ` finite;
* `lintegral_rz_mul_rz_le_of_gt`, `lintegral_rz_mul_rz_le_of_lt`: the convolution
  `∫ |x−z|^{−b} |z−y|^{−c} σ(dz)` is `≤ C |x−y|^{s−b−c}` if `b + c > s`, and bounded if `b + c < s` (`0 ≤ b, c < s`).
  This replaces the blueprint's logarithmic shell bound by the dichotomy `b + c ≠ s` (the exponents are chosen generic).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory Set Filter Topology Metric
open scoped ENNReal NNReal

namespace LBMHigherDim.Spectral

open BouRabeeGwynne ParameterizedWalk

variable {d : ℕ}

/-- The Riesz kernel `|x − z|^{−e}` (junk `0` at `x = z` for `e ≠ 0`). -/
noncomputable def rz (e : ℝ) (x z : Euc d) : ℝ≥0∞ := ENNReal.ofReal (‖x - z‖ ^ (-e))

theorem measurable_rz (e : ℝ) : Measurable fun q : Euc d × Euc d => rz e q.1 q.2 := by
  have h1 : Measurable fun q : Euc d × Euc d => ‖q.1 - q.2‖ := (continuous_fst.sub continuous_snd).norm.measurable
  have h2 : Measurable fun q : Euc d × Euc d => ‖q.1 - q.2‖ ^ (-e) := h1.pow_const _
  exact h2.ennreal_ofReal

theorem measurable_rz_right (e : ℝ) (x : Euc d) : Measurable (rz e x) := by
  have h1 : Measurable fun z : Euc d => ‖x - z‖ := (continuous_const.sub continuous_id).norm.measurable
  have h2 : Measurable fun z : Euc d => ‖x - z‖ ^ (-e) := h1.pow_const _
  exact h2.ennreal_ofReal

theorem rz_comm (e : ℝ) (x z : Euc d) : rz e x z = rz e z x := by
  rw [rz, rz, norm_sub_rev]

/-- Monotonicity in the distance (`e ≥ 0`). -/
theorem rz_le_of_le {e : ℝ} (he : 0 ≤ e) {x z x' z' : Euc d} (h0 : 0 < ‖x' - z'‖) (h : ‖x' - z'‖ ≤ ‖x - z‖) :
    rz e x z ≤ rz e x' z' :=
  ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow_of_nonpos h0 h (by linarith))

/-- `|x−z|^{−e} ≤ ρ^{−e}` when `|x−z| ≥ ρ > 0`, `e ≥ 0`. -/
theorem rz_le_rpow {e : ℝ} (he : 0 ≤ e) {x z : Euc d} {ρ : ℝ} (hρ : 0 < ρ) (h : ρ ≤ ‖x - z‖) :
    rz e x z ≤ ENNReal.ofReal (ρ ^ (-e)) :=
  ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow_of_nonpos hρ h (by linarith))

theorem rz_mul_rz {b c : ℝ} {x z : Euc d} (hxz : x ≠ z) : rz b x z * rz c x z = rz (b + c) x z := by
  have hp : 0 < ‖x - z‖ := norm_pos_iff.2 (sub_ne_zero.2 hxz)
  rw [rz, rz, rz, ← ENNReal.ofReal_mul (by positivity), ← Real.rpow_add hp, neg_add]

section Decay

variable {σ : Measure (Euc d)} {A s : ℝ}

/-- **Outer shells**: `∫_{|x−z| ≥ ρ} |x−z|^{−c} σ(dz) ≤ 2^s A ρ^{s−c}/(1 − 2^{s−c})` for `c > s`. -/
theorem lintegral_compl_ball_rz_le (h : GlobalDecay σ A s) (hA : 0 ≤ A) (hs : 0 < s) {c : ℝ} (hc : s < c)
    {ρ : ℝ} (hρ : 0 < ρ) (x : Euc d) :
    ∫⁻ z in (ball x ρ)ᶜ, rz c x z ∂σ ≤ ENNReal.ofReal (2 ^ s * A * ρ ^ (s - c) / (1 - (2 : ℝ) ^ (s - c))) := by
  set q : ℝ := (2 : ℝ) ^ (s - c) with hq
  have hq0 : 0 ≤ q := by positivity
  have hq1 : q < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  set K : ℝ := 2 ^ s * A * ρ ^ (s - c) with hK
  have hK0 : 0 ≤ K := by positivity
  set cn : ℕ → ℝ≥0∞ := fun n => ENNReal.ofReal ((2 ^ n * ρ) ^ (-c)) with hcn
  set S : ℕ → Set (Euc d) := fun n => ball x (2 ^ (n + 1) * ρ) with hS
  have hcover : ∀ᵐ z ∂σ.restrict (ball x ρ)ᶜ, ∃ n, z ∈ S n ∧ rz c x z ≤ cn n := by
    filter_upwards [ae_restrict_mem measurableSet_ball.compl] with z hz
    rw [mem_compl_iff, mem_ball, not_lt, dist_comm, dist_eq_norm] at hz
    have h1 : 1 ≤ ‖x - z‖ / ρ := by rw [le_div_iff₀ hρ]; linarith
    obtain ⟨n, hn1, hn2⟩ := exists_nat_pow_near h1 (by norm_num : (1 : ℝ) < 2)
    refine ⟨n, ?_, ?_⟩
    · rw [mem_ball, dist_comm, dist_eq_norm]
      rw [div_lt_iff₀ hρ] at hn2
      exact hn2
    · rw [le_div_iff₀ hρ] at hn1
      exact rz_le_rpow (by linarith) (by positivity) hn1
  calc ∫⁻ z in (ball x ρ)ᶜ, rz c x z ∂σ ≤ ∑' n, cn n * (σ.restrict (ball x ρ)ᶜ) (S n) :=
        GlobalDecay.lintegral_le_tsum_of_cover (fun n => measurableSet_ball) hcover
    _ ≤ ∑' n : ℕ, ENNReal.ofReal (K * q ^ n) := by
        refine ENNReal.tsum_le_tsum fun n => ?_
        have hr : 0 < 2 ^ (n + 1) * ρ := by positivity
        calc cn n * (σ.restrict (ball x ρ)ᶜ) (S n) ≤ cn n * σ (S n) := by
              gcongr; exact Measure.restrict_le_self
          _ ≤ cn n * ENNReal.ofReal (A * (2 ^ (n + 1) * ρ) ^ s) := by gcongr; exact h x _ hr
          _ = ENNReal.ofReal (K * q ^ n) := by
              rw [hcn]
              simp only
              rw [← ENNReal.ofReal_mul (by positivity)]
              congr 1
              have h2 : (0 : ℝ) < 2 ^ n := by positivity
              rw [Real.mul_rpow h2.le hρ.le, Real.mul_rpow (by positivity) hρ.le, pow_succ,
                Real.mul_rpow h2.le (by norm_num), hK, hq, ← Real.rpow_natCast (2 ^ (s - c)) n,
                ← Real.rpow_mul (by norm_num), ← Real.rpow_natCast 2 n, ← Real.rpow_mul (by norm_num),
                ← Real.rpow_mul (by norm_num)]
              have e1 : (2 : ℝ) ^ ((n : ℝ) * -c) * (2 : ℝ) ^ ((n : ℝ) * s) = 2 ^ ((s - c) * n) := by
                rw [← Real.rpow_add (by norm_num)]; ring_nf
              have e2 : ρ ^ (-c) * ρ ^ s = ρ ^ (s - c) := by
                rw [← Real.rpow_add hρ]; ring_nf
              calc (2 : ℝ) ^ ((n : ℝ) * -c) * ρ ^ (-c) * (A * ((2 : ℝ) ^ ((n : ℝ) * s) * 2 ^ s * ρ ^ s))
                  = 2 ^ s * A * (ρ ^ (-c) * ρ ^ s) * ((2 : ℝ) ^ ((n : ℝ) * -c) * (2 : ℝ) ^ ((n : ℝ) * s)) := by ring
                _ = _ := by rw [e1, e2]
    _ = ENNReal.ofReal (K / (1 - q)) := GlobalDecay.tsum_ofReal_geometric hK0 hq0 hq1

/-- Inner bound (ParameterizedWalk's `GlobalDecay.lintegral_ball_rpow_le`), existential form. -/
theorem exists_lintegral_ball_rz_le (h : GlobalDecay σ A s) (hA : 0 ≤ A) (hs : 0 < s) {c : ℝ} (hc0 : 0 ≤ c)
    (hc : c < s) : ∃ C : ℝ, 0 ≤ C ∧ ∀ (x : Euc d) (ρ : ℝ), 0 < ρ →
      ∫⁻ z in ball x ρ, rz c x z ∂σ ≤ ENNReal.ofReal (C * ρ ^ (s - c)) := by
  have hq : (1 / 2 : ℝ) ^ (s - c) < 1 := Real.rpow_lt_one (by norm_num) (by norm_num) (by linarith)
  refine ⟨2 ^ (c + s) * A / (1 - (1 / 2 : ℝ) ^ (s - c)), div_nonneg (by positivity) (by linarith), fun x ρ hρ => ?_⟩
  refine (GlobalDecay.lintegral_ball_rpow_le h hA hs hc0 hc hρ x).trans (le_of_eq ?_)
  congr 1
  ring

theorem exists_lintegral_compl_ball_rz_le (h : GlobalDecay σ A s) (hA : 0 ≤ A) (hs : 0 < s) {c : ℝ} (hc : s < c) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (x : Euc d) (ρ : ℝ), 0 < ρ →
      ∫⁻ z in (ball x ρ)ᶜ, rz c x z ∂σ ≤ ENNReal.ofReal (C * ρ ^ (s - c)) := by
  have hq : (2 : ℝ) ^ (s - c) < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  refine ⟨2 ^ s * A / (1 - (2 : ℝ) ^ (s - c)), div_nonneg (by positivity) (by linarith), fun x ρ hρ => ?_⟩
  refine (lintegral_compl_ball_rz_le h hA hs hc hρ x).trans (le_of_eq ?_)
  congr 1
  ring

/-- **Total bound**: `∫ |x−z|^{−c} σ(dz) ≤ C` uniformly in `x`, for `0 ≤ c < s` and `σ` finite. -/
theorem exists_lintegral_rz_le (h : GlobalDecay σ A s) (hA : 0 ≤ A) (hs : 0 < s) [IsFiniteMeasure σ] {c : ℝ}
    (hc0 : 0 ≤ c) (hc : c < s) : ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ x : Euc d, ∫⁻ z, rz c x z ∂σ ≤ C := by
  obtain ⟨C, hC0, hC⟩ := exists_lintegral_ball_rz_le h hA hs hc0 hc
  refine ⟨ENNReal.ofReal C + σ univ, ENNReal.add_ne_top.2 ⟨ENNReal.ofReal_ne_top, measure_ne_top _ _⟩,
    fun x => ?_⟩
  rw [← lintegral_add_compl _ (measurableSet_ball (x := x) (ε := 1))]
  gcongr
  · simpa using hC x 1 one_pos
  · calc ∫⁻ z in (ball x 1)ᶜ, rz c x z ∂σ ≤ ∫⁻ _ in (ball x 1)ᶜ, 1 ∂σ := by
          refine setLIntegral_mono measurable_const fun z hz => ?_
          rw [mem_compl_iff, mem_ball, not_lt, dist_comm, dist_eq_norm] at hz
          refine (rz_le_rpow hc0 one_pos hz).trans (by simp)
      _ ≤ σ univ := by rw [setLIntegral_const, one_mul]; exact measure_mono (subset_univ _)

/-- The pointwise split behind the convolution bounds. -/
theorem rz_mul_rz_le_split {b c : ℝ} (hb0 : 0 ≤ b) (hc0 : 0 ≤ c) {x y z : Euc d} (hzx : z ≠ x) (hzy : z ≠ y) :
    rz b x z * rz c z y ≤
      (ENNReal.ofReal ((‖x - y‖ / 2) ^ (-c)) * (ball x (‖x - y‖ / 2)).indicator (rz b x) z +
        (ball x (‖x - y‖ / 2))ᶜ.indicator (rz (b + c) x) z) +
      (ENNReal.ofReal ((‖x - y‖ / 2) ^ (-b)) * (ball y (‖x - y‖ / 2)).indicator (rz c y) z +
        (ball y (‖x - y‖ / 2))ᶜ.indicator (rz (b + c) y) z) := by
  have hxz : 0 < ‖x - z‖ := norm_pos_iff.2 (sub_ne_zero.2 (Ne.symm hzx))
  have hyz : 0 < ‖y - z‖ := norm_pos_iff.2 (sub_ne_zero.2 (Ne.symm hzy))
  have htri : ‖x - y‖ ≤ ‖x - z‖ + ‖y - z‖ := by
    calc ‖x - y‖ = ‖(x - z) - (y - z)‖ := by congr 1; abel
      _ ≤ ‖x - z‖ + ‖y - z‖ := norm_sub_le _ _
  have hzy' : ‖z - y‖ = ‖y - z‖ := norm_sub_rev _ _
  rcases le_or_gt ‖x - z‖ ‖y - z‖ with h1 | h1
  · -- `z` is closer to `x`
    have hρ : ‖x - y‖ / 2 ≤ ‖y - z‖ := by linarith
    refine le_trans ?_ (le_add_right le_rfl)
    by_cases hz : z ∈ ball x (‖x - y‖ / 2)
    · rw [indicator_of_mem hz, indicator_of_notMem (show z ∉ (ball x (‖x - y‖ / 2))ᶜ from not_not.2 hz), add_zero,
        mul_comm]
      have hpos : 0 < ‖x - y‖ / 2 := by
        rw [mem_ball, dist_comm, dist_eq_norm] at hz; linarith
      gcongr
      exact rz_le_rpow hc0 hpos (by rw [hzy']; exact hρ)
    · rw [indicator_of_notMem hz, indicator_of_mem (show z ∈ (ball x (‖x - y‖ / 2))ᶜ from hz), mul_zero, zero_add,
        ← rz_mul_rz (Ne.symm hzx)]
      gcongr
      exact rz_le_of_le hc0 hxz (by rw [hzy']; exact h1)
  · -- `z` is closer to `y`
    have hρ : ‖x - y‖ / 2 ≤ ‖x - z‖ := by linarith
    refine le_trans ?_ (le_add_left le_rfl)
    by_cases hz : z ∈ ball y (‖x - y‖ / 2)
    · rw [indicator_of_mem hz, indicator_of_notMem (show z ∉ (ball y (‖x - y‖ / 2))ᶜ from not_not.2 hz), add_zero,
        rz_comm c z y]
      have hpos : 0 < ‖x - y‖ / 2 := by
        rw [mem_ball, dist_comm, dist_eq_norm] at hz; linarith
      gcongr
      exact rz_le_rpow hb0 hpos hρ
    · rw [indicator_of_notMem hz, indicator_of_mem (show z ∈ (ball y (‖x - y‖ / 2))ᶜ from hz), mul_zero, zero_add,
        ← rz_mul_rz (Ne.symm hzy), rz_comm c z y]
      gcongr
      exact rz_le_of_le hb0 hyz h1.le

theorem rz_mul_rz_le_add {b c : ℝ} (hb0 : 0 ≤ b) (hc0 : 0 ≤ c) {x y z : Euc d} (hzx : z ≠ x) (hzy : z ≠ y) :
    rz b x z * rz c z y ≤ rz (b + c) x z + rz (b + c) y z := by
  have hxz : 0 < ‖x - z‖ := norm_pos_iff.2 (sub_ne_zero.2 (Ne.symm hzx))
  have hyz : 0 < ‖y - z‖ := norm_pos_iff.2 (sub_ne_zero.2 (Ne.symm hzy))
  have hzy' : ‖z - y‖ = ‖y - z‖ := norm_sub_rev _ _
  rcases le_or_gt ‖x - z‖ ‖y - z‖ with h1 | h1
  · refine le_trans ?_ (le_add_right le_rfl)
    rw [← rz_mul_rz (Ne.symm hzx)]
    gcongr
    exact rz_le_of_le hc0 hxz (by rw [hzy']; exact h1)
  · refine le_trans ?_ (le_add_left le_rfl)
    rw [← rz_mul_rz (Ne.symm hzy), rz_comm c z y]
    gcongr
    exact rz_le_of_le hb0 hyz h1.le

theorem ae_ne_ne (h : GlobalDecay σ A s) (hs : 0 < s) (x y : Euc d) : ∀ᵐ z ∂σ, z ≠ x ∧ z ≠ y := by
  filter_upwards [measure_eq_zero_iff_ae_notMem.mp (GlobalDecay.measure_singleton h hs x),
    measure_eq_zero_iff_ae_notMem.mp (GlobalDecay.measure_singleton h hs y)] with z h1 h2
  exact ⟨h1, h2⟩

/-- **Convolution, subcritical sum**: `∫ |x−z|^{−b} |z−y|^{−c} σ(dz) ≤ C` if `b + c < s`. -/
theorem exists_lintegral_rz_mul_rz_le_of_lt (h : GlobalDecay σ A s) (hA : 0 ≤ A) (hs : 0 < s) [IsFiniteMeasure σ]
    {b c : ℝ} (hb0 : 0 ≤ b) (hc0 : 0 ≤ c) (hbc : b + c < s) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ x y : Euc d, ∫⁻ z, rz b x z * rz c z y ∂σ ≤ C := by
  obtain ⟨C, hC, hCb⟩ := exists_lintegral_rz_le h hA hs (add_nonneg hb0 hc0) hbc
  refine ⟨C + C, ENNReal.add_ne_top.2 ⟨hC, hC⟩, fun x y => ?_⟩
  calc ∫⁻ z, rz b x z * rz c z y ∂σ ≤ ∫⁻ z, (rz (b + c) x z + rz (b + c) y z) ∂σ :=
        lintegral_mono_ae ((ae_ne_ne h hs x y).mono fun z hz => rz_mul_rz_le_add hb0 hc0 hz.1 hz.2)
    _ = ∫⁻ z, rz (b + c) x z ∂σ + ∫⁻ z, rz (b + c) y z ∂σ := lintegral_add_left (measurable_rz_right _ _) _
    _ ≤ C + C := add_le_add (hCb x) (hCb y)

/-- **Convolution, supercritical sum**: `∫ |x−z|^{−b} |z−y|^{−c} σ(dz) ≤ C |x−y|^{−(b+c−s)}` if `b + c > s`. -/
theorem exists_lintegral_rz_mul_rz_le_of_gt (h : GlobalDecay σ A s) (hA : 0 ≤ A) (hs : 0 < s) {b c : ℝ}
    (hb0 : 0 ≤ b) (hb : b < s) (hc0 : 0 ≤ c) (hc : c < s) (hbc : s < b + c) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x y : Euc d, x ≠ y →
      ∫⁻ z, rz b x z * rz c z y ∂σ ≤ ENNReal.ofReal C * rz (b + c - s) x y := by
  obtain ⟨Cb, hCb0, hCb⟩ := exists_lintegral_ball_rz_le h hA hs hb0 hb
  obtain ⟨Cc, hCc0, hCc⟩ := exists_lintegral_ball_rz_le h hA hs hc0 hc
  obtain ⟨Cbc, hCbc0, hCbc⟩ := exists_lintegral_compl_ball_rz_le h hA hs hbc
  refine ⟨(Cb + Cc + 2 * Cbc) * 2 ^ (b + c - s), by positivity, fun x y hxy => ?_⟩
  have hr : 0 < ‖x - y‖ := norm_pos_iff.2 (sub_ne_zero.2 hxy)
  set ρ := ‖x - y‖ / 2 with hρdef
  have hρ : 0 < ρ := by positivity
  have m1 : Measurable fun z => ENNReal.ofReal (ρ ^ (-c)) * (ball x ρ).indicator (rz b x) z :=
    ((measurable_rz_right b x).indicator measurableSet_ball).const_mul _
  have m2 : Measurable fun z => (ball x ρ)ᶜ.indicator (rz (b + c) x) z :=
    (measurable_rz_right _ x).indicator measurableSet_ball.compl
  have m3 : Measurable fun z => ENNReal.ofReal (ρ ^ (-b)) * (ball y ρ).indicator (rz c y) z :=
    ((measurable_rz_right c y).indicator measurableSet_ball).const_mul _
  have m4 : Measurable fun z => (ball y ρ)ᶜ.indicator (rz (b + c) y) z :=
    (measurable_rz_right _ y).indicator measurableSet_ball.compl
  have e1 : ρ ^ (-c) * (Cb * ρ ^ (s - b)) = Cb * ρ ^ (s - b - c) := by
    rw [mul_left_comm, ← Real.rpow_add hρ]; ring_nf
  have e3 : ρ ^ (-b) * (Cc * ρ ^ (s - c)) = Cc * ρ ^ (s - b - c) := by
    rw [mul_left_comm, ← Real.rpow_add hρ]; ring_nf
  have e4 : s - (b + c) = s - b - c := by ring
  calc ∫⁻ z, rz b x z * rz c z y ∂σ
      ≤ ∫⁻ z, ((ENNReal.ofReal (ρ ^ (-c)) * (ball x ρ).indicator (rz b x) z + (ball x ρ)ᶜ.indicator (rz (b + c) x) z) +
          (ENNReal.ofReal (ρ ^ (-b)) * (ball y ρ).indicator (rz c y) z +
            (ball y ρ)ᶜ.indicator (rz (b + c) y) z)) ∂σ :=
        lintegral_mono_ae ((ae_ne_ne h hs x y).mono fun z hz => rz_mul_rz_le_split hb0 hc0 hz.1 hz.2)
    _ = (ENNReal.ofReal (ρ ^ (-c)) * ∫⁻ z in ball x ρ, rz b x z ∂σ + ∫⁻ z in (ball x ρ)ᶜ, rz (b + c) x z ∂σ) +
          (ENNReal.ofReal (ρ ^ (-b)) * ∫⁻ z in ball y ρ, rz c y z ∂σ + ∫⁻ z in (ball y ρ)ᶜ, rz (b + c) y z ∂σ) := by
        have m12 : Measurable fun z => ENNReal.ofReal (ρ ^ (-c)) * (ball x ρ).indicator (rz b x) z +
            (ball x ρ)ᶜ.indicator (rz (b + c) x) z := m1.add m2
        rw [lintegral_add_left m12, lintegral_add_left m1, lintegral_add_left m3,
          lintegral_const_mul _ ((measurable_rz_right b x).indicator measurableSet_ball),
          lintegral_const_mul _ ((measurable_rz_right c y).indicator measurableSet_ball),
          lintegral_indicator measurableSet_ball, lintegral_indicator measurableSet_ball.compl,
          lintegral_indicator measurableSet_ball, lintegral_indicator measurableSet_ball.compl]
    _ ≤ (ENNReal.ofReal (ρ ^ (-c)) * ENNReal.ofReal (Cb * ρ ^ (s - b)) + ENNReal.ofReal (Cbc * ρ ^ (s - (b + c)))) +
          (ENNReal.ofReal (ρ ^ (-b)) * ENNReal.ofReal (Cc * ρ ^ (s - c)) +
            ENNReal.ofReal (Cbc * ρ ^ (s - (b + c)))) := by
        gcongr
        · exact hCb x ρ hρ
        · exact hCbc x ρ hρ
        · exact hCc y ρ hρ
        · exact hCbc y ρ hρ
    _ = ENNReal.ofReal ((Cb + Cc + 2 * Cbc) * ρ ^ (s - b - c)) := by
        rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity), e1, e3, e4,
          ← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity),
          ← ENNReal.ofReal_add (by positivity) (by positivity)]
        congr 1; ring
    _ = ENNReal.ofReal ((Cb + Cc + 2 * Cbc) * 2 ^ (b + c - s)) * rz (b + c - s) x y := by
        rw [rz, ← ENNReal.ofReal_mul (by positivity)]
        congr 1
        rw [hρdef, Real.div_rpow hr.le (by norm_num), show s - b - c = -(b + c - s) by ring,
          Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]
        field_simp

end Decay

end LBMHigherDim.Spectral
