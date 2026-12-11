import MinkowskiContent.Moments.Hull

/-!
# Summing moments over scales with an explicit constant (packet MA-4)

`lintegral_tsum_rpow_le`: if `E aₙ^s ≤ A κ^n` for all `n` (`s > 0`, `0 ≤ κ < 1`, `aₙ ≥ 0` a.e.-measurable), then
`E (Σₙ aₙ)^s ≤ A · seriesConst s κ`, where `seriesConst s κ` depends only on `(s, κ)` (geometric weights
`θ = κ'^{1/(2s)}`, `κ' = max κ (1/2)`, through MA-3's `tsum_rpow_le_geom` and `geom_weight_identity`). No Minkowski
inequality is used, so every `s > 0` is allowed.

Also two elementary facts used for (5.3): `min 1 y ≤ y^c` for `y ≥ 0`, `c ∈ [0, 1]`, and `x^p ≤ N^{p-1} x` for
`0 ≤ x ≤ N`, `p ≥ 1` (in `ℝ≥0∞`).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace MinkowskiContent.Boundary

open MinkowskiContent.Moments (tsum_rpow_le_geom geom_weight_identity)

/-- `κ' = max κ (1/2)`, the ratio actually used. -/
def ratioUp (κ : ℝ) : ℝ := max κ (1 / 2)

theorem ratioUp_pos (κ : ℝ) : 0 < ratioUp κ := lt_max_of_lt_right (by norm_num)

theorem ratioUp_lt_one {κ : ℝ} (hκ1 : κ < 1) : ratioUp κ < 1 := max_lt hκ1 (by norm_num)

theorem le_ratioUp (κ : ℝ) : κ ≤ ratioUp κ := le_max_left _ _

/-- The constant of `lintegral_tsum_rpow_le`. -/
def seriesConst (s κ : ℝ) : ℝ :=
  ((1 - ratioUp κ ^ (1 / (2 * s)))⁻¹) ^ s * (1 - ratioUp κ ^ (1 / 2 : ℝ))⁻¹

theorem seriesConst_nonneg {s κ : ℝ} (hs : 0 < s) (hκ1 : κ < 1) : 0 ≤ seriesConst s κ := by
  have hk0 := ratioUp_pos κ
  have hk1 := ratioUp_lt_one hκ1
  unfold seriesConst
  refine mul_nonneg (Real.rpow_nonneg (inv_nonneg.2 (sub_nonneg.2 ?_)) _) (inv_nonneg.2 (sub_nonneg.2 ?_))
  · exact (Real.rpow_lt_one hk0.le hk1 (by positivity)).le
  · exact (Real.rpow_lt_one hk0.le hk1 (by norm_num)).le

/-- **Summing moments over scales**: if `E aₙ^s ≤ A κ^n` (`s > 0`, `0 ≤ κ < 1`), then
`E (Σₙ aₙ)^s ≤ A · seriesConst s κ`. -/
theorem lintegral_tsum_rpow_le {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) {a : ℕ → Ω → ℝ≥0∞}
    (ha : ∀ n, AEMeasurable (a n) P) {s κ A : ℝ} (hs : 0 < s) (hκ0 : 0 ≤ κ) (hκ1 : κ < 1) (hA : 0 ≤ A)
    (hb : ∀ n, ∫⁻ ω, a n ω ^ s ∂P ≤ ENNReal.ofReal (A * κ ^ n)) :
    ∫⁻ ω, (∑' n, a n ω) ^ s ∂P ≤ ENNReal.ofReal (A * seriesConst s κ) := by
  set κ' := ratioUp κ with hκ'
  have hk0 : 0 < κ' := ratioUp_pos κ
  have hk1 : κ' < 1 := ratioUp_lt_one hκ1
  set θ : ℝ := κ' ^ (1 / (2 * s)) with hθdef
  have hθ0 : 0 < θ := Real.rpow_pos_of_pos hk0 _
  have hθ1 : θ < 1 := Real.rpow_lt_one hk0.le hk1 (by positivity)
  have hσ0 : 0 < κ' ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos hk0 _
  have hσ1 : κ' ^ (1 / 2 : ℝ) < 1 := Real.rpow_lt_one hk0.le hk1 (by norm_num)
  have hpt : ∀ ω, (∑' n, a n ω) ^ s ≤
      ENNReal.ofReal ((1 - θ)⁻¹) ^ s * ∑' n, (ENNReal.ofReal (θ⁻¹ ^ n) * a n ω) ^ s :=
    fun ω => tsum_rpow_le_geom _ hs hθ0 hθ1
  have hmeas : ∀ n, AEMeasurable (fun ω => (ENNReal.ofReal (θ⁻¹ ^ n) * a n ω) ^ s) P := fun n =>
    ((ha n).const_mul _).pow_const s
  have hterm : ∀ n, ∫⁻ ω, (ENNReal.ofReal (θ⁻¹ ^ n) * a n ω) ^ s ∂P ≤
      ENNReal.ofReal (A * (κ' ^ (1 / 2 : ℝ)) ^ n) := by
    intro n
    have e : ∀ ω, (ENNReal.ofReal (θ⁻¹ ^ n) * a n ω) ^ s = ENNReal.ofReal ((θ⁻¹ ^ n) ^ s) * a n ω ^ s :=
      fun ω => by
        rw [ENNReal.mul_rpow_of_nonneg _ _ hs.le, ENNReal.ofReal_rpow_of_nonneg (by positivity) hs.le]
    simp_rw [e]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    have hkn : A * κ ^ n ≤ A * κ' ^ n :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hκ0 (le_ratioUp κ) n) hA
    calc ENNReal.ofReal ((θ⁻¹ ^ n) ^ s) * ∫⁻ ω, a n ω ^ s ∂P
        ≤ ENNReal.ofReal ((θ⁻¹ ^ n) ^ s) * ENNReal.ofReal (A * κ' ^ n * 1) := by
          gcongr
          rw [mul_one]
          exact (hb n).trans (ENNReal.ofReal_le_ofReal hkn)
      _ = ENNReal.ofReal (A * (κ' ^ (1 / 2 : ℝ)) ^ n) := by
          rw [← ENNReal.ofReal_mul (by positivity), hθdef, geom_weight_identity hk0 hs n, mul_one]
  have hsum : ∑' n : ℕ, ENNReal.ofReal (A * (κ' ^ (1 / 2 : ℝ)) ^ n) =
      ENNReal.ofReal (A * (1 - κ' ^ (1 / 2 : ℝ))⁻¹) := by
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => by positivity)
      ((summable_geometric_of_lt_one hσ0.le hσ1).mul_left _), tsum_mul_left,
      tsum_geometric_of_lt_one hσ0.le hσ1]
  calc ∫⁻ ω, (∑' n, a n ω) ^ s ∂P
      ≤ ∫⁻ ω, ENNReal.ofReal ((1 - θ)⁻¹) ^ s * ∑' n, (ENNReal.ofReal (θ⁻¹ ^ n) * a n ω) ^ s ∂P :=
        lintegral_mono hpt
    _ = ENNReal.ofReal ((1 - θ)⁻¹) ^ s * ∑' n, ∫⁻ ω, (ENNReal.ofReal (θ⁻¹ ^ n) * a n ω) ^ s ∂P := by
        rw [lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg hs.le ENNReal.ofReal_ne_top),
          lintegral_tsum hmeas]
    _ ≤ ENNReal.ofReal ((1 - θ)⁻¹) ^ s * ∑' n : ℕ, ENNReal.ofReal (A * (κ' ^ (1 / 2 : ℝ)) ^ n) := by
        gcongr with n
        exact hterm n
    _ = ENNReal.ofReal (A * seriesConst s κ) := by
        have hθ1' : 0 ≤ (1 - θ)⁻¹ := inv_nonneg.2 (sub_nonneg.2 hθ1.le)
        rw [hsum, ENNReal.ofReal_rpow_of_nonneg hθ1' hs.le, ← ENNReal.ofReal_mul (by positivity)]
        congr 1
        unfold seriesConst
        rw [← hκ', ← hθdef]
        ring

/-- `min 1 y ≤ y^c` for `y ≥ 0` and `0 ≤ c ≤ 1`. -/
theorem min_one_le_rpow {y c : ℝ} (hy : 0 ≤ y) (hc0 : 0 ≤ c) (hc1 : c ≤ 1) : min 1 y ≤ y ^ c := by
  rcases le_total y 1 with h | h
  · rw [min_eq_right h]
    calc y = y ^ (1 : ℝ) := (Real.rpow_one y).symm
      _ ≤ y ^ c := Real.rpow_le_rpow_of_exponent_ge' hy h hc0 hc1
  · rw [min_eq_left h]
    exact Real.one_le_rpow h hc0

/-- `x^p ≤ N^{p−1} x` for `x ≤ N` and `p ≥ 1` in `ℝ≥0∞`. -/
theorem rpow_le_mul_of_le {x N : ℝ≥0∞} (hxN : x ≤ N) {p : ℝ} (hp : 1 ≤ p) : x ^ p ≤ N ^ (p - 1) * x := by
  rcases eq_or_ne x 0 with rfl | hx0
  · rw [ENNReal.zero_rpow_of_pos (by linarith), mul_zero]
  rcases eq_or_ne x ⊤ with rfl | hxt
  · rw [top_le_iff.1 hxN]
    rcases eq_or_lt_of_le hp with h | h
    · rw [← h, sub_self, ENNReal.rpow_zero, one_mul, ENNReal.rpow_one]
    · rw [ENNReal.top_rpow_of_pos (by linarith), ENNReal.top_rpow_of_pos (by linarith), ENNReal.top_mul_top]
  calc x ^ p = x ^ (p - 1) * x := by
        conv_lhs => rw [show p = (p - 1) + 1 by ring]
        rw [ENNReal.rpow_add _ _ hx0 hxt, ENNReal.rpow_one]
    _ ≤ N ^ (p - 1) * x := by gcongr

end MinkowskiContent.Boundary
