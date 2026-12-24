import ThickPoints.StatementDefs
import ThickPoints.StatementCheckField
import Mathlib

/-!
# Step H12, the deterministic part: high bands at nearby points give a thick point

One realization: a distribution `g`, functions `H n` with `|(g ∗ ρ_ε)(x) - H n y| ≤ e n = o(n)` for `ε ∈ [2^{-n-1}, 2^{-n}]`, `|x - y| ≤ C 2^{-n}`.
If along `p = J (i₀ + n)` there are points `y` near `z` with `H p y ≥ β n - B`, and `α J log 2 < β`, then `z ∈ T_α` (`mem_thick_of_bands`).
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Filter Topology Set
open PositiveQMetric

namespace ThickPoints.Mg

variable {d : ℕ}

/-- The dyadic radius `2^{-n}`. -/
def dy (n : ℕ) : Scale := ⟨(2 : ℝ)⁻¹ ^ n, by positivity⟩

/-- `e n = o(n)` gives a linear bound with small slope. -/
theorem linear_bound {e : ℕ → ℝ} (he : Tendsto (fun n => e n / n) atTop (𝓝 0)) {δ : ℝ} (hδ : 0 < δ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ n : ℕ, e n ≤ δ * n + K := by
  obtain ⟨Q, hQ⟩ := eventually_atTop.1 ((he.eventually (Iio_mem_nhds hδ)).and (eventually_ge_atTop 1))
  refine ⟨∑ q ∈ Finset.range Q, |e q|, Finset.sum_nonneg fun _ _ => abs_nonneg _, fun n => ?_⟩
  have h0 : 0 ≤ ∑ q ∈ Finset.range Q, |e q| := Finset.sum_nonneg fun _ _ => abs_nonneg _
  rcases lt_or_ge n Q with h | h
  · have h1 := Finset.single_le_sum (f := fun q => |e q|) (fun _ _ => abs_nonneg _) (Finset.mem_range.2 h)
    have h2 := le_abs_self (e n)
    have h3 : 0 ≤ δ * n := by positivity
    linarith
  · obtain ⟨h1, h2⟩ := hQ n h
    have h3 : (0 : ℝ) < n := by exact_mod_cast h2
    have h4 := (div_lt_iff₀ h3).1 h1
    linarith

variable {ρ : SmoothDensity d} {g : Distribution d} {H : ℕ → Space d → ℝ} {e : ℕ → ℝ} {r C : ℝ}

/-- Between the scales `2^{-p}` and `2^{-p-m}` the smoothed field changes by at most `2 m E`. -/
theorem chain_dyadic (hC : 0 ≤ C)
    (hsm : ∀ (n : ℕ) (ε : Scale) (x y : Space d), ‖x‖ ≤ r → ‖x - y‖ ≤ C * (2 : ℝ)⁻¹ ^ n → ε.1 ∈ Icc ((2 : ℝ)⁻¹ ^ (n + 1)) ((2 : ℝ)⁻¹ ^ n) → |smoothed ρ ε g x - H n y| ≤ e n)
    {z : Space d} (hz : ‖z‖ ≤ r) (p : ℕ) {E : ℝ} (m : ℕ) (hE : ∀ q < p + m, e q ≤ E) :
    |smoothed ρ (dy (p + m)) g z - smoothed ρ (dy p) g z| ≤ 2 * m * E := by
  induction m with
  | zero => simp
  | succ m ih =>
    have h1 := ih fun q hq => hE q (by omega)
    have h0 : ‖z - z‖ ≤ C * (2 : ℝ)⁻¹ ^ (p + m) := by rw [sub_self, norm_zero]; positivity
    have hle : (2 : ℝ)⁻¹ ^ (p + m + 1) ≤ (2 : ℝ)⁻¹ ^ (p + m) := pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
    have h2 := hsm (p + m) (dy (p + m)) z z hz h0 ⟨hle, le_rfl⟩
    have h3 := hsm (p + m) (dy (p + (m + 1))) z z hz h0 ⟨le_rfl, hle⟩
    have h4 := hE (p + m) (by omega)
    rw [abs_le] at h1 h2 h3 ⊢
    push_cast
    constructor <;> linarith [h1.1, h1.2, h2.1, h2.2, h3.1, h3.2]

/-- The same up to a real scale of the last block. -/
theorem chain (hC : 0 ≤ C)
    (hsm : ∀ (n : ℕ) (ε : Scale) (x y : Space d), ‖x‖ ≤ r → ‖x - y‖ ≤ C * (2 : ℝ)⁻¹ ^ n → ε.1 ∈ Icc ((2 : ℝ)⁻¹ ^ (n + 1)) ((2 : ℝ)⁻¹ ^ n) → |smoothed ρ ε g x - H n y| ≤ e n)
    {z y : Space d} (hz : ‖z‖ ≤ r) (p : ℕ) {E : ℝ} (m : ℕ) (hE : ∀ q ≤ p + m, e q ≤ E) (hy : ‖z - y‖ ≤ C * (2 : ℝ)⁻¹ ^ p)
    {ε : Scale} (hε : ε.1 ∈ Icc ((2 : ℝ)⁻¹ ^ (p + m + 1)) ((2 : ℝ)⁻¹ ^ (p + m))) :
    H p y - (2 * m + 3) * E ≤ smoothed ρ ε g z := by
  have h1 := chain_dyadic hC hsm hz p m fun q hq => hE q hq.le
  have h0 : ‖z - z‖ ≤ C * (2 : ℝ)⁻¹ ^ (p + m) := by rw [sub_self, norm_zero]; positivity
  have hle : ∀ n : ℕ, (2 : ℝ)⁻¹ ^ (n + 1) ≤ (2 : ℝ)⁻¹ ^ n := fun n => pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
  have h2 := hsm (p + m) (dy (p + m)) z z hz h0 ⟨hle _, le_rfl⟩
  have h3 := hsm (p + m) ε z z hz h0 hε
  have h4 := hsm p (dy p) z y hz hy ⟨hle _, le_rfl⟩
  have h5 := hE (p + m) le_rfl
  have h6 := hE p (by omega)
  rw [abs_le] at h1 h2 h3 h4
  linarith [h1.1, h2.2, h3.1, h4.1]

/-- **The deterministic part of H12.** -/
theorem mem_thick_of_bands (hC : 0 ≤ C) (he : Tendsto (fun n => e n / n) atTop (𝓝 0))
    (hsm : ∀ (n : ℕ) (ε : Scale) (x y : Space d), ‖x‖ ≤ r → ‖x - y‖ ≤ C * (2 : ℝ)⁻¹ ^ n → ε.1 ∈ Icc ((2 : ℝ)⁻¹ ^ (n + 1)) ((2 : ℝ)⁻¹ ^ n) → |smoothed ρ ε g x - H n y| ≤ e n)
    {z : Space d} (hz : ‖z‖ ≤ r) {J i₀ n₀ : ℕ} (hJ : 1 ≤ J) {α β B : ℝ} (hα : 0 ≤ α) (hαβ : α * (J * Real.log 2) < β)
    (hH : ∀ n ≥ n₀, ∃ y, ‖z - y‖ ≤ C * (2 : ℝ)⁻¹ ^ (J * (i₀ + n)) ∧ β * n - B ≤ H (J * (i₀ + n)) y) :
    z ∈ thick ρ g α := by
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hJ0 : (1 : ℝ) ≤ J := by exact_mod_cast hJ
  set s := β - α * (J * Real.log 2) with hs
  have hs0 : 0 < s := sub_pos.2 hαβ
  obtain ⟨K, hK0, hK⟩ := linear_bound he (δ := s / (2 * (2 * J + 1) * J)) (by positivity)
  -- the threshold for `n`
  obtain ⟨n₁, hn₁⟩ := exists_nat_ge ((2 / s) * ((α * (J * Real.log 2) + s / 2) * (i₀ + 1) + B + (2 * J + 1) * K))
  set n₂ := max n₀ n₁ with hn₂
  suffices key : ∀ᶠ ε : Scale in smallScales, (α : EReal) ≤ ((smoothed ρ ε g z / Real.log (1 / ε.1) : ℝ) : EReal) from
    le_liminf_of_le (by isBoundedDefault) key
  refine ST.eventually_smallScales.2 ⟨(2 : ℝ)⁻¹ ^ (J * (i₀ + n₂) + 1), by positivity, fun ε hε => ?_⟩
  have hε0 : 0 < ε.1 := ε.2
  have hlt1 : ε.1 < 1 := hε.trans_le (pow_le_one₀ (by norm_num) (by norm_num))
  obtain ⟨N, hN1, hN2⟩ := exists_nat_pow_near_of_lt_one hε0 hlt1.le (y := (2 : ℝ)⁻¹) (by norm_num) (by norm_num)
  have hNge : J * (i₀ + n₂) ≤ N := by
    have := (pow_lt_pow_iff_right_of_lt_one₀ (by norm_num : (0 : ℝ) < 2⁻¹) (by norm_num)).1 (hN1.trans hε)
    omega
  have hq : i₀ + n₂ ≤ N / J := (Nat.le_div_iff_mul_le (by omega)).2 (by rw [mul_comm]; exact hNge)
  obtain ⟨n, hn⟩ := Nat.exists_eq_add_of_le (show i₀ ≤ N / J by omega)
  have hnn : n₂ ≤ n := by omega
  obtain ⟨y, hy1, hy2⟩ := hH n (by omega)
  have hmod : J * (i₀ + n) + N % J = N := by rw [← hn]; exact Nat.div_add_mod N J
  have hmlt : N % J < J := Nat.mod_lt _ (by omega)
  have hNlt : N + 1 ≤ J * (i₀ + n + 1) := by rw [Nat.mul_add _ _ 1]; omega
  have hNr : (N : ℝ) + 1 ≤ J * (i₀ + n + 1) := by exact_mod_cast hNlt
  set E := s / (2 * (2 * J + 1) * J) * N + K with hE
  have h1 := chain hC hsm hz (J * (i₀ + n)) (E := E) (N % J) (fun q hq => (hK q).trans (by
      rw [hmod] at hq
      have : (q : ℝ) ≤ N := by exact_mod_cast hq
      rw [hE]; gcongr)) hy1 (ε := ε) (by rw [hmod]; exact ⟨hN1.le, hN2⟩)
  have hE0 : 0 ≤ E := by positivity
  have hm : (2 * ((N % J : ℕ) : ℝ) + 3) ≤ 2 * J + 1 := by
    have : ((N % J : ℕ) : ℝ) + 1 ≤ J := by exact_mod_cast hmlt
    linarith
  have h2 : (2 * ((N % J : ℕ) : ℝ) + 3) * E ≤ s / 2 * (i₀ + n + 1) + (2 * J + 1) * K := by
    calc _ ≤ (2 * J + 1) * E := by gcongr
      _ = s / (2 * J) * N + (2 * J + 1) * K := by rw [hE]; field_simp
      _ ≤ s / (2 * J) * (J * (i₀ + n + 1)) + (2 * J + 1) * K := by gcongr; linarith
      _ = _ := by field_simp
  have hlog0 : 0 < Real.log (1 / ε.1) := Real.log_pos (by rw [lt_div_iff₀ hε0]; linarith)
  have hlog : Real.log (1 / ε.1) ≤ (J * Real.log 2) * (i₀ + n + 1) := by
    have h3 : 1 / ε.1 ≤ 2 ^ (N + 1) := by
      rw [div_le_iff₀ hε0]
      have h4 : (2 : ℝ) ^ (N + 1) * (2 : ℝ)⁻¹ ^ (N + 1) = 1 := by rw [← mul_pow]; norm_num
      rw [← h4]; gcongr
    have h5 := Real.log_le_log (by positivity) h3
    rw [Real.log_pow] at h5
    refine h5.trans ?_
    push_cast
    calc ((N : ℝ) + 1) * Real.log 2 ≤ (J * (i₀ + n + 1)) * Real.log 2 := by gcongr
      _ = _ := by ring
  have h6 : (n₁ : ℝ) ≤ n := by exact_mod_cast (le_max_right _ _).trans hnn
  have h7 : (α * (J * Real.log 2) + s / 2) * (i₀ + 1) + B + (2 * J + 1) * K ≤ s / 2 * n := by
    have h8 := mul_le_mul_of_nonneg_left (hn₁.trans h6) (half_pos hs0).le
    rwa [← mul_assoc, show s / 2 * (2 / s) = 1 by field_simp, one_mul] at h8
  rw [EReal.coe_le_coe_iff, le_div_iff₀ hlog0]
  have h9 := mul_le_mul_of_nonneg_left hlog hα
  have hβ : β = s + α * (J * Real.log 2) := by rw [hs]; ring
  rw [hβ] at hy2
  nlinarith [h1, h2, h7, h9, hy2]

end ThickPoints.Mg
