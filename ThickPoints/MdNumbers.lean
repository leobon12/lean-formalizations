import ThickPoints.MdSystem
import HigherDimLFPP.Field.Version
import HigherDimLFPP.Field.BandFacts
import HigherDimLQGMetric.DGZ.Sec41Prob

/-!
# Step H10, second part: the scales, the constants and the sum of the bands

`a_i = 2^{-J(i₀+i+1)}`, `b_i = 2^{-J(i₀+i)}`, `ℓ_i = a_i/√d`; `Z_i`, `⟪t,g_i⟫` are continuous versions of `W(bandVec K a_i b_i x)`, `ℓ_i W(gradVec K a_i b_i x (ver t))`.
With `S₁ = ∫(∂_e K)²` and `∫(∂_v ∂_e K)² ≤ C d²`: `σ² = S₁(1 - 4^{-J})/(2d)` and `M = √C/2`.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology Set
open PositiveQMetric ThickPoints.RT7
open HigherDimLFPP (IsLFPPKernel bandVec IsBandVersion)
open scoped RealInnerProductSpace

namespace ThickPoints.Md

variable {d m : ℕ} {K : Space d → ℝ}

/-- `2^{-J(i₀+i)}`; the band `i` is `(edge (i+1), edge i)`. -/
def edge (J i₀ i : ℕ) : ℝ := (2 : ℝ)⁻¹ ^ (J * (i₀ + i))

theorem edge_pos (J i₀ i : ℕ) : 0 < edge J i₀ i := by unfold edge; positivity

theorem edge_anti (J i₀ : ℕ) {i i' : ℕ} (h : i ≤ i') : edge J i₀ i' ≤ edge J i₀ i :=
  pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.mul_le_mul_left _ (Nat.add_le_add_left h _))

theorem edge_succ (J i₀ i : ℕ) : edge J i₀ (i + 1) = (2 : ℝ)⁻¹ ^ J * edge J i₀ i := by
  unfold edge; rw [← pow_add]; congr 1; ring

theorem ell_eq (J i₀ i : ℕ) (d : ℕ) : ell J ((2 : ℝ)⁻¹ ^ (J * (i₀ + 1)) / √d) i = edge J i₀ (i + 1) / √d := by
  unfold ell edge; rw [div_mul_eq_mul_div, ← pow_add]; congr 2; ring

/-- `τ²` of H2. -/
def tauSq (S₁ a b : ℝ) : ℝ := S₁ * (a⁻¹ ^ 2 - b⁻¹ ^ 2) / 2
/-- `M₂²` of H2. -/
def hessSq (S₂ a b : ℝ) : ℝ := S₂ * (a⁻¹ ^ 4 - b⁻¹ ^ 4) / 4
/-- `σ² = S₁(1 - q²)/(2d)`, `q = 2^{-J}`. -/
def sig (d J : ℕ) (S₁ : ℝ) : ℝ := √(S₁ * (1 - ((2 : ℝ)⁻¹ ^ J) ^ 2) / (2 * d))

theorem q_sq_le {J : ℕ} (hJ : 1 ≤ J) : ((2 : ℝ)⁻¹ ^ J) ^ 2 ≤ 1 / 4 := by
  have h : (2 : ℝ)⁻¹ ^ J ≤ 2⁻¹ ^ 1 := pow_le_pow_of_le_one (by norm_num) (by norm_num) hJ
  calc _ ≤ ((2 : ℝ)⁻¹ ^ 1) ^ 2 := pow_le_pow_left₀ (by positivity) h 2
    _ = 1 / 4 := by norm_num

theorem sig_sq {J : ℕ} {S₁ : ℝ} (hJ : 1 ≤ J) (h : 0 ≤ S₁) : sig d J S₁ ^ 2 = S₁ * (1 - ((2 : ℝ)⁻¹ ^ J) ^ 2) / (2 * d) :=
  Real.sq_sqrt (div_nonneg (mul_nonneg h (by linarith [q_sq_le hJ])) (by positivity))

theorem sig_mem {J : ℕ} {S₁ C : ℝ} (hd : 1 ≤ d) (hJ : 1 ≤ J) (h : (d : ℝ) / 4 ≤ S₁) (h' : S₁ ≤ C * d) : sig d J S₁ ∈ Icc √(3 / 32) √(C / 2) := by
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have hq := q_sq_le hJ
  have hq0 : 0 ≤ ((2 : ℝ)⁻¹ ^ J) ^ 2 := by positivity
  refine ⟨Real.sqrt_le_sqrt ?_, Real.sqrt_le_sqrt ?_⟩
  · rw [le_div_iff₀ (by positivity)]; nlinarith
  · rw [div_le_iff₀ (by positivity)]; nlinarith

/-- `τ² = σ²/ℓ²`. -/
theorem tauSq_eq (hd : 1 ≤ d) {J : ℕ} {S₁ : ℝ} (hJ : 1 ≤ J) (h : 0 ≤ S₁) (i₀ i : ℕ) :
    tauSq S₁ (edge J i₀ (i + 1)) (edge J i₀ i) = sig d J S₁ ^ 2 / (edge J i₀ (i + 1) / √d) ^ 2 := by
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have h1 := edge_pos J i₀ i
  have h2 : (0 : ℝ) < 2⁻¹ ^ J := by positivity
  rw [sig_sq hJ h, edge_succ, tauSq, div_pow, Real.sq_sqrt hd'.le]
  generalize (2 : ℝ)⁻¹ ^ J = q at *
  field_simp

/-- `M₂ ≤ M/ℓ²`. -/
theorem sqrt_hessSq_le (hd : 1 ≤ d) {J : ℕ} {C : ℝ} (hC : 0 ≤ C) (i₀ i : ℕ) :
    √(hessSq (C * d ^ 2) (edge J i₀ (i + 1)) (edge J i₀ i)) ≤ √C / 2 / (edge J i₀ (i + 1) / √d) ^ 2 := by
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have h1 := edge_pos J i₀ (i + 1)
  have h2 := edge_pos J i₀ i
  refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
  rw [hessSq, div_pow (edge J i₀ (i + 1)), Real.sq_sqrt hd'.le, div_pow, div_pow, Real.sq_sqrt hC]
  have h3 : 0 ≤ (edge J i₀ i)⁻¹ ^ 4 := by positivity
  calc _ ≤ C * d ^ 2 * (edge J i₀ (i + 1))⁻¹ ^ 4 / 4 := by gcongr; linarith
    _ = _ := by field_simp; norm_num

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {W : WhiteNoiseIndex d → Ω → ℝ}

theorem isBandVersion_of_sequence {H : ℕ → Space d → Ω → ℝ} (hH : IsBandSequence P W K H) (n : ℕ) : IsBandVersion P W K ((2 : ℝ)⁻¹ ^ n) 1 (H n) := by
  have h := hH n
  rw [IsBand, neg_zero, Real.rpow_zero, Real.rpow_neg zero_le_two, Real.rpow_natCast, ← inv_pow] at h
  exact h

/-- The sum of the bands. -/
theorem sum_bands (hK : IsLFPPKernel K) (hW : IsWhiteNoise P W) {H : ℕ → Space d → Ω → ℝ} (hH : IsBandSequence P W K H) (J i₀ : ℕ) {Z : ℕ → Space d → Ω → ℝ}
    (hZ : ∀ i, IsBandVersion P W K (edge J i₀ (i + 1)) (edge J i₀ i) (Z i)) :
    ∀ᵐ ω ∂P, ∀ n x, ∑ i ∈ Finset.range n, Z i x ω = H (J * (i₀ + n)) x ω - H (J * i₀) x ω := by
  have h : ∀ i, ∀ᵐ ω ∂P, ∀ x, H (J * (i₀ + (i + 1))) x ω = H (J * (i₀ + i)) x ω + Z i x ω := fun i =>
    HigherDimLFPP.IsBandVersion.ae_eq_forall (isBandVersion_of_sequence hH _)
      (HigherDimLQGMetric.DGZ.isBandVersion_add hK hW (edge_pos J i₀ (i + 1)) (edge_anti J i₀ i.le_succ) (pow_le_one₀ (by norm_num) (by norm_num))
        (isBandVersion_of_sequence hH _) (hZ i))
  filter_upwards [ae_all_iff.2 h] with ω h1 n x
  have h2 : ∀ i, Z i x ω = H (J * (i₀ + (i + 1))) x ω - H (J * (i₀ + i)) x ω := fun i => by rw [h1 i x]; ring
  simp only [h2]
  exact Finset.sum_range_sub (fun i => H (J * (i₀ + i)) x ω) n


end ThickPoints.Md
