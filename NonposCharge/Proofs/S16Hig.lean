import NonposCharge.Proofs.S12Low

/-!
# Lemma 16.7 (`lem:highvalues`): high values

Both parts follow from `gaussian_low_values` (file `S12Low`), applied to `Y_i = h_1(0) - h_{r_i}(z)`, with `r_i = 2^i`, `z = 0` in (a) and `r_i = 2^{-i}` in (b). In both cases `Var Y_i = i log 2 + O(1)` and
`Var(Y_i - Y_j) = (i-j) log 2 + O(1)` for `j ≤ i`, hence `Cov(Y_i, Y_j)` is bounded in `i` for fixed `j`. No zero-one law and no scaling is used.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology Set
open PositiveQMetric HigherDimLQGMetric

namespace NonposCharge.Proofs

/-- A centered Gaussian sequence whose variances and variances of increments are those of a random walk up to a bounded error is at most `-i^{1/4}` infinitely often. -/
theorem gaussian_low_of_walk {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : ℕ → Ω → ℝ} (hG : IsGaussianProcess X P)
    (h0 : ∀ i, ∫ ω, X i ω ∂P = 0) {c C : ℝ} (hc : 0 < c) (hV0 : ∀ i : ℕ, |Var[X i; P] - i * c| ≤ C)
    (hV : ∀ i j : ℕ, j ≤ i → |Var[X i - X j; P] - (i - j) * c| ≤ C) :
    ∀ᵐ ω ∂P, ∃ᶠ i : ℕ in atTop, X i ω ≤ -(i : ℝ) ^ (1 / 4 : ℝ) := by
  have := hG.isProbabilityMeasure
  have hL : ∀ i, MemLp (X i) 2 P := fun i => (hG.hasGaussianLaw_eval i).memLp_two
  refine gaussian_low_values hG h0 hc (C₀ := C) (fun i => by linarith [(abs_le.1 (hV0 i)).1]) fun j => ?_
  have hfar : ∀ i, j ≤ i → |cov[X i, X j; P]| ≤ 2 * C + j * c := fun i hij => by
    have h1 := variance_sub (hL i) (hL j)
    have h2 := abs_le.1 (hV i j hij)
    have h3 := abs_le.1 (hV0 i)
    have h4 := abs_le.1 (hV0 j)
    have h5 : (0 : ℝ) ≤ j * c := by positivity
    rw [abs_le]
    constructor <;> nlinarith
  refine ⟨(2 * C + j * c) + ∑ i ∈ Finset.range j, |cov[X i, X j; P]|, fun i => ?_⟩
  rcases le_or_gt j i with h | h
  · exact (hfar i h).trans (le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => abs_nonneg _))
  · exact (Finset.single_le_sum (f := fun i => |cov[X i, X j; P]|) (fun _ _ => abs_nonneg _) (Finset.mem_range.2 h)).trans
      (le_add_of_nonneg_left ((abs_nonneg _).trans (hfar j le_rfl)))

variable {d : ℕ}

/-- **Lemma 16.7** (`lem:highvalues`), high values. -/
theorem high_values [NeZero d] (hd : 3 ≤ d) {K : NoiseKernel d} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} (S : Setup K P) :
    (∀ᵐ ω ∂P, ∃ᶠ i : ℕ in atTop, (i : ℝ) ^ (1 / 4 : ℝ) ≤ sphereAvg (S.h ω) ((2 : ℝ) ^ i) 0) ∧
    ∀ z : Space d, ∀ᵐ ω ∂P, ∃ᶠ i : ℕ in atTop, (i : ℝ) ^ (1 / 4 : ℝ) ≤ sphereAvg (S.h ω) ((2 : ℝ) ^ (-(i : ℝ))) z := by
  have hd2 : 2 ≤ d := by omega
  obtain ⟨hh, hpin⟩ := S.isNormalizedLGF_h hd
  have hlog : 0 < Real.log 2 := Real.log_pos one_lt_two
  have key : ∀ (r : ℕ → ℝ) (z : Space d) (C : ℝ), (∀ i, 0 < r i) →
      (∀ i : ℕ, |Var[fun ω => sphereAvg (S.h ω) 1 0 - sphereAvg (S.h ω) (r i) z; P] - i * Real.log 2| ≤ C) →
      (∀ i j : ℕ, j ≤ i → |Var[fun ω => sphereAvg (S.h ω) (r j) z - sphereAvg (S.h ω) (r i) z; P] - (i - j) * Real.log 2| ≤ C) →
      ∀ᵐ ω ∂P, ∃ᶠ i : ℕ in atTop, (i : ℝ) ^ (1 / 4 : ℝ) ≤ sphereAvg (S.h ω) (r i) z := by
    intro r z C hr hV0 hV
    let X : ℕ → Ω → ℝ := fun i ω => sphereAvg (S.h ω) 1 0 - sphereAvg (S.h ω) (r i) z
    have hG : IsGaussianProcess X P := (hh.isGaussianProcess_sphereAvg_sub hd2).comp_right
      fun i : ℕ => .inl ⟨((1, 0), (r i, z)), one_pos, hr i⟩
    have h1 := gaussian_low_of_walk hG (fun i => (hh.hasGaussianLaw_sphereAvg_sub hd2 one_pos (hr i) 0 z).2) hlog hV0
      fun i j hij => by
        have h2 : X i - X j = fun ω => sphereAvg (S.h ω) (r j) z - sphereAvg (S.h ω) (r i) z := by
          funext ω; simp [X]
        rw [h2]; exact hV i j hij
    filter_upwards [h1, hpin] with ω h2 h3
    refine h2.mono fun i hi => ?_
    simp only [X, h3, zero_sub] at hi
    exact neg_le_neg_iff.1 hi
  constructor
  · obtain ⟨C, hC⟩ := exists_abs_variance_sphereAvg_sub_sub_log_le hd2 0
    have hpos : ∀ i : ℕ, (0 : ℝ) < 2 ^ i := fun i => by positivity
    have hV : ∀ i j : ℕ, j ≤ i → |Var[fun ω => sphereAvg (S.h ω) (2 ^ j) 0 - sphereAvg (S.h ω) (2 ^ i) 0; P] - (i - j) * Real.log 2| ≤ C :=
      fun i j hij => by
        have h1 := hC hh (hpos j) (pow_le_pow_right₀ one_le_two hij) 0 0 (by simp)
        rwa [Real.log_div (hpos i).ne' (hpos j).ne', Real.log_pow, Real.log_pow, ← sub_mul] at h1
    exact key (fun i => 2 ^ i) 0 C hpos (fun i => by simpa using hV i 0 (Nat.zero_le i)) hV
  · intro z
    obtain ⟨C, hC⟩ := exists_abs_variance_sphereAvg_sub_sub_log_le hd2 ‖z‖
    have hpos : ∀ i : ℕ, (0 : ℝ) < 2 ^ (-(i : ℝ)) := fun i => by positivity
    have hswap : ∀ (r s : ℝ) (x y : Space d), Var[fun ω => sphereAvg (S.h ω) r x - sphereAvg (S.h ω) s y; P] =
        Var[fun ω => sphereAvg (S.h ω) s y - sphereAvg (S.h ω) r x; P] := fun r s x y => by
      rw [← variance_neg]; congr 1; funext ω; simp
    refine key (fun i => 2 ^ (-(i : ℝ))) z C hpos (fun i => ?_) fun i j hij => ?_
    · have h1 := hC hh (hpos i) (Real.rpow_le_one_of_one_le_of_nonpos one_le_two (by simp)) z 0 (by simp)
      rw [hswap]
      rwa [Real.log_div one_ne_zero (hpos i).ne', Real.log_one, Real.log_rpow two_pos, zero_sub, neg_mul, neg_neg] at h1
    · have h1 := hC hh (hpos i) (Real.rpow_le_rpow_of_exponent_le one_le_two (neg_le_neg (Nat.cast_le.2 hij))) z z (by
        rw [sub_self, norm_zero]; positivity)
      rw [hswap]
      rwa [Real.log_div (hpos j).ne' (hpos i).ne', Real.log_rpow two_pos, Real.log_rpow two_pos, ← sub_mul,
        show -(j : ℝ) - -(i : ℝ) = i - j by ring] at h1

end NonposCharge.Proofs
