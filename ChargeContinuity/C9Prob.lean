import ChargeContinuity.SkelB
import ChargeContinuity.B6Point

/-!
# `StC9`, part 4: the field at one point, and the sum of the failure probabilities from depth `m` on

* `H_pt_tail`: `|H_k(z)| ≤ σk` off probability `2 exp(-σ²k/2)`, for one point `z`;
* `fail_exp`: `C exp(Ck - cε²k²/log(k+2)) ≤ B e^{-k}`; `off_from`: union bound over all `k ≥ m`.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology PositiveQMetric StrongConfluence
open NonposCharge (Setup)
open NonposCharge.Proofs (bandCov_self)
open ChargeContinuity.Skel
open scoped ENNReal NNReal

namespace ChargeContinuity.C9
variable {d : ℕ}

theorem H_pt_tail [NeZero d] {K : NoiseKernel d} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} (S : Setup K P) {σ : ℝ} (hσ : 0 < σ) (k : ℕ) (z : Space d) :
    Off P (2 * Real.exp (-(σ ^ 2 / 2 * k))) fun ω => |S.H 0 k z ω| ≤ σ * k := by
  have := S.isProbabilityMeasure
  have hk : (0 : ℝ) ≤ k := k.cast_nonneg
  have hL := (S.band_le hk).hasLaw S.whiteNoise z
  have h1 : ‖HigherDimLFPP.bandVec K.1 ((2 : ℝ) ^ (-(k : ℝ))) ((2 : ℝ) ^ (-(0 : ℝ))) z‖ ^ 2 = k * Real.log 2 := by
    rw [← real_inner_self_eq_norm_sq]
    have h2 := S.bandCov_eq_inner hk z z
    rw [bandCov_self S hk, sub_zero] at h2
    exact h2.symm
  have h0 : ∫ ω, S.H 0 k z ω ∂P = 0 := by rw [hL.integral_eq, integral_id_gaussianReal]
  have hl1 : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos (two_pos (α := ℝ))]
  have hV : Var[S.H 0 k z; P] ≤ k := by
    rw [hL.variance_eq, variance_id_gaussianReal, Real.coe_toNNReal _ (sq_nonneg _), h1]
    exact mul_le_of_le_one_right hk hl1
  have h := HigherDimLQGMetric.w2_gaussian_abs_tail hL.hasGaussianLaw h0 hV (T := σ * k) (s := σ) hσ.le
  simp only [Off, not_le]
  refine h.trans (le_of_eq ?_)
  congr 3; ring

theorem fail_exp {c C ε : ℝ} (hc : 0 < c) (hC : 0 < C) (hε : 0 < ε) : ∃ B : ℝ, 0 < B ∧ ∀ k : ℕ, C * Real.exp (C * k - c * ε ^ 2 * k ^ 2 / Real.log (k + 2)) ≤ B * Real.exp (-(k : ℝ)) := by
  have hs := B6.summable_fail (c := c) (C := C + 1) hc (by linarith) hε
  have h0 : ∀ k : ℕ, 0 ≤ (C + 1) * Real.exp ((C + 1) * k - c * ε ^ 2 * k ^ 2 / Real.log (k + 2)) := fun k => by positivity
  have h3 : 0 ≤ ∑' k : ℕ, (C + 1) * Real.exp ((C + 1) * k - c * ε ^ 2 * k ^ 2 / Real.log (k + 2)) := tsum_nonneg h0
  refine ⟨(∑' k : ℕ, (C + 1) * Real.exp ((C + 1) * k - c * ε ^ 2 * k ^ 2 / Real.log (k + 2))) + 1, by linarith, fun k => ?_⟩
  have h1 := hs.le_tsum k fun j _ => h0 j
  have h2 : C * Real.exp (C * k - c * ε ^ 2 * k ^ 2 / Real.log (k + 2)) = C * Real.exp ((C + 1) * k - c * ε ^ 2 * k ^ 2 / Real.log (k + 2)) * Real.exp (-(k : ℝ)) := by
    rw [mul_assoc C, ← Real.exp_add]; congr 2; ring
  rw [h2]
  refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
  nlinarith [Real.exp_pos ((C + 1) * k - c * ε ^ 2 * k ^ 2 / Real.log (k + 2))]

/-- all depths `k ≥ m` at once -/
theorem off_from {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {A : ℕ → Ω → Prop} {B h : ℝ} (hB : 0 ≤ B) (hh : 0 < h) {m : ℕ} (hA : ∀ k, m ≤ k → Off P (B * Real.exp (-(h * k))) (A k)) :
    Off P (B * (1 - Real.exp (-h))⁻¹ * Real.exp (-(h * m))) fun ω => ∀ k, m ≤ k → A k ω := by
  have h1 : Real.exp (-h) < 1 := Real.exp_lt_one_iff.2 (by linarith)
  have h2 : ∀ l : ℕ, B * Real.exp (-(h * (m + l : ℕ))) = B * Real.exp (-(h * m)) * Real.exp (-h) ^ l := fun l => by
    rw [← Real.exp_nat_mul, mul_assoc, ← Real.exp_add]; push_cast; congr 2; ring
  have hs := (hasSum_geometric_of_lt_one (Real.exp_pos (-h)).le h1).mul_left (B * Real.exp (-(h * m)))
  have h3 := Off.all (P := P) (A := fun l ω => A (m + l) ω) (p := fun l : ℕ => B * Real.exp (-(h * (m + l : ℕ)))) (fun l => hA _ (Nat.le_add_right _ _)) (fun l => by positivity)
    (by simp only [h2]; exact hs.summable)
  simp only [h2] at h3
  rw [hs.tsum_eq] at h3
  refine (h3.mono fun ω hω k hk => ?_).le (le_of_eq (by ring))
  obtain ⟨l, rfl⟩ := Nat.exists_eq_add_of_le hk
  exact hω l

end ChargeContinuity.C9
