import NonposCharge.Proofs.S08CoaDet
import NonposCharge.Proofs.S06MomPro

/-!
# Proposition 6.4 (`prop:coarse`): the moments of the endpoint chains, the exceptional event, numbers
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology Set
open PositiveQMetric HigherDimLQGMetric
open scoped NNReal ENNReal

namespace NonposCharge.Proofs.S08Coa

variable {d : ℕ} [NeZero d] {K : NoiseKernel d}

/-- Step 4: the `p`-th moment of the series which begins at the level `m`. -/
theorem tail_moment (hd : 3 ≤ d) (K : NoiseKernel d) {ξ : ℝ} (hξ : 0 < ξ) (hq : charge K ξ ≤ 0) :
    ∃ C : ℝ, 0 < C ∧ ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} (S : Setup K P) (w : Space d) (m n : ℕ),
      ∫⁻ ω, ENNReal.ofReal (∑ j ∈ Finset.Icc m n, (2 : ℝ) ^ (-S06Mom.rate K ξ * (j : ℝ)) * Real.exp (ξ * S.H 0 j w ω)) ^ pPar ξ ∂P ≤
        ENNReal.ofReal (C * (2 : ℝ) ^ (-(2 / 5 * pPar ξ) * (m : ℝ))) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, hmar⟩ := parameter_margins hd K hξ hq
  have hu := pPar_pos hξ
  have hm := hmar _ hu (by linarith)
  have hu1 : pPar ξ ≤ 1 := by linarith [pPar_le ξ]
  set u := pPar ξ with hud
  set r : ℝ := (2 : ℝ) ^ (-(2 / 5 * u)) with hr
  have hr0 : 0 < r := Real.rpow_pos_of_pos two_pos _
  have hr1 : r < 1 := Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by linarith)
  refine ⟨(1 - r)⁻¹, inv_pos.2 (by linarith), fun {Ω _ P} S w m n => ?_⟩
  have hterm : ∀ j : ℕ, ∫⁻ ω, ENNReal.ofReal ((2 : ℝ) ^ (-S06Mom.rate K ξ * (j : ℝ)) * Real.exp (ξ * S.H 0 j w ω)) ^ u ∂P ≤ ENNReal.ofReal (r ^ j) := fun j => by
    have e : ∀ ω, ENNReal.ofReal ((2 : ℝ) ^ (-S06Mom.rate K ξ * (j : ℝ)) * Real.exp (ξ * S.H 0 j w ω)) ^ u =
        ENNReal.ofReal ((2 : ℝ) ^ (-S06Mom.rate K ξ * (j : ℝ) * u)) * ENNReal.ofReal (Real.exp (u * ξ * S.H 0 j w ω)) := fun ω => by
      rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) hu.le, ← ENNReal.ofReal_mul (by positivity),
        Real.mul_rpow (by positivity) (Real.exp_pos _).le, ← Real.exp_mul, ← Real.rpow_mul two_pos.le]
      congr 3; ring
    simp only [e]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_exp_band S (u * ξ) j.cast_nonneg w, ← ENNReal.ofReal_mul (by positivity),
      ← Real.rpow_add two_pos, hr, ← Real.rpow_mul_natCast two_pos.le]
    refine ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow_of_exponent_le one_le_two ?_)
    have hj := j.cast_nonneg (α := ℝ)
    have h1 : -S06Mom.rate K ξ * j * u + (u * ξ) ^ 2 * (j - 0) / 2 =
        -(u * ξ * (charge K ξ + betaPar d ξ) - 1 / 2 * u ^ 2 * ξ ^ 2) * j + u / 20 * j := by unfold S06Mom.rate; ring
    rw [h1]
    nlinarith [mul_le_mul_of_nonneg_right hm hj, mul_nonneg hu.le hj]
  have hmeas : ∀ j : ℕ, Measurable fun ω => ENNReal.ofReal ((2 : ℝ) ^ (-S06Mom.rate K ξ * (j : ℝ)) * Real.exp (ξ * S.H 0 j w ω)) ^ u := fun j =>
    (((Real.measurable_exp.comp ((S.measurable_H j.cast_nonneg w).const_mul _)).const_mul _).ennreal_ofReal).pow_const _
  calc _ ≤ ∫⁻ ω, ∑ j ∈ Finset.Icc m n, ENNReal.ofReal ((2 : ℝ) ^ (-S06Mom.rate K ξ * (j : ℝ)) * Real.exp (ξ * S.H 0 j w ω)) ^ u ∂P := by
        refine lintegral_mono fun ω => ?_
        rw [ENNReal.ofReal_sum_of_nonneg fun j _ => by positivity]
        exact S06Mom.sum_rpow_le hu hu1 _ _
    _ = ∑ j ∈ Finset.Icc m n, ∫⁻ ω, ENNReal.ofReal ((2 : ℝ) ^ (-S06Mom.rate K ξ * (j : ℝ)) * Real.exp (ξ * S.H 0 j w ω)) ^ u ∂P :=
        lintegral_finsetSum _ fun j _ => hmeas j
    _ ≤ ∑ j ∈ Finset.Icc m n, ENNReal.ofReal (r ^ j) := Finset.sum_le_sum fun j _ => hterm j
    _ = ENNReal.ofReal (∑ j ∈ Finset.Icc m n, r ^ j) := (ENNReal.ofReal_sum_of_nonneg fun j _ => by positivity).symm
    _ ≤ _ := by
        refine ENNReal.ofReal_le_ofReal ?_
        have e : (2 : ℝ) ^ (-(2 / 5 * u) * (m : ℝ)) = r ^ m := by rw [hr, ← Real.rpow_mul_natCast two_pos.le]
        rw [e, inv_mul_eq_div]
        rw [← Finset.Ico_succ_right_eq_Icc]
        exact geom_sum_Ico_le_of_lt_one hr0.le hr1

omit [NeZero d] in
/-- Step 1: Hölder's inequality on the exceptional event. -/
theorem holder_event {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {Z : Ω → ℝ≥0∞} (hZ : AEMeasurable Z P) {p : ℝ} (T : Set Ω) :
    ∫⁻ ω in T, Z ω ^ p ∂P ≤ (∫⁻ ω, Z ω ^ (4 * p) ∂P) ^ (1 / 4 : ℝ) * P T ^ (3 / 4 : ℝ) := by
  have h := ENNReal.lintegral_mul_le_Lp_mul_Lq (P.restrict T) (p := 4) (q := 4 / 3) (by constructor <;> norm_num)
    (f := fun ω => Z ω ^ p) (g := fun _ => 1) (hZ.restrict.pow_const _) aemeasurable_const
  simp only [Pi.mul_apply, mul_one, ENNReal.one_rpow, lintegral_const, Measure.restrict_apply_univ, one_mul, ← ENNReal.rpow_mul] at h
  refine h.trans (mul_le_mul' (ENNReal.rpow_le_rpow ?_ (by norm_num)) (le_of_eq (by norm_num)))
  rw [mul_comm p 4]
  exact setLIntegral_le_lintegral _ _

/-- The bound on the exceptional event as a `p`-th power. -/
theorem event_eq {p : ℝ} (hp : 0 < p) {A E x B : ℝ} (hA : 0 < A) (hE : 0 < E) (hB : 0 ≤ B) :
    ENNReal.ofReal A ^ (1 / 4 : ℝ) * ENNReal.ofReal (E * Real.exp x) ^ (3 / 4 : ℝ) * ENNReal.ofReal B ^ p =
      ENNReal.ofReal ((A ^ (1 / 4 : ℝ) * E ^ (3 / 4 : ℝ)) ^ (1 / p) * Real.exp (3 / (4 * p) * x) * B) ^ p := by
  have hY : 0 ≤ A ^ (1 / 4 : ℝ) * E ^ (3 / 4 : ℝ) := by positivity
  have e : 3 / (4 * p) * x * p = x * (3 / 4) := by field_simp
  have r1 : ((A ^ (1 / 4 : ℝ) * E ^ (3 / 4 : ℝ)) ^ (1 / p) * Real.exp (3 / (4 * p) * x) * B) ^ p =
      A ^ (1 / 4 : ℝ) * E ^ (3 / 4 : ℝ) * Real.exp (x * (3 / 4)) * B ^ p := by
    rw [Real.mul_rpow (by positivity) hB, Real.mul_rpow (by positivity) (Real.exp_pos _).le, ← Real.rpow_mul hY, one_div_mul_cancel hp.ne',
      Real.rpow_one, ← Real.exp_mul, e]
  have r2 : (E * Real.exp x) ^ (3 / 4 : ℝ) = E ^ (3 / 4 : ℝ) * Real.exp (x * (3 / 4)) := by
    rw [Real.mul_rpow hE.le (Real.exp_pos _).le, ← Real.exp_mul]
  rw [ENNReal.ofReal_rpow_of_nonneg hA.le (by norm_num), ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num),
    ENNReal.ofReal_rpow_of_nonneg hB hp.le, ENNReal.ofReal_rpow_of_nonneg (by positivity) hp.le, ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (by positivity), r1, r2]
  congr 1; ring

/-- The second term as a `p`-th power. -/
theorem chain_eq {p : ℝ} (hp : 0 < p) {C M a : ℝ} (hC : 0 < C) (hM : 0 ≤ M) :
    ENNReal.ofReal M ^ p * ENNReal.ofReal (C * (2 : ℝ) ^ (-(2 / 5 * p) * a)) = ENNReal.ofReal (C ^ (1 / p) * (2 : ℝ) ^ (-(2 / 5) * a) * M) ^ p := by
  rw [ENNReal.ofReal_rpow_of_nonneg hM hp.le, ENNReal.ofReal_rpow_of_nonneg (by positivity) hp.le, ← ENNReal.ofReal_mul (by positivity),
    Real.mul_rpow (by positivity) hM, Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul hC.le, one_div_mul_cancel hp.ne', Real.rpow_one,
    ← Real.rpow_mul two_pos.le]
  have e : -(2 / 5) * a * p = -(2 / 5 * p) * a := by ring
  rw [e]
  congr 1; ring

/-- Step 5. -/
theorem sum_root_le {p : ℝ} (hp : 0 < p) (a b e : ℝ≥0∞) :
    (a ^ p + b ^ p + b ^ p + e ^ p) ^ (1 / p) ≤ ENNReal.ofReal (4 ^ (1 / p)) * (a + b + e) := by
  have h1 : a ^ p + b ^ p + b ^ p + e ^ p ≤ 4 * (a + b + e) ^ p := by
    have ha : a ^ p ≤ (a + b + e) ^ p := ENNReal.rpow_le_rpow (by rw [add_assoc]; exact le_self_add) hp.le
    have hb : b ^ p ≤ (a + b + e) ^ p := ENNReal.rpow_le_rpow (le_add_right le_add_self) hp.le
    have he : e ^ p ≤ (a + b + e) ^ p := ENNReal.rpow_le_rpow le_add_self hp.le
    calc _ ≤ (a + b + e) ^ p + (a + b + e) ^ p + (a + b + e) ^ p + (a + b + e) ^ p := by gcongr
      _ = _ := by ring
  refine (ENNReal.rpow_le_rpow h1 (by positivity)).trans (le_of_eq ?_)
  rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul, mul_one_div_cancel hp.ne', ENNReal.rpow_one,
    ← ENNReal.ofReal_rpow_of_pos (by norm_num)]
  norm_num

omit [NeZero d] in
/-- `2 κ ≤ 2^{δm} 𝔅_{t-m}` for large `m`. -/
theorem kap_le {ξ δ : ℝ} (hξ : 0 < ξ) (hδ : 0 < δ) (c : ℝ) {C₀ : ℝ} (P₀ : Polynomial ℝ) : ∃ m₁ : ℕ, ∀ m : ℕ, m₁ ≤ m → ∀ (D : DepthParam d) (t : ℝ≥0),
    D.C₀ = C₀ → D.P₀ = P₀ → 0 < D.B (t - m) →
      2 * kap D ξ t m (Real.log 2 * δ / (8 * ξ) * m + c * Real.log ((m : ℝ) + 2)) ≤ (2 : ℝ) ^ (δ * (m : ℝ)) * D.B (t - m) := by
  obtain ⟨n₁, h1⟩ := S06Tam.exists_log_small (2 * ξ * c / (25 * δ))
  obtain ⟨n₂, h2⟩ := Sha.exists_poly_le (Polynomial.C (4 * C₀) * P₀) (half_pos hδ) one_pos
  refine ⟨max n₁ n₂, fun m hm D t e1 e2 hB => ?_⟩
  have h3 := h1 m ((le_max_left _ _).trans hm)
  have h4 := h2 m ((le_max_right _ _).trans hm)
  rw [Polynomial.eval_mul, Polynomial.eval_C, one_mul] at h4
  have h5 : Real.exp (2 * ξ * (Real.log 2 * δ / (8 * ξ) * m + c * Real.log ((m : ℝ) + 2))) ≤ (2 : ℝ) ^ (δ / 2 * (m : ℝ)) := by
    rw [Real.rpow_def_of_pos two_pos]
    refine Real.exp_le_exp.2 ?_
    have e3 : 2 * ξ * (Real.log 2 * δ / (8 * ξ) * m) = Real.log 2 * (δ / 4 * m) := by field_simp; ring
    have e4 : 2 * ξ * c / (25 * δ) * Real.log ((m : ℝ) + 2) * (25 * δ) = 2 * ξ * (c * Real.log ((m : ℝ) + 2)) := by field_simp
    have h6 := mul_le_mul_of_nonneg_right h3 (by positivity : 0 ≤ 25 * δ)
    rw [e4] at h6
    rw [mul_add, e3]
    linarith
  have e5 : (2 : ℝ) ^ (δ * (m : ℝ)) = (2 : ℝ) ^ (δ / 2 * (m : ℝ)) * (2 : ℝ) ^ (δ / 2 * (m : ℝ)) := by
    rw [← Real.rpow_add two_pos]; congr 1; ring
  unfold kap
  rw [e1, e2, e5]
  calc _ = Real.exp (2 * ξ * (Real.log 2 * δ / (8 * ξ) * m + c * Real.log ((m : ℝ) + 2))) * (4 * C₀ * P₀.eval (m : ℝ)) * D.B (t - m) := by ring
    _ ≤ Real.exp (2 * ξ * (Real.log 2 * δ / (8 * ξ) * m + c * Real.log ((m : ℝ) + 2))) * (2 : ℝ) ^ (δ / 2 * (m : ℝ)) * D.B (t - m) := by gcongr
    _ ≤ _ := by gcongr

end NonposCharge.Proofs.S08Coa
