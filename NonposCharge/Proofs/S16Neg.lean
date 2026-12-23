import NonposCharge.Defs.S16
import NonposCharge.Proofs.S16NegE

/-!
# Lemma 16.17 (`lem:neggen`): negative moments

`negative_moments_general` is the lemma for all spread probability measures, without the finite support; it is also used for Lemma 4.4.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology Set
open PositiveQMetric HigherDimLQGMetric
open HigherDimLFPP.DGZ (cbox)
open scoped NNReal ENNReal RealInnerProductSpace

namespace NonposCharge.Proofs

variable {d : ℕ}

/-- The numbers of the tail bound, with `2^k` between `(n+2)²` and `2 (n+2)²`, are summable against `e^{v(n+1)}`. -/
theorem exists_numeric {c p C m v : ℝ} (hc : 0 < c) (hp : 0 < p) (hp1 : p < 1) (hC : 0 < C) (hm : 0 ≤ m) :
    ∃ B : ℝ, 0 < B ∧ ∀ n : ℕ, ∃ k : ℕ,
      Real.exp (v * (n + 1)) * ((1 - p) ^ (c * 2 ^ k) + C * Real.exp (-((v + 1) * n)) * ((2 : ℝ) ^ k) ^ m) ≤ B * Real.exp (-(1 / 2)) ^ n := by
  have hp' : 0 < 1 - p := by linarith
  set l := -Real.log (1 - p) with hl
  have hl0 : 0 < l := by rw [hl, neg_pos]; exact Real.log_neg hp' (by linarith)
  set w : ℝ := 4 * m + 1 with hw
  have hw0 : 0 < w := by linarith
  set B₁ := Real.exp ((|v| + 1) ^ 2 / (4 * (c * l))) with hB₁
  set B₂ := Real.exp v * C * (2 ^ m * w ^ (2 * m)) * Real.exp 1 with hB₂
  refine ⟨B₁ + B₂, by positivity, fun n => ⟨Nat.clog 2 ((n + 2) ^ 2), ?_⟩⟩
  set k := Nat.clog 2 ((n + 2) ^ 2) with hk
  set y : ℝ := n + 2 with hy
  have hn0 : (0 : ℝ) ≤ n := n.cast_nonneg
  have hy0 : 0 < y := by linarith
  have h1 : y ^ 2 ≤ 2 ^ k := by
    have : (n + 2) ^ 2 ≤ 2 ^ k := Nat.le_pow_clog one_lt_two _
    rw [hy]; exact_mod_cast this
  have h2 : (2 : ℝ) ^ k ≤ 2 * y ^ 2 := by
    have h3 : 1 < (n + 2) ^ 2 := Nat.one_lt_pow two_ne_zero (by omega)
    have h4 : 2 ^ (k - 1) < (n + 2) ^ 2 := Nat.pow_pred_clog_lt_self one_lt_two h3
    have h5 : 0 < k := Nat.clog_pos one_lt_two h3
    have h6 : 2 ^ k = 2 * 2 ^ (k - 1) := by rw [← pow_succ', Nat.sub_add_cancel h5]
    have h7 : 2 ^ k ≤ 2 * (n + 2) ^ 2 := by omega
    rw [hy]; exact_mod_cast h7
  have hexpn : Real.exp (-(1 / 2)) ^ n = Real.exp (-(n / 2 : ℝ)) := by rw [← Real.exp_nat_mul]; congr 1; ring
  rw [hexpn, mul_add, add_mul B₁ B₂]
  refine add_le_add ?_ ?_
  · rw [Real.rpow_def_of_pos hp', ← Real.exp_add, hB₁, ← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    have h3 : Real.log (1 - p) = -l := by rw [hl, neg_neg]
    have hcl : 0 < c * l := by positivity
    have h4 : c * l * y ^ 2 ≤ c * l * 2 ^ k := mul_le_mul_of_nonneg_left h1 hcl.le
    have h5 : (|v| + 1) * y - c * l * y ^ 2 ≤ (|v| + 1) ^ 2 / (4 * (c * l)) := by
      rw [le_div_iff₀ (by positivity)]
      nlinarith [sq_nonneg (|v| + 1 - 2 * (c * l) * y)]
    have h6 : v * (n + 1) ≤ |v| * y := by
      refine (mul_le_mul_of_nonneg_right (le_abs_self v) (by positivity)).trans (mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg v))
    rw [h3]
    nlinarith
  · have h3 : ((2 : ℝ) ^ k) ^ m ≤ 2 ^ m * w ^ (2 * m) * Real.exp (y / 2) := by
      calc ((2 : ℝ) ^ k) ^ m ≤ (2 * y ^ 2) ^ m := Real.rpow_le_rpow (by positivity) h2 hm
        _ = 2 ^ m * y ^ (2 * m) := by
            rw [Real.mul_rpow two_pos.le (by positivity), ← Real.rpow_natCast y 2, ← Real.rpow_mul hy0.le]; norm_num
        _ ≤ 2 ^ m * (w * Real.exp (y / w)) ^ (2 * m) := by
            refine mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hy0.le ?_ (by positivity)) (by positivity)
            have := Real.add_one_le_exp (y / w)
            calc y = w * (y / w) := by field_simp
              _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) hw0.le
        _ = 2 ^ m * w ^ (2 * m) * Real.exp (y / w * (2 * m)) := by
            rw [Real.mul_rpow hw0.le (Real.exp_pos _).le, ← Real.exp_mul]; ring
        _ ≤ _ := by
            refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by positivity)
            rw [div_mul_eq_mul_div, div_le_div_iff₀ hw0 two_pos]
            nlinarith
    calc _ ≤ Real.exp (v * (n + 1)) * (C * Real.exp (-((v + 1) * n)) * (2 ^ m * w ^ (2 * m) * Real.exp (y / 2))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h3 (by positivity)) (Real.exp_pos _).le
      _ = C * (2 ^ m * w ^ (2 * m)) * Real.exp (v * (n + 1) + -((v + 1) * n) + y / 2) := by rw [Real.exp_add, Real.exp_add]; ring
      _ = C * (2 ^ m * w ^ (2 * m)) * Real.exp (v + 1 + -(n / 2)) := by congr 2; rw [hy]; ring
      _ = _ := by rw [hB₂, Real.exp_add, Real.exp_add]; ring

/-- A negative moment from the tail at `e^{-n}`. -/
theorem lintegral_rpow_neg_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {M : Ω → ℝ≥0∞} (hM : Measurable M)
    (h0 : ∀ ω, M ω ≠ 0) {v B ρ : ℝ} (hv : 0 < v) (hB : 0 < B) (hρ : 0 < ρ) (hρ1 : ρ < 1)
    (h : ∀ n : ℕ, ENNReal.ofReal (Real.exp (v * (n + 1))) * P {ω | M ω ≤ ENNReal.ofReal (Real.exp (-n))} ≤ ENNReal.ofReal (B * ρ ^ n)) :
    ∫⁻ ω, M ω ^ (-v) ∂P ≤ ENNReal.ofReal (1 + B * (1 - ρ)⁻¹) := by
  let E : ℕ → Set Ω := fun n => {ω | M ω ≤ ENNReal.ofReal (Real.exp (-n))}
  have hE : ∀ n, MeasurableSet (E n) := fun n => measurableSet_le hM measurable_const
  have hpt : ∀ ω, M ω ^ (-v) ≤ 1 + ∑' n : ℕ, ENNReal.ofReal (Real.exp (v * (n + 1))) * (E n).indicator 1 ω := fun ω => by
    rcases le_total 1 (M ω) with h1 | h1
    · refine le_trans ?_ le_self_add
      rw [ENNReal.rpow_neg]
      exact ENNReal.inv_le_one.2 (ENNReal.one_le_rpow h1 hv)
    · refine le_trans ?_ le_add_self
      have ht : M ω ≠ ∞ := (h1.trans_lt ENNReal.one_lt_top).ne
      set x := (M ω).toReal with hx
      have hx0 : 0 < x := ENNReal.toReal_pos (h0 ω) ht
      have hx1 : x ≤ 1 := ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using h1)
      have hMx : M ω = ENNReal.ofReal x := (ENNReal.ofReal_toReal ht).symm
      have hlog : 0 ≤ -Real.log x := neg_nonneg.2 (Real.log_nonpos hx0.le hx1)
      set n := ⌊-Real.log x⌋₊ with hn
      have h2 : (n : ℝ) ≤ -Real.log x := Nat.floor_le hlog
      have h3 : -Real.log x < n + 1 := Nat.lt_floor_add_one _
      have hω : ω ∈ E n := by
        change M ω ≤ _
        rw [hMx]
        refine ENNReal.ofReal_le_ofReal ?_
        rw [← Real.exp_log hx0]; exact Real.exp_le_exp.2 (by linarith)
      refine le_trans ?_ (ENNReal.le_tsum n)
      rw [indicator_of_mem hω, Pi.one_apply, mul_one, hMx, ENNReal.ofReal_rpow_of_pos hx0, Real.rpow_def_of_pos hx0]
      refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)
      nlinarith
  have hind : ∀ n : ℕ, Measurable fun ω => ENNReal.ofReal (Real.exp (v * (n + 1))) * (E n).indicator 1 ω := fun n =>
    (measurable_one.indicator (hE n)).const_mul _
  refine (lintegral_mono hpt).trans ?_
  rw [lintegral_add_left measurable_const, lintegral_tsum fun n => (hind n).aemeasurable, lintegral_const, measure_univ, mul_one,
    ENNReal.ofReal_add zero_le_one (mul_nonneg hB.le (inv_nonneg.2 (by linarith))), ENNReal.ofReal_one]
  refine add_le_add le_rfl ?_
  have hs := summable_geometric_of_lt_one hρ.le hρ1
  rw [← tsum_geometric_of_lt_one hρ.le hρ1, ← tsum_mul_left, ENNReal.ofReal_tsum_of_nonneg (fun n => by positivity) (hs.mul_left B)]
  refine ENNReal.tsum_le_tsum fun n => ?_
  rw [lintegral_const_mul _ (measurable_one.indicator (hE n)), lintegral_indicator_one (hE n)]
  exact h n

theorem massB_ne_zero [NeZero d] {K : NoiseKernel d} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} (S : Setup K P) (b : ℝ) {r t : ℝ} (hrt : r ≤ t)
    (ν : Measure (Space d)) [IsProbabilityMeasure ν] (ω : Ω) : massB S b r t ν ω ≠ 0 := by
  have hm : Measurable fun x => wB S b r t x ω := (measurable_wB S b hrt).comp (measurable_const.prodMk measurable_id)
  intro h0
  obtain ⟨x, hx⟩ := ((lintegral_eq_zero_iff hm).1 h0).exists
  exact (ENNReal.ofReal_pos.2 (Real.exp_pos _)).ne' hx

/-- **Lemma 16.17** for all probability measures with the spread condition. -/
theorem negative_moments_general [NeZero d] (K : NoiseKernel d) {I : Finset (Fin d)} (hI : I.Nonempty) {b : ℝ} (hb : 0 ≤ b)
    (hb2 : b ^ 2 < 2 * I.card) {A : ℝ} (hA : 1 ≤ A) {v : ℝ} (hv : 0 < v) :
    ∃ C : ℝ, 0 < C ∧ ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} (S : Setup K P) (t : ℝ), 0 ≤ t → ∀ (ν : Measure (Space d))
      [IsProbabilityMeasure ν], SpreadB I A 0 t ν → ν (cbox 0 A)ᶜ = 0 → ∫⁻ ω, massB S b 0 t ν ω ^ (-v) ∂P ≤ ENNReal.ofReal C := by
  obtain ⟨c, p, C, m, hc, hp, hp1, hC, hm, h⟩ := exists_tail K I hI hb hb2 hA hv
  obtain ⟨B, hB, hn⟩ := exists_numeric (v := v) hc hp hp1 hC hm
  have hρ1 : Real.exp (-(1 / 2)) < 1 := Real.exp_lt_one_iff.2 (by norm_num)
  refine ⟨1 + B * (1 - Real.exp (-(1 / 2)))⁻¹, add_pos one_pos (mul_pos hB (inv_pos.2 (by linarith))), fun {Ω _ P} S t ht ν _ hν hsupp => ?_⟩
  have := S.isProbabilityMeasure
  refine lintegral_rpow_neg_le (measurable_massB S b ht ν) (massB_ne_zero S b ht ν) hv hB (Real.exp_pos _) hρ1 fun n => ?_
  obtain ⟨k, hk⟩ := hn n
  refine (mul_le_mul' le_rfl (h S t ht ν hν hsupp n k)).trans ?_
  have hp' : 0 < 1 - p := by linarith
  rw [← ENNReal.ofReal_add (Real.rpow_nonneg hp'.le _) (by positivity), ← ENNReal.ofReal_mul (Real.exp_pos _).le]
  exact ENNReal.ofReal_le_ofReal hk

set_option linter.unusedVariables false in
/-- **Lemma 16.17** (`lem:neggen`). -/
theorem tilted_mass_negative_moments [NeZero d] (hd : 3 ≤ d) (K : NoiseKernel d) {I : Finset (Fin d)} (hI : I.Nonempty) {b : ℝ} (hb : 0 ≤ b)
    (hb2 : b ^ 2 < 2 * I.card) {A : ℝ} (hA : 1 ≤ A) {v : ℝ} (hv : 0 < v) :
    ∃ C : ℝ, 0 < C ∧ ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} (S : Setup K P) (t : ℝ≥0) (ν : Measure (Space d)),
      IsSpread I A t ν → ν (cbox 0 A)ᶜ = 0 → ∫⁻ ω, S.massM b t ν ω ^ (-v) ∂P ≤ ENNReal.ofReal C := by
  obtain ⟨C, hC, h⟩ := negative_moments_general K hI hb hb2 hA hv
  refine ⟨C, hC, fun {Ω _ P} S t ν hν hsupp => ?_⟩
  have := hν.isProbabilityMeasure
  have h1 := h S t t.2 ν (fun a ϱ hϱ => by rw [Real.rpow_zero, one_mul]; exact hν.le_side a ϱ hϱ) hsupp
  refine le_trans (le_of_eq (lintegral_congr fun ω => ?_)) h1
  simp only [Setup.massM, massB, wB, sub_zero]

end NonposCharge.Proofs
