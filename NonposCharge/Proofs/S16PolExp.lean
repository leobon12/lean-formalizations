import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Probability.Independence.Basic
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Tools for Lemmas 16.12 and 16.13

* `lintegral_exp_le_tsum`: exponential moments from tail bounds at the integers.
* `exists_exp_moment_sq`, `exists_exp_moment_log`: the tails `C e^{-c v²}` and `C exp(-c v²/log(v+2))` give all exponential moments, with constants which depend on the tail only.
* `gaussian_lower_tail`: `P[Z ≤ -x] ≤ (√v/x) e^{-x²/(2v)}`, with the factor in front.
* `indepFun_regroup`: `(Z,Φ) ⫫ T` and `Φ ⫫ Z` give `Z ⫫ (Φ,T)`.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal NNReal

namespace NonposCharge.Proofs

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

theorem lintegral_exp_le_tsum [IsProbabilityMeasure P] {A : Ω → ℝ} (hA : Measurable A) {q : ℝ} (hq : 0 ≤ q) {τ : ℕ → ℝ}
    (h : ∀ n : ℕ, P {ω | (n : ℝ) < A ω} ≤ ENNReal.ofReal (τ n)) :
    ∫⁻ ω, ENNReal.ofReal (Real.exp (q * A ω)) ∂P ≤ 1 + ∑' n : ℕ, ENNReal.ofReal (Real.exp (q * (n + 1)) * τ n) := by
  have hm : ∀ n : ℕ, MeasurableSet {ω | (n : ℝ) < A ω} := fun n => measurableSet_lt measurable_const hA
  have key : ∀ ω, ENNReal.ofReal (Real.exp (q * A ω)) ≤
      1 + ∑' n : ℕ, {ω | (n : ℝ) < A ω}.indicator (fun _ => ENNReal.ofReal (Real.exp (q * (n + 1)))) ω := fun ω => by
    rcases le_or_gt (A ω) 0 with h0 | h0
    · refine le_add_right ?_
      rw [← ENNReal.ofReal_one]
      exact ENNReal.ofReal_le_ofReal (Real.exp_le_one_iff.2 (mul_nonpos_of_nonneg_of_nonpos hq h0))
    · obtain ⟨n, hn⟩ : ∃ n : ℕ, ⌈A ω⌉₊ = n + 1 := Nat.exists_eq_succ_of_ne_zero (Nat.ceil_pos.2 h0).ne'
      have h1 : (n : ℝ) < A ω := Nat.lt_ceil.1 (by omega)
      have h2 : A ω ≤ n + 1 := by have := Nat.le_ceil (A ω); rw [hn] at this; exact_mod_cast this
      refine le_add_left (le_trans ?_ (ENNReal.le_tsum n))
      rw [indicator_of_mem (show ω ∈ {ω | (n : ℝ) < A ω} from h1)]
      exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left h2 hq))
  refine (lintegral_mono key).trans ?_
  rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one,
    lintegral_tsum fun n => (measurable_const.indicator (hm n)).aemeasurable]
  refine add_le_add le_rfl (ENNReal.tsum_le_tsum fun n => ?_)
  rw [lintegral_indicator_const (hm n), ENNReal.ofReal_mul (Real.exp_pos _).le]
  exact mul_le_mul' le_rfl (h n)

theorem exists_bound_of_summable {q : ℝ} {τ : ℕ → ℝ} (hτ : ∀ n, 0 ≤ τ n) (hs : Summable fun n : ℕ => Real.exp (q * (n + 1)) * τ n) :
    ∃ C : ℝ, 0 < C ∧ 1 + ∑' n : ℕ, ENNReal.ofReal (Real.exp (q * (n + 1)) * τ n) ≤ ENNReal.ofReal C := by
  have h0 : ∀ n : ℕ, 0 ≤ Real.exp (q * (n + 1)) * τ n := fun n => mul_nonneg (Real.exp_pos _).le (hτ n)
  refine ⟨1 + ∑' n : ℕ, Real.exp (q * (n + 1)) * τ n, add_pos_of_pos_of_nonneg one_pos (tsum_nonneg h0), ?_⟩
  rw [ENNReal.ofReal_add zero_le_one (tsum_nonneg h0), ENNReal.ofReal_one, ENNReal.ofReal_tsum_of_nonneg h0 hs]

/-- Eventually `q (n+1) - c n²/log(n+2) ≤ -n`. -/
theorem summable_exp_log {c : ℝ} (hc : 0 < c) (C q : ℝ) :
    Summable fun n : ℕ => Real.exp (q * (n + 1)) * (C * Real.exp (-c * (n : ℝ) ^ 2 / Real.log (n + 2))) := by
  have hg : Summable fun n : ℕ => |C| * Real.exp (|q|) * Real.exp (-(n : ℝ)) :=
    Real.summable_exp_neg_nat.mul_left _
  refine Summable.of_norm_bounded_eventually_nat hg ?_
  have hδ : 0 < c / (2 * (|q| + 1)) := by positivity
  have h1 := (Real.isLittleO_log_id_atTop.bound hδ)
  have h2 : Tendsto (fun n : ℕ => (n : ℝ) + 2) atTop atTop := tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  filter_upwards [h2.eventually h1, eventually_ge_atTop 2] with n hn hn2
  have hn2' : (2 : ℝ) ≤ n := by exact_mod_cast hn2
  have hl : 0 < Real.log (n + 2) := Real.log_pos (by linarith)
  simp only [id, Real.norm_eq_abs, abs_of_pos hl, abs_of_pos (show (0 : ℝ) < n + 2 by linarith)] at hn
  have h3 : Real.log (n + 2) * (|q| + 1) ≤ c * n := by
    calc _ ≤ c / (2 * (|q| + 1)) * (n + 2) * (|q| + 1) := by gcongr
      _ = c * ((n + 2) / 2) := by field_simp
      _ ≤ c * n := by gcongr; linarith
  have h4 : (|q| + 1) * n ≤ c * (n : ℝ) ^ 2 / Real.log (n + 2) := by
    rw [le_div_iff₀ hl]; nlinarith
  rw [norm_mul, norm_mul, Real.norm_of_nonneg (Real.exp_pos _).le, Real.norm_of_nonneg (Real.exp_pos _).le, Real.norm_eq_abs, mul_left_comm,
    mul_assoc, ← Real.exp_add, ← Real.exp_add]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (abs_nonneg _)
  have h5 : q * (n + 1) ≤ |q| * (n + 1) := mul_le_mul_of_nonneg_right (le_abs_self q) (by positivity)
  have h6 : -c * (n : ℝ) ^ 2 / Real.log (n + 2) = -(c * (n : ℝ) ^ 2 / Real.log (n + 2)) := by ring
  rw [h6]
  linarith

theorem exists_exp_moment_log {c : ℝ} (hc : 0 < c) {C : ℝ} (hC : 0 < C) {q : ℝ} (hq : 0 ≤ q) :
    ∃ C' : ℝ, 0 < C' ∧ ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {A : Ω → ℝ}, Measurable A →
      (∀ v : ℝ, 0 ≤ v → P {ω | v < A ω} ≤ ENNReal.ofReal (C * Real.exp (-c * v ^ 2 / Real.log (v + 2)))) →
        ∫⁻ ω, ENNReal.ofReal (Real.exp (q * A ω)) ∂P ≤ ENNReal.ofReal C' := by
  obtain ⟨C', hC', h⟩ := exists_bound_of_summable (fun n => by positivity) (summable_exp_log hc C q)
  exact ⟨C', hC', fun hA ht => (lintegral_exp_le_tsum hA hq fun n => ht n (Nat.cast_nonneg n)).trans h⟩

/-- The Gaussian tail is smaller than the previous one, up to constants. -/
theorem exists_exp_moment_sq {c : ℝ} (hc : 0 < c) {C : ℝ} (hC : 0 < C) {q : ℝ} (hq : 0 ≤ q) :
    ∃ C' : ℝ, 0 < C' ∧ ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {A : Ω → ℝ}, Measurable A →
      (∀ v : ℝ, 0 ≤ v → P {ω | v < A ω} ≤ ENNReal.ofReal (C * Real.exp (-c * v ^ 2))) →
        ∫⁻ ω, ENNReal.ofReal (Real.exp (q * A ω)) ∂P ≤ ENNReal.ofReal C' := by
  have hl : 0 < Real.log 2 := Real.log_pos one_lt_two
  obtain ⟨C', hC', h⟩ := exists_exp_moment_log (c := c * Real.log 2) (by positivity) hC hq
  refine ⟨C', hC', fun hA ht => h hA fun v hv => (ht v hv).trans (ENNReal.ofReal_le_ofReal ?_)⟩
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hC.le
  have h2 : Real.log 2 ≤ Real.log (v + 2) := Real.log_le_log two_pos (by linarith)
  rw [le_div_iff₀ (hl.trans_le h2)]
  nlinarith [mul_le_mul_of_nonneg_left h2 (show 0 ≤ c * v ^ 2 by positivity)]

/-- `P[Z ≤ -x] ≤ (√v/x) e^{-x²/(2v)}` for a centered Gaussian variable with variance `v`. -/
theorem gaussian_lower_tail {v : ℝ≥0} (hv : v ≠ 0) {x : ℝ} (hx : 0 < x) :
    gaussianReal 0 v (Iic (-x)) ≤ ENNReal.ofReal (√v / x * Real.exp (-x ^ 2 / (2 * v))) := by
  have hv0 : (0 : ℝ) < v := by exact_mod_cast pos_iff_ne_zero.2 hv
  have hsymm : gaussianReal 0 v (Iic (-x)) = gaussianReal 0 v (Ici x) := by
    have h := gaussianReal_map_neg (μ := 0) (v := v)
    rw [neg_zero] at h
    conv_rhs => rw [← h, Measure.map_apply measurable_neg measurableSet_Ici]
    congr 1
    ext y
    simp only [mem_Iic, mem_preimage, mem_Ici]
    exact le_neg
  set F : ℝ → ℝ := fun y => -(v / x) * gaussianPDFReal 0 v y with hF
  have hd : ∀ y ∈ Ici x, HasDerivAt F (y / x * gaussianPDFReal 0 v y) y := fun y _ => by
    have h1 : HasDerivAt (fun y : ℝ => -(y - 0) ^ 2 / (2 * (v : ℝ))) (-y / v) y := by
      have := (((hasDerivAt_id y).sub_const 0).pow 2).neg.div_const (2 * (v : ℝ))
      refine this.congr_deriv ?_
      simp only [id, sub_zero]; field_simp; norm_num
    have h2 := ((h1.exp).const_mul ((√(2 * Real.pi * v))⁻¹)).const_mul (-((v : ℝ) / x))
    refine h2.congr_deriv ?_
    rw [gaussianPDFReal]
    field_simp
  have hlim : Tendsto F atTop (𝓝 0) := by
    have h1 : Tendsto (fun y : ℝ => -(y - 0) ^ 2 / (2 * (v : ℝ))) atTop atBot := by
      have := ((tendsto_pow_atTop (α := ℝ) two_ne_zero).atTop_div_const (show (0 : ℝ) < 2 * v by positivity))
      refine (tendsto_neg_atTop_atBot.comp this).congr fun y => ?_
      simp only [Function.comp, sub_zero]; ring
    have h2 := ((Real.tendsto_exp_atBot.comp h1).const_mul ((√(2 * Real.pi * v))⁻¹)).const_mul (-((v : ℝ) / x))
    rw [mul_zero, mul_zero] at h2
    exact h2
  have hpos : ∀ y ∈ Ioi x, 0 ≤ y / x * gaussianPDFReal 0 v y := fun y hy =>
    mul_nonneg (div_nonneg (hx.le.trans (mem_Ioi.1 hy).le) hx.le) (gaussianPDFReal_nonneg _ _ _)
  have hint : IntegrableOn (fun y => y / x * gaussianPDFReal 0 v y) (Ioi x) := integrableOn_Ioi_deriv_of_nonneg' hd hpos hlim
  have hval : ∫ y in Ioi x, y / x * gaussianPDFReal 0 v y = v / x * gaussianPDFReal 0 v x := by
    rw [integral_Ioi_of_hasDerivAt_of_tendsto' hd hint hlim, hF]; ring
  rw [hsymm, gaussianReal_apply 0 hv, setLIntegral_congr Ioi_ae_eq_Ici.symm]
  calc ∫⁻ y in Ioi x, gaussianPDF 0 v y ≤ ∫⁻ y in Ioi x, ENNReal.ofReal (y / x * gaussianPDFReal 0 v y) := by
        refine setLIntegral_mono' measurableSet_Ioi fun y hy => ENNReal.ofReal_le_ofReal ?_
        refine le_mul_of_one_le_left (gaussianPDFReal_nonneg _ _ _) ?_
        rw [one_le_div hx]; exact (mem_Ioi.1 hy).le
    _ = ENNReal.ofReal (v / x * gaussianPDFReal 0 v x) := by
        rw [← hval, ofReal_integral_eq_lintegral_ofReal hint ((ae_restrict_iff' measurableSet_Ioi).2 (ae_of_all _ hpos))]
    _ ≤ _ := by
        refine ENNReal.ofReal_le_ofReal ?_
        simp only [gaussianPDFReal, sub_zero]
        rw [← mul_assoc]
        refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
        rw [div_mul_eq_mul_div]
        refine div_le_div_of_nonneg_right ?_ hx.le
        have h1 : √(v : ℝ) ≤ √(2 * Real.pi * v) := Real.sqrt_le_sqrt (by nlinarith [Real.pi_gt_three])
        have h2 : 0 < √(v : ℝ) := Real.sqrt_pos.2 hv0
        rw [← div_eq_mul_inv, div_le_iff₀ (h2.trans_le h1)]
        calc (v : ℝ) = √v * √v := (Real.mul_self_sqrt hv0.le).symm
          _ ≤ _ := by gcongr

/-- `(Z,Φ) ⫫ T` and `Φ ⫫ Z` give `Z ⫫ (Φ,T)`. -/
theorem indepFun_regroup [IsProbabilityMeasure P] {α β γ : Type*} [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ]
    {Z : Ω → α} {Φ : Ω → β} {T : Ω → γ} (hZ : Measurable Z) (hΦ : Measurable Φ) (hT : Measurable T)
    (h1 : IndepFun (fun ω => (Z ω, Φ ω)) T P) (h2 : IndepFun Φ Z P) : IndepFun Z (fun ω => (Φ ω, T ω)) P := by
  have := (Measure.isProbabilityMeasure_map_iff (μ := P) hZ.aemeasurable).2 inferInstance
  have := (Measure.isProbabilityMeasure_map_iff (μ := P) hΦ.aemeasurable).2 inferInstance
  have := (Measure.isProbabilityMeasure_map_iff (μ := P) hT.aemeasurable).2 inferInstance
  have h3 : IndepFun Φ T P := h1.comp (φ := Prod.snd) (ψ := id) measurable_snd measurable_id
  rw [indepFun_iff_map_prod_eq_prod_map_map (hZ.prodMk hΦ).aemeasurable hT.aemeasurable,
    (indepFun_iff_map_prod_eq_prod_map_map hZ.aemeasurable hΦ.aemeasurable).1 h2.symm] at h1
  rw [indepFun_iff_map_prod_eq_prod_map_map hZ.aemeasurable (hΦ.prodMk hT).aemeasurable,
    (indepFun_iff_map_prod_eq_prod_map_map hΦ.aemeasurable hT.aemeasurable).1 h3]
  have h4 := (measurePreserving_prodAssoc (P.map Z) (P.map Φ) (P.map T)).map_eq
  rw [← h4, ← h1, Measure.map_map MeasurableEquiv.prodAssoc.measurable ((hZ.prodMk hΦ).prodMk hT)]
  rfl

end NonposCharge.Proofs
