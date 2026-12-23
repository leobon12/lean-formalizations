import NonposCharge.Proofs.S16NegD
import PositiveQMetric.Prelim.E21SharpMoment

/-!
# Lemma 16.17 (`lem:neggen`), part 5: the tail

`P[M_t ≤ e^{-n}] ≤ (1-p)^{c 2^k} + C e^{-(v+1) n} 2^{m k}` for every `k`: the scales `(0,min(k,t))` are bounded by the supremum of the field, whose
exponential moments of all orders are at most `C 2^{C k}`. No concentration inequality is needed.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology Set
open PositiveQMetric HigherDimLQGMetric
open HigherDimLFPP.DGZ (cbox)
open scoped NNReal ENNReal RealInnerProductSpace

namespace NonposCharge.Proofs

variable {d : ℕ} [NeZero d]

/-- `sup_{C_A} |H_{0,r}|`. -/
def supH {K : NoiseKernel d} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} (S : Setup K P) (A r : ℝ) (ω : Ω) : ℝ :=
  ⨆ z : HigherDimLFPP.Osc.box (0 : Space d) A, |S.H 0 r z ω|

/-- Removal of the scales `(0,r)`. -/
theorem massB_ge {K : NoiseKernel d} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} (S : Setup K P) {b A r t : ℝ} (hb : 0 ≤ b) (hr : 0 ≤ r) (hrt : r ≤ t)
    (ν : Measure (Space d)) (hν : ν (cbox 0 A)ᶜ = 0) :
    ∀ᵐ ω ∂P, ENNReal.ofReal (Real.exp (-b * supH S A r ω - 1 / 2 * b ^ 2 * r * Real.log 2)) * massB S b r t ν ω ≤ massB S b 0 t ν ω := by
  filter_upwards [ae_band_add S hr hrt] with ω h
  rw [massB, massB, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono_ae ?_
  filter_upwards [mem_ae_iff.2 hν] with x hx
  have hsup : |S.H 0 r x ω| ≤ supH S A r ω :=
    HigherDimLFPP.Conc.abs_le_iSup_abs_of_isCompact (HigherDimLFPP.Osc.isCompact_box 0 A) (S.continuous_H hr ω) hx
  rw [wB, wB, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add, h x]
  refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)
  have := mul_le_mul_of_nonneg_left ((le_abs_self _).trans hsup) hb
  nlinarith

theorem massB_self {K : NoiseKernel d} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} (S : Setup K P) (b t : ℝ) (ν : Measure (Space d))
    [IsProbabilityMeasure ν] (ω : Ω) : massB S b t t ν ω = 1 := by
  simp [massB, wB, S.band_self]

theorem exists_tail (K : NoiseKernel d) (I : Finset (Fin d)) (hI : I.Nonempty) {b : ℝ} (hb0 : 0 ≤ b) (hb : b ^ 2 < 2 * I.card) {A : ℝ} (hA : 1 ≤ A)
    {v : ℝ} (hv : 0 < v) :
    ∃ c p C m : ℝ, 0 < c ∧ 0 < p ∧ p < 1 ∧ 0 < C ∧ 0 ≤ m ∧ ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} (S : Setup K P) (t : ℝ), 0 ≤ t →
      ∀ (ν : Measure (Space d)) [IsProbabilityMeasure ν], SpreadB I A 0 t ν → ν (cbox 0 A)ᶜ = 0 → ∀ n k : ℕ,
        P {ω | massB S b 0 t ν ω ≤ ENNReal.ofReal (Real.exp (-n))} ≤
          ENNReal.ofReal ((1 - p) ^ (c * 2 ^ k)) + ENNReal.ofReal (C * Real.exp (-((v + 1) * n)) * ((2 : ℝ) ^ k) ^ m) := by
  obtain ⟨c, p, hc, hc1, hp, hp1, hind⟩ := exists_indep_bound K I hI hb hA
  set q : ℝ := v + 1 with hq
  have hq0 : 0 < q := by linarith
  have hu : 0 < q * (b + 1) := by positivity
  obtain ⟨C₁, hC₁, hexp⟩ := sharp_field_exp_sup_abs K.2 (by linarith : (0 : ℝ) ≤ A) hu
  set s := I.card with hs
  set L := Real.log 2 with hL
  have hL0 : 0 < L := Real.log_pos one_lt_two
  refine ⟨c, p, Real.exp C₁ * c ^ (-q), q * (s + b ^ 2 / 2) + C₁, hc, hp, hp1, by positivity, by positivity,
    fun {Ω _ P} S t ht ν _ hν hsupp n k => ?_⟩
  have := S.isProbabilityMeasure
  have hDexp : (2 : ℝ) ^ k = Real.exp (k * L) := by rw [Real.exp_nat_mul, Real.exp_log two_pos]
  obtain ⟨r, hr0, hrt, hrk, hr⟩ : ∃ r : ℝ, 0 ≤ r ∧ r ≤ t ∧ r ≤ k ∧
      P {ω | massB S b r t ν ω < ENNReal.ofReal (c * (((2 : ℝ) ^ k)⁻¹) ^ s)} ≤ ENNReal.ofReal ((1 - p) ^ (c * 2 ^ k)) := by
    rcases le_total (k : ℝ) t with h | h
    · exact ⟨k, k.cast_nonneg, h, le_rfl, hind S t k h ν hν hsupp⟩
    · refine ⟨t, ht, le_rfl, h, ?_⟩
      have he : {ω | massB S b t t ν ω < ENNReal.ofReal (c * (((2 : ℝ) ^ k)⁻¹) ^ s)} = ∅ := by
        refine eq_empty_of_forall_notMem fun ω hω => ?_
        change massB S b t t ν ω < _ at hω
        rw [massB_self] at hω
        have h1 : (((2 : ℝ) ^ k)⁻¹) ^ s ≤ 1 := pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ (one_le_pow₀ one_le_two))
        have h2 : c * (((2 : ℝ) ^ k)⁻¹) ^ s ≤ 1 := (mul_le_mul hc1 h1 (by positivity) zero_le_one).trans_eq (one_mul 1)
        exact absurd hω (not_lt.2 (ENNReal.ofReal_le_one.2 h2))
      rw [he, measure_empty]; exact zero_le
  have hb' := S.band_le hr0
  rw [neg_zero, Real.rpow_zero] at hb'
  obtain ⟨hint, hle⟩ := hexp S.whiteNoise (scale_pos (-r)) (Real.rpow_le_one_of_one_le_of_nonpos one_le_two (by linarith)) hb' 0
  rw [show Real.log (1 / (2 : ℝ) ^ (-r)) = r * L by rw [one_div, Real.log_inv, Real.log_rpow two_pos]; ring] at hle
  set X : Ω → ℝ := fun ω => Real.exp (q * (b + 1) * supH S A r ω) with hX
  have hX' : ∫ ω, X ω ∂P ≤ Real.exp (C₁ * (k * L + 1)) := by
    refine hle.trans (Real.exp_le_exp.2 ?_)
    have := mul_le_mul_of_nonneg_right hrk hL0.le
    nlinarith
  set y : ℝ := Real.exp (q * n - (q * (s + b ^ 2 / 2)) * (k * L)) * c ^ q with hy
  have hy0 : 0 < y := by positivity
  have hmk : P {ω | y ≤ X ω} ≤ ENNReal.ofReal (Real.exp C₁ * c ^ (-q) * Real.exp (-(q * n)) * ((2 : ℝ) ^ k) ^ (q * (s + b ^ 2 / 2) + C₁)) := by
    have h1 := mul_meas_ge_le_integral_of_nonneg (μ := P) (ae_of_all _ fun ω => (Real.exp_pos _).le) hint y
    have h2 : P.real {ω | y ≤ X ω} ≤ Real.exp (C₁ * (k * L + 1)) / y := by
      rw [le_div_iff₀ hy0, mul_comm]; exact h1.trans hX'
    rw [← ENNReal.ofReal_toReal (measure_ne_top P {ω | y ≤ X ω})]
    refine ENNReal.ofReal_le_ofReal (h2.trans (le_of_eq ?_))
    rw [hy, hDexp, ← Real.exp_mul, Real.rpow_neg hc.le, div_eq_mul_inv, mul_inv, ← Real.exp_neg]
    have e : Real.exp C₁ * (c ^ q)⁻¹ * Real.exp (-(q * n)) * Real.exp (k * L * (q * (s + b ^ 2 / 2) + C₁)) =
        Real.exp (C₁ + -(q * n) + k * L * (q * (s + b ^ 2 / 2) + C₁)) * (c ^ q)⁻¹ := by
      rw [Real.exp_add, Real.exp_add]; ring
    rw [e, ← mul_assoc, ← Real.exp_add]
    congr 2; ring
  have hsub : ∀ᵐ ω ∂P, massB S b 0 t ν ω ≤ ENNReal.ofReal (Real.exp (-n)) →
      ω ∈ {ω | massB S b r t ν ω < ENNReal.ofReal (c * (((2 : ℝ) ^ k)⁻¹) ^ s)} ∪ {ω | y ≤ X ω} := by
    filter_upwards [massB_ge S (A := A) hb0 hr0 hrt ν hsupp] with ω h1 h2
    by_contra hcon
    rw [mem_union, not_or] at hcon
    obtain ⟨h3, h4⟩ := hcon
    refine h4 ?_
    have h3' : ENNReal.ofReal (c * (((2 : ℝ) ^ k)⁻¹) ^ s) ≤ massB S b r t ν ω := not_lt.1 h3
    have h5 := ((mul_le_mul' le_rfl h3').trans h1).trans h2
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ENNReal.ofReal_le_ofReal_iff (Real.exp_pos _).le] at h5
    have hsup0 : 0 ≤ supH S A r ω := Real.iSup_nonneg fun _ => abs_nonneg _
    have h6 : Real.exp (-b * supH S A r ω - 1 / 2 * b ^ 2 * r * L + Real.log c - s * (k * L)) ≤ Real.exp (-n) := by
      refine le_trans (le_of_eq ?_) h5
      rw [hDexp, ← Real.exp_neg, ← Real.exp_nat_mul, Real.exp_sub, Real.exp_add, Real.exp_log hc, mul_neg, Real.exp_neg (s * (k * L)),
        div_eq_mul_inv, mul_assoc]
    have h7 := Real.exp_le_exp.1 h6
    change y ≤ Real.exp (q * (b + 1) * supH S A r ω)
    rw [hy, Real.rpow_def_of_pos hc, ← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    have h8 := mul_le_mul_of_nonneg_right hrk hL0.le
    have h9 := mul_le_mul_of_nonneg_left h8 (show 0 ≤ 1 / 2 * b ^ 2 by positivity)
    have h10 : n - (s + b ^ 2 / 2) * (k * L) + Real.log c ≤ (b + 1) * supH S A r ω := by nlinarith
    have h11 := mul_le_mul_of_nonneg_left h10 hq0.le
    nlinarith
  calc _ ≤ P ({ω | massB S b r t ν ω < ENNReal.ofReal (c * (((2 : ℝ) ^ k)⁻¹) ^ s)} ∪ {ω | y ≤ X ω}) := measure_mono_ae hsub
    _ ≤ _ := (measure_union_le _ _).trans (add_le_add hr hmk)

end NonposCharge.Proofs
