import PositiveQMetric.Metric.Weighted
import Mathlib.MeasureTheory.Integral.MeanInequalities

/-!
# Fine one-box moments from the actual Weyl deletion

SV-14.10, opening of the proof of Lemma 13.7, text lines 3027–3052; the full moment
inputs are Theorem 11.1(2)–(3), lines 2074–2120, and their canonical transfers
(SV-13.3). Smooth deletion uses Lemma 12.15 and Proposition 12.16,
lines 2553–2615. Gaussian exponential envelopes are Lemma 2.5, line 421.

The distances below are the shared `ExtMetric.weightedDistOn` and actual
internal distances. The closed-constrained crossing is their literal infimum
between its prescribed two boundary sets. Cauchy–Schwarz uses full moments at
twice the desired order. No independence or positive point moment for a
competing metric is assumed. Local fine kernels and conditional replicas are
the separate input Proposition 12.17 (SV-12.16–17), lines 2621–2658.
-/

set_option autoImplicit false
noncomputable section

open Set MeasureTheory
open scoped ENNReal NNReal

namespace PositiveQMetric.S14

variable {Ω X : Type*} [MeasurableSpace Ω]

private theorem exp_factor_normalization (b h : ℝ) (c Y : ℝ≥0∞)
    (hc : c ≠ ⊤) :
    ENNReal.ofReal (Real.exp (b + h)) * (Y / (c * ENNReal.ofReal (Real.exp h))) =
      ENNReal.ofReal (Real.exp b) * (Y / c) := by
  have h0 : ENNReal.ofReal (Real.exp h) ≠ 0 :=
    (ENNReal.ofReal_pos.mpr (Real.exp_pos h)).ne'
  rw [Real.exp_add, ENNReal.ofReal_mul (Real.exp_pos b).le,
    div_eq_mul_inv, ENNReal.mul_inv (.inr ENNReal.ofReal_ne_top) (.inl hc)]
  calc
    _ = ENNReal.ofReal (Real.exp b) * (Y * c⁻¹) *
        (ENNReal.ofReal (Real.exp h) * (ENNReal.ofReal (Real.exp h))⁻¹) := by ac_rfl
    _ = _ := by rw [ENNReal.mul_inv_cancel h0 ENNReal.ofReal_ne_top, mul_one]; rfl

/-- The literal upper comparison for an actual fine internal point distance.
The real `h` is the full-field average at the normalization scale. -/
theorem fine_point_normalized_le (D : ExtMetric X) (ξ : ℝ) (G : X → ℝ)
    (U : Set X) (u v : U) (b h : ℝ) (c : ℝ≥0∞) (hc : c ≠ ⊤)
    (hG : ∀ x ∈ U, -(ξ * G x) ≤ b) :
    D.weightedDistOn (fun x => Real.exp (-(ξ * G x))) U (u, v) / c ≤
      ENNReal.ofReal (Real.exp (b + ξ * h)) *
        (D.internal U (u, v) / (c * ENNReal.ofReal (Real.exp (ξ * h)))) := by
  rw [exp_factor_normalization b (ξ * h) c _ hc]
  have hbound : D.weightedDistOn (fun x => Real.exp (-(ξ * G x))) U (u, v) ≤
      ENNReal.ofReal (Real.exp b) * D.internal U (u, v) := by
    rw [← D.weightedDistOn_const U (Real.exp_pos b) u v]
    exact D.weightedDistOn_mono_weight U (fun x hx => Real.exp_le_exp.mpr (hG x hx)) _
  exact (ENNReal.div_le_div hbound le_rfl).trans_eq (by
    simp only [div_eq_mul_inv, mul_assoc])

/-- Cauchy–Schwarz transfer of a moment through a random exponential factor.
The right side contains no mixed expectation and needs no independence. -/
theorem moment_transfer_exp_factor (μ : Measure Ω) (F Y : Ω → ℝ≥0∞)
    (B : Ω → ℝ) {p : ℝ} (hp : 0 ≤ p)
    (hF : AEMeasurable F μ) (hB : AEMeasurable B μ)
    (hdom : ∀ᵐ ω ∂μ, Y ω ≤ ENNReal.ofReal (Real.exp (B ω)) * F ω) :
    (∫⁻ ω, Y ω ^ p ∂μ) ≤
      (∫⁻ ω, F ω ^ (2 * p) ∂μ) ^ (1 / (2 : ℝ)) *
        (∫⁻ ω, ENNReal.ofReal (Real.exp ((2 * p) * B ω)) ∂μ) ^ (1 / (2 : ℝ)) := by
  have hpow : ∀ b : ℝ, ENNReal.ofReal (Real.exp b) ^ p =
      ENNReal.ofReal (Real.exp (p * b)) := by
    intro b
    rw [ENNReal.ofReal_rpow_of_nonneg (Real.exp_pos b).le hp, ← Real.exp_mul]
    congr 2
    ring
  have hFp : AEMeasurable (fun ω => F ω ^ p) μ := hF.pow_const p
  have hBp : AEMeasurable (fun ω => ENNReal.ofReal (Real.exp (p * B ω))) μ :=
    (Real.measurable_exp.comp_aemeasurable (hB.const_mul p)).ennreal_ofReal
  calc
    _ ≤ ∫⁻ ω, F ω ^ p * ENNReal.ofReal (Real.exp (p * B ω)) ∂μ := by
      apply lintegral_mono_ae
      filter_upwards [hdom] with ω hω
      calc Y ω ^ p ≤ (ENNReal.ofReal (Real.exp (B ω)) * F ω) ^ p :=
          ENNReal.rpow_le_rpow hω hp
        _ = _ := by rw [ENNReal.mul_rpow_of_nonneg _ _ hp, hpow, mul_comm]
    _ ≤ (∫⁻ ω, (F ω ^ p) ^ (2 : ℝ) ∂μ) ^ (1 / (2 : ℝ)) *
        (∫⁻ ω, ENNReal.ofReal (Real.exp (p * B ω)) ^ (2 : ℝ) ∂μ) ^
          (1 / (2 : ℝ)) := by
      exact ENNReal.lintegral_mul_le_Lp_mul_Lq μ
        (Real.holderConjugate_iff.mpr (by norm_num)) hFp hBp
    _ = _ := by
      congr 2
      · congr 1
        funext ω
        rw [← ENNReal.rpow_mul]
        congr 1
        ring
      · congr 1
        funext ω
        rw [ENNReal.ofReal_rpow_of_nonneg (Real.exp_pos _).le (by norm_num),
          ← Real.exp_mul]
        congr 2
        ring

/-- Oscillation on the actual buffer gives the exponential envelope. The pinning
scalar may be dependent on every variable appearing here. -/
theorem fine_point_coarse_le (D : ExtMetric X) {ξ : ℝ} (hξ : 0 ≤ ξ)
    (G : X → ℝ) (U : Set X) (u v : U) (g O h : ℝ)
    (c : ℝ≥0∞) (hc : c ≠ ⊤)
    (hG : ∀ x ∈ U, |G x - g| ≤ O) :
    D.weightedDistOn (fun x => Real.exp (-(ξ * G x))) U (u, v) / c ≤
      ENNReal.ofReal (Real.exp (ξ * (h - g + O))) *
        (D.internal U (u, v) / (c * ENNReal.ofReal (Real.exp (ξ * h)))) := by
  have heq : -(ξ * (g - O)) + ξ * h = ξ * (h - g + O) := by ring
  rw [← heq]
  apply fine_point_normalized_le D ξ G U u v _ h c hc
  intro x hx
  have hlo := (abs_le.mp (hG x hx)).1
  nlinarith [mul_nonneg hξ (show 0 ≤ G x - g + O by linarith)]

/-- SV-14.10 positive point-moment transfer. `Cfull` is the full normalized
moment bound of order `2*p`, and `Cgauss` is the exponential moment of the
coarse oscillation plus the average increment at that same order. -/
theorem fine_weightedDistOn_moment_bound (μ : Measure Ω) (D : Ω → ExtMetric X)
    {ξ p : ℝ} (hξ : 0 ≤ ξ) (hp : 0 ≤ p)
    (G : Ω → X → ℝ) (U : Set X) (u v : U) (g O h : Ω → ℝ)
    (c : ℝ≥0∞) (hc : c ≠ ⊤) (Cfull Cgauss : ℝ≥0)
    (hG : ∀ᵐ ω ∂μ, ∀ x ∈ U, |G ω x - g ω| ≤ O ω)
    (hF : AEMeasurable (fun ω => (D ω).internal U (u, v) /
      (c * ENNReal.ofReal (Real.exp (ξ * h ω)))) μ)
    (hB : AEMeasurable (fun ω => ξ * (h ω - g ω + O ω)) μ)
    (hfull : (∫⁻ ω, ((D ω).internal U (u, v) /
      (c * ENNReal.ofReal (Real.exp (ξ * h ω)))) ^ (2 * p) ∂μ) ≤ Cfull)
    (hgauss : (∫⁻ ω, ENNReal.ofReal
      (Real.exp ((2 * p) * (ξ * (h ω - g ω + O ω)))) ∂μ) ≤ Cgauss) :
    (∫⁻ ω, ((D ω).weightedDistOn (fun x => Real.exp (-(ξ * G ω x))) U (u, v) /
      c) ^ p ∂μ) ≤ (Cfull : ℝ≥0∞) ^ (1 / (2 : ℝ)) *
        (Cgauss : ℝ≥0∞) ^ (1 / (2 : ℝ)) := by
  have hdom : ∀ᵐ ω ∂μ,
      (D ω).weightedDistOn (fun x => Real.exp (-(ξ * G ω x))) U (u, v) / c ≤
        ENNReal.ofReal (Real.exp (ξ * (h ω - g ω + O ω))) *
          ((D ω).internal U (u, v) / (c * ENNReal.ofReal (Real.exp (ξ * h ω)))) := by
    filter_upwards [hG] with ω hω
    exact fine_point_coarse_le (D ω) hξ (G ω) U u v _ _ _ c hc hω
  exact (moment_transfer_exp_factor μ _ _ _ hp hF hB hdom).trans
    (mul_le_mul' (ENNReal.rpow_le_rpow hfull (by norm_num))
      (ENNReal.rpow_le_rpow hgauss (by norm_num)))

/-- The closed-constrained or open-buffer crossing is the existing actual
`internalSetDist`; weighting compares every competing path before the infimum.
The statement includes empty families and infinite distances. -/
theorem fine_crossing_lower_bound (D : ExtMetric X) (ξ : ℝ) (G : X → ℝ)
    (hcont : Continuous ((fun x => Real.exp (-(ξ * G x))) ∘ D.val))
    (U : Set X) (A B : Set U) (a : ℝ)
    (hG : ∀ x ∈ U, a ≤ -(ξ * G x)) :
    ENNReal.ofReal (Real.exp a) * D.internalSetDist U A B ≤
      (D.weighted (fun x => Real.exp (-(ξ * G x))) hcont
        (fun _x => Real.exp_pos _)).internalSetDist U A B := by
  have ha0 : ENNReal.ofReal (Real.exp a) ≠ 0 :=
    (ENNReal.ofReal_pos.mpr (Real.exp_pos a)).ne'
  simp only [ExtMetric.internalSetDist,
    ENNReal.mul_iInf_of_ne ha0 ENNReal.ofReal_ne_top]
  apply iInf_mono
  intro x
  apply iInf_mono
  intro hx
  apply iInf_mono
  intro y
  apply iInf_mono
  intro hy
  rw [D.internal_weighted]
  rw [← D.weightedDistOn_const U (Real.exp_pos a) x y]
  exact D.weightedDistOn_mono_weight U
    (fun z hz => Real.exp_le_exp.mpr (hG z hz)) _

private theorem exp_inverse_factor_normalization (a h : ℝ) (c Y : ℝ≥0∞) :
    c / (ENNReal.ofReal (Real.exp a) * Y) =
      ENNReal.ofReal (Real.exp (-a - h)) *
        ((c * ENNReal.ofReal (Real.exp h)) / Y) := by
  have ha0 : ENNReal.ofReal (Real.exp a) ≠ 0 :=
    (ENNReal.ofReal_pos.mpr (Real.exp_pos a)).ne'
  have hinv : (ENNReal.ofReal (Real.exp a))⁻¹ = ENNReal.ofReal (Real.exp (-a)) := by
    rw [Real.exp_neg, ENNReal.ofReal_inv_of_pos (Real.exp_pos a)]
  rw [div_eq_mul_inv, ENNReal.mul_inv (.inl ha0) (.inl ENNReal.ofReal_ne_top), hinv]
  calc
    _ = ENNReal.ofReal (Real.exp (-a)) * (c / Y) := by
      simp only [div_eq_mul_inv]; ac_rfl
    _ = (ENNReal.ofReal (Real.exp (-a - h)) * ENNReal.ofReal (Real.exp h)) *
        (c / Y) := by
      rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add,
        show -a - h + h = -a by ring]
    _ = _ := by simp only [div_eq_mul_inv]; ac_rfl

/-- The inverse normalized actual crossing has a coarse exponential envelope.
The same argument applies to D and E and uses only inverse full moments. -/
theorem fine_inverse_crossing_coarse_le (D : ExtMetric X) {ξ : ℝ} (hξ : 0 ≤ ξ)
    (G : X → ℝ)
    (hcont : Continuous ((fun x => Real.exp (-(ξ * G x))) ∘ D.val))
    (U : Set X) (A B : Set U) (g O h : ℝ) (c : ℝ≥0∞)
    (hG : ∀ x ∈ U, |G x - g| ≤ O) :
    c / (D.weighted (fun x => Real.exp (-(ξ * G x))) hcont
      (fun _x => Real.exp_pos _)).internalSetDist U A B ≤
      ENNReal.ofReal (Real.exp (ξ * (g - h + O))) *
        ((c * ENNReal.ofReal (Real.exp (ξ * h))) / D.internalSetDist U A B) := by
  have hlo : ∀ x ∈ U, -(ξ * (g + O)) ≤ -(ξ * G x) := by
    intro x hx
    have hhi := (abs_le.mp (hG x hx)).2
    nlinarith [mul_nonneg hξ (show 0 ≤ g + O - G x by linarith)]
  calc
    _ ≤ c / (ENNReal.ofReal (Real.exp (-(ξ * (g + O)))) *
        D.internalSetDist U A B) := ENNReal.div_le_div le_rfl
          (fine_crossing_lower_bound D ξ G hcont U A B _ hlo)
    _ = _ := by
      rw [exp_inverse_factor_normalization (-(ξ * (g + O))) (ξ * h)]
      congr 2
      congr 1
      ring

/-- The positive point bound is a bound for the actual fine weighted metric's
internal distance, by the already proved weighted internal identity. -/
theorem fine_point_moment_bound (μ : Measure Ω) (D : Ω → ExtMetric X)
    {ξ p : ℝ} (hξ : 0 ≤ ξ) (hp : 0 ≤ p)
    (G : Ω → X → ℝ)
    (hcont : ∀ ω, Continuous ((fun x => Real.exp (-(ξ * G ω x))) ∘ (D ω).val))
    (U : Set X) (u v : U) (g O h : Ω → ℝ)
    (c : ℝ≥0∞) (hc : c ≠ ⊤) (Cfull Cgauss : ℝ≥0)
    (hG : ∀ᵐ ω ∂μ, ∀ x ∈ U, |G ω x - g ω| ≤ O ω)
    (hF : AEMeasurable (fun ω => (D ω).internal U (u, v) /
      (c * ENNReal.ofReal (Real.exp (ξ * h ω)))) μ)
    (hB : AEMeasurable (fun ω => ξ * (h ω - g ω + O ω)) μ)
    (hfull : (∫⁻ ω, ((D ω).internal U (u, v) /
      (c * ENNReal.ofReal (Real.exp (ξ * h ω)))) ^ (2 * p) ∂μ) ≤ Cfull)
    (hgauss : (∫⁻ ω, ENNReal.ofReal
      (Real.exp ((2 * p) * (ξ * (h ω - g ω + O ω)))) ∂μ) ≤ Cgauss) :
    (∫⁻ ω, (((D ω).weighted (fun x => Real.exp (-(ξ * G ω x))) (hcont ω)
      (fun _x => Real.exp_pos _)).internal U (u, v) / c) ^ p ∂μ) ≤
        (Cfull : ℝ≥0∞) ^ (1 / (2 : ℝ)) *
          (Cgauss : ℝ≥0∞) ^ (1 / (2 : ℝ)) := by
  simpa only [ExtMetric.internal_weighted] using
    fine_weightedDistOn_moment_bound μ D hξ hp G U u v g O h c hc
      Cfull Cgauss hG hF hB hfull hgauss

/-- SV-14.10 inverse shell-crossing moment transfer, for either canonical
metric or a strong competitor. It consumes a full inverse moment of order
`2*a`, never a positive point moment. -/
theorem fine_inverse_crossing_moment_bound (μ : Measure Ω) (D : Ω → ExtMetric X)
    {ξ a : ℝ} (hξ : 0 ≤ ξ) (ha : 0 ≤ a)
    (G : Ω → X → ℝ)
    (hcont : ∀ ω, Continuous ((fun x => Real.exp (-(ξ * G ω x))) ∘ (D ω).val))
    (U : Set X) (A B : Set U) (g O h : Ω → ℝ)
    (c : ℝ≥0∞) (Cfull Cgauss : ℝ≥0)
    (hG : ∀ᵐ ω ∂μ, ∀ x ∈ U, |G ω x - g ω| ≤ O ω)
    (hF : AEMeasurable (fun ω =>
      (c * ENNReal.ofReal (Real.exp (ξ * h ω))) / (D ω).internalSetDist U A B) μ)
    (hB : AEMeasurable (fun ω => ξ * (g ω - h ω + O ω)) μ)
    (hfull : (∫⁻ ω, ((c * ENNReal.ofReal (Real.exp (ξ * h ω))) /
      (D ω).internalSetDist U A B) ^ (2 * a) ∂μ) ≤ Cfull)
    (hgauss : (∫⁻ ω, ENNReal.ofReal
      (Real.exp ((2 * a) * (ξ * (g ω - h ω + O ω)))) ∂μ) ≤ Cgauss) :
    (∫⁻ ω, (c / ((D ω).weighted (fun x => Real.exp (-(ξ * G ω x))) (hcont ω)
      (fun _x => Real.exp_pos _)).internalSetDist U A B) ^ a ∂μ) ≤
        (Cfull : ℝ≥0∞) ^ (1 / (2 : ℝ)) *
          (Cgauss : ℝ≥0∞) ^ (1 / (2 : ℝ)) := by
  have hdom : ∀ᵐ ω ∂μ,
      c / ((D ω).weighted (fun x => Real.exp (-(ξ * G ω x))) (hcont ω)
        (fun _x => Real.exp_pos _)).internalSetDist U A B ≤
        ENNReal.ofReal (Real.exp (ξ * (g ω - h ω + O ω))) *
          ((c * ENNReal.ofReal (Real.exp (ξ * h ω))) / (D ω).internalSetDist U A B) := by
    filter_upwards [hG] with ω hω
    exact fine_inverse_crossing_coarse_le (D ω) hξ (G ω) (hcont ω) U A B
      _ _ _ c hω
  exact (moment_transfer_exp_factor μ _ _ _ ha hF hB hdom).trans
    (mul_le_mul' (ENNReal.rpow_le_rpow hfull (by norm_num))
      (ENNReal.rpow_le_rpow hgauss (by norm_num)))

/-- The average-increment and oscillation exponential moments combine without
independence. For the transfer above take `t=2*p*ξ` or `t=2*a*ξ`; hence separate
Gaussian exponential estimates at order `2*t` suffice. -/
theorem coarse_exponential_sum_moment_bound (μ : Measure Ω) (δ O : Ω → ℝ)
    (t : ℝ) (hδ : AEMeasurable δ μ) (hO : AEMeasurable O μ)
    (Cδ CO : ℝ≥0)
    (hδmom : (∫⁻ ω, ENNReal.ofReal (Real.exp ((2 * t) * δ ω)) ∂μ) ≤ Cδ)
    (hOmom : (∫⁻ ω, ENNReal.ofReal (Real.exp ((2 * t) * O ω)) ∂μ) ≤ CO) :
    (∫⁻ ω, ENNReal.ofReal (Real.exp (t * (δ ω + O ω))) ∂μ) ≤
      (Cδ : ℝ≥0∞) ^ (1 / (2 : ℝ)) * (CO : ℝ≥0∞) ^ (1 / (2 : ℝ)) := by
  have hδexp : AEMeasurable (fun ω => ENNReal.ofReal (Real.exp (t * δ ω))) μ :=
    (Real.measurable_exp.comp_aemeasurable (hδ.const_mul t)).ennreal_ofReal
  have hOexp : AEMeasurable (fun ω => ENNReal.ofReal (Real.exp (t * O ω))) μ :=
    (Real.measurable_exp.comp_aemeasurable (hO.const_mul t)).ennreal_ofReal
  have hexp : ∀ b : ℝ, ENNReal.ofReal (Real.exp (t * b)) ^ (2 : ℝ) =
      ENNReal.ofReal (Real.exp ((2 * t) * b)) := by
    intro b
    rw [ENNReal.ofReal_rpow_of_nonneg (Real.exp_pos _).le (by norm_num),
      ← Real.exp_mul]
    congr 2
    ring
  calc
    _ = ∫⁻ ω, ENNReal.ofReal (Real.exp (t * δ ω)) *
        ENNReal.ofReal (Real.exp (t * O ω)) ∂μ := by
      apply lintegral_congr
      intro ω
      rw [mul_add, Real.exp_add, ENNReal.ofReal_mul (Real.exp_pos _).le]
    _ ≤ (∫⁻ ω, ENNReal.ofReal (Real.exp (t * δ ω)) ^ (2 : ℝ) ∂μ) ^
        (1 / (2 : ℝ)) *
        (∫⁻ ω, ENNReal.ofReal (Real.exp (t * O ω)) ^ (2 : ℝ) ∂μ) ^
          (1 / (2 : ℝ)) :=
      ENNReal.lintegral_mul_le_Lp_mul_Lq μ
        (Real.holderConjugate_iff.mpr (by norm_num)) hδexp hOexp
    _ = (∫⁻ ω, ENNReal.ofReal (Real.exp ((2 * t) * δ ω)) ∂μ) ^
        (1 / (2 : ℝ)) *
        (∫⁻ ω, ENNReal.ofReal (Real.exp ((2 * t) * O ω)) ∂μ) ^
          (1 / (2 : ℝ)) := by simp only [hexp]
    _ ≤ _ := mul_le_mul' (ENNReal.rpow_le_rpow hδmom (by norm_num))
      (ENNReal.rpow_le_rpow hOmom (by norm_num))

/-- Uniform deterministic bounds produced by the transfer are finite. Since
`Cfull,Cgauss` do not depend on the scale or center, neither does this bound. -/
theorem fine_moment_constant_lt_top (Cfull Cgauss : ℝ≥0) :
    (Cfull : ℝ≥0∞) ^ (1 / (2 : ℝ)) * (Cgauss : ℝ≥0∞) ^ (1 / (2 : ℝ)) < ⊤ := by
  exact ENNReal.mul_lt_top
    (ENNReal.rpow_lt_top_of_nonneg (by norm_num) ENNReal.coe_ne_top)
    (ENNReal.rpow_lt_top_of_nonneg (by norm_num) ENNReal.coe_ne_top)

end PositiveQMetric.S14

#print axioms PositiveQMetric.S14.fine_point_moment_bound
#print axioms PositiveQMetric.S14.fine_inverse_crossing_moment_bound
#print axioms PositiveQMetric.S14.fine_moment_constant_lt_top

#print axioms PositiveQMetric.S14.coarse_exponential_sum_moment_bound
