import NonposCharge.Proofs.S03Rat
import NonposCharge.Proofs.S07LipKer

/-!
# Lemma 16.17 (`lem:neggen`), part 1: a two-point estimate

`E[w(x) (∫_B w dν)^δ]` for `w = exp{-b H_{r,t} - ½ b² (t-r) log 2}`, `0 < δ < 1`, when the scales above `σ ∈ [r,t]` are almost independent for `x` and
the points of `B`. Hölder's inequality with the weight `Z = exp{-b(1+δ) H_{r,σ}(x) - b H_{σ,t}(x)}` gives the optimal exponent; no conditional
expectations are used.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology Set
open PositiveQMetric HigherDimLQGMetric
open scoped NNReal ENNReal RealInnerProductSpace

namespace NonposCharge.Proofs

variable {d : ℕ} [NeZero d] {K : NoiseKernel d} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- `exp{-b H_{r,t}(x) - ½ b² (t-r) log 2}`. -/
def wB (S : Setup K P) (b r t : ℝ) (x : Space d) (ω : Ω) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.exp (-b * S.H r t x ω - 1 / 2 * b ^ 2 * (t - r) * Real.log 2))

/-- `∫ exp{-b H_{r,t} - ½ b² (t-r) log 2} dν`. -/
def massB (S : Setup K P) (b r t : ℝ) (ν : Measure (Space d)) (ω : Ω) : ℝ≥0∞ := ∫⁻ x, wB S b r t x ω ∂ν

theorem measurable_H_uncurry (S : Setup K P) {s t : ℝ} (hst : s ≤ t) :
    Measurable fun p : Ω × Space d => S.H s t p.2 p.1 :=
  (measurable_uncurry_of_continuous_of_measurable (S.continuous_H hst) fun x => S.measurable_H hst x).comp measurable_swap

theorem measurable_wB (S : Setup K P) (b : ℝ) {r t : ℝ} (hrt : r ≤ t) :
    Measurable fun p : Ω × Space d => wB S b r t p.2 p.1 :=
  (((measurable_H_uncurry S hrt).const_mul (-b)).sub_const _).exp.ennreal_ofReal

theorem measurable_massB (S : Setup K P) (b : ℝ) {r t : ℝ} (hrt : r ≤ t) (ν : Measure (Space d)) [SFinite ν] :
    Measurable (massB S b r t ν) := (measurable_wB S b hrt).lintegral_prod_right'

omit [NeZero d] in
/-- `E exp(∑ c_i W(f_i) - N) = exp(½ ‖∑ c_i f_i‖² - N)`. -/
theorem lintegral_exp_sum_W {W : WhiteNoiseIndex d → Ω → ℝ} (hW : IsWhiteNoise P W) {n : ℕ} (c : Fin n → ℝ) (f : Fin n → WhiteNoiseIndex d)
    (N : ℝ) : ∫⁻ ω, ENNReal.ofReal (Real.exp (∑ i, c i * W (f i) ω - N)) ∂P =
      ENNReal.ofReal (Real.exp (‖∑ i, c i • f i‖ ^ 2 / 2 - N)) := by
  have hc : (fun ω => ENNReal.ofReal (Real.exp (∑ i, c i * W (f i) ω - N))) =ᵐ[P]
      fun ω => ENNReal.ofReal (Real.exp (-N)) * ENNReal.ofReal (Real.exp (1 * W (∑ i, c i • f i) ω)) := by
    filter_upwards [hW.sum_smul_ae f c] with ω h
    rw [h, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
    congr 2; ring
  rw [lintegral_congr_ae hc, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    ← ofReal_integral_eq_lintegral_ofReal (HigherDimLFPP.Lower.integrable_exp_W hW _ 1) (ae_of_all _ fun _ => (Real.exp_pos _).le),
    HigherDimLFPP.Lower.integral_exp_W hW, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
  congr 2; ring

omit [NeZero d] in
theorem norm_bandKer_sq (K : NoiseKernel d) {s t : ℝ} (hst : s ≤ t) (x : Space d) :
    ⟪bandKer K s t x, bandKer K s t x⟫ = (t - s) * Real.log 2 := by
  rw [real_inner_self_eq_norm_sq, norm_bandKer K hst, Real.sq_sqrt (mul_nonneg (sub_nonneg.2 hst) (Real.log_nonneg one_le_two))]

/-- `E w(x) = 1`. -/
theorem lintegral_wB (S : Setup K P) (b : ℝ) {r t : ℝ} (hrt : r ≤ t) (x : Space d) : ∫⁻ ω, wB S b r t x ω ∂P = 1 := by
  have h := lintegral_exp_sum_W S.whiteNoise (fun _ : Fin 1 => -b) (fun _ => bandKer K r t x) (1 / 2 * b ^ 2 * (t - r) * Real.log 2)
  have hc : (fun ω => wB S b r t x ω) =ᵐ[P] fun ω => ENNReal.ofReal (Real.exp (∑ _i : Fin 1, -b * S.W (bandKer K r t x) ω -
      1 / 2 * b ^ 2 * (t - r) * Real.log 2)) := by
    filter_upwards [(S.band_le hrt).ae_eq x] with ω h
    rw [wB, h, Fin.sum_univ_one]
  rw [lintegral_congr_ae hc, h, Fin.sum_univ_one, ← real_inner_self_eq_norm_sq, inner_smul_left, inner_smul_right, norm_bandKer_sq K hrt]
  refine Eq.trans (b := ENNReal.ofReal (Real.exp 0)) ?_ (by simp)
  congr 2
  simp only [conj_trivial]; ring

/-- `E M(ν) = ν(ℝ^d)`. -/
theorem lintegral_massB (S : Setup K P) (b : ℝ) {r t : ℝ} (hrt : r ≤ t) (ν : Measure (Space d)) [SFinite ν] :
    ∫⁻ ω, massB S b r t ν ω ∂P = ν univ := by
  have := S.isProbabilityMeasure
  unfold massB
  rw [lintegral_lintegral_swap (measurable_wB S b hrt).aemeasurable]
  simp only [lintegral_wB S b hrt, lintegral_const, one_mul]

/-- The two-point estimate. `C₀` bounds the covariance of the scales in `(σ,t)`. -/
theorem lintegral_wB_mul_rpow_le (S : Setup K P) (b : ℝ) {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ < 1) {r σ t : ℝ} (hrσ : r ≤ σ) (hσt : σ ≤ t)
    (x : Space d) {B : Set (Space d)} (hB : MeasurableSet B) {C₀ : ℝ} (hC : ∀ y ∈ B, ⟪bandKer K σ t x, bandKer K σ t y⟫ ≤ C₀)
    (ν : Measure (Space d)) [IsFiniteMeasure ν] :
    ∫⁻ ω, wB S b r t x ω * (∫⁻ y in B, wB S b r t y ω ∂ν) ^ δ ∂P ≤
      ENNReal.ofReal (Real.exp (δ * (b ^ 2 * C₀) + 1 / 2 * b ^ 2 * ((σ - r) * Real.log 2) * (δ * (1 + δ)))) * ν B ^ δ := by
  have := S.isProbabilityMeasure
  have hrt := hrσ.trans hσt
  set L := Real.log 2 with hL
  have hL0 : 0 < L := Real.log_pos one_lt_two
  set N := 1 / 2 * b ^ 2 * (t - r) * L with hN
  let Z : Ω → ℝ≥0∞ := fun ω => ENNReal.ofReal (Real.exp (-(b * (1 + δ)) * S.H r σ x ω + -b * S.H σ t x ω - N))
  let G : Ω → Space d → ℝ≥0∞ := fun ω y => ENNReal.ofReal (Real.exp
    (-(b * δ) * S.H r σ x ω + -b * S.H σ t x ω + -b * S.H r σ y ω + -b * S.H σ t y ω - 2 * N))
  have hx1 := S.measurable_H hrσ x
  have hx2 := S.measurable_H hσt x
  have hy1 := measurable_H_uncurry S hrσ
  have hy2 := measurable_H_uncurry S hσt
  have hZm : Measurable Z := (((hx1.const_mul _).add (hx2.const_mul _)).sub_const _).exp.ennreal_ofReal
  have hGm : Measurable fun p : Ω × Space d => G p.1 p.2 :=
    (((((hx1.comp measurable_fst).const_mul _).add ((hx2.comp measurable_fst).const_mul _)).add (hy1.const_mul _)).add
      (hy2.const_mul _)).sub_const _ |>.exp.ennreal_ofReal
  have h12 : ∀ a b : Space d, ⟪bandKer K r σ a, bandKer K σ t b⟫ = 0 := fun a b => inner_bandKer_eq_zero K le_rfl a b
  have h21 : ∀ a b : Space d, ⟪bandKer K σ t a, bandKer K r σ b⟫ = 0 := fun a b => by rw [real_inner_comm]; exact h12 b a
  have hEZ : ∫⁻ ω, Z ω ∂P = ENNReal.ofReal (Real.exp (1 / 2 * b ^ 2 * ((σ - r) * L) * (δ ^ 2 + 2 * δ))) := by
    have h := lintegral_exp_sum_W S.whiteNoise ![-(b * (1 + δ)), -b] ![bandKer K r σ x, bandKer K σ t x] N
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at h
    have hc : Z =ᵐ[P] fun ω => ENNReal.ofReal (Real.exp (-(b * (1 + δ)) * S.W (bandKer K r σ x) ω + -b * S.W (bandKer K σ t x) ω - N)) := by
      filter_upwards [(S.band_le hrσ).ae_eq x, (S.band_le hσt).ae_eq x] with ω h1 h2
      simp only [Z, h1, h2]
    rw [lintegral_congr_ae hc, h, ← real_inner_self_eq_norm_sq]
    simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right, h12, h21, norm_bandKer_sq K hrσ, norm_bandKer_sq K hσt]
    congr 2; rw [hN]; ring
  have hEG : ∀ y ∈ B, ∫⁻ ω, G ω y ∂P ≤ ENNReal.ofReal (Real.exp (1 / 2 * b ^ 2 * ((σ - r) * L) * (δ ^ 2 + 2 * δ - 1) + b ^ 2 * C₀)) := fun y hy => by
    have h := lintegral_exp_sum_W S.whiteNoise ![-(b * δ), -b, -b, -b] ![bandKer K r σ x, bandKer K σ t x, bandKer K r σ y, bandKer K σ t y] (2 * N)
    simp only [Fin.sum_univ_four, Matrix.cons_val] at h
    have hc : (fun ω => G ω y) =ᵐ[P] fun ω => ENNReal.ofReal (Real.exp (-(b * δ) * S.W (bandKer K r σ x) ω + -b * S.W (bandKer K σ t x) ω +
        -b * S.W (bandKer K r σ y) ω + -b * S.W (bandKer K σ t y) ω - 2 * N)) := by
      filter_upwards [(S.band_le hrσ).ae_eq x, (S.band_le hσt).ae_eq x, (S.band_le hrσ).ae_eq y, (S.band_le hσt).ae_eq y] with ω h1 h2 h3 h4
      simp only [G, h1, h2, h3, h4]
    rw [lintegral_congr_ae hc, h, ← real_inner_self_eq_norm_sq]
    refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)
    have hcs : ⟪bandKer K r σ x, bandKer K r σ y⟫ ≤ (σ - r) * L := by
      refine (real_inner_le_norm _ _).trans (le_of_eq ?_)
      rw [norm_bandKer K hrσ, norm_bandKer K hrσ, Real.mul_self_sqrt (mul_nonneg (sub_nonneg.2 hrσ) hL0.le)]
    have e1 := real_inner_comm (bandKer K r σ x) (bandKer K r σ y)
    have e2 := real_inner_comm (bandKer K σ t x) (bandKer K σ t y)
    simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right, h12, h21, norm_bandKer_sq K hrσ, norm_bandKer_sq K hσt,
      e1, e2]
    have h1 := mul_le_mul_of_nonneg_left hcs (mul_nonneg (sq_nonneg b) hδ.le)
    have h2 := mul_le_mul_of_nonneg_left (hC y hy) (sq_nonneg b)
    rw [hN]
    nlinarith [h1, h2]
  have hpt : ∀ᵐ ω ∂P, wB S b r t x ω * (∫⁻ y in B, wB S b r t y ω ∂ν) ^ δ = Z ω ^ (1 - δ) * (∫⁻ y in B, G ω y ∂ν) ^ δ := by
    filter_upwards [ae_band_add S hrσ hσt] with ω h
    set c : ℝ := -(b * δ) * S.H r σ x ω + -b * S.H σ t x ω - N with hcdef
    have hG : ∀ y, G ω y = ENNReal.ofReal (Real.exp c) * wB S b r t y ω := fun y => by
      simp only [G, wB]
      rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add, h y]
      congr 2; rw [hcdef, hN]; ring
    simp only [hG]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ENNReal.mul_rpow_of_nonneg _ _ hδ.le, ← mul_assoc]
    congr 1
    simp only [Z, wB]
    rw [ENNReal.ofReal_rpow_of_pos (Real.exp_pos _), ENNReal.ofReal_rpow_of_pos (Real.exp_pos _), ← ENNReal.ofReal_mul (Real.rpow_nonneg (Real.exp_pos _).le _),
      ← Real.exp_mul, ← Real.exp_mul, ← Real.exp_add, h x]
    congr 2; rw [hcdef, hN]; ring
  rw [lintegral_congr_ae hpt]
  refine (ENNReal.lintegral_mul_norm_pow_le hZm.aemeasurable (hGm.lintegral_prod_right' (ν := ν.restrict B)).aemeasurable (sub_nonneg.2 hδ1.le) hδ.le
    (sub_add_cancel 1 δ)).trans ?_
  have hsw : ∫⁻ ω, ∫⁻ y in B, G ω y ∂ν ∂P ≤
      ENNReal.ofReal (Real.exp (1 / 2 * b ^ 2 * ((σ - r) * L) * (δ ^ 2 + 2 * δ - 1) + b ^ 2 * C₀)) * ν B := by
    rw [lintegral_lintegral_swap hGm.aemeasurable]
    exact (setLIntegral_mono' hB hEG).trans_eq (setLIntegral_const _ _)
  refine (mul_le_mul' le_rfl (ENNReal.rpow_le_rpow hsw hδ.le)).trans (le_of_eq ?_)
  rw [hEZ, ENNReal.mul_rpow_of_nonneg _ _ hδ.le, ← mul_assoc]
  congr 1
  rw [ENNReal.ofReal_rpow_of_pos (Real.exp_pos _), ENNReal.ofReal_rpow_of_pos (Real.exp_pos _), ← ENNReal.ofReal_mul (Real.rpow_nonneg (Real.exp_pos _).le _),
    ← Real.exp_mul, ← Real.exp_mul, ← Real.exp_add]
  congr 2; ring

omit [NeZero d] in
/-- `C_{σ,t}(x,y) ≤ log(4 R_K)` for `|x - y| ≥ 2^{-σ-1}`. -/
theorem inner_bandKer_le_log {R : ℝ} (hR : IsKernelRadius K R) {σ t : ℝ} (hσt : σ ≤ t) {x y : Space d} (h : (2 : ℝ) ^ (-σ) / 2 ≤ ‖x - y‖) :
    ⟪bandKer K σ t x, bandKer K σ t y⟫ ≤ Real.log (4 * R) := by
  have h0 := scale_pos (-σ)
  have hn : 0 < ‖x - y‖ := lt_of_lt_of_le (by positivity) h
  have h1 := covInt_le_log hR (norm_pos_iff.1 hn) (scale_pos (-t)) (scale_le hσt)
  rw [covInt_eq_inner K x y (scale_pos _) (scale_le hσt)] at h1
  have h2 : Real.log ((2 : ℝ) ^ (-σ) / ‖x - y‖) ≤ Real.log 2 :=
    Real.log_le_log (by positivity) ((div_le_iff₀ hn).2 (by linarith))
  have h3 : Real.log (4 * R) = Real.log (2 * R) + Real.log 2 := by
    rw [← Real.log_mul (by linarith [hR.1]) two_ne_zero]; congr 1; ring
  have h4 := max_le (Real.log_nonneg one_le_two) h2
  linarith

end NonposCharge.Proofs
