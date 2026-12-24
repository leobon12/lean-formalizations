import AlmostSureLFPP.SkelC1
import NonposCharge.Proofs.S02BandNoise
import NonposCharge.Proofs.S02PinTail

/-!
# Step J8, first part: the vectors of the field with spectral density `s`

One white noise `W` on `L²(ℝ × ℝ^d)` is enough: `N(x) = W(u_x)` with `u_x(t,ζ) = 1_{[0,1]}(t) √s(ζ) (cos + sin)(2π⟨ζ,x⟩)`.
Because `s` is even, `⟨u_x,u_y⟩ = ∫ s(ζ) cos(2π⟨ζ,x-y⟩) dζ` (`inner_vec`). With `M = ∫ (1+|ζ|)² s`: `|u_0|² ≤ M`, `|u_x - u_y|² ≤ (2π)² M |x-y|²`.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology Set
open PositiveQMetric NonposCharge
open AlmostSureLFPP.Skel
open HigherDimLFPP.DGZ (cbox)
open scoped ENNReal NNReal

namespace AlmostSureLFPP.Spc

variable {d : ℕ} {s : Space d → ℝ}

/-- the phase `2π⟨ζ,x⟩` -/
def ph (x ζ : Space d) : ℝ := 2 * Real.pi * inner ℝ ζ x

theorem ph_sub (x y ζ : Space d) : ph (x - y) ζ = ph x ζ - ph y ζ := by simp only [ph, inner_sub_right]; ring
theorem ph_add (x y ζ : Space d) : ph (x + y) ζ = ph x ζ + ph y ζ := by simp only [ph, inner_add_right]; ring
theorem ph_neg (x ζ : Space d) : ph x (-ζ) = -ph x ζ := by simp only [ph, inner_neg_left]; ring
theorem continuous_ph (x : Space d) : Continuous (ph x) := by unfold ph; fun_prop

theorem abs_ph_le (x ζ : Space d) : |ph x ζ| ≤ 2 * Real.pi * (‖ζ‖ * ‖x‖) := by
  rw [ph, abs_mul, abs_of_pos Real.two_pi_pos]
  exact mul_le_mul_of_nonneg_left (abs_real_inner_le_norm ζ x) Real.two_pi_pos.le

/-- the mass `∫ (1+|ζ|)² s` -/
def mass (s : Space d → ℝ) : ℝ := ∫ ζ, (1 + ‖ζ‖) ^ 2 * s ζ

theorem mass_nonneg (hs : IsSpec s) : 0 ≤ mass s := integral_nonneg fun ζ => mul_nonneg (sq_nonneg _) (hs.nonneg ζ)

theorem aesm (hs : IsSpec s) : AEStronglyMeasurable s volume := by
  have h1 : Continuous fun ζ : Space d => ((1 + ‖ζ‖) ^ 2)⁻¹ :=
    Continuous.inv₀ (by fun_prop) fun ζ => by positivity
  refine (h1.aestronglyMeasurable.mul hs.integrable.aestronglyMeasurable).congr (ae_of_all _ fun ζ => ?_)
  have : (1 + ‖ζ‖) ^ 2 ≠ 0 := by positivity
  simp only [Pi.mul_apply]
  field_simp

theorem le_weight (hs : IsSpec s) (ζ : Space d) : s ζ ≤ (1 + ‖ζ‖) ^ 2 * s ζ :=
  le_mul_of_one_le_left (hs.nonneg ζ) (by nlinarith [norm_nonneg ζ])

theorem integrable (hs : IsSpec s) : Integrable s :=
  hs.integrable.mono' (aesm hs) (ae_of_all _ fun ζ => by rw [Real.norm_of_nonneg (hs.nonneg ζ)]; exact le_weight hs ζ)

theorem integrable_mul (hs : IsSpec s) {f : Space d → ℝ} (hf : Continuous f) {C : ℝ} (hC : ∀ ζ, |f ζ| ≤ C) : Integrable fun ζ => s ζ * f ζ :=
  (integrable hs).mul_bdd hf.aestronglyMeasurable (ae_of_all _ hC)

theorem cosT_eq (x : Space d) : cosT s x = ∫ ζ, s ζ * Real.cos (ph x ζ) := rfl

/-- the odd part vanishes -/
theorem integral_sin (hs : IsSpec s) (x : Space d) : ∫ ζ, s ζ * Real.sin (ph x ζ) = 0 := by
  have h := integral_neg_eq_self (fun ζ => s ζ * Real.sin (ph x ζ)) (volume : Measure (Space d))
  simp only [hs.even, ph_neg, Real.sin_neg, mul_neg, integral_neg] at h
  linarith

/-- the function `cos + sin` of the phase -/
def cas (x ζ : Space d) : ℝ := Real.cos (ph x ζ) + Real.sin (ph x ζ)

theorem continuous_cas (x : Space d) : Continuous (cas x) :=
  (Real.continuous_cos.comp (continuous_ph x)).add (Real.continuous_sin.comp (continuous_ph x))

theorem abs_cas_le (x ζ : Space d) : |cas x ζ| ≤ 2 := by
  have := abs_add_le (Real.cos (ph x ζ)) (Real.sin (ph x ζ))
  have h1 := Real.abs_cos_le_one (ph x ζ)
  have h2 := Real.abs_sin_le_one (ph x ζ)
  unfold cas; linarith

theorem cas_mul_cas (x y ζ : Space d) : cas x ζ * cas y ζ = Real.cos (ph (x - y) ζ) + Real.sin (ph (x + y) ζ) := by
  rw [cas, cas, ph_sub, ph_add, Real.cos_sub, Real.sin_add]; ring

/-- **the Gram matrix in the variable `ζ`** -/
theorem integral_cas (hs : IsSpec s) (x y : Space d) : ∫ ζ, s ζ * (cas x ζ * cas y ζ) = cosT s (x - y) := by
  have h1 : Integrable fun ζ => s ζ * Real.cos (ph (x - y) ζ) := integrable_mul hs (Real.continuous_cos.comp (continuous_ph _)) fun ζ => Real.abs_cos_le_one _
  have h2 : Integrable fun ζ => s ζ * Real.sin (ph (x + y) ζ) := integrable_mul hs (Real.continuous_sin.comp (continuous_ph _)) fun ζ => Real.abs_sin_le_one _
  simp only [cas_mul_cas, mul_add]
  rw [integral_add h1 h2, integral_sin hs, add_zero, cosT_eq]

/-! ### The vectors -/

/-- the indicator of `[0,1]` -/
def chi : ℝ → ℝ := (Icc (0 : ℝ) 1).indicator 1

theorem chi_mul_chi (t : ℝ) : chi t * chi t = chi t := by
  by_cases h : t ∈ Icc (0 : ℝ) 1 <;> simp [chi, h]

theorem integral_chi : ∫ t, chi t = 1 := by
  rw [chi, integral_indicator_one measurableSet_Icc]; simp

theorem integrable_chi : Integrable chi := (integrable_indicator_iff measurableSet_Icc).2 (by simp [Pi.one_def])

/-- the function `u_x` -/
def ufun (s : Space d → ℝ) (x : Space d) (p : ℝ × Space d) : ℝ := chi p.1 * (√(s p.2) * cas x p.2)

theorem ufun_mul (hs : IsSpec s) (x y : Space d) (p : ℝ × Space d) : ufun s x p * ufun s y p = chi p.1 * (s p.2 * (cas x p.2 * cas y p.2)) := by
  have h := Real.mul_self_sqrt (hs.nonneg p.2)
  calc _ = (chi p.1 * chi p.1) * ((√(s p.2) * √(s p.2)) * (cas x p.2 * cas y p.2)) := by unfold ufun; ring
    _ = _ := by rw [chi_mul_chi, h]

theorem memLp_ufun (hs : IsSpec s) (x : Space d) : MemLp (ufun s x) 2 (volume : Measure (ℝ × Space d)) := by
  have hm : AEStronglyMeasurable (ufun s x) (volume : Measure (ℝ × Space d)) := by
    refine (integrable_chi.aestronglyMeasurable.comp_fst (ν := (volume : Measure (Space d)))).mul ?_
    exact ((Real.continuous_sqrt.comp_aestronglyMeasurable (aesm hs)).mul (continuous_cas x).aestronglyMeasurable).comp_snd (μ := (volume : Measure ℝ))
  refine (memLp_two_iff_integrable_sq hm).2 ?_
  have h2 : Integrable fun ζ => s ζ * (cas x ζ * cas x ζ) := integrable_mul hs ((continuous_cas x).mul (continuous_cas x)) (C := 2 * 2) fun ζ => by
    rw [abs_mul]; exact mul_le_mul (abs_cas_le x ζ) (abs_cas_le x ζ) (abs_nonneg _) zero_le_two
  refine (integrable_chi.mul_prod h2).congr (ae_of_all _ fun p => ?_)
  simp only [sq, ufun_mul hs]

/-- the vector `u_x ∈ L²(ℝ × ℝ^d)` -/
def vec (hs : IsSpec s) (x : Space d) : WhiteNoiseIndex d := (memLp_ufun hs x).toLp

theorem inner_vec (hs : IsSpec s) (x y : Space d) : inner ℝ (vec hs x) (vec hs y) = cosT s (x - y) := by
  rw [L2.inner_def]
  have h : (fun p => inner ℝ (vec hs x p) (vec hs y p)) =ᵐ[(volume : Measure (ℝ × Space d))] fun p => chi p.1 * (s p.2 * (cas x p.2 * cas y p.2)) := by
    filter_upwards [(memLp_ufun hs x).coeFn_toLp, (memLp_ufun hs y).coeFn_toLp] with p h1 h2
    rw [vec, vec, h1, h2, ← ufun_mul hs]
    simp [mul_comm]
  rw [integral_congr_ae h]
  refine (integral_prod_mul chi fun ζ => s ζ * (cas x ζ * cas y ζ)).trans ?_
  rw [integral_chi, one_mul, integral_cas hs]

theorem cosT_zero_le (hs : IsSpec s) : cosT s 0 ≤ mass s := by
  rw [cosT_eq]
  refine integral_mono (integrable_mul hs (Real.continuous_cos.comp (continuous_ph _)) fun ζ => Real.abs_cos_le_one _) hs.integrable fun ζ => ?_
  exact (mul_le_of_le_one_right (hs.nonneg ζ) (Real.cos_le_one _)).trans (le_weight hs ζ)

theorem norm_vec_sq_le (hs : IsSpec s) (x : Space d) : ‖vec hs x‖ ^ 2 ≤ mass s := by
  rw [← real_inner_self_eq_norm_sq, inner_vec, sub_self]; exact cosT_zero_le hs

theorem norm_vec_sub_sq_le (hs : IsSpec s) (x y : Space d) : ‖vec hs x - vec hs y‖ ^ 2 ≤ (2 * Real.pi) ^ 2 * mass s * ‖x - y‖ ^ 2 := by
  have h0 : ‖vec hs x - vec hs y‖ ^ 2 = 2 * (cosT s 0 - cosT s (x - y)) := by
    rw [norm_sub_sq_real, ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, inner_vec, inner_vec, inner_vec, sub_self, sub_self]; ring
  have hi : ∀ z : Space d, Integrable fun ζ => s ζ * Real.cos (ph z ζ) := fun z =>
    integrable_mul hs (Real.continuous_cos.comp (continuous_ph _)) fun ζ => Real.abs_cos_le_one _
  rw [h0, cosT_eq, cosT_eq, ← integral_sub (hi _) (hi _), ← integral_const_mul, mass, ← integral_const_mul, ← integral_mul_const]
  refine integral_mono (((hi _).sub (hi _)).const_mul _) ((hs.integrable.const_mul _).mul_const _) fun ζ => ?_
  have h1 := Real.one_sub_sq_div_two_le_cos (x := ph (x - y) ζ)
  have h2 : ph (0 : Space d) ζ = 0 := by simp [ph]
  have h3 : ph (x - y) ζ ^ 2 ≤ (2 * Real.pi * ((1 + ‖ζ‖) * ‖x - y‖)) ^ 2 := by
    rw [← sq_abs]
    refine pow_le_pow_left₀ (abs_nonneg _) ((abs_ph_le _ _).trans ?_) 2
    have := Real.two_pi_pos
    gcongr
    linarith
  simp only [h2, Real.cos_zero]
  have h4 := mul_le_mul_of_nonneg_left (show 2 * (1 - Real.cos (ph (x - y) ζ)) ≤ (2 * Real.pi * ((1 + ‖ζ‖) * ‖x - y‖)) ^ 2 by linarith) (hs.nonneg ζ)
  calc _ = s ζ * (2 * (1 - Real.cos (ph (x - y) ζ))) := by ring
    _ ≤ _ := h4
    _ = _ := by ring

/-- `x ↦ u_x` is Lipschitz with constant `2πm` if `M ≤ m²` -/
theorem norm_vec_sub_le (hs : IsSpec s) {m : ℝ} (hm : 0 ≤ m) (h : mass s ≤ m ^ 2) (x y : Space d) : ‖vec hs x - vec hs y‖ ≤ 2 * Real.pi * m * ‖x - y‖ := by
  refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
  refine (norm_vec_sub_sq_le hs x y).trans ?_
  calc _ ≤ (2 * Real.pi) ^ 2 * m ^ 2 * ‖x - y‖ ^ 2 := by gcongr
    _ = _ := by ring

theorem norm_vec_le (hs : IsSpec s) {m : ℝ} (hm : 0 ≤ m) (h : mass s ≤ m ^ 2) (x : Space d) : ‖vec hs x‖ ≤ 2 * Real.pi * m := by
  have h1 : ‖vec hs x‖ ≤ m := (abs_le_of_sq_le_sq' ((norm_vec_sq_le hs x).trans h) hm).2
  nlinarith [Real.pi_gt_three]

end AlmostSureLFPP.Spc
