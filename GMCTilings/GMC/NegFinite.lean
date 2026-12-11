import GMCTilings.GMC.Higher
import LQGMetric.Gaussian.ConcentrationLip
import LQGMetric.Gaussian.PittVector

/-!
# Lemma 4.E: the finite-dimensional step

For a standard Gaussian `ζ` in `E`, vectors `v_i`, weights `p_i ≥ 0`, and `w_i = p_i exp(⟨v_i,ζ⟩ - |v_i|²/2)`, `S = ∑ w_i`, the negative moments of `S` are bounded in terms of `∑ p_i` and the two
kernel sums `E₂`, `E₃` only: Paley–Zygmund and Markov give a good set `A`, Jensen's inequality gives `log S ≥ log(p/2) - c dist(·, A)`, and Gaussian concentration controls `dist(·, A)`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.unusedSectionVars false

open MeasureTheory ProbabilityTheory Filter Topology Set Metric
open scoped ENNReal RealInnerProductSpace NNReal

namespace GMCTilings

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E]
  [BorelSpace E] {ι : Type*} [Fintype ι]

/-- `E exp⟨a, ζ⟩ = exp(|a|²/2)`, and its integrability. -/
theorem integrable_exp_inner_stdGaussian (a : E) :
    Integrable (fun x => Real.exp ⟪a, x⟫) (stdGaussian E) := by
  have hF : LipschitzWith ‖a‖₊ fun x : E => ⟪a, x⟫ :=
    LipschitzWith.of_dist_le_mul fun x y => by
      rw [Real.dist_eq, ← inner_sub_right, dist_eq_norm, coe_nnnorm]
      exact abs_real_inner_le_norm _ _
  have h1 := LQGMetric.GaussConc.integrable_exp_of_lipschitz hF 1
  have h0 : ∫ y, ⟪a, y⟫ ∂(stdGaussian E) = 0 := by
    have h2 : Integrable (fun x : E => x) (stdGaussian E) := IsGaussian.integrable_id
    have := (innerSL ℝ a).integral_comp_comm h2
    simp only [innerSL_apply_apply] at this
    rw [this, integral_id_stdGaussian]
    simp
  simp only [h0, sub_zero, one_mul] at h1
  exact h1

/-- `E exp⟨a, ζ⟩ = exp(|a|²/2)`. -/
theorem integral_exp_inner_stdGaussian (a : E) : ∫ x, Real.exp ⟪a, x⟫ ∂(stdGaussian E) = Real.exp (‖a‖ ^ 2 / 2) := by
  set L : StrongDual ℝ E := innerSL ℝ a with hL
  have hG : IsGaussian (stdGaussian E) := inferInstance
  have hmap : (stdGaussian E).map L = gaussianReal (∫ x, L x ∂(stdGaussian E)) (Var[L; stdGaussian E]).toNNReal :=
    hG.map_eq_gaussianReal L
  have h0 : ∫ x, L x ∂(stdGaussian E) = 0 := by
    have h2 : Integrable (fun x : E => x) (stdGaussian E) := IsGaussian.integrable_id
    rw [L.integral_comp_comm h2, integral_id_stdGaussian]
    simp
  have hvar : Var[L; stdGaussian E] = ‖a‖ ^ 2 := by
    rw [variance_dual_stdGaussian, hL, innerSL_apply_norm]
  rw [h0, hvar] at hmap
  have h1 := congrFun (mgf_id_gaussianReal (μ := 0) (v := (‖a‖ ^ 2).toNNReal)) 1
  rw [← hmap] at h1
  unfold mgf at h1
  rw [integral_map L.continuous.aemeasurable (by fun_prop)] at h1
  simp only [id, one_mul, zero_mul, zero_add, one_pow] at h1
  rw [Real.coe_toNNReal _ (by positivity), mul_one] at h1
  exact h1

/-- The weights. -/
noncomputable def wf (v : ι → E) (p : ι → ℝ) (i : ι) (x : E) : ℝ := p i * Real.exp (⟪v i, x⟫ - ‖v i‖ ^ 2 / 2)

/-- The sum of the weights. -/
noncomputable def sf (v : ι → E) (p : ι → ℝ) (x : E) : ℝ := ∑ i, wf v p i x

/-- `|∑ w_i v_i|²`. -/
noncomputable def If (v : ι → E) (p : ι → ℝ) (x : E) : ℝ := ‖∑ i, wf v p i x • v i‖ ^ 2

/-- The kernel sum `E₂`. -/
noncomputable def e2f (v : ι → E) (p : ι → ℝ) : ℝ := ∑ i, ∑ j, p i * p j * Real.exp ⟪v i, v j⟫

/-- The kernel sum `E₃`. -/
noncomputable def e3f (v : ι → E) (p : ι → ℝ) : ℝ := ∑ i, ∑ j, p i * p j * (|⟪v i, v j⟫| * Real.exp ⟪v i, v j⟫)

theorem continuous_wf (v : ι → E) (p : ι → ℝ) (i : ι) : Continuous (wf v p i) := by
  unfold wf
  fun_prop

theorem continuous_sf (v : ι → E) (p : ι → ℝ) : Continuous (sf v p) := by
  unfold sf
  exact continuous_finsetSum _ fun i _ => continuous_wf v p i

theorem wf_nonneg {v : ι → E} {p : ι → ℝ} (hp : ∀ i, 0 ≤ p i) (i : ι) (x : E) : 0 ≤ wf v p i x :=
  mul_nonneg (hp i) (Real.exp_pos _).le

theorem sf_nonneg {v : ι → E} {p : ι → ℝ} (hp : ∀ i, 0 ≤ p i) (x : E) : 0 ≤ sf v p x :=
  Finset.sum_nonneg fun i _ => wf_nonneg hp i x

theorem wf_eq (v : ι → E) (p : ι → ℝ) (i : ι) (x : E) :
    wf v p i x = (p i * Real.exp (-(‖v i‖ ^ 2 / 2))) * Real.exp ⟪v i, x⟫ := by
  unfold wf
  rw [sub_eq_add_neg, Real.exp_add]
  ring

theorem integrable_wf (v : ι → E) (p : ι → ℝ) (i : ι) : Integrable (wf v p i) (stdGaussian E) := by
  have := (integrable_exp_inner_stdGaussian (v i)).const_mul (p i * Real.exp (-(‖v i‖ ^ 2 / 2)))
  exact this.congr (ae_of_all _ fun x => (wf_eq v p i x).symm)

theorem integral_wf (v : ι → E) (p : ι → ℝ) (i : ι) : ∫ x, wf v p i x ∂(stdGaussian E) = p i := by
  simp_rw [wf_eq]
  rw [integral_const_mul, integral_exp_inner_stdGaussian, mul_assoc, ← Real.exp_add]
  simp

theorem wf_mul_wf (v : ι → E) (p : ι → ℝ) (i j : ι) (x : E) :
    wf v p i x * wf v p j x = (p i * p j * Real.exp (-(‖v i‖ ^ 2 / 2) - ‖v j‖ ^ 2 / 2)) * Real.exp ⟪v i + v j, x⟫ := by
  unfold wf
  rw [inner_add_left, mul_assoc (p i * p j), ← Real.exp_add, mul_mul_mul_comm, ← Real.exp_add]
  congr 2
  ring

theorem integrable_wf_mul_wf (v : ι → E) (p : ι → ℝ) (i j : ι) :
    Integrable (fun x => wf v p i x * wf v p j x) (stdGaussian E) := by
  simp_rw [wf_mul_wf]
  exact (integrable_exp_inner_stdGaussian _).const_mul _

theorem integral_wf_mul_wf (v : ι → E) (p : ι → ℝ) (i j : ι) :
    ∫ x, wf v p i x * wf v p j x ∂(stdGaussian E) = p i * p j * Real.exp ⟪v i, v j⟫ := by
  simp_rw [wf_mul_wf]
  rw [integral_const_mul, integral_exp_inner_stdGaussian, mul_assoc, ← Real.exp_add, norm_add_sq_real]
  congr 2
  ring

theorem integral_sf (v : ι → E) (p : ι → ℝ) : ∫ x, sf v p x ∂(stdGaussian E) = ∑ i, p i := by
  unfold sf
  rw [integral_finsetSum _ fun i _ => integrable_wf v p i]
  exact Finset.sum_congr rfl fun i _ => integral_wf v p i

theorem integrable_sf (v : ι → E) (p : ι → ℝ) : Integrable (sf v p) (stdGaussian E) :=
  integrable_finsetSum _ fun i _ => integrable_wf v p i

theorem sf_sq (v : ι → E) (p : ι → ℝ) (x : E) : sf v p x ^ 2 = ∑ i, ∑ j, wf v p i x * wf v p j x := by
  unfold sf
  rw [sq, Finset.sum_mul_sum]

theorem integrable_sf_sq (v : ι → E) (p : ι → ℝ) : Integrable (fun x => sf v p x ^ 2) (stdGaussian E) := by
  simp_rw [sf_sq]
  exact integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => integrable_wf_mul_wf v p i j

theorem integral_sf_sq (v : ι → E) (p : ι → ℝ) : ∫ x, sf v p x ^ 2 ∂(stdGaussian E) = e2f v p := by
  simp_rw [sf_sq]
  unfold e2f
  rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => integrable_wf_mul_wf v p i j]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum _ fun j _ => integrable_wf_mul_wf v p i j]
  exact Finset.sum_congr rfl fun j _ => integral_wf_mul_wf v p i j

theorem If_eq (v : ι → E) (p : ι → ℝ) (x : E) : If v p x = ∑ i, ∑ j, wf v p i x * wf v p j x * ⟪v i, v j⟫ := by
  unfold If
  rw [← real_inner_self_eq_norm_sq, sum_inner]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [inner_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [inner_smul_left, inner_smul_right]
  simp only [conj_trivial]
  ring

theorem integrable_If (v : ι → E) (p : ι → ℝ) : Integrable (If v p) (stdGaussian E) := by
  have e : If v p = fun x => ∑ i, ∑ j, wf v p i x * wf v p j x * ⟪v i, v j⟫ := funext (If_eq v p)
  rw [e]
  exact integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => (integrable_wf_mul_wf v p i j).mul_const _

theorem integral_If_le {v : ι → E} {p : ι → ℝ} (hp : ∀ i, 0 ≤ p i) : ∫ x, If v p x ∂(stdGaussian E) ≤ e3f v p := by
  have e : If v p = fun x => ∑ i, ∑ j, wf v p i x * wf v p j x * ⟪v i, v j⟫ := funext (If_eq v p)
  rw [e, integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => (integrable_wf_mul_wf v p i j).mul_const _]
  unfold e3f
  refine Finset.sum_le_sum fun i _ => ?_
  rw [integral_finsetSum _ fun j _ => (integrable_wf_mul_wf v p i j).mul_const _]
  refine Finset.sum_le_sum fun j _ => ?_
  rw [integral_mul_const, integral_wf_mul_wf]
  have h1 := le_abs_self ⟪v i, v j⟫
  have h2 : 0 ≤ p i * p j * Real.exp ⟪v i, v j⟫ := mul_nonneg (mul_nonneg (hp i) (hp j)) (Real.exp_pos _).le
  calc p i * p j * Real.exp ⟪v i, v j⟫ * ⟪v i, v j⟫ ≤ p i * p j * Real.exp ⟪v i, v j⟫ * |⟪v i, v j⟫| :=
        mul_le_mul_of_nonneg_left h1 h2
    _ = _ := by ring

/-! ### The bound -/

/-- The bound of the negative moment. -/
noncomputable def negB (q p e₂ e₃ : ℝ) : ℝ :=
  let π₀ := p ^ 2 / (8 * e₂)
  let K := (e₃ + 1) / π₀
  let Λ := q * (2 * Real.sqrt K / p)
  (p / 2) ^ (-q) * Real.exp (Λ * Real.sqrt (2 * Real.log (1 / π₀)) + Λ ^ 2 / 2)

/-- Jensen's inequality: the lower bound from a good point. -/
theorem sf_ge_of_good {v : ι → E} {p : ι → ℝ} (hp : ∀ i, 0 ≤ p i) {a K : ℝ} (ha : 0 < a) {x₀ : E} (h1 : a ≤ sf v p x₀)
    (h2 : If v p x₀ ≤ K) (x : E) : a * Real.exp (-(Real.sqrt K / a) * ‖x - x₀‖) ≤ sf v p x := by
  set S₀ := sf v p x₀ with hS₀
  have hS₀pos : 0 < S₀ := ha.trans_le h1
  set u := x - x₀ with hu
  have hw : ∀ i, wf v p i x = wf v p i x₀ * Real.exp ⟪v i, u⟫ := by
    intro i
    unfold wf
    rw [mul_assoc, ← Real.exp_add, hu, inner_sub_right]
    congr 2
    ring
  have hweights : ∑ i, wf v p i x₀ / S₀ = 1 := by
    rw [← Finset.sum_div]
    exact div_self hS₀pos.ne'
  have hjensen := convexOn_exp.map_sum_le (t := Finset.univ) (w := fun i => wf v p i x₀ / S₀) (p := fun i => ⟪v i, u⟫)
    (fun i _ => div_nonneg (wf_nonneg hp i x₀) hS₀pos.le) hweights (fun _ _ => mem_univ _)
  simp only [smul_eq_mul] at hjensen
  have hsum : ∑ i, wf v p i x₀ / S₀ * Real.exp ⟪v i, u⟫ = sf v p x / S₀ := by
    unfold sf
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hw i]
    ring
  rw [hsum] at hjensen
  have hinner : -(Real.sqrt K / a) * ‖u‖ ≤ ∑ i, wf v p i x₀ / S₀ * ⟪v i, u⟫ := by
    have e : ∑ i, wf v p i x₀ / S₀ * ⟪v i, u⟫ = ⟪∑ i, wf v p i x₀ • v i, u⟫ / S₀ := by
      rw [sum_inner, Finset.sum_div]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [inner_smul_left]
      simp only [conj_trivial]
      ring
    rw [e]
    have h3 := abs_real_inner_le_norm (∑ i, wf v p i x₀ • v i) u
    have h4 : ‖∑ i, wf v p i x₀ • v i‖ ≤ Real.sqrt K := by
      refine Real.le_sqrt_of_sq_le h2
    have h5 : -(‖∑ i, wf v p i x₀ • v i‖ * ‖u‖) ≤ ⟪∑ i, wf v p i x₀ • v i, u⟫ := by
      linarith [(abs_le.1 h3).1]
    rw [le_div_iff₀ hS₀pos]
    have h6 : (Real.sqrt K / a) * S₀ ≥ Real.sqrt K := by
      rw [div_mul_eq_mul_div, ge_iff_le, le_div_iff₀ ha]
      exact mul_le_mul_of_nonneg_left h1 (Real.sqrt_nonneg _)
    have h7 : ‖∑ i, wf v p i x₀ • v i‖ * ‖u‖ ≤ Real.sqrt K * ‖u‖ := mul_le_mul_of_nonneg_right h4 (norm_nonneg _)
    have h8 : Real.sqrt K * ‖u‖ ≤ (Real.sqrt K / a) * S₀ * ‖u‖ := mul_le_mul_of_nonneg_right h6 (norm_nonneg _)
    calc -(Real.sqrt K / a) * ‖u‖ * S₀ = -((Real.sqrt K / a) * S₀ * ‖u‖) := by ring
      _ ≤ -(Real.sqrt K * ‖u‖) := by linarith
      _ ≤ -(‖∑ i, wf v p i x₀ • v i‖ * ‖u‖) := by linarith
      _ ≤ _ := h5
  have h9 : Real.exp (-(Real.sqrt K / a) * ‖u‖) ≤ sf v p x / S₀ :=
    (Real.exp_le_exp.2 hinner).trans hjensen
  have h10 : S₀ * Real.exp (-(Real.sqrt K / a) * ‖u‖) ≤ sf v p x := by
    rwa [le_div_iff₀ hS₀pos, mul_comm] at h9
  exact (mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le).trans h10

/-- **Lemma 4.E, finite-dimensional form.** -/
theorem lintegral_sf_rpow_neg_le {v : ι → E} {p : ι → ℝ} (hp : ∀ i, 0 ≤ p i) {q p₀ e₂ e₃ : ℝ} (hq : 0 < q) (hp₀ : 0 < p₀)
    (h1 : p₀ ≤ ∑ i, p i) (h2 : e2f v p ≤ e₂) (h3 : e3f v p ≤ e₃) :
    ∫⁻ x, ENNReal.ofReal (sf v p x ^ (-q)) ∂(stdGaussian E) ≤ ENNReal.ofReal (negB q p₀ e₂ e₃) := by
  set γ := stdGaussian E with hγ
  set P₀ := ∑ i, p i with hP₀
  have hP₀pos : 0 < P₀ := hp₀.trans_le h1
  have hS0 := sf_nonneg (v := v) hp
  have hSi := integrable_sf (E := E) v p
  have hS2i := integrable_sf_sq (E := E) v p
  have hE2 : ∫ x, sf v p x ^ 2 ∂γ = e2f v p := integral_sf_sq v p
  have hE1 : ∫ x, sf v p x ∂γ = P₀ := integral_sf v p
  -- `E₂ > 0`, Paley–Zygmund
  have hAMGM : ∀ c : ℝ, 0 < c → ∀ x, sf v p x ≤ (c * sf v p x ^ 2 + 1 / c) / 2 := by
    intro c hc x
    have h4 := sq_nonneg (c * sf v p x - 1)
    have h5 : 0 < c := hc
    have e : (c * sf v p x ^ 2 + 1 / c) / 2 - sf v p x = (c * sf v p x - 1) ^ 2 / (2 * c) := by
      field_simp
      ring
    have h6 : 0 ≤ (c * sf v p x - 1) ^ 2 / (2 * c) := by positivity
    linarith
  have hE2pos : 0 < e2f v p := by
    by_contra hneg
    have hle : e2f v p ≤ 0 := not_lt.1 hneg
    have hc : 0 < 1 / P₀ := by positivity
    have hi : Integrable (fun x => ((1 / P₀) * sf v p x ^ 2 + 1 / (1 / P₀)) / 2) γ :=
      ((hS2i.const_mul _).add (integrable_const _)).div_const 2
    have h4 := integral_mono hSi hi (hAMGM (1 / P₀) hc)
    rw [hE1, integral_div, integral_add (hS2i.const_mul _) (integrable_const _), integral_const_mul, hE2, integral_const] at h4
    simp only [probReal_univ, one_smul] at h4
    have h5 : (1 / P₀) * e2f v p ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hc.le hle
    have h6 : 1 / (1 / P₀) = P₀ := by field_simp
    rw [h6] at h4
    linarith
  have he₂pos : 0 < e₂ := hE2pos.trans_le h2
  set π₀ := p₀ ^ 2 / (8 * e₂) with hπ₀
  have hπ₀pos : 0 < π₀ := by positivity
  set A₁ := {x : E | P₀ / 2 ≤ sf v p x} with hA₁
  have hA₁m : MeasurableSet A₁ := measurableSet_le measurable_const (continuous_sf v p).measurable
  have hPZ : 2 * π₀ ≤ γ.real A₁ := by
    set t := γ.real A₁ with ht
    set c := P₀ / (2 * e2f v p) with hc
    have hc0 : 0 < c := by positivity
    have hbd : ∀ x, sf v p x ≤ P₀ / 2 + (c * sf v p x ^ 2 + (1 / c) * A₁.indicator (fun _ => (1 : ℝ)) x) / 2 := by
      intro x
      by_cases hx : x ∈ A₁
      · rw [indicator_of_mem hx, mul_one]
        linarith [hAMGM c hc0 x, hP₀pos]
      · rw [indicator_of_notMem hx, mul_zero, add_zero]
        have h4 : sf v p x < P₀ / 2 := not_le.1 hx
        have h5 : 0 ≤ c * sf v p x ^ 2 := by positivity
        linarith
    have hind : Integrable (A₁.indicator fun _ => (1 : ℝ)) γ := (integrable_const _).indicator hA₁m
    have hi : Integrable (fun x => P₀ / 2 + (c * sf v p x ^ 2 + (1 / c) * A₁.indicator (fun _ => (1 : ℝ)) x) / 2) γ :=
      (integrable_const _).add (((hS2i.const_mul c).add (hind.const_mul (1 / c))).div_const 2)
    have h4 := integral_mono hSi hi hbd
    have eint : ∫ x, (P₀ / 2 + (c * sf v p x ^ 2 + (1 / c) * A₁.indicator (fun _ => (1 : ℝ)) x) / 2) ∂γ =
        P₀ / 2 + (c * e2f v p + (1 / c) * t) / 2 := by
      have i1 : Integrable (fun x => c * sf v p x ^ 2) γ := hS2i.const_mul c
      have i2 : Integrable (fun x => (1 / c) * A₁.indicator (fun _ => (1 : ℝ)) x) γ := hind.const_mul (1 / c)
      have i3 : Integrable (fun x => (c * sf v p x ^ 2 + (1 / c) * A₁.indicator (fun _ => (1 : ℝ)) x) / 2) γ :=
        (i1.add i2).div_const 2
      rw [integral_add (integrable_const (P₀ / 2)) i3, integral_const, integral_div, integral_add i1 i2, integral_const_mul,
        integral_const_mul, hE2, integral_indicator hA₁m, setIntegral_const]
      simp only [probReal_univ, smul_eq_mul, one_mul, mul_one]
      rfl
    rw [hE1, eint] at h4
    have e1 : c * e2f v p = P₀ / 2 := by
      rw [hc]
      field_simp
    rw [e1] at h4
    have h5 : P₀ / 2 ≤ (1 / c) * t := by linarith
    have e2 : 1 / c = 2 * e2f v p / P₀ := by
      rw [hc]
      field_simp
    rw [e2] at h5
    have h6 : P₀ ^ 2 / (4 * e2f v p) ≤ t := by
      rw [div_le_iff₀ (by positivity)]
      have h7 := mul_le_mul_of_nonneg_left h5 hP₀pos.le
      have e3 : P₀ * (2 * e2f v p / P₀ * t) = 2 * e2f v p * t := by field_simp
      rw [e3] at h7
      nlinarith
    have h8 : p₀ ^ 2 / (4 * e₂) ≤ P₀ ^ 2 / (4 * e2f v p) :=
      div_le_div₀ (by positivity) (pow_le_pow_left₀ hp₀.le h1 2) (by positivity) (by linarith)
    have e4 : 2 * π₀ = p₀ ^ 2 / (4 * e₂) := by
      rw [hπ₀]
      field_simp
      ring
    linarith
  -- Markov for `I`
  set K := (e₃ + 1) / π₀ with hK
  have hE3nn : 0 ≤ e3f v p := by
    unfold e3f
    refine Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => ?_
    exact mul_nonneg (mul_nonneg (hp i) (hp j)) (mul_nonneg (abs_nonneg _) (Real.exp_pos _).le)
  have he₃nn : 0 ≤ e₃ := hE3nn.trans h3
  have hKpos : 0 < K := by positivity
  have hI0 : ∀ x, 0 ≤ If v p x := fun x => by
    unfold If
    positivity
  have hIi := integrable_If (E := E) v p
  have hmark : K * γ.real {x | K ≤ If v p x} ≤ ∫ x, If v p x ∂γ :=
    mul_meas_ge_le_integral_of_nonneg (ae_of_all _ hI0) hIi K
  have hbad : γ.real {x | K ≤ If v p x} < π₀ := by
    have h4 := hmark.trans ((integral_If_le hp).trans h3)
    by_contra hneg
    have h5 : π₀ ≤ γ.real {x | K ≤ If v p x} := not_lt.1 hneg
    have h6 : K * π₀ ≤ e₃ := (mul_le_mul_of_nonneg_left h5 hKpos.le).trans h4
    have e5 : K * π₀ = e₃ + 1 := by
      rw [hK]
      field_simp
    linarith
  -- the good set
  have hcI : Continuous (If v p) := by
    unfold If
    exact (continuous_finsetSum _ fun i _ => (continuous_wf v p i).smul continuous_const).norm.pow 2
  set a := p₀ / 2 with ha
  have hapos : 0 < a := by positivity
  set A := {x : E | a ≤ sf v p x ∧ If v p x ≤ K} with hA
  have hAm : MeasurableSet A :=
    (measurableSet_le measurable_const (continuous_sf v p).measurable).inter
      (measurableSet_le hcI.measurable measurable_const)
  have hAprob : π₀ ≤ γ.real A := by
    have hsub : A₁ ⊆ A ∪ {x | K ≤ If v p x} := by
      intro x hx
      by_cases h5 : K ≤ If v p x
      · exact Or.inr h5
      · refine Or.inl ⟨?_, (not_le.1 h5).le⟩
        have h6 : P₀ / 2 ≤ sf v p x := hx
        simp only [ha]
        linarith
    have h7 := (measureReal_mono hsub (measure_ne_top γ _)).trans (measureReal_union_le _ _)
    linarith
  have hAne : A.Nonempty := by
    by_contra hn
    rw [not_nonempty_iff_eq_empty] at hn
    rw [hn] at hAprob
    simp at hAprob
    linarith
  -- the distance
  set F : E → ℝ := fun x => infDist x A with hF
  have hFlip : LipschitzWith 1 F := lipschitz_infDist_pt A
  have hF0 : ∀ x, 0 ≤ F x := fun x => infDist_nonneg
  set m := ∫ x, F x ∂γ with hm
  have hm0 : 0 ≤ m := integral_nonneg hF0
  have hmsq : m ≤ Real.sqrt (2 * Real.log (1 / π₀)) := by
    refine Real.le_sqrt_of_sq_le ?_
    have htail := LQGMetric.GaussConc.lowerTail_le_of_lipschitz hFlip (u := m) hm0
    have hsub : A ⊆ {x | F x - ∫ y, F y ∂γ ≤ -m} := by
      intro x hx
      show F x - m ≤ -m
      have : F x = 0 := infDist_zero_of_mem hx
      linarith
    have h4 := (hAprob.trans (measureReal_mono hsub (measure_ne_top γ _))).trans htail
    simp only [NNReal.coe_one, one_pow, mul_one] at h4
    have h5 := Real.log_le_log hπ₀pos h4
    rw [Real.log_exp] at h5
    rw [one_div, Real.log_inv]
    linarith
  -- the pointwise bound
  set L := Real.sqrt K / a with hL
  have hLpos : 0 < L := by
    have : 0 < Real.sqrt K := Real.sqrt_pos.2 hKpos
    positivity
  have hSlow : ∀ x, a * Real.exp (-(L * F x)) ≤ sf v p x := by
    intro x
    have hSpos : 0 < sf v p x := by
      obtain ⟨x₀, hx₀⟩ := hAne
      have := sf_ge_of_good hp hapos hx₀.1 hx₀.2 x
      exact (mul_pos hapos (Real.exp_pos _)).trans_le this
    set c := -(Real.log (sf v p x / a)) / L with hc
    have h4 : c ≤ F x := by
      refine (le_infDist hAne).2 fun x₀ hx₀ => ?_
      have h5 := sf_ge_of_good hp hapos hx₀.1 hx₀.2 x
      rw [dist_eq_norm, hc, div_le_iff₀ hLpos]
      have h6 : Real.exp (-(L * ‖x - x₀‖)) ≤ sf v p x / a := by
        rw [le_div_iff₀ hapos, mul_comm]
        have e : -(L * ‖x - x₀‖) = -(Real.sqrt K / a) * ‖x - x₀‖ := by rw [hL]; ring
        rw [e]
        exact h5
      have h7 := Real.log_le_log (Real.exp_pos _) h6
      rw [Real.log_exp] at h7
      linarith
    have h8 : -(L * F x) ≤ Real.log (sf v p x / a) := by
      have := mul_le_mul_of_nonneg_left h4 hLpos.le
      rw [hc, mul_div_cancel₀ _ hLpos.ne'] at this
      linarith
    have h9 := Real.exp_le_exp.2 h8
    rw [Real.exp_log (div_pos hSpos hapos), le_div_iff₀ hapos, mul_comm] at h9
    exact h9
  -- integrate
  set Λ := q * L with hΛ
  have hmgf := LQGMetric.GaussConc.mgf_le_of_lipschitz hFlip Λ
  simp only [NNReal.coe_one, one_pow, mul_one] at hmgf
  unfold mgf at hmgf
  have hiF := LQGMetric.GaussConc.integrable_exp_of_lipschitz hFlip Λ
  have hpt : ∀ x, sf v p x ^ (-q) ≤ (a ^ (-q) * Real.exp (Λ * m)) * Real.exp (Λ * (F x - ∫ y, F y ∂γ)) := by
    intro x
    have h4 := hSlow x
    have h5 : sf v p x ^ (-q) ≤ (a * Real.exp (-(L * F x))) ^ (-q) :=
      Real.rpow_le_rpow_of_nonpos (by positivity) h4 (by linarith)
    refine h5.trans (le_of_eq ?_)
    rw [Real.mul_rpow hapos.le (Real.exp_pos _).le, ← Real.exp_mul, mul_assoc, ← Real.exp_add]
    congr 2
    rw [hΛ]
    ring
  have hint2 : Integrable (fun x => (a ^ (-q) * Real.exp (Λ * m)) * Real.exp (Λ * (F x - ∫ y, F y ∂γ))) γ := hiF.const_mul _
  have hle1 : ∫⁻ x, ENNReal.ofReal (sf v p x ^ (-q)) ∂γ ≤
      ∫⁻ x, ENNReal.ofReal ((a ^ (-q) * Real.exp (Λ * m)) * Real.exp (Λ * (F x - ∫ y, F y ∂γ))) ∂γ :=
    lintegral_mono fun x => ENNReal.ofReal_le_ofReal (hpt x)
  refine hle1.trans ?_
  rw [← ofReal_integral_eq_lintegral_ofReal hint2 (ae_of_all _ fun x => by positivity), integral_const_mul]
  refine ENNReal.ofReal_le_ofReal ?_
  unfold negB
  simp only
  rw [← hπ₀, ← hK, ← ha]
  have hΛ' : q * (2 * Real.sqrt K / p₀) = Λ := by
    rw [hΛ, hL, ha]
    field_simp
  rw [hΛ']
  have hΛ0 : 0 ≤ Λ := by positivity
  have h4 : Real.exp (Λ * m) * (∫ x, Real.exp (Λ * (F x - ∫ y, F y ∂γ)) ∂γ) ≤
      Real.exp (Λ * Real.sqrt (2 * Real.log (1 / π₀)) + Λ ^ 2 / 2) := by
    rw [Real.exp_add]
    exact mul_le_mul (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left hmsq hΛ0)) hmgf
      (integral_nonneg fun _ => (Real.exp_pos _).le) (Real.exp_pos _).le
  calc a ^ (-q) * Real.exp (Λ * m) * ∫ x, Real.exp (Λ * (F x - ∫ y, F y ∂γ)) ∂γ
      = a ^ (-q) * (Real.exp (Λ * m) * ∫ x, Real.exp (Λ * (F x - ∫ y, F y ∂γ)) ∂γ) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left h4 (by positivity)

end GMCTilings
