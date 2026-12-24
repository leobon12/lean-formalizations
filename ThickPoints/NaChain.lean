import HigherDimLQGMetric.Sharp.W2Gaussian

/-!
# Step F1, part 1: chaining for a centered Gaussian process

`tail` is the two-sided Gaussian tail with a bound for the variance (which may be zero); `chain_tail` is the chaining bound for any index set, with an explicit constant `chainC M ρ`.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology Set

namespace ThickPoints.Na

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- Two-sided Gaussian tail with a bound for the variance; `σ = 0` is allowed. -/
theorem tail {X : Ω → ℝ} (hX : HasGaussianLaw X P) (h0 : ∫ ω, X ω ∂P = 0) {σ t : ℝ} (hσ : 0 ≤ σ) (ht : 0 ≤ t) (hV : ∫ ω, X ω ^ 2 ∂P ≤ σ ^ 2) :
    P {ω | σ * t < |X ω|} ≤ ENNReal.ofReal (2 * Real.exp (-t ^ 2 / 2)) := by
  have := hX.isProbabilityMeasure
  rcases hσ.eq_or_lt with rfl | hσ
  · have hi : Integrable (fun ω => X ω ^ 2) P := hX.memLp_two.integrable_sq
    have h1 : ∫ ω, X ω ^ 2 ∂P = 0 := le_antisymm (by simpa using hV) (integral_nonneg fun _ => sq_nonneg _)
    have h2 := (integral_eq_zero_iff_of_nonneg (fun _ => sq_nonneg _) hi).1 h1
    have h3 : P {ω | 0 * t < |X ω|} = 0 := by
      refine measure_mono_null ?_ (ae_iff.1 h2)
      intro ω hω h
      have h4 : X ω = 0 := by simpa using h
      simp [h4] at hω
    rw [h3]; exact bot_le
  · have hV' : Var[X; P] ≤ σ ^ 2 := by
      rw [variance_eq_integral hX.aemeasurable, h0]; simpa using hV
    refine (HigherDimLQGMetric.w2_gaussian_abs_tail hX h0 (T := σ * t) (s := t / σ) hV' (div_nonneg ht hσ.le)).trans (le_of_eq ?_)
    congr 3
    field_simp
    ring

/-- The constant of the chaining bound. -/
def chainC (M ρ : ℝ) : ℝ := ∑' j : ℕ, ρ ^ j * ((M + 2) * (j + 1) + 2)

theorem chain_summable (M : ℝ) {ρ : ℝ} (h0 : 0 ≤ ρ) (h1 : ρ < 1) : Summable fun j : ℕ => ρ ^ j * ((M + 2) * (j + 1) + 2) := by
  have hn : ‖ρ‖ < 1 := by rwa [Real.norm_of_nonneg h0]
  have a := (summable_pow_mul_geometric_of_norm_lt_one 1 hn).mul_left (M + 2)
  have b := (summable_geometric_of_lt_one h0 h1).mul_left (M + 4)
  refine (a.add b).congr fun j => ?_
  ring

theorem chainC_nonneg {M ρ : ℝ} (hM : 0 ≤ M) (h0 : 0 ≤ ρ) : 0 ≤ chainC M ρ :=
  tsum_nonneg fun j => by positivity

/-- The sum of the probabilities of the links. -/
theorem link_bound {M u : ℝ} (hM : 0 ≤ M) (hu : 0 ≤ u) (j : ℕ) {c : ℝ} (hc : c ≤ Real.exp (M * (j + 1))) :
    c * (2 * Real.exp (-((M + 2) * (j + 1) + √2 * u) ^ 2 / 2)) ≤ Real.exp (-u ^ 2) / 2 / 2 ^ j := by
  have h2 : √(2 : ℝ) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hj : (0 : ℝ) ≤ j := Nat.cast_nonneg j
  have hs := Real.sqrt_nonneg 2
  have h1 : M * (j + 1) + -((M + 2) * (j + 1) + √2 * u) ^ 2 / 2 ≤ -u ^ 2 + (-2) * ((j + 1 : ℕ) : ℝ) := by
    push_cast
    have a : (√2 * u) ^ 2 = 2 * u ^ 2 := by rw [mul_pow, h2]
    have b : 0 ≤ ((M + 2) * (j + 1)) * (√2 * u) := by positivity
    have c : (M + 2) * (j + 1) * 2 ≤ ((M + 2) * (j + 1)) * ((M + 2) * (j + 1)) := mul_le_mul_of_nonneg_left (by nlinarith) (by positivity)
    nlinarith
  have he : Real.exp (-2) ≤ 1 / 4 := by
    have : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    rw [Real.exp_neg, one_div]
    refine inv_anti₀ (by norm_num) ?_
    have e : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
    rw [e]; nlinarith
  calc c * (2 * Real.exp (-((M + 2) * (j + 1) + √2 * u) ^ 2 / 2))
      ≤ Real.exp (M * (j + 1)) * (2 * Real.exp (-((M + 2) * (j + 1) + √2 * u) ^ 2 / 2)) := mul_le_mul_of_nonneg_right hc (by positivity)
    _ = 2 * Real.exp (M * (j + 1) + -((M + 2) * (j + 1) + √2 * u) ^ 2 / 2) := by rw [Real.exp_add]; ring
    _ ≤ 2 * Real.exp (-u ^ 2 + (-2) * ((j + 1 : ℕ) : ℝ)) := by gcongr
    _ = 2 * Real.exp (-u ^ 2) * Real.exp (-2) ^ (j + 1) := by rw [Real.exp_add, mul_comm (-2 : ℝ), Real.exp_nat_mul]; ring
    _ ≤ 2 * Real.exp (-u ^ 2) * (1 / 4) ^ (j + 1) := by gcongr
    _ ≤ Real.exp (-u ^ 2) / 2 / 2 ^ j := by
      have e : (1 / 4 : ℝ) ^ (j + 1) = 1 / 4 * ((1 / 2) ^ j * (1 / 2) ^ j) := by
        rw [pow_succ, ← mul_pow]; norm_num; ring
      have f : (1 / 2 : ℝ) ^ j ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
      have g : (0 : ℝ) < (1 / 2) ^ j := by positivity
      have k : Real.exp (-u ^ 2) / 2 / 2 ^ j = Real.exp (-u ^ 2) / 2 * (1 / 2) ^ j := by rw [one_div, inv_pow]; rfl
      rw [e, k]
      have := mul_le_mul_of_nonneg_left f g.le
      nlinarith [Real.exp_pos (-u ^ 2)]

/-- **Chaining for a centered Gaussian process on any index set.** `L j` holds the links between level `j` and level `j + 1`. -/
theorem chain_tail {S : Type*} {X : S → Ω → ℝ} (hX : IsGaussianProcess X P) (h0 : ∀ x, ∫ ω, X x ω ∂P = 0) {M ρ A : ℝ} (hM : 0 ≤ M) (hρ0 : 0 ≤ ρ)
    (hρ : ρ < 1) (hA : 0 ≤ A) (z : S) (Q : Set S) (L : ℕ → Finset (S × S)) (hL : ∀ j, ((L j).card : ℝ) ≤ Real.exp (M * (j + 1)))
    (hv : ∀ j, ∀ e ∈ L j, ∫ ω, (X e.1 ω - X e.2 ω) ^ 2 ∂P ≤ (A * ρ ^ j) ^ 2)
    (hQ : ∀ᵐ ω ∂P, ∀ x ∈ Q, ∃ p : ℕ → S, p 0 = z ∧ (∀ j, (p j, p (j + 1)) ∈ L j) ∧ Tendsto (fun n => X (p n) ω) atTop (𝓝 (X x ω)))
    {u : ℝ} (hu : 0 ≤ u) : P {ω | ∃ x ∈ Q, chainC M ρ * A * (1 + u) < |X x ω - X z ω|} ≤ ENNReal.ofReal (Real.exp (-u ^ 2)) := by
  set t : ℕ → ℝ := fun j => (M + 2) * (j + 1) + √2 * u with ht
  set B : ℕ → Set Ω := fun j => ⋃ e ∈ L j, {ω | A * ρ ^ j * t j < |X e.1 ω - X e.2 ω|} with hB
  have hs2 : √(2 : ℝ) ≤ 2 := Real.sqrt_le_iff.2 ⟨by norm_num, by norm_num⟩
  have h1 : P {ω | ∃ x ∈ Q, chainC M ρ * A * (1 + u) < |X x ω - X z ω|} ≤ P (⋃ j, B j) := by
    refine measure_mono_ae ?_
    filter_upwards [hQ] with ω hω
    rintro ⟨x, hx, hlt⟩
    by_contra hnot
    obtain ⟨p, hp0, hpL, hpx⟩ := hω x hx
    refine absurd hlt (not_lt.2 (le_of_tendsto ((hpx.sub_const (X z ω)).abs) (Eventually.of_forall fun n => ?_)))
    have hb : ∀ j, |X (p (j + 1)) ω - X (p j) ω| ≤ A * (1 + u) * (ρ ^ j * ((M + 2) * (j + 1) + 2)) := fun j => by
      have h2 : ¬ A * ρ ^ j * t j < |X (p j) ω - X (p (j + 1)) ω| := fun h => hnot (mem_iUnion.2 ⟨j, mem_iUnion₂.2 ⟨_, hpL j, h⟩⟩)
      rw [abs_sub_comm]
      refine (not_lt.1 h2).trans ?_
      have h3 : t j ≤ (1 + u) * ((M + 2) * (j + 1) + 2) := by
        have a : √2 * u ≤ 2 * u := mul_le_mul_of_nonneg_right hs2 hu
        have b : 0 ≤ u * ((M + 2) * (j + 1)) := by positivity
        simp only [ht]; nlinarith
      calc A * ρ ^ j * t j ≤ A * ρ ^ j * ((1 + u) * ((M + 2) * (j + 1) + 2)) := mul_le_mul_of_nonneg_left h3 (by positivity)
        _ = _ := by ring
    calc |X (p n) ω - X z ω| = |∑ j ∈ Finset.range n, (X (p (j + 1)) ω - X (p j) ω)| := by rw [Finset.sum_range_sub (fun j => X (p j) ω), hp0]
      _ ≤ ∑ j ∈ Finset.range n, |X (p (j + 1)) ω - X (p j) ω| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ j ∈ Finset.range n, A * (1 + u) * (ρ ^ j * ((M + 2) * (j + 1) + 2)) := Finset.sum_le_sum fun j _ => hb j
      _ = A * (1 + u) * ∑ j ∈ Finset.range n, ρ ^ j * ((M + 2) * (j + 1) + 2) := (Finset.mul_sum _ _ _).symm
      _ ≤ A * (1 + u) * chainC M ρ :=
        mul_le_mul_of_nonneg_left ((chain_summable M hρ0 hρ).sum_le_tsum _ fun j _ => by positivity) (by positivity)
      _ = _ := by ring
  have h2 : ∀ j, P (B j) ≤ ENNReal.ofReal (Real.exp (-u ^ 2) / 2 / 2 ^ j) := fun j => by
    calc P (B j) ≤ ∑ e ∈ L j, P {ω | A * ρ ^ j * t j < |X e.1 ω - X e.2 ω|} := measure_biUnion_finset_le _ _
      _ ≤ ∑ _e ∈ L j, ENNReal.ofReal (2 * Real.exp (-t j ^ 2 / 2)) := Finset.sum_le_sum fun e he =>
        tail hX.hasGaussianLaw_fun_sub (by
          rw [integral_sub (hX.hasGaussianLaw_eval _).integrable (hX.hasGaussianLaw_eval _).integrable, h0, h0, sub_zero]) (by positivity) (by positivity) (hv j e he)
      _ = ENNReal.ofReal ((L j).card * (2 * Real.exp (-t j ^ 2 / 2))) := by
        rw [Finset.sum_const, nsmul_eq_mul, ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
      _ ≤ _ := ENNReal.ofReal_le_ofReal (link_bound hM hu j (hL j))
  have h3 := hasSum_geometric_two' (Real.exp (-u ^ 2))
  calc _ ≤ P (⋃ j, B j) := h1
    _ ≤ ∑' j, P (B j) := measure_iUnion_le _
    _ ≤ ∑' j : ℕ, ENNReal.ofReal (Real.exp (-u ^ 2) / 2 / 2 ^ j) := ENNReal.tsum_le_tsum h2
    _ = _ := by rw [← ENNReal.ofReal_tsum_of_nonneg (fun j => by positivity) h3.summable, h3.tsum_eq]

end ThickPoints.Na
