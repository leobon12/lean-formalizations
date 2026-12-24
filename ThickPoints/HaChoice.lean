import ThickPoints.HaGauss

/-!
# Step H4: the choice of the constants for one band

* `good_of_large`: the strong form: `J` is any large number, `θ` any small number, `a` any small number (depending on `J`, `θ`), and there is no upper bound for `σ`. `main_H4`: the step.
* `integrable_good`: the integrand of `Good` is integrable for `δ ≤ 1/2`.
* `good_vector`: `Good` for a Gaussian vector `G` with `Var⟪t,G⟫ = σ²|t|²` on any probability space.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace

namespace ThickPoints.Ha

/-! ### The function `ψ_δ` -/

theorem neg_half_le_psi {δ r : ℝ} (hr : 0 ≤ r) (hδ : δ ≤ 1 / 2) : -(1 / 2) ≤ psi δ r := by
  have h1 : 0 < 1 + r := by linarith
  have h2 : r ^ 2 / (1 + r) - 1 / 2 * r + 1 / 2 = (r ^ 2 + 1) / (2 * (1 + r)) := by field_simp; ring
  have h3 : 0 ≤ (r ^ 2 + 1) / (2 * (1 + r)) := by positivity
  unfold psi
  nlinarith [mul_le_mul_of_nonneg_right hδ hr]

theorem le_psi {δ r₀ r : ℝ} (h0 : 0 < r₀) (hr : r₀ ≤ r) (hδ : δ ≤ r₀ / (2 * (1 + r₀))) : r₀ ^ 2 / (2 * (1 + r₀)) ≤ psi δ r := by
  have hr0 : 0 < r := h0.trans_le hr
  have h1 : r₀ / (1 + r₀) ≤ r / (1 + r) := by
    rw [div_le_div_iff₀ (by linarith) (by linarith)]; nlinarith
  have h2 : r₀ / (1 + r₀) = 2 * (r₀ / (2 * (1 + r₀))) := by field_simp
  have h3 : psi δ r = r * (r / (1 + r) - δ) := by unfold psi; ring
  have h4 : r₀ ^ 2 / (2 * (1 + r₀)) = r₀ * (r₀ / (2 * (1 + r₀))) := by ring
  rw [h3, h4]
  exact mul_le_mul hr (by linarith) (by positivity) hr0.le

theorem log_seventeen : (14 / 5 : ℝ) ≤ Real.log 17 := by
  have h : (14 : ℝ) ≤ Real.log (17 ^ 5) := by
    rw [Real.le_log_iff_exp_le (by norm_num)]
    have h1 : Real.exp 14 = Real.exp 1 ^ 14 := by rw [← Real.exp_nat_mul]; norm_num
    rw [h1]
    exact (pow_le_pow_left₀ (Real.exp_pos 1).le Real.exp_one_lt_d9.le 14).trans (by norm_num)
  rw [Real.log_pow] at h
  push_cast at h
  linarith

/-! ### The expectation -/

theorem integrable_good (m : ℕ) {A δ σ : ℝ} (hA : 0 ≤ A) (hσ : 0 ≤ σ) (hδ : δ ≤ 1 / 2) :
    Integrable (fun x : EuclideanSpace ℝ (Fin m) => Real.exp (-(A * psi δ (σ * ‖x‖ / √m)))) (stdGaussian _) := by
  refine Integrable.of_bound (C := Real.exp (A / 2)) (Measurable.aestronglyMeasurable (by unfold psi; fun_prop)) (Filter.Eventually.of_forall fun x => ?_)
  rw [Real.norm_of_nonneg (Real.exp_pos _).le]
  have := mul_le_mul_of_nonneg_left (neg_half_le_psi (r := σ * ‖x‖ / √m) (by positivity) hδ) hA
  exact Real.exp_le_exp.2 (by linarith)

/-- `E e^{-Aψ_δ(σ|N|/√m)} ≤ e^{-Aψ₁} + e^{A/2 - 2m/5}`, `r₀² = σ₀²/8`, `ψ₁ = r₀²/(2(1+r₀))`. -/
theorem expect_le {m : ℕ} (hm : 1 ≤ m) {A δ σ σ₀ r₀ : ℝ} (hA : 0 ≤ A) (hσ₀ : 0 < σ₀) (hσ : σ₀ ≤ σ) (hr₀ : 0 < r₀) (hr : r₀ ^ 2 = σ₀ ^ 2 / 8) (hδ : δ ≤ 1 / 2)
    (hδ' : δ ≤ r₀ / (2 * (1 + r₀))) :
    ∫ x : EuclideanSpace ℝ (Fin m), Real.exp (-(A * psi δ (σ * ‖x‖ / √m))) ∂(stdGaussian _) ≤
      Real.exp (-(A * (r₀ ^ 2 / (2 * (1 + r₀))))) + Real.exp (A / 2 - 2 / 5 * m) := by
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  have hσ' : 0 < σ := hσ₀.trans_le hσ
  set q := σ ^ 2 / σ₀ ^ 2 with hq
  have hq1 : 1 ≤ q := by rw [hq, one_le_div (by positivity)]; exact pow_le_pow_left₀ hσ₀.le hσ 2
  have hs : 2 * (-(8 * q)) < 1 := by linarith
  have key := exp_sq_std m hs
  have hpt : ∀ x : EuclideanSpace ℝ (Fin m), Real.exp (-(A * psi δ (σ * ‖x‖ / √m))) ≤
      Real.exp (-(A * (r₀ ^ 2 / (2 * (1 + r₀))))) + Real.exp (A / 2 + m) * Real.exp (-(8 * q) * ‖x‖ ^ 2) := by
    intro x
    rcases le_or_gt r₀ (σ * ‖x‖ / √m) with h | h
    · have h1 := mul_le_mul_of_nonneg_left (le_psi hr₀ h hδ') hA
      have h2 := Real.exp_le_exp.2 (neg_le_neg h1)
      have h3 : 0 < Real.exp (A / 2 + m) * Real.exp (-(8 * q) * ‖x‖ ^ 2) := by positivity
      linarith
    · have h1 := mul_le_mul_of_nonneg_left (neg_half_le_psi (r := σ * ‖x‖ / √m) (by positivity) hδ) hA
      have h2 : (σ * ‖x‖ / √m) ^ 2 ≤ r₀ ^ 2 := pow_le_pow_left₀ (by positivity) h.le 2
      rw [div_pow, Real.sq_sqrt hm0.le, hr, div_le_iff₀ hm0] at h2
      have h3 : 8 * q * ‖x‖ ^ 2 ≤ m := by
        rw [hq]
        have : 8 * (σ ^ 2 / σ₀ ^ 2) * ‖x‖ ^ 2 = 8 * (σ * ‖x‖) ^ 2 / σ₀ ^ 2 := by ring
        rw [this, div_le_iff₀ (by positivity)]
        linarith
      rw [← Real.exp_add]
      have h4 : Real.exp (-(A * psi δ (σ * ‖x‖ / √m))) ≤ Real.exp (A / 2 + m + -(8 * q) * ‖x‖ ^ 2) := Real.exp_le_exp.2 (by linarith)
      linarith [Real.exp_pos (-(A * (r₀ ^ 2 / (2 * (1 + r₀)))))]
  have hint := (integrable_const (μ := stdGaussian (EuclideanSpace ℝ (Fin m))) (Real.exp (-(A * (r₀ ^ 2 / (2 * (1 + r₀))))))).add (key.1.const_mul (Real.exp (A / 2 + m)))
  refine (integral_mono (integrable_good m hA hσ'.le hδ) hint hpt).trans ?_
  simp only [Pi.add_apply]
  rw [integral_add (integrable_const _) (key.1.const_mul _), integral_const_mul, key.2]
  simp only [integral_const, probReal_univ, smul_eq_mul, one_mul]
  refine add_le_add le_rfl ?_
  have h5 : (1 - 2 * -(8 * q)) ^ (-(m : ℝ) / 2) ≤ (17 : ℝ) ^ (-(m : ℝ) / 2) :=
    Real.rpow_le_rpow_of_nonpos (by norm_num) (by linarith) (by linarith)
  refine (mul_le_mul_of_nonneg_left h5 (Real.exp_pos _).le).trans ?_
  rw [Real.rpow_def_of_pos (by norm_num), ← Real.exp_add]
  refine Real.exp_le_exp.2 ?_
  nlinarith [mul_le_mul_of_nonneg_right log_seventeen hm0.le]

/-! ### The choice -/

/-- The error `δ = 2/(2^J-1) + 2Mθ/σ` is small for large `J` and small `θ`. -/
theorem delta_le {σ₀ σ M δ₀ θ : ℝ} {J : ℕ} (hσ₀ : 0 < σ₀) (hσ : σ₀ ≤ σ) (hM : 0 < M) (hδ₀ : 0 < δ₀) (hJ : 4 / δ₀ ≤ J) (hθ' : θ ≤ δ₀ * σ₀ / (4 * M)) :
    2 / ((2 : ℝ) ^ J - 1) + 2 * M * θ / σ ≤ δ₀ := by
  have h1 : (J : ℝ) + 1 ≤ 2 ^ J := by exact_mod_cast Nat.lt_two_pow_self (n := J)
  have hJ0 : (0 : ℝ) < J := (by positivity : (0 : ℝ) < 4 / δ₀).trans_le hJ
  have h2 : 2 / ((2 : ℝ) ^ J - 1) ≤ δ₀ / 2 := by
    rw [div_le_iff₀ hδ₀] at hJ
    rw [div_le_iff₀ (by linarith)]
    nlinarith
  have h3 : 2 * M * θ / σ ≤ δ₀ / 2 := by
    rw [le_div_iff₀ (by positivity)] at hθ'
    rw [div_le_iff₀ (hσ₀.trans_le hσ)]
    nlinarith
  linarith

/-- **H4, strong form.** The constants `J₀`, `θ₀`, `q` depend on `σ₀` and `M` only; `J ≥ J₀` and `θ ≤ θ₀` are arbitrary, `η = θ q`, and `a` is an arbitrary small number; there is no upper bound for `σ`. -/
theorem good_of_large (σ₀ M : ℝ) (hσ₀ : 0 < σ₀) (hM : 0 < M) : ∃ (J₀ : ℕ) (θ₀ q : ℝ), 1 ≤ J₀ ∧ 0 < θ₀ ∧ θ₀ ≤ 1 / 4 ∧ 0 < q ∧
    ∀ J : ℕ, J₀ ≤ J → ∀ θ : ℝ, 0 < θ → θ ≤ θ₀ → ∃ a₀ : ℝ, 0 < a₀ ∧ ∀ a : ℝ, 0 < a → a ≤ a₀ → ∃ m₀ : ℕ, 1 ≤ m₀ ∧ ∀ m : ℕ, m₀ ≤ m → ∀ σ : ℝ, σ₀ ≤ σ → Good σ M J m θ (θ * q) a := by
  set r₀ := √(σ₀ ^ 2 / 8) with hr₀d
  have hr₀ : 0 < r₀ := Real.sqrt_pos.2 (by positivity)
  have hr : r₀ ^ 2 = σ₀ ^ 2 / 8 := Real.sq_sqrt (by positivity)
  set p := r₀ ^ 2 / (2 * (1 + r₀)) with hp
  have hp0 : 0 < p := by positivity
  set δ₀ := min (1 / 2) (r₀ / (2 * (1 + r₀))) with hδ₀d
  have hδ₀ : 0 < δ₀ := lt_min (by norm_num) (by positivity)
  refine ⟨⌈4 / δ₀⌉₊ + 1, min (1 / 4) (δ₀ * σ₀ / (4 * M)), p / 4, by omega, lt_min (by norm_num) (by positivity), min_le_left _ _, by positivity, fun J hJ θ hθ hθ' => ?_⟩
  have hJ1 : 4 / δ₀ ≤ J := (Nat.le_ceil _).trans (by exact_mod_cast (Nat.le_succ _).trans hJ)
  have hL : 0 < J * Real.log 2 := mul_pos ((by positivity : (0 : ℝ) < 4 / δ₀).trans_le hJ1) (Real.log_pos (by norm_num))
  set L := J * Real.log 2 with hLd
  refine ⟨min (θ * p / (2 * L)) (2 / 5 / (θ * (1 / 2 + p))), lt_min (by positivity) (by positivity), fun a ha ha' => ⟨⌈4 * Real.log 2 / (a * θ * p)⌉₊ + 1, by omega, fun m hm σ hσ => ?_⟩⟩
  have hm1 : 4 * Real.log 2 / (a * θ * p) ≤ m := (Nat.le_ceil _).trans (by exact_mod_cast (Nat.le_succ _).trans hm)
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have ha1 := ha'.trans (min_le_left _ _)
  have ha2 := ha'.trans (min_le_right _ _)
  rw [le_div_iff₀ (by positivity)] at ha1 ha2
  rw [div_le_iff₀ (by positivity)] at hm1
  have hδ := delta_le hσ₀ hσ hM hδ₀ hJ1 (hθ'.trans (min_le_right _ _))
  have hE := expect_le (m := m) (by omega) (A := a * θ * m) (by positivity) hσ₀ hσ hr₀ hr (hδ.trans (min_le_left _ _)) (hδ.trans (min_le_right _ _))
  unfold Good
  refine (mul_le_mul_of_nonneg_left hE (Real.exp_pos _).le).trans ?_
  rw [← hp, ← hLd, mul_add, ← Real.exp_add, ← Real.exp_add]
  have e1 : a ^ 2 * m * L / 2 ≤ a * θ * m * p / 4 := by
    nlinarith [mul_le_mul_of_nonneg_left ha1 (mul_nonneg ha.le hm0)]
  have e2 : a * θ * m / 2 + a * θ * m * p ≤ 2 / 5 * m := by
    nlinarith [mul_le_mul_of_nonneg_right ha2 hm0]
  have e3 : Real.log 2 ≤ a * θ * m * p / 4 := by linarith
  have b1 : Real.exp (a ^ 2 * m * L / 2 + -(a * θ * m * p)) ≤ Real.exp (-(3 / 4 * (a * θ * m * p))) := Real.exp_le_exp.2 (by linarith)
  have b2 : Real.exp (a ^ 2 * m * L / 2 + (a * θ * m / 2 - 2 / 5 * m)) ≤ Real.exp (-(3 / 4 * (a * θ * m * p))) := Real.exp_le_exp.2 (by linarith)
  refine (add_le_add b1 b2).trans ?_
  calc _ = Real.exp (Real.log 2 + -(3 / 4 * (a * θ * m * p))) := by rw [Real.exp_add, Real.exp_log (by norm_num)]; ring
    _ ≤ _ := Real.exp_le_exp.2 (by linarith)

/-- **Step H4.** -/
theorem main_H4 : StH4 := by
  intro σ₀ σ₁ M hσ₀ _ hM
  obtain ⟨J, θ, q, hJ, hθ, hθ', hq, H⟩ := good_of_large σ₀ M hσ₀ hM
  obtain ⟨a, ha, H⟩ := H J le_rfl θ hθ le_rfl
  obtain ⟨m₀, hm₀, H⟩ := H a ha le_rfl
  exact ⟨J, θ, θ * q, a, m₀, hJ, hθ, hθ', mul_pos hθ hq, ha, hm₀, fun m hm σ hσ => H m hm σ hσ.1⟩

/-- `Good` for a centered Gaussian vector `G` with `Var⟪t,G⟫ = σ²|t|²` on any probability space. -/
theorem good_vector {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {m J : ℕ} {G : Ω → EuclideanSpace ℝ (Fin m)} {σ M θ η a : ℝ} (h : Good σ M J m θ η a)
    (hG : HasGaussianLaw G P) (h0 : ∫ ω, G ω ∂P = 0) (hσ : 0 ≤ σ) (hv : VarEq G P σ) :
    Real.exp (a ^ 2 * m * (J * Real.log 2) / 2) * ∫ ω, Real.exp (-(a * θ * m * psi (2 / ((2 : ℝ) ^ J - 1) + 2 * M * θ / σ) (‖G ω‖ / √m))) ∂P ≤ Real.exp (-(2 * a * η * m)) := by
  have hf : Measurable fun x : EuclideanSpace ℝ (Fin m) => Real.exp (-(a * θ * m * psi (2 / ((2 : ℝ) ^ J - 1) + 2 * M * θ / σ) (‖x‖ / √m))) := by unfold psi; fun_prop
  rw [← integral_map (f := fun x => Real.exp (-(a * θ * m * psi (2 / ((2 : ℝ) ^ J - 1) + 2 * M * θ / σ) (‖x‖ / √m)))) hG.aemeasurable hf.aestronglyMeasurable,
    map_eq_of_varEq hG h0 hv, integral_map (by fun_prop) hf.aestronglyMeasurable]
  simp only [norm_smul, Real.norm_of_nonneg hσ]
  exact h

end ThickPoints.Ha
