import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Topology.MetricSpace.Holder
import ParameterizedWalk.Analysis.FundamentalSolution

/-!
# The gradient kernels `∇Γ` and `∇Γ^ε`: derivative bounds and Lipschitz estimates

Ingredients of Paper Prop 9.7(a) (blueprint proof, "Hölder bound"): `|D²Γ(z)| ≤ c_d |z|^{-d}` and, by the mean
value theorem, `|∇Γ(a) - ∇Γ(b)| ≤ c_d 2^d |a - b| |a|^{-d}` when `|a - b| ≤ |a|/2`
(`norm_fundamentalGradient_sub_le`).  The general gradient field `quadGrad c p e x = 2c F'(c‖x-p‖²+e) (x - p)`
of `x ↦ F(c‖x - p‖² + e)` and the bound of its derivative (`norm_fderiv_quadGrad_le`) also serve the Green
corrector of the ball.  The regularised gradient `∇Γ^ε` is `quadGrad 1 0 ε²`; `‖∇Γ^ε‖ ≤ ‖∇Γ‖`.
-/

open MeasureTheory Metric Filter Set Function
open scoped InnerProductSpace Topology ContDiff NNReal ENNReal
open InnerProductSpace

namespace ParameterizedWalk

open BouRabeeGwynne

variable {d : ℕ}

/-- A Hölder estimate from a `dist` bound. -/
theorem holderOnWith_of_dist_le {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    {f : X → Y} {s : Set X} {C r : ℝ≥0}
    (h : ∀ x ∈ s, ∀ y ∈ s, dist (f x) (f y) ≤ C * dist x y ^ (r : ℝ)) : HolderOnWith C r f s := by
  intro x hx y hy
  rw [edist_dist, edist_dist, ENNReal.ofReal_rpow_of_nonneg dist_nonneg r.coe_nonneg,
    ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul C.coe_nonneg]
  exact ENNReal.ofReal_le_ofReal (h x hx y hy)

/-- The gradient field `x ↦ 2c F'(c‖x - p‖² + e) (x - p)` of `x ↦ F(c‖x - p‖² + e)`. -/
noncomputable def quadGrad (d : ℕ) (c : ℝ) (p : Euc d) (e : ℝ) (x : Euc d) : Euc d :=
  (2 * c * newtonProfileDeriv d (c * ‖x - p‖ ^ 2 + e)) • (x - p)

theorem hasFDerivAt_newtonProfile_comp' (hd : 2 ≤ d) (c e : ℝ) (p : Euc d) {x : Euc d}
    (hs : 0 < c * ‖x - p‖ ^ 2 + e) :
    HasFDerivAt (fun y => newtonProfile d (c * ‖y - p‖ ^ 2 + e)) (innerSL ℝ (quadGrad d c p e x)) x := by
  refine (hasFDerivAt_newtonProfile_comp hd c e p hs).congr_fderiv ?_
  refine ContinuousLinearMap.ext fun v => ?_
  simp [quadGrad]

/-- The derivative of the gradient field `quadGrad`. -/
theorem hasFDerivAt_quadGrad (c e : ℝ) (p : Euc d) {x : Euc d} (hs : 0 < c * ‖x - p‖ ^ 2 + e) :
    HasFDerivAt (quadGrad d c p e)
      ((2 * c * newtonProfileDeriv d (c * ‖x - p‖ ^ 2 + e)) • ContinuousLinearMap.id ℝ (Euc d) +
        ((2 * c) • (newtonProfileDeriv2 d (c * ‖x - p‖ ^ 2 + e) • ((2 * c) • innerSL ℝ (x - p)))).smulRight
          (x - p)) x := by
  have hφ : HasFDerivAt (fun y => 2 * c * newtonProfileDeriv d (c * ‖y - p‖ ^ 2 + e))
      ((2 * c) • (newtonProfileDeriv2 d (c * ‖x - p‖ ^ 2 + e) • ((2 * c) • innerSL ℝ (x - p)))) x :=
    ((hasDerivAt_newtonProfileDeriv hs).comp_hasFDerivAt x
      (hasFDerivAt_sq_norm_sub_comp c e p x)).const_mul (2 * c)
  have hl : HasFDerivAt (fun y : Euc d => y - p) (ContinuousLinearMap.id ℝ (Euc d)) x :=
    (hasFDerivAt_id x).sub_const p
  exact hφ.smul hl

/-- Norm bound for the derivative of `quadGrad`: `‖D‖ ≤ |2c F'(s)| + 4c²|F''(s)| ‖x - p‖²`. -/
theorem norm_fderiv_quadGrad_le (c e : ℝ) (p x : Euc d) :
    ‖(2 * c * newtonProfileDeriv d (c * ‖x - p‖ ^ 2 + e)) • ContinuousLinearMap.id ℝ (Euc d) +
        ((2 * c) • (newtonProfileDeriv2 d (c * ‖x - p‖ ^ 2 + e) • ((2 * c) • innerSL ℝ (x - p)))).smulRight
          (x - p)‖ ≤
      |2 * c * newtonProfileDeriv d (c * ‖x - p‖ ^ 2 + e)| +
        4 * c ^ 2 * |newtonProfileDeriv2 d (c * ‖x - p‖ ^ 2 + e)| * ‖x - p‖ ^ 2 := by
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_of_le_one_right (abs_nonneg _) ContinuousLinearMap.norm_id_le
  · rw [ContinuousLinearMap.norm_smulRight_apply, norm_smul, norm_smul, norm_smul, innerSL_apply_norm]
    simp only [Real.norm_eq_abs]
    have hcc : |2 * c| * |2 * c| = 4 * c ^ 2 := by
      rw [← abs_mul, abs_mul_self]; ring
    apply le_of_eq
    calc |2 * c| * (|newtonProfileDeriv2 d (c * ‖x - p‖ ^ 2 + e)| * (|2 * c| * ‖x - p‖)) * ‖x - p‖
        = (|2 * c| * |2 * c|) * |newtonProfileDeriv2 d (c * ‖x - p‖ ^ 2 + e)| * ‖x - p‖ ^ 2 := by ring
      _ = _ := by rw [hcc]

/-- `∇Γ = quadGrad 1 0 0` (everywhere, including the junk value at `0`). -/
theorem fundamentalGradient_eq_quadGrad (x : Euc d) :
    fundamentalGradient d x = quadGrad d 1 0 0 x := by
  unfold quadGrad fundamentalGradient
  simp only [one_mul, sub_zero, add_zero, mul_one]
  rw [two_mul_newtonProfileDeriv_sq (norm_nonneg x)]

theorem hasFDerivAt_fundamentalGradient {x : Euc d} (hx : x ≠ 0) :
    HasFDerivAt (fundamentalGradient d)
      ((2 * newtonProfileDeriv d (‖x‖ ^ 2)) • ContinuousLinearMap.id ℝ (Euc d) +
        ((2 : ℝ) • (newtonProfileDeriv2 d (‖x‖ ^ 2) • ((2 : ℝ) • innerSL ℝ x))).smulRight x) x := by
  have hs : 0 < 1 * ‖x - 0‖ ^ 2 + 0 := by
    have : 0 < ‖x‖ := norm_pos_iff.2 hx
    simpa using pow_pos this 2
  have h := hasFDerivAt_quadGrad (d := d) 1 0 0 hs
  simp only [one_mul, sub_zero, add_zero, mul_one] at h
  have hfun : fundamentalGradient d = quadGrad d 1 0 0 := funext fundamentalGradient_eq_quadGrad
  rw [hfun]
  simpa using h

/-- `‖D(∇Γ)(x)‖ ≤ (d + 1)/(σ_d ‖x‖^d)`. -/
theorem norm_fderiv_fundamentalGradient_le (hd : 1 ≤ d) {x : Euc d} (hx : x ≠ 0) :
    ‖(2 * newtonProfileDeriv d (‖x‖ ^ 2)) • ContinuousLinearMap.id ℝ (Euc d) +
        ((2 : ℝ) • (newtonProfileDeriv2 d (‖x‖ ^ 2) • ((2 : ℝ) • innerSL ℝ x))).smulRight x‖ ≤
      ((d : ℝ) + 1) / (unitSphereArea d * ‖x‖ ^ d) := by
  have hσ := unitSphereArea_pos hd
  have hxpos : 0 < ‖x‖ := norm_pos_iff.2 hx
  have h := norm_fderiv_quadGrad_le (d := d) 1 0 0 x
  simp only [one_mul, sub_zero, add_zero, mul_one, one_pow] at h
  refine h.trans (le_of_eq ?_)
  have hs : 0 < ‖x‖ ^ 2 := by positivity
  rw [abs_of_neg (by linarith [newtonProfileDeriv_neg (d := d) hd hs]),
    abs_of_pos (newtonProfileDeriv2_pos hd hs)]
  unfold newtonProfileDeriv newtonProfileDeriv2
  have k1 : (‖x‖ ^ 2) ^ (-(d : ℝ) / 2) = (‖x‖ ^ d)⁻¹ := sq_rpow_neg_half (norm_nonneg x)
  have k2 : (‖x‖ ^ 2) ^ (-(d : ℝ) / 2 - 1) = (‖x‖ ^ d)⁻¹ * (‖x‖ ^ 2)⁻¹ := by
    rw [Real.rpow_sub hs, Real.rpow_one, k1, div_eq_mul_inv]
  rw [k1, k2]
  field_simp
  ring

/-- **Lipschitz estimate for `∇Γ`** (Paper Prop 9.7(a), proof): for `a ≠ 0` and `‖b - a‖ ≤ ‖a‖/2`,
`‖∇Γ(b) - ∇Γ(a)‖ ≤ (d + 1) 2^d ‖b - a‖/(σ_d ‖a‖^d)`. -/
theorem norm_fundamentalGradient_sub_le (hd : 1 ≤ d) {a b : Euc d} (ha : a ≠ 0)
    (hab : ‖b - a‖ ≤ ‖a‖ / 2) :
    ‖fundamentalGradient d b - fundamentalGradient d a‖ ≤
      ((d : ℝ) + 1) * 2 ^ d / (unitSphereArea d * ‖a‖ ^ d) * ‖b - a‖ := by
  have hσ := unitSphereArea_pos hd
  have hapos : 0 < ‖a‖ := norm_pos_iff.2 ha
  have hball : ∀ ξ ∈ closedBall a (‖a‖ / 2), ‖a‖ / 2 ≤ ‖ξ‖ := by
    intro ξ hξ
    rw [mem_closedBall, dist_eq_norm] at hξ
    have := norm_sub_norm_le a (a - ξ)
    rw [sub_sub_cancel, norm_sub_rev] at this
    linarith
  refine Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le (s := closedBall a (‖a‖ / 2))
    (fun ξ hξ => (hasFDerivAt_fundamentalGradient (by
      intro h0; have := hball ξ hξ; rw [h0, norm_zero] at this; linarith)).hasFDerivWithinAt)
    (fun ξ hξ => ?_) (convex_closedBall _ _) (mem_closedBall_self (by positivity))
    (by rw [mem_closedBall, dist_eq_norm]; exact hab)
  have hξ0 : ξ ≠ 0 := by
    intro h0; have := hball ξ hξ; rw [h0, norm_zero] at this; linarith
  refine (norm_fderiv_fundamentalGradient_le hd hξ0).trans ?_
  have h1 : (‖a‖ / 2) ^ d ≤ ‖ξ‖ ^ d := pow_le_pow_left₀ (by positivity) (hball ξ hξ) d
  rw [div_pow] at h1
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have : (2 : ℝ) ^ d * ‖ξ‖ ^ d ≥ ‖a‖ ^ d := by
    have h2 : (0 : ℝ) < 2 ^ d := by positivity
    rw [div_le_iff₀ h2] at h1
    linarith
  have hd1 : (0 : ℝ) ≤ (d : ℝ) + 1 := by positivity
  nlinarith [mul_le_mul_of_nonneg_left this (mul_nonneg hd1 hσ.le)]

/-! ### The regularised gradient `∇Γ^ε` -/

/-- `∇Γ^ε(z) = 2F'(‖z‖² + ε²) z`. -/
noncomputable def regularizedGradient (d : ℕ) (ε : ℝ) (z : Euc d) : Euc d :=
  quadGrad d 1 0 (ε ^ 2) z

theorem regularizedGradient_eq (ε : ℝ) (z : Euc d) :
    regularizedGradient d ε z = (2 * newtonProfileDeriv d (‖z‖ ^ 2 + ε ^ 2)) • z := by
  simp [regularizedGradient, quadGrad]

theorem hasFDerivAt_regularizedFundamental_sub (hd : 2 ≤ d) {ε : ℝ} (hε : ε ≠ 0) (y x : Euc d) :
    HasFDerivAt (fun x => regularizedFundamental d ε (x - y))
      (innerSL ℝ (regularizedGradient d ε (x - y))) x := by
  have hs : 0 < 1 * ‖x - y‖ ^ 2 + ε ^ 2 := by positivity
  have h := hasFDerivAt_newtonProfile_comp' hd 1 (ε ^ 2) y hs
  have hfun : (fun x => regularizedFundamental d ε (x - y)) =
      fun x => newtonProfile d (1 * ‖x - y‖ ^ 2 + ε ^ 2) := regularizedFundamental_sub_eq ε y
  rw [hfun]
  refine h.congr_fderiv ?_
  congr 1
  simp [quadGrad, regularizedGradient]

theorem two_mul_newtonProfileDeriv (t : ℝ) :
    2 * newtonProfileDeriv d t = -(t ^ (-(d : ℝ) / 2) / unitSphereArea d) := by
  unfold newtonProfileDeriv
  ring

theorem norm_regularizedGradient (hd : 1 ≤ d) (ε : ℝ) (z : Euc d) :
    ‖regularizedGradient d ε z‖ = (‖z‖ ^ 2 + ε ^ 2) ^ (-(d : ℝ) / 2) * ‖z‖ / unitSphereArea d := by
  have hσ := unitSphereArea_pos hd
  rw [regularizedGradient_eq, norm_smul, Real.norm_eq_abs, two_mul_newtonProfileDeriv, abs_neg]
  have : 0 ≤ (‖z‖ ^ 2 + ε ^ 2) ^ (-(d : ℝ) / 2) := Real.rpow_nonneg (by positivity) _
  rw [abs_of_nonneg (by positivity)]
  ring

theorem norm_fundamentalGradient' (hd : 1 ≤ d) (z : Euc d) :
    ‖fundamentalGradient d z‖ = (‖z‖ ^ 2) ^ (-(d : ℝ) / 2) * ‖z‖ / unitSphereArea d := by
  rw [norm_fundamentalGradient hd, sq_rpow_neg_half (norm_nonneg z)]
  field_simp

/-- `‖∇Γ^ε(z)‖ ≤ ‖∇Γ(z)‖`. -/
theorem norm_regularizedGradient_le (hd : 1 ≤ d) (ε : ℝ) (z : Euc d) :
    ‖regularizedGradient d ε z‖ ≤ ‖fundamentalGradient d z‖ := by
  have hσ := unitSphereArea_pos hd
  rw [norm_regularizedGradient hd, norm_fundamentalGradient' hd]
  rcases eq_or_ne z 0 with rfl | hz
  · simp
  have hz2 : 0 < ‖z‖ ^ 2 := by have := norm_pos_iff.2 hz; positivity
  refine div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ (norm_nonneg z)) hσ.le
  exact Real.rpow_le_rpow_of_nonpos hz2 (le_add_of_nonneg_right (sq_nonneg ε))
    (by have : (0 : ℝ) ≤ d := by positivity
        linarith)

/-- A global bound `‖∇Γ^ε(z)‖ ≤ (ε²)^{-d/2} ‖z‖/σ_d`. -/
theorem norm_regularizedGradient_le' (hd : 1 ≤ d) {ε : ℝ} (hε : ε ≠ 0) (z : Euc d) :
    ‖regularizedGradient d ε z‖ ≤ (ε ^ 2) ^ (-(d : ℝ) / 2) * ‖z‖ / unitSphereArea d := by
  have hσ := unitSphereArea_pos hd
  rw [norm_regularizedGradient hd]
  have he : 0 < ε ^ 2 := by positivity
  refine div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ (norm_nonneg z)) hσ.le
  exact Real.rpow_le_rpow_of_nonpos he (le_add_of_nonneg_left (sq_nonneg _))
    (by have : (0 : ℝ) ≤ d := by positivity
        linarith)

theorem continuous_newtonProfileDeriv_at {s : ℝ} (hs : 0 < s) :
    ContinuousAt (newtonProfileDeriv d) s :=
  (hasDerivAt_newtonProfileDeriv hs).continuousAt

/-- `∇Γ^ε(z) → ∇Γ(z)` as `ε → 0⁺` for `z ≠ 0`. -/
theorem tendsto_regularizedGradient {z : Euc d} (hz : z ≠ 0) :
    Tendsto (fun ε => regularizedGradient d ε z) (𝓝[>] 0) (𝓝 (fundamentalGradient d z)) := by
  rw [fundamentalGradient_eq_quadGrad]
  have hs : 0 < ‖z‖ ^ 2 := by have := norm_pos_iff.2 hz; positivity
  have h1 : Tendsto (fun ε : ℝ => ‖z‖ ^ 2 + ε ^ 2) (𝓝[>] 0) (𝓝 (‖z‖ ^ 2)) := by
    have : Tendsto (fun ε : ℝ => ‖z‖ ^ 2 + ε ^ 2) (𝓝 0) (𝓝 (‖z‖ ^ 2 + 0 ^ 2)) :=
      (continuous_const.add (continuous_pow 2)).tendsto 0
    simpa using this.mono_left nhdsWithin_le_nhds
  have h2 := ((continuous_newtonProfileDeriv_at (d := d) hs).tendsto.comp h1).const_mul 2
  have h3 := h2.smul_const z
  simpa [regularizedGradient_eq, quadGrad] using h3

end ParameterizedWalk
