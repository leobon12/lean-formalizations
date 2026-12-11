import MinkowskiContent.Killed.Sampled
import MinkowskiContent.Killed.ComplexLaplace
import Mathlib.Analysis.Fourier.PoissonSummation

/-!
# Poisson summation for the sampled Green function (blueprint C, Lemma 11.1 (b))

Source: [MC] §11, Lemma 11.1 (b); blueprint `blueprint/C.md` §C.11.1, statement **(b)** and its proof.

Fix `δ > 0`, a mesh `ℓ > 0`, and write `G_{δ,ℓ}(y,z) = Σ_{n≥1} e^{-δ²nℓ/2} p⁺_{nℓ}(y,z)` (`sampledGreenOne`, file
`Killed.Sampled`). For `k ∈ ℤ` let `s_k = δ²/2 + 2πik/ℓ` (`poissonS`), `λ_k = √(2 s_k) = √(δ² + 4πik/ℓ)` (principal
branch, `poissonRoot`) and `r_k = Re λ_k`.

* `sampledGreenOne_eq_tsum`: **Poisson summation** `G_{δ,ℓ}(y,z) = Σ_{k∈ℤ} ℓ⁻¹ R_{λ_k}(y,z)` for `0 ≤ y < z`;
* `abs_sampledGreenOne_sub_le`: **Lemma 11.1 (b)**: for `0 ≤ y ≤ z/2` and `z ≥ 2`,
  `|G_{δ,ℓ}(y,z) - ℓ⁻¹ R_δ(y,z)| ≤ C₂ R_δ(y,z) e^{-cz}` with `c = (r_1 - δ)/4 > 0` (`poissonRate`) and
  `C₂ = ℓ⁻¹ e^{δ/2} Σ_{k≠0} e^{-√(2π|k|/ℓ)/2}` (`poissonConst`); `exists_abs_sampledGreenOne_sub_le` is the
  existential form.

Proof (blueprint C): for `0 ≤ y < z`, `F(τ) = e^{-δ²ℓτ/2} p⁺_{ℓτ}(y,z)` (zero for `τ ≤ 0`) is continuous on `ℝ`
(`p_t(v) → 0` as `t ↓ 0` for `v ≠ 0`) and `O(|τ|^{-2})` at `±∞`; its Fourier transform at `k ∈ ℤ` is
`ℓ⁻¹ ∫_0^∞ e^{-s_k t} p⁺_t(y,z) dt = ℓ⁻¹ R_{λ_k}(y,z)` (K4, `Killed.ComplexLaplace`); `|R_{λ_k}| ≤ R_δ e^{-(r_k-δ)(z-y)}`
and `r_k ≥ √(2π|k|/ℓ)` make it summable; Mathlib's Poisson formula
(`Real.tsum_eq_tsum_fourier_of_rpow_decay_of_summable`, at `x = 0`) gives `Σ_{n∈ℤ} F(n) = Σ_k F̂(k)`, i.e.
`ℓ G_{δ,ℓ} = R_δ + Σ_{k≠0} R_{λ_k}` (`λ_0 = δ`). For `z - y ≥ 1`, `r_k ≥ r_1 > δ` (`k ≠ 0`) gives
`(r_k - δ)(z - y) ≥ (r_1 - δ)(z - y)/2 + (r_k - δ)/2`, and `z - y ≥ z/2`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open Real MeasureTheory Set Filter Asymptotics
open scoped FourierTransform Topology

namespace MinkowskiContent.Killed

/-! ### The roots `λ_k = √(δ² + 4πik/ℓ)` -/

/-- `s_k = δ²/2 + 2πik/ℓ`, the complex Laplace parameter of the `k`-th Fourier coefficient (blueprint C, proof of
Lemma 11.1 (b)). -/
def poissonS (δ ℓ : ℝ) (k : ℤ) : ℂ := ((δ ^ 2 / 2 : ℝ) : ℂ) + ((2 * π * k / ℓ : ℝ) : ℂ) * Complex.I

/-- `λ_k = √(2 s_k) = √(δ² + 4πik/ℓ)` (Mathlib's principal square root `Complex.sqrt`). -/
def poissonRoot (δ ℓ : ℝ) (k : ℤ) : ℂ := Complex.sqrt (2 * poissonS δ ℓ k)

theorem poissonS_re (δ ℓ : ℝ) (k : ℤ) : (poissonS δ ℓ k).re = δ ^ 2 / 2 := by
  rw [poissonS, Complex.add_re, Complex.ofReal_re, Complex.re_ofReal_mul, Complex.I_re, mul_zero, add_zero]

theorem two_mul_poissonS (δ ℓ : ℝ) (k : ℤ) :
    2 * poissonS δ ℓ k = ((δ ^ 2 : ℝ) : ℂ) + ((4 * π * k / ℓ : ℝ) : ℂ) * Complex.I := by
  simp only [poissonS]
  push_cast
  ring

/-- `λ_k = √(δ² + 4πik/ℓ)`, in the blueprint's notation. -/
theorem poissonRoot_eq (δ ℓ : ℝ) (k : ℤ) :
    poissonRoot δ ℓ k = Complex.sqrt ((δ : ℂ) ^ 2 + 4 * π * Complex.I * k / ℓ) := by
  rw [poissonRoot, two_mul_poissonS]
  congr 1
  push_cast
  ring

theorem poissonRoot_sq (δ ℓ : ℝ) (k : ℤ) : poissonRoot δ ℓ k ^ 2 = 2 * poissonS δ ℓ k :=
  sqrt_sq_eq _

/-- `r_k = Re λ_k = √((√(δ⁴ + (4πk/ℓ)²) + δ²)/2)`. -/
theorem re_poissonRoot (δ ℓ : ℝ) (k : ℤ) :
    (poissonRoot δ ℓ k).re = √((√((δ ^ 2) ^ 2 + (4 * π * k / ℓ) ^ 2) + δ ^ 2) / 2) := by
  rw [poissonRoot, re_sqrt_eq, two_mul_poissonS, Complex.norm_add_mul_I, Complex.add_re, Complex.ofReal_re,
    Complex.re_ofReal_mul, Complex.I_re, mul_zero, add_zero]

theorem poissonRoot_zero {δ : ℝ} (hδ : 0 < δ) (ℓ : ℝ) : poissonRoot δ ℓ 0 = δ := by
  rw [poissonRoot, two_mul_poissonS]
  simp only [Int.cast_zero, mul_zero, zero_div, Complex.ofReal_zero, zero_mul, add_zero]
  rw [Complex.ofReal_pow]
  exact Complex.sq_cpow_two_inv (by simpa using hδ)

theorem re_poissonRoot_pos {δ : ℝ} (hδ : 0 < δ) (ℓ : ℝ) (k : ℤ) : 0 < (poissonRoot δ ℓ k).re := by
  refine re_sqrt_pos ?_
  rw [two_mul_poissonS]
  simp only [Complex.add_re, Complex.ofReal_re, Complex.re_ofReal_mul, Complex.I_re, mul_zero, add_zero]
  positivity

/-- `δ ≤ r_k`. -/
theorem le_re_poissonRoot {δ : ℝ} (hδ : 0 < δ) (ℓ : ℝ) (k : ℤ) : δ ≤ (poissonRoot δ ℓ k).re := by
  rw [re_poissonRoot, Real.le_sqrt hδ.le (by positivity)]
  have : δ ^ 2 ≤ √((δ ^ 2) ^ 2 + (4 * π * k / ℓ) ^ 2) := by
    rw [Real.le_sqrt (by positivity) (by positivity)]
    nlinarith [sq_nonneg (4 * π * k / ℓ)]
  linarith

/-- `r_k ≥ √(2π|k|/ℓ)`. -/
theorem sqrt_le_re_poissonRoot (δ : ℝ) {ℓ : ℝ} (hℓ : 0 < ℓ) (k : ℤ) :
    √(2 * π * |(k : ℝ)| / ℓ) ≤ (poissonRoot δ ℓ k).re := by
  rw [re_poissonRoot]
  refine Real.sqrt_le_sqrt ?_
  have h1 : |4 * π * k / ℓ| ≤ √((δ ^ 2) ^ 2 + (4 * π * k / ℓ) ^ 2) :=
    Real.abs_le_sqrt (by nlinarith [sq_nonneg (δ ^ 2)])
  have h2 : |4 * π * (k : ℝ) / ℓ| = 2 * (2 * π * |(k : ℝ)| / ℓ) := by
    rw [abs_div, abs_mul, abs_mul, abs_of_pos hℓ, abs_of_pos (by positivity : (0 : ℝ) < 4),
      abs_of_pos pi_pos]
    ring
  rw [h2] at h1
  nlinarith [sq_nonneg δ]

/-- `r_1 > δ`. -/
theorem lt_re_poissonRoot_one {δ ℓ : ℝ} (hδ : 0 < δ) (hℓ : 0 < ℓ) : δ < (poissonRoot δ ℓ 1).re := by
  rw [re_poissonRoot, Real.lt_sqrt hδ.le]
  have : δ ^ 2 < √((δ ^ 2) ^ 2 + (4 * π * ((1 : ℤ) : ℝ) / ℓ) ^ 2) := by
    rw [Real.lt_sqrt (by positivity)]
    have : 0 < (4 * π * ((1 : ℤ) : ℝ) / ℓ) ^ 2 := by
      have : (0 : ℝ) < 4 * π * ((1 : ℤ) : ℝ) / ℓ := by push_cast; positivity
      positivity
    linarith
  linarith

/-- `r_k ≥ r_1` for `k ≠ 0`. -/
theorem re_poissonRoot_one_le (δ ℓ : ℝ) {k : ℤ} (hk : k ≠ 0) :
    (poissonRoot δ ℓ 1).re ≤ (poissonRoot δ ℓ k).re := by
  rw [re_poissonRoot, re_poissonRoot]
  refine Real.sqrt_le_sqrt (div_le_div_of_nonneg_right ?_ (by norm_num))
  refine add_le_add_left (Real.sqrt_le_sqrt (add_le_add_right ?_ _)) _
  have hk1 : (1 : ℝ) ≤ |(k : ℝ)| := by
    rw [← Int.cast_abs]
    exact_mod_cast Int.one_le_abs hk
  have hk2 : (1 : ℝ) ≤ (k : ℝ) ^ 2 := by nlinarith [sq_abs (k : ℝ)]
  have e : ∀ x : ℝ, (4 * π * x / ℓ) ^ 2 = (4 * π / ℓ) ^ 2 * x ^ 2 := fun x => by ring
  rw [e, e]
  push_cast
  nlinarith [sq_nonneg (4 * π / ℓ)]

/-! ### Summability of `e^{-c√|k|}` over `ℤ` -/

/-- `Σ_{k∈ℤ} e^{-c√|k|} < ∞` for `c > 0` (compare with `24/(c⁴k²)`, from `e^x ≥ x⁴/4!`). -/
theorem summable_exp_neg_mul_sqrt_abs {c : ℝ} (hc : 0 < c) :
    Summable (fun k : ℤ => exp (-(c * √|(k : ℝ)|))) := by
  refine Summable.of_norm_bounded_eventually ((Real.summable_abs_int_rpow one_lt_two).mul_left (24 / c ^ 4)) ?_
  have hfin : {k : ℤ | k = 0}.Finite := Set.finite_singleton 0
  filter_upwards [hfin.compl_mem_cofinite] with k hk
  simp only [mem_compl_iff, Set.mem_ofPred_eq] at hk
  have hk1 : (1 : ℝ) ≤ |(k : ℝ)| := by
    rw [← Int.cast_abs]
    exact_mod_cast Int.one_le_abs hk
  have hpos : 0 < |(k : ℝ)| := by linarith
  rw [Real.norm_eq_abs, abs_of_pos (exp_pos _), Real.rpow_neg hpos.le, Real.rpow_two]
  have hx : 0 ≤ c * √|(k : ℝ)| := by positivity
  have h4 := Real.pow_div_factorial_le_exp _ hx 4
  have hfac : ((4 : ℕ).factorial : ℝ) = 24 := by norm_num [Nat.factorial]
  rw [hfac] at h4
  have hsq : (√|(k : ℝ)|) ^ 4 = |(k : ℝ)| ^ 2 := by
    rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, Real.sq_sqrt hpos.le]
  have hX : 0 < (c * √|(k : ℝ)|) ^ 4 := by positivity
  rw [mul_pow, hsq] at h4 hX
  rw [exp_neg, inv_le_comm₀ (exp_pos _) (by positivity)]
  calc (24 / c ^ 4 * (|(k : ℝ)| ^ 2)⁻¹)⁻¹ = c ^ 4 * |(k : ℝ)| ^ 2 / 24 := by
        field_simp
    _ ≤ exp (c * √|(k : ℝ)|) := h4

/-! ### Continuity of `t ↦ p_t(v)` on all of `ℝ` (`v ≠ 0`) -/

/-- `p_t(v) ≤ (2/(v²√(2π))) √t` for `v ≠ 0` and every real `t` (from `e^{-x} ≤ 1/x`). -/
theorem heatDens_le_mul_sqrt {v : ℝ} (hv : v ≠ 0) (t : ℝ) :
    heatDens t v ≤ 2 / (v ^ 2 * √(2 * π)) * √t := by
  rcases le_or_gt t 0 with ht | ht
  · rw [heatDens_of_nonpos ht, Real.sqrt_eq_zero'.2 ht, mul_zero]
  have hv2 : 0 < v ^ 2 := by positivity
  have h1 : exp (-v ^ 2 / (2 * t)) ≤ 2 * t / v ^ 2 := by
    have hx : 0 < v ^ 2 / (2 * t) := by positivity
    have := Real.add_one_le_exp (v ^ 2 / (2 * t))
    rw [neg_div, Real.exp_neg, inv_le_comm₀ (exp_pos _) (by positivity)]
    calc (2 * t / v ^ 2)⁻¹ = v ^ 2 / (2 * t) := by rw [inv_div]
      _ ≤ exp (v ^ 2 / (2 * t)) := by linarith
  have hst : 0 < √t := Real.sqrt_pos.2 ht
  have hs2 : 0 < √(2 * π) := Real.sqrt_pos.2 (by positivity)
  unfold heatDens
  rw [Real.sqrt_mul (by positivity) t]
  calc (√(2 * π) * √t)⁻¹ * exp (-v ^ 2 / (2 * t)) ≤ (√(2 * π) * √t)⁻¹ * (2 * t / v ^ 2) :=
        mul_le_mul_of_nonneg_left h1 (by positivity)
    _ = 2 / (v ^ 2 * √(2 * π)) * √t := by
        rw [show (2 : ℝ) * t = 2 * (√t * √t) by rw [Real.mul_self_sqrt ht.le]]
        field_simp

/-- For `v ≠ 0`, `t ↦ p_t(v)` is continuous on all of `ℝ` (it vanishes for `t ≤ 0` and tends to `0` as `t ↓ 0`). -/
theorem continuous_heatDens_left {v : ℝ} (hv : v ≠ 0) : Continuous fun t => heatDens t v := by
  rw [continuous_iff_continuousAt]
  intro t₀
  rcases lt_trichotomy t₀ 0 with h | h | h
  · have : (fun t => heatDens t v) =ᶠ[𝓝 t₀] fun _ => 0 := by
      filter_upwards [Iio_mem_nhds h] with t ht
      exact heatDens_of_nonpos (le_of_lt ht) v
    exact continuousAt_const.congr this.symm
  · subst h
    rw [ContinuousAt, heatDens_of_nonpos le_rfl]
    have hlim : Tendsto (fun t => 2 / (v ^ 2 * √(2 * π)) * √t) (𝓝 0) (𝓝 0) := by
      have := (Real.continuous_sqrt.tendsto 0).const_mul (2 / (v ^ 2 * √(2 * π)))
      simpa using this
    exact squeeze_zero (fun t => heatDens_nonneg t v) (fun t => heatDens_le_mul_sqrt hv t) hlim
  · unfold heatDens
    have hs : √(2 * π * t₀) ≠ 0 := (Real.sqrt_pos.2 (by positivity)).ne'
    have ht : 2 * t₀ ≠ 0 := by positivity
    exact ((Real.continuous_sqrt.comp (continuous_const.mul continuous_id)).continuousAt.inv₀ hs).mul
      (Real.continuous_exp.continuousAt.comp (continuousAt_const.div
        (continuous_const.mul continuous_id).continuousAt ht))

/-- `p_t(v) ≤ (2πt)^{-1/2}`. -/
theorem heatDens_le_inv_sqrt (t v : ℝ) : heatDens t v ≤ (√(2 * π * t))⁻¹ := by
  rcases le_or_gt t 0 with ht | ht
  · rw [heatDens_of_nonpos ht]
    exact inv_nonneg.2 (Real.sqrt_nonneg _)
  unfold heatDens
  refine mul_le_of_le_one_right (inv_nonneg.2 (Real.sqrt_nonneg _)) ?_
  rw [exp_le_one_iff, neg_div]
  exact neg_nonpos.2 (by positivity)

/-! ### The Poisson function `F(τ) = e^{-δ²ℓτ/2} p⁺_{ℓτ}(y,z)` -/

/-- `F(τ) = e^{-δ²(τℓ)/2} p⁺_{τℓ}(y,z)`, as a complex function of `τ ∈ ℝ` (it vanishes for `τ ≤ 0`, `ℓ > 0`); the
blueprint's `F(τ) = 1_{τ>0} e^{-δ²ℓτ/2} p⁺_{ℓτ}(y,z)`. -/
def poissonF (δ ℓ y z : ℝ) (τ : ℝ) : ℂ := ((exp (-(δ ^ 2 * (τ * ℓ) / 2)) * killedDens (τ * ℓ) y z : ℝ) : ℂ)

theorem poissonF_of_nonpos (δ : ℝ) {ℓ : ℝ} (hℓ : 0 < ℓ) (y z : ℝ) {τ : ℝ} (hτ : τ ≤ 0) :
    poissonF δ ℓ y z τ = 0 := by
  rw [poissonF, killedDens_of_nonpos (mul_nonpos_of_nonpos_of_nonneg hτ hℓ.le), mul_zero, Complex.ofReal_zero]

theorem continuous_poissonF (δ ℓ : ℝ) {y z : ℝ} (hyz : y ≠ z) (hyz' : z + y ≠ 0) :
    Continuous (poissonF δ ℓ y z) := by
  have h1 := continuous_heatDens_left (sub_ne_zero.2 hyz.symm)
  have h2 := continuous_heatDens_left hyz'
  unfold poissonF killedDens
  refine Complex.continuous_ofReal.comp ?_
  refine (by fun_prop : Continuous fun τ : ℝ => exp (-(δ ^ 2 * (τ * ℓ) / 2))).mul ?_
  exact (h1.comp (continuous_id.mul continuous_const)).sub (h2.comp (continuous_id.mul continuous_const))

/-- `|F(τ)| ≤ (2πℓ)^{-1/2} e^{-(δ²ℓ/2)τ}` for `τ ≥ 1`. -/
theorem norm_poissonF_le {δ ℓ : ℝ} (hℓ : 0 < ℓ) {y z : ℝ} (hy : 0 ≤ y) (hz : 0 ≤ z) {τ : ℝ} (hτ : 1 ≤ τ) :
    ‖poissonF δ ℓ y z τ‖ ≤ (√(2 * π * ℓ))⁻¹ * exp (-(δ ^ 2 * ℓ / 2) * τ) := by
  rw [poissonF, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (mul_nonneg (exp_pos _).le (killedDens_nonneg _ hy hz))]
  have hτℓ : ℓ ≤ τ * ℓ := le_mul_of_one_le_left hℓ.le hτ
  have hk : killedDens (τ * ℓ) y z ≤ (√(2 * π * ℓ))⁻¹ :=
    (killedDens_le_heatDens _ _ _).trans ((heatDens_le_inv_sqrt _ _).trans
      (inv_anti₀ (Real.sqrt_pos.2 (by positivity)) (Real.sqrt_le_sqrt (by nlinarith [pi_pos]))))
  rw [mul_comm ((√(2 * π * ℓ))⁻¹)]
  refine mul_le_mul (le_of_eq ?_) hk (killedDens_nonneg _ hy hz) (exp_pos _).le
  congr 1
  ring

/-- `F = O(|τ|^{-2})` at `±∞` (it vanishes near `-∞` and decays exponentially near `+∞`). -/
theorem poissonF_isBigO {δ ℓ : ℝ} (hδ : 0 < δ) (hℓ : 0 < ℓ) {y z : ℝ} (hy : 0 ≤ y) (hz : 0 ≤ z) :
    poissonF δ ℓ y z =O[cocompact ℝ] fun x : ℝ => |x| ^ (-(2 : ℝ)) := by
  rw [cocompact_eq_atBot_atTop, isBigO_sup]
  constructor
  · refine (isBigO_zero _ _).congr' ?_ EventuallyEq.rfl
    filter_upwards [eventually_le_atBot 0] with τ hτ
    exact (poissonF_of_nonpos δ hℓ y z hτ).symm
  · have h1 : poissonF δ ℓ y z =O[atTop] fun τ : ℝ => exp (-(δ ^ 2 * ℓ / 2) * τ) := by
      refine IsBigO.of_bound ((√(2 * π * ℓ))⁻¹) ?_
      filter_upwards [eventually_ge_atTop 1] with τ hτ
      rw [Real.norm_eq_abs, abs_of_pos (exp_pos _)]
      exact norm_poissonF_le hℓ hy hz hτ
    have h2 : (fun τ : ℝ => exp (-(δ ^ 2 * ℓ / 2) * τ)) =o[atTop] fun τ : ℝ => τ ^ (-(2 : ℝ)) :=
      isLittleO_exp_neg_mul_rpow_atTop (by positivity) _
    have h3 : (fun τ : ℝ => τ ^ (-(2 : ℝ))) =ᶠ[atTop] fun τ : ℝ => |τ| ^ (-(2 : ℝ)) := by
      filter_upwards [eventually_ge_atTop 0] with τ hτ
      rw [abs_of_nonneg hτ]
    exact h1.trans (h2.isBigO.congr' EventuallyEq.rfl h3)

/-- **The Fourier coefficients of `F`**: `F̂(k) = ℓ⁻¹ ∫_0^∞ e^{-s_k t} p⁺_t(y,z) dt = ℓ⁻¹ R_{λ_k}(y,z)` (blueprint C,
proof of Lemma 11.1 (b), via K4). -/
theorem fourier_poissonF {δ ℓ : ℝ} (hδ : 0 < δ) (hℓ : 0 < ℓ) {y z : ℝ} (hyz : 0 ≤ z + y) (k : ℤ) :
    𝓕 (poissonF δ ℓ y z) k = (ℓ⁻¹ : ℂ) * resolventRC (poissonRoot δ ℓ k) y z := by
  rw [Real.fourier_real_eq_integral_exp_smul]
  simp only [smul_eq_mul]
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Ioi 0) (fun τ hτ => by
    simp only [mem_Ioi, not_lt] at hτ
    rw [poissonF_of_nonpos δ hℓ y z hτ, mul_zero])]
  set g : ℝ → ℂ := fun t => Complex.exp (-(poissonS δ ℓ k * t)) * killedDens t y z with hg
  have e : ∀ τ : ℝ, Complex.exp (↑(-2 * π * τ * k) * Complex.I) * poissonF δ ℓ y z τ = g (τ * ℓ) := by
    intro τ
    simp only [hg, poissonF, poissonS]
    push_cast
    rw [← mul_assoc, ← Complex.exp_add]
    have hℓc : (ℓ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hℓ.ne'
    congr 2
    field_simp
    ring
  simp_rw [e]
  rw [integral_comp_mul_right_Ioi g 0 hℓ, zero_mul, hg, integral_cexp_mul_killedDens_sqrt (by
    rw [poissonS_re]; positivity) hyz, Complex.real_smul, Complex.ofReal_inv]
  rfl

/-! ### Summability of the Fourier coefficients and Poisson summation -/

/-- `|R_{λ_k}(y,z)| ≤ R_δ(y,z) e^{-(r_k - δ)(z-y)}` for `0 ≤ y ≤ z`. -/
theorem norm_resolventRC_poissonRoot_le {δ : ℝ} (hδ : 0 < δ) (ℓ : ℝ) {y z : ℝ} (hy : 0 ≤ y) (hyz : y ≤ z)
    (k : ℤ) :
    ‖resolventRC (poissonRoot δ ℓ k) y z‖ ≤
      resolventR δ y z * exp (-(((poissonRoot δ ℓ k).re - δ) * (z - y))) :=
  norm_resolventRC_le hδ (le_re_poissonRoot hδ ℓ k) hy hyz

/-- The Fourier coefficients `R_{λ_k}(y,z)`, `k ∈ ℤ`, are summable for `0 ≤ y < z` (they are
`O(e^{-(z-y)√(2π|k|/ℓ)})`). -/
theorem summable_resolventRC_poissonRoot {δ ℓ : ℝ} (hδ : 0 < δ) (hℓ : 0 < ℓ) {y z : ℝ} (hy : 0 ≤ y)
    (hyz : y < z) :
    Summable fun k : ℤ => resolventRC (poissonRoot δ ℓ k) y z := by
  have hzy : 0 < z - y := sub_pos.2 hyz
  have hc : 0 < (z - y) * √(2 * π / ℓ) := mul_pos hzy (Real.sqrt_pos.2 (by positivity))
  refine Summable.of_norm_bounded ((summable_exp_neg_mul_sqrt_abs hc).mul_left
    (resolventR δ y z * exp (δ * (z - y)))) fun k => ?_
  refine (norm_resolventRC_poissonRoot_le hδ ℓ hy hyz.le k).trans ?_
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (resolventR_nonneg hδ hy (hy.trans hyz.le))
  rw [← exp_add]
  refine exp_le_exp.2 ?_
  have h1 := sqrt_le_re_poissonRoot δ hℓ k
  have h2 : √(2 * π * |(k : ℝ)| / ℓ) = √(2 * π / ℓ) * √|(k : ℝ)| := by
    rw [show 2 * π * |(k : ℝ)| / ℓ = 2 * π / ℓ * |(k : ℝ)| by ring, Real.sqrt_mul (by positivity)]
  have key : (z - y) * √(2 * π / ℓ) * √|(k : ℝ)| ≤ (z - y) * (poissonRoot δ ℓ k).re := by
    rw [mul_assoc, ← h2]
    exact mul_le_mul_of_nonneg_left h1 hzy.le
  nlinarith [key]

/-- **Poisson summation for the sampled Green function** (blueprint C, proof of Lemma 11.1 (b)): for `0 ≤ y < z`,
`G_{δ,ℓ}(y,z) = Σ_{k∈ℤ} ℓ⁻¹ R_{λ_k}(y,z)`, `λ_k = √(δ² + 4πik/ℓ)`. -/
theorem sampledGreenOne_eq_tsum {δ ℓ : ℝ} (hδ : 0 < δ) (hℓ : 0 < ℓ) {y z : ℝ} (hy : 0 ≤ y) (hyz : y < z) :
    (sampledGreenOne δ ℓ y z : ℂ) = ∑' k : ℤ, (ℓ⁻¹ : ℂ) * resolventRC (poissonRoot δ ℓ k) y z := by
  have hz : 0 ≤ z := hy.trans hyz.le
  have hzy : 0 ≤ z + y := by linarith
  have hsF : Summable fun k : ℤ => 𝓕 (poissonF δ ℓ y z) k := by
    simp_rw [fourier_poissonF hδ hℓ hzy]
    exact (summable_resolventRC_poissonRoot hδ hℓ hy hyz).mul_left _
  have hP := Real.tsum_eq_tsum_fourier_of_rpow_decay_of_summable
    (continuous_poissonF δ ℓ hyz.ne (by linarith : z + y ≠ 0)) one_lt_two (poissonF_isBigO hδ hℓ hy hz) hsF 0
  simp_rw [fourier_poissonF hδ hℓ hzy, fourier_coe_apply] at hP
  simp only [zero_add, Complex.ofReal_zero, mul_zero, zero_div, Complex.exp_zero, mul_one] at hP
  rw [← hP]
  -- the left side: `Σ_{n∈ℤ} F(n) = Σ_{n≥1} F(n) = G_{δ,ℓ}(y,z)`
  have hsumR : Summable fun n : ℕ => exp (-(δ ^ 2 * ((n + 1) * ℓ) / 2)) * killedDens ((n + 1) * ℓ) y z := by
    refine (summable_and_sampledGreen_le hδ hℓ le_rfl hy hz).1.congr fun n => ?_
    rw [show ℓ + (n : ℝ) * ℓ = (n + 1) * ℓ by ring]
  have hterm : ∀ n : ℕ, poissonF δ ℓ y z (((n + 1 : ℕ) : ℤ) : ℝ) =
      ((exp (-(δ ^ 2 * ((n + 1) * ℓ) / 2)) * killedDens ((n + 1) * ℓ) y z : ℝ) : ℂ) := by
    intro n
    rw [poissonF, show (((n + 1 : ℕ) : ℤ) : ℝ) = (n : ℝ) + 1 by push_cast; ring]
  have hsumC : Summable fun n : ℕ => poissonF δ ℓ y z ((n : ℤ) : ℝ) := by
    rw [← summable_nat_add_iff 1]
    refine (Complex.summable_ofReal.2 hsumR).congr fun n => ?_
    rw [← hterm n]
  have hneg : ∀ n : ℕ, poissonF δ ℓ y z ((-((n : ℤ) + 1) : ℤ) : ℝ) = 0 := fun n =>
    poissonF_of_nonpos δ hℓ y z (by push_cast; linarith [(n.cast_nonneg : (0 : ℝ) ≤ n)])
  have hsneg : Summable fun n : ℕ => poissonF δ ℓ y z ((-((n : ℤ) + 1) : ℤ) : ℝ) := by
    simp only [hneg]
    exact summable_zero
  rw [tsum_of_nat_of_neg_add_one (f := fun n : ℤ => poissonF δ ℓ y z n) hsumC hsneg]
  have e0 : ∑' n : ℕ, poissonF δ ℓ y z ((-((n : ℤ) + 1) : ℤ) : ℝ) = 0 := by
    simp only [hneg, tsum_zero]
  rw [e0, add_zero, hsumC.tsum_eq_zero_add]
  have e1 : poissonF δ ℓ y z (((0 : ℕ) : ℤ) : ℝ) = 0 := poissonF_of_nonpos δ hℓ y z (by simp)
  rw [e1, zero_add]
  have e2 : ∑' n : ℕ, poissonF δ ℓ y z (((n + 1 : ℕ) : ℤ) : ℝ) =
      ∑' n : ℕ, ((exp (-(δ ^ 2 * ((n + 1) * ℓ) / 2)) * killedDens ((n + 1) * ℓ) y z : ℝ) : ℂ) :=
    tsum_congr hterm
  rw [e2, ← Complex.ofReal_tsum, sampledGreenOne]

/-! ### Lemma 11.1 (b) -/

/-- The rate `c = (r_1 - δ)/4` of Lemma 11.1 (b), `r_1 = Re √(δ² + 4πi/ℓ)`. -/
def poissonRate (δ ℓ : ℝ) : ℝ := ((poissonRoot δ ℓ 1).re - δ) / 4

/-- The constant `C₂ = ℓ⁻¹ e^{δ/2} Σ_{k≠0} e^{-√(2π|k|/ℓ)/2}` of Lemma 11.1 (b). -/
def poissonConst (δ ℓ : ℝ) : ℝ :=
  ℓ⁻¹ * exp (δ / 2) * ∑' k : ℤ, if k = 0 then 0 else exp (-(√(2 * π * |(k : ℝ)| / ℓ) / 2))

/-- `c = (Re √(δ² + 4πi/ℓ) - δ)/4`, in the blueprint's notation. -/
theorem poissonRate_eq (δ ℓ : ℝ) :
    poissonRate δ ℓ = ((Complex.sqrt ((δ : ℂ) ^ 2 + 4 * π * Complex.I / ℓ)).re - δ) / 4 := by
  rw [poissonRate, poissonRoot_eq]
  simp

theorem poissonRate_pos {δ ℓ : ℝ} (hδ : 0 < δ) (hℓ : 0 < ℓ) : 0 < poissonRate δ ℓ := by
  rw [poissonRate]
  linarith [lt_re_poissonRoot_one hδ hℓ]

theorem summable_ite_exp_neg_sqrt {ℓ : ℝ} (hℓ : 0 < ℓ) :
    Summable fun k : ℤ => if k = 0 then (0 : ℝ) else exp (-(√(2 * π * |(k : ℝ)| / ℓ) / 2)) := by
  have hc : 0 < √(2 * π / ℓ) / 2 := by
    have := Real.sqrt_pos.2 (by positivity : (0 : ℝ) < 2 * π / ℓ)
    positivity
  refine Summable.of_nonneg_of_le (fun k => ?_) (fun k => ?_) (summable_exp_neg_mul_sqrt_abs hc)
  · split_ifs
    · exact le_rfl
    · exact (exp_pos _).le
  · split_ifs
    · exact (exp_pos _).le
    · refine le_of_eq (congrArg exp ?_)
      rw [show 2 * π * |(k : ℝ)| / ℓ = 2 * π / ℓ * |(k : ℝ)| by ring, Real.sqrt_mul (by positivity)]
      ring

theorem poissonConst_nonneg (δ : ℝ) {ℓ : ℝ} (hℓ : 0 < ℓ) : 0 ≤ poissonConst δ ℓ := by
  rw [poissonConst]
  refine mul_nonneg (by positivity) (tsum_nonneg fun k => ?_)
  split_ifs
  · exact le_rfl
  · exact (exp_pos _).le

/-- The pointwise estimate behind Lemma 11.1 (b): for `k ≠ 0`, `z - y ≥ 1` and `z - y ≥ z/2`,
`e^{-(r_k - δ)(z-y)} ≤ e^{-cz} e^{δ/2} e^{-√(2π|k|/ℓ)/2}`. -/
theorem exp_neg_mul_le_poisson {δ ℓ : ℝ} (hδ : 0 < δ) (hℓ : 0 < ℓ) {y z : ℝ} (h1 : 1 ≤ z - y)
    (h2 : z / 2 ≤ z - y) {k : ℤ} (hk : k ≠ 0) :
    exp (-(((poissonRoot δ ℓ k).re - δ) * (z - y))) ≤
      exp (-(poissonRate δ ℓ * z)) * (exp (δ / 2) * exp (-(√(2 * π * |(k : ℝ)| / ℓ) / 2))) := by
  rw [← exp_add, ← exp_add]
  refine exp_le_exp.2 ?_
  have hA := re_poissonRoot_one_le δ ℓ hk
  have hB := lt_re_poissonRoot_one hδ hℓ
  have hS := sqrt_le_re_poissonRoot δ hℓ k
  rw [poissonRate]
  set A := (poissonRoot δ ℓ k).re - δ
  set B := (poissonRoot δ ℓ 1).re - δ
  have hAB : B ≤ A := by simp only [A, B]; linarith
  have hB0 : 0 < B := by simp only [B]; linarith
  nlinarith [mul_nonneg (sub_nonneg.2 hAB) (by linarith : (0 : ℝ) ≤ z - y),
    mul_nonneg (by linarith : (0 : ℝ) ≤ A) (sub_nonneg.2 h1), mul_nonneg hB0.le (sub_nonneg.2 h2)]

/-- **Lemma 11.1 (b)** (blueprint C §C.11.1): for `δ, ℓ > 0`, `0 ≤ y ≤ z/2` and `z ≥ 2`,
`|G_{δ,ℓ}(y,z) - ℓ⁻¹ R_δ(y,z)| ≤ C₂ R_δ(y,z) e^{-cz}`, with `c = (r_1 - δ)/4 > 0` (`poissonRate`, `r_1 = Re √(δ² + 4πi/ℓ)`)
and `C₂ = ℓ⁻¹ e^{δ/2} Σ_{k≠0} e^{-√(2π|k|/ℓ)/2}` (`poissonConst`). -/
theorem abs_sampledGreenOne_sub_le {δ ℓ : ℝ} (hδ : 0 < δ) (hℓ : 0 < ℓ) {y z : ℝ} (hy : 0 ≤ y)
    (hyz : y ≤ z / 2) (hz : 2 ≤ z) :
    |sampledGreenOne δ ℓ y z - ℓ⁻¹ * resolventR δ y z| ≤
      poissonConst δ ℓ * resolventR δ y z * exp (-(poissonRate δ ℓ * z)) := by
  have hyz' : y < z := by linarith
  have h1 : 1 ≤ z - y := by linarith
  have h2 : z / 2 ≤ z - y := by linarith
  have hR : 0 ≤ resolventR δ y z := resolventR_nonneg hδ hy (by linarith)
  set T : ℤ → ℂ := fun k => (ℓ⁻¹ : ℂ) * resolventRC (poissonRoot δ ℓ k) y z with hT_def
  have hT : Summable T := (summable_resolventRC_poissonRoot hδ hℓ hy hyz').mul_left _
  have hP := sampledGreenOne_eq_tsum hδ hℓ hy hyz'
  rw [hT.tsum_eq_add_tsum_ite 0] at hP
  have hT0 : T 0 = ((ℓ⁻¹ * resolventR δ y z : ℝ) : ℂ) := by
    simp only [hT_def, poissonRoot_zero hδ, resolventRC_ofReal]
    push_cast
    rfl
  rw [hT0] at hP
  have hdiff : ((sampledGreenOne δ ℓ y z - ℓ⁻¹ * resolventR δ y z : ℝ) : ℂ) =
      ∑' k : ℤ, if k = 0 then 0 else T k := by
    rw [Complex.ofReal_sub, hP]
    ring
  -- the bound on the terms
  set E : ℤ → ℝ := fun k => if k = 0 then 0 else exp (-(√(2 * π * |(k : ℝ)| / ℓ) / 2)) with hE_def
  set K : ℝ := ℓ⁻¹ * resolventR δ y z * exp (-(poissonRate δ ℓ * z)) * exp (δ / 2) with hK_def
  have hK : 0 ≤ K := by positivity
  have hbound : ∀ k : ℤ, ‖(if k = 0 then 0 else T k : ℂ)‖ ≤ K * E k := by
    intro k
    by_cases hk : k = 0
    · simp only [hk, ↓reduceIte, norm_zero, hE_def, mul_zero, le_refl]
    · simp only [hk, ↓reduceIte, hE_def, hT_def]
      rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hℓ]
      refine (mul_le_mul_of_nonneg_left (norm_resolventRC_poissonRoot_le hδ ℓ hy hyz'.le k)
        (inv_nonneg.2 hℓ.le)).trans ?_
      have := exp_neg_mul_le_poisson hδ hℓ h1 h2 hk
      rw [hK_def]
      calc ℓ⁻¹ * (resolventR δ y z * exp (-(((poissonRoot δ ℓ k).re - δ) * (z - y))))
          ≤ ℓ⁻¹ * (resolventR δ y z * (exp (-(poissonRate δ ℓ * z)) *
              (exp (δ / 2) * exp (-(√(2 * π * |(k : ℝ)| / ℓ) / 2))))) := by
            gcongr
        _ = ℓ⁻¹ * resolventR δ y z * exp (-(poissonRate δ ℓ * z)) * exp (δ / 2) *
              exp (-(√(2 * π * |(k : ℝ)| / ℓ) / 2)) := by ring
  have hE : Summable E := summable_ite_exp_neg_sqrt hℓ
  have hnorm : Summable fun k : ℤ => ‖(if k = 0 then 0 else T k : ℂ)‖ :=
    Summable.of_nonneg_of_le (fun k => norm_nonneg _) hbound (hE.mul_left K)
  rw [← Real.norm_eq_abs, ← Complex.norm_real, hdiff]
  calc ‖∑' k : ℤ, (if k = 0 then 0 else T k : ℂ)‖ ≤ ∑' k : ℤ, ‖(if k = 0 then 0 else T k : ℂ)‖ :=
        norm_tsum_le_tsum_norm hnorm
    _ ≤ ∑' k : ℤ, K * E k := Summable.tsum_le_tsum hbound hnorm (hE.mul_left K)
    _ = K * ∑' k : ℤ, E k := tsum_mul_left
    _ = poissonConst δ ℓ * resolventR δ y z * exp (-(poissonRate δ ℓ * z)) := by
        rw [hK_def, poissonConst, hE_def]
        ring

/-- **Lemma 11.1 (b)**, existential form: there are `C₂ ≥ 0` and `c > 0` (depending only on `δ, ℓ`) with
`|G_{δ,ℓ}(y,z) - ℓ⁻¹ R_δ(y,z)| ≤ C₂ R_δ(y,z) e^{-cz}` whenever `0 ≤ y ≤ z/2` and `z ≥ 2`. -/
theorem exists_abs_sampledGreenOne_sub_le {δ ℓ : ℝ} (hδ : 0 < δ) (hℓ : 0 < ℓ) :
    ∃ C₂ c : ℝ, 0 ≤ C₂ ∧ 0 < c ∧ ∀ y z : ℝ, 0 ≤ y → y ≤ z / 2 → 2 ≤ z →
      |sampledGreenOne δ ℓ y z - ℓ⁻¹ * resolventR δ y z| ≤ C₂ * resolventR δ y z * exp (-(c * z)) :=
  ⟨poissonConst δ ℓ, poissonRate δ ℓ, poissonConst_nonneg δ hℓ, poissonRate_pos hδ hℓ,
    fun _ _ hy hyz hz => abs_sampledGreenOne_sub_le hδ hℓ hy hyz hz⟩

end MinkowskiContent.Killed
