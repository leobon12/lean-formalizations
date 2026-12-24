/-
Copyright (c) 2026 InteractingSLE contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import QuantumZipper.Common.Basic
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.ExpDecay

/-!
# Aux. lemmas 110 and 112: the dipolar reference and aggregation (deterministic content)

Packet PROVE-SEC7-C (specification §7.3, `source/spec/p337-384.md` L559–L680, pp. 363–369).

* **Aux. lemma 110** (a dipolar reference with a prescribed finite overshoot): for `s ∈ (d, c)`, `d = κ/2 − 4`,
  `c = d + 2`, and `r = κ − 6 − s`, the strip drift `σ = (r − s)/2 = κ/2 − 3 − s` lies in `(−1, 1)`
  (`aux110Sigma_eq`, `aux110Sigma_mem_Ioo`) and the endpoint charges satisfy `r + s = κ − 6`, so no force weight is
  added at the old target. The chart `F(z) = tanh(z/2) = (e^z − 1)/(e^z + 1)` (`aux110StripMap_eq_tanh`) maps the strip
  `{0 < Im z < π}` bijectively onto `ℍ` (`bijOn_aux110StripMap`), fixes `0`, and sends the strip ends to `±1`
  (`tendsto_aux110StripMap_atTop`, `tendsto_aux110StripMap_atBot`). The endpoint density of (DE1),
  `e^{2σx/κ} cosh(x/2)^{−4/κ}`, is integrable on `ℝ` because `|σ| < 1` (`integrable_aux110Density`), so `Z < ∞`, and
  every nonempty open interval has positive mass (`setIntegral_aux110Density_Ioo_pos`).
* **Aux. lemma 112** (aggregation during a one-sided driver phase): the drift error of aggregating the right group at
  its nearest mark obeys `|e_t| ≤ B w / R_t² ≤ 4 B w / D_t²` (`aux112_abs_error_le`, `aux112_error_bound_D`); the
  cross-gap satisfies `(D²)' = 2D (2/R + 2/L) ≥ 16` (`aux112_sixteen_le`), whence `D_t² ≥ D_σ² + 16(t − σ)`; and the
  energy integral is `16B²w²/κ · ∫₀^∞ ds/(D_σ² + 16s)² = B²w²/(κ D_σ²)` (`aux112_integral_inv_sq`,
  `aux112_energy_eq`).
-/

set_option autoImplicit false

noncomputable section

open Set Filter Topology MeasureTheory
open QuantumZipper (H)

namespace InteractingSLE

namespace Sec7

/-! ### Aux. lemma 112: the drift error and its energy -/

/-- Aux. lemma 112: with right marks `V_i ≥ V_{i₀} = W + R` (`R > 0`) of spread at most `w`, the drift error
`e = ∑ᵢ ρᵢ (1/(W − Vᵢ) − 1/(W − V_{i₀}))` of aggregating the right group at its nearest mark satisfies
`|e| ≤ B w / R²` with `B = ∑ |ρᵢ|`. -/
theorem aux112_abs_error_le {n : ℕ} (ρ : Fin n → ℝ) {W R w : ℝ} {V : Fin n → ℝ} (i₀ : Fin n)
    (hR : 0 < R) (hnear : V i₀ - W = R) (hV : ∀ i, V i₀ ≤ V i) (hspread : ∀ i, V i - V i₀ ≤ w) :
    |∑ i, ρ i * (1 / (W - V i) - 1 / (W - V i₀))| ≤ (∑ i, |ρ i|) * w / R ^ 2 := by
  have hterm : ∀ i, |1 / (W - V i) - 1 / (W - V i₀)| ≤ w / R ^ 2 := by
    intro i
    have hi : R ≤ V i - W := by linarith [hV i]
    have hpos : 0 < V i - W := lt_of_lt_of_le hR hi
    have e : 1 / (W - V i) - 1 / (W - V i₀) = (V i - V i₀) / ((V i - W) * (V i₀ - W)) := by
      have h1 : W - V i ≠ 0 := by linarith
      have h2 : W - V i₀ ≠ 0 := by linarith
      have h3 : V i - W ≠ 0 := by linarith
      have h4 : V i₀ - W ≠ 0 := by linarith
      field_simp
      ring
    rw [e, hnear, abs_div, abs_of_nonneg (by linarith [hV i]), abs_of_pos (mul_pos hpos hR)]
    rw [div_le_div_iff₀ (mul_pos hpos hR) (pow_pos hR 2)]
    have hw : 0 ≤ w := le_trans (by linarith [hV i]) (hspread i)
    calc (V i - V i₀) * R ^ 2 ≤ w * R ^ 2 := mul_le_mul_of_nonneg_right (hspread i) (sq_nonneg R)
      _ = w * (R * R) := by ring
      _ ≤ w * ((V i - W) * R) := mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right hi hR.le) hw
  calc |∑ i, ρ i * (1 / (W - V i) - 1 / (W - V i₀))|
      ≤ ∑ i, |ρ i * (1 / (W - V i) - 1 / (W - V i₀))| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i, |ρ i| * (w / R ^ 2) := by
        refine Finset.sum_le_sum fun i _ => ?_
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left (hterm i) (abs_nonneg _)
    _ = (∑ i, |ρ i|) * w / R ^ 2 := by rw [← Finset.sum_mul]; ring

/-- Aux. lemma 112: on the phase `R ≥ D/2`, so `B w / R² ≤ 4 B w / D²`. -/
theorem aux112_error_bound_D {B w R D : ℝ} (hB : 0 ≤ B) (hw : 0 ≤ w) (hD : 0 < D) (hR : D / 2 ≤ R) :
    B * w / R ^ 2 ≤ 4 * B * w / D ^ 2 := by
  have hR0 : 0 < R := lt_of_lt_of_le (half_pos hD) hR
  rw [div_le_div_iff₀ (pow_pos hR0 2) (pow_pos hD 2)]
  have h1 : D ^ 2 ≤ 4 * R ^ 2 := by nlinarith
  have hBw : 0 ≤ B * w := mul_nonneg hB hw
  nlinarith

/-- Aux. lemma 112: the cross-gap `D = L + R` moves by `D' = 2/R + 2/L`, so `(D²)' = 2D(2/R + 2/L) ≥ 16`. -/
theorem aux112_sixteen_le {L R : ℝ} (hL : 0 < L) (hR : 0 < R) : 16 ≤ 2 * (L + R) * (2 / R + 2 / L) := by
  have e : 2 * (L + R) * (2 / R + 2 / L) = 4 * (L + R) ^ 2 / (L * R) := by field_simp; ring
  rw [e, le_div_iff₀ (mul_pos hL hR)]
  nlinarith [sq_nonneg (L - R)]

/-- Aux. lemma 112: `∫₀^∞ ds / (D² + 16 s)² = 1/(16 D²)`. -/
theorem aux112_integral_inv_sq {D : ℝ} (hD : 0 < D) :
    ∫ s in Ioi (0 : ℝ), 1 / (D ^ 2 + 16 * s) ^ 2 = 1 / (16 * D ^ 2) := by
  have hD2 : 0 < D ^ 2 := pow_pos hD 2
  have hderiv : ∀ s ∈ Ici (0 : ℝ),
      HasDerivAt (fun s => -(1 / (16 * (D ^ 2 + 16 * s)))) (1 / (D ^ 2 + 16 * s) ^ 2) s := by
    intro s hs
    have hs' : 0 ≤ s := hs
    have hne : D ^ 2 + 16 * s ≠ 0 := by positivity
    have h1 : HasDerivAt (fun s : ℝ => 16 * (D ^ 2 + 16 * s)) (16 * 16) s := by
      have := ((hasDerivAt_id' s).const_mul 16).const_add (D ^ 2)
      have := this.const_mul 16
      simpa using this
    have h2 := (h1.inv (by positivity)).neg
    refine (h2.congr_deriv ?_).congr_of_eventuallyEq (Eventually.of_forall fun x => by simp [one_div])
    field_simp
  have hlim : Tendsto (fun s : ℝ => -(1 / (16 * (D ^ 2 + 16 * s)))) atTop (𝓝 0) := by
    have h : Tendsto (fun s : ℝ => 16 * (D ^ 2 + 16 * s)) atTop atTop := by
      apply Tendsto.const_mul_atTop (by norm_num : (0 : ℝ) < 16)
      exact tendsto_atTop_add_const_left _ _ (Tendsto.const_mul_atTop (by norm_num) tendsto_id)
    simpa using (h.inv_tendsto_atTop).neg
  have hint := integrableOn_Ioi_deriv_of_nonneg' hderiv (fun s _ => by positivity) hlim
  rw [integral_Ioi_of_hasDerivAt_of_tendsto' hderiv hint hlim]
  simp

/-- Aux. lemma 112: the energy bound `16B²w²/κ · ∫₀^∞ ds/(D_σ² + 16s)² = B²w²/(κ D_σ²)`. -/
theorem aux112_energy_eq {κ B w D : ℝ} (hκ : 0 < κ) (hD : 0 < D) :
    16 * B ^ 2 * w ^ 2 / κ * ∫ s in Ioi (0 : ℝ), 1 / (D ^ 2 + 16 * s) ^ 2 = B ^ 2 * w ^ 2 / (κ * D ^ 2) := by
  rw [aux112_integral_inv_sq hD]
  have := hκ.ne'
  have := (pow_pos hD 2).ne'
  field_simp


/-! ### Aux. lemma 110: the parameters -/

/-- Aux. lemma 110: `σ = (r − s)/2` with `r = κ − 6 − s` equals `κ/2 − 3 − s`. -/
theorem aux110Sigma_eq (κ s : ℝ) : ((κ - 6 - s) - s) / 2 = κ / 2 - 3 - s := by ring

/-- Aux. lemma 110: for `s ∈ (d, c)`, `d = κ/2 − 4`, `c = d + 2`, the strip drift `σ = κ/2 − 3 − s` lies in
`(−1, 1)`. -/
theorem aux110Sigma_mem_Ioo {κ s : ℝ} (hd : κ / 2 - 4 < s) (hc : s < κ / 2 - 4 + 2) :
    κ / 2 - 3 - s ∈ Ioo (-1 : ℝ) 1 :=
  ⟨by linarith, by linarith⟩

/-- Aux. lemma 110: the endpoint charges satisfy `r + s = κ − 6`, so conformal covariance assigns no force weight
at the old target. -/
theorem aux110_charges (κ s : ℝ) : (κ - 6 - s) + s = κ - 6 := by ring

/-! ### Aux. lemma 110: the chart `F(z) = tanh(z/2)` -/

/-- The strip `{0 < Im z < π}`. -/
def aux110Strip : Set ℂ := {z | 0 < z.im ∧ z.im < Real.pi}

/-- `F(z) = tanh(z/2)`, written `(e^z − 1)/(e^z + 1)`. -/
def aux110StripMap (z : ℂ) : ℂ := (Complex.exp z - 1) / (Complex.exp z + 1)

/-- The inverse chart `v ↦ log((1 + v)/(1 − v))`. -/
def aux110StripMapInv (v : ℂ) : ℂ := Complex.log ((1 + v) / (1 - v))

theorem aux110StripMap_eq_tanh {z : ℂ} (hc : Complex.cosh (z / 2) ≠ 0) :
    aux110StripMap z = Complex.tanh (z / 2) := by
  have hu : Complex.exp (z / 2) ≠ 0 := Complex.exp_ne_zero _
  have hz : Complex.exp z = Complex.exp (z / 2) ^ 2 := by
    rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring
  rw [Complex.tanh_eq_sinh_div_cosh, Complex.sinh, Complex.cosh, aux110StripMap, hz, Complex.exp_neg]
  have h2 : Complex.exp (z / 2) ^ 2 + 1 ≠ 0 := by
    intro h; apply hc
    rw [Complex.cosh, Complex.exp_neg]
    have : Complex.exp (z / 2) + (Complex.exp (z / 2))⁻¹ = (Complex.exp (z / 2) ^ 2 + 1) / Complex.exp (z / 2) := by
      field_simp
    rw [this, h]; simp
  field_simp

@[simp] theorem aux110StripMap_zero : aux110StripMap 0 = 0 := by simp [aux110StripMap]

/-- The Möbius part `u ↦ (u − 1)/(u + 1)` has `Im = 2 Im u / |u + 1|²`. -/
theorem im_mobius_aux110 (u : ℂ) : ((u - 1) / (u + 1)).im = 2 * u.im / Complex.normSq (u + 1) := by
  simp only [Complex.div_im, Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im,
    Complex.one_re, Complex.one_im]
  ring

theorem exp_mem_H_of_mem_aux110Strip {z : ℂ} (hz : z ∈ aux110Strip) : Complex.exp z ∈ H := by
  show 0 < (Complex.exp z).im
  rw [Complex.exp_im]
  exact mul_pos (Real.exp_pos _) (Real.sin_pos_of_pos_of_lt_pi hz.1 hz.2)

theorem aux110StripMap_mem_H {z : ℂ} (hz : z ∈ aux110Strip) : aux110StripMap z ∈ H := by
  have hu : 0 < (Complex.exp z).im := exp_mem_H_of_mem_aux110Strip hz
  have hne : Complex.exp z + 1 ≠ 0 := by
    intro h; have := congrArg Complex.im h; simp at this; linarith
  show 0 < (aux110StripMap z).im
  rw [aux110StripMap, im_mobius_aux110]
  exact div_pos (by linarith) (Complex.normSq_pos.2 hne)

theorem aux110StripMapInv_mem {v : ℂ} (hv : v ∈ H) : aux110StripMapInv v ∈ aux110Strip := by
  have hv' : 0 < v.im := hv
  have hne : 1 - v ≠ 0 := by intro h; have := congrArg Complex.im h; simp at this; linarith
  -- `(1 + v)/(1 − v)` lies in `ℍ`: its imaginary part is `2 Im v / |1 − v|²`
  have him : 0 < ((1 + v) / (1 - v)).im := by
    have e : ((1 + v) / (1 - v)).im = 2 * v.im / Complex.normSq (1 - v) := by
      simp only [Complex.div_im, Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im,
        Complex.one_re, Complex.one_im]
      ring
    rw [e]; exact div_pos (by linarith) (Complex.normSq_pos.2 hne)
  have hw0 : (1 + v) / (1 - v) ≠ 0 := by intro h; rw [h] at him; simp at him
  refine ⟨?_, ?_⟩
  · simp only [aux110StripMapInv, Complex.log_im]
    exact lt_of_le_of_ne (Complex.arg_nonneg_iff.2 him.le) (fun h => by
      have := (Complex.arg_eq_zero_iff.1 h.symm).2; linarith)
  · simp only [aux110StripMapInv, Complex.log_im]
    exact lt_of_le_of_ne (Complex.arg_le_pi _) (fun h => by
      rw [Complex.arg_eq_pi_iff] at h; linarith [h.2])

theorem aux110StripMap_aux110StripMapInv {v : ℂ} (hv : v ∈ H) : aux110StripMap (aux110StripMapInv v) = v := by
  have hv' : 0 < v.im := hv
  have hne : 1 - v ≠ 0 := by intro h; have := congrArg Complex.im h; simp at this; linarith
  have hne' : 1 + v ≠ 0 := by intro h; have := congrArg Complex.im h; simp at this; linarith
  have hw0 : (1 + v) / (1 - v) ≠ 0 := div_ne_zero hne' hne
  rw [aux110StripMap, aux110StripMapInv, Complex.exp_log hw0]
  have h2 : (1 + v) / (1 - v) + 1 = 2 / (1 - v) := by field_simp; ring
  rw [h2]
  field_simp
  ring

theorem aux110StripMapInv_aux110StripMap {z : ℂ} (hz : z ∈ aux110Strip) :
    aux110StripMapInv (aux110StripMap z) = z := by
  have hu : 0 < (Complex.exp z).im := exp_mem_H_of_mem_aux110Strip hz
  have hne : Complex.exp z + 1 ≠ 0 := by
    intro h; have := congrArg Complex.im h; simp at this; linarith
  have e : (1 + aux110StripMap z) / (1 - aux110StripMap z) = Complex.exp z := by
    rw [aux110StripMap]
    have h1 : 1 + (Complex.exp z - 1) / (Complex.exp z + 1) = 2 * Complex.exp z / (Complex.exp z + 1) := by
      field_simp; ring
    have h2 : 1 - (Complex.exp z - 1) / (Complex.exp z + 1) = 2 / (Complex.exp z + 1) := by
      field_simp; ring
    rw [h1, h2]
    field_simp
  rw [aux110StripMapInv, e, Complex.log_exp (by linarith [hz.1, Real.pi_pos]) hz.2.le]

/-- Aux. lemma 110: `F = tanh(·/2)` maps the strip bijectively onto `ℍ`. -/
theorem bijOn_aux110StripMap : BijOn aux110StripMap aux110Strip H := by
  refine ⟨fun z hz => aux110StripMap_mem_H hz, ?_, ?_⟩
  · intro z hz z' hz' h
    have := congrArg aux110StripMapInv h
    rwa [aux110StripMapInv_aux110StripMap hz, aux110StripMapInv_aux110StripMap hz'] at this
  · intro v hv
    exact ⟨aux110StripMapInv v, aux110StripMapInv_mem hv, aux110StripMap_aux110StripMapInv hv⟩

theorem tendsto_exp_comap_re_atBot : Tendsto Complex.exp (comap Complex.re atBot) (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  simp only [Complex.norm_exp]
  exact Real.tendsto_exp_atBot.comp tendsto_comap

/-- Aux. lemma 110: the left strip end goes to the mark `−1`. -/
theorem tendsto_aux110StripMap_atBot : Tendsto aux110StripMap (comap Complex.re atBot) (𝓝 (-1)) := by
  have h := (tendsto_exp_comap_re_atBot.sub_const 1).div (tendsto_exp_comap_re_atBot.add_const 1)
    (by norm_num)
  norm_num at h
  exact h

/-- `F(z) = (1 − e^{−z})/(1 + e^{−z})`. -/
theorem aux110StripMap_eq_neg (z : ℂ) :
    aux110StripMap z = (1 - Complex.exp (-z)) / (1 + Complex.exp (-z)) := by
  rw [aux110StripMap, ← mul_div_mul_left (Complex.exp z - 1) (Complex.exp z + 1) (Complex.exp_ne_zero (-z))]
  congr 1
  · rw [mul_sub, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, mul_one]
  · rw [mul_add, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, mul_one]

/-- Aux. lemma 110: the right strip end goes to the mark `1`. -/
theorem tendsto_aux110StripMap_atTop : Tendsto aux110StripMap (comap Complex.re atTop) (𝓝 1) := by
  have hneg : Tendsto (fun z : ℂ => Complex.exp (-z)) (comap Complex.re atTop) (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    simp only [Complex.norm_exp, Complex.neg_re]
    exact Real.tendsto_exp_neg_atTop_nhds_zero.comp tendsto_comap
  have h := ((tendsto_const_nhds (x := (1 : ℂ))).sub hneg).div
    ((tendsto_const_nhds (x := (1 : ℂ))).add hneg) (by norm_num)
  simp only [sub_zero, add_zero, div_one] at h
  exact h.congr fun z => (aux110StripMap_eq_neg z).symm

/-! ### Aux. lemma 110, (DE1): the endpoint density is normalizable -/

/-- The (unnormalized) endpoint density of (DE1), `e^{2σx/κ} cosh(x/2)^{−4/κ}`. -/
def aux110Density (κ σ x : ℝ) : ℝ := Real.exp (2 * σ * x / κ) * Real.cosh (x / 2) ^ (-4 / κ)

theorem aux110Density_pos (κ σ x : ℝ) : 0 < aux110Density κ σ x :=
  mul_pos (Real.exp_pos _) (Real.rpow_pos_of_pos (Real.cosh_pos _) _)

theorem exp_abs_div_two_div_two_le_cosh (x : ℝ) : Real.exp (|x| / 2) / 2 ≤ Real.cosh (x / 2) := by
  rw [← Real.cosh_abs (x / 2), abs_div, abs_two, Real.cosh_eq]
  have := Real.exp_pos (-(|x| / 2))
  linarith

theorem aux110Density_le {κ : ℝ} (hκ : 0 < κ) (σ x : ℝ) :
    aux110Density κ σ x ≤ 2 ^ (4 / κ) * Real.exp (-(2 * (1 - |σ|) / κ) * |x|) := by
  have hc := exp_abs_div_two_div_two_le_cosh x
  have hpos : 0 < Real.exp (|x| / 2) / 2 := by positivity
  have hexp : -4 / κ ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by norm_num) hκ.le
  have h1 : Real.cosh (x / 2) ^ (-4 / κ) ≤ (Real.exp (|x| / 2) / 2) ^ (-4 / κ) :=
    Real.rpow_le_rpow_of_nonpos hpos hc hexp
  have h2 : (Real.exp (|x| / 2) / 2) ^ (-4 / κ) = 2 ^ (4 / κ) * Real.exp (-(2 / κ) * |x|) := by
    rw [Real.div_rpow (Real.exp_pos _).le (by norm_num), ← Real.exp_mul, neg_div,
      Real.rpow_neg (by norm_num), div_inv_eq_mul, mul_comm]
    congr 2
    ring
  have h3 : 2 * σ * x / κ ≤ 2 * |σ| * |x| / κ := by
    apply div_le_div_of_nonneg_right _ hκ.le
    have : σ * x ≤ |σ| * |x| := by rw [← abs_mul]; exact le_abs_self _
    linarith
  have h4 : Real.exp (2 * σ * x / κ) * Real.exp (-(2 / κ) * |x|) ≤
      Real.exp (-(2 * (1 - |σ|) / κ) * |x|) := by
    rw [← Real.exp_add]
    apply Real.exp_le_exp.2
    have e : -(2 * (1 - |σ|) / κ) * |x| = 2 * |σ| * |x| / κ + -(2 / κ) * |x| := by
      field_simp; ring
    rw [e]
    linarith
  calc aux110Density κ σ x ≤ Real.exp (2 * σ * x / κ) * (2 ^ (4 / κ) * Real.exp (-(2 / κ) * |x|)) := by
        rw [aux110Density, ← h2]
        exact mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le
    _ = 2 ^ (4 / κ) * (Real.exp (2 * σ * x / κ) * Real.exp (-(2 / κ) * |x|)) := by ring
    _ ≤ 2 ^ (4 / κ) * Real.exp (-(2 * (1 - |σ|) / κ) * |x|) :=
        mul_le_mul_of_nonneg_left h4 (by positivity)

/-- `x ↦ e^{−b|x|}` is integrable on `ℝ` for `b > 0`. -/
theorem integrable_exp_neg_mul_abs {b : ℝ} (hb : 0 < b) : Integrable fun x : ℝ => Real.exp (-b * |x|) := by
  have h1 : IntegrableOn (fun x : ℝ => Real.exp (-b * |x|)) (Ioi 0) := by
    refine (integrableOn_exp_mul_Ioi (a := -b) (by linarith) 0).congr_fun (fun x hx => ?_) measurableSet_Ioi
    simp only [abs_of_pos (mem_Ioi.1 hx)]
  have h2 : IntegrableOn (fun x : ℝ => Real.exp (-b * |x|)) (Iic 0) := by
    refine (integrableOn_exp_mul_Iic (a := b) hb 0).congr_fun (fun x hx => ?_) measurableSet_Iic
    simp only [abs_of_nonpos (mem_Iic.1 hx)]
    ring_nf
  have := h2.union h1
  rwa [Iic_union_Ioi, integrableOn_univ] at this

/-- (DE1): for `|σ| < 1` the endpoint density is integrable on `ℝ`, so its normalization `Z` is finite. -/
theorem integrable_aux110Density {κ σ : ℝ} (hκ : 0 < κ) (hσ : |σ| < 1) : Integrable (aux110Density κ σ) := by
  have hb : 0 < 2 * (1 - |σ|) / κ := div_pos (by linarith) hκ
  refine ((integrable_exp_neg_mul_abs hb).const_mul (2 ^ (4 / κ))).mono' ?_ ?_
  · have : Measurable (aux110Density κ σ) := by unfold aux110Density; fun_prop
    exact this.aestronglyMeasurable
  · refine Eventually.of_forall fun x => ?_
    rw [Real.norm_eq_abs, abs_of_pos (aux110Density_pos κ σ x)]
    exact aux110Density_le hκ σ x

/-- (DE1): every nonempty open interval has positive mass under the endpoint density. -/
theorem setIntegral_aux110Density_Ioo_pos {κ σ : ℝ} (hκ : 0 < κ) (hσ : |σ| < 1) {a b : ℝ} (hab : a < b) :
    0 < ∫ x in Ioo a b, aux110Density κ σ x := by
  rw [setIntegral_pos_iff_support_of_nonneg_ae
    (Eventually.of_forall fun x => (aux110Density_pos κ σ x).le)
    (integrable_aux110Density hκ hσ).integrableOn]
  have : Function.support (aux110Density κ σ) = univ := by
    ext x; simp [(aux110Density_pos κ σ x).ne']
  rw [this, univ_inter, Real.volume_Ioo]
  simpa using hab

end Sec7

end InteractingSLE
