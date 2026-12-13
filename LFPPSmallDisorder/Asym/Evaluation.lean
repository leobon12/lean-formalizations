import LFPPSmallDisorder.Asym.ResolventLower
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# P5c — The parameter evaluation: SD (5.14)–(5.16)

Packet P-LS-P5c of `planning/PACKETS-LS.md` (nodes `SD:eq5.14`, `SD:eq5.15`, `SD:eq5.16#integrand-bound`, `SD:eq5.16`;
source SD l. 1033–1054, `blueprint/LS-PROOFS-45.md` P45-5.4a–b). The headline `P_P5c_integral_lower` is copied verbatim
from the probe `planning/drafts/PLAN-LS/Probe.lean`.

Parameters (SD (5.14)): `a = 1`, `h = 2^{-n}` (written `(2 : ℝ)⁻¹ ^ n`), `ε = nh`, `µ = n²`, `q = n^{-2}`, `d₀ = n⁴h²`;
the headline's first term is `−µq/4 = −1/4`.

**Method.**
* **Γ(3/2).** `∫_0^∞ √w e^{-w} dw = √π/2` (`P5c_integral_gamma`, from `Real.Gamma_eq_integral`, `Real.Gamma_add_one`,
  `Real.Gamma_one_half_eq`; this is `Real.integral_rpow_mul_exp_neg_mul_Ioi` at rate 1).
* **Substitution** `u = z/w` in SD (2.16) (`intervalIntegral.integral_comp_mul_deriv'`):
  `B_ε''(2z) = (√(π/2)/4) z^{-3/2} ∫_z^{z/ε²} √w e^{-w} dw` (`P5c_Bpp_eq`).
* **The two incomplete-gamma tails.** `∫_0^A √w e^{-w} ≤ A^{3/2}` (`P5c_gamma_head_le`) and
  `∫_B^∞ √w e^{-w} ≤ (√B + 1/(2√B)) e^{-B}` (`P5c_gamma_tail_le`: the tangent line of `√·` at `B` and the fundamental
  theorem of calculus on `(B, ∞)`), hence the two-sided bound `P5c_Bpp_two_sided` for every `z, ε > 0`.
* **(5.15)** (`P5c_eq515`, `C = 2`): `z^{3/2} ≤ q^{3/2} = n^{-3}`, and `z/ε² ≥ d₀/ε² = n²` gives the tail
  `≤ (n + 1)e^{-n²}` (`P5c_tail_coeff_le`).
* **Integrand bound** (`P5c_eq516_integrand`, `C = 5`): `(n + 1)e^{-n²} ≤ n^{-3}` (`P5c_exp_tail_le`), the exact constant
  `(π/(4(2z)^{3/2}))^{2/3} = C∞/(3z)` (`P5c_G_rpow`), `h²[B_ε''(2z)]^{2/3} ≤ n^{-4}`, `(1 + y)^{-1/3} ≥ 1 − y`
  (`P5c_one_sub_le_rpow`), and packet P5b's headline `P_P5b_edge_lower` at `a = 1`.
* **(5.16)** (`P5c_eq516`): the integrand is positive on `[0, d₀]` (H1's `integrand_edgeFn_pos`, continuous by
  `integrand_edgeFn_continuous`), and on `[d₀, q]` it is `≥ (1 − 5n^{-3}) C∞/(2z)`; `∫_{d₀}^q dz/z = log(q/d₀) =
  2n log 2 − 6 log n`.
* **Headline**: `C = 8 C∞ + 1`, `n₀ = 10`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open Set Filter Topology MeasureTheory

namespace LFPPSmallDisorder

/-- The `Γ(3/2)` integrand `e^{-w} √w` is integrable on `(0, ∞)`. -/
theorem P5c_gamma_integrableOn :
    IntegrableOn (fun w : ℝ => Real.exp (-w) * w ^ (1 / 2 : ℝ)) (Ioi 0) := by
  have h := Real.GammaIntegral_convergent (s := 3 / 2) (by norm_num)
  have e : (3 / 2 : ℝ) - 1 = 1 / 2 := by norm_num
  rw [e] at h
  exact h

/-- `Γ(3/2) = ∫_0^∞ e^{-w} √w dw = √π/2`. -/
theorem P5c_integral_gamma :
    ∫ w in Ioi (0 : ℝ), Real.exp (-w) * w ^ (1 / 2 : ℝ) = Real.sqrt Real.pi / 2 := by
  have h := Real.Gamma_eq_integral (s := 3 / 2) (by norm_num)
  have e : (3 / 2 : ℝ) - 1 = 1 / 2 := by norm_num
  rw [e] at h
  rw [← h]
  have : (3 / 2 : ℝ) = 1 / 2 + 1 := by norm_num
  rw [this, Real.Gamma_add_one (by norm_num), Real.Gamma_one_half_eq]
  ring

/-- `w ↦ e^{-w} w^{1/2}` is continuous on `ℝ`. -/
theorem P5c_gamma_continuous : Continuous fun w : ℝ => Real.exp (-w) * w ^ (1 / 2 : ℝ) :=
  (Real.continuous_exp.comp continuous_neg).mul (Real.continuous_rpow_const (by norm_num))

/-- `e^{-w} w^{1/2} ≥ 0` for `w ≥ 0`. -/
theorem P5c_gamma_integrand_nonneg {w : ℝ} (hw : 0 ≤ w) : 0 ≤ Real.exp (-w) * w ^ (1 / 2 : ℝ) := by
  positivity

/-- The head of the `Γ(3/2)` integral: `∫_0^A √w e^{-w} dw ≤ A^{3/2}`. -/
theorem P5c_gamma_head_le {A : ℝ} (hA : 0 ≤ A) :
    ∫ w in (0 : ℝ)..A, Real.exp (-w) * w ^ (1 / 2 : ℝ) ≤ A ^ (3 / 2 : ℝ) := by
  have h1 : ∫ w in (0 : ℝ)..A, Real.exp (-w) * w ^ (1 / 2 : ℝ) ≤ ∫ w in (0 : ℝ)..A, A ^ (1 / 2 : ℝ) := by
    refine intervalIntegral.integral_mono_on hA (P5c_gamma_continuous.intervalIntegrable _ _)
      intervalIntegrable_const fun w hw => ?_
    have he : Real.exp (-w) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith [hw.1])
    have hr : w ^ (1 / 2 : ℝ) ≤ A ^ (1 / 2 : ℝ) := Real.rpow_le_rpow hw.1 hw.2 (by norm_num)
    have hr0 : 0 ≤ w ^ (1 / 2 : ℝ) := Real.rpow_nonneg hw.1 _
    calc Real.exp (-w) * w ^ (1 / 2 : ℝ) ≤ 1 * w ^ (1 / 2 : ℝ) :=
          mul_le_mul_of_nonneg_right he hr0
      _ ≤ A ^ (1 / 2 : ℝ) := by rw [one_mul]; exact hr
  refine h1.trans (le_of_eq ?_)
  rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero]
  have : (3 / 2 : ℝ) = 1 + 1 / 2 := by norm_num
  rw [this, Real.rpow_add' hA (by norm_num), Real.rpow_one]

/-- The tail of the `Γ(3/2)` integral (tangent line of `√·` at `B`):
`∫_B^∞ √w e^{-w} dw ≤ (√B + 1/(2√B)) e^{-B}`. -/
theorem P5c_gamma_tail_le {B : ℝ} (hB : 0 < B) :
    ∫ w in Ioi B, Real.exp (-w) * w ^ (1 / 2 : ℝ)
      ≤ (Real.sqrt B + 1 / (2 * Real.sqrt B)) * Real.exp (-B) := by
  set r := Real.sqrt B with hr_def
  have hr : 0 < r := Real.sqrt_pos.mpr hB
  have hr2 : r ^ 2 = B := Real.sq_sqrt hB.le
  set ψ : ℝ → ℝ := fun w => (r + (w - B) / (2 * r)) * Real.exp (-w) with hψ
  set F : ℝ → ℝ := fun w => -((r + (w - B + 1) / (2 * r)) * Real.exp (-w)) with hF
  have hderiv : ∀ x ∈ Ici B, HasDerivAt F (ψ x) x := by
    intro x _
    have h1 : HasDerivAt (fun w : ℝ => r + (w - B + 1) / (2 * r)) (1 / (2 * r)) x := by
      have := (((hasDerivAt_id x).sub_const B).add_const 1).div_const (2 * r)
      simpa using this.const_add r
    have h2 : HasDerivAt (fun w : ℝ => Real.exp (-w)) (-Real.exp (-x)) x := by
      have := (hasDerivAt_id' x).neg.exp
      simpa using this
    refine (h1.mul h2).neg.congr_deriv ?_
    simp only [hψ]
    field_simp
    ring
  have hpos : ∀ x ∈ Ioi B, 0 ≤ ψ x := by
    intro x hx
    have hx' : B < x := hx
    simp only [hψ]
    have : 0 ≤ (x - B) / (2 * r) := div_nonneg (by linarith) (by positivity)
    exact mul_nonneg (by linarith) (Real.exp_pos _).le
  have hlim : Tendsto F atTop (𝓝 0) := by
    have h1 := Real.tendsto_exp_neg_atTop_nhds_zero
    have h2 := Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1
    have h3 := ((h1.const_mul (r + (1 - B) / (2 * r))).add (h2.const_mul (1 / (2 * r)))).neg
    simp only [mul_zero, add_zero, neg_zero] at h3
    refine h3.congr fun w => ?_
    simp only [hF, pow_one]
    field_simp
    ring
  have hint : IntegrableOn ψ (Ioi B) := integrableOn_Ioi_deriv_of_nonneg' hderiv hpos hlim
  have hval : ∫ w in Ioi B, ψ w = (r + 1 / (2 * r)) * Real.exp (-B) := by
    rw [integral_Ioi_of_hasDerivAt_of_tendsto' hderiv hint hlim]
    simp only [hF]
    ring
  rw [← hval]
  refine setIntegral_mono_on (P5c_gamma_integrableOn.mono_set (Ioi_subset_Ioi hB.le)) hint
    measurableSet_Ioi fun w hw => ?_
  have hw0 : 0 ≤ w := le_of_lt (lt_trans hB hw)
  simp only [hψ]
  rw [mul_comm]
  refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
  rw [← Real.sqrt_eq_rpow]
  have hs := Real.sq_sqrt hw0
  have key : r + (w - B) / (2 * r) - Real.sqrt w = (Real.sqrt w - r) ^ 2 / (2 * r) := by
    field_simp
    rw [← hr2]
    nlinarith [hs]
  have : 0 ≤ (Real.sqrt w - r) ^ 2 / (2 * r) := by positivity
  linarith

/-- `∫_A^B √w e^{-w} dw = Γ(3/2) − ∫_0^A − ∫_B^∞`. -/
theorem P5c_gamma_interval_eq {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) :
    ∫ w in A..B, Real.exp (-w) * w ^ (1 / 2 : ℝ)
      = Real.sqrt Real.pi / 2 - (∫ w in (0 : ℝ)..A, Real.exp (-w) * w ^ (1 / 2 : ℝ))
        - ∫ w in Ioi B, Real.exp (-w) * w ^ (1 / 2 : ℝ) := by
  have h0 := P5c_gamma_integrableOn
  have h1 : (∫ w in (0 : ℝ)..A, Real.exp (-w) * w ^ (1 / 2 : ℝ))
      + ∫ w in Ioi A, Real.exp (-w) * w ^ (1 / 2 : ℝ)
      = ∫ w in Ioi (0 : ℝ), Real.exp (-w) * w ^ (1 / 2 : ℝ) :=
    intervalIntegral.integral_interval_add_Ioi h0 (h0.mono_set (Ioi_subset_Ioi hA))
  have h2 : (∫ w in A..B, Real.exp (-w) * w ^ (1 / 2 : ℝ))
      + ∫ w in Ioi B, Real.exp (-w) * w ^ (1 / 2 : ℝ)
      = ∫ w in Ioi A, Real.exp (-w) * w ^ (1 / 2 : ℝ) :=
    intervalIntegral.integral_interval_add_Ioi (h0.mono_set (Ioi_subset_Ioi hA))
      (h0.mono_set (Ioi_subset_Ioi hB))
  rw [P5c_integral_gamma] at h1
  linarith

/-- Pointwise algebra of the substitution `u = z/w`. -/
theorem P5c_subst_pointwise {z x : ℝ} (hz : 0 < z) (hx : 0 < x) :
    (z / x) ^ (-(5 / 2 : ℝ)) * Real.exp (-(2 * z) / (2 * (z / x))) * (-(z / x ^ 2))
      = -(z ^ (-(3 / 2 : ℝ)) * (Real.exp (-x) * x ^ (1 / 2 : ℝ))) := by
  have hy : 0 < z / x := div_pos hz hx
  have hx0 : x ≠ 0 := hx.ne'
  have hz0 : z ≠ 0 := hz.ne'
  have hexp : -(2 * z) / (2 * (z / x)) = -x := by field_simp
  rw [hexp]
  have e1 : (z / x) ^ (-(5 / 2 : ℝ)) * (z / x ^ 2) = (z / x) ^ (-(3 / 2 : ℝ)) / x := by
    have : (z / x) ^ (-(3 / 2 : ℝ)) = (z / x) ^ (-(5 / 2 : ℝ)) * (z / x) := by
      rw [← Real.rpow_add_one hy.ne']; norm_num
    rw [this]
    field_simp
  have e2 : (z / x) ^ (-(3 / 2 : ℝ)) = z ^ (-(3 / 2 : ℝ)) * x ^ (3 / 2 : ℝ) := by
    rw [Real.div_rpow hz.le hx.le, Real.rpow_neg hx.le (3 / 2), div_inv_eq_mul]
  have e3 : x ^ (3 / 2 : ℝ) = x ^ (1 / 2 : ℝ) * x := by
    rw [← Real.rpow_add_one hx0]; norm_num
  calc (z / x) ^ (-(5 / 2 : ℝ)) * Real.exp (-x) * (-(z / x ^ 2))
      = -(((z / x) ^ (-(5 / 2 : ℝ)) * (z / x ^ 2)) * Real.exp (-x)) := by ring
    _ = _ := by
      rw [e1, e2, e3]
      field_simp

/-- SD (2.16) after the substitution `v = s/(2u)` (`s = 2z`):
`B_ε''(2z) = (√(π/2)/4) z^{-3/2} ∫_z^{z/ε²} √w e^{-w} dw`. -/
theorem P5c_Bpp_eq {ε z : ℝ} (hε : 0 < ε) (hz : 0 < z) :
    Bpp ε (2 * z) = Real.sqrt (Real.pi / 2) / 4 *
      (z ^ (-(3 / 2 : ℝ)) * ∫ w in z..z / ε ^ 2, Real.exp (-w) * w ^ (1 / 2 : ℝ)) := by
  unfold Bpp
  congr 1
  have he2 : 0 < ε ^ 2 := by positivity
  have hb : 0 < z / ε ^ 2 := div_pos hz he2
  have hpos : ∀ x ∈ uIcc z (z / ε ^ 2), 0 < x := by
    intro x hx
    rcases Set.mem_uIcc.mp hx with h | h
    · exact lt_of_lt_of_le hz h.1
    · exact lt_of_lt_of_le hb h.1
  have key := intervalIntegral.integral_comp_mul_deriv' (a := z) (b := z / ε ^ 2)
    (f := fun w => z / w) (f' := fun w => -(z / w ^ 2))
    (g := fun u => u ^ (-(5 / 2 : ℝ)) * Real.exp (-(2 * z) / (2 * u))) ?_ ?_ ?_
  · have hfa : z / z = 1 := div_self hz.ne'
    have hfb : z / (z / ε ^ 2) = ε ^ 2 := by field_simp
    simp only [Function.comp, hfa, hfb] at key
    rw [intervalIntegral.integral_symm 1 (ε ^ 2), ← key, ← intervalIntegral.integral_neg,
      ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun x hx => ?_
    rw [P5c_subst_pointwise hz (hpos x hx)]
    ring
  · intro x hx
    have hx0 := (hpos x hx).ne'
    have := (hasDerivAt_inv hx0).const_mul z
    have e : (fun y : ℝ => z * y⁻¹) = fun w => z / w := by
      funext w; rw [div_eq_mul_inv]
    rw [e] at this
    exact this.congr_deriv (by ring)
  · exact ContinuousOn.neg (continuousOn_const.div (continuousOn_pow 2)
      fun x hx => pow_ne_zero 2 (hpos x hx).ne')
  · intro u hu
    obtain ⟨x, hx, rfl⟩ := hu
    have hx0 := hpos x hx
    have hu0 : 0 < z / x := div_pos hz hx0
    refine ContinuousAt.continuousWithinAt ?_
    refine ContinuousAt.mul (Real.continuousAt_rpow_const _ _ (Or.inl hu0.ne')) ?_
    refine Real.continuous_exp.continuousAt.comp ?_
    exact continuousAt_const.div (continuousAt_const.mul continuousAt_id) (by simp only; positivity)

/-- The two-sided bound behind SD (5.15), for every `z > 0` and `ε > 0`:
with `B = z/ε²`, `(√(π/2)/4) z^{-3/2} (Γ(3/2) − z^{3/2} − (√B + 1/(2√B)) e^{-B}) ≤ B_ε''(2z) ≤ (√(π/2)/4) z^{-3/2} Γ(3/2)`. -/
theorem P5c_Bpp_two_sided {ε z : ℝ} (hε : 0 < ε) (hz : 0 < z) :
    Real.sqrt (Real.pi / 2) / 4 * (z ^ (-(3 / 2 : ℝ)) * (Real.sqrt Real.pi / 2 - z ^ (3 / 2 : ℝ)
        - (Real.sqrt (z / ε ^ 2) + 1 / (2 * Real.sqrt (z / ε ^ 2))) * Real.exp (-(z / ε ^ 2))))
      ≤ Bpp ε (2 * z) ∧
    Bpp ε (2 * z) ≤ Real.sqrt (Real.pi / 2) / 4 * (z ^ (-(3 / 2 : ℝ)) * (Real.sqrt Real.pi / 2)) := by
  have hb : 0 < z / ε ^ 2 := by positivity
  rw [P5c_Bpp_eq hε hz, P5c_gamma_interval_eq hz.le hb.le]
  have hc : 0 ≤ Real.sqrt (Real.pi / 2) / 4 * z ^ (-(3 / 2 : ℝ)) := by positivity
  have hH := P5c_gamma_head_le hz.le
  have hT := P5c_gamma_tail_le hb
  have hH0 : 0 ≤ ∫ w in (0 : ℝ)..z, Real.exp (-w) * w ^ (1 / 2 : ℝ) :=
    intervalIntegral.integral_nonneg hz.le fun u hu => P5c_gamma_integrand_nonneg hu.1
  have hT0 : 0 ≤ ∫ w in Ioi (z / ε ^ 2), Real.exp (-w) * w ^ (1 / 2 : ℝ) :=
    setIntegral_nonneg measurableSet_Ioi fun u hu =>
      P5c_gamma_integrand_nonneg (le_of_lt (lt_trans hb hu))
  constructor
  · rw [← mul_assoc, ← mul_assoc]
    exact mul_le_mul_of_nonneg_left (by linarith) hc
  · rw [← mul_assoc, ← mul_assoc]
    exact mul_le_mul_of_nonneg_left (by linarith) hc

/-- The constant: `(√(π/2)/4) z^{-3/2} Γ(3/2) = π/(4(2z)^{3/2})`. -/
theorem P5c_coeff_eq {z : ℝ} (hz : 0 < z) :
    Real.sqrt (Real.pi / 2) / 4 * (z ^ (-(3 / 2 : ℝ)) * (Real.sqrt Real.pi / 2))
      = Real.pi / (4 * (2 * z) ^ (3 / 2 : ℝ)) := by
  have h2 : (2 : ℝ) ^ (3 / 2 : ℝ) = 2 * Real.sqrt 2 := by
    rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add' (by norm_num) (by norm_num),
      Real.rpow_one, Real.sqrt_eq_rpow]
  rw [Real.mul_rpow (by norm_num) hz.le, h2, Real.rpow_neg hz.le, Real.sqrt_div' _ (by norm_num)]
  have hs2 : 0 < Real.sqrt 2 := by positivity
  have hzr : 0 < z ^ (3 / 2 : ℝ) := by positivity
  field_simp
  exact Real.sq_sqrt Real.pi_pos.le

/-! ### SD (5.14): the parameters -/

/-- `n⁶ < 4ⁿ` for `n ≥ 10` (so `d₀ < q`). -/
theorem P5c_pow_six_lt_four_pow {n : ℕ} (hn : 10 ≤ n) : n ^ 6 < 4 ^ n := by
  induction n, hn using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
    have h1 : (10 * (k + 1)) ^ 6 ≤ (11 * k) ^ 6 := Nat.pow_le_pow_left (by omega) 6
    rw [mul_pow, mul_pow] at h1
    norm_num at h1
    rw [pow_succ (4 : ℕ) k]
    omega

/-- **SD (5.14)** (node `SD:eq5.14`): with `a = 1`, `h = 2^{-n}`, `ε = nh`, `q = n^{-2}`, `d₀ = n⁴h²`, for `n ≥ 10`:
`h > 0`, `ε ∈ (0, 1)` and `0 < d₀ < q`. -/
theorem P5c_eq514 {n : ℕ} (hn : 10 ≤ n) :
    0 < (2 : ℝ)⁻¹ ^ n ∧ (n * (2 : ℝ)⁻¹ ^ n) ∈ Ioo (0 : ℝ) 1 ∧
      0 < (n : ℝ) ^ 4 * ((2 : ℝ)⁻¹ ^ n) ^ 2 ∧ (n : ℝ) ^ 4 * ((2 : ℝ)⁻¹ ^ n) ^ 2 < ((n : ℝ)⁻¹) ^ 2 := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hh : (0 : ℝ) < (2 : ℝ)⁻¹ ^ n := by positivity
  have h2n : (0 : ℝ) < 2 ^ n := by positivity
  refine ⟨hh, ⟨by positivity, ?_⟩, by positivity, ?_⟩
  · rw [inv_pow, ← div_eq_mul_inv, div_lt_one h2n]
    exact_mod_cast n.lt_two_pow_self
  · have h6 : (n : ℝ) ^ 6 < ((2 : ℝ) ^ n) ^ 2 := by
      have := P5c_pow_six_lt_four_pow hn
      have e : ((2 : ℝ) ^ n) ^ 2 = (4 : ℝ) ^ n := by
        rw [← pow_mul, mul_comm, pow_mul]; norm_num
      rw [e]; exact_mod_cast this
    have key : (n : ℝ) ^ 4 * ((2 : ℝ)⁻¹ ^ n) ^ 2 = (n : ℝ) ^ 6 / ((2 : ℝ) ^ n) ^ 2 * ((n : ℝ)⁻¹) ^ 2 := by
      rw [inv_pow]; field_simp
    rw [key]
    exact mul_lt_of_lt_one_left (by positivity) ((div_lt_one (by positivity)).mpr h6)

/-! ### SD (5.15): the bounds on `B_ε''(2z)` -/

/-- The tail coefficient: for `r ≥ 1` and `B ≥ r²`, `(√B + 1/(2√B)) e^{-B} ≤ (r + 1) e^{-r²}`. -/
theorem P5c_tail_coeff_le {r B : ℝ} (hr : 1 ≤ r) (hB : r ^ 2 ≤ B) :
    (Real.sqrt B + 1 / (2 * Real.sqrt B)) * Real.exp (-B) ≤ (r + 1) * Real.exp (-r ^ 2) := by
  set t := B - r ^ 2 with ht
  have ht0 : 0 ≤ t := by linarith
  have hB0 : 0 < B := by nlinarith
  have hsB : r ≤ Real.sqrt B := (Real.le_sqrt (by linarith) hB0.le).mpr hB
  have hsB' : Real.sqrt B ≤ r + Real.sqrt t := by
    rw [Real.sqrt_le_left (by positivity)]
    have := Real.sq_sqrt ht0
    nlinarith [Real.sqrt_nonneg t]
  have hst : Real.sqrt t * Real.exp (-t) ≤ 1 / 2 := by
    rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos t)]
    have h1 := Real.add_one_le_exp t
    have h2 := Real.sq_sqrt ht0
    nlinarith [sq_nonneg (Real.sqrt t - 1)]
  have hE : Real.exp (-B) = Real.exp (-r ^ 2) * Real.exp (-t) := by
    rw [← Real.exp_add]; congr 1; rw [ht]; ring
  have hD0 : 0 < Real.exp (-t) := Real.exp_pos _
  have hD1 : Real.exp (-t) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have hinv : 1 / (2 * Real.sqrt B) ≤ 1 / 2 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  have hr0 : 0 ≤ r := by linarith
  rw [hE, mul_comm (Real.exp (-r ^ 2)), ← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
  have hrD : r * Real.exp (-t) ≤ r := mul_le_of_le_one_right hr0 hD1
  calc (Real.sqrt B + 1 / (2 * Real.sqrt B)) * Real.exp (-t)
      ≤ (r + Real.sqrt t + 1 / 2) * Real.exp (-t) :=
        mul_le_mul_of_nonneg_right (by linarith) hD0.le
    _ = r * Real.exp (-t) + Real.sqrt t * Real.exp (-t) + 1 / 2 * Real.exp (-t) := by ring
    _ ≤ r + 1 := by linarith

/-- **SD (5.15)** (node `SD:eq5.15`): for `n ≥ 1` and `d₀ ≤ z ≤ q` (parameters (5.14)),
`π/(4(2z)^{3/2}) (1 − 2n^{-3} − 2(n + 1)e^{-n²}) ≤ B_ε''(2z) ≤ π/(4(2z)^{3/2})` (`C = 2`). -/
theorem P5c_eq515 {n : ℕ} (hn : 1 ≤ n) {z : ℝ} (hz0 : (n : ℝ) ^ 4 * ((2 : ℝ)⁻¹ ^ n) ^ 2 ≤ z)
    (hzq : z ≤ ((n : ℝ)⁻¹) ^ 2) :
    Real.pi / (4 * (2 * z) ^ (3 / 2 : ℝ)) * (1 - 2 * ((n : ℝ)⁻¹) ^ 3 - 2 * (n + 1) * Real.exp (-(n : ℝ) ^ 2))
        ≤ Bpp (n * (2 : ℝ)⁻¹ ^ n) (2 * z) ∧
      Bpp (n * (2 : ℝ)⁻¹ ^ n) (2 * z) ≤ Real.pi / (4 * (2 * z) ^ (3 / 2 : ℝ)) := by
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  have hh : (0 : ℝ) < (2 : ℝ)⁻¹ ^ n := by positivity
  have hε : (0 : ℝ) < n * (2 : ℝ)⁻¹ ^ n := by positivity
  have hz : 0 < z := lt_of_lt_of_le (by positivity) hz0
  have hB : (n : ℝ) ^ 2 ≤ z / (n * (2 : ℝ)⁻¹ ^ n) ^ 2 := by
    rw [le_div_iff₀ (by positivity)]
    calc (n : ℝ) ^ 2 * (n * (2 : ℝ)⁻¹ ^ n) ^ 2 = (n : ℝ) ^ 4 * ((2 : ℝ)⁻¹ ^ n) ^ 2 := by ring
      _ ≤ z := hz0
  have hz32 : z ^ (3 / 2 : ℝ) ≤ ((n : ℝ)⁻¹) ^ 3 := by
    have h1 := Real.rpow_le_rpow hz.le hzq (by norm_num : (0 : ℝ) ≤ 3 / 2)
    have h2 : (((n : ℝ)⁻¹) ^ 2) ^ (3 / 2 : ℝ) = ((n : ℝ)⁻¹) ^ 3 := by
      rw [← Real.rpow_natCast ((n : ℝ)⁻¹) 2, ← Real.rpow_mul (by positivity)]
      norm_num
    linarith
  have hT := P5c_tail_coeff_le hn1 hB
  obtain ⟨hlo, hup⟩ := P5c_Bpp_two_sided hε hz
  rw [P5c_coeff_eq hz] at hup
  refine ⟨le_trans ?_ hlo, hup⟩
  rw [← P5c_coeff_eq hz]
  have hc : 0 ≤ Real.sqrt (Real.pi / 2) / 4 * z ^ (-(3 / 2 : ℝ)) := by positivity
  have hX : 1 / 2 ≤ Real.sqrt Real.pi / 2 := by
    have : 1 ≤ Real.sqrt Real.pi := by
      rw [Real.le_sqrt (by norm_num) Real.pi_pos.le]; linarith [Real.two_le_pi]
    linarith
  have ha : 0 ≤ ((n : ℝ)⁻¹) ^ 3 := by positivity
  have hb : 0 ≤ ((n : ℝ) + 1) * Real.exp (-(n : ℝ) ^ 2) := by positivity
  calc Real.sqrt (Real.pi / 2) / 4 * (z ^ (-(3 / 2 : ℝ)) * (Real.sqrt Real.pi / 2))
        * (1 - 2 * ((n : ℝ)⁻¹) ^ 3 - 2 * (n + 1) * Real.exp (-(n : ℝ) ^ 2))
      = Real.sqrt (Real.pi / 2) / 4 * z ^ (-(3 / 2 : ℝ)) * (Real.sqrt Real.pi / 2
          - 2 * ((n : ℝ)⁻¹) ^ 3 * (Real.sqrt Real.pi / 2)
          - 2 * (((n : ℝ) + 1) * Real.exp (-(n : ℝ) ^ 2)) * (Real.sqrt Real.pi / 2)) := by ring
    _ ≤ Real.sqrt (Real.pi / 2) / 4 * z ^ (-(3 / 2 : ℝ)) * (Real.sqrt Real.pi / 2
          - ((n : ℝ)⁻¹) ^ 3 - ((n : ℝ) + 1) * Real.exp (-(n : ℝ) ^ 2)) :=
        mul_le_mul_of_nonneg_left (by nlinarith) hc
    _ ≤ Real.sqrt (Real.pi / 2) / 4 * z ^ (-(3 / 2 : ℝ)) * (Real.sqrt Real.pi / 2 - z ^ (3 / 2 : ℝ)
          - (Real.sqrt (z / (n * (2 : ℝ)⁻¹ ^ n) ^ 2) + 1 / (2 * Real.sqrt (z / (n * (2 : ℝ)⁻¹ ^ n) ^ 2)))
            * Real.exp (-(z / (n * (2 : ℝ)⁻¹ ^ n) ^ 2))) :=
        mul_le_mul_of_nonneg_left (by linarith) hc
    _ = _ := by ring

/-! ### SD (5.16): the integrand bound and the integral -/

/-- `C∞ > 0`. -/
theorem P5c_Cinf_pos : 0 < Cinf := by unfold Cinf; positivity

/-- `C∞ ≤ 3` (crude: `π^{2/3} ≤ π ≤ 4 ≤ 2^{7/3}`). -/
theorem P5c_Cinf_le_three : Cinf ≤ 3 := by
  unfold Cinf
  rw [div_le_iff₀ (by positivity)]
  have h1 : Real.pi ^ (2 / 3 : ℝ) ≤ Real.pi ^ (1 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le (by linarith [Real.two_le_pi]) (by norm_num)
  have h2 : (2 : ℝ) ^ (2 : ℝ) ≤ 2 ^ (7 / 3 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
  rw [Real.rpow_one] at h1
  rw [Real.rpow_two] at h2
  nlinarith [Real.pi_le_four]

/-- `(π/(4(2z)^{3/2}))^{2/3} = C∞/(3z)` (so `(3/2)(π/(4(2z)^{3/2}))^{2/3} = 3π^{2/3}/(2^{10/3} z)`). -/
theorem P5c_G_rpow {z : ℝ} (hz : 0 < z) :
    (Real.pi / (4 * (2 * z) ^ (3 / 2 : ℝ))) ^ (2 / 3 : ℝ) = Cinf / (3 * z) := by
  have hG : 0 < Real.pi / (4 * (2 * z) ^ (3 / 2 : ℝ)) := by positivity
  have hC : 0 < Cinf / (3 * z) := div_pos P5c_Cinf_pos (by positivity)
  refine (pow_left_inj₀ (Real.rpow_nonneg hG.le _) hC.le (by norm_num : (3 : ℕ) ≠ 0)).mp ?_
  have e1 : ((Real.pi / (4 * (2 * z) ^ (3 / 2 : ℝ))) ^ (2 / 3 : ℝ)) ^ 3
      = (Real.pi / (4 * (2 * z) ^ (3 / 2 : ℝ))) ^ 2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hG.le]; norm_num
  have e2 : ((2 * z) ^ (3 / 2 : ℝ)) ^ 2 = (2 * z) ^ 3 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
  have e3 : (Real.pi ^ (2 / 3 : ℝ)) ^ 3 = Real.pi ^ 2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul Real.pi_pos.le]; norm_num
  have e4 : ((2 : ℝ) ^ (7 / 3 : ℝ)) ^ 3 = 2 ^ 7 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
  have hCinf : Cinf / (3 * z) = Real.pi ^ (2 / 3 : ℝ) / (2 ^ (7 / 3 : ℝ) * z) := by
    unfold Cinf; field_simp
  rw [e1, hCinf, div_pow, mul_pow, e2, div_pow, e3, mul_pow (2 ^ (7 / 3 : ℝ)) z 3, e4]
  field_simp
  ring

/-- `1 − y ≤ (1 + y)^{-1/3}` for `y ≥ 0`. -/
theorem P5c_one_sub_le_rpow {y : ℝ} (hy : 0 ≤ y) : 1 - y ≤ (1 + y) ^ (-(1 / 3) : ℝ) := by
  have h1 : (1 + y) ^ (1 / 3 : ℝ) ≤ 1 + y := by
    calc (1 + y) ^ (1 / 3 : ℝ) ≤ (1 + y) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
      _ = 1 + y := Real.rpow_one _
  have h0 : 0 < (1 + y) ^ (1 / 3 : ℝ) := by positivity
  rw [Real.rpow_neg (by linarith)]
  calc 1 - y ≤ (1 + y)⁻¹ := by
        rw [← one_div, le_div_iff₀ (by linarith)]; nlinarith
    _ ≤ ((1 + y) ^ (1 / 3 : ℝ))⁻¹ := inv_anti₀ h0 h1

/-- `(n + 1) e^{-n²} ≤ n^{-3}` for `n ≥ 10` (from `e^x ≥ x³/6` at `x = n²`). -/
theorem P5c_exp_tail_le {n : ℝ} (hn : 10 ≤ n) : (n + 1) * Real.exp (-n ^ 2) ≤ (n⁻¹) ^ 3 := by
  have hn0 : 0 < n := by linarith
  have hfac := Real.pow_div_factorial_le_exp (x := n ^ 2) (by positivity) 3
  norm_num [Nat.factorial] at hfac
  have h1 : n + 1 ≤ (n⁻¹) ^ 3 * ((n ^ 2) ^ 3 / 6) := by
    have e : (n⁻¹) ^ 3 * ((n ^ 2) ^ 3 / 6) = n ^ 3 / 6 := by field_simp
    rw [e]
    nlinarith
  have h2 : (n⁻¹) ^ 3 * ((n ^ 2) ^ 3 / 6) ≤ (n⁻¹) ^ 3 * Real.exp (n ^ 2) :=
    mul_le_mul_of_nonneg_left hfac (by positivity)
  rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
  linarith

/-- **SD (5.16), integrand bound** (node `SD:eq5.16#integrand-bound`): for `n ≥ 10`, every cycle `M ≥ 3` and
`d₀ ≤ z ≤ q` (parameters (5.14), `a = 1`): `h²[B_ε''(2z)]^{2/3} ≤ n^{-4}` and
`inf_{s>0} [K_h(s)/(2h) + 2sB_ε''(2z)] = 𝖾(4hB_ε''(2z))/(2h) ≥ (1 − 5n^{-3}) · C∞/(2z)`
(`C∞/2 = 3π^{2/3}/2^{10/3}`). -/
theorem P5c_eq516_integrand {n : ℕ} (hn : 10 ≤ n) (M : ℕ) (hM : 3 ≤ M) {z : ℝ}
    (hz0 : (n : ℝ) ^ 4 * ((2 : ℝ)⁻¹ ^ n) ^ 2 ≤ z) (hzq : z ≤ ((n : ℝ)⁻¹) ^ 2) :
    ((2 : ℝ)⁻¹ ^ n) ^ 2 * Bpp (n * (2 : ℝ)⁻¹ ^ n) (2 * z) ^ (2 / 3 : ℝ) ≤ ((n : ℝ)⁻¹) ^ 4 ∧
      (1 - 5 * ((n : ℝ)⁻¹) ^ 3) * (Cinf / 2) / z
        ≤ edgeFn M (1 / (2 : ℝ)⁻¹ ^ n) (4 * (2 : ℝ)⁻¹ ^ n * Bpp (n * (2 : ℝ)⁻¹ ^ n) (2 * z))
          / (2 * (2 : ℝ)⁻¹ ^ n) := by
  obtain ⟨hh, hε, hd0, -⟩ := P5c_eq514 hn
  obtain ⟨hlo, hup⟩ := P5c_eq515 (by omega : 1 ≤ n) hz0 hzq
  have hn10 : (10 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  have hz : 0 < z := lt_of_lt_of_le hd0 hz0
  have hC := P5c_Cinf_pos
  have hC3 := P5c_Cinf_le_three
  have hb := P5c_exp_tail_le hn10
  have hGr := P5c_G_rpow hz
  set h := (2 : ℝ)⁻¹ ^ n with h_def
  set g := Bpp (n * h) (2 * z) with hg_def
  have hg : 0 < g := Bpp_pos hε (2 * z)
  set G := Real.pi / (4 * (2 * z) ^ (3 / 2 : ℝ)) with hG_def
  have hG : 0 < G := by positivity
  set a := ((n : ℝ)⁻¹) ^ 3 with ha_def
  have hninv : (n : ℝ)⁻¹ ≤ 10⁻¹ := inv_anti₀ (by norm_num) hn10
  have hninv0 : 0 ≤ (n : ℝ)⁻¹ := by positivity
  have ha0 : 0 ≤ a := by positivity
  have ha1 : a ≤ 1 / 1000 := by
    have := pow_le_pow_left₀ hninv0 hninv 3
    rw [ha_def]; norm_num at this ⊢; linarith
  set P := 1 - 4 * a with hP_def
  have hP0 : 0 ≤ P := by linarith
  have hP1 : P ≤ 1 := by linarith
  -- (5.15) with the exponential tail absorbed
  have hgP : G * P ≤ g := by
    refine le_trans ?_ hlo
    exact mul_le_mul_of_nonneg_left (by linarith) hG.le
  -- lower bound on `g^{2/3}`
  have hg23 : Cinf / (3 * z) * P ≤ g ^ (2 / 3 : ℝ) := by
    have h1 : (G * P) ^ (2 / 3 : ℝ) ≤ g ^ (2 / 3 : ℝ) :=
      Real.rpow_le_rpow (by positivity) hgP (by norm_num)
    rw [Real.mul_rpow hG.le hP0, hGr] at h1
    have h2 : P ^ (1 : ℝ) ≤ P ^ (2 / 3 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_ge' hP0 hP1 (by norm_num) (by norm_num)
    rw [Real.rpow_one] at h2
    have h3 : Cinf / (3 * z) * P ≤ Cinf / (3 * z) * P ^ (2 / 3 : ℝ) :=
      mul_le_mul_of_nonneg_left h2 (by positivity)
    linarith
  -- upper bound on `h² g^{2/3}`
  have hgu : g ^ (2 / 3 : ℝ) ≤ Cinf / (3 * z) := by
    rw [← hGr]; exact Real.rpow_le_rpow hg.le hup (by norm_num)
  have hhg : h ^ 2 * g ^ (2 / 3 : ℝ) ≤ ((n : ℝ)⁻¹) ^ 4 := by
    have h1 : h ^ 2 * g ^ (2 / 3 : ℝ) ≤ h ^ 2 * (Cinf / (3 * z)) :=
      mul_le_mul_of_nonneg_left hgu (by positivity)
    have h2 : h ^ 2 * (Cinf / (3 * z)) ≤ h ^ 2 / z := by
      rw [div_eq_mul_inv (h ^ 2) z]
      have : Cinf / (3 * z) ≤ z⁻¹ := by
        rw [div_le_iff₀ (by positivity)]
        have : z⁻¹ * (3 * z) = 3 := by field_simp
        linarith
      exact mul_le_mul_of_nonneg_left this (by positivity)
    have h3 : h ^ 2 / z ≤ h ^ 2 / ((n : ℝ) ^ 4 * h ^ 2) :=
      div_le_div_of_nonneg_left (by positivity) hd0 hz0
    have h4 : h ^ 2 / ((n : ℝ) ^ 4 * h ^ 2) = ((n : ℝ)⁻¹) ^ 4 := by
      field_simp
    linarith
  refine ⟨hhg, ?_⟩
  -- the correction factor of (5.13)
  set y := 3 * h ^ 2 * g ^ (2 / 3 : ℝ) / 4 with hy_def
  have hy0 : 0 ≤ y := by positivity
  have hya : y ≤ a := by
    have h4 : ((n : ℝ)⁻¹) ^ 4 ≤ ((n : ℝ)⁻¹) ^ 3 :=
      pow_le_pow_of_le_one hninv0 (by linarith) (by norm_num)
    rw [hy_def]; linarith
  have hfac : 1 - a ≤ (1 + y) ^ (-(1 / 3) : ℝ) :=
    le_trans (by linarith) (P5c_one_sub_le_rpow hy0)
  -- SD (5.13) (packet P5b) with `a = 1`
  have hP5b := P_P5b_edge_lower M hM (a := 1) (h := h) (g := g) one_pos hh hg
  simp only [Real.one_rpow, mul_one] at hP5b
  have hprod : Cinf / (3 * z) * P * (1 - a) ≤ g ^ (2 / 3 : ℝ) * (1 + y) ^ (-(1 / 3) : ℝ) :=
    mul_le_mul hg23 hfac (by linarith) (Real.rpow_nonneg hg.le _)
  have hfin : (1 - 5 * a) * (Cinf / 2) / z ≤ 3 / 2 * (Cinf / (3 * z) * P * (1 - a)) := by
    have e : 3 / 2 * (Cinf / (3 * z) * P * (1 - a)) = Cinf / 2 / z * (P * (1 - a)) := by
      field_simp
    rw [e, show (1 - 5 * a) * (Cinf / 2) / z = Cinf / 2 / z * (1 - 5 * a) by ring]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [hP_def]; nlinarith
  calc (1 - 5 * a) * (Cinf / 2) / z ≤ 3 / 2 * (Cinf / (3 * z) * P * (1 - a)) := hfin
    _ ≤ 3 / 2 * (g ^ (2 / 3 : ℝ) * (1 + y) ^ (-(1 / 3) : ℝ)) :=
        mul_le_mul_of_nonneg_left hprod (by norm_num)
    _ = 3 / 2 * g ^ (2 / 3 : ℝ) * (1 + 3 * h ^ 2 * g ^ (2 / 3 : ℝ) / 4) ^ (-(1 / 3) : ℝ) := by
        rw [hy_def]; ring
    _ ≤ _ := hP5b

/-- **SD (5.16)** (node `SD:eq5.16`, integral form): for `n ≥ 10` and every cycle `M ≥ 3`,
`∫_0^q 𝖾(4hB_ε''(2z))/(2h) dz ≥ (1 − 5n^{-3}) (C∞/2) log(q/d₀)` with `log(q/d₀) = 2n log 2 − 6 log n`
(the integrand is positive on `[0, d₀]` and bounded below by `(1 − 5n^{-3}) C∞/(2z)` on `[d₀, q]`). -/
theorem P5c_eq516 {n : ℕ} (hn : 10 ≤ n) (M : ℕ) (hM : 3 ≤ M) :
    (1 - 5 * ((n : ℝ)⁻¹) ^ 3) * (Cinf / 2) * (2 * n * Real.log 2 - 6 * Real.log n)
      ≤ ∫ z in (0 : ℝ)..((n : ℝ)⁻¹) ^ 2,
          edgeFn M (1 / (2 : ℝ)⁻¹ ^ n) (4 * (2 : ℝ)⁻¹ ^ n * Bpp (n * (2 : ℝ)⁻¹ ^ n) (2 * z))
            / (2 * (2 : ℝ)⁻¹ ^ n) := by
  obtain ⟨hh, hε, hd0, hdq⟩ := P5c_eq514 hn
  have hn0 : (0 : ℝ) < n := by
    have : (10 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have hFc := integrand_edgeFn_continuous M hM one_pos hh hε
  have hFpos := integrand_edgeFn_pos M hM one_pos hh hε
  set d0 := (n : ℝ) ^ 4 * ((2 : ℝ)⁻¹ ^ n) ^ 2 with hd0_def
  set q := ((n : ℝ)⁻¹) ^ 2 with hq_def
  set F := fun z : ℝ => edgeFn M (1 / (2 : ℝ)⁻¹ ^ n) (4 * (2 : ℝ)⁻¹ ^ n * Bpp (n * (2 : ℝ)⁻¹ ^ n) (2 * z))
    / (2 * (2 : ℝ)⁻¹ ^ n) with hF_def
  have hsplit : (∫ z in (0 : ℝ)..d0, F z) + ∫ z in d0..q, F z = ∫ z in (0 : ℝ)..q, F z :=
    intervalIntegral.integral_add_adjacent_intervals (hFc.intervalIntegrable 0 d0)
      (hFc.intervalIntegrable d0 q)
  have h1 : 0 ≤ ∫ z in (0 : ℝ)..d0, F z :=
    intervalIntegral.integral_nonneg hd0.le fun u _ => (hFpos u).le
  set c := (1 - 5 * ((n : ℝ)⁻¹) ^ 3) * (Cinf / 2) with hc_def
  have h2 : ∫ z in d0..q, c * z⁻¹ ≤ ∫ z in d0..q, F z := by
    refine intervalIntegral.integral_mono_on hdq.le ?_ (hFc.intervalIntegrable _ _) fun z hz => ?_
    · refine ContinuousOn.intervalIntegrable ?_
      refine continuousOn_const.mul (continuousOn_inv₀.mono fun x hx => ?_)
      rw [uIcc_of_le hdq.le] at hx
      exact (lt_of_lt_of_le hd0 hx.1).ne'
    · have := (P5c_eq516_integrand hn M hM hz.1 hz.2).2
      calc c * z⁻¹ = (1 - 5 * ((n : ℝ)⁻¹) ^ 3) * (Cinf / 2) / z := by rw [hc_def]; ring
        _ ≤ F z := this
  have h3 : ∫ z in d0..q, c * z⁻¹ = c * Real.log (q / d0) := by
    rw [intervalIntegral.integral_const_mul, integral_inv_of_pos hd0 (hd0.trans hdq)]
  have h4 : Real.log (q / d0) = 2 * n * Real.log 2 - 6 * Real.log n := by
    have e : q / d0 = ((2 : ℝ) ^ n) ^ 2 / (n : ℝ) ^ 6 := by
      rw [hq_def, hd0_def, inv_pow (2 : ℝ) n]; field_simp
    rw [e, Real.log_div (by positivity) (by positivity), Real.log_pow, Real.log_pow, Real.log_pow]
    push_cast; ring
  rw [← hsplit]
  rw [h3, h4] at h2
  linarith

/-- **P5c** (SD (5.14)–(5.16)): the parameter evaluation. Headline copied verbatim from the probe. -/
theorem P_P5c_integral_lower : ∃ C : ℝ, ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → ∀ M : ℕ, 3 ≤ M →
    Cinf * n * Real.log 2 - C * Real.log (n + 2)
      ≤ -((n : ℝ) ^ 2 / 2) * ((n : ℝ)⁻¹) ^ 2 / 2
        + ∫ z in (0 : ℝ)..((n : ℝ)⁻¹) ^ 2,
            edgeFn M (1 / (2 : ℝ)⁻¹ ^ n) (4 * (2 : ℝ)⁻¹ ^ n * Bpp (n * (2 : ℝ)⁻¹ ^ n) (2 * z)) / (2 * (2 : ℝ)⁻¹ ^ n) := by
  refine ⟨8 * Cinf + 1, 10, fun n hn M hM => ?_⟩
  have hI := P5c_eq516 hn M hM
  have hn10 : (10 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  have hC := P5c_Cinf_pos
  have hq : -((n : ℝ) ^ 2 / 2) * ((n : ℝ)⁻¹) ^ 2 / 2 = -1 / 4 := by field_simp; ring
  rw [hq]
  have hl2 : 1 / 4 < Real.log 2 := by
    have := Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 2)
    norm_num at this
    linarith
  have hln : 0 ≤ Real.log n := Real.log_nonneg (by linarith)
  have hln2 : Real.log n ≤ Real.log (n + 2) := Real.log_le_log hn0 (by linarith)
  have hl22 : Real.log 2 ≤ Real.log (n + 2) := Real.log_le_log (by norm_num) (by linarith)
  set a := ((n : ℝ)⁻¹) ^ 3 with ha_def
  have ha0 : 0 ≤ a := by positivity
  have han : a * n ≤ 1 := by
    have e : a * n = ((n : ℝ)⁻¹) ^ 2 := by rw [ha_def]; field_simp
    rw [e]
    have : (n : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
    have h0 : 0 ≤ (n : ℝ)⁻¹ := by positivity
    nlinarith
  set L := 2 * n * Real.log 2 - 6 * Real.log n with hL_def
  have hL : L ≤ 2 * n * Real.log 2 := by rw [hL_def]; linarith
  have key1 : 5 * a * (Cinf / 2) * L ≤ 5 * a * (Cinf / 2) * (2 * n * Real.log 2) :=
    mul_le_mul_of_nonneg_left hL (by positivity)
  have key2 : 5 * a * (Cinf / 2) * (2 * n * Real.log 2) ≤ 5 * Cinf * Real.log 2 := by
    have e : 5 * a * (Cinf / 2) * (2 * n * Real.log 2) = 5 * Cinf * Real.log 2 * (a * n) := by ring
    rw [e]
    exact mul_le_of_le_one_right (by positivity) han
  have key3 : 3 * Cinf * Real.log n ≤ 3 * Cinf * Real.log (n + 2) :=
    mul_le_mul_of_nonneg_left hln2 (by positivity)
  have key4 : 5 * Cinf * Real.log 2 ≤ 5 * Cinf * Real.log (n + 2) :=
    mul_le_mul_of_nonneg_left hl22 (by positivity)
  have hexp : (1 - 5 * a) * (Cinf / 2) * L
      = Cinf * n * Real.log 2 - 3 * Cinf * Real.log n - 5 * a * (Cinf / 2) * L := by
    rw [hL_def]; ring
  have hfin : (8 * Cinf + 1) * Real.log (n + 2)
      = 3 * Cinf * Real.log (n + 2) + 5 * Cinf * Real.log (n + 2) + Real.log (n + 2) := by ring
  rw [hfin]
  linarith

end LFPPSmallDisorder
