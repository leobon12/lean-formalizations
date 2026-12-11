import Mathlib

/-!
# Analytic tools for the moments of the localization cap (blueprint B §5.1 (b); packet MB-3)

Source: [MC] §9, proof of Lemma 9.1 (b); blueprint `blueprint/B.md` §5.1 ("Bound for fixed oscillation").

* `lintegral_rpow_mul_indicator_le` (Hölder with exponents `P/p`, its conjugate):
  `E[f^p 1_E] ≤ (E f^P)^{p/P} P(E)^{1 − p/P}` (`0 < p < P`);
* `measure_le_le_rpow_mul_lintegral` (Markov for negative moments): `P(f ≤ e) ≤ e^s E[f^{−s}]`;
* `exists_nat_dyadic`: every `z ∈ (0, 1]` lies in some `(2^{−(j+1)}, 2^{−j}]`;
* `dyadic_term_eq`: the real identity behind the convergence of the dyadic sum,
  `(C₁ (c 2^{−(j+1)})^{−Pα})^θ (2^{−js} M)^{1−θ} = C₁^θ M^{1−θ} c^{−pα} 2^{pα} (1/2)^j` for `θ = p/P`,
  `s (1 − θ) = pα + 1`;
* `tsum_ofReal_geom`: `Σ_j K (1/2)^j = 2K` in `[0, ∞]`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace MinkowskiContent.Toll

section Tools

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- **Hölder** with an indicator: `E[f^p 1_E] ≤ (E f^P)^{p/P} P(E)^{1 − p/P}` (`0 < p < P`). -/
theorem lintegral_rpow_mul_indicator_le {f : Ω → ℝ≥0∞} (hf : AEMeasurable f P) {E : Set Ω} (hE : MeasurableSet E)
    {p Pb : ℝ} (hp : 0 < p) (hpP : p < Pb) :
    ∫⁻ ω, f ω ^ p * E.indicator 1 ω ∂P ≤ (∫⁻ ω, f ω ^ Pb ∂P) ^ (p / Pb) * P E ^ (1 - p / Pb) := by
  have hPb : 0 < Pb := hp.trans hpP
  set r : ℝ := Pb / p with hr
  have hr1 : 1 < r := by rw [hr, one_lt_div hp]; exact hpP
  have hconj := Real.HolderConjugate.conjExponent hr1
  have h := ENNReal.lintegral_mul_le_Lp_mul_Lq P hconj (f := fun ω => f ω ^ p) (g := E.indicator 1)
    (hf.pow_const p) ((measurable_one.indicator hE).aemeasurable)
  have hpr : p * r = Pb := by rw [hr]; field_simp
  have h1 : ∀ ω, (f ω ^ p) ^ r = f ω ^ Pb := fun ω => by rw [← ENNReal.rpow_mul, hpr]
  have hr' : 0 < r.conjExponent := hconj.symm.pos
  have h2 : ∀ ω, (E.indicator (1 : Ω → ℝ≥0∞) ω) ^ r.conjExponent = E.indicator 1 ω := fun ω => by
    by_cases hω : ω ∈ E
    · simp [hω]
    · simp [hω, ENNReal.zero_rpow_of_pos hr']
  simp only [h1, h2] at h
  rw [lintegral_indicator_one hE] at h
  have hinv : 1 / r = p / Pb := by rw [hr]; field_simp
  have hinv' : 1 / r.conjExponent = 1 - p / Pb := by
    rw [Real.conjExponent, hr]; field_simp
  rw [hinv, hinv'] at h
  exact le_trans (le_of_eq rfl) h

/-- **Markov** for negative moments: `P(f ≤ e) ≤ e^s E[f^{−s}]` (`0 < e < ∞`, `s > 0`). -/
theorem measure_le_le_rpow_mul_lintegral {f : Ω → ℝ≥0∞} (hf : AEMeasurable f P) {e : ℝ≥0∞} (he0 : e ≠ 0)
    (het : e ≠ ⊤) {s : ℝ} (hs : 0 < s) : P {ω | f ω ≤ e} ≤ e ^ s * ∫⁻ ω, f ω ^ (-s) ∂P := by
  have hes0 : e ^ (-s) ≠ 0 := by
    rw [ENNReal.rpow_neg]; exact ENNReal.inv_ne_zero.2 (ENNReal.rpow_ne_top_of_nonneg hs.le het)
  have hest : e ^ (-s) ≠ ⊤ := by
    rw [ENNReal.rpow_neg]; exact ENNReal.inv_ne_top.2 (ENNReal.rpow_pos (pos_iff_ne_zero.2 he0) het).ne'
  have hsub : {ω | f ω ≤ e} ⊆ {ω | e ^ (-s) ≤ f ω ^ (-s)} := fun ω hω => by
    simp only [mem_ofPred_eq] at hω ⊢
    rw [ENNReal.rpow_neg, ENNReal.rpow_neg]
    exact ENNReal.inv_le_inv.2 (ENNReal.rpow_le_rpow hω hs.le)
  calc P {ω | f ω ≤ e} ≤ P {ω | e ^ (-s) ≤ f ω ^ (-s)} := measure_mono hsub
    _ ≤ (∫⁻ ω, f ω ^ (-s) ∂P) / e ^ (-s) := meas_ge_le_lintegral_div (hf.pow_const _) hes0 hest
    _ = e ^ s * ∫⁻ ω, f ω ^ (-s) ∂P := by
        rw [div_eq_mul_inv, ENNReal.rpow_neg, inv_inv, mul_comm]

end Tools

/-- Every `z ∈ (0, 1]` lies in a dyadic shell `(2^{−(j+1)}, 2^{−j}]`. -/
theorem exists_nat_dyadic {z : ℝ} (hz : 0 < z) (hz1 : z ≤ 1) :
    ∃ j : ℕ, (2 : ℝ) ^ (-((j : ℝ) + 1)) < z ∧ z ≤ (2 : ℝ) ^ (-(j : ℝ)) := by
  obtain ⟨j, hj1, hj2⟩ := exists_nat_pow_near (one_le_one_div hz hz1) (by norm_num : (1 : ℝ) < 2)
  refine ⟨j, ?_, ?_⟩
  · rw [Real.rpow_neg (by norm_num), show (j : ℝ) + 1 = ((j + 1 : ℕ) : ℝ) by push_cast; ring, Real.rpow_natCast]
    rw [inv_lt_comm₀ (by positivity) hz]
    rwa [one_div] at hj2
  · rw [Real.rpow_neg (by norm_num), Real.rpow_natCast]
    rw [le_inv_comm₀ hz (by positivity)]
    rwa [one_div] at hj1

/-- The dyadic identity: with `θ = p/P` and `s (1 − θ) = pα + 1`,
`(C₁ (c 2^{−(j+1)})^{−Pα})^θ (2^{−js} M)^{1−θ} = C₁^θ M^{1−θ} c^{−pα} 2^{pα} (1/2)^j`. -/
theorem dyadic_term_eq {C₁ M c p Pb α s : ℝ} (hC₁ : 0 ≤ C₁) (hM : 0 ≤ M) (hc : 0 < c) (hp : 0 < p)
    (hpP : p < Pb) (hs : s * (1 - p / Pb) = p * α + 1) (j : ℕ) :
    (C₁ * (c * (2 : ℝ) ^ (-((j : ℝ) + 1))) ^ (-(Pb * α))) ^ (p / Pb) *
        ((2 : ℝ) ^ (-((j : ℝ) * s)) * M) ^ (1 - p / Pb) =
      C₁ ^ (p / Pb) * M ^ (1 - p / Pb) * c ^ (-(p * α)) * (2 : ℝ) ^ (p * α) * (1 / 2) ^ j := by
  have hPb : 0 < Pb := hp.trans hpP
  have h2 : (0 : ℝ) < 2 := by norm_num
  have hθ : 0 ≤ p / Pb := by positivity
  have hθ' : 0 ≤ 1 - p / Pb := by rw [sub_nonneg, div_le_one hPb]; exact hpP.le
  have hpow : ∀ x : ℝ, 0 < (2 : ℝ) ^ x := fun x => Real.rpow_pos_of_pos h2 x
  have hcj : 0 < c * (2 : ℝ) ^ (-((j : ℝ) + 1)) := mul_pos hc (hpow _)
  rw [Real.mul_rpow hC₁ (Real.rpow_nonneg hcj.le _), ← Real.rpow_mul hcj.le,
    Real.mul_rpow (hpow _).le hM, ← Real.rpow_mul h2.le, Real.mul_rpow hc.le (hpow _).le, ← Real.rpow_mul h2.le]
  have e1 : -(Pb * α) * (p / Pb) = -(p * α) := by field_simp
  have e2 : -((j : ℝ) * s) * (1 - p / Pb) = -((j : ℝ) * (p * α + 1)) := by rw [← hs]; ring
  rw [e1, e2]
  have e3 : (2 : ℝ) ^ (-((j : ℝ) + 1) * -(p * α)) * (2 : ℝ) ^ (-((j : ℝ) * (p * α + 1))) =
      (2 : ℝ) ^ (p * α) * (1 / 2) ^ j := by
    rw [← Real.rpow_add h2, show -((j : ℝ) + 1) * -(p * α) + -((j : ℝ) * (p * α + 1)) = p * α + -(j : ℝ) by ring,
      Real.rpow_add h2, Real.rpow_neg h2.le, Real.rpow_natCast, one_div, inv_pow]
  calc C₁ ^ (p / Pb) * (c ^ (-(p * α)) * (2 : ℝ) ^ (-((j : ℝ) + 1) * -(p * α))) *
        ((2 : ℝ) ^ (-((j : ℝ) * (p * α + 1))) * M ^ (1 - p / Pb))
      = C₁ ^ (p / Pb) * M ^ (1 - p / Pb) * c ^ (-(p * α)) *
          ((2 : ℝ) ^ (-((j : ℝ) + 1) * -(p * α)) * (2 : ℝ) ^ (-((j : ℝ) * (p * α + 1)))) := by ring
    _ = _ := by rw [e3]; ring

/-- `Σ_j K (1/2)^j = 2K` in `[0, ∞]` (`K ≥ 0`). -/
theorem tsum_ofReal_geom {K : ℝ} (hK : 0 ≤ K) :
    ∑' j : ℕ, ENNReal.ofReal (K * (1 / 2) ^ j) = ENNReal.ofReal (2 * K) := by
  have h : ∀ j : ℕ, ENNReal.ofReal (K * (1 / 2) ^ j) = ENNReal.ofReal K * (2⁻¹ : ℝ≥0∞) ^ j := fun j => by
    rw [ENNReal.ofReal_mul hK, ENNReal.ofReal_pow (by norm_num), one_div, ENNReal.ofReal_inv_of_pos (by norm_num),
      ENNReal.ofReal_ofNat]
  simp only [h]
  rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric, ENNReal.one_sub_inv_two, inv_inv,
    ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2), ENNReal.ofReal_ofNat, mul_comm]

end MinkowskiContent.Toll
