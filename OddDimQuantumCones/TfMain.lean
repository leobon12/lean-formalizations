import OddDimQuantumCones.TfGamma
import OddDimQuantumCones.TfLaplace

/-!
# The transfer function and the odd power spectrum

`transferFunction_eq` is (2.4), Lemma 4.2; `corollary43` is (2.5), Corollary 4.3, with the value at `ξ = 0` as a limit.
-/

set_option autoImplicit false

noncomputable section

open MeasureTheory Filter Topology
open LBMHigherDim.Copy (qd)

namespace OddDimQuantumCones.Tf

/-- The right side of (2.4). -/
def gammaRatio (d : ℕ) (ξ : ℝ) : ℂ :=
  Complex.Gamma ((d : ℂ) / 2) * Complex.Gamma (1 + (ξ : ℂ) / 2 * Complex.I) /
    Complex.Gamma ((d : ℂ) / 2 + (ξ : ℂ) / 2 * Complex.I)

/-- The right side of (2.5). -/
def spectrum (d m : ℕ) (ξ : ℝ) : ℝ :=
  2 ^ (d - 2) * Real.Gamma ((d : ℝ) / 2) ^ 2 *
      (ξ * Real.cosh (Real.pi * ξ / 2) / Real.sinh (Real.pi * ξ / 2)) /
    ∏ j ∈ Finset.range m, (ξ ^ 2 + (2 * (j : ℝ) + 1) ^ 2)

/-- The product over the odd numbers, rescaled by `x = ξ/2`. -/
theorem prod_rescale (m : ℕ) (ξ : ℝ) :
    ∏ j ∈ Finset.range m, (ξ ^ 2 + (2 * (j : ℝ) + 1) ^ 2) =
      4 ^ m * ∏ j ∈ Finset.range m, (((j : ℝ) + 1 / 2) ^ 2 + (ξ / 2) ^ 2) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.prod_range_succ, ih, Finset.prod_range_succ, pow_succ]
    ring

/-- The squared modulus of the Gamma quotient is the right side of (2.5). -/
theorem norm_gammaRatio_sq {d m : ℕ} (hdm : d = 2 * m + 1) (hd : 2 < d) {ξ : ℝ} (hξ : ξ ≠ 0) :
    ‖gammaRatio d ξ‖ ^ 2 = spectrum d m ξ := by
  have hx : ξ / 2 ≠ 0 := div_ne_zero hξ two_ne_zero
  have e1 : Complex.normSq (Complex.Gamma ((d : ℂ) / 2)) = Real.Gamma ((d : ℝ) / 2) ^ 2 := by
    rw [show (d : ℂ) / 2 = ((d / 2 : ℝ) : ℂ) by push_cast; rfl, Complex.Gamma_ofReal,
      Complex.normSq_ofReal, sq]
  have e2 : Complex.normSq (Complex.Gamma (1 + (ξ : ℂ) / 2 * Complex.I)) =
      Real.pi * (ξ / 2) / Real.sinh (Real.pi * (ξ / 2)) := by
    rw [← normSq_Gamma_one_add hx]
    push_cast
    rfl
  have e3 : Complex.normSq (Complex.Gamma ((d : ℂ) / 2 + (ξ : ℂ) / 2 * Complex.I)) =
      (∏ j ∈ Finset.range m, (((j : ℝ) + 1 / 2) ^ 2 + (ξ / 2) ^ 2)) *
        (Real.pi / Real.cosh (Real.pi * (ξ / 2))) := by
    rw [← normSq_Gamma_half_add, ← normSq_Gamma_nat_add_half_add]
    congr 2
    rw [hdm]
    push_cast
    ring
  have hP : ∏ j ∈ Finset.range m, (((j : ℝ) + 1 / 2) ^ 2 + (ξ / 2) ^ 2) ≠ 0 :=
    (Finset.prod_pos fun j _ => by positivity).ne'
  have hs : Real.sinh (Real.pi * (ξ / 2)) ≠ 0 := by
    rw [← Real.sinh_zero]
    exact fun h => mul_ne_zero Real.pi_ne_zero hx (Real.sinh_injective h)
  have hc : Real.cosh (Real.pi * (ξ / 2)) ≠ 0 := (Real.cosh_pos _).ne'
  have hpow : (4 : ℝ) ^ m = 2 * 2 ^ (d - 2) := by
    rw [← pow_succ', show d - 2 + 1 = 2 * m by omega, pow_mul]
    norm_num
  rw [← Complex.normSq_eq_norm_sq, gammaRatio, Complex.normSq_div, Complex.normSq_mul, e1, e2, e3,
    spectrum, prod_rescale, hpow, mul_div_assoc Real.pi ξ 2]
  have hpi := Real.pi_ne_zero
  field_simp

/-- The Gamma quotient is continuous at `0`. -/
theorem continuousAt_gammaRatio {d : ℕ} (hd : 2 < d) : ContinuousAt (gammaRatio d) 0 := by
  have hd0 : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  have hre : 0 < ((d : ℂ) / 2).re := by
    rw [show (d : ℂ) / 2 = ((d / 2 : ℝ) : ℂ) by push_cast; rfl, Complex.ofReal_re]
    positivity
  have hnot : ∀ s : ℂ, 0 < s.re → ContinuousAt Complex.Gamma s := fun s hs =>
    Complex.continuousAt_Gamma s fun m h => by
      rw [h] at hs
      simp only [Complex.neg_re, Complex.natCast_re] at hs
      linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)]
  have hline : ∀ a : ℂ, 0 < a.re →
      ContinuousAt (fun ξ : ℝ => Complex.Gamma (a + (ξ : ℂ) / 2 * Complex.I)) 0 := fun a ha => by
    have hc : ContinuousAt (fun ξ : ℝ => a + (ξ : ℂ) / 2 * Complex.I) 0 := by fun_prop
    exact ContinuousAt.comp (g := Complex.Gamma) (hnot _ (by simpa using ha)) hc
  refine (continuousAt_const.mul (hline 1 (by simp))).div (hline _ hre) ?_
  exact Complex.Gamma_ne_zero_of_re_pos (by simpa using hre)

/-- **(2.4), Lemma 4.2**: the Fourier transform of `q_d`. -/
theorem transferFunction_eq (d : ℕ) (_hodd : Odd d) (hd : 2 < d) (ξ : ℝ) :
    IntegrableOn (LBMHigherDim.Copy.qd d) (Set.Ioi 0) ∧
      ∫ t in Set.Ioi (0 : ℝ), (LBMHigherDim.Copy.qd d t : ℂ) * Complex.exp (-((ξ : ℂ) * t * Complex.I)) =
        Complex.Gamma ((d : ℂ) / 2) * Complex.Gamma (1 + (ξ : ℂ) / 2 * Complex.I) /
          Complex.Gamma ((d : ℂ) / 2 + (ξ : ℂ) / 2 * Complex.I) :=
  ⟨integrableOn_qd hd, integral_qd_fourier hd ξ⟩

/-- **(2.5), Corollary 4.3**: the power spectrum for `d = 2m + 1`. -/
theorem corollary43 (d m : ℕ) (hdm : d = 2 * m + 1) (hd : 2 < d) :
    (∀ ξ : ℝ, ξ ≠ 0 →
      ‖∫ t in Set.Ioi (0 : ℝ), (LBMHigherDim.Copy.qd d t : ℂ) * Complex.exp (-((ξ : ℂ) * t * Complex.I))‖ ^ 2 =
        2 ^ (d - 2) * Real.Gamma ((d : ℝ) / 2) ^ 2 *
            (ξ * Real.cosh (Real.pi * ξ / 2) / Real.sinh (Real.pi * ξ / 2)) /
          ∏ j ∈ Finset.range m, (ξ ^ 2 + (2 * (j : ℝ) + 1) ^ 2)) ∧
    Tendsto (fun ξ : ℝ => 2 ^ (d - 2) * Real.Gamma ((d : ℝ) / 2) ^ 2 *
            (ξ * Real.cosh (Real.pi * ξ / 2) / Real.sinh (Real.pi * ξ / 2)) /
          ∏ j ∈ Finset.range m, (ξ ^ 2 + (2 * (j : ℝ) + 1) ^ 2)) (𝓝[≠] 0)
      (𝓝 (‖∫ t in Set.Ioi (0 : ℝ), (LBMHigherDim.Copy.qd d t : ℂ) * Complex.exp (-((0 : ℂ) * t * Complex.I))‖ ^ 2)) := by
  constructor
  · intro ξ hξ
    rw [integral_qd_fourier hd ξ]
    exact norm_gammaRatio_sq hdm hd hξ
  · have h0 := integral_qd_fourier hd 0
    rw [Complex.ofReal_zero] at h0
    rw [h0]
    have hlim : Tendsto (fun ξ : ℝ => ‖gammaRatio d ξ‖ ^ 2) (𝓝[≠] 0) (𝓝 (‖gammaRatio d 0‖ ^ 2)) :=
      ((continuousAt_gammaRatio hd).norm.pow 2).tendsto.mono_left nhdsWithin_le_nhds
    have hval : gammaRatio d 0 = Complex.Gamma ((d : ℂ) / 2) * Complex.Gamma (1 + (0 : ℂ) / 2 * Complex.I) /
        Complex.Gamma ((d : ℂ) / 2 + (0 : ℂ) / 2 * Complex.I) := by
      rw [gammaRatio, Complex.ofReal_zero]
    rw [← hval]
    refine hlim.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ξ hξ
    exact norm_gammaRatio_sq hdm hd hξ

end OddDimQuantumCones.Tf
