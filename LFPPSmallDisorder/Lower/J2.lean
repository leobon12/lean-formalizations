import LFPPSmallDisorder.Defs.Lower
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Probability.CDF
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Probability.Independence.Basic

/-!
# LD (analysis half) — the Gaussian functional `J₂`: SD (3.9)–(3.11) and the quadrature lemmas

Packet P-LS-LD of `planning/PACKETS-LS.md` (source SD l. 679–746; LS-PROOFS-23 PF3-J1–J5; ruling LS5).

* `J2_ge_intervalIntegral` — SD (3.9) in the form used: for `U ≥ 0`,
  `∫₀^U (1 − p(v)²) dv ≤ J₂(z)`, where `p z v = P(Z₁ ≤ v + z, Z₁ + Z₂ ≤ v + 4z)` (`pJ`).
  (Layer cake + independence of the two amplitude rays.)
* `hasDerivAt_pJ` — SD (3.10), in the closed form
  `p′(v) = Φ(3z) φ(v+z) + (2π)⁻¹ e^{−((v+4z)/2)²} E((v−2z)/2)` with `E(y) = ∫_{−∞}^y e^{−t²} dt` (`qJ`);
  `E((v−2z)/2) = √π Φ((v−2z)/√2)`, so this is SD's display.  Proof: `p(v) = E Φ(v + min(z, 4z − Z₂))`
  (Fubini), differentiation under the integral with the uniform bound `φ ≤ 1`, then the Gaussian
  product `φ(b)φ(c−b)` is completed to a square.
* `qJ2_le`, `fJ2_le` — the one-sided version of SD (3.11) that the certificate needs:
  `p‴ ≤ 1/3`, `(1 − p²)″ ≤ 4/5` (SD: `|p‴| ≤ 1`, `|(1−p²)″| ≤ 2`).
* `integral_le_midpoint`, `trapezoid_le_integral` — one-sided midpoint / trapezoid rules
  (`f″ ≤ M`), proved from convexity.
* Gaussian tails: `nCdf_neg_le` (Chernoff), `gInt_le_mills` (Mills ratio); `nCdf_zero` (`Φ(0) = 1/2`).

The rational certificate (SD (3.13), recertified on δ = 1/256, ruling LS5) is `Lower/J2Cert.lean`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory Filter Topology Set ProbabilityTheory Real
open scoped ENNReal NNReal

namespace LFPPSmallDisorder.LD

/-! ## 1. One-sided quadrature rules -/

lemma hd_sub (m y : ℝ) : HasDerivAt (fun x : ℝ => x - m) 1 y :=
  HasDerivAt.sub_const m (hasDerivAt_id' y)

lemma convexOn_univ_of_hasDerivAt2 {g g1 g2 : ℝ → ℝ} (hg : ∀ x, HasDerivAt g (g1 x) x)
    (hg1 : ∀ x, HasDerivAt g1 (g2 x) x) (h0 : ∀ x, 0 ≤ g2 x) : ConvexOn ℝ univ g :=
  convexOn_of_hasDerivWithinAt2_nonneg convex_univ
    (fun x _ => (HasDerivAt.continuousAt (hg x)).continuousWithinAt)
    (fun x _ => HasDerivAt.hasDerivWithinAt (hg x)) (fun x _ => HasDerivAt.hasDerivWithinAt (hg1 x))
    (fun x _ => h0 x)

lemma continuous_of_hasDerivAt {g g1 : ℝ → ℝ} (hg : ∀ x, HasDerivAt g (g1 x) x) : Continuous g :=
  continuous_iff_continuousAt.2 fun x => HasDerivAt.continuousAt (hg x)

/-- Taylor upper bound from `g″ ≤ M`: `g x ≤ g m + g′(m)(x − m) + M (x − m)²/2`. -/
lemma le_taylor2 {g g1 g2 : ℝ → ℝ} {M : ℝ} (hg : ∀ x, HasDerivAt g (g1 x) x)
    (hg1 : ∀ x, HasDerivAt g1 (g2 x) x) (hM : ∀ x, g2 x ≤ M) (m x : ℝ) :
    g x ≤ g m + g1 m * (x - m) + M * (x - m) ^ 2 / 2 := by
  set k : ℝ → ℝ := fun y => M * (y - m) ^ 2 / 2 - g y with hk_def
  have hk1 : ∀ y, HasDerivAt k (M * (y - m) - g1 y) y := by
    intro y
    refine HasDerivAt.congr_deriv (HasDerivAt.fun_sub (HasDerivAt.div_const
      (HasDerivAt.const_mul M (HasDerivAt.fun_pow (hd_sub m y) 2)) 2) (hg y)) ?_
    norm_num; ring
  have hk2 : ∀ y, HasDerivAt (fun y => M * (y - m) - g1 y) (M - g2 y) y := by
    intro y
    refine HasDerivAt.congr_deriv (HasDerivAt.fun_sub (HasDerivAt.const_mul M (hd_sub m y))
      (hg1 y)) ?_
    ring
  have hconv : ConvexOn ℝ univ k :=
    convexOn_univ_of_hasDerivAt2 hk1 hk2 (fun y => by linarith [hM y])
  have hkm : HasDerivAt k (-(g1 m)) m := HasDerivAt.congr_deriv (hk1 m) (by ring)
  have key : k m + (-(g1 m)) * (x - m) ≤ k x := by
    rcases lt_trichotomy m x with hmx | hmx | hmx
    · have := hconv.le_slope_of_hasDerivAt (mem_univ m) (mem_univ x) hmx hkm
      rw [slope_def_field] at this
      have hpos : 0 < x - m := sub_pos.mpr hmx
      rw [le_div_iff₀ hpos] at this
      linarith
    · subst hmx; simp
    · have := hconv.slope_le_of_hasDerivAt (mem_univ x) (mem_univ m) hmx hkm
      rw [slope_def_field] at this
      have hpos : 0 < m - x := sub_pos.mpr hmx
      rw [div_le_iff₀ hpos] at this
      linarith
  simp only [hk_def, sub_self] at key
  nlinarith [key]

/-- **One-sided midpoint rule** (`g″ ≤ M`): `∫_a^{a+h} g ≤ h g(a + h/2) + M h³/24`. -/
theorem integral_le_midpoint {g g1 g2 : ℝ → ℝ} {M a h : ℝ} (hh : 0 ≤ h)
    (hg : ∀ x, HasDerivAt g (g1 x) x) (hg1 : ∀ x, HasDerivAt g1 (g2 x) x) (hM : ∀ x, g2 x ≤ M) :
    ∫ x in a..a + h, g x ≤ h * g (a + h / 2) + M * h ^ 3 / 24 := by
  set m := a + h / 2
  have hgc : Continuous g := continuous_of_hasDerivAt hg
  set G : ℝ → ℝ := fun x => g m * x + g1 m * (x - m) ^ 2 / 2 + M * (x - m) ^ 3 / 6 with hG
  have hGd : ∀ x, HasDerivAt G (g m + g1 m * (x - m) + M * (x - m) ^ 2 / 2) x := by
    intro x
    have h1 := HasDerivAt.const_mul (g m) (hasDerivAt_id' x)
    have h2 := HasDerivAt.div_const (HasDerivAt.const_mul (g1 m) (HasDerivAt.fun_pow (hd_sub m x) 2)) 2
    have h3 := HasDerivAt.div_const (HasDerivAt.const_mul M (HasDerivAt.fun_pow (hd_sub m x) 3)) 6
    refine HasDerivAt.congr_deriv (HasDerivAt.fun_add (HasDerivAt.fun_add h1 h2) h3) ?_
    norm_num; ring
  have hpc : Continuous fun x => g m + g1 m * (x - m) + M * (x - m) ^ 2 / 2 := by fun_prop
  have hmono : ∫ x in a..a + h, g x ≤ ∫ x in a..a + h, (g m + g1 m * (x - m) + M * (x - m) ^ 2 / 2) :=
    intervalIntegral.integral_mono_on (by linarith) (hgc.intervalIntegrable _ _)
      (hpc.intervalIntegrable _ _) (fun x _ => le_taylor2 hg hg1 hM m x)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hGd x) (hpc.intervalIntegrable _ _)]
    at hmono
  have : G (a + h) - G a = h * g m + M * h ^ 3 / 24 := by
    simp only [hG, m]; ring
  linarith

/-- **One-sided trapezoid rule** (`f″ ≤ M`): `h (f a + f (a+h))/2 − M h³/12 ≤ ∫_a^{a+h} f`. -/
theorem trapezoid_le_integral {f f1 f2 : ℝ → ℝ} {M a h : ℝ} (hh : 0 ≤ h)
    (hf : ∀ x, HasDerivAt f (f1 x) x) (hf1 : ∀ x, HasDerivAt f1 (f2 x) x) (hM : ∀ x, f2 x ≤ M) :
    h * (f a + f (a + h)) / 2 - M * h ^ 3 / 12 ≤ ∫ x in a..a + h, f x := by
  rcases hh.eq_or_lt with h0 | hpos
  · subst h0; simp
  set k : ℝ → ℝ := fun y => M * y ^ 2 / 2 - f y with hk_def
  have hk1 : ∀ y, HasDerivAt k (M * y - f1 y) y := by
    intro y
    refine HasDerivAt.congr_deriv (HasDerivAt.fun_sub (HasDerivAt.div_const
      (HasDerivAt.const_mul M (HasDerivAt.fun_pow (hasDerivAt_id' y) 2)) 2) (hf y)) ?_
    norm_num; ring
  have hk2 : ∀ y, HasDerivAt (fun y => M * y - f1 y) (M - f2 y) y := by
    intro y
    refine HasDerivAt.congr_deriv (HasDerivAt.fun_sub (HasDerivAt.const_mul M (hasDerivAt_id' y))
      (hf1 y)) ?_
    ring
  have hconv : ConvexOn ℝ univ k :=
    convexOn_univ_of_hasDerivAt2 hk1 hk2 (fun y => by linarith [hM y])
  have hchord : ∀ x ∈ Icc a (a + h),
      M * x ^ 2 / 2 - (k a + (k (a + h) - k a) * (x - a) / h) ≤ f x := by
    intro x hx
    have hθ0 : 0 ≤ (x - a) / h := div_nonneg (by linarith [hx.1]) hpos.le
    have hθ1 : 0 ≤ (a + h - x) / h := div_nonneg (by linarith [hx.2]) hpos.le
    have hsum : (a + h - x) / h + (x - a) / h = 1 := by field_simp; ring
    have := hconv.2 (mem_univ a) (mem_univ (a + h)) hθ1 hθ0 hsum
    simp only [smul_eq_mul] at this
    have hx' : (a + h - x) / h * a + (x - a) / h * (a + h) = x := by field_simp; ring
    rw [hx'] at this
    have e1 : (a + h - x) / h * k a + (x - a) / h * k (a + h)
        = k a + (k (a + h) - k a) * (x - a) / h := by field_simp; ring
    rw [e1] at this
    have hkx : k x = M * x ^ 2 / 2 - f x := rfl
    linarith
  have hfc : Continuous f := continuous_of_hasDerivAt hf
  have hpc : Continuous fun x => M * x ^ 2 / 2 - (k a + (k (a + h) - k a) * (x - a) / h) := by
    fun_prop
  have hmono : ∫ x in a..a + h, (M * x ^ 2 / 2 - (k a + (k (a + h) - k a) * (x - a) / h))
      ≤ ∫ x in a..a + h, f x :=
    intervalIntegral.integral_mono_on (by linarith) (hpc.intervalIntegrable a (a + h))
      (hfc.intervalIntegrable _ _) hchord
  set G : ℝ → ℝ := fun x => M * x ^ 3 / 6 - (k a * x + (k (a + h) - k a) * (x - a) ^ 2 / (2 * h))
    with hG
  have hGd : ∀ x, HasDerivAt G (M * x ^ 2 / 2 - (k a + (k (a + h) - k a) * (x - a) / h)) x := by
    intro x
    have h1 := HasDerivAt.div_const (HasDerivAt.const_mul M (HasDerivAt.fun_pow (hasDerivAt_id' x) 3)) 6
    have h2 := HasDerivAt.const_mul (k a) (hasDerivAt_id' x)
    have h3 := HasDerivAt.div_const (HasDerivAt.const_mul (k (a + h) - k a)
      (HasDerivAt.fun_pow (hd_sub a x) 2)) (2 * h)
    refine HasDerivAt.congr_deriv (HasDerivAt.fun_sub h1 (HasDerivAt.fun_add h2 h3)) ?_
    norm_num; field_simp; ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hGd x) (hpc.intervalIntegrable _ _)]
    at hmono
  have hka : k a = M * a ^ 2 / 2 - f a := rfl
  have hkb : k (a + h) = M * (a + h) ^ 2 / 2 - f (a + h) := rfl
  have : G (a + h) - G a = h * (f a + f (a + h)) / 2 - M * h ^ 3 / 12 := by
    simp only [hG]; rw [hka, hkb]; field_simp; ring
  linarith

/-- Composite one-sided midpoint rule. -/
theorem integral_le_midpoint_sum {g g1 g2 : ℝ → ℝ} {M a h : ℝ} (hh : 0 ≤ h)
    (hg : ∀ x, HasDerivAt g (g1 x) x) (hg1 : ∀ x, HasDerivAt g1 (g2 x) x) (hM : ∀ x, g2 x ≤ M)
    (n : ℕ) :
    ∫ x in a..a + n * h, g x ≤ ∑ j ∈ Finset.range n, h * g (a + ((j : ℝ) + 1 / 2) * h)
      + n * (M * h ^ 3 / 24) := by
  have hgc : Continuous g := continuous_of_hasDerivAt hg
  induction n with
  | zero => simp
  | succ n ih =>
    rw [← intervalIntegral.integral_add_adjacent_intervals (b := a + n * h)
      (hgc.intervalIntegrable _ _) (hgc.intervalIntegrable _ _)]
    have hstep := integral_le_midpoint (a := a + n * h) hh hg hg1 hM
    have e1 : a + n * h + h = a + ((n + 1 : ℕ) : ℝ) * h := by push_cast; ring
    have e2 : a + n * h + h / 2 = a + ((n : ℝ) + 1 / 2) * h := by ring
    rw [e1, e2] at hstep
    rw [Finset.sum_range_succ]
    push_cast at hstep ⊢
    linarith

/-! ## 2. Gaussian special functions -/

/-- The standard normal density `φ`. -/
def nPhi (x : ℝ) : ℝ := Real.exp (-x ^ 2 / 2) / Real.sqrt (2 * π)

/-- `g(t) = e^{−t²}`. -/
def gG (t : ℝ) : ℝ := Real.exp (-t ^ 2)

/-- `E(y) = ∫_{−∞}^y e^{−t²} dt` (so `E(y) = √π Φ(√2 y)`). -/
def gInt (y : ℝ) : ℝ := ∫ t in Iic y, gG t

/-- The standard normal distribution function `Φ`. -/
def nCdf (x : ℝ) : ℝ := cdf (gaussianReal 0 1) x

lemma gaussianPDFReal_eq_nPhi : gaussianPDFReal 0 1 = nPhi := by
  funext x
  rw [gaussianPDFReal_def]
  simp only [NNReal.coe_one, mul_one, sub_zero, nPhi]
  ring

lemma nPhi_pos (x : ℝ) : 0 < nPhi x := by unfold nPhi; positivity

lemma continuous_nPhi : Continuous nPhi := by unfold nPhi; fun_prop

lemma integrable_nPhi : Integrable nPhi := by
  simpa [gaussianPDFReal_eq_nPhi] using integrable_gaussianPDFReal 0 1

lemma two_le_sqrt_two_pi : 2 ≤ Real.sqrt (2 * π) := by
  rw [Real.le_sqrt (by norm_num) (by positivity)]
  nlinarith [Real.pi_gt_three]

lemma nPhi_le_half (x : ℝ) : nPhi x ≤ 1 / 2 := by
  unfold nPhi
  have h1 : Real.exp (-x ^ 2 / 2) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith [sq_nonneg x])
  have h2 := two_le_sqrt_two_pi
  rw [div_le_div_iff₀ (by linarith) (by norm_num)]
  nlinarith [Real.exp_pos (-x ^ 2 / 2)]

lemma hasDerivAt_nPhi (x : ℝ) : HasDerivAt nPhi (-x * nPhi x) x := by
  refine HasDerivAt.congr_deriv (HasDerivAt.div_const (HasDerivAt.exp (HasDerivAt.div_const
    (HasDerivAt.fun_neg (HasDerivAt.fun_pow (hasDerivAt_id' x) 2)) 2)) (Real.sqrt (2 * π))) ?_
  simp only [nPhi]; norm_num; ring

lemma hasDerivAt_nPhi1 (x : ℝ) :
    HasDerivAt (fun x => -x * nPhi x) ((x ^ 2 - 1) * nPhi x) x := by
  refine HasDerivAt.congr_deriv (HasDerivAt.fun_mul (HasDerivAt.fun_neg (hasDerivAt_id' x))
    (hasDerivAt_nPhi x)) ?_
  ring

lemma gG_pos (t : ℝ) : 0 < gG t := Real.exp_pos _

lemma gG_le_one (t : ℝ) : gG t ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith [sq_nonneg t])

lemma continuous_gG : Continuous gG := by unfold gG; fun_prop

lemma hasDerivAt_gG (t : ℝ) : HasDerivAt gG (-2 * t * gG t) t := by
  refine HasDerivAt.congr_deriv (HasDerivAt.exp (HasDerivAt.fun_neg
    (HasDerivAt.fun_pow (hasDerivAt_id' t) 2))) ?_
  simp only [gG]; norm_num; ring

lemma hasDerivAt_gG1 (t : ℝ) :
    HasDerivAt (fun t => -2 * t * gG t) ((4 * t ^ 2 - 2) * gG t) t := by
  refine HasDerivAt.congr_deriv (HasDerivAt.fun_mul (HasDerivAt.const_mul (-2) (hasDerivAt_id' t))
    (hasDerivAt_gG t)) ?_
  ring

lemma integrable_gG : Integrable gG := by
  have h := integrable_exp_neg_mul_sq (b := 1) one_pos
  simp only [neg_mul, one_mul] at h
  exact h

lemma gInt_sub (a b : ℝ) : gInt b - gInt a = ∫ t in a..b, gG t :=
  intervalIntegral.integral_Iic_sub_Iic integrable_gG.integrableOn integrable_gG.integrableOn

lemma hasDerivAt_gInt (y : ℝ) : HasDerivAt gInt (gG y) y := by
  have h := HasStrictDerivAt.hasDerivAt (continuous_gG.integral_hasStrictDerivAt 0 y)
  have e : gInt = fun u => gInt 0 + ∫ t in (0 : ℝ)..u, gG t := by
    funext u; rw [← gInt_sub]; ring
  rw [e]
  exact HasDerivAt.const_add _ h

lemma gInt_nonneg (y : ℝ) : 0 ≤ gInt y :=
  setIntegral_nonneg measurableSet_Iic (fun t _ => (gG_pos t).le)

lemma gInt_le_sqrt_pi (y : ℝ) : gInt y ≤ Real.sqrt π := by
  calc gInt y ≤ ∫ t, gG t :=
        setIntegral_le_integral integrable_gG (ae_of_all _ fun t => (gG_pos t).le)
    _ = Real.sqrt π := by simpa [gG] using integral_gaussian 1

/-- Mills-ratio bound: for `y < 0`, `∫_{−∞}^y e^{−c t²} dt ≤ e^{−c y²}/(2c|y|)`. -/
lemma integral_Iic_exp_le_mills {c y : ℝ} (hc : 0 < c) (hy : y < 0) :
    ∫ t in Iic y, Real.exp (-c * t ^ 2) ≤ Real.exp (-c * y ^ 2) / (2 * c * (-y)) := by
  have hint : Integrable fun t : ℝ => Real.exp (-c * t ^ 2) := integrable_exp_neg_mul_sq hc
  have hint2 : Integrable fun t : ℝ => t * Real.exp (-c * t ^ 2) := integrable_mul_exp_neg_mul_sq hc
  have hmono : ∫ t in Iic y, Real.exp (-c * t ^ 2)
      ≤ ∫ t in Iic y, y⁻¹ * (t * Real.exp (-c * t ^ 2)) := by
    refine setIntegral_mono_on hint.integrableOn (Integrable.const_mul hint2 y⁻¹).integrableOn
      measurableSet_Iic (fun t ht => ?_)
    have h1 : 1 ≤ y⁻¹ * t := by
      rw [← div_eq_inv_mul, one_le_div_of_neg hy]; exact ht
    have := Real.exp_pos (-c * t ^ 2)
    nlinarith
  have hFTC : ∫ t in Iic y, t * Real.exp (-c * t ^ 2)
      = -Real.exp (-c * y ^ 2) / (2 * c) - 0 := by
    refine integral_Iic_of_hasDerivAt_of_tendsto' (f := fun t => -Real.exp (-c * t ^ 2) / (2 * c))
      (fun x _ => ?_) hint2.integrableOn ?_
    · refine HasDerivAt.congr_deriv (HasDerivAt.div_const (HasDerivAt.fun_neg (HasDerivAt.exp
        (HasDerivAt.const_mul (-c) (HasDerivAt.fun_pow (hasDerivAt_id' x) 2)))) (2 * c)) ?_
      field_simp; norm_num; ring
    · have h1 : Tendsto (fun t : ℝ => -c * t ^ 2) atBot atBot := by
        have h2 : Tendsto (fun t : ℝ => t ^ 2) atBot atTop := by
          have := (tendsto_pow_atTop (α := ℝ) two_ne_zero).comp tendsto_neg_atBot_atTop
          refine this.congr (fun t => ?_)
          simp
        exact (tendsto_neg_atTop_atBot.comp (h2.const_mul_atTop hc)).congr (fun t => by simp)
      have := (Real.tendsto_exp_atBot.comp h1).neg.div_const (2 * c)
      simpa using this
  rw [integral_const_mul, hFTC] at hmono
  have : y⁻¹ * (-Real.exp (-c * y ^ 2) / (2 * c) - 0) = Real.exp (-c * y ^ 2) / (2 * c * (-y)) := by
    have hy0 : y ≠ 0 := hy.ne
    rw [sub_zero]; field_simp
  linarith

lemma gInt_le_mills {y : ℝ} (hy : y < 0) : gInt y ≤ gG y / (2 * (-y)) := by
  have := integral_Iic_exp_le_mills (c := 1) one_pos hy
  simpa [gInt, gG] using this

lemma nCdf_eq_integral (x : ℝ) : nCdf x = ∫ t in Iic x, nPhi t := by
  rw [nCdf, cdf_eq_real, measureReal_def, gaussianReal_apply_eq_integral 0 one_ne_zero,
    ENNReal.toReal_ofReal (setIntegral_nonneg measurableSet_Iic
      (fun t _ => gaussianPDFReal_nonneg 0 1 t)), gaussianPDFReal_eq_nPhi]

lemma nCdf_sub (a b : ℝ) : nCdf b - nCdf a = ∫ t in a..b, nPhi t := by
  rw [nCdf_eq_integral, nCdf_eq_integral]
  exact intervalIntegral.integral_Iic_sub_Iic integrable_nPhi.integrableOn integrable_nPhi.integrableOn

lemma hasDerivAt_nCdf (x : ℝ) : HasDerivAt nCdf (nPhi x) x := by
  have h := HasStrictDerivAt.hasDerivAt (continuous_nPhi.integral_hasStrictDerivAt 0 x)
  have e : nCdf = fun u => nCdf 0 + ∫ t in (0 : ℝ)..u, nPhi t := by
    funext u; rw [← nCdf_sub]; ring
  rw [e]
  exact HasDerivAt.const_add _ h

lemma nCdf_nonneg (x : ℝ) : 0 ≤ nCdf x := cdf_nonneg _ x

lemma nCdf_le_one (x : ℝ) : nCdf x ≤ 1 := cdf_le_one _ x

lemma nCdf_mono : Monotone nCdf := (cdf (gaussianReal 0 1)).mono

lemma nCdf_zero : nCdf 0 = 1 / 2 := by
  have h1 := intervalIntegral.integral_Iic_add_Ioi (μ := volume) (f := nPhi) (b := 0)
    integrable_nPhi.integrableOn integrable_nPhi.integrableOn
  have h0 : ∫ t, nPhi t = 1 := by
    rw [← gaussianPDFReal_eq_nPhi]; exact integral_gaussianPDFReal_eq_one 0 one_ne_zero
  have h2 : ∫ t in Iic (0 : ℝ), nPhi t = ∫ t in Ioi (0 : ℝ), nPhi t := by
    have := integral_comp_neg_Iic 0 nPhi
    have e : (fun x => nPhi (-x)) = nPhi := by funext x; simp [nPhi]
    rw [e, neg_zero] at this
    exact this
  rw [nCdf_eq_integral]
  linarith

/-- Gaussian tail: `Φ(−a) ≤ e^{−a²/2}` for `a ≥ 1`. -/
lemma nCdf_neg_le {a : ℝ} (ha : 1 ≤ a) : nCdf (-a) ≤ Real.exp (-a ^ 2 / 2) := by
  rw [nCdf_eq_integral]
  have e : (fun t => nPhi t) = fun t => (Real.sqrt (2 * π))⁻¹ * Real.exp (-(1 / 2) * t ^ 2) := by
    funext t; simp only [nPhi]; ring_nf
  rw [e, integral_const_mul]
  have hm := integral_Iic_exp_le_mills (c := 1 / 2) (by norm_num) (y := -a) (by linarith)
  have hs := two_le_sqrt_two_pi
  have hE : 0 < Real.exp (-(1 / 2) * (-a) ^ 2) := Real.exp_pos _
  have e2 : Real.exp (-(1 / 2) * (-a) ^ 2) = Real.exp (-a ^ 2 / 2) := by ring_nf
  rw [e2] at hm hE
  have hI : 0 ≤ ∫ t in Iic (-a), Real.exp (-(1 / 2) * t ^ 2) :=
    setIntegral_nonneg measurableSet_Iic (fun t _ => (Real.exp_pos _).le)
  have h3 : Real.exp (-a ^ 2 / 2) / (2 * (1 / 2) * (- -a)) ≤ Real.exp (-a ^ 2 / 2) := by
    rw [div_le_iff₀ (by linarith)]; nlinarith
  have h4 : (Real.sqrt (2 * π))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
  calc (Real.sqrt (2 * π))⁻¹ * ∫ t in Iic (-a), Real.exp (-(1 / 2) * t ^ 2)
      ≤ 1 * ∫ t in Iic (-a), Real.exp (-(1 / 2) * t ^ 2) :=
        mul_le_mul_of_nonneg_right h4 hI
    _ ≤ Real.exp (-a ^ 2 / 2) := by linarith

lemma continuous_nCdf : Continuous nCdf := continuous_of_hasDerivAt hasDerivAt_nCdf

/-- `∫_{(a,∞)} e^{−(b−m)²} db = E(m − a)`. -/
lemma integral_Ioi_gG_sub (a m : ℝ) : ∫ b in Ioi a, gG (b - m) = gInt (m - a) := by
  rw [← integral_indicator measurableSet_Ioi]
  rw [← integral_add_right_eq_self (μ := volume) _ m]
  have e : (fun t => (Ioi a).indicator (fun b => gG (b - m)) (t + m)) = (Ioi (a - m)).indicator gG := by
    funext t
    by_cases ht : a - m < t
    · rw [indicator_of_mem (show t + m ∈ Ioi a from by simp only [mem_Ioi]; linarith),
        indicator_of_mem (show t ∈ Ioi (a - m) from ht)]
      simp
    · rw [indicator_of_notMem (show t + m ∉ Ioi a from by simp only [mem_Ioi]; linarith),
        indicator_of_notMem (show t ∉ Ioi (a - m) from ht)]
  rw [e, integral_indicator measurableSet_Ioi, gInt]
  have := integral_comp_neg_Iic (m - a) gG
  have e2 : (fun x => gG (-x)) = gG := by funext x; simp [gG]
  rw [e2, neg_sub] at this
  exact this.symm

/-! ## 3. The distribution function `p` of one amplitude ray and its derivative -/

/-- `p z v = P(Z₁ ≤ v + z, Z₁ + Z₂ ≤ v + 4z)` for independent standard Gaussians `Z₁, Z₂`
(SD l. 680). -/
def pJ (z v : ℝ) : ℝ :=
  ((gaussianReal 0 1).prod (gaussianReal 0 1)).real
    {x : ℝ × ℝ | x.1 ≤ v + z ∧ x.1 + x.2 ≤ v + 4 * z}

/-- The closed form of `p′` (SD (3.10)): `Φ(3z) φ(v+z) + (2π)⁻¹ e^{−((v+4z)/2)²} E((v−2z)/2)`. -/
def qJ (z v : ℝ) : ℝ :=
  nCdf (3 * z) * nPhi (v + z) + (2 * π)⁻¹ * (gG ((v + 4 * z) / 2) * gInt ((v - 2 * z) / 2))

lemma measurableSet_pJ (z v : ℝ) :
    MeasurableSet {x : ℝ × ℝ | x.1 ≤ v + z ∧ x.1 + x.2 ≤ v + 4 * z} :=
  (measurableSet_le measurable_fst measurable_const).inter
    (measurableSet_le (measurable_fst.add measurable_snd) measurable_const)

lemma pJ_nonneg (z v : ℝ) : 0 ≤ pJ z v := measureReal_nonneg

lemma pJ_le_one (z v : ℝ) : pJ z v ≤ 1 := measureReal_le_one

/-- Fubini: `p(v) = E Φ(v + min(z, 4z − Z₂))`. -/
lemma pJ_eq_integral (z v : ℝ) :
    pJ z v = ∫ b, nCdf (v + min z (4 * z - b)) ∂(gaussianReal 0 1) := by
  rw [pJ, measureReal_def, Measure.prod_apply_symm (measurableSet_pJ z v)]
  have hsec : ∀ b : ℝ, (fun a => (a, b)) ⁻¹' {x : ℝ × ℝ | x.1 ≤ v + z ∧ x.1 + x.2 ≤ v + 4 * z}
      = Iic (v + min z (4 * z - b)) := by
    intro b; ext a
    simp only [mem_preimage, mem_ofPred_eq, mem_Iic]
    rw [← min_add_add_left, le_min_iff]
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨h1, by linarith⟩
    · rintro ⟨h1, h2⟩; exact ⟨h1, by linarith⟩
  simp_rw [hsec]
  rw [← integral_toReal]
  · congr 1; funext b; rw [nCdf, cdf_eq_real, measureReal_def]
  · have hmono : Monotone fun x : ℝ => (gaussianReal 0 1) (Iic x) :=
      fun x y hxy => measure_mono (Iic_subset_Iic.2 hxy)
    exact (hmono.measurable.comp (by fun_prop : Measurable fun b : ℝ => v + min z (4 * z - b))).aemeasurable
  · exact ae_of_all _ fun b => measure_lt_top _ _

lemma pJ_le_nCdf (z v : ℝ) : pJ z v ≤ nCdf (v + z) := by
  rw [pJ_eq_integral]
  calc ∫ b, nCdf (v + min z (4 * z - b)) ∂(gaussianReal 0 1)
      ≤ ∫ _b, nCdf (v + z) ∂(gaussianReal 0 1) := by
        refine integral_mono_of_nonneg (ae_of_all _ fun b => nCdf_nonneg _) (integrable_const _)
          (ae_of_all _ fun b => nCdf_mono ?_)
        linarith [min_le_left z (4 * z - b)]
    _ = nCdf (v + z) := by simp

lemma hasDerivAt_pJ_integral (z v : ℝ) :
    HasDerivAt (pJ z) (∫ b, nPhi (v + min z (4 * z - b)) ∂(gaussianReal 0 1)) v := by
  have e : pJ z = fun v => ∫ b, nCdf (v + min z (4 * z - b)) ∂(gaussianReal 0 1) :=
    funext (pJ_eq_integral z)
  rw [e]
  have hcF : ∀ x, Continuous fun b : ℝ => nCdf (x + min z (4 * z - b)) := fun x =>
    continuous_nCdf.comp (by fun_prop)
  have hcF' : ∀ x, Continuous fun b : ℝ => nPhi (x + min z (4 * z - b)) := fun x =>
    continuous_nPhi.comp (by fun_prop)
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (s := univ) (bound := fun _ => (1 : ℝ))
    (F := fun x b => nCdf (x + min z (4 * z - b)))
    (F' := fun x b => nPhi (x + min z (4 * z - b))) univ_mem
    (Eventually.of_forall fun x => (hcF x).aestronglyMeasurable) ?_ (hcF' v).aestronglyMeasurable
    ?_ (integrable_const 1) ?_).2
  · refine Integrable.mono' (integrable_const 1) (hcF v).aestronglyMeasurable
      (ae_of_all _ fun b => ?_)
    rw [Real.norm_of_nonneg (nCdf_nonneg _)]; exact nCdf_le_one _
  · refine ae_of_all _ fun b x _ => ?_
    rw [Real.norm_of_nonneg (nPhi_pos _).le]; linarith [nPhi_le_half (x + min z (4 * z - b))]
  · refine ae_of_all _ fun b x _ => ?_
    exact HasDerivAt.congr_deriv (HasDerivAt.comp x (hasDerivAt_nCdf _)
      (HasDerivAt.add_const _ (hasDerivAt_id' x))) (by ring)

/-- Integrals against `gaussianReal 0 1` over a measurable set, as Lebesgue integrals. -/
lemma setIntegral_gaussianReal {s : Set ℝ} (hs : MeasurableSet s) (f : ℝ → ℝ) :
    ∫ b in s, f b ∂(gaussianReal 0 1) = ∫ b in s, nPhi b * f b := by
  rw [← integral_indicator hs, ← integral_indicator hs, integral_gaussianReal_eq_integral_smul one_ne_zero,
    gaussianPDFReal_eq_nPhi]
  congr 1; funext b
  by_cases hb : b ∈ s
  · simp [indicator_of_mem hb]
  · simp [indicator_of_notMem hb]

lemma nPhi_mul_nPhi (b c : ℝ) :
    nPhi b * nPhi (c - b) = (2 * π)⁻¹ * (gG (c / 2) * gG (b - c / 2)) := by
  simp only [nPhi, gG]
  rw [div_mul_div_comm, ← Real.exp_add, ← Real.exp_add, Real.mul_self_sqrt (by positivity)]
  rw [show -b ^ 2 / 2 + -(c - b) ^ 2 / 2 = -(c / 2) ^ 2 + -(b - c / 2) ^ 2 by ring]
  field_simp

/-- **SD (3.10)**: `p′ = qJ`. -/
lemma integral_nPhi_min (z v : ℝ) :
    ∫ b, nPhi (v + min z (4 * z - b)) ∂(gaussianReal 0 1) = qJ z v := by
  have hcF' : Continuous fun b : ℝ => nPhi (v + min z (4 * z - b)) :=
    continuous_nPhi.comp (by fun_prop)
  have hint : Integrable (fun b : ℝ => nPhi (v + min z (4 * z - b))) (gaussianReal 0 1) := by
    refine Integrable.mono' (integrable_const (1 / 2 : ℝ)) hcF'.aestronglyMeasurable
      (ae_of_all _ fun b => ?_)
    rw [Real.norm_of_nonneg (nPhi_pos _).le]; exact nPhi_le_half _
  rw [← intervalIntegral.integral_Iic_add_Ioi (b := 3 * z) hint.integrableOn hint.integrableOn]
  have h1 : ∫ b in Iic (3 * z), nPhi (v + min z (4 * z - b)) ∂(gaussianReal 0 1)
      = nCdf (3 * z) * nPhi (v + z) := by
    rw [setIntegral_congr_fun measurableSet_Iic (g := fun _ => nPhi (v + z)) (fun b hb => by
      simp only [mem_Iic] at hb
      simp only [min_eq_left (show z ≤ 4 * z - b by linarith)])]
    rw [setIntegral_const, smul_eq_mul, nCdf, cdf_eq_real]
  have h2 : ∫ b in Ioi (3 * z), nPhi (v + min z (4 * z - b)) ∂(gaussianReal 0 1)
      = (2 * π)⁻¹ * (gG ((v + 4 * z) / 2) * gInt ((v - 2 * z) / 2)) := by
    rw [setIntegral_congr_fun measurableSet_Ioi (g := fun b => nPhi ((v + 4 * z) - b)) (fun b hb => by
      simp only [mem_Ioi] at hb
      simp only [min_eq_right (show 4 * z - b ≤ z by linarith)]; ring_nf)]
    rw [setIntegral_gaussianReal measurableSet_Ioi]
    simp_rw [nPhi_mul_nPhi]
    rw [integral_const_mul, integral_const_mul, integral_Ioi_gG_sub]
    congr 3; ring
  rw [h1, h2, qJ]

theorem hasDerivAt_pJ (z v : ℝ) : HasDerivAt (pJ z) (qJ z v) v := by
  rw [← integral_nPhi_min]; exact hasDerivAt_pJ_integral z v

/-! ## 4. Elementary bounds and the one-sided SD (3.11) -/

lemma exp_three_halves_ge : 4.35 ≤ Real.exp (3 / 2) := by
  have h1 := Real.exp_one_gt_d9
  have h2 := Real.quadratic_le_exp_of_nonneg (x := 1 / 2) (by norm_num)
  have e : Real.exp (3 / 2) = Real.exp 1 * Real.exp (1 / 2) := by rw [← Real.exp_add]; norm_num
  rw [e]; nlinarith

lemma exp_neg_three_halves_le : Real.exp (-(3 / 2)) ≤ 0.23 := by
  rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by norm_num)]
  linarith [exp_three_halves_ge]

lemma exp_neg_half_le : Real.exp (-(1 / 2)) ≤ 0.62 := by
  have h2 := Real.quadratic_le_exp_of_nonneg (x := 1 / 2) (by norm_num)
  rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by norm_num)]
  linarith

lemma inv_sqrt_two_pi_le : (Real.sqrt (2 * π))⁻¹ ≤ 0.4 := by
  have : 2.5 ≤ Real.sqrt (2 * π) := by
    rw [Real.le_sqrt (by norm_num) (by positivity)]; nlinarith [Real.pi_gt_d2]
  rw [inv_le_comm₀ (by positivity) (by norm_num)]; linarith

lemma sqrt_pi_le : Real.sqrt π ≤ 1.7725 := by
  rw [Real.sqrt_le_left (by norm_num)]; nlinarith [Real.pi_lt_d4]

lemma inv_two_pi_le : (2 * π)⁻¹ ≤ 0.15924 := by
  rw [inv_le_comm₀ (by positivity) (by norm_num)]; nlinarith [Real.pi_gt_d2]

lemma inv_two_pi_nonneg : 0 ≤ (2 * π)⁻¹ := by positivity

/-- `s − 1/2 ≤ e^{s − 3/2}`. -/
lemma sub_half_le_exp (s : ℝ) : s - 1 / 2 ≤ Real.exp (s - 3 / 2) := by
  linarith [Real.add_one_le_exp (s - 3 / 2)]

lemma B1 (u : ℝ) : (u ^ 2 - 1) * Real.exp (-u ^ 2 / 2) ≤ 2 * Real.exp (-(3 / 2)) := by
  have h := sub_half_le_exp (u ^ 2 / 2)
  have he : Real.exp (u ^ 2 / 2 - 3 / 2) * Real.exp (-u ^ 2 / 2) = Real.exp (-(3 / 2)) := by
    rw [← Real.exp_add]; ring_nf
  nlinarith [Real.exp_pos (-u ^ 2 / 2)]

lemma B2 (t : ℝ) : (4 * t ^ 2 - 2) * gG t ≤ 4 * Real.exp (-(3 / 2)) := by
  have h := sub_half_le_exp (t ^ 2)
  have he : Real.exp (t ^ 2 - 3 / 2) * gG t = Real.exp (-(3 / 2)) := by
    simp only [gG]; rw [← Real.exp_add]; ring_nf
  nlinarith [gG_pos t]

lemma B3 (x y : ℝ) : -(2 * x + y) * (gG x * gG y) ≤ 1 := by
  set s := 2 * x + y with hs
  rcases le_or_gt 0 s with h0 | h0
  · have := mul_pos (gG_pos x) (gG_pos y); nlinarith
  have hxy : s ^ 2 / 5 ≤ x ^ 2 + y ^ 2 := by nlinarith [sq_nonneg (x - 2 * y)]
  have hg : gG x * gG y ≤ Real.exp (-(s ^ 2 / 5)) := by
    simp only [gG]; rw [← Real.exp_add]; exact Real.exp_le_exp.2 (by linarith)
  have hq := Real.quadratic_le_exp_of_nonneg (x := s ^ 2 / 5) (by positivity)
  have hpoly : -s ≤ 1 + s ^ 2 / 5 + (s ^ 2 / 5) ^ 2 / 2 := by
    nlinarith [sq_nonneg (s ^ 2 - 2), sq_nonneg (14 * s + 25)]
  have he : Real.exp (s ^ 2 / 5) * Real.exp (-(s ^ 2 / 5)) = 1 := by
    rw [← Real.exp_add]; simp
  have hpos := mul_pos (gG_pos x) (gG_pos y)
  nlinarith [Real.exp_pos (-(s ^ 2 / 5))]

lemma B4 (u : ℝ) : u * Real.exp (-u ^ 2 / 2) ≤ Real.exp (-(1 / 2)) := by
  have h := Real.add_one_le_exp ((u ^ 2 - 1) / 2)
  have he : Real.exp ((u ^ 2 - 1) / 2) * Real.exp (-u ^ 2 / 2) = Real.exp (-(1 / 2)) := by
    rw [← Real.exp_add]; ring_nf
  have hu : u ≤ (u ^ 2 - 1) / 2 + 1 := by nlinarith [sq_nonneg (u - 1)]
  nlinarith [Real.exp_pos (-u ^ 2 / 2)]

lemma B5 (t : ℝ) : t * gG t ≤ 1 / 2 := by
  have h := Real.add_one_le_exp (t ^ 2)
  have he : Real.exp (t ^ 2) * gG t = 1 := by simp only [gG]; rw [← Real.exp_add]; simp
  have ht : 2 * t ≤ t ^ 2 + 1 := by nlinarith [sq_nonneg (t - 1)]
  nlinarith [gG_pos t]

/-- `φ″ ≤ 1/5`. -/
lemma nPhi2_le (u : ℝ) : (u ^ 2 - 1) * nPhi u ≤ 1 / 5 := by
  have h := B1 u
  have h1 := exp_neg_three_halves_le
  have h2 := inv_sqrt_two_pi_le
  have e : (u ^ 2 - 1) * nPhi u = (u ^ 2 - 1) * Real.exp (-u ^ 2 / 2) * (Real.sqrt (2 * π))⁻¹ := by
    simp only [nPhi]; ring
  rw [e]
  have hi : 0 ≤ (Real.sqrt (2 * π))⁻¹ := by positivity
  nlinarith

/-- `g″ ≤ 1` for `g(t) = e^{−t²}`. -/
lemma gG2_le (t : ℝ) : (4 * t ^ 2 - 2) * gG t ≤ 1 := by
  linarith [B2 t, exp_neg_three_halves_le]

/-- The derivative of `qJ` (= `p″`). -/
def qJ1 (z v : ℝ) : ℝ :=
  nCdf (3 * z) * (-(v + z) * nPhi (v + z)) + (2 * π)⁻¹ *
    (1 / 2 * (-2 * ((v + 4 * z) / 2) * gG ((v + 4 * z) / 2)) * gInt ((v - 2 * z) / 2)
      + gG ((v + 4 * z) / 2) * (1 / 2 * gG ((v - 2 * z) / 2)))

/-- The second derivative of `qJ` (= `p‴`). -/
def qJ2 (z v : ℝ) : ℝ :=
  nCdf (3 * z) * (((v + z) ^ 2 - 1) * nPhi (v + z)) + (2 * π)⁻¹ *
    (1 / 2 * (1 / 2 * ((4 * ((v + 4 * z) / 2) ^ 2 - 2) * gG ((v + 4 * z) / 2))) * gInt ((v - 2 * z) / 2)
      + 1 / 2 * (-2 * ((v + 4 * z) / 2) * gG ((v + 4 * z) / 2)) * (1 / 2 * gG ((v - 2 * z) / 2))
      + (1 / 2 * (-2 * ((v + 4 * z) / 2) * gG ((v + 4 * z) / 2)) * (1 / 2 * gG ((v - 2 * z) / 2))
        + gG ((v + 4 * z) / 2) * (1 / 2 * (1 / 2 * (-2 * ((v - 2 * z) / 2) * gG ((v - 2 * z) / 2))))))

lemma hd_half (c v : ℝ) : HasDerivAt (fun v : ℝ => (v + c) / 2) (1 / 2) v :=
  HasDerivAt.div_const (HasDerivAt.add_const c (hasDerivAt_id' v)) 2

lemma hd_half_sub (c v : ℝ) : HasDerivAt (fun v : ℝ => (v - c) / 2) (1 / 2) v :=
  HasDerivAt.div_const (HasDerivAt.sub_const c (hasDerivAt_id' v)) 2

lemma hasDerivAt_qJ (z v : ℝ) : HasDerivAt (qJ z) (qJ1 z v) v := by
  have hA : HasDerivAt (fun v => nPhi (v + z)) (-(v + z) * nPhi (v + z)) v :=
    HasDerivAt.congr_deriv (HasDerivAt.comp (h₂ := nPhi) (h := fun v : ℝ => v + z) v
      (hasDerivAt_nPhi (v + z)) (HasDerivAt.add_const z (hasDerivAt_id' v))) (by ring)
  have hx : HasDerivAt (fun v => gG ((v + 4 * z) / 2))
      (1 / 2 * (-2 * ((v + 4 * z) / 2) * gG ((v + 4 * z) / 2))) v :=
    HasDerivAt.congr_deriv (HasDerivAt.comp (h₂ := gG) (h := fun v : ℝ => (v + 4 * z) / 2) v
      (hasDerivAt_gG _) (hd_half (4 * z) v)) (by ring)
  have hy : HasDerivAt (fun v => gInt ((v - 2 * z) / 2)) (1 / 2 * gG ((v - 2 * z) / 2)) v :=
    HasDerivAt.congr_deriv (HasDerivAt.comp (h₂ := gInt) (h := fun v : ℝ => (v - 2 * z) / 2) v
      (hasDerivAt_gInt _) (hd_half_sub (2 * z) v)) (by ring)
  exact HasDerivAt.congr_deriv (HasDerivAt.fun_add (HasDerivAt.const_mul _ hA)
    (HasDerivAt.const_mul _ (HasDerivAt.fun_mul hx hy))) (by simp only [qJ1])

lemma hasDerivAt_qJ1 (z v : ℝ) : HasDerivAt (qJ1 z) (qJ2 z v) v := by
  have hA : HasDerivAt (fun v => -(v + z) * nPhi (v + z)) (((v + z) ^ 2 - 1) * nPhi (v + z)) v :=
    HasDerivAt.congr_deriv (HasDerivAt.comp (h := fun v : ℝ => v + z) (h₂ := fun u => -u * nPhi u)
      v (hasDerivAt_nPhi1 (v + z)) (HasDerivAt.add_const z (hasDerivAt_id' v))) (by ring)
  have hx : HasDerivAt (fun v => gG ((v + 4 * z) / 2))
      (1 / 2 * (-2 * ((v + 4 * z) / 2) * gG ((v + 4 * z) / 2))) v :=
    HasDerivAt.congr_deriv (HasDerivAt.comp (h₂ := gG) (h := fun v : ℝ => (v + 4 * z) / 2) v
      (hasDerivAt_gG _) (hd_half (4 * z) v)) (by ring)
  have hx1 : HasDerivAt (fun v => -2 * ((v + 4 * z) / 2) * gG ((v + 4 * z) / 2))
      (1 / 2 * ((4 * ((v + 4 * z) / 2) ^ 2 - 2) * gG ((v + 4 * z) / 2))) v :=
    HasDerivAt.congr_deriv (HasDerivAt.comp (h := fun v : ℝ => (v + 4 * z) / 2)
      (h₂ := fun t => -2 * t * gG t) v (hasDerivAt_gG1 _) (hd_half (4 * z) v)) (by ring)
  have hgy : HasDerivAt (fun v => gG ((v - 2 * z) / 2))
      (1 / 2 * (-2 * ((v - 2 * z) / 2) * gG ((v - 2 * z) / 2))) v :=
    HasDerivAt.congr_deriv (HasDerivAt.comp (h₂ := gG) (h := fun v : ℝ => (v - 2 * z) / 2) v
      (hasDerivAt_gG _) (hd_half_sub (2 * z) v)) (by ring)
  have hy : HasDerivAt (fun v => gInt ((v - 2 * z) / 2)) (1 / 2 * gG ((v - 2 * z) / 2)) v :=
    HasDerivAt.congr_deriv (HasDerivAt.comp (h₂ := gInt) (h := fun v : ℝ => (v - 2 * z) / 2) v
      (hasDerivAt_gInt _) (hd_half_sub (2 * z) v)) (by ring)
  have t1 := HasDerivAt.fun_mul (HasDerivAt.const_mul (1 / 2 : ℝ) hx1) hy
  have t2 := HasDerivAt.fun_mul hx (HasDerivAt.const_mul (1 / 2 : ℝ) hgy)
  exact HasDerivAt.congr_deriv (HasDerivAt.fun_add (HasDerivAt.const_mul _ hA)
    (HasDerivAt.const_mul _ (HasDerivAt.fun_add t1 t2))) (by simp only [qJ2])

/-- **SD (3.11), one-sided**: `p‴ ≤ 1/3`. -/
theorem qJ2_le (z v : ℝ) : qJ2 z v ≤ 1 / 3 := by
  set u := v + z
  set x := (v + 4 * z) / 2
  set y := (v - 2 * z) / 2
  have hP0 := nCdf_nonneg (3 * z)
  have hP1 := nCdf_le_one (3 * z)
  have hE0 := gInt_nonneg y
  have hE1 := gInt_le_sqrt_pi y
  have hc0 := inv_two_pi_nonneg
  have hc1 := inv_two_pi_le
  have hs := sqrt_pi_le
  have he := exp_neg_three_halves_le
  have hepos := Real.exp_pos (-(3 / 2))
  -- term 1
  have t1 : nCdf (3 * z) * ((u ^ 2 - 1) * nPhi u) ≤ 2 * 0.23 * 0.4 := by
    have hb : (u ^ 2 - 1) * nPhi u ≤ 2 * 0.23 * 0.4 := by
      have e : (u ^ 2 - 1) * nPhi u = (u ^ 2 - 1) * Real.exp (-u ^ 2 / 2) * (Real.sqrt (2 * π))⁻¹ := by
        simp only [nPhi]; ring
      rw [e]
      have hi : 0 ≤ (Real.sqrt (2 * π))⁻¹ := by positivity
      nlinarith [B1 u, inv_sqrt_two_pi_le]
    rcases le_or_gt 0 ((u ^ 2 - 1) * nPhi u) with h | h
    · nlinarith
    · nlinarith
  -- term 2
  have t2 : 1 / 2 * (1 / 2 * ((4 * x ^ 2 - 2) * gG x)) * gInt y ≤ 0.23 * 1.7725 := by
    have hb := B2 x
    rcases le_or_gt 0 ((4 * x ^ 2 - 2) * gG x) with h | h
    · have : (4 * x ^ 2 - 2) * gG x * gInt y ≤ 4 * Real.exp (-(3 / 2)) * Real.sqrt π :=
        mul_le_mul hb hE1 hE0 (by positivity)
      nlinarith
    · nlinarith
  -- term 3
  have t3 : 1 / 2 * (-2 * x * gG x) * (1 / 2 * gG y)
      + (1 / 2 * (-2 * x * gG x) * (1 / 2 * gG y) + gG x * (1 / 2 * (1 / 2 * (-2 * y * gG y))))
      ≤ 1 / 2 := by
    have hb := B3 x y
    nlinarith
  have hsum : qJ2 z v = nCdf (3 * z) * ((u ^ 2 - 1) * nPhi u) + (2 * π)⁻¹ *
      (1 / 2 * (1 / 2 * ((4 * x ^ 2 - 2) * gG x)) * gInt y
        + (1 / 2 * (-2 * x * gG x) * (1 / 2 * gG y)
        + (1 / 2 * (-2 * x * gG x) * (1 / 2 * gG y) + gG x * (1 / 2 * (1 / 2 * (-2 * y * gG y)))))) := by
    simp only [qJ2]; ring
  rw [hsum]
  have hinner : 1 / 2 * (1 / 2 * ((4 * x ^ 2 - 2) * gG x)) * gInt y
      + (1 / 2 * (-2 * x * gG x) * (1 / 2 * gG y)
        + (1 / 2 * (-2 * x * gG x) * (1 / 2 * gG y) + gG x * (1 / 2 * (1 / 2 * (-2 * y * gG y)))))
      ≤ 0.23 * 1.7725 + 1 / 2 := by linarith
  have := mul_le_mul_of_nonneg_left hinner hc0
  nlinarith

/-- `−p″ ≤ 2/5`. -/
lemma neg_qJ1_le (z v : ℝ) : -qJ1 z v ≤ 2 / 5 := by
  set u := v + z
  set x := (v + 4 * z) / 2
  set y := (v - 2 * z) / 2
  have hP0 := nCdf_nonneg (3 * z)
  have hP1 := nCdf_le_one (3 * z)
  have hE0 := gInt_nonneg y
  have hE1 := gInt_le_sqrt_pi y
  have hc0 := inv_two_pi_nonneg
  have hc1 := inv_two_pi_le
  have hs := sqrt_pi_le
  have t1 : nCdf (3 * z) * (u * nPhi u) ≤ 0.62 * 0.4 := by
    have hb : u * nPhi u ≤ 0.62 * 0.4 := by
      have e : u * nPhi u = u * Real.exp (-u ^ 2 / 2) * (Real.sqrt (2 * π))⁻¹ := by
        simp only [nPhi]; ring
      rw [e]
      have hi : 0 ≤ (Real.sqrt (2 * π))⁻¹ := by positivity
      nlinarith [B4 u, inv_sqrt_two_pi_le, exp_neg_half_le, Real.exp_pos (-(1 / 2))]
    rcases le_or_gt 0 (u * nPhi u) with h | h
    · nlinarith
    · nlinarith
  have t2 : x * gG x * gInt y ≤ 1 / 2 * 1.7725 := by
    rcases le_or_gt 0 (x * gG x) with h | h
    · have := mul_le_mul (B5 x) hE1 hE0 (by norm_num); nlinarith
    · nlinarith
  have hgg := mul_pos (gG_pos x) (gG_pos y)
  have hsum : -qJ1 z v = nCdf (3 * z) * (u * nPhi u) + (2 * π)⁻¹ * (x * gG x * gInt y
      - 1 / 2 * (gG x * gG y)) := by
    simp only [qJ1]; ring
  rw [hsum]
  have hinner : x * gG x * gInt y - 1 / 2 * (gG x * gG y) ≤ 1 / 2 * 1.7725 := by linarith
  have := mul_le_mul_of_nonneg_left hinner hc0
  nlinarith

/-- `f = 1 − p²` and its derivatives. -/
def fJ (z v : ℝ) : ℝ := 1 - pJ z v ^ 2
def fJ1 (z v : ℝ) : ℝ := -(2 * pJ z v * qJ z v)
def fJ2 (z v : ℝ) : ℝ := -(2 * (qJ z v * qJ z v + pJ z v * qJ1 z v))

lemma hasDerivAt_fJ (z v : ℝ) : HasDerivAt (fJ z) (fJ1 z v) v :=
  HasDerivAt.congr_deriv (HasDerivAt.const_sub 1 (HasDerivAt.fun_pow (hasDerivAt_pJ z v) 2))
    (by simp only [fJ1]; ring)

lemma hasDerivAt_fJ1 (z v : ℝ) : HasDerivAt (fJ1 z) (fJ2 z v) v :=
  HasDerivAt.congr_deriv (HasDerivAt.fun_neg (HasDerivAt.fun_mul
    (HasDerivAt.const_mul 2 (hasDerivAt_pJ z v)) (hasDerivAt_qJ z v)))
    (by simp only [fJ2]; ring)

/-- **SD (3.11), one-sided**: `(1 − p²)″ ≤ 4/5`. -/
theorem fJ2_le (z v : ℝ) : fJ2 z v ≤ 4 / 5 := by
  have h1 := neg_qJ1_le z v
  have h2 := pJ_nonneg z v
  have h3 := pJ_le_one z v
  simp only [fJ2]
  nlinarith [sq_nonneg (qJ z v), mul_le_mul_of_nonneg_left h1 h2]

/-! ## 5. SD (3.9): layer cake and independence of the two amplitude rays -/

lemma isProbabilityMeasure_stdCoord4 : IsProbabilityMeasure (stdCoord (Fin 4)) := by
  unfold stdCoord; infer_instance

lemma integrable_abs_coord (i : Fin 4) :
    Integrable (fun x : Fin 4 → ℝ => |x i|) (stdCoord (Fin 4)) := by
  have hid : Integrable (fun t : ℝ => |t|) (gaussianReal 0 1) :=
    ((memLp_id_gaussianReal (μ := 0) (v := 1) 1).integrable le_rfl).abs
  exact (measurePreserving_eval (μ := fun _ : Fin 4 => gaussianReal 0 1) i).integrable_comp_of_integrable hid

lemma map_pair_stdCoord_aux (F : (Fin 4 → ℝ) → ℝ × ℝ) (hF : Measurable F)
    (S : Set ℝ → Set ℝ → Fin 4 → Set ℝ)
    (hpre : ∀ s t, F ⁻¹' (s ×ˢ t) = Set.pi univ (S s t))
    (hprod : ∀ s t, ∏ k, (gaussianReal 0 1) (S s t k) = (gaussianReal 0 1) s * (gaussianReal 0 1) t) :
    (stdCoord (Fin 4)).map F = (gaussianReal 0 1).prod (gaussianReal 0 1) := by
  refine (Measure.prod_eq fun s t hs ht => ?_).symm
  rw [Measure.map_apply hF (hs.prod ht), hpre, stdCoord, Measure.pi_pi, hprod]

lemma map_pair01 :
    (stdCoord (Fin 4)).map (fun x => (x 0, x 1)) = (gaussianReal 0 1).prod (gaussianReal 0 1) := by
  refine map_pair_stdCoord_aux _ (by fun_prop) (fun s t => ![s, t, univ, univ]) (fun s t => ?_)
    (fun s t => ?_)
  · ext x; simp [Fin.forall_fin_succ]
  · simp [Fin.prod_univ_four]

lemma map_pair23 :
    (stdCoord (Fin 4)).map (fun x => (x 2, x 3)) = (gaussianReal 0 1).prod (gaussianReal 0 1) := by
  refine map_pair_stdCoord_aux _ (by fun_prop) (fun s t => ![univ, univ, s, t]) (fun s t => ?_)
    (fun s t => ?_)
  · ext x; simp [Fin.forall_fin_succ]
  · simp [Fin.prod_univ_four]

/-- **SD (3.9)** in the form used: `∫₀^U (1 − p(v)²) dv ≤ J₂(z)` for `U ≥ 0`. -/
theorem J2_ge_intervalIntegral (z U : ℝ) (hU : 0 ≤ U) : ∫ v in (0 : ℝ)..U, fJ z v ≤ J2 z := by
  have := isProbabilityMeasure_stdCoord4
  set π4 := stdCoord (Fin 4) with hπ4
  set Y : (Fin 4 → ℝ) → ℝ := fun x =>
    max 0 (max (max (x 0 - z) (x 0 + x 1 - 4 * z)) (max (x 2 - z) (x 2 + x 3 - 4 * z))) with hY
  have hJ : J2 z = ∫ x, Y x ∂π4 := rfl
  have hYc : Continuous Y := by fun_prop
  have hYint : Integrable Y π4 := by
    have hg : Integrable (fun x : Fin 4 → ℝ => |x 0| + |x 1| + |x 2| + |x 3| + 4 * |z|) π4 :=
      ((((integrable_abs_coord 0).add (integrable_abs_coord 1)).add (integrable_abs_coord 2)).add
        (integrable_abs_coord 3)).add (integrable_const _)
    refine Integrable.mono' hg hYc.aestronglyMeasurable (ae_of_all _ fun x => ?_)
    have h0 : 0 ≤ Y x := le_max_left _ _
    rw [Real.norm_of_nonneg h0]
    simp only [hY, max_le_iff]
    refine ⟨by positivity, ⟨?_, ?_⟩, ?_, ?_⟩ <;>
      linarith [le_abs_self (x 0), le_abs_self (x 1), le_abs_self (x 2), le_abs_self (x 3),
        neg_abs_le z, abs_nonneg (x 0), abs_nonneg (x 1), abs_nonneg (x 2), abs_nonneg (x 3),
        abs_nonneg z]
  have hYnn : 0 ≤ᵐ[π4] Y := ae_of_all _ fun x => le_max_left _ _
  rw [hJ, hYint.integral_eq_integral_meas_lt hYnn]
  -- independence and marginals
  have hind : iIndepFun (fun i (x : Fin 4 → ℝ) => x i) π4 :=
    iIndepFun_pi (μ := fun _ : Fin 4 => gaussianReal 0 1) (X := fun _ => id)
      (fun _ => measurable_id.aemeasurable)
  have hpair : IndepFun (fun x : Fin 4 → ℝ => (x 0, x 1)) (fun x => (x 2, x 3)) π4 :=
    hind.indepFun_prodMk_prodMk (fun i => measurable_pi_apply i) 0 1 2 3
      (by decide) (by decide) (by decide) (by decide)
  have htail : ∀ t : ℝ, 0 < t → π4.real {x | t < Y x} = fJ z t := by
    intro t ht
    set G := {y : ℝ × ℝ | y.1 ≤ t + z ∧ y.1 + y.2 ≤ t + 4 * z}
    have hG : MeasurableSet G := measurableSet_pJ z t
    have hset : {x | t < Y x}
        = ((fun x : Fin 4 → ℝ => (x 0, x 1)) ⁻¹' G ∩ (fun x : Fin 4 → ℝ => (x 2, x 3)) ⁻¹' G)ᶜ := by
      ext x
      simp only [mem_ofPred_eq, mem_compl_iff, mem_inter_iff, mem_preimage, G, hY, lt_max_iff,
        not_and_or, not_le]
      constructor
      · rintro (h | (h | h) | (h | h)) <;> first | (exact absurd h (not_lt.2 ht.le)) | (left; left; linarith) | (left; right; linarith) | (right; left; linarith) | (right; right; linarith)
      · rintro ((h | h) | (h | h))
        · right; left; left; linarith
        · right; left; right; linarith
        · right; right; left; linarith
        · right; right; right; linarith
    have hm1 : Measurable fun x : Fin 4 → ℝ => (x 0, x 1) := by fun_prop
    have hm2 : Measurable fun x : Fin 4 → ℝ => (x 2, x 3) := by fun_prop
    rw [hset, probReal_compl_eq_one_sub ((hm1 hG).inter (hm2 hG)), measureReal_def,
      hpair.measure_inter_preimage_eq_mul G G hG hG, ← Measure.map_apply hm1 hG,
      ← Measure.map_apply hm2 hG, map_pair01, map_pair23,
      ENNReal.toReal_mul, fJ, pJ, measureReal_def]
    ring
  have hint : IntegrableOn (fun t => π4.real {x | t < Y x}) (Ioi 0) := by
    have hl := lintegral_eq_lintegral_meas_lt π4 hYnn hYint.aemeasurable
    have hfin : ∫⁻ t in Ioi 0, π4 {x | t < Y x} ≠ ∞ := by
      rw [← hl]; exact (Integrable.lintegral_lt_top hYint).ne
    have hmeas : Measurable fun t : ℝ => π4 {x | t < Y x} :=
      Antitone.measurable (fun a b hab => measure_mono (fun x hx => lt_of_le_of_lt hab hx))
    exact integrable_toReal_of_lintegral_ne_top hmeas.aemeasurable hfin
  calc ∫ v in (0 : ℝ)..U, fJ z v = ∫ v in Ioc 0 U, π4.real {x | v < Y x} := by
        rw [intervalIntegral.integral_of_le hU]
        exact setIntegral_congr_fun measurableSet_Ioc (fun t ht => (htail t ht.1).symm)
    _ ≤ ∫ v in Ioi 0, π4.real {x | v < Y x} :=
        setIntegral_mono_set hint (ae_of_all _ fun t => measureReal_nonneg)
          (Ioc_subset_Ioi_self.eventuallyLE)

end LFPPSmallDisorder.LD
