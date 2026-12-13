import LFPPSmallDisorder.Defs.Profile
import LFPPSmallDisorder.Defs.Periodic
import LFPPSmallDisorder.Profile.Mixture
import LFPPSmallDisorder.Profile.PSD
import LFPPSmallDisorder.Hess.PolyField
import LQGDimension.Gaussian.SudakovFernique
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# H2 — Spheres: mixture expansion, truncation, comparison (packet P-LS-H2)

Packet H2 of `planning/PACKETS-LS.md`; source LS-HESS §3 (`blueprint/LS-HESS.md`, Lemmas S1, S2, S4 and the
"consequence for increments").  Nodes: `HESS:lemS1`, `HESS:lemS2`, `HESS:sphere-increments`, `HESS:lemS4`,
`HESS:lemS4#psd`, `HESS:lemS4#route-sf`.

* `H2.hasSum_xiCoeff` (Lemma S1 (a)): `Σ_k c_k p^k = h B_ε(2q − 2p)` for every real `p`, with
  `c_k = xiCoeff ε h q k`; exchange of sum and integral by dominated convergence on `[ε², 1]`
  (`|xiInt q k u · p^k| ≤ ε⁻¹ (|p|/ε²)^k / k!`).
* `H2.xiCoeff_pos` (Lemma S1): `c_k > 0`.
* `H2.hasSum_xiCoeff_deriv2` (Lemma S1 (b)): `Σ_k (k+2)(k+1) c_{k+2} p^k = 4 h B_ε''(2q − 2p)`
  (`Bpp`); `H2.xi_deriv2_partial` (Lemma S1 (c)): for `p ≥ 0` these partial sums increase in `K`,
  are `≥ 2c₂ > 0` from the first term on, and converge to `4 h B_ε''(2q − 2p)`.
  Both come from `H2.hasSum_integral_xiInt` (the integrand `u^r e^{-q/u}/(u^k k!)`, `r ≤ 0`).
* `H2.trunc_incr_le`, `H2.xi_trunc_incr_le` (Lemma S2): for `|p| ≤ q`,
  `0 ≤ ξ_K(q) − ξ_K(p) ≤ ξ(q) − ξ(p) = h [B_ε(0) − B_ε(2q − 2p)]`.
* `H2.sphere_norm_sub_sq_div`, `H2.abs_inner_div_le` (sphere increments): on `|x|² = |y|² = qm`,
  `|x − y|²/m = 2q − 2p` with `p = x·y/m ∈ [−q, q]`.
* `H2.polyCov_incr_le_perCov_incr`: the canonical increments of the polynomial kernel are dominated by those of
  `perCov` on `sphereProd m M q`.
* Headlines `P_H2_hasSum_xi`, `P_H2_poly_le_per` (Lemma S4 by route SF: `gramBridge` for the Gram kernel
  `polyCov` (H3's `inner_polyFeatSites`), `gramRepresentation` for `perCov` (PSD by U2), then
  `LQGDimension.sudakovFernique` with the drift `b`).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory Filter Topology Set
open scoped Interval RealInnerProductSpace

namespace LFPPSmallDisorder

open HigherDimLFPP (Rd)
open LQGDimension (gaussianExpectedMax PSDOn vecExpectedMax)

namespace H2

/-! ## Lemma S1: the series of `ξ(p) = h B_ε(2q − 2p)` -/

/-- The integrand `u^r e^{-q/u} / (u^k k!)`; `r = -1/2` gives `xiCoeff`, `r = -5/2` its second
derivative (Lemma S1 (b)). -/
def xiInt (r q : ℝ) (k : ℕ) (u : ℝ) : ℝ :=
  u ^ r * Real.exp (-q / u) * (u ^ k * (k.factorial : ℝ))⁻¹

lemma eps_sq_bounds {ε : ℝ} (hε : ε ∈ Ioo (0 : ℝ) 1) : 0 < ε ^ 2 ∧ ε ^ 2 < 1 := by
  obtain ⟨h0, h1⟩ := hε
  exact ⟨by positivity, by nlinarith⟩

lemma xiInt_continuousOn (r q : ℝ) (k : ℕ) {a : ℝ} (ha : 0 < a) :
    ContinuousOn (xiInt r q k) (Ici a) := by
  have hne : ∀ u ∈ Ici a, u ≠ 0 := fun u hu => (ha.trans_le hu).ne'
  unfold xiInt
  refine ContinuousOn.mul (ContinuousOn.mul ?_ ?_) ?_
  · exact ContinuousOn.rpow_const continuousOn_id fun u hu => Or.inl (hne u hu)
  · exact (continuousOn_const.div continuousOn_id hne).rexp
  · refine ContinuousOn.inv₀ ((continuousOn_id.pow k).mul continuousOn_const) fun u hu => ?_
    have := hne u hu
    have : (0 : ℝ) < k.factorial := by exact_mod_cast k.factorial_pos
    positivity

lemma xiInt_pos (r q : ℝ) (k : ℕ) {u : ℝ} (hu : 0 < u) : 0 < xiInt r q k u := by
  unfold xiInt
  have : (0 : ℝ) < k.factorial := by exact_mod_cast k.factorial_pos
  have := Real.rpow_pos_of_pos hu r
  positivity

lemma xiCoeff_eq (ε h q : ℝ) (k : ℕ) :
    xiCoeff ε h q k = h * Real.sqrt (Real.pi / 2) * ∫ u in ε ^ 2..1, xiInt (-(1 / 2)) q k u := rfl

/-- **Lemma S1** (positivity of the coefficients). -/
theorem xiCoeff_pos {ε h q : ℝ} (hε : ε ∈ Ioo (0 : ℝ) 1) (hh : 0 < h) (k : ℕ) :
    0 < xiCoeff ε h q k := by
  obtain ⟨he0, he1⟩ := eps_sq_bounds hε
  rw [xiCoeff_eq]
  have hint : 0 < ∫ u in ε ^ 2..1, xiInt (-(1 / 2)) q k u := by
    refine intervalIntegral.intervalIntegral_pos_of_pos_on ?_ (fun u hu => xiInt_pos _ q k
      (he0.trans hu.1)) he1
    refine ContinuousOn.intervalIntegrable ((xiInt_continuousOn _ q k he0).mono ?_)
    rw [uIcc_of_le he1.le]
    exact Icc_subset_Ici_self
  have := Real.sqrt_pos.2 (by positivity : (0 : ℝ) < Real.pi / 2)
  positivity

/-- Pointwise series: `u^r e^{-q/u} e^{p/u} = Σ_k xiInt r q k u * p^k`. -/
lemma hasSum_xiInt (r q p : ℝ) {u : ℝ} (hu : 0 < u) :
    HasSum (fun k => xiInt r q k u * p ^ k) (u ^ r * Real.exp (-(2 * q - 2 * p) / (2 * u))) := by
  have hexp : HasSum (fun k : ℕ => (p / u) ^ k / (k.factorial : ℝ)) (Real.exp (p / u)) := by
    rw [Real.exp_eq_exp_ℝ]
    exact NormedSpace.expSeries_div_hasSum_exp (p / u)
  have h2 := hexp.mul_left (u ^ r * Real.exp (-q / u))
  have hval : u ^ r * Real.exp (-q / u) * Real.exp (p / u)
      = u ^ r * Real.exp (-(2 * q - 2 * p) / (2 * u)) := by
    rw [mul_assoc, ← Real.exp_add]
    congr 2
    field_simp
    ring
  rw [hval] at h2
  refine h2.congr_fun fun k => ?_
  unfold xiInt
  have : (0 : ℝ) < k.factorial := by exact_mod_cast k.factorial_pos
  rw [div_pow]
  field_simp

/-- Exchange of sum and integral on `[ε², 1]` (dominated convergence, `r ≤ 0`, `q ≥ 0`):
`Σ_k ∫ xiInt r q k u · p^k du = ∫ u^r e^{-(2q − 2p)/(2u)} du`. -/
theorem hasSum_integral_xiInt {ε r q : ℝ} (hε : ε ∈ Ioo (0 : ℝ) 1) (hr : r ≤ 0) (hq : 0 ≤ q)
    (p : ℝ) :
    HasSum (fun k => ∫ u in ε ^ 2..1, xiInt r q k u * p ^ k)
      (∫ u in ε ^ 2..1, u ^ r * Real.exp (-(2 * q - 2 * p) / (2 * u))) := by
  obtain ⟨he0, he1⟩ := eps_sq_bounds hε
  have hI : Ι (ε ^ 2) 1 = Ioc (ε ^ 2) 1 := uIoc_of_le he1.le
  set A : ℝ := (ε ^ 2) ^ r
  let bound : ℕ → ℝ → ℝ := fun k _ => A * ((|p| / ε ^ 2) ^ k / (k.factorial : ℝ))
  refine intervalIntegral.hasSum_integral_of_dominated_convergence bound ?_ ?_ ?_ ?_ ?_
  · intro k
    rw [hI]
    refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioc
    exact ((xiInt_continuousOn r q k he0).mul continuousOn_const).mono
      (Ioc_subset_Ioi_self.trans Ioi_subset_Ici_self)
  · intro k
    refine Filter.Eventually.of_forall fun u hu => ?_
    rw [hI] at hu
    have hu0 : 0 < u := he0.trans hu.1
    have hfac : (0 : ℝ) < k.factorial := by exact_mod_cast k.factorial_pos
    have hA : u ^ r ≤ A := Real.rpow_le_rpow_of_nonpos he0 hu.1.le hr
    have hE : Real.exp (-q / u) ≤ 1 := by
      rw [Real.exp_le_one_iff]
      exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 hq) hu0.le
    have hP : |p| ^ k / (u ^ k * (k.factorial : ℝ)) ≤ (|p| / ε ^ 2) ^ k / (k.factorial : ℝ) := by
      rw [div_pow, div_div]
      refine div_le_div_of_nonneg_left (by positivity) (by positivity) ?_
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ he0.le hu.1.le k) hfac.le
    have hpos := Real.rpow_pos_of_pos hu0 r
    unfold xiInt
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_of_pos hpos, abs_of_pos (Real.exp_pos _),
      abs_inv, abs_of_pos (by positivity : (0 : ℝ) < u ^ k * k.factorial), abs_pow]
    calc u ^ r * Real.exp (-q / u) * (u ^ k * (k.factorial : ℝ))⁻¹ * |p| ^ k
        = u ^ r * Real.exp (-q / u) * (|p| ^ k / (u ^ k * (k.factorial : ℝ))) := by
          ring
      _ ≤ A * 1 * ((|p| / ε ^ 2) ^ k / (k.factorial : ℝ)) := by
          gcongr
      _ = bound k u := by simp [bound]
  · exact Filter.Eventually.of_forall fun u _ =>
      (Real.summable_pow_div_factorial _).mul_left A
  · simp only [bound]
    exact intervalIntegrable_const
  · refine Filter.Eventually.of_forall fun u hu => ?_
    rw [hI] at hu
    exact hasSum_xiInt r q p (he0.trans hu.1)

/-- **Lemma S1 (a)**: `Σ_k c_k p^k = h B_ε(2q − 2p)`. -/
theorem hasSum_xiCoeff {ε h q : ℝ} (hε : ε ∈ Ioo (0 : ℝ) 1) (hq : 0 ≤ q) (p : ℝ) :
    HasSum (fun k => xiCoeff ε h q k * p ^ k) (h * Beps ε (2 * q - 2 * p)) := by
  have h3 := (hasSum_integral_xiInt hε (by norm_num : -(1 / 2 : ℝ) ≤ 0) hq p).mul_left
    (h * Real.sqrt (Real.pi / 2))
  have hval : h * Beps ε (2 * q - 2 * p) = h * Real.sqrt (Real.pi / 2) *
      ∫ u in ε ^ 2..1, u ^ (-(1 / 2 : ℝ)) * Real.exp (-(2 * q - 2 * p) / (2 * u)) := by
    rw [Beps, mul_assoc]
  rw [hval]
  refine h3.congr_fun fun k => ?_
  rw [xiCoeff_eq, intervalIntegral.integral_mul_const]
  ring

/-- The coefficients of `ξ''`: `(k+2)(k+1) c_{k+2} = h √(π/2) ∫ u^{-5/2} e^{-q/u} / (u^k k!) du`. -/
lemma xiCoeff_two_eq {ε h q : ℝ} (hε : ε ∈ Ioo (0 : ℝ) 1) (k : ℕ) :
    ((k : ℝ) + 2) * ((k : ℝ) + 1) * xiCoeff ε h q (k + 2)
      = h * Real.sqrt (Real.pi / 2) * ∫ u in ε ^ 2..1, xiInt (-(5 / 2)) q k u := by
  obtain ⟨he0, he1⟩ := eps_sq_bounds hε
  have hint : ∫ u in ε ^ 2..1, xiInt (-(5 / 2)) q k u
      = ∫ u in ε ^ 2..1, ((k : ℝ) + 2) * ((k : ℝ) + 1) * xiInt (-(1 / 2)) q (k + 2) u := by
    refine intervalIntegral.integral_congr fun u hu => ?_
    rw [uIcc_of_le he1.le] at hu
    have hu0 : 0 < u := he0.trans_le hu.1
    have hfac : (0 : ℝ) < k.factorial := by exact_mod_cast k.factorial_pos
    have hr : u ^ (-(1 / 2 : ℝ)) = u ^ (-(5 / 2 : ℝ)) * u ^ 2 := by
      rw [← Real.rpow_natCast, ← Real.rpow_add hu0]
      norm_num
    simp only [xiInt, hr, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
    have := Real.rpow_pos_of_pos hu0 (-(5 / 2 : ℝ))
    field_simp
    ring
  rw [hint, intervalIntegral.integral_const_mul, xiCoeff_eq]
  ring

/-- **Lemma S1 (b)**: `ξ''(p) = Σ_k (k+2)(k+1) c_{k+2} p^k = 4 h B_ε''(2q − 2p)` (as a sum of the
termwise second derivative of `Σ_k c_k p^k`). -/
theorem hasSum_xiCoeff_deriv2 {ε h q : ℝ} (hε : ε ∈ Ioo (0 : ℝ) 1) (hq : 0 ≤ q) (p : ℝ) :
    HasSum (fun k : ℕ => ((k : ℝ) + 2) * ((k : ℝ) + 1) * xiCoeff ε h q (k + 2) * p ^ k)
      (4 * h * Bpp ε (2 * q - 2 * p)) := by
  have h3 := (hasSum_integral_xiInt hε (by norm_num : -(5 / 2 : ℝ) ≤ 0) hq p).mul_left
    (h * Real.sqrt (Real.pi / 2))
  have hval : 4 * h * Bpp ε (2 * q - 2 * p) = h * Real.sqrt (Real.pi / 2) *
      ∫ u in ε ^ 2..1, u ^ (-(5 / 2 : ℝ)) * Real.exp (-(2 * q - 2 * p) / (2 * u)) := by
    rw [Bpp]
    ring
  rw [hval]
  refine h3.congr_fun fun k => ?_
  rw [xiCoeff_two_eq hε, intervalIntegral.integral_mul_const]
  ring

/-- **Lemma S1 (c)**: for `p ≥ 0` the partial sums `ξ_K''(p) = Σ_{k < K} (k+2)(k+1) c_{k+2} p^k`
(`K` terms, i.e. the second derivative of the degree-`K+1` truncation) are nondecreasing in `K`,
at least `2 c₂ > 0` once `K ≥ 1`, and converge to `ξ''(p) = 4 h B_ε''(2q − 2p)`. -/
theorem xi_deriv2_partial {ε h q : ℝ} (hε : ε ∈ Ioo (0 : ℝ) 1) (hh : 0 < h) (hq : 0 ≤ q) {p : ℝ}
    (hp : 0 ≤ p) :
    Monotone (fun K => ∑ k ∈ Finset.range K,
        ((k : ℝ) + 2) * ((k : ℝ) + 1) * xiCoeff ε h q (k + 2) * p ^ k) ∧
      (∀ K, 1 ≤ K → 2 * xiCoeff ε h q 2 ≤ ∑ k ∈ Finset.range K,
        ((k : ℝ) + 2) * ((k : ℝ) + 1) * xiCoeff ε h q (k + 2) * p ^ k) ∧
      0 < 2 * xiCoeff ε h q 2 ∧
      Tendsto (fun K => ∑ k ∈ Finset.range K,
        ((k : ℝ) + 2) * ((k : ℝ) + 1) * xiCoeff ε h q (k + 2) * p ^ k) atTop
        (𝓝 (4 * h * Bpp ε (2 * q - 2 * p))) := by
  have hterm : ∀ k : ℕ, 0 ≤ ((k : ℝ) + 2) * ((k : ℝ) + 1) * xiCoeff ε h q (k + 2) * p ^ k :=
    fun k => by have := xiCoeff_pos (q := q) hε hh (k + 2); positivity
  have hmono : Monotone (fun K => ∑ k ∈ Finset.range K,
      ((k : ℝ) + 2) * ((k : ℝ) + 1) * xiCoeff ε h q (k + 2) * p ^ k) :=
    monotone_nat_of_le_succ fun K => by
      rw [Finset.sum_range_succ]
      linarith [hterm K]
  refine ⟨hmono, fun K hK => ?_, by linarith [xiCoeff_pos (q := q) hε hh 2],
    (hasSum_xiCoeff_deriv2 hε hq p).tendsto_sum_nat⟩
  refine le_trans (le_of_eq ?_) (hmono hK)
  simp

/-! ## Lemma S2: truncation lowers increments -/

/-- `p^k ≤ q^k` for `|p| ≤ q`. -/
lemma pow_le_pow_of_abs_le {p q : ℝ} (hpq : |p| ≤ q) (k : ℕ) : p ^ k ≤ q ^ k :=
  ((le_abs_self _).trans (abs_pow p k).le).trans (pow_le_pow_left₀ (abs_nonneg p) hpq k)

/-- **Lemma S2** (general series form): for nonnegative coefficients and `|p| ≤ q`,
`0 ≤ ξ_K(q) − ξ_K(p) ≤ ξ(q) − ξ(p)`. -/
theorem trunc_incr_le {c : ℕ → ℝ} (hc : ∀ k, 0 ≤ c k) {p q ξp ξq : ℝ}
    (hp : HasSum (fun k => c k * p ^ k) ξp) (hq : HasSum (fun k => c k * q ^ k) ξq)
    (hpq : |p| ≤ q) (K : ℕ) :
    0 ≤ ∑ k ∈ Finset.range (K + 1), c k * q ^ k - ∑ k ∈ Finset.range (K + 1), c k * p ^ k ∧
      ∑ k ∈ Finset.range (K + 1), c k * q ^ k - ∑ k ∈ Finset.range (K + 1), c k * p ^ k
        ≤ ξq - ξp := by
  have hterm : ∀ k, 0 ≤ c k * q ^ k - c k * p ^ k := fun k => by
    rw [← mul_sub]
    exact mul_nonneg (hc k) (sub_nonneg.2 (pow_le_pow_of_abs_le hpq k))
  rw [← Finset.sum_sub_distrib]
  exact ⟨Finset.sum_nonneg fun k _ => hterm k,
    sum_le_hasSum _ (fun k _ => hterm k) (hq.sub hp)⟩

/-- **Lemma S2** for `ξ(p) = h B_ε(2q − 2p)`: for `|p| ≤ q`,
`0 ≤ ξ_K(q) − ξ_K(p) ≤ h [B_ε(0) − B_ε(2q − 2p)]`. -/
theorem xi_trunc_incr_le {ε h q : ℝ} (hε : ε ∈ Ioo (0 : ℝ) 1) (hh : 0 < h) {p : ℝ} (hpq : |p| ≤ q)
    (K : ℕ) :
    0 ≤ ∑ k ∈ Finset.range (K + 1), xiCoeff ε h q k * q ^ k
        - ∑ k ∈ Finset.range (K + 1), xiCoeff ε h q k * p ^ k ∧
      ∑ k ∈ Finset.range (K + 1), xiCoeff ε h q k * q ^ k
        - ∑ k ∈ Finset.range (K + 1), xiCoeff ε h q k * p ^ k
        ≤ h * Beps ε 0 - h * Beps ε (2 * q - 2 * p) := by
  have hq0 : 0 ≤ q := (abs_nonneg p).trans hpq
  have hq := hasSum_xiCoeff (h := h) hε hq0 q
  rw [sub_self] at hq
  exact trunc_incr_le (fun k => (xiCoeff_pos hε hh k).le) (hasSum_xiCoeff hε hq0 p) hq hpq K

/-! ## Increments on spheres -/

/-- On `|x|² = |y|² = qm` (`m ≥ 1`): `|x − y|²/m = 2q − 2 (x·y/m)`. -/
lemma sphere_norm_sub_sq_div {m : ℕ} (hm : 1 ≤ m) {q : ℝ} {x y : Rd m}
    (hx : ‖x‖ ^ 2 = q * m) (hy : ‖y‖ ^ 2 = q * m) :
    ‖x - y‖ ^ 2 / m = 2 * q - 2 * (⟪x, y⟫ / m) := by
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  rw [norm_sub_sq_real, hx, hy]
  field_simp
  ring

/-- On `|x|² = |y|² = qm` (`m ≥ 1`): `|x·y/m| ≤ q`. -/
lemma abs_inner_div_le {m : ℕ} (hm : 1 ≤ m) {q : ℝ} {x y : Rd m}
    (hx : ‖x‖ ^ 2 = q * m) (hy : ‖y‖ ^ 2 = q * m) : |⟪x, y⟫ / m| ≤ q := by
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  rw [abs_div, Nat.abs_cast, div_le_iff₀ hm0]
  refine (abs_real_inner_le_norm x y).trans ?_
  nlinarith [sq_nonneg (‖x‖ - ‖y‖)]

/-- `⟪x, x⟫/m = q` on `|x|² = qm` (`m ≥ 1`). -/
lemma inner_self_div {m : ℕ} (hm : 1 ≤ m) {q : ℝ} {x : Rd m} (hx : ‖x‖ ^ 2 = q * m) :
    ⟪x, x⟫ / m = q := by
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  rw [real_inner_self_eq_norm_sq, hx]
  field_simp

/-- **Sphere increments, one site** (`HESS:sphere-increments` + Lemma S2): for `|x|² = |y|² = qm`,
the increment of the truncated kernel `m ξ_K(x·y/m)` is at most that of `m h B_ε(|x − y|²/m)`. -/
lemma site_incr_le (m : ℕ) (hm : 1 ≤ m) {ε h q : ℝ} (hε : ε ∈ Ioo (0 : ℝ) 1) (hh : 0 < h) (K : ℕ)
    {x y : Rd m} (hx : ‖x‖ ^ 2 = q * m) (hy : ‖y‖ ^ 2 = q * m) :
    (m : ℝ) * ∑ k ∈ Finset.range (K + 1), xiCoeff ε h q k * (⟪x, x⟫ / m) ^ k
        - 2 * ((m : ℝ) * ∑ k ∈ Finset.range (K + 1), xiCoeff ε h q k * (⟪x, y⟫ / m) ^ k)
        + (m : ℝ) * ∑ k ∈ Finset.range (K + 1), xiCoeff ε h q k * (⟪y, y⟫ / m) ^ k
      ≤ (m : ℝ) * h * Beps ε (‖x - x‖ ^ 2 / m) - 2 * ((m : ℝ) * h * Beps ε (‖x - y‖ ^ 2 / m))
        + (m : ℝ) * h * Beps ε (‖y - y‖ ^ 2 / m) := by
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  rw [inner_self_div hm hx, inner_self_div hm hy, sub_self, sub_self, norm_zero,
    sphere_norm_sub_sq_div hm hx hy]
  have h0 : (0 : ℝ) ^ 2 / m = 0 := by simp
  rw [h0]
  have hS2 := (xi_trunc_incr_le hε hh (abs_inner_div_le hm hx hy) K).2
  nlinarith [mul_le_mul_of_nonneg_left hS2 hm0]

/-- **Increment domination on `sphereProd`**: `d_poly(u, w)² ≤ d_per(u, w)²` for the canonical
(semi)metrics of `polyCov m M c K` and `perCov m M h B_ε`, `c = xiCoeff ε h q`. -/
theorem polyCov_incr_le_perCov_incr (m M : ℕ) (hm : 1 ≤ m) {ε h q : ℝ} (hε : ε ∈ Ioo (0 : ℝ) 1)
    (hh : 0 < h) (K : ℕ) {u w : Fin M → Rd m} (hu : u ∈ sphereProd m M q)
    (hw : w ∈ sphereProd m M q) :
    polyCov m M (xiCoeff ε h q) K u u - 2 * polyCov m M (xiCoeff ε h q) K u w
        + polyCov m M (xiCoeff ε h q) K w w
      ≤ perCov m M h (Beps ε) u u - 2 * perCov m M h (Beps ε) u w + perCov m M h (Beps ε) w w := by
  simp only [polyCov, perCov, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun j _ => ?_
  have := site_incr_le m hm hε hh K (hu j) (hw j)
  simp only [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib] at this
  linarith

end H2

/-! ## Headlines -/

/-- **H2, Lemma S1** (`HESS:lemS1`): the coefficients `c_k = xiCoeff ε h q k` are positive and
`Σ_k c_k p^k = h B_ε(2q − 2p)` for every real `p`. -/
theorem P_H2_hasSum_xi {ε h q : ℝ} (hε : ε ∈ Ioo (0 : ℝ) 1) (hh : 0 < h) (hq : 0 < q) (p : ℝ) :
    (∀ k, 0 < xiCoeff ε h q k) ∧ HasSum (fun k => xiCoeff ε h q k * p ^ k) (h * Beps ε (2 * q - 2 * p)) :=
  ⟨fun k => H2.xiCoeff_pos hε hh k, H2.hasSum_xiCoeff hε hq.le p⟩

set_option linter.unusedVariables false in
/-- **H2, Lemma S4** (`HESS:lemS4`, route SF): on finite subsets of the product of spheres, the
expected maximum for the truncated polynomial kernel is at most that for `perCov` of `B_ε`, with
the same drift.  (The hypothesis `hq` of the probe statement is not used: `0 ≤ q` follows from `hS`
whenever `S` is nonempty.) -/
theorem P_H2_poly_le_per (m M : ℕ) (hm : 1 ≤ m) {ε h q : ℝ} (hε : ε ∈ Ioo (0 : ℝ) 1) (hh : 0 < h) (hq : 0 < q)
    (K : ℕ) (S : Finset (Fin M → Rd m)) (hS : ∀ u ∈ S, u ∈ sphereProd m M q) (b : (Fin M → Rd m) → ℝ) :
    gaussianExpectedMax S (polyCov m M (xiCoeff ε h q) K) b
      ≤ gaussianExpectedMax S (perCov m M h (Beps ε)) b := by
  have hc : ∀ k, 0 ≤ xiCoeff ε h q k := fun k => (H2.xiCoeff_pos hε hh k).le
  -- the polynomial kernel is the Gram kernel of `Ψ = polyFeatSites` (H3, Lemma S3)
  set Ψ := polyFeatSites m M K (xiCoeff ε h q)
  have hpoly : gaussianExpectedMax S (polyCov m M (xiCoeff ε h q) K) b = vecExpectedMax S Ψ b := by
    rw [LQGDimension.gaussianExpectedMax_congr S b (C' := fun u w => ⟪Ψ u, Ψ w⟫)
      fun u _ w _ => (inner_polyFeatSites m M K _ hc u w).symm]
    exact LQGDimension.gramBridge _ _ S Ψ b
  -- `perCov` is PSD (U2, `HESS:lemS4#psd`), hence a Gram kernel on `S`
  have hpsd : PSDOn S (perCov m M h (Beps ε)) :=
    P_U2_perCov_psd m M hm hh.le (Beps ε) (P_U2_Beps_mixture hε).1 S
  obtain ⟨v, hv⟩ := LQGDimension.gramRepresentation _ S _ hpsd
  have hper : gaussianExpectedMax S (perCov m M h (Beps ε)) b = vecExpectedMax S v b := by
    rw [LQGDimension.gaussianExpectedMax_congr S b (C' := fun u w => ⟪v u, v w⟫)
      fun u hu w hw => (hv u hu w hw).symm]
    exact LQGDimension.gramBridge _ _ S v b
  rw [hpoly, hper]
  -- Sudakov–Fernique with drift (`HESS:lemS4#route-sf`)
  refine LQGDimension.sudakovFernique _ _ _ S Ψ v b fun u hu w hw => ?_
  have hsq : ‖Ψ u - Ψ w‖ ^ 2 ≤ ‖v u - v w‖ ^ 2 := by
    rw [norm_sub_sq_real, norm_sub_sq_real, ← real_inner_self_eq_norm_sq,
      ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
      hv u hu u hu, hv u hu w hw, hv w hw w hw]
    simp only [Ψ, inner_polyFeatSites m M K _ hc]
    exact H2.polyCov_incr_le_perCov_incr m M hm hε hh K (hS u hu) (hS w hw)
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 hsq

end LFPPSmallDisorder
