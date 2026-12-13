import SmallParameterAllDim.F.Lp.MaxDevRate
import SmallParameterAllDim.F.ParamRate
import SmallParameterAllDim.F.FaceMedian
import SmallParameterAllDim.G.Unif.Main
import SmallParameterAllDim.G.Geodesic.Unique
import SmallParameterAllDim.G.Height.Lemma73

/-!
# PF-31: Proposition 3.1 of F — (3.6) and (3.7) in `L^q` with rate `ξ^{1/8}` (PLAN-F, Layer C)

F = `source/first-order-every-dimension-2026-10-26.pdf`, Proposition 3.1, (3.6)–(3.7) (route D-3 of PLAN-F: F's
Proposition 3.1 is G's Lemma 4.3 plus the moment rate of the maximal deviation).

* `prop31_log`  (3.6): `‖log ρ(0,e₁)/ξ − H(0,e₁)‖_{L^q} ≤ C ξ^{1/8}` for every `q ≥ 2`;
* `prop31_unit` (3.7): `(ρ(0,e₁) − 1)/ξ − H(0,e₁) ∈ L^q` with `‖·‖_{L^q} ≤ C ξ^{1/8}` for every `q ≥ 1`,

uniformly over strong metrics `D` at small `ξ`, `ρ = rho D g`, `H = segPairing`.

## Route
(3.6): pick a constant-speed `D_g`-geodesic `η g` from `0` to `e₁` pointwise (it exists a.s.: PG-L41
`G.ae_existsUnique_constSpeedGeod`). G Lemma 4.3 (PG-L43 `remainder_Lq`) bounds
`‖log ρ − ξ H‖_q ≤ C₀ √q ξ √(m_{q/2}(η)) + C_q ξ √ω(ξ)`; PF-RATE gives `m_{q/2}(η) ≤ C ξ^{1/3}`, and
`ω(ξ) = ξ log²(e/ξ) + ℓ log(e/ℓ) ≤ C ξ^{1/4}` because `ℓ = |1 − ξ Q_ξ| ≤ √(2d) ξ`
(`F.abs_xi_mul_distExp_sub_one_le`, PF-82). Divide by `ξ`.
(3.7): `ρ = e^X` with `X = log ρ`; `0 ≤ e^X − 1 − X ≤ X² e^{|X|}` and the pointwise bound
`(X² e^{|X|}/ξ)^r ≤ ((4r/c)² ξ)^r e^{c|X|/ξ}` (for `2rξ ≤ c`), with G (3.21) `E e^{c|X|/ξ} ≤ 2` (PG-U
`G.expMoment_all`), give `‖(ρ − 1 − X)/ξ‖_r ≤ 2(4r/c)² ξ`; add (3.6) at `r = max q 2` and use monotonicity of `L^q`
norms on a probability space.

## Inputs taken as named hypotheses
* PG-L43 (`SmallParameterAllDim/G/Remainder/Energy.lean`, not landed): `RemainderLqStmt d` below is the planned statement
  of `remainder_Lq` (PLAN-G §3, PG-L43) verbatim after `(hd : 2 ≤ d)`, with the planned definitions
  `mpNorm p η := (∫⁻ g, ENNReal.ofReal (maxDev d (η g)) ^ p ∂normLGFLaw d).toReal ^ (1/p)` and
  `omegaG d ξ := ξ * log (e/ξ) ^ 2 + ℓ * log (e/ℓ)`, `ℓ := |1 − ξ * distExp d ξ|`, written out (`omegaG'` here); once
  PG-L43 lands it is discharged by `G.remainder_Lq hd` (delta-unfolding).
* PG-L42 (through PF-RATE, `SmallParameterAllDim/G/Remainder/GoodEvent.lean`, not landed): `EuclidGoodEventStmt d`,
  `MaxDevMomentUniformStmt d` of `F/Lp/MaxDevRate.lean`, discharged by `G.euclid_good_event hd`, `G.maxDev_moment_uniform hd`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory Filter Topology Set
open HigherDimLQGMetric HigherDimLQGContinuity
open HigherDimLFPP (Rd e₁)
open scoped ENNReal

namespace SmallParameterAllDim.F

variable {d : ℕ}

/-! ## The PG-L43 input (planned statement, PLAN-G §3) -/

/-- PG-L43's planned `omegaG d ξ := ξ log²(e/ξ) + ℓ log(e/ℓ)`, `ℓ = |1 − ξ Q_ξ|` (the term is `0` at `ℓ = 0` since
`Real.log 0 = 0`). -/
def omegaG' (d : ℕ) (ξ : ℝ) : ℝ :=
  ξ * Real.log (Real.exp 1 / ξ) ^ 2 +
    |1 - ξ * distExp d ξ| * Real.log (Real.exp 1 / |1 - ξ * distExp d ξ|)

/-- PG-L43 `remainder_Lq` (PLAN-G §3), verbatim after `(hd : 2 ≤ d)`, with `mpNorm (q/2) η` written out: G Lemma 4.3
with the explicit `q`-dependence. -/
def RemainderLqStmt (d : ℕ) : Prop :=
  ∃ C₀ : ℝ, 0 < C₀ ∧ ∀ q : ℝ, 2 ≤ q → ∃ ξ₃ Cq : ℝ, 0 < ξ₃ ∧
    ∀ ξ ∈ Ioc (0 : ℝ) ξ₃, ∀ D : DistRd d → ContMetric d, IsStrongExpMetric d ξ (distExp d ξ) D →
    ∀ η : DistRd d → C(unitInterval, Rd d), (∀ᵐ g ∂(normLGFLaw d), IsConstSpeedGeod (D g) 0 (e₁ d) (η g)) →
      eLpNorm (fun g => Real.log ((rho D g).1 (0, e₁ d)) - ξ * segPairing g 0 (e₁ d)) (ENNReal.ofReal q)
          (normLGFLaw d) ≤
        ENNReal.ofReal (C₀ * Real.sqrt q * ξ *
            Real.sqrt ((∫⁻ g, ENNReal.ofReal (STG.maxDev d (η g)) ^ (q / 2) ∂normLGFLaw d).toReal ^ (1 / (q / 2))) +
          Cq * ξ * Real.sqrt (omegaG' d ξ))

/-! ## Elementary real bounds -/

theorem rpow_le_rpow_of_le_one {ξ a b : ℝ} (hξ0 : 0 < ξ) (hξ1 : ξ ≤ 1) (hab : a ≤ b) : ξ ^ b ≤ ξ ^ a :=
  Real.rpow_le_rpow_of_exponent_ge hξ0 hξ1 hab

/-- `log(e/ξ) = 1 + log ξ⁻¹` for `ξ > 0`. -/
theorem log_e_div_eq {ξ : ℝ} (hξ : 0 < ξ) : Real.log (Real.exp 1 / ξ) = 1 + Real.log ξ⁻¹ := by
  rw [Real.log_div (Real.exp_pos 1).ne' hξ.ne', Real.log_exp, Real.log_inv]; ring

/-- `0 ≤ log(e/ξ) ≤ 4 ξ^{-3/8}` on `(0, 1]`. -/
theorem log_e_div_le {ξ : ℝ} (hξ0 : 0 < ξ) (hξ1 : ξ ≤ 1) :
    0 ≤ Real.log (Real.exp 1 / ξ) ∧ Real.log (Real.exp 1 / ξ) ≤ 4 * ξ ^ (-(3 / 8) : ℝ) := by
  rw [log_e_div_eq hξ0]
  have hl0 : 0 ≤ Real.log ξ⁻¹ := Real.log_nonneg (one_le_inv₀ hξ0 |>.2 hξ1)
  have h1 : Real.log ξ⁻¹ ≤ ξ⁻¹ ^ (3 / 8 : ℝ) / (3 / 8) :=
    Real.log_le_rpow_div (inv_nonneg.2 hξ0.le) (by norm_num)
  have h2 : ξ⁻¹ ^ (3 / 8 : ℝ) = ξ ^ (-(3 / 8) : ℝ) := by
    rw [Real.inv_rpow hξ0.le, Real.rpow_neg hξ0.le]
  have h3 : 1 ≤ ξ ^ (-(3 / 8) : ℝ) := Real.one_le_rpow_of_pos_of_le_one_of_nonpos hξ0 hξ1 (by norm_num)
  rw [h2] at h1
  constructor
  · linarith
  · linarith

/-- `ξ log²(e/ξ) ≤ 16 ξ^{1/4}` on `(0, 1]`. -/
theorem xi_mul_log_sq_le {ξ : ℝ} (hξ0 : 0 < ξ) (hξ1 : ξ ≤ 1) :
    ξ * Real.log (Real.exp 1 / ξ) ^ 2 ≤ 16 * ξ ^ (1 / 4 : ℝ) := by
  obtain ⟨h0, h1⟩ := log_e_div_le hξ0 hξ1
  have hsq : Real.log (Real.exp 1 / ξ) ^ 2 ≤ (4 * ξ ^ (-(3 / 8) : ℝ)) ^ 2 := pow_le_pow_left₀ h0 h1 2
  have he : ξ * (4 * ξ ^ (-(3 / 8) : ℝ)) ^ 2 = 16 * ξ ^ (1 / 4 : ℝ) := by
    rw [mul_pow, ← Real.rpow_natCast (ξ ^ _), ← Real.rpow_mul hξ0.le]
    have : ξ * ξ ^ ((-(3 / 8) : ℝ) * ((2 : ℕ) : ℝ)) = ξ ^ (1 / 4 : ℝ) := by
      conv_lhs => arg 1; rw [← Real.rpow_one ξ]
      rw [← Real.rpow_add hξ0]; norm_num
    calc ξ * ((4 : ℝ) ^ 2 * ξ ^ ((-(3 / 8) : ℝ) * ((2 : ℕ) : ℝ)))
        = 16 * (ξ * ξ ^ ((-(3 / 8) : ℝ) * ((2 : ℕ) : ℝ))) := by ring
      _ = 16 * ξ ^ (1 / 4 : ℝ) := by rw [this]
  calc ξ * Real.log (Real.exp 1 / ξ) ^ 2 ≤ ξ * (4 * ξ ^ (-(3 / 8) : ℝ)) ^ 2 :=
        mul_le_mul_of_nonneg_left hsq hξ0.le
    _ = 16 * ξ ^ (1 / 4 : ℝ) := he

/-- `ℓ log(e/ℓ) ≤ ℓ + 2√ℓ` for `ℓ ≥ 0`. -/
theorem mul_log_e_div_le_add_sqrt {l : ℝ} (hl : 0 ≤ l) : l * Real.log (Real.exp 1 / l) ≤ l + 2 * Real.sqrt l := by
  rcases hl.eq_or_lt with h | h
  · subst h; simp
  rw [log_e_div_eq h]
  have h1 : Real.log l⁻¹ ≤ l⁻¹ ^ (1 / 2 : ℝ) / (1 / 2) :=
    Real.log_le_rpow_div (inv_nonneg.2 h.le) (by norm_num)
  have h2 : l⁻¹ ^ (1 / 2 : ℝ) = (Real.sqrt l)⁻¹ := by
    rw [Real.inv_rpow h.le, Real.sqrt_eq_rpow]
  rw [h2] at h1
  have hs : 0 < Real.sqrt l := Real.sqrt_pos.2 h
  have h3 : l * (Real.sqrt l)⁻¹ = Real.sqrt l := by
    rw [← div_eq_mul_inv, Real.div_sqrt]
  calc l * (1 + Real.log l⁻¹) ≤ l * (1 + (Real.sqrt l)⁻¹ / (1 / 2)) :=
        mul_le_mul_of_nonneg_left (by linarith) h.le
    _ = l + 2 * (l * (Real.sqrt l)⁻¹) := by ring
    _ = l + 2 * Real.sqrt l := by rw [h3]

/-- The constant of `omegaG'_le`. -/
def omegaConst (d : ℕ) : ℝ := 16 + Real.sqrt (2 * d) + 2 * Real.sqrt (Real.sqrt (2 * d))

theorem omegaConst_nonneg (d : ℕ) : 0 ≤ omegaConst d := by unfold omegaConst; positivity

/-- `ω(ξ) ≤ K ξ^{1/4}` on `(0, 1]`, from `|1 − ξ Q_ξ| ≤ √(2d) ξ` (PF-82). -/
theorem omegaG'_le (hd : 2 ≤ d) {ξ : ℝ} (hξ0 : 0 < ξ) (hξ1 : ξ ≤ 1) :
    omegaG' d ξ ≤ omegaConst d * ξ ^ (1 / 4 : ℝ) := by
  set a : ℝ := Real.sqrt (2 * d)
  set l : ℝ := |1 - ξ * distExp d ξ|
  have hl0 : 0 ≤ l := abs_nonneg _
  have hla : l ≤ a * ξ := by
    have := abs_xi_mul_distExp_sub_one_le hd hξ0
    rwa [abs_sub_comm] at this
  have h1 := xi_mul_log_sq_le hξ0 hξ1
  have h2 := mul_log_e_div_le_add_sqrt hl0
  have hq : ξ ≤ ξ ^ (1 / 4 : ℝ) := by
    conv_lhs => rw [← Real.rpow_one ξ]
    exact rpow_le_rpow_of_le_one hξ0 hξ1 (by norm_num)
  have hsq : Real.sqrt l ≤ Real.sqrt a * ξ ^ (1 / 4 : ℝ) := by
    calc Real.sqrt l ≤ Real.sqrt (a * ξ) := Real.sqrt_le_sqrt hla
      _ = Real.sqrt a * ξ ^ (1 / 2 : ℝ) := by
          rw [Real.sqrt_mul (by positivity), Real.sqrt_eq_rpow ξ]
      _ ≤ Real.sqrt a * ξ ^ (1 / 4 : ℝ) :=
          mul_le_mul_of_nonneg_left (rpow_le_rpow_of_le_one hξ0 hξ1 (by norm_num)) (by positivity)
  have ha : 0 ≤ a := by positivity
  have h3 : l ≤ a * ξ ^ (1 / 4 : ℝ) := hla.trans (mul_le_mul_of_nonneg_left hq ha)
  unfold omegaG' omegaConst
  have : l * Real.log (Real.exp 1 / l) ≤ a * ξ ^ (1 / 4 : ℝ) + 2 * (Real.sqrt a * ξ ^ (1 / 4 : ℝ)) := by
    linarith
  linarith

/-- The deterministic step of (3.6): the right side of G Lemma 4.3, with `m_{q/2} ≤ C_r ξ^{1/3}`, is
`≤ K ξ · ξ^{1/8}` on `(0, 1]`. -/
theorem remainder_rhs_le (hd : 2 ≤ d) {C₀ q Cq Cr ξ m : ℝ} (hC₀ : 0 < C₀) (hξ0 : 0 < ξ) (hξ1 : ξ ≤ 1)
    (hm : m ≤ Cr * ξ ^ (1 / 3 : ℝ)) :
    C₀ * Real.sqrt q * ξ * Real.sqrt m + Cq * ξ * Real.sqrt (omegaG' d ξ) ≤
      (C₀ * Real.sqrt q * Real.sqrt (max Cr 0) + |Cq| * Real.sqrt (omegaConst d)) * ξ * ξ ^ (1 / 8 : ℝ) := by
  have hsm : Real.sqrt m ≤ Real.sqrt (max Cr 0) * ξ ^ (1 / 8 : ℝ) := by
    calc Real.sqrt m ≤ Real.sqrt (max Cr 0 * ξ ^ (1 / 3 : ℝ)) :=
          Real.sqrt_le_sqrt (hm.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)))
      _ = Real.sqrt (max Cr 0) * ξ ^ (1 / 6 : ℝ) := by
          rw [Real.sqrt_mul (le_max_right _ _), Real.sqrt_eq_rpow (ξ ^ _), ← Real.rpow_mul hξ0.le]; norm_num
      _ ≤ Real.sqrt (max Cr 0) * ξ ^ (1 / 8 : ℝ) :=
          mul_le_mul_of_nonneg_left (rpow_le_rpow_of_le_one hξ0 hξ1 (by norm_num)) (Real.sqrt_nonneg _)
  have hso : Real.sqrt (omegaG' d ξ) ≤ Real.sqrt (omegaConst d) * ξ ^ (1 / 8 : ℝ) := by
    calc Real.sqrt (omegaG' d ξ) ≤ Real.sqrt (omegaConst d * ξ ^ (1 / 4 : ℝ)) :=
          Real.sqrt_le_sqrt (omegaG'_le hd hξ0 hξ1)
      _ = Real.sqrt (omegaConst d) * ξ ^ (1 / 8 : ℝ) := by
          rw [Real.sqrt_mul (omegaConst_nonneg d), Real.sqrt_eq_rpow (ξ ^ _), ← Real.rpow_mul hξ0.le]; norm_num
  have hA : C₀ * Real.sqrt q * ξ * Real.sqrt m ≤
      C₀ * Real.sqrt q * ξ * (Real.sqrt (max Cr 0) * ξ ^ (1 / 8 : ℝ)) :=
    mul_le_mul_of_nonneg_left hsm (by positivity)
  have hB : Cq * ξ * Real.sqrt (omegaG' d ξ) ≤ |Cq| * ξ * (Real.sqrt (omegaConst d) * ξ ^ (1 / 8 : ℝ)) := by
    calc Cq * ξ * Real.sqrt (omegaG' d ξ) ≤ |Cq| * ξ * Real.sqrt (omegaG' d ξ) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self _) hξ0.le) (Real.sqrt_nonneg _)
      _ ≤ _ := mul_le_mul_of_nonneg_left hso (by positivity)
  nlinarith

/-! ## A pointwise geodesic choice -/

/-- A pointwise choice of a constant-speed `D_g`-geodesic from `0` to `e₁` (a constant path where none exists). No
measurability is needed: PG-L43 and PF-RATE quantify over all `η` with the a.s. geodesic property. -/
def geodChoice (D : DistRd d → ContMetric d) (g : DistRd d) : C(unitInterval, Rd d) :=
  haveI := Classical.propDecidable (∃ η : C(unitInterval, Rd d), IsConstSpeedGeod (D g) 0 (e₁ d) η)
  if h : ∃ η : C(unitInterval, Rd d), IsConstSpeedGeod (D g) 0 (e₁ d) η then h.choose
  else ContinuousMap.const _ 0

/-- The choice is a.s. a constant-speed geodesic (PG-L41 `G.ae_existsUnique_constSpeedGeod`). -/
theorem ae_isConstSpeedGeod_geodChoice (hd : 2 ≤ d) {ξ : ℝ} (hξ : ξ ∈ subcritSet d) {D : DistRd d → ContMetric d}
    (hD : IsStrongExpMetric d ξ (distExp d ξ) D) :
    ∀ᵐ g ∂(normLGFLaw d), IsConstSpeedGeod (D g) 0 (e₁ d) (geodChoice D g) := by
  have : IsProbabilityMeasure (normLGFLaw d) := (normLGFLaw_spec_holds d hd).1
  have hid : IsNormalizedLGF id (normLGFLaw d) := (normLGFLaw_spec_holds d hd).2.1
  filter_upwards [G.ae_existsUnique_constSpeedGeod hd hξ hD (normLGFLaw d) hid] with g hg
  have h : ∃ η, IsConstSpeedGeod (D g) 0 (e₁ d) η := hg.exists
  simp only [geodChoice, dite_eq_left h]
  exact h.choose_spec

/-! ## (3.6) -/

/-- **PF-31, F (3.6)** (PLAN-F §3 `prop31_log`): for every `q ≥ 2`, uniformly over strong metrics at small `ξ`,
`‖log ρ(0,e₁)/ξ − H(0,e₁)‖_{L^q} ≤ C ξ^{1/8}`; given PG-L42's two planned statements (through PF-RATE) and PG-L43's
planned `remainder_Lq`. -/
theorem prop31_log (hd : 2 ≤ d) (hGood : EuclidGoodEventStmt d) (hMom : MaxDevMomentUniformStmt d)
    (hRem : RemainderLqStmt d) : ∀ q : ℝ, 2 ≤ q → ∃ ξ₃ C : ℝ, 0 < ξ₃ ∧ ∀ ξ ∈ Ioc (0 : ℝ) ξ₃,
    ∀ D : DistRd d → ContMetric d, IsStrongExpMetric d ξ (distExp d ξ) D →
      eLpNorm (fun g => Real.log ((rho D g).1 (0, e₁ d)) / ξ - segPairing g 0 (e₁ d)) (ENNReal.ofReal q)
        (normLGFLaw d) ≤ ENNReal.ofReal (C * ξ ^ (1 / 8 : ℝ)) := by
  intro q hq
  obtain ⟨C₀, hC₀, hR⟩ := hRem
  obtain ⟨ξa, Cq, hξa, hRq⟩ := hR q hq
  obtain ⟨ξb, Cr, hξb, hrate⟩ := maxDev_moment_rate hd hGood hMom (q / 2) (by linarith)
  obtain ⟨ξc, hξc, hlog⟩ := G.logInt_all hd
  set K : ℝ := C₀ * Real.sqrt q * Real.sqrt (max Cr 0) + |Cq| * Real.sqrt (omegaConst d)
  refine ⟨min (min ξa ξb) (min ξc 1), K, lt_min (lt_min hξa hξb) (lt_min hξc one_pos), ?_⟩
  intro ξ hξ D hD
  obtain ⟨hξ0, hξ3⟩ := hξ
  have hξa' : ξ ≤ ξa := hξ3.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hξb' : ξ ≤ ξb := hξ3.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hξc' : ξ ≤ ξc := hξ3.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hξ1 : ξ ≤ 1 := hξ3.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hsub := (hlog ξ ⟨hξ0, hξc'⟩).1
  have hη := ae_isConstSpeedGeod_geodChoice hd hsub hD
  have h1 := hRq ξ ⟨hξ0, hξa'⟩ D hD (geodChoice D) hη
  have hm := hrate ξ ⟨hξ0, hξb'⟩ D hD (geodChoice D) hη
  have h2 := remainder_rhs_le (q := q) (Cq := Cq) hd hC₀ hξ0 hξ1 hm
  have hfun : (fun g => Real.log ((rho D g).1 (0, e₁ d)) / ξ - segPairing g 0 (e₁ d)) =
      ξ⁻¹ • (fun g => Real.log ((rho D g).1 (0, e₁ d)) - ξ * segPairing g 0 (e₁ d)) := by
    funext g; simp only [Pi.smul_apply, smul_eq_mul]; field_simp
  rw [hfun, eLpNorm_const_smul, Real.enorm_eq_ofReal (inv_nonneg.2 hξ0.le)]
  calc ENNReal.ofReal ξ⁻¹ *
        eLpNorm (fun g => Real.log ((rho D g).1 (0, e₁ d)) - ξ * segPairing g 0 (e₁ d)) (ENNReal.ofReal q)
          (normLGFLaw d)
      ≤ ENNReal.ofReal ξ⁻¹ * ENNReal.ofReal (K * ξ * ξ ^ (1 / 8 : ℝ)) := by
        gcongr
        exact h1.trans (ENNReal.ofReal_le_ofReal h2)
    _ = ENNReal.ofReal (K * ξ ^ (1 / 8 : ℝ)) := by
        rw [← ENNReal.ofReal_mul (inv_nonneg.2 hξ0.le)]; congr 1; field_simp

/-! ## The exponential remainder of (3.7) -/

/-- `(t² e^t / ξ)^r ≤ ((4r/c)² ξ)^r e^{ct/ξ}` for `t ≥ 0`, `r > 0`, `2 r ξ ≤ c`. -/
theorem sq_exp_div_rpow_le {t ξ c r : ℝ} (ht : 0 ≤ t) (hξ : 0 < ξ) (hc : 0 < c) (hr : 0 < r)
    (hrc : 2 * r * ξ ≤ c) :
    (t ^ 2 * Real.exp t / ξ) ^ r ≤ ((4 * r / c) ^ 2 * ξ) ^ r * Real.exp (c * t / ξ) := by
  set v : ℝ := c * t / (4 * r * ξ) with hv
  have hv0 : 0 ≤ v := by positivity
  have hv2 : v ^ 2 ≤ Real.exp (2 * v) := by
    have : v ≤ Real.exp v := by linarith [Real.add_one_le_exp v]
    calc v ^ 2 ≤ Real.exp v ^ 2 := pow_le_pow_left₀ hv0 this 2
      _ = Real.exp (2 * v) := by rw [← Real.exp_nat_mul]; norm_num
  have ht2 : t ^ 2 = (4 * r * ξ / c) ^ 2 * v ^ 2 := by rw [hv]; field_simp
  have heq : t ^ 2 * Real.exp t / ξ = ((4 * r / c) ^ 2 * ξ) * (v ^ 2 * Real.exp t) := by
    rw [ht2]; field_simp
  have hA : 0 ≤ (4 * r / c) ^ 2 * ξ := by positivity
  rw [heq, Real.mul_rpow hA (by positivity), Real.mul_rpow (by positivity) (Real.exp_pos _).le]
  refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg hA _)
  have h1 : (v ^ 2) ^ r ≤ Real.exp (c * t / (2 * ξ)) := by
    calc (v ^ 2) ^ r ≤ Real.exp (2 * v) ^ r := Real.rpow_le_rpow (by positivity) hv2 hr.le
      _ = Real.exp (c * t / (2 * ξ)) := by
          rw [← Real.exp_mul]; congr 1; rw [hv]; field_simp; ring
  have h2 : Real.exp t ^ r ≤ Real.exp (c * t / (2 * ξ)) := by
    rw [← Real.exp_mul]
    apply Real.exp_le_exp.2
    rw [le_div_iff₀ (by positivity)]
    nlinarith [mul_nonneg ht hξ.le]
  calc (v ^ 2) ^ r * Real.exp t ^ r ≤ Real.exp (c * t / (2 * ξ)) * Real.exp (c * t / (2 * ξ)) :=
        mul_le_mul h1 h2 (Real.rpow_nonneg (Real.exp_pos _).le _) (Real.exp_pos _).le
    _ = Real.exp (c * t / ξ) := by rw [← Real.exp_add]; congr 1; field_simp; ring

/-- The exponential remainder of (3.7): with `X = log ρ(0,e₁)`, if `E e^{c|X|/ξ} ≤ 2` and `2rξ ≤ c` then
`‖(ρ(0,e₁) − 1 − X)/ξ‖_{L^r} ≤ 2 (4r/c)² ξ`. -/
theorem eLpNorm_exp_remainder_le (hd : 2 ≤ d) {ξ c r : ℝ} (hξ : 0 < ξ) (hc : 0 < c) (hr : 1 ≤ r)
    (hrc : 2 * r * ξ ≤ c) {D : DistRd d → ContMetric d}
    (hW : ∫⁻ g, ENNReal.ofReal (Real.exp (c * |Real.log ((rho D g).1 (0, e₁ d))| / ξ)) ∂(normLGFLaw d) ≤ 2) :
    eLpNorm (fun g => ((rho D g).1 (0, e₁ d) - 1 - Real.log ((rho D g).1 (0, e₁ d))) / ξ) (ENNReal.ofReal r)
      (normLGFLaw d) ≤ ENNReal.ofReal (2 * ((4 * r / c) ^ 2 * ξ)) := by
  have hr0 : 0 < r := by linarith
  set M : ℝ := (4 * r / c) ^ 2 * ξ with hM
  have hM0 : 0 ≤ M := by positivity
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by simpa using hr0) ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hr0.le]
  have hpt : ∀ g, ‖((rho D g).1 (0, e₁ d) - 1 - Real.log ((rho D g).1 (0, e₁ d))) / ξ‖ₑ ^ r ≤
      ENNReal.ofReal (M ^ r) * ENNReal.ofReal (Real.exp (c * |Real.log ((rho D g).1 (0, e₁ d))| / ξ)) := by
    intro g
    have hpos : 0 < (rho D g).1 (0, e₁ d) := (rho D g).apply_pos (p2_zero_ne_e₁ (by omega))
    set X : ℝ := Real.log ((rho D g).1 (0, e₁ d)) with hX
    have hR : (rho D g).1 (0, e₁ d) = Real.exp X := (Real.exp_log hpos).symm
    rw [hR]
    have hnn : 0 ≤ (Real.exp X - 1 - X) / ξ := div_nonneg (by linarith [Real.add_one_le_exp X]) hξ.le
    have hle : (Real.exp X - 1 - X) / ξ ≤ |X| ^ 2 * Real.exp |X| / ξ := by
      apply div_le_div_of_nonneg_right _ hξ.le
      have := G.exp_le_one_add_add_sq_mul_exp_abs X
      rw [sq_abs]; linarith
    rw [Real.enorm_eq_ofReal hnn, ENNReal.ofReal_rpow_of_nonneg hnn hr0.le,
      ← ENNReal.ofReal_mul (Real.rpow_nonneg hM0 _)]
    apply ENNReal.ofReal_le_ofReal
    calc ((Real.exp X - 1 - X) / ξ) ^ r ≤ (|X| ^ 2 * Real.exp |X| / ξ) ^ r := Real.rpow_le_rpow hnn hle hr0.le
      _ ≤ _ := sq_exp_div_rpow_le (abs_nonneg X) hξ hc hr0 hrc
  have hint : ∫⁻ g, ‖((rho D g).1 (0, e₁ d) - 1 - Real.log ((rho D g).1 (0, e₁ d))) / ξ‖ₑ ^ r ∂(normLGFLaw d) ≤
      ENNReal.ofReal (M ^ r) * 2 := by
    calc _ ≤ ∫⁻ g, ENNReal.ofReal (M ^ r) *
            ENNReal.ofReal (Real.exp (c * |Real.log ((rho D g).1 (0, e₁ d))| / ξ)) ∂(normLGFLaw d) :=
          lintegral_mono hpt
      _ = ENNReal.ofReal (M ^ r) *
            ∫⁻ g, ENNReal.ofReal (Real.exp (c * |Real.log ((rho D g).1 (0, e₁ d))| / ξ)) ∂(normLGFLaw d) :=
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _ ≤ _ := by gcongr
  have hr1 : (0 : ℝ) ≤ 1 / r := by positivity
  calc (∫⁻ g, ‖((rho D g).1 (0, e₁ d) - 1 - Real.log ((rho D g).1 (0, e₁ d))) / ξ‖ₑ ^ r ∂(normLGFLaw d)) ^ (1 / r)
      ≤ (ENNReal.ofReal (M ^ r) * 2) ^ (1 / r) := ENNReal.rpow_le_rpow hint hr1
    _ = ENNReal.ofReal M * 2 ^ (1 / r) := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ hr1, ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg hM0 _) hr1,
          ← Real.rpow_mul hM0, mul_one_div_cancel hr0.ne', Real.rpow_one]
    _ ≤ ENNReal.ofReal M * 2 ^ (1 : ℝ) := by
        gcongr
        · norm_num
        · rw [div_le_one hr0]; exact hr
    _ = ENNReal.ofReal (2 * M) := by
        rw [ENNReal.rpow_one, ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2), mul_comm, ENNReal.ofReal_ofNat]

/-! ## (3.7) -/

/-- **PF-31, F (3.7)** (PLAN-F §3 `prop31_unit`): for every `q ≥ 1`, uniformly over strong metrics at small `ξ`,
`(ρ(0,e₁) − 1)/ξ − H(0,e₁) ∈ L^q` with `‖·‖_{L^q} ≤ C ξ^{1/8}`; given PG-L42's two planned statements (through PF-RATE)
and PG-L43's planned `remainder_Lq`. -/
theorem prop31_unit (hd : 2 ≤ d) (hGood : EuclidGoodEventStmt d) (hMom : MaxDevMomentUniformStmt d)
    (hRem : RemainderLqStmt d) : ∀ q : ℝ, 1 ≤ q → ∃ ξ₃ C : ℝ, 0 < ξ₃ ∧ ∀ ξ ∈ Ioc (0 : ℝ) ξ₃,
    ∀ D : DistRd d → ContMetric d, IsStrongExpMetric d ξ (distExp d ξ) D →
      MemLp (fun g => ((rho D g).1 (0, e₁ d) - 1) / ξ - segPairing g 0 (e₁ d)) (ENNReal.ofReal q) (normLGFLaw d) ∧
      eLpNorm (fun g => ((rho D g).1 (0, e₁ d) - 1) / ξ - segPairing g 0 (e₁ d)) (ENNReal.ofReal q)
        (normLGFLaw d) ≤ ENNReal.ofReal (C * ξ ^ (1 / 8 : ℝ)) := by
  intro q hq
  set r : ℝ := max q 2 with hrdef
  have hr2 : 2 ≤ r := le_max_right _ _
  have hqr : q ≤ r := le_max_left _ _
  obtain ⟨ξa, CA, hξa, hA⟩ := prop31_log hd hGood hMom hRem r hr2
  obtain ⟨ξb, c, hξb, hc, hexp⟩ := G.expMoment_all hd
  set KB : ℝ := 2 * (4 * r / c) ^ 2
  have hr0 : 0 < r := by linarith
  refine ⟨min (min ξa ξb) (min (c / (2 * r)) 1), max CA 0 + KB,
    lt_min (lt_min hξa hξb) (lt_min (by positivity) one_pos), ?_⟩
  intro ξ hξ D hD
  obtain ⟨hξ0, hξ3⟩ := hξ
  have hξa' : ξ ≤ ξa := hξ3.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hξb' : ξ ≤ ξb := hξ3.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hξc : ξ ≤ c / (2 * r) := hξ3.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hξ1 : ξ ≤ 1 := hξ3.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hrc : 2 * r * ξ ≤ c := by
    rw [le_div_iff₀ (by positivity)] at hξc; linarith
  have : IsProbabilityMeasure (normLGFLaw d) := (normLGFLaw_spec_holds d hd).1
  have hDm : Measurable D := hD.measurable
  have hXm : Measurable fun g => Real.log ((rho D g).1 (0, e₁ d)) := measurable_log_rho_apply hDm _
  have hRm : Measurable fun g => (rho D g).1 (0, e₁ d) := p2_measurable_contMetric_apply (measurable_rho hDm) _
  have hHm : Measurable fun g : DistRd d => segPairing g 0 (e₁ d) := FaceMedian.measurable_segPairing _ _
  set A : DistRd d → ℝ := fun g => Real.log ((rho D g).1 (0, e₁ d)) / ξ - segPairing g 0 (e₁ d) with hAdef
  set B : DistRd d → ℝ := fun g => ((rho D g).1 (0, e₁ d) - 1 - Real.log ((rho D g).1 (0, e₁ d))) / ξ with hBdef
  have hAm : AEStronglyMeasurable A (normLGFLaw d) := ((hXm.div_const ξ).sub hHm).aestronglyMeasurable
  have hBm : AEStronglyMeasurable B (normLGFLaw d) :=
    (((hRm.sub_const 1).sub hXm).div_const ξ).aestronglyMeasurable
  have hfun : (fun g => ((rho D g).1 (0, e₁ d) - 1) / ξ - segPairing g 0 (e₁ d)) = A + B := by
    funext g; simp only [hAdef, hBdef, Pi.add_apply]; field_simp; ring
  have hAle := hA ξ ⟨hξ0, hξa'⟩ D hD
  have hBle := eLpNorm_exp_remainder_le hd hξ0 hc (by linarith) hrc (hexp ξ ⟨hξ0, hξb'⟩ D hD)
  have h18 : ξ ≤ ξ ^ (1 / 8 : ℝ) := by
    conv_lhs => rw [← Real.rpow_one ξ]
    exact rpow_le_rpow_of_le_one hξ0 hξ1 (by norm_num)
  have hbound : eLpNorm (A + B) (ENNReal.ofReal q) (normLGFLaw d) ≤
      ENNReal.ofReal ((max CA 0 + KB) * ξ ^ (1 / 8 : ℝ)) := by
    have hr1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal r := by
      rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (by linarith)
    calc eLpNorm (A + B) (ENNReal.ofReal q) (normLGFLaw d)
        ≤ eLpNorm (A + B) (ENNReal.ofReal r) (normLGFLaw d) :=
          eLpNorm_le_eLpNorm_of_exponent_le (ENNReal.ofReal_le_ofReal hqr) (hAm.add hBm)
      _ ≤ eLpNorm A (ENNReal.ofReal r) (normLGFLaw d) + eLpNorm B (ENNReal.ofReal r) (normLGFLaw d) :=
          eLpNorm_add_le hAm hBm hr1
      _ ≤ ENNReal.ofReal (max CA 0 * ξ ^ (1 / 8 : ℝ)) + ENNReal.ofReal (KB * ξ ^ (1 / 8 : ℝ)) := by
          gcongr
          · exact hAle.trans (ENNReal.ofReal_le_ofReal
              (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)))
          · refine hBle.trans (ENNReal.ofReal_le_ofReal ?_)
            calc 2 * ((4 * r / c) ^ 2 * ξ) = KB * ξ := by ring
              _ ≤ KB * ξ ^ (1 / 8 : ℝ) := mul_le_mul_of_nonneg_left h18 (by positivity)
      _ = ENNReal.ofReal ((max CA 0 + KB) * ξ ^ (1 / 8 : ℝ)) := by
          rw [← ENNReal.ofReal_add (mul_nonneg (le_max_right _ _) (by positivity)) (by positivity)]
          congr 1; ring
  rw [hfun]
  exact ⟨⟨hAm.add hBm, hbound.trans_lt ENNReal.ofReal_lt_top⟩, hbound⟩

end SmallParameterAllDim.F
