import SmallParameterAllDim.G.Unif.InputTwo
import SmallParameterAllDim.G.Unif.InputHigh
import SmallParameterAllDim.G.Unif.Concentration

/-!
# G §3's uniform estimates for every `d ≥ 2` (packet PG-U of `planning/PLAN-G.md`)

G = `source/transverse-geodesics-every-dimension-2026-10-26.pdf`, §3. This file is the dimension dispatch of G §3 (PLAN-G
route R3, dispatch point 2): the unit-scale input `UnitScaleInput` holds in every `d ≥ 2` (`d = 2`: PG-IN2
`unitScaleInput_two`; `d ≥ 3`: PG-IN3 `unitScaleInput_high`), and the conditional results of PG-SC, PG-MJ, PG-CC
(`*_of_input`) become unconditional.

To let consumers use one Hölder exponent across all corollaries, the input's parameters are fixed once by choice:
`unifXi d`, `unifBeta d` with `unitScaleInput_unif (hd : 2 ≤ d) : UnitScaleInput d (unifXi d) (unifBeta d)`. The
corollaries that mention the exponent (`uniform_scale_moments_all`, the Hölder-growth part of G (3.4)) are stated at
`unifBeta d`; `0 < unifBeta d < 1` are `unifBeta_pos`, `unifBeta_lt_one`.

Every §4–§10 packet (and F's packets) imports only this file for G §3.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory Filter Topology Set
open scoped ENNReal

namespace SmallParameterAllDim.G

open HigherDimLQGMetric HigherDimLQGContinuity
open HigherDimLFPP (Rd e₁)

variable {d : ℕ}

/-! ## The dispatch -/

/-- **PG-U, dispatch**: the unit-scale input of G §3 holds in every dimension `d ≥ 2` (`d = 2`: `unitScaleInput_two`,
from route R2's `fatou_two`/`invCross_two`; `d ≥ 3`: `unitScaleInput_high`, from HigherDimLQGContinuity). -/
theorem unitScaleInput_all (hd : 2 ≤ d) : ∃ ξ₁ β : ℝ, UnitScaleInput d ξ₁ β := by
  rcases Nat.lt_or_ge d 3 with h | h
  · obtain rfl : d = 2 := by omega
    exact unitScaleInput_two
  · exact unitScaleInput_high h

/-- Auxiliary: a parameter pair that is a unit-scale input whenever `2 ≤ d` (vacuous otherwise). -/
theorem exists_unifParam (d : ℕ) : ∃ q : ℝ × ℝ, 2 ≤ d → UnitScaleInput d q.1 q.2 := by
  by_cases hd : 2 ≤ d
  · obtain ⟨ξ₁, β, h⟩ := unitScaleInput_all hd
    exact ⟨(ξ₁, β), fun _ => h⟩
  · exact ⟨(0, 0), fun h => absurd h hd⟩

/-- The fixed unit-scale parameters `(ξ₁, β)` of dimension `d` (chosen once, so that every corollary uses the same
Hölder exponent). -/
def unifParam (d : ℕ) : ℝ × ℝ := (exists_unifParam d).choose

/-- The fixed window `ξ₁` of the unit-scale input in dimension `d`. -/
def unifXi (d : ℕ) : ℝ := (unifParam d).1

/-- The fixed Hölder exponent `β` of the unit-scale input in dimension `d`. -/
def unifBeta (d : ℕ) : ℝ := (unifParam d).2

/-- The unit-scale input at the fixed parameters `(unifXi d, unifBeta d)`, every `d ≥ 2`. -/
theorem unitScaleInput_unif (hd : 2 ≤ d) : UnitScaleInput d (unifXi d) (unifBeta d) :=
  (exists_unifParam d).choose_spec hd

theorem unifXi_pos (hd : 2 ≤ d) : 0 < unifXi d := (unitScaleInput_unif hd).pos

theorem unifBeta_pos (hd : 2 ≤ d) : 0 < unifBeta d := (unitScaleInput_unif hd).beta_pos

theorem unifBeta_lt_one (hd : 2 ≤ d) : unifBeta d < 1 := (unitScaleInput_unif hd).beta_lt

/-! ## The input's own clauses, unconditionally -/

/-- G (3.1)/(iv): on one window `(0, ξ₁]` every `ξ` is subcritical and `log D(0, e₁)` is integrable under the normalized
field law, for every strong `D`, every `d ≥ 2`. -/
theorem logInt_all (hd : 2 ≤ d) :
    ∃ ξ₁ : ℝ, 0 < ξ₁ ∧ ∀ ξ ∈ Ioc (0 : ℝ) ξ₁, ξ ∈ subcritSet d ∧
      ∀ D : DistRd d → ContMetric d, IsStrongExpMetric d ξ (distExp d ξ) D →
        Integrable (fun g => Real.log ((D g).1 (0, e₁ d))) (normLGFLaw d) :=
  ⟨unifXi d, unifXi_pos hd, fun ξ hξ =>
    ⟨(unitScaleInput_unif hd).sub ξ hξ, (unitScaleInput_unif hd).logInt ξ hξ⟩⟩

/-! ## G Lemma 3.1 / Proposition 3.2 (PG-SC) -/

/-- **G (3.4)–(3.5), every `d ≥ 2`**: uniform moments of every order of the Hölder growth `A` (exponent `unifBeta d`)
and of the inverse crossing decay `I⁻¹` of `ρ = rho D`, on order-dependent windows. -/
theorem uniform_scale_moments_all (hd : 2 ≤ d) :
    ∀ p : ℝ, 1 ≤ p → ∃ ξp C : ℝ, 0 < ξp ∧ ∀ ξ ∈ Ioc (0 : ℝ) ξp,
      ∀ D : DistRd d → ContMetric d, IsStrongExpMetric d ξ (distExp d ξ) D →
        ∫⁻ g, holderGrowth (unifBeta d) (rho D g) ^ p ∂(normLGFLaw d) ≤ ENNReal.ofReal C ∧
        ∫⁻ g, (crossDecay (rho D g))⁻¹ ^ p ∂(normLGFLaw d) ≤ ENNReal.ofReal C :=
  uniform_scale_moments_of_input hd (unitScaleInput_unif hd)

/-- **G Lemma 3.1, `J(K, δ)⁻¹`, every `d ≥ 2`**: uniform moments of every order of the inverse separation infimum
on `B̄_R` at distance `δ`. -/
theorem uniform_sepInf_moments_all (hd : 2 ≤ d) :
    ∀ R δ p : ℝ, 0 < R → 0 < δ → 1 ≤ p → ∃ ξp C : ℝ, 0 < ξp ∧ ∀ ξ ∈ Ioc (0 : ℝ) ξp,
      ∀ D : DistRd d → ContMetric d, IsStrongExpMetric d ξ (distExp d ξ) D →
        ∫⁻ g, (sepInfRd (rho D g) (Metric.closedBall 0 R) δ)⁻¹ ^ p ∂(normLGFLaw d) ≤ ENNReal.ofReal C :=
  uniform_sepInf_moments_of_input hd (unitScaleInput_unif hd)

/-! ## G (3.11)–(3.15), (3.19) (PG-MJ) -/

/-- **G (3.13)–(3.15), (3.19), every `d ≥ 2`**: the geodesic majorant `U` with `E e^U ≤ M` on one window, the
confinement radius `S` and the path-measure bound `ν(B̄_r(z)) ≤ B r^σ` for every constant-speed geodesic `0 → e₁` of
`rho D g`. -/
theorem geodMajorant_all (hd : 2 ≤ d) :
    ∃ ξ₂ σ M : ℝ, 0 < ξ₂ ∧ 0 < σ ∧ σ < 1 ∧ 0 ≤ M ∧
    ∀ ξ ∈ Ioc (0 : ℝ) ξ₂, ∀ D : DistRd d → ContMetric d, IsStrongExpMetric d ξ (distExp d ξ) D →
      ∃ U S : DistRd d → ℝ, Measurable U ∧ Measurable S ∧ (∀ g, 1 ≤ U g) ∧ (∀ g, 1 ≤ S g) ∧
        ∫⁻ g, ENNReal.ofReal (Real.exp (U g)) ∂(normLGFLaw d) ≤ ENNReal.ofReal M ∧
        ∀ᵐ g ∂(normLGFLaw d), ∃ B : ℝ, 1 ≤ B ∧ U g = 1 + (Real.log B + 1) / σ + Real.log (2 + S g) ∧
          ∀ η : C(unitInterval, Rd d), IsConstSpeedGeod (rho D g) 0 (e₁ d) η →
            range η ⊆ Metric.closedBall (0 : Rd d) (S g) ∧
            ∀ z : Rd d, ∀ r : ℝ, 0 < r → r ≤ 1 / 2 → (pathMeasure η (Metric.closedBall z r)).toReal ≤ B * r ^ σ :=
  geodMajorant_of_input hd (unitScaleInput_unif hd)

/-- **G (3.13) with all moments, every `d ≥ 2`**: the confinement radius of the constant-speed geodesics `0 → e₁` of
`rho D g` has uniform moments of every order, on order-dependent windows. -/
theorem confine_moments_all (hd : 2 ≤ d) :
    ∀ p : ℝ, 1 ≤ p → ∃ ξp C : ℝ, 0 < ξp ∧ ∀ ξ ∈ Ioc (0 : ℝ) ξp, ∀ D : DistRd d → ContMetric d,
      IsStrongExpMetric d ξ (distExp d ξ) D →
        ∫⁻ g, (⨆ (η : C(unitInterval, Rd d)) (_ : IsConstSpeedGeod (rho D g) 0 (e₁ d) η) (t : unitInterval),
          ENNReal.ofReal ‖η t‖) ^ p ∂(normLGFLaw d) ≤ ENNReal.ofReal C :=
  confine_moments_of_input hd (unitScaleInput_unif hd)

/-! ## G (3.20)–(3.21) (PG-CC) -/

/-- **G (3.20), `ConcentrationStmt d`, every `d ≥ 2`**: one window `(0, ξ₂]` and one constant `C` with
`‖log ρ^D(0, e₁)‖_p ≤ C p ξ` for every `p ≥ 2` and every strong `D`. -/
theorem concentration_all (hd : 2 ≤ d) : ConcentrationStmt d :=
  concentration_of_input hd (unitScaleInput_unif hd)

/-- **G (3.20) for every `p ≥ 1`, every `d ≥ 2`** (one window, one constant). -/
theorem concentration_logRho_all (hd : 2 ≤ d) :
    ∃ ξ₂ C₃ : ℝ, 0 < ξ₂ ∧ 0 ≤ C₃ ∧ ∀ ξ ∈ Ioc (0 : ℝ) ξ₂, ∀ D : DistRd d → ContMetric d,
      IsStrongExpMetric d ξ (distExp d ξ) D → ∀ p : ℝ, 1 ≤ p →
        eLpNorm (fun g => Real.log ((rho D g).1 (0, e₁ d))) (ENNReal.ofReal p) (normLGFLaw d) ≤
          ENNReal.ofReal (C₃ * p * ξ) :=
  concentration_logRho_of_input hd (unitScaleInput_unif hd)

/-- **G (3.21), every `d ≥ 2`**: `E exp(c |log ρ^D(0, e₁)| / ξ) ≤ 2` on one window, for every strong `D`. -/
theorem expMoment_all (hd : 2 ≤ d) :
    ∃ ξ₂ c : ℝ, 0 < ξ₂ ∧ 0 < c ∧ ∀ ξ ∈ Ioc (0 : ℝ) ξ₂, ∀ D : DistRd d → ContMetric d,
      IsStrongExpMetric d ξ (distExp d ξ) D →
        ∫⁻ g, ENNReal.ofReal (Real.exp (c * |Real.log ((rho D g).1 (0, e₁ d))| / ξ)) ∂(normLGFLaw d) ≤ 2 :=
  expMoment_of_input hd (unitScaleInput_unif hd)

end SmallParameterAllDim.G
