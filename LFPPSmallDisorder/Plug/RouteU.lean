import LFPPSmallDisorder.RouteU.Finite
import LFPPSmallDisorder.Upper.Trial
import LFPPSmallDisorder.Upper.ZeroMode
import LFPPSmallDisorder.Upper.Prop21
import LFPPSmallDisorder.Upper.Evaluation

/-!
# Plug-ins of Route U (orchestrator; rulings LS19–LS21)

The early-start forms of U8, U9 (2.13), U10 and U11 with their landed inputs plugged in, giving the probe headlines verbatim and
unconditionally:
* `P_U8_periodic_parisi_upper` = `P_U8_periodic_parisi_upper_of P_U7_routeU_finite`;
* `P_U9_periodic_ground_state` = `P_U9_periodic_ground_state_of P_U8_periodic_parisi_upper`;
* `P_U10_prop21` = `P_U10_prop21_of P_U9_periodic_ground_state P_U9_ET_le`;
* `P_U11_meanMaxAction_heat_le` = `P_U11_meanMaxAction_heat_le_of P_U10_prop21`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory Filter Topology Set

namespace LFPPSmallDisorder

open HigherDimLFPP (Rd)
open LQGDimension (gaussianExpectedMax)

/-- **U8 (probe headline): the periodic Parisi upper bound, SD (2.9).** -/
theorem P_U8_periodic_parisi_upper (m M : ℕ) (hm : 1 ≤ m) (hM : 3 ≤ M) (B : ℝ → ℝ) (hB : IsCompactMixture B)
    {h a μ : ℝ} (hh : 0 < h) (ha : 0 < a) (hμ : 0 < μ) (H : ℝ → ℝ) (hH : IsTrialH H) (S : ℝ)
    (hS : ∀ q : ℝ, 0 ≤ q → -μ * q / 2 + (2 * h)⁻¹ * ∫ z in (0 : ℝ)..q, Kres M (a / h) (H z) ≤ S)
    (hI : IntegrableOn (fun z => H z * iteratedDeriv 2 B (2 * z)) (Set.Ioi 0))
    (F : Finset (Fin M → Rd m)) :
    gaussianExpectedMax F (perCov m M h B) (perDrift m M h a μ)
      ≤ m * M * h * (2 * (∫ z in Set.Ioi (0 : ℝ), H z * iteratedDeriv 2 B (2 * z)) + S) :=
  P_U8_periodic_parisi_upper_of P_U7_routeU_finite m M hm hM B hB hh ha hμ H hH S hS hI F

/-- **U9 (probe headline): the periodic ground state, SD (2.13).** -/
theorem P_U9_periodic_ground_state (m M : ℕ) (hm : 1 ≤ m) (hM : 3 ≤ M) (B : ℝ → ℝ) (hB : IsCompactMixture B)
    {h a μ η : ℝ} (hh : 0 < h) (ha : 0 < a) (hμ : 0 < μ) (hη : 0 < η) (H : ℝ → ℝ) (hH : IsTrialH H) (E : ℝ)
    (hE : ∀ q : ℝ, 0 ≤ q → -μ * q / 2 + (1 + η⁻¹) / (2 * (M * h)) * ∫ z in (0 : ℝ)..q, (H z)⁻¹ ≤ E)
    (hI1 : IntegrableOn (fun z => ((H z)⁻¹) ^ 2) (Set.Ioi 0))
    (hI2 : IntegrableOn (fun z => H z * iteratedDeriv 2 B (2 * z)) (Set.Ioi 0))
    (F : Finset (Fin M → Rd m)) :
    gaussianExpectedMax F (perCov m M h B) (perDrift m M h a μ)
      ≤ m * (M * h) * ((1 + η) / (8 * a) * (∫ z in Set.Ioi (0 : ℝ), ((H z)⁻¹) ^ 2)
          + 2 * (∫ z in Set.Ioi (0 : ℝ), H z * iteratedDeriv 2 B (2 * z)) + E) :=
  P_U9_periodic_ground_state_of P_U8_periodic_parisi_upper m M hm hM B hB hh ha hμ hη H hH E hE hI1 hI2 F

/-- **U10 (probe headline): SD Proposition 2.1 for `m` transverse coordinates.** -/
theorem P_U10_prop21 (m : ℕ) (hm : 1 ≤ m) (B : ℝ → ℝ) (hB : IsCompactMixture B) {a : ℝ} (ha : 0 < a)
    (H : ℝ → ℝ) (hH : IsTrialH H)
    (hI1 : IntegrableOn (fun z => ((H z)⁻¹) ^ 2) (Set.Ioi 0))
    (hI2 : IntegrableOn (fun z => H z * iteratedDeriv 2 B (m * (2 * z))) (Set.Ioi 0)) :
    meanMaxAction m a (fun x => B (‖x‖ ^ 2))
      ≤ ((m * ((8 * a)⁻¹ * (∫ z in Set.Ioi (0 : ℝ), ((H z)⁻¹) ^ 2)
          + 2 * (∫ z in Set.Ioi (0 : ℝ), H z * (m * iteratedDeriv 2 B (m * (2 * z))))) : ℝ) : EReal) :=
  P_U10_prop21_of P_U9_periodic_ground_state P_U9_ET_le m hm B hB ha H hH hI1 hI2

/-- **U11 (probe headline): the evaluation for the LFPP covariance, SD (2.17)–(2.20), with the factor `m^{2/3}`.** -/
theorem P_U11_meanMaxAction_heat_le (m : ℕ) (hm : 1 ≤ m) :
    ∃ c : ℝ, ∀ ε ∈ Ioo (0 : ℝ) 1,
      meanMaxAction m 1 (heatLineCov m ε) ≤ ((((m : ℝ) ^ (2 / 3 : ℝ) * Cinf) * Real.log ε⁻¹ + c : ℝ) : EReal) :=
  P_U11_meanMaxAction_heat_le_of P_U10_prop21 m hm

end LFPPSmallDisorder
