import CriticalCase.CD.Radial.Lemma71
import CriticalCase.CD.Radial.LinearPlug

/-!
# R3d (Lemma 7.1), unconditional (PLUG-15)

Every conditional `_of` theorem of `CriticalCase/CD/Radial/Lemma71.lean` (P-CD-R3d), with R2d's landed headline
`CriticalCase.CD.Radial.map_uShift_critLaw` (`CriticalCase/CD/Radial/StationaryPlug.lean`) supplied for the binder
`hR2d` and R3c's headline `CriticalCase.CD.Radial.exists_critN_sup_lt_eq` (`CriticalCase/CD/Radial/LinearPlug.lean`,
unconditional) for the binder `hR3c` (plug-in terms of `planning/reports/P-CD-R3d.md`). Each theorem is named as its
`_of` original minus `_of`, with the same statement minus `hR2d`, `hR3c`.

The R3d headline `exists_isQL_barrierEnvLaw_le` is the card's statement verbatim (PACKETS-CD.md, card R3d). The card
text has no `[NeZero d]`; the ProbeR context adds one, and the form here without it is stronger and implies that one.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory Filter Topology Set ProbabilityTheory
open scoped ENNReal NNReal

namespace CriticalCase.CD.Radial

open ConformalDimension ConformalDimension.Radial HigherDimLQGMetric

section Main

variable {d : ℕ} {ξ : ℝ} {μG : Measure (DistRd d)}

/-- **R3d headline** (PACKETS-CD.md, card R3d, verbatim), unconditional (CD Lemma 7.1, l. 1062–1140; CD-R Theorems
R3.6–R3.7): the barrier law `Q_L` exists, and (7.3) holds with some finite constant (contract GCR-C5; the delivered
constant is `C = κ⁻¹ T`, `κ` from R3c). Closes no graph node. -/
theorem exists_isQL_barrierEnvLaw_le (hξ : 0 < ξ) [IsProbabilityMeasure μG] (hG : IsDilationInvariant μG)
    {L : ℝ} (hL : 0 < L) :
    ∃ Q : Measure C(ℝ≥0, ℝ), CriticalCase.Prob.IsQL L Q ∧ ∀ T : ℝ, 0 < T → ∃ C : ℝ,
      ∀ Φ : envSpace d → ℝ≥0∞, Measurable Φ →
        ENNReal.ofReal L * ∫⁻ ω, (Iic T).indicator (1 : ℝ → ℝ≥0∞) (jInt ξ ω 0) * Φ ω ∂(barrierEnvLaw d Q μG) ≤
          ENNReal.ofReal C * ∫⁻ ω, Φ ω ∂(critLaw d ξ μG) :=
  exists_isQL_barrierEnvLaw_le_of (@fun _ _ _ _ hξ' _ hG' u => map_uShift_critLaw hξ' hG' u)
    (fun hξ' => exists_critN_sup_lt_eq hξ') hξ hG hL

/-- **Node `cd.lem.7.1#construction-of-N`** (contract `cd.lem.7.1#construction-of-N@crit-1`; CD l. 1066–1071 and proof
l. 1081–1084), unconditional: a σ-finite `N` with `N|_{M<L} = L Q_L` for every `L > 0`, `J < ∞` `Q_L`-a.s., and the
consistency `L' Q_{L'}|_{M<L} = L Q_L` for `0 < L ≤ L'`. -/
theorem exists_critN_restrict_eq (hξ : 0 < ξ) :
    ∃ N : Measure C(ℝ≥0, ℝ), SigmaFinite N ∧
      (∀ L : ℝ, 0 < L → ∃ Q : Measure C(ℝ≥0, ℝ), CriticalCase.Prob.IsQL L Q ∧
        N.restrict {X | ∃ m < L, ∀ s, X s ≤ m} = ENNReal.ofReal L • Q ∧
        ∀ᵐ X ∂Q, IntegrableOn (fun s : ℝ => Real.exp (ξ * X s.toNNReal)) (Ioi 0)) ∧
      (∀ L L' : ℝ, 0 < L → L ≤ L' → ∀ Q Q' : Measure C(ℝ≥0, ℝ), CriticalCase.Prob.IsQL L Q →
        CriticalCase.Prob.IsQL L' Q' →
        (ENNReal.ofReal L' • Q').restrict {X | ∃ m < L, ∀ s, X s ≤ m} = ENNReal.ofReal L • Q) :=
  exists_critN_restrict_eq_of (@fun _ _ _ _ hξ' _ hG' u => map_uShift_critLaw hξ' hG' u)
    (fun hξ' => exists_critN_sup_lt_eq hξ') hξ

open Classical in
/-- **Node `cd.lem.7.1`** (contract `cd.lem.7.1@crit-1` under GCR-C5; CD Lemma 7.1, l. 1066–1080, proof l. 1081–1139),
unconditional, with an unknown constant `c > 0` in place of the paper's `ξ/2` (GCR-C5): `N = c J · P_*^-` σ-finite,
`N|_{M<L} = L Q_L`, the `J`-marginal `N(f(J)) = c ∫ f(1/q) q⁻¹ dExp(2/ξ²)(q)`, `N(J⁻¹) = c`, `P_*^-` is the inward
radial law, `dQ_L/dP_*^- = c J 1{M<L}/L` and (7.3) `L E_{Q_L}[1{J₀ ≤ T} Φ] ≤ c T E_* Φ` on the whole environment. -/
theorem lemma71_crit (hξ : 0 < ξ) [IsProbabilityMeasure μG] :
    ∃ c : ℝ, 0 < c ∧ ∃ N : Measure C(ℝ≥0, ℝ), SigmaFinite N ∧
      N = (critPastLaw ξ).withDensity
        (fun X => ENNReal.ofReal (c * ∫ s in Ioi (0 : ℝ), Real.exp (ξ * X s.toNNReal))) ∧
      (∀ L : ℝ, 0 < L → ∃ Q : Measure C(ℝ≥0, ℝ), CriticalCase.Prob.IsQL L Q ∧
        N.restrict {X | ∃ m < L, ∀ s, X s ≤ m} = ENNReal.ofReal L • Q) ∧
      (∀ f : ℝ → ℝ≥0∞, Measurable f →
        ∫⁻ X, f (∫ s in Ioi (0 : ℝ), Real.exp (ξ * X s.toNNReal)) ∂N =
          ENNReal.ofReal c * ∫⁻ q, ENNReal.ofReal q⁻¹ * f q⁻¹ ∂(expMeasure (2 / ξ ^ 2))) ∧
      ∫⁻ X, ENNReal.ofReal ((∫ s in Ioi (0 : ℝ), Real.exp (ξ * X s.toNNReal))⁻¹) ∂N = ENNReal.ofReal c ∧
      (critLaw d ξ μG).map (fun ω => pastHalf ω.1) = critPastLaw ξ ∧
      (∀ L : ℝ, 0 < L → ∀ Q : Measure C(ℝ≥0, ℝ), CriticalCase.Prob.IsQL L Q →
        Q = (critPastLaw ξ).withDensity (fun X =>
          ENNReal.ofReal (c * (∫ s in Ioi (0 : ℝ), Real.exp (ξ * X s.toNNReal)) / L) *
            {X : C(ℝ≥0, ℝ) | ∃ m < L, ∀ s, X s ≤ m}.indicator (1 : C(ℝ≥0, ℝ) → ℝ≥0∞) X) ∧
        ∀ T : ℝ, 0 < T → ∀ Φ : envSpace d → ℝ≥0∞, Measurable Φ →
          ENNReal.ofReal L * ∫⁻ ω, (Iic T).indicator (1 : ℝ → ℝ≥0∞) (jInt ξ ω 0) * Φ ω ∂(barrierEnvLaw d Q μG) ≤
            ENNReal.ofReal (c * T) * ∫⁻ ω, Φ ω ∂(critLaw d ξ μG)) :=
  lemma71_crit_of (@fun _ _ _ _ hξ' _ hG' u => map_uShift_critLaw hξ' hG' u)
    (fun hξ' => exists_critN_sup_lt_eq hξ') hξ

end Main

end CriticalCase.CD.Radial
