import CriticalCase.CD.Radial.Markov
import CriticalCase.Prob.ReversiblePlug

/-!
# R2c, unconditional (PLUG-7)

Every conditional theorem of `CriticalCase/CD/Radial/Markov.lean` (P-CD-R2c) with the landed headlines of its
predecessors supplied: R1's `CriticalCase.CD.Radial.ae_critGood_critLaw` (`CriticalCase/CD/Radial/CritLaw.lean`) for the
binder `hR1`, and R2b's `CriticalCase.Prob.fwdY_reversible` (`CriticalCase/Prob/ReversiblePlug.lean`) for the binder
`hR2b`. Plug-in terms from `planning/reports/P-CD-R2c.md`. R2c closes no graph node (route packet).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory Filter Topology Set ProbabilityTheory
open scoped ENNReal NNReal

namespace CriticalCase.Prob

open ConformalDimension.Radial LBMHigherDim.DMS

/-- R2.7 (detailed balance, joint-law form): the law of `(Y₀, Y_g)` under `Exp(2) ⊗ W` is swap-invariant. -/
theorem jointLaw_map_swap {ξ g : ℝ} (hξ : 0 < ξ) (hg : 0 ≤ g) : (jointLaw ξ g).map Prod.swap = jointLaw ξ g :=
  jointLaw_map_swap_of fwdY_reversible hξ hg

/-- R2.7 (detailed balance, kernel form): `∫ a · K_g b dπ₀ = ∫ b · K_g a dπ₀`. -/
theorem lintegral_mul_kOp_comm {ξ g : ℝ} (hξ : 0 < ξ) (hg : 0 ≤ g) {a b : ℝ → ℝ≥0∞} (ha : Measurable a)
    (hb : Measurable b) :
    ∫⁻ y, a y * kOp ξ g b y ∂(expMeasure 2) = ∫⁻ y, b y * kOp ξ g a y ∂(expMeasure 2) :=
  lintegral_mul_kOp_comm_of fwdY_reversible hξ hg ha hb

/-- R2.9: moving every factor of a backward chain to the forward side. -/
theorem lintegral_chain_moveAll {ξ : ℝ} (hξ : 0 < ξ) :
    ∀ (N P : List (ℝ × (ℝ → ℝ≥0∞))) (h : ℝ → ℝ≥0∞), Measurable h → (∀ p ∈ N, Measurable p.2 ∧ 0 ≤ p.1) →
      (∀ p ∈ P, Measurable p.2) →
      ∫⁻ y, h y * chainE ξ N y * chainE ξ P y ∂(expMeasure 2) =
        ∫⁻ y, (moveAll h N P).1 y * chainE ξ (moveAll h N P).2 y ∂(expMeasure 2) :=
  lintegral_chain_moveAll_of fwdY_reversible hξ

/-- R2.10: finite-dimensional products of the two-sided process `yTwo` as a forward chain. -/
theorem lintegral_qProd_yTwo {ξ : ℝ} (hξ : 0 < ξ) (Q : List (ℝ × (ℝ → ℝ≥0∞))) (hm : ∀ p ∈ Q, Measurable p.2)
    (hQ : Q.Pairwise (fun p q => p.1 < q.1)) (h0 : ∃ p ∈ Q, p.1 = 0) :
    ∫⁻ y, ∫⁻ B₁, ∫⁻ B₂, qProd (yTwo ξ y B₁ B₂) Q ∂BouRabeeGwynne.realWienerLaw ∂BouRabeeGwynne.realWienerLaw
        ∂(expMeasure 2) =
      ∫⁻ y, (headTail Q).1 y * chainE ξ (headTail Q).2 y ∂(expMeasure 2) :=
  lintegral_qProd_yTwo_of fwdY_reversible hξ Q hm hQ h0

/-- R2.10, `Finset` form, shifted by `c` with `−c ∈ S`. -/
theorem lintegral_prod_yTwo {ξ : ℝ} (hξ : 0 < ξ) (S : Finset ℝ) (g : ℝ → ℝ → ℝ≥0∞) (hg : ∀ j, Measurable (g j))
    {c : ℝ} (hc : -c ∈ S) :
    ∫⁻ y, ∫⁻ B₁, ∫⁻ B₂, ∏ j ∈ S, g j (yTwo ξ y B₁ B₂ (c + j)) ∂BouRabeeGwynne.realWienerLaw
        ∂BouRabeeGwynne.realWienerLaw ∂(expMeasure 2) =
      ∫⁻ y, (headTail (S.sort.map fun j => (j, g j))).1 y *
        chainE ξ (headTail (S.sort.map fun j => (j, g j))).2 y ∂(expMeasure 2) :=
  lintegral_prod_yTwo_of fwdY_reversible hξ S g hg hc

end CriticalCase.Prob

namespace CriticalCase.CD.Radial

open ConformalDimension ConformalDimension.Radial HigherDimLQGMetric CriticalCase.Prob

variable {d : ℕ}

/-- Finite-dimensional products of `yGood` under `P_* = critLaw`, shifted by `c` with `−c ∈ S`, as a forward chain. -/
theorem Markov.lintegral_prod_yGood_critLaw {ξ : ℝ} (hξ : 0 < ξ) (μG : Measure (DistRd d))
    [IsProbabilityMeasure μG] (S : Finset ℝ) (g : ℝ → ℝ → ℝ≥0∞) (hg : ∀ j, Measurable (g j)) {c : ℝ}
    (hc : -c ∈ S) :
    ∫⁻ ω, ∏ j ∈ S, g j (Markov.yGood ξ ω (c + j)) ∂(critLaw d ξ μG) =
      ∫⁻ y, (headTail (S.sort.map fun j => (j, g j))).1 y *
        chainE ξ (headTail (S.sort.map fun j => (j, g j))).2 y ∂(expMeasure 2) :=
  Markov.lintegral_prod_yGood_critLaw_of fwdY_reversible hξ μG S g hg hc

/-- Two-sided stationarity of `Y` under `P_*`, any shift `c ∈ ℝ`. -/
theorem map_yProc_shift_critLaw_any {ξ : ℝ} {μG : Measure (DistRd d)} (hξ : 0 < ξ) [IsProbabilityMeasure μG]
    (c : ℝ) :
    (critLaw d ξ μG).map (fun ω (u : ℝ) => yProc ξ 0 ω (c + u)) =
      (critLaw d ξ μG).map (fun ω (u : ℝ) => yProc ξ 0 ω u) :=
  map_yProc_shift_critLaw_any_of (fun hξ => ae_critGood_critLaw hξ) fwdY_reversible hξ c

variable {ξ : ℝ} {μG : Measure (DistRd d)}

set_option linter.unusedVariables false in
/-- **R2c headline** (PACKETS-CD.md, card R2c, verbatim; CD-R R2.10): the law of `(Y_{c+u})_{u ∈ ℝ}` under
`P_* = critLaw` does not depend on `c ≥ 0`. (`hG`, `hc` are part of the plan statement but not needed.) -/
theorem map_yProc_shift_critLaw (hξ : 0 < ξ) [IsProbabilityMeasure μG] (hG : IsDilationInvariant μG)
    {c : ℝ} (hc : 0 ≤ c) :
    (critLaw d ξ μG).map (fun ω (u : ℝ) => yProc ξ 0 ω (c + u)) =
      (critLaw d ξ μG).map (fun ω (u : ℝ) => yProc ξ 0 ω u) :=
  map_yProc_shift_critLaw_of (fun hξ => ae_critGood_critLaw hξ) fwdY_reversible hξ hG hc

end CriticalCase.CD.Radial
