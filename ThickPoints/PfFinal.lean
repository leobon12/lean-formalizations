import ThickPoints.PfFromP2a
import ThickPoints.PbMain

/-! # Step P5 (Proposition 7.2), without hypotheses -/

set_option autoImplicit false
noncomputable section
open PositiveQMetric
open scoped unitInterval

namespace ThickPoints.Pf
open ThickPoints.RT4

/-- **Step P5, Proposition 7.2.** -/
theorem main_P5 : RT4.StP5 := main_P5_of_P2a Pb.main_P2a

/-- Proposition 7.2, uniform form, without hypotheses on other steps. -/
theorem main_P5_uniform {d : ℕ} (H : ℕ → Space d → ℝ) (a : ℝ) (hH : GoodBands H a) (R : ℝ) :
    ∃ (e : ℕ → ℝ) (K : ℝ) (q : ℕ), RT4.Small e ∧ (∀ n, 0 ≤ e n) ∧ 0 ≤ K ∧ ∀ P : Curve d, (∀ t, ‖P t‖ ≤ R) → ∀ δ > 0,
      ∃ Q : Curve d, Q 0 = P 0 ∧ Q 1 = P 1 ∧ (∀ t, ‖Q t - P t‖ < δ) ∧ CriticalWith H a e K q Q :=
  critical_uniform Pa.main_P1 Pb.main_P2b Pb.main_P2c (P4b_of Pb.main_P2a) H a hH R

end ThickPoints.Pf
