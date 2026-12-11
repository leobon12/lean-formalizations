import PositiveQMetric.S11.B_Inputs

/-!
# Literal finite-menu and two-arm events

SV-11.1, Proposition 11.2 and §12 introductory consequences (12.2),
paper pp. 39–40, text lines 2125–2186. These are the displayed all-arm
pathwise events in the source, with the actual metric and actual path length.
The arbitrarily small excess allows the stated inequalities to be intrinsic
infimum bounds without assuming that a minimizer is attained.
-/
set_option autoImplicit false
noncomputable section
open Set
open scoped ENNReal NNReal
namespace PositiveQMetric

/-- Every crossing arm attaches to the deterministic rational menu by an
actual path confined to the specified compact working set. -/
def S11PrelimitAttachmentEvent {d : ℕ} (D : ExtMetric (Space d))
    (inner outer : RationalCube d) (K : Set (Space d))
    (F : Finset (Fin d → ℚ)) (C0 : ℝ≥0) : Prop :=
  ∀ (P : ℝ → Space d) (a b : ℝ),
    S11.B_IsArm D inner outer P a b → ∀ ε : ℝ, 0 < ε →
      ∃ t ∈ Icc a b, ∃ q ∈ F,
        ∃ γ : Path (D.pt (P t)) (D.pt (HigherDimLFPP.ratPt q)),
          (∀ u, D.val (γ u) ∈ K) ∧
          LQGMetric.MetricGeometry.pathLength γ ≤
            (C0 : ℝ≥0∞) * D.len P a b + ENNReal.ofReal ε

/-- Every pair of crossing arms has an actual connector in the same compact
working set. The single event quantifies over all arms before they are chosen. -/
def S11PrelimitConnectorEvent {d : ℕ} (D : ExtMetric (Space d))
    (inner outer : RationalCube d) (K : Set (Space d)) (C0 : ℝ≥0) : Prop :=
  ∀ (P R : ℝ → Space d) (a b c e : ℝ),
    S11.B_IsArm D inner outer P a b → S11.B_IsArm D inner outer R c e →
      ∀ ε : ℝ, 0 < ε → ∃ s ∈ Icc a b, ∃ t ∈ Icc c e,
        ∃ γ : Path (D.pt (P s)) (D.pt (R t)),
          (∀ u, D.val (γ u) ∈ K) ∧
          LQGMetric.MetricGeometry.pathLength γ ≤
            (C0 : ℝ≥0∞) * (D.len P a b + D.len R c e) + ENNReal.ofReal ε

end PositiveQMetric
