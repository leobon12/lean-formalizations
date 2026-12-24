import ChargeContinuity.S4aLow
import ChargeContinuity.S4aDet
import ChargeContinuity.SkelSTest

/-!
# `StS4a`: local metrics extend from `S` to the interval

`main : StS4a d`, the exact statement `Skel.StS4a` (the conclusion of `StS1` is the hypothesis `Incr` of the statement).

Proof. `p₀` is the maximum of the one of `Inc1` and of `ae_lsc`. By `S3` (`chaining_process`) almost surely `s ↦ Y_s^f` is uniformly continuous on `S` for all test functions `f` of a countable family; then `exists_ext`.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory TopologicalSpace Set Filter Topology
open PositiveQMetric StrongConfluence
open NonposCharge (Setup)
open ChargeContinuity.Skel
open scoped Distributions ENNReal NNReal

namespace ChargeContinuity.S4a
variable {d : ℕ} [NeZero d]

/-- the countable family of test functions, almost surely -/
theorem ae_uc {K : NoiseKernel d} {D : ℝ → Distr d → LSCMetric (Space d)} {a b p : ℝ} (h : Inc1 K D (Icc a b) p) {c : Space d} {R : ℝ} {w : Space d → ℝ} {Pl : Set (Space d)} (hw : IsTpl p c R w Pl)
    {S : Set ℝ} (hSc : S.Countable) (hS : S ⊆ Icc a b) {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} (N : Setup K P) : ∀ᵐ ω ∂P, UC (Metric.ball c R) S (Mloc D w (Metric.ball c R) (N.h ω)) := by
  refine ae_all_iff.2 fun i => ae_all_iff.2 fun ρ => ae_all_iff.2 fun β => ?_
  by_cases h1 : 0 < (ρ : ℝ) ∧ Metric.closedBall (denseSeq (Space d × Space d) i) (ρ : ℝ) ⊆ Metric.ball c R ×ˢ Metric.ball c R
  · obtain ⟨Ψ, hΨ, hT⟩ := h c R w Pl hw _ (isTest_tf (β : ℝ) h1.1 h1.2)
    exact (S3.chaining_process hΨ hSc hS ((hT N).mono hS)).mono fun ω h2 _ _ => h2
  · exact ae_of_all _ fun ω h2 h3 => (h1 ⟨h2, h3⟩).elim

/-- **`StS4a`.** -/
theorem main (hd : 2 ≤ d) : StS4a d := by
  intro K χ D hD a b ha _ hI
  obtain ⟨p₁, h1⟩ := hI.1
  obtain ⟨p₂, h2⟩ := ae_lsc hd hD (b := b) ha
  refine ⟨max p₁ p₂, fun p hp c R w Pl hw S hSc hS Ω _ P N => ?_⟩
  filter_upwards [h2 p ((le_max_right _ _).trans hp) c R w Pl hw S hSc hS N, ae_uc (h1 p ((le_max_left _ _).trans hp)) hw hSc hS N] with ω h3 h4
  exact ⟨h3, exists_ext Metric.isOpen_ball h3 h4 _⟩

/-! ### Tests of the statement -/

/-- `S = ∅`: no condition on the extension -/
example (I : Set ℝ) (U : Set (Space d)) (M F : ℝ → Space d → Space d → ℝ≥0∞) : EpiExt ∅ I U M F := fun _ _ _ h => (h 0).elim

/-- at `s ∈ S` the extension is `M_s` -/
example {S I : Set ℝ} {c : Space d} {R : ℝ} {M F : ℝ → Space d → Space d → ℝ≥0∞} (h : EpiExt S I (Metric.ball c R) M F) {s : ℝ} (hs : s ∈ S) (hI : s ∈ I)
    (hM : LowerSemicontinuousOn (fun q : Space d × Space d => M s q.1 q.2) (Metric.ball c R ×ˢ Metric.ball c R)) : ∀ x ∈ Metric.ball c R, ∀ y ∈ Metric.ball c R, F s x y = M s x y :=
  SkelS.Test.epiExt_self Metric.isOpen_ball h hs hI hM

end ChargeContinuity.S4a
