import ChargeContinuity.A2Field
import StrongConfluence.PrpLaw
import PositiveQMetric.Appendix.A12Field

/-!
# From one probability space to all pinned fields (used in `StS9`, `StS10`)

`ae_transfer`: let `S` be a noise on a standard Borel space and `Q` ANY property of distributions, measurable or not. If `Q (S.h ω)` for almost every `ω`, then `Q (h ω)` almost surely for every field `h` pinned on the unit sphere, on every probability space.
So `StS1` to `StS8` may be stated for the field `S.h` of a noise only.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory TopologicalSpace Set Filter Topology
open PositiveQMetric StrongConfluence
open NonposCharge (Setup)
open scoped Distributions ENNReal NNReal

namespace ChargeContinuity.SkelS

variable {d : ℕ}

/-- **Transfer of "almost surely"** between two spaces with the same law of the field, for any property `Q`. The first space is standard Borel. -/
theorem ae_transfer_law {Ω₀ : Type*} [MeasurableSpace Ω₀] [StandardBorelSpace Ω₀] {P₀ : Measure Ω₀} [IsProbabilityMeasure P₀] {g : Ω₀ → Distr d} (hg : Measurable g)
    {Q : Distr d → Prop} (hQ : ∀ᵐ ω ∂P₀, Q (g ω)) {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {h : Ω → Distr d} (hh : Measurable h) (hlaw : P.map h = P₀.map g) : ∀ᵐ ω ∂P, Q (h ω) := by
  have : Nonempty Ω₀ := P₀.nonempty_of_neZero
  obtain ⟨hgen, hinj⟩ := Appendix.lemmaA1_countable_test_coordinates (⊤ : Opens (HigherDimLFPP.Rd d))
  let T : Distr d → (ℕ × ℕ → ℝ) := fun f j => f (HigherDimLQGMetric.distGen (⊤ : Opens (HigherDimLFPP.Rd d)) j)
  have hT : Measurable T := by
    intro s hs
    change MeasurableSet[HigherDimLQGMetric.DistOn.measurableSpace _] _
    rw [hgen]; exact ⟨s, hs, rfl⟩
  have hTi : Function.Injective T := hinj
  obtain ⟨Z, -, -, -, hZ⟩ := Prp.descend (μ := P₀) (g := g) (N := T) (Y := fun _ => (0 : ℝ)) (p := fun e _ => ∀ f, T f = e → Q f) measurableSet_diagonal hg hT.aemeasurable measurable_const (by simp)
    (fun _ _ _ _ h => h) (hQ.mono fun ω hω f hf => hTi hf ▸ hω)
  rw [← hlaw] at hZ
  exact (ae_of_ae_map hh.aemeasurable hZ).mono fun ω hω => hω _ rfl

/-- **From the field `S.h` of one noise to every pinned field**, for any property `Q`. -/
theorem ae_transfer [NeZero d] (hd : 2 ≤ d) (K : NoiseKernel d) {Q : Distr d → Prop} (hQ : ∀ {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} (S : Setup K P), ∀ᵐ ω ∂P, Q (S.h ω))
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {h : Ω → Distr d} (hh : IsSpherePinnedField h P) : ∀ᵐ ω ∂P, Q (h ω) := by
  obtain ⟨Ω₀, _, _, P₀, _, S, hS, -⟩ := A2.exists_noise hd K
  exact ae_transfer_law hS.field.measurable (hQ S) hh.field.measurable (ST.spherePinned_law_unique hd hh hS)

end ChargeContinuity.SkelS
