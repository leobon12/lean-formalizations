import ChargeContinuity.SkelS
import ChargeContinuity.A2Field
import StrongConfluence.RecZeroOne

/-!
# `StS5`, part 2: a zero-one law for the field `h`

`zero_one`: let `f` be a Borel function of the field with values in `[0,∞]` such that for almost every realization `g` of every admissible field the event `f(g) = 0` does not change if a bounded continuous function is added to `g`. Then almost surely `f(h) = 0`, or almost surely `f(h) ≠ 0`.
The event is made invariant under constants with a pin `ρ`; then the zero-one law of `StrongConfluence` for the field modulo constants applies (`d ≥ 2`; the frame of `HigherDimLQGContinuity` exists for `d ≥ 3` only).
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory TopologicalSpace Set Filter Topology
open PositiveQMetric StrongConfluence
open AllChargeCovariance (IsAdmissible)
open NonposCharge (Setup)
open ChargeContinuity.Skel
open scoped Distributions ENNReal NNReal

namespace ChargeContinuity.S5

variable {d : ℕ}

/-- the event `f = 0` does not change at `g` under bounded continuous shifts -/
def Stab (f : Distr d → ℝ≥0∞) (g : Distr d) : Prop := ∀ (F : C(Space d, ℝ)) (B : ℝ), (∀ x, |F x| ≤ B) → (f (addF g F) = 0 ↔ f g = 0)

theorem Stab.repin {f : Distr d → ℝ≥0∞} {g : Distr d} (h : Stab f g) (ρ : PinDensity (Space d)) : f (Lfp.repin ρ g) = 0 ↔ f g = 0 :=
  h (ContinuousMap.const _ (-(g ρ.toFun))) |g ρ.toFun| fun x => by simp

theorem Stab.repin_shift {f : Distr d → ℝ≥0∞} {g : Distr d} (h : Stab f g) (ρ : PinDensity (Space d)) (φ : Nrm.Test d) : f (Lfp.repin ρ (addF g φ)) = 0 ↔ f g = 0 := by
  let Φ : C(Space d, ℝ) := ⟨φ, φ.contDiff.continuous⟩
  let C : C(Space d, ℝ) := ContinuousMap.const _ (-(addF g φ ρ.toFun))
  have e : Lfp.repin ρ (addF g φ) = addF g (Φ + C : C(Space d, ℝ)) := by
    change g + HigherDimLQGMetric.ofCont Φ + HigherDimLQGMetric.ofCont C = g + HigherDimLQGMetric.ofCont (Φ + C)
    rw [add_assoc, ← HigherDimLQGMetric.ofCont_add]
  obtain ⟨B, hB⟩ := φ.hasCompactSupport.exists_bound_of_continuous φ.contDiff.continuous
  rw [e]
  refine h _ (B + |addF g φ ρ.toFun|) fun x => (abs_add_le (Φ x) (C x)).trans (add_le_add (hB x) ?_)
  simp [C]

variable [NeZero d] {K : NoiseKernel d}

theorem zero_one (hd : 2 ≤ d) {f : Distr d → ℝ≥0∞} (hf : Measurable f) (hs : ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (g : Ω → Distr d), IsAdmissible g P → ∀ᵐ ω ∂P, Stab f (g ω))
    {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} (N : Setup K P) : (∀ᵐ ω ∂P, f (N.h ω) = 0) ∨ ∀ᵐ ω ∂P, f (N.h ω) ≠ 0 := by
  have hd1 : 1 ≤ d := by omega
  have := N.isProbabilityMeasure
  obtain ⟨ρ⟩ := Pin.nonempty_pin d
  have hfield := (A2.isSpherePinnedField_h hd N).field
  have hm : MeasurableSet {g : Distr d | f (Lfp.repin ρ g) = 0} := (hf.comp (Lfp.measurable_repin ρ)) (measurableSet_singleton 0)
  have h01 := Rec.zero_one (ρ := ρ) hd (L := fun g => f (Lfp.repin ρ g) = 0) hm.nullMeasurableSet (fun g c h => by change f (Lfp.repin ρ (addF g fun _ => c)) = 0; rw [Lfp.repin_add_const]; exact h) fun φ => ⟨fun P _ h hh => by
    filter_upwards [hs P h (ST.isAdmissible_of_field hh.field)] with ω h1
    rw [h1.repin_shift ρ φ, h1.repin ρ]⟩
  have hpin : IsPinnedField ρ (fun ω => Lfp.repin ρ (N.h ω)) P := Pin.isPinnedField_repin ρ hfield
  have hlaw := Nrm.map_eq_law hd1 hpin
  have := Nrm.isProb_law hd1 ρ
  have hst := hs P N.h (ST.isAdmissible_of_field hfield)
  have key : ∀ g : Distr d, Lfp.repin ρ (Lfp.repin ρ g) = Lfp.repin ρ g := fun g => Lfp.repin_add_const ρ g _
  rcases h01 with h | h
  · right
    have h1 : ∀ᵐ g ∂Nrm.law ρ, ¬ f (Lfp.repin ρ g) = 0 := measure_eq_zero_iff_ae_notMem.1 h
    rw [← hlaw] at h1
    filter_upwards [ae_of_ae_map (Nrm.measurable_field hpin).aemeasurable h1, hst] with ω h2 h3
    rw [key] at h2
    exact fun h4 => h2 ((h3.repin ρ).2 h4)
  · left
    have h1 : ∀ᵐ g ∂Nrm.law ρ, f (Lfp.repin ρ g) = 0 := (mem_ae_iff_prob_eq_one hm).2 h
    rw [← hlaw] at h1
    filter_upwards [ae_of_ae_map (Nrm.measurable_field hpin).aemeasurable h1, hst] with ω h2 h3
    rw [key] at h2
    exact (h3.repin ρ).1 h2

end ChargeContinuity.S5
