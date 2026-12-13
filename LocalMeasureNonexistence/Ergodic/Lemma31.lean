import LocalMeasureNonexistence.Ergodic.Skew
import Mathlib.Dynamics.Ergodic.Ergodic
import Mathlib.Dynamics.Ergodic.Conservative

/-!
# Packet ERG-31: Lemma 3.1 (`T` preserves `ν`, is conservative and ergodic; positive sets are visited infinitely often)

Source: `source/higher-dimensional-local-measure-nonexistence.txt` l. 263–301 (Lemma 3.1 and its proof), with the
conservativity/ergodicity step taken by the route of Appendix A (l. 574–607) as amended by GCR B4 (abstract marks: the
past/future splice ERG-BACK and the Choquet–Deny triviality ERG-FWD replace the regression and the Markov-shift theorem).
Blueprint node A21; graph nodes `LM:lem3.1`, `LM:lem3.1#cons-erg`, `LM:lem3.1#route-appA`, `LM:lem3.1#visits`.

Route:
* ergodicity (l. 599–607 in the B4 form): a `T`-invariant measurable `A` is `ν`-a.e. equal to a future-measurable `A'`
  (ERG-BACK); `T⁻¹' A' =ᵐ T⁻¹' A = A =ᵐ A'` since `T` preserves `ν`; ERG-FWD makes `A'`, hence `A`, null or conull;
* visits (l. 299–301, SIMPLER): the set `G` of points visiting `B` infinitely often is measurable and *exactly*
  `T`-invariant (`∃ᶠ n, T^[n] (T x) ∈ B ↔ ∃ᶠ n, T^[n] x ∈ B`); ergodicity makes it null or conull, and Poincaré recurrence
  (`Conservative.measure_inter_frequently_image_mem_eq`) gives `ν (B ∩ G) = ν B ≠ 0`, so `G` is conull. Neither the
  invertibility nor a finite-measure subset (l. 301) is needed.

ERG-CONS has landed (`skewT_preserving_conservative`, Ergodic/Skew.lean) and is used directly. ERG-BACK and ERG-FWD have
not landed: the statements needing them are proved in the early-start form `_of` (rule D-6 of CR28), whose hypotheses
`hback`, `hfwd` are exactly the probe statements of `exists_future_ae_eq_of_invariant` (probe l. 282–286) and
`trivial_of_future_invariant` (probe l. 289–293) at the universe of the marks. The headline `lemma31` is
`lemma31_of exists_future_ae_eq_of_invariant trivial_of_future_invariant` once they land.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory Filter Set ProbabilityTheory
open scoped ENNReal

namespace LocalMeasureNonexistence.Ergodic

universe u

/-! ### The final assertion of Lemma 3.1 for an abstract conservative ergodic map -/

/-- The set of points whose forward orbit visits `B` infinitely often is exactly invariant. -/
theorem preimage_setOf_frequently_iterate_mem {α : Type*} (f : α → α) (B : Set α) :
    f ⁻¹' {x | ∃ᶠ n in atTop, f^[n] x ∈ B} = {x | ∃ᶠ n in atTop, f^[n] x ∈ B} := by
  ext x
  show (∃ᶠ n in atTop, f^[n] (f x) ∈ B) ↔ ∃ᶠ n in atTop, f^[n] x ∈ B
  conv_rhs => rw [← Filter.map_add_atTop_eq_nat 1, Filter.frequently_map]
  simp only [Function.iterate_succ_apply]

/-- The set of points whose forward orbit visits a measurable `B` infinitely often is measurable. -/
theorem measurableSet_setOf_frequently_iterate_mem {α : Type*} [MeasurableSpace α] {f : α → α}
    (hf : Measurable f) {B : Set α} (hB : MeasurableSet B) :
    MeasurableSet {x | ∃ᶠ n in atTop, f^[n] x ∈ B} := by
  have : {x | ∃ᶠ n in atTop, f^[n] x ∈ B} = ⋂ N : ℕ, ⋃ n : ℕ, ⋃ (_ : N ≤ n), f^[n] ⁻¹' B := by
    ext x; simp [Filter.frequently_atTop]
  rw [this]
  exact MeasurableSet.iInter fun N => MeasurableSet.iUnion fun n =>
    MeasurableSet.iUnion fun _ => (hf.iterate n) hB

/-- Graph node `LM:lem3.1#visits` (contract `lm.lem3.1#visits` v1; statement l. 263–264, proof l. 299–301): for a
conservative ergodic map, every measurable set of positive measure is visited infinitely often by almost every forward
orbit (from every starting point, not only from `B`: the form Prop 4.1 consumes). -/
theorem ae_frequently_mem_of_conservative_ergodic {α : Type*} [MeasurableSpace α] {ν : Measure α} {f : α → α}
    (hc : Conservative f ν) (he : Ergodic f ν) {B : Set α} (hB : MeasurableSet B) (hB0 : ν B ≠ 0) :
    ∀ᵐ x ∂ν, ∃ᶠ n in atTop, f^[n] x ∈ B := by
  have hG := measurableSet_setOf_frequently_iterate_mem he.measurable hB
  rcases he.ae_mem_or_ae_notMem hG (preimage_setOf_frequently_iterate_mem f B) with h | h
  · exact h
  · exfalso
    have hG0 : ν {x | ∃ᶠ n in atTop, f^[n] x ∈ B} = 0 := measure_eq_zero_iff_ae_notMem.2 h
    apply hB0
    rw [← hc.measure_inter_frequently_image_mem_eq hB.nullMeasurableSet]
    exact measure_mono_null inter_subset_right hG0

variable {E : Type u} [MeasurableSpace E]

/-- `LM:lem3.1#visits` for the skew product `T` on `(Ω × ℝ, ν)`: conservativity comes from ERG-CONS (landed);
the ergodicity of `T` (`LM:lem3.1#cons-erg`) is the hypothesis of the contract. -/
theorem skewT_visits_of_ergodic (μ : Measure E) [IsProbabilityMeasure μ] (Z : E → ℝ) (hZ : Measurable Z)
    (hZlaw : μ.map Z = gaussianReal 0 1) (herg : Ergodic (skewT Z) (scaleNu μ)) :
    ∀ B, MeasurableSet B → scaleNu μ B ≠ 0 → ∀ᵐ x ∂(scaleNu μ), ∃ᶠ n in atTop, (skewT Z)^[n] x ∈ B :=
  fun _ hB hB0 => ae_frequently_mem_of_conservative_ergodic
    (skewT_preserving_conservative μ Z hZ hZlaw).2.1 herg hB hB0

/-! ### Ergodicity of `T` from ERG-BACK and ERG-FWD (early-start form) -/

/-- Ergodicity of `T` (Appendix A, l. 599–607, as amended by GCR B4). Early-start form: `hback` and `hfwd` are exactly
the probe statements of ERG-BACK (`exists_future_ae_eq_of_invariant`, probe l. 282–286) and ERG-FWD
(`trivial_of_future_invariant`, probe l. 289–293) at the universe of `E`. -/
theorem skewT_ergodic_of
    (hback : ∀ {E : Type u} [MeasurableSpace E] (μ : Measure E) [IsProbabilityMeasure μ]
      (Z : E → ℝ) (_hZ : Measurable Z) (_hZlaw : μ.map Z = gaussianReal 0 1) {A : Set ((ℤ → E) × ℝ)}
      (_hA : MeasurableSet A) (_hinv : skewT Z ⁻¹' A = A),
      ∃ A', MeasurableSet[futureSigma E] A' ∧ A =ᵐ[scaleNu μ] A')
    (hfwd : ∀ {E : Type u} [MeasurableSpace E] (μ : Measure E) [IsProbabilityMeasure μ]
      (Z : E → ℝ) (_hZ : Measurable Z) (_hZlaw : μ.map Z = gaussianReal 0 1) {A : Set ((ℤ → E) × ℝ)}
      (_hA : MeasurableSet[futureSigma E] A) (_hinv : skewT Z ⁻¹' A =ᵐ[scaleNu μ] A),
      scaleNu μ A = 0 ∨ scaleNu μ Aᶜ = 0)
    (μ : Measure E) [IsProbabilityMeasure μ] (Z : E → ℝ) (hZ : Measurable Z)
    (hZlaw : μ.map Z = gaussianReal 0 1) :
    Ergodic (skewT Z) (scaleNu μ) := by
  have hmp := (skewT_preserving_conservative μ Z hZ hZlaw).1
  refine ⟨hmp, ⟨fun A hA hinv => ?_⟩⟩
  obtain ⟨A', hA'f, hAA'⟩ := hback μ Z hZ hZlaw hA hinv
  have hinv' : skewT Z ⁻¹' A' =ᵐ[scaleNu μ] A' := by
    have h1 : skewT Z ⁻¹' A' =ᵐ[scaleNu μ] skewT Z ⁻¹' A :=
      hmp.quasiMeasurePreserving.preimage_ae_eq hAA'.symm
    rw [hinv] at h1
    exact h1.trans hAA'
  rw [eventuallyEmptyOrUniv_iff']
  rcases hfwd μ Z hZ hZlaw hA'f hinv' with h0 | h0
  · exact Or.inl (hAA'.trans (ae_eq_empty.2 h0))
  · exact Or.inr (hAA'.trans (ae_eq_univ.2 h0))

/-- Graph node `LM:lem3.1#cons-erg` (contract `lm.lem3.1#cons-erg` v1, source l. 295–298): `T` is conservative and
ergodic for `ν`. Early-start form (`hback`, `hfwd` as in `skewT_ergodic_of`). -/
theorem skewT_conservative_ergodic_of
    (hback : ∀ {E : Type u} [MeasurableSpace E] (μ : Measure E) [IsProbabilityMeasure μ]
      (Z : E → ℝ) (_hZ : Measurable Z) (_hZlaw : μ.map Z = gaussianReal 0 1) {A : Set ((ℤ → E) × ℝ)}
      (_hA : MeasurableSet A) (_hinv : skewT Z ⁻¹' A = A),
      ∃ A', MeasurableSet[futureSigma E] A' ∧ A =ᵐ[scaleNu μ] A')
    (hfwd : ∀ {E : Type u} [MeasurableSpace E] (μ : Measure E) [IsProbabilityMeasure μ]
      (Z : E → ℝ) (_hZ : Measurable Z) (_hZlaw : μ.map Z = gaussianReal 0 1) {A : Set ((ℤ → E) × ℝ)}
      (_hA : MeasurableSet[futureSigma E] A) (_hinv : skewT Z ⁻¹' A =ᵐ[scaleNu μ] A),
      scaleNu μ A = 0 ∨ scaleNu μ Aᶜ = 0)
    (μ : Measure E) [IsProbabilityMeasure μ] (Z : E → ℝ) (hZ : Measurable Z)
    (hZlaw : μ.map Z = gaussianReal 0 1) :
    Conservative (skewT Z) (scaleNu μ) ∧ Ergodic (skewT Z) (scaleNu μ) :=
  ⟨(skewT_preserving_conservative μ Z hZ hZlaw).2.1, skewT_ergodic_of hback hfwd μ Z hZ hZlaw⟩

/-- Graph node `LM:lem3.1#route-appA` (contract `lm.lem3.1#route-appA` v1, source l. 297–298 and l. 574–607, as amended
by GCR B4): `T` and `T⁻¹` are conservative and `T` is ergodic. Early-start form (`hback`, `hfwd` as in
`skewT_ergodic_of`). -/
theorem skewT_routeAppA_of
    (hback : ∀ {E : Type u} [MeasurableSpace E] (μ : Measure E) [IsProbabilityMeasure μ]
      (Z : E → ℝ) (_hZ : Measurable Z) (_hZlaw : μ.map Z = gaussianReal 0 1) {A : Set ((ℤ → E) × ℝ)}
      (_hA : MeasurableSet A) (_hinv : skewT Z ⁻¹' A = A),
      ∃ A', MeasurableSet[futureSigma E] A' ∧ A =ᵐ[scaleNu μ] A')
    (hfwd : ∀ {E : Type u} [MeasurableSpace E] (μ : Measure E) [IsProbabilityMeasure μ]
      (Z : E → ℝ) (_hZ : Measurable Z) (_hZlaw : μ.map Z = gaussianReal 0 1) {A : Set ((ℤ → E) × ℝ)}
      (_hA : MeasurableSet[futureSigma E] A) (_hinv : skewT Z ⁻¹' A =ᵐ[scaleNu μ] A),
      scaleNu μ A = 0 ∨ scaleNu μ Aᶜ = 0)
    (μ : Measure E) [IsProbabilityMeasure μ] (Z : E → ℝ) (hZ : Measurable Z)
    (hZlaw : μ.map Z = gaussianReal 0 1) :
    Conservative (skewT Z) (scaleNu μ) ∧ Conservative (skewTinv Z) (scaleNu μ) ∧ Ergodic (skewT Z) (scaleNu μ) :=
  ⟨(skewT_preserving_conservative μ Z hZ hZlaw).2.1, (skewT_preserving_conservative μ Z hZ hZlaw).2.2.2.1,
    skewT_ergodic_of hback hfwd μ Z hZ hZlaw⟩

/-- ERG-31 headline (A21, graph node `LM:lem3.1`, source l. 263–301) in early-start form: `hback` and `hfwd` are exactly
the probe statements of ERG-BACK and ERG-FWD at the universe of `E`. The conclusion is byte-identical to the probe's
`lemma31` (probe l. 296–301). -/
theorem lemma31_of
    (hback : ∀ {E : Type u} [MeasurableSpace E] (μ : Measure E) [IsProbabilityMeasure μ]
      (Z : E → ℝ) (_hZ : Measurable Z) (_hZlaw : μ.map Z = gaussianReal 0 1) {A : Set ((ℤ → E) × ℝ)}
      (_hA : MeasurableSet A) (_hinv : skewT Z ⁻¹' A = A),
      ∃ A', MeasurableSet[futureSigma E] A' ∧ A =ᵐ[scaleNu μ] A')
    (hfwd : ∀ {E : Type u} [MeasurableSpace E] (μ : Measure E) [IsProbabilityMeasure μ]
      (Z : E → ℝ) (_hZ : Measurable Z) (_hZlaw : μ.map Z = gaussianReal 0 1) {A : Set ((ℤ → E) × ℝ)}
      (_hA : MeasurableSet[futureSigma E] A) (_hinv : skewT Z ⁻¹' A =ᵐ[scaleNu μ] A),
      scaleNu μ A = 0 ∨ scaleNu μ Aᶜ = 0)
    (μ : Measure E) [IsProbabilityMeasure μ] (Z : E → ℝ)
    (hZ : Measurable Z) (hZlaw : μ.map Z = gaussianReal 0 1) :
    MeasurePreserving (skewT Z) (scaleNu μ) (scaleNu μ) ∧ Conservative (skewT Z) (scaleNu μ) ∧
      Ergodic (skewT Z) (scaleNu μ) ∧
      ∀ B, MeasurableSet B → scaleNu μ B ≠ 0 → ∀ᵐ x ∂(scaleNu μ), ∃ᶠ n in atTop, (skewT Z)^[n] x ∈ B := by
  have herg := skewT_ergodic_of hback hfwd μ Z hZ hZlaw
  exact ⟨(skewT_preserving_conservative μ Z hZ hZlaw).1, (skewT_preserving_conservative μ Z hZ hZlaw).2.1, herg,
    skewT_visits_of_ergodic μ Z hZ hZlaw herg⟩

end LocalMeasureNonexistence.Ergodic
