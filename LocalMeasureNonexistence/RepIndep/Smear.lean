import Mathlib.Probability.Distributions.Gaussian.Real

/-!
# Absorbing an independent standard normal constant (packet RI-SMEAR)

Graph node `LM:s1-rep-indep#absorb-constant` (LM l. 30–33, bridge (b); mechanism l. 242–247): for any joint law `ρ` of a
pair `(G′, A′)` with `A′` real and an independent standard normal `C`,
`Law(G′, A′ + C) ∼ Law(G′) ⊗ N(0,1)` (mutual absolute continuity).

Proof (Fubini on `α × ℝ`): for a measurable `S`, the left side gives `S` the mass `∫ γ((a + ·)⁻¹' S_x) dρ(x,a)` and the
right side `∫ γ(S_x) dρ(x,a)`, with `γ = N(0,1)` and `S_x` the section of `S` at `x`. Since `N(0,1) ∼ Leb` and Lebesgue
measure is translation invariant, `γ((a + ·)⁻¹' T) = 0 ↔ γ(T) = 0` for every `T`, so the two integrands vanish at the same
points and the two lintegrals vanish together.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory Filter Set ProbabilityTheory
open scoped ENNReal

namespace LocalMeasureNonexistence.RepIndep

/-- Null sets of `N(0,1)` are the Lebesgue null sets (`N(0,1) ∼ Leb`). -/
theorem smear_gaussianReal_null_iff (T : Set ℝ) : gaussianReal 0 1 T = 0 ↔ volume T = 0 :=
  ⟨fun h => gaussianReal_absolutelyContinuous' 0 one_ne_zero h,
    fun h => gaussianReal_absolutelyContinuous 0 one_ne_zero h⟩

/-- Null sets of `N(0,1)` are translation invariant: `N(a,1)(T) = 0 ↔ N(0,1)(T) = 0`, written with the shift
`c ↦ a + c` (LM l. 244: the conditional density of `A` is positive everywhere). -/
theorem smear_gaussianReal_shift_null_iff (a : ℝ) (T : Set ℝ) :
    gaussianReal 0 1 ((fun c => a + c) ⁻¹' T) = 0 ↔ gaussianReal 0 1 T = 0 := by
  rw [smear_gaussianReal_null_iff, smear_gaussianReal_null_iff, measure_preimage_add]

/-- The Fubini step of `LM:s1-rep-indep#absorb-constant`: a measurable `S ⊆ α × ℝ` is null for
`Law(G′, A′ + C)` iff it is null for `Law(G′) ⊗ N(0,1)`. -/
theorem smear_null_iff {α : Type*} [MeasurableSpace α] (ρ : Measure (α × ℝ)) [IsProbabilityMeasure ρ]
    {S : Set (α × ℝ)} (hS : MeasurableSet S) :
    (ρ.prod (gaussianReal 0 1)).map (fun q => (q.1.1, q.1.2 + q.2)) S = 0 ↔
      (ρ.map Prod.fst).prod (gaussianReal 0 1) S = 0 := by
  have hf : Measurable (fun q : (α × ℝ) × ℝ => (q.1.1, q.1.2 + q.2)) := by fun_prop
  rw [Measure.map_apply hf hS, Measure.prod_apply (hf hS), Measure.prod_apply hS,
    lintegral_map (measurable_measure_prodMk_left hS) measurable_fst,
    lintegral_eq_zero_iff (measurable_measure_prodMk_left (hf hS)),
    lintegral_eq_zero_iff (f := fun p : α × ℝ => gaussianReal 0 1 (Prod.mk p.1 ⁻¹' S))
      ((measurable_measure_prodMk_left hS).comp measurable_fst)]
  constructor <;> intro h <;> filter_upwards [h] with p hp <;> simp only [Pi.zero_apply] at hp ⊢
  · exact (smear_gaussianReal_shift_null_iff p.2 (Prod.mk p.1 ⁻¹' S)).1 hp
  · exact (smear_gaussianReal_shift_null_iff p.2 (Prod.mk p.1 ⁻¹' S)).2 hp

/-- RI-SMEAR (`LM:s1-rep-indep#absorb-constant`, LM l. 30–33 and 242–247): `Law(G′, A′ + C) ∼ Law(G′) ⊗ N(0,1)` for
any joint law `ρ` of `(G′, A′)` and an independent standard normal `C`. -/
theorem smear_ac {α : Type*} [MeasurableSpace α] (ρ : Measure (α × ℝ)) [IsProbabilityMeasure ρ] :
    (ρ.prod (gaussianReal 0 1)).map (fun q => (q.1.1, q.1.2 + q.2)) ≪ (ρ.map Prod.fst).prod (gaussianReal 0 1) ∧
      (ρ.map Prod.fst).prod (gaussianReal 0 1) ≪ (ρ.prod (gaussianReal 0 1)).map (fun q => (q.1.1, q.1.2 + q.2)) := by
  constructor <;> refine Measure.AbsolutelyContinuous.mk fun S hS h => ?_
  · exact (smear_null_iff ρ hS).2 h
  · exact (smear_null_iff ρ hS).1 h

end LocalMeasureNonexistence.RepIndep
