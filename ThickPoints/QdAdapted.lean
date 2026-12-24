import ThickPoints.QdDefs

/-!
# Products of adapted factors on a finite product of probability spaces

`Ω = Π_l Ω_l`, the coordinates are ordered by an injective rank `r`. The factor `G l` depends only on the coordinates of rank `≤ r l`. If its mean over the coordinate `l` is a constant `c l` (or is `≤ c l`), then the mean of the product is `Π c l` (or `≤`).
So conditional laws are not needed.
-/

set_option autoImplicit false
open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace ThickPoints.Qd

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {Ω : ι → Type*} [∀ l, MeasurableSpace (Ω l)] (P : ∀ l, Measure (Ω l)) [∀ l, IsProbabilityMeasure (P l)]

omit [Fintype ι] in
theorem measurable_update_pair (i : ι) : Measurable fun p : (∀ l, Ω l) × Ω i => Function.update p.1 i p.2 := by
  refine measurable_pi_iff.2 fun j => ?_
  by_cases h : j = i
  · subst h; simpa using measurable_snd
  · simp only [Function.update_of_ne h]; exact (measurable_pi_apply j).comp measurable_fst

/-- To sample one coordinate again does not change the product measure. -/
theorem measurePreserving_update (i : ι) :
    MeasurePreserving (fun p : (∀ l, Ω l) × Ω i => Function.update p.1 i p.2) ((Measure.pi P).prod (P i)) (Measure.pi P) := by
  refine ⟨measurable_update_pair i, (Measure.pi_eq fun t ht => ?_).symm⟩
  rw [Measure.map_apply (measurable_update_pair i) (MeasurableSet.univ_pi ht)]
  have hpre : (fun p : (∀ l, Ω l) × Ω i => Function.update p.1 i p.2) ⁻¹' Set.univ.pi t = Set.univ.pi (Function.update t i Set.univ) ×ˢ t i := by
    ext p
    simp only [Set.mem_preimage, Set.mem_univ_pi, Set.mem_prod]
    constructor
    · intro h
      refine ⟨fun j => ?_, by simpa using h i⟩
      by_cases hj : j = i
      · subst hj; simp
      · simpa [Function.update_of_ne hj] using h j
    · rintro ⟨h1, h2⟩ j
      by_cases hj : j = i
      · subst hj; simpa using h2
      · simpa [Function.update_of_ne hj] using h1 j
  rw [hpre, Measure.prod_prod, Measure.pi_pi, ← Finset.mul_prod_erase Finset.univ (fun j => P j (t j)) (Finset.mem_univ i),
    ← Finset.mul_prod_erase Finset.univ (fun j => P j (Function.update t i Set.univ j)) (Finset.mem_univ i)]
  simp only [Function.update_self, measure_univ, one_mul]
  rw [mul_comm]
  congr 1
  refine Finset.prod_congr rfl fun j hj => ?_
  rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]

variable (r : ι → ℕ) (hr : Function.Injective r)
include hr

/-- Adapted factors with constant conditional means. -/
theorem integral_prod_adapted (G : ι → (∀ l, Ω l) → ℂ) (c : ι → ℂ) (B : ℝ) (hm : ∀ l, Measurable (G l)) (hb : ∀ l ω, ‖G l ω‖ ≤ B)
    (ha : ∀ l ω ω', (∀ i, r i ≤ r l → ω i = ω' i) → G l ω = G l ω') (h1 : ∀ l ω, ∫ y, G l (Function.update ω l y) ∂(P l) = c l) (s : Finset ι) :
    ∫ ω, ∏ l ∈ s, G l ω ∂(Measure.pi P) = ∏ l ∈ s, c l := by
  induction s using Finset.induction_on_max_value r with
  | empty => simp
  | insert a s has hmax ih =>
    have hmp := measurePreserving_update P a
    have hmeas : Measurable fun ω => ∏ l ∈ insert a s, G l ω := Finset.measurable_prod _ fun l _ => hm l
    have hint : Integrable (fun p : (∀ l, Ω l) × Ω a => ∏ l ∈ insert a s, G l (Function.update p.1 a p.2)) ((Measure.pi P).prod (P a)) := by
      refine Integrable.of_bound (C := ∏ _l ∈ insert a s, B) (hmeas.comp hmp.measurable).aestronglyMeasurable (Filter.Eventually.of_forall fun p => ?_)
      rw [norm_prod]; exact Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun k _ => hb k _
    have hold : ∀ l ∈ s, ∀ (ω : ∀ l, Ω l) y, G l (Function.update ω a y) = G l ω := by
      refine fun l hl ω y => ha _ _ _ fun i hi => Function.update_of_ne ?_ _ _
      rintro rfl
      exact has (hr (le_antisymm (hmax l hl) hi) ▸ hl)
    rw [← hmp.map_eq, integral_map hmp.measurable.aemeasurable hmeas.aestronglyMeasurable, integral_prod _ hint]
    have h2 : ∀ ω : ∀ l, Ω l, ∫ y, ∏ l ∈ insert a s, G l (Function.update ω a y) ∂(P a) = c a * ∏ l ∈ s, G l ω := by
      intro ω
      simp only [Finset.prod_insert has]
      rw [← h1 a ω, ← integral_mul_const]
      refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
      simp only
      rw [Finset.prod_congr rfl fun l hl => hold l hl ω y]
    simp only [h2]
    rw [integral_const_mul, ih, Finset.prod_insert has]

/-- Adapted nonnegative factors with bounded conditional means: the errors in step M17 (d). -/
theorem lintegral_prod_adapted_le (G : ι → (∀ l, Ω l) → ℝ≥0∞) (c : ι → ℝ≥0∞) (hm : ∀ l, Measurable (G l))
    (ha : ∀ l ω ω', (∀ i, r i ≤ r l → ω i = ω' i) → G l ω = G l ω') (h1 : ∀ l ω, ∫⁻ y, G l (Function.update ω l y) ∂(P l) ≤ c l) (s : Finset ι) :
    ∫⁻ ω, ∏ l ∈ s, G l ω ∂(Measure.pi P) ≤ ∏ l ∈ s, c l := by
  induction s using Finset.induction_on_max_value r with
  | empty => simp
  | insert a s has hmax ih =>
    have hmp := measurePreserving_update P a
    have hmeas : Measurable fun ω => ∏ l ∈ insert a s, G l ω := Finset.measurable_prod _ fun l _ => hm l
    have hold : ∀ l ∈ s, ∀ (ω : ∀ l, Ω l) y, G l (Function.update ω a y) = G l ω := by
      refine fun l hl ω y => ha _ _ _ fun i hi => Function.update_of_ne ?_ _ _
      rintro rfl
      exact has (hr (le_antisymm (hmax l hl) hi) ▸ hl)
    have hcomp : Measurable fun p : (∀ l, Ω l) × Ω a => ∏ l ∈ insert a s, G l (Function.update p.1 a p.2) := hmeas.comp hmp.measurable
    rw [← hmp.map_eq, lintegral_map hmeas hmp.measurable, lintegral_prod _ hcomp.aemeasurable, Finset.prod_insert has]
    calc _ ≤ ∫⁻ ω, c a * ∏ l ∈ s, G l ω ∂(Measure.pi P) := by
          refine lintegral_mono fun ω => ?_
          simp only [Finset.prod_insert has]
          have hma : Measurable fun y => G a (Function.update ω a y) := (hm a).comp (hmp.measurable.comp measurable_prodMk_left)
          rw [lintegral_congr fun y => by rw [Finset.prod_congr rfl fun l hl => hold l hl ω y], lintegral_mul_const _ hma]
          exact mul_le_mul_left (h1 a ω) _
      _ ≤ _ := by
          rw [lintegral_const_mul _ (Finset.measurable_prod _ fun l _ => hm l)]
          gcongr

end ThickPoints.Qd
