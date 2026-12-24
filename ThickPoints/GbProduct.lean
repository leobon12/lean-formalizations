import ThickPoints.GbDefs

/-!
# Products of adapted factors of conditional mean one; the reflection of the large values
-/

set_option autoImplicit false
open MeasureTheory ProbabilityTheory

namespace ThickPoints.Gb

/-- Factors `G k` which depend on the coordinates up to `k` only, and whose mean over the coordinate `k` is one, have a product of mean one. -/
theorem integral_prod_adapted {Y : Type*} [MeasurableSpace Y] (μ : Measure Y) [IsProbabilityMeasure μ] (B : ℝ) :
    ∀ (n : ℕ) (G : Fin n → (Fin n → Y) → ℂ), (∀ k, Measurable (G k)) → (∀ k z, ‖G k z‖ ≤ B) →
      (∀ k z z', (∀ i, i ≤ k → z i = z' i) → G k z = G k z') →
      (∀ k z, ∫ y, G k (Function.update z k y) ∂μ = 1) →
      ∫ z, ∏ k, G k z ∂(Measure.pi fun _ : Fin n => μ) = 1 := by
  intro n
  induction n with
  | zero => intro G _ _ _ _; simp
  | succ n ih =>
    intro G hm hb ha h1
    have hmp := (measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) => μ) 0).symm
    rw [← hmp.integral_comp']
    have hcons : ∀ p : Y × (Fin n → Y), (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => Y) 0).symm p = Fin.cons p.1 p.2 := by
      intro p; simp [MeasurableEquiv.piFinSuccAbove, Fin.insertNthEquiv]
    have hcm : Measurable fun p : Y × (Fin n → Y) => (Fin.cons p.1 p.2 : Fin (n + 1) → Y) := by
      simpa only [← hcons] using (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => Y) 0).symm.measurable
    have hint : Integrable (fun p : Y × (Fin n → Y) => ∏ k, G k (Fin.cons p.1 p.2)) (μ.prod (Measure.pi fun _ : Fin n => μ)) := by
      refine Integrable.of_bound (C := ∏ _k : Fin (n + 1), B) ?_ (Filter.Eventually.of_forall fun p => ?_)
      · exact (Finset.measurable_prod _ fun k _ => (hm k).comp hcm).aestronglyMeasurable
      · rw [norm_prod]; exact Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun k _ => hb k _
    simp only [hcons]
    rw [integral_prod _ hint]
    have hY : Nonempty Y := μ.nonempty_of_neZero
    obtain ⟨y₀⟩ := hY
    have inner : ∀ y, ∫ z, ∏ k, G k (Fin.cons y z) ∂(Measure.pi fun _ : Fin n => μ) = G 0 (Function.update (fun _ => y₀) 0 y) := by
      intro y
      have h0 : ∀ z : Fin n → Y, G 0 (Fin.cons y z) = G 0 (Function.update (fun _ => y₀) 0 y) := by
        intro z; apply ha; intro i hi
        obtain rfl : i = 0 := le_antisymm hi (Fin.zero_le i)
        simp
      simp only [Fin.prod_univ_succ, h0]
      rw [integral_const_mul, ih (fun k z => G k.succ (Fin.cons y z)) (fun k => (hm _).comp (hcm.comp measurable_prodMk_left)) (fun k z => hb _ _) ?_ ?_, mul_one]
      · intro k z z' h
        apply ha
        intro i
        refine Fin.cases (fun _ => rfl) (fun i hi => ?_) i
        simpa using h i (Fin.succ_le_succ_iff.1 hi)
      · intro k z
        simp only [Fin.cons_update]
        exact h1 _ _
    simp only [inner]
    exact h1 0 _

/-- The reflection of the large values: `z` for `|z| ≤ A`, `-z` otherwise. -/
noncomputable def flip (A z : ℝ) : ℝ := if |z| ≤ A then z else -z

theorem measurable_cut (A : ℝ) : Measurable (cut A) :=
  Measurable.ite (measurableSet_le measurable_id.abs measurable_const) measurable_id measurable_const

theorem measurable_flip (A : ℝ) : Measurable (flip A) :=
  Measurable.ite (measurableSet_le measurable_id.abs measurable_const) measurable_id measurable_neg

theorem cut_flip (A z : ℝ) : cut A (flip A z) = cut A z := by
  by_cases h : |z| ≤ A
  · simp [flip, h]
  · simp [flip, cut, h]

theorem flip_add (A z : ℝ) : flip A z + z = 2 * cut A z := by
  unfold cut flip; split_ifs <;> ring

theorem measurePreserving_flip (A : ℝ) : MeasurePreserving (flip A) (gaussianReal 0 1) (gaussianReal 0 1) := by
  refine ⟨measurable_flip A, Measure.ext fun s hs => ?_⟩
  rw [Measure.map_apply (measurable_flip A) hs]
  have hI : MeasurableSet {z : ℝ | |z| ≤ A} := measurableSet_le measurable_id.abs measurable_const
  have hneg : MeasurePreserving (fun z : ℝ => -z) (gaussianReal 0 1) (gaussianReal 0 1) :=
    ⟨measurable_neg, by simp [gaussianReal_map_neg]⟩
  rw [← measure_inter_add_sdiff (flip A ⁻¹' s) hI, ← measure_inter_add_sdiff s hI,
    ← hneg.measure_preimage (hs.diff hI).nullMeasurableSet]
  congr 2
  · ext z
    by_cases h : |z| ≤ A <;> simp [flip, h]
  · ext z
    by_cases h : |z| ≤ A <;> simp [flip, h]

end ThickPoints.Gb
