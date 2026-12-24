import QuantumZipper.Proofs.RS.TransienceCanon
import QuantumZipper.Proofs.Probability.BMExistence
import InteractingSLE.Foundations.Brownian.Planar

/-!
# Existence of planar Brownian motion

Packet GEO-BM (non-vacuity of `IsPlanarBrownian`). From QuantumZipper's real Brownian motion
(`QuantumZipper.brownianMotionExists`, with the version of `RS.exists_good_version0`: measurable
coordinates, every path continuous, started at `0`), two independent copies on the product space
`Ω × Ω` with their joint past filtration form a planar Brownian motion started at any `z`
(`exists_isPlanarBrownian`).

* `PlanarBM.map_rearrange`: `((μa ⊗ μb) ⊗ (μc ⊗ μd)) ∘ σ⁻¹ = (μa ⊗ μc) ⊗ (μb ⊗ μd)` for the
  coordinate rearrangement `σ`.
* `PlanarBM.indepFun_prod_prod`: if `A ⫫ C` under `P`, then `(A ∘ fst, A ∘ snd) ⫫ (C ∘ fst, C ∘ snd)`
  under `P ⊗ P`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

namespace InteractingSLE

namespace PlanarBM

variable {α β γ δ : Type*} [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ]
  [MeasurableSpace δ]

lemma measurable_rearrange :
    Measurable (fun p : (α × β) × (γ × δ) => ((p.1.1, p.2.1), (p.1.2, p.2.2))) := by
  fun_prop

/-- Rearranging the coordinates of a product of two product measures. -/
lemma map_rearrange (μa : Measure α) (μb : Measure β) (μc : Measure γ) (μd : Measure δ)
    [IsFiniteMeasure μa] [IsFiniteMeasure μb] [IsFiniteMeasure μc] [IsFiniteMeasure μd] :
    ((μa.prod μb).prod (μc.prod μd)).map (fun p => ((p.1.1, p.2.1), (p.1.2, p.2.2)))
      = (μa.prod μc).prod (μb.prod μd) := by
  symm
  refine Measure.prod_eq_generateFrom
    (C := image2 (· ×ˢ ·) {s : Set α | MeasurableSet s} {t : Set γ | MeasurableSet t})
    (D := image2 (· ×ˢ ·) {s : Set β | MeasurableSet s} {t : Set δ | MeasurableSet t})
    generateFrom_prod generateFrom_prod isPiSystem_prod isPiSystem_prod
    (μa.toFiniteSpanningSetsIn.prod μc.toFiniteSpanningSetsIn)
    (μb.toFiniteSpanningSetsIn.prod μd.toFiniteSpanningSetsIn) ?_
  rintro _ ⟨s₁, hs₁, s₂, hs₂, rfl⟩ _ ⟨t₁, ht₁, t₂, ht₂, rfl⟩
  have hpre : (fun p : (α × β) × (γ × δ) => ((p.1.1, p.2.1), (p.1.2, p.2.2))) ⁻¹'
      ((s₁ ×ˢ s₂) ×ˢ (t₁ ×ˢ t₂)) = (s₁ ×ˢ t₁) ×ˢ (s₂ ×ˢ t₂) := by
    ext p; simp only [mem_preimage, mem_prod]; tauto
  rw [Measure.map_apply measurable_rearrange
    ((MeasurableSet.prod hs₁ hs₂).prod (MeasurableSet.prod ht₁ ht₂)), hpre,
    Measure.prod_prod, Measure.prod_prod, Measure.prod_prod, Measure.prod_prod, Measure.prod_prod]
  ring

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]

/-- Independence passes to two independent copies on the product space. -/
lemma indepFun_prod_prod {A : Ω → α} {C : Ω → γ} (hA : Measurable A) (hC : Measurable C)
    (h : IndepFun A C P) :
    IndepFun (fun ω : Ω × Ω => (A ω.1, A ω.2)) (fun ω : Ω × Ω => (C ω.1, C ω.2)) (P.prod P) := by
  rw [indepFun_iff_map_prod_eq_prod_map_map hA.aemeasurable hC.aemeasurable] at h
  have hAA : Measurable (fun ω : Ω × Ω => (A ω.1, A ω.2)) := by fun_prop
  have hCC : Measurable (fun ω : Ω × Ω => (C ω.1, C ω.2)) := by fun_prop
  rw [indepFun_iff_map_prod_eq_prod_map_map hAA.aemeasurable hCC.aemeasurable]
  have hAC : Measurable (fun ω => (A ω, C ω)) := hA.prodMk hC
  have e1 : (fun ω : Ω × Ω => ((A ω.1, A ω.2), (C ω.1, C ω.2)))
      = (fun p : (α × γ) × (α × γ) => ((p.1.1, p.2.1), (p.1.2, p.2.2)))
        ∘ Prod.map (fun ω => (A ω, C ω)) (fun ω => (A ω, C ω)) := rfl
  have e2 : (fun ω : Ω × Ω => (A ω.1, A ω.2)) = Prod.map A A := rfl
  have e3 : (fun ω : Ω × Ω => (C ω.1, C ω.2)) = Prod.map C C := rfl
  rw [e1, ← Measure.map_map measurable_rearrange (hAC.prodMap hAC), ← Measure.map_prod_map _ _ hAC hAC,
    h, e2, e3, ← Measure.map_prod_map _ _ hA hA, ← Measure.map_prod_map _ _ hC hC]
  have : IsProbabilityMeasure (P.map A) :=
    (Measure.isProbabilityMeasure_map_iff hA.aemeasurable).2 inferInstance
  have : IsProbabilityMeasure (P.map C) :=
    (Measure.isProbabilityMeasure_map_iff hC.aemeasurable).2 inferInstance
  exact map_rearrange _ _ _ _

/-- The joint past `((B r ω₁)_{r ≤ t}, (B r ω₂)_{r ≤ t})` of two copies. -/
def pastPair {Ω₀ : Type*} (B : ℝ≥0 → Ω₀ → ℝ) (t : ℝ≥0) (ω : Ω₀ × Ω₀) :
    (Iic t → ℝ) × (Iic t → ℝ) :=
  (fun r => B r ω.1, fun r => B r ω.2)

lemma measurable_pastPair {Ω₀ : Type*} [MeasurableSpace Ω₀] {B : ℝ≥0 → Ω₀ → ℝ}
    (hBm : ∀ t, Measurable (B t)) (t : ℝ≥0) : Measurable (pastPair B t) := by
  unfold pastPair
  exact (measurable_pi_iff.2 fun (r : Iic t) => (hBm (r : ℝ≥0)).comp measurable_fst).prodMk
    (measurable_pi_iff.2 fun (r : Iic t) => (hBm (r : ℝ≥0)).comp measurable_snd)

/-- The joint past filtration of two copies. -/
def pastFiltration {Ω₀ : Type*} [MeasurableSpace Ω₀] (B : ℝ≥0 → Ω₀ → ℝ)
    (hBm : ∀ t, Measurable (B t)) : Filtration ℝ≥0 (inferInstance : MeasurableSpace (Ω₀ × Ω₀)) where
  seq t := MeasurableSpace.comap (pastPair B t) inferInstance
  mono' s t hst := by
    have hres : Measurable (fun p : (Iic t → ℝ) × (Iic t → ℝ) =>
        ((fun r : Iic s => p.1 ⟨r, r.2.trans hst⟩), (fun r : Iic s => p.2 ⟨r, r.2.trans hst⟩))) :=
      (measurable_pi_iff.2 fun r => (measurable_pi_apply _).comp measurable_fst).prodMk
        (measurable_pi_iff.2 fun r => (measurable_pi_apply _).comp measurable_snd)
    show MeasurableSpace.comap (pastPair B s) inferInstance ≤
      MeasurableSpace.comap (pastPair B t) inferInstance
    have he : pastPair B s = (fun p : (Iic t → ℝ) × (Iic t → ℝ) =>
        ((fun r : Iic s => p.1 ⟨r, r.2.trans hst⟩), (fun r : Iic s => p.2 ⟨r, r.2.trans hst⟩)))
        ∘ pastPair B t := rfl
    rw [he]
    exact (hres.comp (Measurable.of_comap_le le_rfl)).comap_le
  le' t := (measurable_pastPair hBm t).comap_le

end PlanarBM

/-- **Planar Brownian motion exists**, started at any point. -/
theorem exists_isPlanarBrownian (z : ℂ) :
    ∃ (Ω : Type) (mΩ : MeasurableSpace Ω) (P : Measure Ω) (𝓕 : Filtration ℝ≥0 mΩ)
      (Z : ℝ≥0 → Ω → ℂ), IsPlanarBrownian 𝓕 Z P ∧ ∀ ω, Z 0 ω = z := by
  obtain ⟨Ω₀, m₀, P₀, B₀, hP₀, hB₀⟩ := QuantumZipper.brownianMotionExists
  obtain ⟨B, hBm, hBc, hB0, hB, -⟩ := QuantumZipper.RS.exists_good_version0 hB₀
  set Z : ℝ≥0 → Ω₀ × Ω₀ → ℂ := fun t ω => z + ((B t ω.1 : ℂ) + (B t ω.2 : ℂ) * Complex.I) with hZ
  have hinc : ∀ s t : ℝ≥0, (fun ω => Z t ω - Z s ω) =
      (fun p : ℝ × ℝ => (p.1 : ℂ) + (p.2 : ℂ) * Complex.I) ∘
        (fun ω : Ω₀ × Ω₀ => (B t ω.1 - B s ω.1, B t ω.2 - B s ω.2)) := by
    intro s t; funext ω; simp only [hZ, Function.comp_apply]; push_cast; ring
  have hemb : Measurable (fun p : ℝ × ℝ => (p.1 : ℂ) + (p.2 : ℂ) * Complex.I) := by fun_prop
  refine ⟨Ω₀ × Ω₀, inferInstance, P₀.prod P₀, PlanarBM.pastFiltration B hBm, Z,
    ⟨fun t => ?_, fun ω => ?_, fun s t hst => ?_, fun s t hst => ?_⟩, fun ω => ?_⟩
  · have hg : Measurable (fun p : (Iic t → ℝ) × (Iic t → ℝ) =>
        z + ((p.1 ⟨t, Set.mem_Iic.2 le_rfl⟩ : ℂ) + (p.2 ⟨t, Set.mem_Iic.2 le_rfl⟩ : ℂ) * Complex.I)) := by
      fun_prop
    exact hg.comp (Measurable.of_comap_le le_rfl)
  · exact continuous_const.add ((Complex.continuous_ofReal.comp (hBc ω.1)).add
      ((Complex.continuous_ofReal.comp (hBc ω.2)).mul continuous_const))
  · set A : Ω₀ → ℝ := fun ω => B t ω - B s ω with hA
    set C : Ω₀ → (Iic s → ℝ) := fun ω r => B r ω with hC
    have hAm : Measurable A := (hBm t).sub (hBm s)
    have hCm : Measurable C := measurable_pi_iff.2 fun r => hBm r
    have hkey : A = (fun f : ℝ≥0 → ℝ => f (t - s)) ∘ (fun ω u => B (s + u) ω - B s ω) := by
      funext ω; simp [hA, add_tsub_cancel_of_le hst]
    have hAC : IndepFun A C P₀ := by
      rw [hkey]
      exact (hB.toIsPreBrownianReal.indepFun_shift s).comp (measurable_pi_apply _) measurable_id
    have hind := PlanarBM.indepFun_prod_prod hAm hCm hAC
    rw [IndepFun_iff_Indep] at hind
    have h1 : MeasurableSpace.comap (fun ω => Z t ω - Z s ω) inferInstance ≤
        MeasurableSpace.comap (fun ω : Ω₀ × Ω₀ => (A ω.1, A ω.2)) inferInstance := by
      rw [hinc s t]
      exact (hemb.comp (Measurable.of_comap_le le_rfl)).comap_le
    exact indep_of_indep_of_le_left hind h1
  · have hlaw : P₀.map (fun ω => B t ω - B s ω) = gaussianReal 0 (t - s) := by
      have h := (hB.toIsPreBrownianReal.hasLaw_sub t s).map_eq
      have h0 : (0 : ℝ) ≤ (t : ℝ) - s := sub_nonneg.2 (NNReal.coe_le_coe.2 hst)
      have hd : nndist t.1 s.1 = t - s := by
        ext
        simp only [coe_nndist, NNReal.val_eq_coe, Real.dist_eq, NNReal.coe_sub hst]
        exact abs_of_nonneg h0
      rw [hd] at h
      exact h
    have hAm : Measurable fun ω => B t ω - B s ω := (hBm t).sub (hBm s)
    rw [hinc s t, ← Measure.map_map hemb (by fun_prop)]
    have hpm : (fun ω : Ω₀ × Ω₀ => (B t ω.1 - B s ω.1, B t ω.2 - B s ω.2))
        = Prod.map (fun ω => B t ω - B s ω) (fun ω => B t ω - B s ω) := rfl
    rw [hpm, ← Measure.map_prod_map _ _ hAm hAm, hlaw, planarGaussian]
    congr 1
    funext p
    apply Complex.ext <;> simp [Complex.measurableEquivRealProd_symm_apply]
  · simp [hZ, hB0]

end InteractingSLE
