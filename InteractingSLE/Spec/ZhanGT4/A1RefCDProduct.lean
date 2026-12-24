import InteractingSLE.Spec.ZhanGT4.A1RefCDGlue
import BrownianMotion.Gaussian.BrownianMotion

/-!
# The independent Brownian factor and the reference gluing filtration

The filtration is exactly the initial σ-algebra together with the masked image noise
and the independent auxiliary noise observed up to the current time. The only image
input is its conditional Brownian law on the live event; the independent factor and
the Brownian filling are constructed here.
-/

set_option autoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Classical
open scoped NNReal ENNReal

namespace InteractingSLE.ZhanGT4.A1RefCD

open WholeField
open InteractingSLE.Restart.StoppedCont

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
  {Ωβ : Type*} {mβ : MeasurableSpace Ωβ} {ν : Measure Ωβ}

/-- Adapter from the vendored natural-filtration Brownian theorem. -/
theorem isFilteredBrownianReal_natural {B : ℝ≥0 → Ω → ℝ} (hB : IsBrownianReal B P)
    (hm : ∀ t, Measurable (B t)) :
    IsFilteredBrownianReal (Filtration.natural B (fun t => (hm t).stronglyMeasurable)) B P := by
  have h := hB.toIsPreBrownianReal.isFilteredPreBrownian hm
  exact ⟨hB, fun t => (h.stronglyAdapted t).measurable, h.indep⟩

/-- Conditioning on a first-factor event commutes with adding independent noise. -/
theorem cond_prod_fst [IsProbabilityMeasure P] [IsProbabilityMeasure ν] (F : Set Ω) :
    (P.prod ν)[|Prod.fst ⁻¹' F] = (P[|F]).prod ν := by
  have he : (P.prod ν) (Prod.fst ⁻¹' F) = P F := by
    rw [← prod_univ, Measure.prod_prod, measure_univ, mul_one]
  rw [ProbabilityTheory.cond, ProbabilityTheory.cond, he, Measure.prod_smul_left,
    Measure.restrict_prod_eq_prod_univ, prod_univ]

/-- Gluing on a product space: the auxiliary Brownian motion is an independent second factor. -/
theorem isFilteredBrownianReal_glue_prod [IsProbabilityMeasure P] [IsProbabilityMeasure ν]
    {𝓗 : Filtration ℝ≥0 mΩ} {𝓑 : Filtration ℝ≥0 mβ}
    {X : ℝ≥0 → Ω → ℝ} {β : ℝ≥0 → Ωβ → ℝ} {F : Set Ω}
    (hF : MeasurableSet[𝓗 0] F)
    (ha : Adapted 𝓗 (fun t ω => if ω ∈ F then X t ω else 0))
    (hX : P F ≠ 0 → IsFilteredBrownianReal 𝓗 X (P[|F]))
    (hβ : IsFilteredBrownianReal 𝓑 β ν) :
    IsFilteredBrownianReal (prodFiltration 𝓗 𝓑)
      (fun t z => if z.1 ∈ F then X t z.1 else β t z.2) (P.prod ν) := by
  have hF' : MeasurableSet[prodFiltration 𝓗 𝓑 0] (Prod.fst ⁻¹' F) :=
    comap_fst_le_prodFiltration 𝓗 𝓑 0 _ ⟨F, hF, rfl⟩
  apply isFilteredBrownianReal_glue hF'
  · intro t
    exact ((ha t).comp (comap_measurable Prod.fst)).mono
      (comap_fst_le_prodFiltration 𝓗 𝓑 t) le_rfl
  · exact isFilteredBrownianReal_prod_snd 𝓗 hβ
  · intro hpos
    have hFpos : P F ≠ 0 := by
      simpa only [← prod_univ, Measure.prod_prod, measure_univ, mul_one] using hpos
    have h := hX hFpos
    have := h.isProbabilityMeasure'
    rw [cond_prod_fst]
    exact isFilteredBrownianReal_prod_fst 𝓑 h

/-- The first-factor filtration records the initial information and the masked image noise. -/
def imageFiltration (𝓔 : MeasurableSpace Ω) (mΩ : MeasurableSpace Ω) (h𝓔 : 𝓔 ≤ mΩ) (F : Set Ω)
    (X : ℝ≥0 → Ω → ℝ)
    (hm : ∀ t, Measurable (fun ω => if ω ∈ F then X t ω else 0)) : Filtration ℝ≥0 mΩ :=
  Filtration.const ℝ≥0 𝓔 h𝓔 ⊔
    Filtration.natural (fun t ω => if ω ∈ F then X t ω else 0)
      (fun t => (hm t).stronglyMeasurable)

/-- The exact gluing filtration on the reference product space. -/
def referenceFiltration (𝓔 : MeasurableSpace Ω) (mΩ : MeasurableSpace Ω) (h𝓔 : 𝓔 ≤ mΩ) (F : Set Ω)
    (X : ℝ≥0 → Ω → ℝ) (β : ℝ≥0 → Ωβ → ℝ)
    (hmX : ∀ t, Measurable (fun ω => if ω ∈ F then X t ω else 0))
    (hmβ : ∀ t, Measurable (β t)) : Filtration ℝ≥0 (mΩ.prod mβ) :=
  prodFiltration (imageFiltration 𝓔 mΩ h𝓔 F X hmX)
    (Filtration.natural β (fun t => (hmβ t).stronglyMeasurable))

/-- The glued process is Brownian in the reference filtration and independent of initial data. -/
theorem reference_glue {𝓔 : MeasurableSpace Ω} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] [IsProbabilityMeasure ν]
    (h𝓔 : 𝓔 ≤ mΩ) {F : Set Ω}
    {X : ℝ≥0 → Ω → ℝ} {β : ℝ≥0 → Ωβ → ℝ}
    (hF : MeasurableSet[𝓔] F)
    (hmX : ∀ t, Measurable (fun ω => if ω ∈ F then X t ω else 0))
    (hmβ : ∀ t, Measurable (β t)) (hβ : IsBrownianReal β ν)
    (hX : P F ≠ 0 → IsFilteredBrownianReal (imageFiltration 𝓔 mΩ h𝓔 F X hmX) X (P[|F])) :
    let 𝓖 := referenceFiltration 𝓔 mΩ h𝓔 F X β hmX hmβ
    let B := fun t z => if z.1 ∈ F then X t z.1 else β t z.2
    IsFilteredBrownianReal 𝓖 B (P.prod ν) ∧
      Indep (𝓔.comap Prod.fst)
        (MeasurableSpace.comap (fun z t => B t z) MeasurableSpace.pi) (P.prod ν) := by
  dsimp only
  have hF' : MeasurableSet[imageFiltration 𝓔 mΩ h𝓔 F X hmX 0] F :=
    (le_sup_left : 𝓔 ≤ imageFiltration 𝓔 mΩ h𝓔 F X hmX 0) _ hF
  have ha : Adapted (imageFiltration 𝓔 mΩ h𝓔 F X hmX)
      (fun t ω => if ω ∈ F then X t ω else 0) := fun t =>
    ((Filtration.stronglyAdapted_natural (fun t => (hmX t).stronglyMeasurable) t).measurable).mono
      le_sup_right le_rfl
  have hb := isFilteredBrownianReal_glue_prod hF' ha hX (isFilteredBrownianReal_natural hβ hmβ)
  refine ⟨hb, indep_initial_path hb ?_⟩
  exact (MeasurableSpace.comap_mono (le_sup_left : 𝓔 ≤ imageFiltration 𝓔 mΩ h𝓔 F X hmX 0)).trans
    (comap_fst_le_prodFiltration (imageFiltration 𝓔 mΩ h𝓔 F X hmX)
      (Filtration.natural β (fun t => (hmβ t).stronglyMeasurable)) 0)

end InteractingSLE.ZhanGT4.A1RefCD
