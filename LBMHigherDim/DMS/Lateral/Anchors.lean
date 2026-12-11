import LBMHigherDim.DMS.Lateral.ConeLaw
import Mathlib

/-!
# The support anchors of `Prototype/DMS.lean` (Lemma L4.4a, Lemma L5B.20 (a)–(e)), proved

Each primed theorem has exactly the type of its prototype (checked by the `example`s at the end):
* `ae_tendstoUniformlyOn_sphereAvgSeq_lgf'` (Lemma L4.4a), `regularFieldSet_spec'` (L5B.20(a)),
  `radialDist_add_mem_regularFieldSet'` (L5B.20(b)), `ae_mem_regularFieldSet'` (L5B.20(c)), `coneLaw_regularFieldSet'`
  (L5B.20(d)), `isAlphaQuantumCone_of_map_eq'` (L5B.20(e)).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Filter Topology Set

namespace LBMHigherDim

open HigherDimLQGMetric
open HigherDimLFPP (Rd)
open DMS.Lateral

universe u

variable {d : ℕ}

/-- **Lemma L4.4a** (prototype `ae_tendstoUniformlyOn_sphereAvgSeq_lgf`). -/
theorem ae_tendstoUniformlyOn_sphereAvgSeq_lgf' {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {h : Ω → DistRd d} (hd : 2 ≤ d) (hh : IsWholeSpaceLGF h P) :
    ∀ᵐ ω ∂P, ∀ K : Set (ℝ × Rd d), IsCompact K → K ⊆ Set.Ioi (0 : ℝ) ×ˢ Set.univ →
      TendstoUniformlyOn (fun (n : ℕ) (p : ℝ × Rd d) => Copy.sphereAvgSeq (h ω) p.1 p.2 n)
        (fun p => sphereAvg (h ω) p.1 p.2) atTop K :=
  ae_tendstoUniformlyOn_sphereAvgSeq_lgf_aux hd hh

/-- **Lemma L5B.20(a)** (prototype `regularFieldSet_spec`). -/
theorem regularFieldSet_spec' (_hd : 2 ≤ d) (β : ℝ) :
    MeasurableSet (regularFieldSet d) ∧
    (∀ g ∈ regularFieldSet d, ∀ g' ∈ regularFieldSet d, g + g' ∈ regularFieldSet d) ∧
    (∀ g ∈ regularFieldSet d, ∀ c : ℝ, c • g ∈ regularFieldSet d) ∧
    (∀ g ∈ regularFieldSet d, (∀ r : ℝ, 0 < r → Tendsto (fun n => Copy.sphereAvgSeq g r 0 n) atTop (𝓝 (sphereAvg g r 0))) ∧
      ContinuousOn (fun r => sphereAvg g r 0) (Set.Ioi 0) ∧ Continuous (GMCTilings.radialProfile g)) ∧
    ∃ T : DistRd d → C(ℝ, ℝ), Measurable T ∧ ∀ g ∈ regularFieldSet d, T g = GMCTilings.conePath β g :=
  ⟨measurableSet_regularFieldSet, fun _ hg _ hg' => add_mem_regularFieldSet hg hg',
    fun _ hg c => smul_mem_regularFieldSet hg c,
    fun _ hg => ⟨fun _ hr => tendsto_of_mem_regularFieldSet hg hr, continuousOn_sphereAvg_of_mem hg,
      continuous_radialProfile_of_mem hg⟩, exists_measurable_conePath_of_regular β⟩

/-- **Lemma L5B.20(b)** (prototype `radialDist_add_mem_regularFieldSet`). -/
theorem radialDist_add_mem_regularFieldSet' (hd : 2 ≤ d) (β : ℝ) {ω : C(ℝ, ℝ)} (hω : IsSublinearPath ω)
    {g : DistRd d} (hg : g ∈ regularFieldSet d) :
    Copy.radialDist β ω + g ∈ regularFieldSet d ∧ ∀ r : ℝ, 0 < r →
      sphereAvg (Copy.radialDist β ω + g) r 0 = ω (-Real.log r) - β * Real.log r + sphereAvg g r 0 :=
  radialDist_add_mem_regularFieldSet_aux (by omega) β (isSublinear_of_isSublinearPath hω) hg

/-- **Lemma L5B.20(c)** (prototype `ae_mem_regularFieldSet`). -/
theorem ae_mem_regularFieldSet' {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {h : Ω → DistRd d} (hd : 2 ≤ d) (hh : IsWholeSpaceLGF h P) :
    ∀ᵐ ω ∂P, h ω ∈ regularFieldSet d ∧ GMCTilings.sphericalPart (h ω) ∈ regularFieldSet d ∧
      ∀ r : ℝ, 0 < r → sphereAvg (GMCTilings.sphericalPart (h ω)) r 0 = 0 :=
  ae_mem_regularFieldSet_aux hd hh

/-- **Lemma L5B.20(d)** (prototype `coneLaw_regularFieldSet`). -/
theorem coneLaw_regularFieldSet' (hd : 2 ≤ d) (β : ℝ) {κ : ℝ} (hκ : 0 < κ) :
    ((GMCTilings.coneRadialLaw d κ).prod (GMCTilings.sphericalLaw d)).map (Copy.coneMap β) (regularFieldSet d)ᶜ = 0 :=
  coneLaw_regularFieldSet_aux hd β hκ

/-- **Lemma L5B.20(e)** (prototype `isAlphaQuantumCone_of_map_eq`; law ⇒ predicate, every `d ≥ 2`). -/
theorem isAlphaQuantumCone_of_map_eq' (hd : 2 ≤ d) (β : ℝ) {κ : ℝ} (hκ : 0 < κ) {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {h : Ω → DistRd d} (hm : Measurable h)
    (hlaw : P.map h = ((GMCTilings.coneRadialLaw d κ).prod (GMCTilings.sphericalLaw d)).map (Copy.coneMap β)) :
    GMCTilings.IsAlphaQuantumCone d β κ h P :=
  isAlphaQuantumCone_of_map_eq_aux hd β hκ hm hlaw

-- (LBM-FROZEN2, switch to the frozen layer: an `example`, an `example`, an `example`, an `example`, an `example`, an `example` moved to `LBMHigherDim/Audit/Statements.lean`; they name frozen theorem anchors, which no library module sees)

end LBMHigherDim
