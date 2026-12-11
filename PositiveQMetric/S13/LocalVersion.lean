import PositiveQMetric.Appendix.A78
import Mathlib.MeasureTheory.Constructions.Polish.Basic

/-!
# Measurable local versions from fiberwise determination

Blueprint SV-13.11, paper Lemma 13.1, text lines 2813–2816; Appendix A.8.
The local distance coordinates need not form an ambient lower-semicontinuous
internal metric. Instead, a Borel global observable which is constant on the
local-field fibers of a conull Borel set has a locally measurable version.
-/

set_option autoImplicit false
noncomputable section
open Set MeasureTheory

namespace PositiveQMetric.S13

/-- A.8 supplies a Borel representative of a fiber-determined observable
under any fixed finite law. The conclusion uses the local comap sigma field. -/
theorem local_version_of_fiber_const {A B C : Type*}
    [MeasurableSpace A] [StandardBorelSpace A] [Nonempty A]
    [MeasurableSpace B] [StandardBorelSpace B]
    [MeasurableSpace C] (μ : Measure A) [IsFiniteMeasure μ]
    (r : A → B) (hr : Measurable r) (f : A → C) (hf : Measurable f)
    {S : Set A} (hS : MeasurableSet S) (hconull : ∀ᵐ a ∂μ, a ∈ S)
    (hconst : ∀ a ∈ S, ∀ a' ∈ S, r a = r a' → f a = f a') :
    ∃ Y : A → C, Measurable[MeasurableSpace.comap r inferInstance] Y ∧ Y =ᵐ[μ] f := by
  let := upgradeStandardBorel A
  let := upgradeStandardBorel B
  let R : Set (B × A) := {p | p.2 ∈ S ∧ r p.2 = p.1}
  have hR : MeasurableSet R := (hS.preimage measurable_snd).inter
    (measurableSet_eq_fun (hr.comp measurable_snd) measurable_fst)
  obtain ⟨s, hs, hselect⟩ := Appendix.lemmaA8_selection_borel_version hR.analyticSet (μ.map r)
  refine ⟨f ∘ s ∘ r, hf.comp (hs.comp (measurable_iff_comap_le.mpr le_rfl)), ?_⟩
  have hsel := ae_of_ae_map hr.aemeasurable hselect
  filter_upwards [hconull, hsel] with a ha hsel
  have hmem : r a ∈ Prod.fst '' R := ⟨(r a, a), ⟨ha, rfl⟩, rfl⟩
  have hsa := hsel hmem
  exact hconst (s (r a)) hsa.1 a ha hsa.2

end PositiveQMetric.S13

#print axioms PositiveQMetric.S13.local_version_of_fiber_const
