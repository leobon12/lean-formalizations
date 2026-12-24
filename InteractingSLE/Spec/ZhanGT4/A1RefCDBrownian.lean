import InteractingSLE.Frozen.Spec.IsFilteredBrownianReal
import Mathlib.Data.Finset.Max

/-!
# Gaussian increments on the A.1 reference space

An adapted continuous process starting at zero, with Gaussian increments independent
of the past, is a Brownian motion of the given filtration. No SLE trace theorem is used.
-/

set_option autoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal

namespace InteractingSLE.ZhanGT4.A1RefCD

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
  {𝓖 : Filtration ℝ≥0 mΩ} {B : ℝ≥0 → Ω → ℝ}

/-- Independence from the past implies joint independence of successive increments. -/
theorem hasIndepIncrements_of_indep_past [IsProbabilityMeasure P]
    (ha : Adapted 𝓖 B)
    (hi : ∀ s t : ℝ≥0, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω => B t ω - B s ω) inferInstance) (𝓖 s) P) :
    HasIndepIncrements B P := by
  intro n t ht
  rw [iIndepFun_iff]
  intro S
  induction S using Finset.induction_on_max with
  | empty =>
    intro A hA
    simp only [Finset.notMem_empty, iInter_of_empty, iInter_univ, Finset.prod_empty, measure_univ]
  | insert i S hlt ih =>
    intro A hA
    have hiS : i ∉ S := fun h => (lt_irrefl i) (hlt i h)
    have hprev : MeasurableSet[𝓖 (t i.castSucc)] (⋂ j ∈ S, A j) := by
      apply MeasurableSet.biInter (Set.to_countable _) fun j hj => ?_
      obtain ⟨C, hC, he⟩ := hA j (Finset.mem_insert_of_mem hj)
      rw [← he]
      have hji : j.succ ≤ i.castSucc := by simpa using hlt j hj
      exact ((ha (t j.succ)).mono (𝓖.mono (ht hji)) le_rfl |>.sub
        ((ha (t j.castSucc)).mono (𝓖.mono (ht (Fin.castSucc_le_succ j |>.trans hji))) le_rfl)) hC
    have hset : (⋂ j ∈ insert i S, A j) = A i ∩ ⋂ j ∈ S, A j := by
      ext ω
      simp only [mem_iInter, Finset.mem_insert, mem_inter_iff, forall_eq_or_imp]
    rw [hset, Finset.prod_insert hiS]
    rw [(Indep_iff _ _ _).1 (hi _ _ (ht (Fin.castSucc_le_succ i))) _ _
      (hA i (Finset.mem_insert_self _ _)) hprev]
    rw [ih (fun j hj => hA j (Finset.mem_insert_of_mem hj))]

/-- The Gaussian-increment characterization in the project's filtered Brownian API. -/
theorem isFilteredBrownianReal_of_gaussian_increments [IsProbabilityMeasure P]
    (ha : Adapted 𝓖 B) (h0 : ∀ᵐ ω ∂P, B 0 ω = 0)
    (hc : ∀ᵐ ω ∂P, Continuous (B · ω))
    (hlaw : ∀ s t : ℝ≥0, s ≤ t →
      HasLaw (fun ω => B t ω - B s ω) (gaussianReal 0 (t - s)) P)
    (hi : ∀ s t : ℝ≥0, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω => B t ω - B s ω) inferInstance) (𝓖 s) P) :
    IsFilteredBrownianReal 𝓖 B P := by
  refine ⟨⟨HasIndepIncrements.isPreBrownianReal_of_hasLaw ?_
    (hasIndepIncrements_of_indep_past ha hi), hc⟩, ha, hi⟩
  intro t
  have h := hlaw 0 t (zero_le : 0 ≤ t)
  have he : (fun ω => B t ω - B 0 ω) =ᵐ[P] B t := by
    filter_upwards [h0] with ω hω
    simp only [hω, sub_zero]
  simpa only [tsub_zero] using h.congr he.symm

end InteractingSLE.ZhanGT4.A1RefCD
