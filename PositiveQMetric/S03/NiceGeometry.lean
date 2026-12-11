import PositiveQMetric.S03.Routing
import HigherDimLQGMetric.DGZ.Sec41Config

/-!
# SV-03.7: nice sites and the common successive component

The nice-site predicate is the literal integer-coordinate form of paper
§3, text lines 787–792: all fine sites within six fine units of `2v`
are good. Coarse nearest-neighbor edges subdivide into two fine edges.
No probability or independence assumptions enter these deterministic facts.
-/

noncomputable section

namespace PositiveQMetric

open Set Relation HigherDimLFPP HigherDimLFPP.Perc
open HigherDimLQGMetric.DGZ

variable {d : ℕ}

/-- The literal two-mesh niceness predicate in SV-03.7, paper lines 787–792.
The sets are the already modified coarse and finer good configurations. -/
def NiceSitesOf (Good Fine : Set (Zd d)) : Set (Zd d) :=
  {v | v ∈ Good ∧ ∀ w, WithinInf 6 w (2 • v) → w ∈ Fine}

/-- Every nice site is coarse-good. -/
theorem niceSitesOf_subset (Good Fine : Set (Zd d)) : NiceSitesOf Good Fine ⊆ Good :=
  fun _ hv => hv.1

/-- The image of a nice coarse site is finer-good. -/
theorem two_smul_mem_fine_of_nice {Good Fine : Set (Zd d)} {v : Zd d}
    (hv : v ∈ NiceSitesOf Good Fine) : 2 • v ∈ Fine :=
  hv.2 _ (withinInf_refl (by norm_num) _)

/-- The midpoint of a nice coarse edge is finer-good. -/
theorem midpoint_mem_fine_of_nice {Good Fine : Set (Zd d)} {v w : Zd d}
    (hv : v ∈ NiceSitesOf Good Fine) (hvw : LAdj v w) : v + w ∈ Fine := by
  refine hv.2 _ fun i => ?_
  have hh := hvw.withinInf i
  rw [abs_le] at hh
  rw [Pi.add_apply, two_smul_apply, abs_le]
  omega

/-- Subdivide any nice path at midpoints, obtaining a path in the fine
configuration. This directly reuses the library's dyadic refinement. -/
theorem nice_path_refinement {Good Fine : Set (Zd d)} {v w : Zd d}
    (h : ReflTransGen (StepIn (NiceSitesOf Good Fine) LAdj) v w) :
    ReflTransGen (StepIn Fine LAdj) (2 • v) (2 • w) :=
  reflTransGen_two_smul (fun _ hv => two_smul_mem_fine_of_nice hv)
    (fun _ _ hv _ hadj => midpoint_mem_fine_of_nice hv hadj) h

/-- Infinite-cluster membership is monotone in the good configuration. -/
theorem infCluster_mono {Good Fine : Set (Zd d)} (h : Good ⊆ Fine) :
    infCluster Good ⊆ infCluster Fine := by
  intro v hv
  exact ⟨h hv.1, fun R => by
    obtain ⟨w, hw, hvw⟩ := hv.2 R
    exact ⟨w, hw, reflTransGen_stepIn_mono h hvw⟩⟩

/-- The infinite nice component is in the infinite coarse good component,
as asserted at paper lines 790–792. No cluster-size condition is needed. -/
theorem nice_infCluster_coarse (Good Fine : Set (Zd d)) :
    infCluster (NiceSitesOf Good Fine) ⊆ infCluster Good :=
  infCluster_mono (niceSitesOf_subset Good Fine)

/-- The infinite nice component is in the infinite finer good component
under the physical dyadic identification `v ↦ 2v` (paper lines 790–792).
No small-cluster condition or independence between levels is needed. -/
theorem nice_infCluster_fine {Good Fine : Set (Zd d)} {v : Zd d}
    (hv : v ∈ infCluster (NiceSitesOf Good Fine)) :
    2 • v ∈ infCluster Fine := by
  refine ⟨two_smul_mem_fine_of_nice hv.1, fun R => ?_⟩
  obtain ⟨w, hw, hvw⟩ := hv.2 (max R 0)
  refine ⟨2 • w, ?_, nice_path_refinement hvw⟩
  intro hbound
  apply hw
  intro i
  have hh := hbound i
  simp only [two_smul_apply, Pi.zero_apply, sub_zero] at hh ⊢
  rw [abs_le] at hh ⊢
  omega

/-- Finitely many coarse and fine bad sites give finitely many nonnice
sites. The enlargement is fixed before any outcome is inspected. -/
theorem niceSitesOf_compl_finite {Good Fine : Set (Zd d)}
    (hGood : Goodᶜ.Finite) (hFine : Fineᶜ.Finite) :
    (NiceSitesOf Good Fine)ᶜ.Finite := by
  obtain ⟨R, hR⟩ := exists_forall_withinInf_of_finite hGood
  obtain ⟨T, hT⟩ := exists_forall_withinInf_of_finite hFine
  apply finite_of_forall_withinInf (R' := max R (T + 6))
  intro v hv
  by_cases hvg : v ∈ Good
  · have hw : ∃ w, WithinInf 6 w (2 • v) ∧ w ∉ Fine := by
      by_contra h
      apply hv
      refine ⟨hvg, fun w hw => ?_⟩
      by_contra hwf
      exact h ⟨w, hw, hwf⟩
    obtain ⟨w, hwv, hwf⟩ := hw
    intro i
    have hw' := hT w hwf i
    have hv' := hwv i
    simp only [two_smul_apply, Pi.zero_apply, sub_zero] at hw' hv' ⊢
    rw [abs_le] at hw' hv' ⊢
    omega
  · exact (hR v hvg).mono (le_max_left _ _)

/-- On every outcome with finite exterior modification, the infinite nice
component exists and is infinite; its coarse and fine images lie in the
two successive infinite good components. -/
theorem nice_common_infinite_component (hd : 3 ≤ d) {Good Fine : Set (Zd d)}
    (hGood : Goodᶜ.Finite) (hFine : Fineᶜ.Finite) :
    IsOpenCluster (NiceSitesOf Good Fine) (infCluster (NiceSitesOf Good Fine)) ∧
      (infCluster (NiceSitesOf Good Fine)).Infinite ∧
      infCluster (NiceSitesOf Good Fine) ⊆ infCluster Good ∧
      ∀ v ∈ infCluster (NiceSitesOf Good Fine), 2 • v ∈ infCluster Fine := by
  have hh := unique_infinite_good_component hd (niceSitesOf_compl_finite hGood hFine)
  exact ⟨hh.1, hh.2.1, nice_infCluster_coarse Good Fine,
    fun _ hv => nice_infCluster_fine hv⟩

end PositiveQMetric
