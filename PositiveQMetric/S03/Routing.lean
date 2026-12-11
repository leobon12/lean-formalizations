import HigherDimLQGMetric.DGZ.Sec41Lemma41
import HigherDimLQGMetric.DGZ.Shell
import HigherDimLQGMetric.DGZ.ChainLink
import Mathlib.Topology.Connected.LocallyConnected

/-!
# SV-03.5: the infinite good component and local lattice routing

This module formalizes the deterministic assertions of paper Lemma 3.2,
text lines 698–768. It reuses the deterministic free-site and path-surgery
results of HigherDimLQGMetric; no field or exponent assumptions occur.
-/

noncomputable section

namespace PositiveQMetric

open Set Relation HigherDimLFPP HigherDimLFPP.Perc
open HigherDimLFPP.DGZ (latPt obox cbox)
open HigherDimLQGMetric.DGZ

variable {d : ℕ}

/-- Lemma 3.2: a finite bad set gives exactly one infinite good component. -/
theorem unique_infinite_good_component (hd : 3 ≤ d) {Good : Set (Zd d)}
    (hf : Goodᶜ.Finite) :
    IsOpenCluster Good (infCluster Good) ∧ (infCluster Good).Infinite ∧
      ∀ K, IsOpenCluster Good K → K.Infinite → K = infCluster Good := by
  obtain ⟨R, hR⟩ := exists_forall_withinInf_of_finite hf
  exact ⟨isOpenCluster_infCluster (by omega) hR,
    infinite_infCluster (by omega) hR,
    fun _ hK hi => eq_infCluster_of_infinite (by omega) hR hK hi⟩

/-- Lemma 3.2: every site is at lattice maximum distance at most `D+1`
from the infinite good component. -/
theorem infinite_good_component_dense (hd : 3 ≤ d) {Good : Set (Zd d)}
    (hf : Goodᶜ.Finite) {D : ℕ} (hs : SmallClusters Good D) (x : Zd d) :
    ∃ y ∈ infCluster Good, WithinInf ((D : ℤ) + 1) y x := by
  obtain ⟨R, hR⟩ := exists_forall_withinInf_of_finite hf
  obtain ⟨y, hnear, hy⟩ := holeLemma d (by omega) Good D hs x
  exact ⟨y, (infCluster_eq_freeSite (by omega) hR hs).symm ▸ hy, hnear⟩

/-- Lemma 3.2: endpoint-joining paths in an arbitrary open set suffice;
the open set need not be connected. The returned route is simple, so it
can subsequently be counted by a containing finite box. -/
theorem good_route_near (hd : 3 ≤ d) {Good : Set (Zd d)} (hf : Goodᶜ.Finite)
    {D : ℕ} (hs : SmallClusters Good D) {s : ℝ} (hsp : 0 < s)
    {V : Set (Rd d)} (hVo : IsOpen V) {u v : Zd d}
    (hu : u ∈ infCluster Good) (hv : v ∈ infCluster Good)
    (hjoin : JoinedIn V (latPt s u) (latPt s v)) :
    ∃ γ : List (Zd d), γ.Nodup ∧ γ.IsChain LAdj ∧ γ.head? = some u ∧
      γ.getLast? = some v ∧ ∀ z ∈ γ, z ∈ Good ∧
        ∃ w ∈ V, latPt s z ∈ obox w (((D : ℝ) + 2) * s) := by
  obtain ⟨R, hR⟩ := exists_forall_withinInf_of_finite hf
  let U := connectedComponentIn V (latPt s u)
  have huU : latPt s u ∈ U := mem_connectedComponentIn hjoin.source_mem
  have hvU : latPt s v ∈ U := by
    exact (isConnected_range hjoin.somePath.continuous).isPreconnected.subset_connectedComponentIn
      hjoin.somePath.source_mem_range (Set.range_subset_iff.mpr hjoin.somePath_mem)
      hjoin.somePath.target_mem_range
  obtain ⟨γ, hnd, hch, hhead, hlast, hmem⟩ := exists_path_near_of_mem_infCluster
    (by omega) hR hs hsp hVo.connectedComponentIn
    (isConnected_connectedComponentIn_iff.mpr hjoin.source_mem) hu hv huU hvU
  refine ⟨γ, hnd, hch, hhead, hlast, fun z hz => ?_⟩
  obtain ⟨hgood, w, hw, hzw⟩ := hmem z hz
  exact ⟨hgood, w, connectedComponentIn_subset V (latPt s u) hw, hzw⟩

/-- The real-diameter formulation in Lemma 3.2 implies the library's integer
`SmallClusters` condition, with `D = ceil L`. -/
theorem smallClusters_of_bad_diameter {Good : Set (Zd d)} (hf : Goodᶜ.Finite)
    {L : ℝ} (hdiam : ∀ C, IsClosedCluster Good C →
      ∀ x ∈ C, ∀ y ∈ C, ∀ i, |(x i : ℝ) - (y i : ℝ)| ≤ L) :
    SmallClusters Good ⌈L⌉₊ := by
  obtain ⟨R, hR⟩ := exists_forall_withinInf_of_finite hf
  intro C hC
  refine ⟨⟨R, fun x hx => hR x (hC.2.1 hx)⟩, fun x hx y hy i => ?_⟩
  have hh := (hdiam C hC x hx y hy i).trans (Nat.le_ceil L)
  exact_mod_cast hh

/-- Free surgery on the coordinate hull gives a simple route, together
with the actual witnesses needed to control its location and its size.
This is the finite-box assertion of Lemma 3.2 (SV-03.5). -/
theorem free_route_in_hull {Good : Set (Zd d)} {D L : ℕ}
    (hs : SmallClusters Good D) {u v : Zd d}
    (hu : FreeSite Good u) (hv : FreeSite Good v) (huv : WithinInf (L : ℤ) u v) :
    ∃ γ : List (Zd d), γ.Nodup ∧ γ.IsChain LAdj ∧ γ.head? = some u ∧
      γ.getLast? = some v ∧ γ.length ≤ (2 * (L + D + 1) + 1) ^ d ∧
      ∀ z ∈ γ, z ∈ Good ∧ ∃ x : Zd d,
        (∀ i, min (u i) (v i) ≤ x i ∧ x i ≤ max (u i) (v i)) ∧
          WithinInf ((D : ℤ) + 1) z x := by
  classical
  let hull : Set (Zd d) := {z | ∀ i, min (u i) (v i) ≤ z i ∧ z i ≤ max (u i) (v i)}
  have huh : u ∈ hull := fun i => ⟨min_le_left _ _, le_max_left _ _⟩
  obtain ⟨γ, hγ, hγh, hγl, hγS⟩ := exists_lAdj_chain_of_reflTransGen huh
    (reflTransGen_of_forall_between (S := hull) fun z hz => hz)
  have hsurg := freeSurgery d Good D hs γ u v hγ hγh hγl hu hv
  let T : Set (Zd d) := {z | z ∈ Good ∧ ∃ x ∈ γ, WithinInf ((D : ℤ) + 1) z x}
  have huT : u ∈ T :=
    ⟨hu.1, u, List.mem_of_mem_head? hγh, withinInf_refl (by positivity) u⟩
  obtain ⟨l, hnd, hch, hlh, hll, hlT⟩ :=
    HigherDimLFPP.DGZ.exists_nodup_isChain_of_reflTransGen huT hsurg
  have hTint : ∀ z ∈ T, WithinInf ((L + D + 1 : ℕ) : ℤ) z u := by
    rintro z ⟨-, x, hxγ, hzx⟩ i
    have hx := hγS x hxγ i
    have hxu : |x i - u i| ≤ (L : ℤ) := by
      have hvu := huv i
      rw [abs_le] at hvu ⊢
      rcases le_total (u i) (v i) with h | h
      · rw [min_eq_left h, max_eq_right h] at hx
        omega
      · rw [min_eq_right h, max_eq_left h] at hx
        omega
    have hzx' := hzx i
    rw [abs_le] at hxu hzx' ⊢
    push_cast
    omega
  refine ⟨l, hnd, hch, hlh, hll, ?_, ?_⟩
  · rw [← List.toFinset_card_of_nodup hnd, ← card_boxF u (L + D + 1)]
    refine Finset.card_le_card fun z hz => ?_
    exact mem_boxF.mpr (hTint z (hlT z (List.mem_toFinset.mp hz)))
  · intro z hz
    obtain ⟨hgood, x, hxγ, hzx⟩ := hlT z hz
    exact ⟨hgood, x, hγS x hxγ, hzx⟩

/-- The finite route has controlled physical location and all of its paid
edge cubes have a deterministic containing cube. The number of edges is
at most the stated vertex bound. Paper Lemma 3.2, lines 755–768. -/
theorem good_route_box (hd : 3 ≤ d) {Good : Set (Zd d)} (hf : Goodᶜ.Finite)
    {D L : ℕ} (hs : SmallClusters Good D) {s : ℝ} (hsp : 0 < s)
    {u v : Zd d} (hu : u ∈ infCluster Good) (hv : v ∈ infCluster Good)
    (huv : WithinInf (L : ℤ) u v) {w : Rd d} {B : ℝ}
    (huB : latPt s u ∈ cbox w B) (hvB : latPt s v ∈ cbox w B) :
    ∃ γ : List (Zd d), γ.Nodup ∧ γ.IsChain LAdj ∧ γ.head? = some u ∧
      γ.getLast? = some v ∧ γ.length ≤ (2 * (L + D + 1) + 1) ^ d ∧
      ∀ z ∈ γ, z ∈ Good ∧ latPt s z ∈ cbox w (B + ((D : ℝ) + 1) * s) ∧
        obox (latPt s z) (2 * s) ⊆ obox w (B + ((D : ℝ) + 3) * s) := by
  obtain ⟨R, hR⟩ := exists_forall_withinInf_of_finite hf
  have hfree := infCluster_eq_freeSite (by omega) hR hs
  have hu' : FreeSite Good u := by rwa [hfree] at hu
  have hv' : FreeSite Good v := by rwa [hfree] at hv
  obtain ⟨γ, hnd, hch, hhead, hlast, hlen, hmem⟩ := free_route_in_hull hs hu' hv' huv
  refine ⟨γ, hnd, hch, hhead, hlast, hlen, fun z hz => ?_⟩
  obtain ⟨hgood, x, hx, hzx⟩ := hmem z hz
  have hxB : latPt s x ∈ cbox w B := by
    intro i
    have hxmin : min (latPt s u i) (latPt s v i) ≤ latPt s x i := by
      simp only [HigherDimLFPP.DGZ.latPt_apply]
      have hx' : min (u i : ℝ) (v i : ℝ) ≤ (x i : ℝ) := by exact_mod_cast (hx i).1
      rw [← mul_min_of_nonneg (u i : ℝ) (v i : ℝ) hsp.le]
      exact mul_le_mul_of_nonneg_left hx' hsp.le
    have hxmax : latPt s x i ≤ max (latPt s u i) (latPt s v i) := by
      simp only [HigherDimLFPP.DGZ.latPt_apply]
      have hx' : (x i : ℝ) ≤ max (u i : ℝ) (v i : ℝ) := by exact_mod_cast (hx i).2
      rw [← mul_max_of_nonneg (u i : ℝ) (v i : ℝ) hsp.le]
      exact mul_le_mul_of_nonneg_left hx' hsp.le
    have hulo := (abs_le.mp (huB i)).1
    have huhi := (abs_le.mp (huB i)).2
    have hvlo := (abs_le.mp (hvB i)).1
    have hvhi := (abs_le.mp (hvB i)).2
    rw [abs_le]
    constructor
    · have hh : w i - B ≤ min (latPt s u i) (latPt s v i) := le_min (by linarith) (by linarith)
      linarith
    · have hh : max (latPt s u i) (latPt s v i) ≤ w i + B := max_le (by linarith) (by linarith)
      linarith
  have hzB : latPt s z ∈ cbox w (B + ((D : ℝ) + 1) * s) := by
    intro i
    have h1 := abs_latPt_sub_le_of_withinInf hsp.le hzx i
    have h2 := abs_sub_le (latPt s z i) (latPt s x i) (w i)
    have h3 := hxB i
    push_cast at h1
    nlinarith
  refine ⟨hgood, hzB, fun y hy i => ?_⟩
  have h1 := hy i
  have h2 := hzB i
  have h3 := abs_sub_le (y i) (latPt s z i) (w i)
  nlinarith

end PositiveQMetric
