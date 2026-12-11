import Mathlib.Topology.MetricSpace.Closeds
import Mathlib.Topology.Metrizable.CompletelyMetrizable
import Mathlib.MeasureTheory.Constructions.Polish.Basic

/-!
# Empty-inclusive compact arm hyperspaces

SV-17.4 and the deterministic limit part of SV-17.6, Lemma 13.21 of
`source/positive-q-metric-2026-11-16.pdf`, text lines 3728–3776.
The carrier is Mathlib's `Compacts A`, including its isolated empty element.
The metric is the Hausdorff extended distance; the Vietoris topology is unchanged.
These results apply to the compact arm/clock ambient space of SV-17.3.
-/

noncomputable section

open Set Filter TopologicalSpace
open scoped Topology

namespace PositiveQMetric

section CompactHyperspace

variable {A : Type*} [EMetricSpace A]

/-- SV-17.4: an open containment test holds eventually under hyperspace convergence. -/
theorem eventually_subset_of_compacts_tendsto
    {ι : Type*} {l : Filter ι} {Kn : ι → Compacts A} {K : Compacts A}
    (hK : Tendsto Kn l (𝓝 K)) {O : Set A} (hO : IsOpen O) (hKO : (K : Set A) ⊆ O) :
    ∀ᶠ n in l, (Kn n : Set A) ⊆ O :=
  hK.eventually ((Compacts.isOpen_subsets_of_isOpen hO).mem_nhds hKO)

/-- SV-17.4: convergence to the empty compact set forces eventual emptiness. -/
theorem eventually_empty_of_compacts_tendsto
    {ι : Type*} {l : Filter ι} {Kn : ι → Compacts A}
    (hK : Tendsto Kn l (𝓝 (⊥ : Compacts A))) :
    ∀ᶠ n in l, Kn n = ⊥ := by
  exact (hK.eventually (Compacts.isClopen_singleton_bot.isOpen.mem_nhds
    (Set.mem_singleton (⊥ : Compacts A)))).mono (fun _ hn => Set.mem_singleton_iff.mp hn)

/-- SV-17.4: a compact limit containing a point forces eventual nonempty sections. -/
theorem eventually_nonempty_of_compacts_tendsto
    {ι : Type*} {l : Filter ι} {Kn : ι → Compacts A} {K : Compacts A}
    (hK : Tendsto Kn l (𝓝 K)) {z : A} (hz : z ∈ K) :
    ∀ᶠ n in l, (Kn n : Set A).Nonempty := by
  have h := hK.eventually ((Compacts.isOpen_inter_nonempty_of_isOpen
    (α := A) isOpen_univ).mem_nhds ⟨z, hz, mem_univ _⟩)
  simpa only [Set.inter_univ] using h

/-- The joint distance-to-a-compact-set evaluation is continuous for the actual
Hausdorff topology, also at the empty set (where its value is infinity). -/
theorem continuous_infEDist_compacts :
    Continuous (fun p : A × Compacts A => Metric.infEDist p.1 (p.2 : Set A)) :=
  Closeds.continuous_infEDist.comp
    (continuous_fst.prodMk (Compacts.isometry_toCloseds.continuous.comp continuous_snd))

/-- SV-17.4: any convergent family of members has its limit in the limiting
compact. A subsequence is obtained by composing both convergence hypotheses. -/
theorem mem_of_compacts_tendsto
    {ι : Type*} {l : Filter ι} [l.NeBot]
    {Kn : ι → Compacts A} {K : Compacts A} {zn : ι → A} {z : A}
    (hK : Tendsto Kn l (𝓝 K)) (hz : Tendsto zn l (𝓝 z))
    (hmem : ∀ᶠ n in l, zn n ∈ Kn n) : z ∈ K := by
  have hinf := continuous_infEDist_compacts.continuousAt.tendsto.comp (hz.prodMk_nhds hK)
  have hzero : Tendsto (fun n => Metric.infEDist (zn n) (Kn n : Set A)) l (𝓝 0) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [hmem] with n hn
    exact (Metric.infEDist_zero_of_mem hn).symm
  exact (Metric.mem_iff_infEDist_zero_of_closed K.isCompact.isClosed).mpr
    (tendsto_nhds_unique hinf hzero)

/-- SV-17.4: every member of the limit has convergent approximants that belong
to the approximating compact sets eventually. No nonemptiness is assumed for
the finitely many earlier sets. -/
theorem exists_approximants_of_compacts_tendsto
    {Kn : ℕ → Compacts A} {K : Compacts A}
    (hK : Tendsto Kn atTop (𝓝 K)) {z : A} (hz : z ∈ K) :
    ∃ zn : ℕ → A, Tendsto zn atTop (𝓝 z) ∧ ∀ᶠ n in atTop, zn n ∈ Kn n := by
  classical
  have hne := eventually_nonempty_of_compacts_tendsto hK hz
  have hex (n : ℕ) (hn : (Kn n : Set A).Nonempty) :
      ∃ y ∈ Kn n, Metric.infEDist z (Kn n : Set A) = edist z y :=
    (Kn n).isCompact.exists_infEDist_eq_edist hn z
  let zn : ℕ → A := fun n =>
    if hn : (Kn n : Set A).Nonempty then Classical.choose (hex n hn) else z
  have hspec : ∀ᶠ n in atTop,
      zn n ∈ Kn n ∧ Metric.infEDist z (Kn n : Set A) = edist z (zn n) := by
    filter_upwards [hne] with n hn
    simpa only [zn, dite_eq_left hn] using Classical.choose_spec (hex n hn)
  refine ⟨zn, ?_, hspec.mono (fun _ h => h.1)⟩
  rw [tendsto_iff_edist_tendsto_0]
  have hinf : Tendsto (fun n => Metric.infEDist z (Kn n : Set A)) atTop (𝓝 0) := by
    have h := continuous_infEDist_compacts.continuousAt.tendsto.comp
      ((tendsto_const_nhds : Tendsto (fun _ : ℕ => z) atTop (𝓝 z)).prodMk_nhds hK)
    change Tendsto (fun n => Metric.infEDist z (Kn n : Set A)) atTop
      (𝓝 (Metric.infEDist z (K : Set A))) at h
    rwa [Metric.infEDist_zero_of_mem hz] at h
  apply hinf.congr'
  filter_upwards [hspec] with n hn
  exact hn.2.trans (edist_comm _ _)

/-- SV-17.4: a finite open cover of a limiting contact image covers all late
contact images. Taking `contact (P,ℓ) = P 0` gives the paper's designated contacts. -/
theorem eventually_contact_cover_of_compacts_tendsto
    {B : Type*} [TopologicalSpace B] {contact : A → B} (hc : Continuous contact)
    {Kn : ℕ → Compacts A} {K : Compacts A}
    (hK : Tendsto Kn atTop (𝓝 K)) {J : Type*} {O : J → Set B}
    (hO : ∀ j, IsOpen (O j)) (hcover : contact '' (K : Set A) ⊆ ⋃ j, O j) :
    ∀ᶠ n in atTop, contact '' (Kn n : Set A) ⊆ ⋃ j, O j := by
  have h := eventually_subset_of_compacts_tendsto hK
    ((isOpen_iUnion hO).preimage hc) (image_subset_iff.mp hcover)
  exact h.mono fun _ hn => image_subset_iff.mpr hn

/-- SV-17.4: all the approximation and closed-limit results also apply to
contact images, since the map on genuine compact sets is continuous. -/
theorem tendsto_contact_images
    {B : Type*} [TopologicalSpace B] {contact : A → B} (hc : Continuous contact)
    {ι : Type*} {l : Filter ι} {Kn : ι → Compacts A} {K : Compacts A}
    (hK : Tendsto Kn l (𝓝 K)) :
    Tendsto (fun n => (Kn n).map contact hc) l (𝓝 (K.map contact hc)) :=
  hc.compacts_map.continuousAt.tendsto.comp hK

/-- SV-17.6, deterministic inclusion: retained compact limits consist of
admissible limiting codes if every convergent sequence of admissible codes
with eventual membership has an admissible limit. -/
theorem compacts_limit_subset_of_closed_limits
    {Kn : ℕ → Compacts A} {K : Compacts A} {admissible : ℕ → Set A} {limitCodes : Set A}
    (hK : Tendsto Kn atTop (𝓝 K)) (hsub : ∀ n, (Kn n : Set A) ⊆ admissible n)
    (hclosed : ∀ (zn : ℕ → A) (z : A), Tendsto zn atTop (𝓝 z) →
      (∀ᶠ n in atTop, zn n ∈ admissible n) → z ∈ limitCodes) :
    (K : Set A) ⊆ limitCodes := by
  intro z hz
  obtain ⟨zn, hzn, hmem⟩ := exists_approximants_of_compacts_tendsto hK hz
  exact hclosed zn z hzn (hmem.mono fun n hn => hsub n hn)

end CompactHyperspace

/-- SV-17.4: the empty-inclusive hyperspace is compact, metrizable and separable.
Compact metrizable arm spaces carry compatible metrics; this statement uses
any chosen compatible extended metric. -/
theorem compact_hyperspace_properties (A : Type*) [EMetricSpace A] [CompactSpace A] :
    CompactSpace (Compacts A) ∧ MetrizableSpace (Compacts A) ∧
      SeparableSpace (Compacts A) := by
  exact ⟨inferInstance, inferInstance, inferInstance⟩

/-- SV-17.6: adjoining countably many compact arm coordinates introduces a
compact metrizable Polish factor. This is the factor to append before coupling. -/
theorem compact_arm_coordinate_product_properties
    (A : ℕ → Type*) [∀ j, EMetricSpace (A j)] [∀ j, CompactSpace (A j)] :
    CompactSpace (∀ j, Compacts (A j)) ∧ MetrizableSpace (∀ j, Compacts (A j)) ∧
      PolishSpace (∀ j, Compacts (A j)) := by
  exact ⟨inferInstance, inferInstance, inferInstance⟩

end PositiveQMetric

#print axioms PositiveQMetric.exists_approximants_of_compacts_tendsto
#print axioms PositiveQMetric.mem_of_compacts_tendsto
#print axioms PositiveQMetric.compact_hyperspace_properties
#print axioms PositiveQMetric.eventually_contact_cover_of_compacts_tendsto
#print axioms PositiveQMetric.compacts_limit_subset_of_closed_limits
#print axioms PositiveQMetric.compact_arm_coordinate_product_properties
