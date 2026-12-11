import PositiveQMetric.S20.Collapse
import PositiveQMetric.S20.Obstacles
import PositiveQMetric.S12.RationalCube
import PositiveQMetric.Appendix.B8

/-!
# Deterministic missed-box catalogs

SV-20.4, the proof of Lemma 13.39, paper pp. 89–90, text lines
4724–4746. A quotient obstacle is injective over the compact inner buffer.
Its lifted trace is therefore an embedded compact real subset. The proved
Appendix B.8 assertion and the existing rational-cube basis give a missed
box. Compactness selects the finite catalog before any metric is chosen.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric

namespace PositiveQMetric

/-- A curve injective over an embedded compact buffer has a lifted trace
homeomorphic to a compact real subset. Repetitions away from the buffer are
allowed, including constant cemetery extensions. -/
theorem isEmbeddedIntervalSubset_quotient_trace
    {X Y : Type*} [MetricSpace X] [MetricSpace Y] {A : ℝ}
    (q : X → Y) (hq : Continuous q) {K : Set X} (hK : IsCompact K)
    (he : Topology.IsEmbedding (fun x : K => q x))
    (α : C(Icc (0 : ℝ) A, Y))
    (hi : Set.InjOn α (α ⁻¹' (q '' K))) :
    Appendix.IsEmbeddedIntervalSubset (K ∩ q ⁻¹' range α) := by
  let S : Set (Icc (0 : ℝ) A) := α ⁻¹' (q '' K)
  have hS : IsCompact S := ((hK.image hq).isClosed.preimage α.continuous).isCompact
  let : CompactSpace S := isCompact_iff_compactSpace.mp hS
  let e := he.toHomeomorph
  let f : S → X := fun t => (e.symm ⟨α t.val, by
    obtain ⟨x, hx, hxt⟩ := t.property
    exact ⟨⟨x, hx⟩, hxt⟩⟩ : K)
  have hf : Continuous f := continuous_subtype_val.comp
    (e.symm.continuous.comp ((α.continuous.comp continuous_subtype_val).subtype_mk _))
  have hqf (t : S) : q (f t) = α t.val := by
    exact congrArg Subtype.val (e.apply_symm_apply _)
  have hfi : Function.Injective f := by
    intro s t hst
    apply Subtype.ext
    apply hi s.property t.property
    rw [← hqf s, ← hqf t, hst]
  have hr : range f = K ∩ q ⁻¹' range α := by
    ext x
    constructor
    · rintro ⟨t, rfl⟩
      exact ⟨(e.symm _).property, ⟨t.val, (hqf t).symm⟩⟩
    · rintro ⟨hx, t, ht⟩
      let t' : S := ⟨t, ⟨x, hx, ht.symm⟩⟩
      refine ⟨t', ?_⟩
      have heq : e.symm ⟨α t'.val, by
          obtain ⟨x, hx, hxt⟩ := t'.property
          exact ⟨⟨x, hx⟩, hxt⟩⟩ = ⟨x, hx⟩ := he.injective ((hqf t').trans ht)
      exact congrArg Subtype.val heq
  let p : S → ℝ := fun t => (t.val : ℝ)
  have hp : Continuous p := continuous_subtype_val.comp continuous_subtype_val
  have hpi : Function.Injective p := fun _ _ h => Subtype.ext (Subtype.ext h)
  let ep := (hp.isClosedEmbedding hpi).isEmbedding.toHomeomorph
  let ef := (hf.isClosedEmbedding hfi).isEmbedding.toHomeomorph
  rw [← hr]
  exact ⟨range p, isCompact_range hp, ⟨ep.symm.trans ef⟩⟩

/-- Positive uniform trace clearance is recorded as a real number, so it
also controls all sufficiently small uniform perturbations of a curve. -/
def HasTraceClearance {X Y : Type*} [MetricSpace Y] {A : ℝ}
    (q : X → Y) (B : Set X) (α : C(Icc (0 : ℝ) A, Y)) : Prop :=
  ∃ δ : ℝ, 0 < δ ∧ ∀ x ∈ B, ∀ t, δ < dist (q x) (α t)

theorem hasTraceClearance_of_disjoint {X Y : Type*}
    [TopologicalSpace X] [MetricSpace Y] {A : ℝ}
    (q : X → Y) (hq : Continuous q) {B : Set X} (hB : IsCompact B)
    (α : C(Icc (0 : ℝ) A, Y))
    (hdis : Disjoint (q '' B) (range α)) : HasTraceClearance q B α := by
  obtain ⟨r, hr, hsep⟩ := exists_pos_forall_lt_edist (hB.image hq)
    (isCompact_range α.continuous).isClosed hdis
  refine ⟨r, hr, fun x hx t => ?_⟩
  have h := hsep (q x) ⟨x, hx, rfl⟩ (α t) ⟨t, rfl⟩
  rw [edist_nndist, ENNReal.coe_lt_coe] at h
  exact_mod_cast h

/-- The open set of curves missing a fixed compact box with positive
clearance. This openness uses the uniform topology, not a metric fiber. -/
theorem isOpen_hasTraceClearance {X Y : Type*} [MetricSpace Y] {A : ℝ}
    (q : X → Y) (B : Set X) :
    IsOpen {α : C(Icc (0 : ℝ) A, Y) | HasTraceClearance q B α} := by
  rw [Metric.isOpen_iff]
  rintro α ⟨δ, hδ, hsep⟩
  refine ⟨δ / 2, by positivity, fun γ hγ => ⟨δ / 2, by positivity, ?_⟩⟩
  intro x hx t
  have ht : dist (α t) (γ t) < δ / 2 := by
    exact (ContinuousMap.dist_apply_le_dist t).trans_lt (by simpa [dist_comm] using hγ)
  have htri := dist_triangle (q x) (γ t) (α t)
  have hxt := hsep x hx t
  rw [dist_comm (γ t) (α t)] at htri
  linarith

/-- For one obstacle, B.8 gives a nondegenerate rational closed cube inside
any nonempty open trial region in the inner compact buffer. -/
theorem exists_missed_rationalCube {d : ℕ} (hd : 2 ≤ d) {A : ℝ}
    {K V : Set (Space d)} (hK : IsCompact K) (hKO : K ⊆ s20Annulus d)
    (hV : IsOpen V) (hVne : V.Nonempty) (hVK : V ⊆ K)
    (α : C(Icc (0 : ℝ) A, CollapsedAnnulus d))
    (hi : Set.InjOn α (α ⁻¹' (annulusQuotient '' K))) :
    ∃ B : RationalCube d, B.closedSet ⊆ V ∧
      HasTraceClearance annulusQuotient B.closedSet α := by
  have hq : Continuous (annulusQuotient (d := d)) :=
    (collapseMap_lipschitz (s20Annulus d)ᶜ).continuous
  have htrace := isEmbeddedIntervalSubset_quotient_trace annulusQuotient hq hK
    (isEmbedding_annulusQuotient hK hKO) α hi
  have hdense := interior_eq_empty_iff_dense_compl.mp (htrace.interior_eq_empty hd)
  obtain ⟨x, hxV, hxtrace⟩ := hdense.inter_open_nonempty V hV hVne
  have hx : annulusQuotient x ∉ range α := by
    intro hx
    exact hxtrace ⟨hVK hxV, hx⟩
  let O := V ∩ annulusQuotient ⁻¹' (range α)ᶜ
  have hO : IsOpen O := hV.inter
    ((isCompact_range α.continuous).isClosed.isOpen_compl.preimage hq)
  obtain ⟨B, _, hB⟩ := exists_rationalCube_closedSubset hO ⟨hxV, hx⟩
  refine ⟨B, fun y hy => (hB hy).1,
    hasTraceClearance_of_disjoint annulusQuotient hq B.isCompact_closedSet α ?_⟩
  exact Set.disjoint_left.mpr (by
    rintro y ⟨x, hx, rfl⟩ hy
    exact (hB hx).2 hy)

/-- SV-20.4: the finite deterministic catalog is chosen from the larger
geometric compact class. No local metric, mark, or speed fiber is involved. -/
theorem exists_finite_missed_box_catalog {d : ℕ} (hd : 2 ≤ d) {A : ℝ}
    {K V : Set (Space d)} (hK : IsCompact K) (hKO : K ⊆ s20Annulus d)
    (hV : IsOpen V) (hVne : V.Nonempty) (hVK : V ⊆ K)
    (C : Set C(Icc (0 : ℝ) A, CollapsedAnnulus d)) (hC : IsCompact C)
    (hi : ∀ α ∈ C, Set.InjOn α (α ⁻¹' (annulusQuotient '' K))) :
    ∃ boxes : Finset (RationalCube d),
      (∀ B ∈ boxes, B.closedSet ⊆ V) ∧
      ∀ α ∈ C, ∃ B ∈ boxes, HasTraceClearance annulusQuotient B.closedSet α := by
  classical
  let I := {B : RationalCube d // B.closedSet ⊆ V}
  let O : I → Set C(Icc (0 : ℝ) A, CollapsedAnnulus d) :=
    fun B => {α | HasTraceClearance annulusQuotient B.val.closedSet α}
  have hcover : C ⊆ ⋃ B, O B := by
    intro α hα
    obtain ⟨B, hBV, hB⟩ := exists_missed_rationalCube hd hK hKO hV hVne hVK α (hi α hα)
    exact mem_iUnion.mpr ⟨⟨B, hBV⟩, hB⟩
  obtain ⟨s, hs⟩ := hC.elim_finite_subcover O
    (fun B => isOpen_hasTraceClearance _ _) hcover
  refine ⟨s.image Subtype.val, ?_, ?_⟩
  · intro B hB
    obtain ⟨B', _, rfl⟩ := Finset.mem_image.mp hB
    exact B'.property
  · intro α hα
    obtain ⟨B, hB⟩ := mem_iUnion.mp (hs hα)
    obtain ⟨hB, hsep⟩ := mem_iUnion.mp hB
    exact ⟨B.val, Finset.mem_image.mpr ⟨B, hB, rfl⟩, hsep⟩

/-- The catalog applied to the literal geometric class (13.34). Its
inverse inequality supplies the required trace injectivity; compactness is
the deterministic theorem of SV-20.3, before imposing any E-speed tests. -/
theorem exists_finite_missed_box_catalog_for_obstacles {d : ℕ} (hd : 3 ≤ d)
    {A M a β h τ : ℝ} (hA : 0 ≤ A) (ha : 0 < a) (hβ : 0 < β) (hh : 0 ≤ h)
    (χ : C(CollapsedAnnulus d, ℝ)) {port : Set (CollapsedAnnulus d)}
    (hport : IsClosed port) {K V : Set (Space d)}
    (hK : IsCompact K) (hKO : K ⊆ s20Annulus d)
    (hχ : ∀ x ∈ K, χ (annulusQuotient x) = 1)
    (hV : IsOpen V) (hVne : V.Nonempty) (hVK : V ⊆ K) :
    ∃ boxes : Finset (RationalCube d),
      (∀ B ∈ boxes, B.closedSet ⊆ V) ∧
      ∀ c ∈ obstacleClass A M a β h τ hA χ port,
        ∃ B ∈ boxes, HasTraceClearance annulusQuotient B.closedSet c.1 := by
  let C := Prod.fst '' obstacleClass A M a β h τ hA χ port
  have hC : IsCompact C :=
    (isCompact_obstacleClass A M a β h τ hA χ hport ha hβ.le hh).image continuous_fst
  have hi : ∀ α ∈ C, Set.InjOn α (α ⁻¹' (annulusQuotient '' K)) := by
    rintro α ⟨c, hc, rfl⟩ s hs t ht heq
    obtain ⟨x, hx, hxs⟩ := hs
    obtain ⟨y, hy, hyt⟩ := ht
    apply obstacleClass_injective_on_cutoff_one hc hβ _ _ heq
    · rw [← hxs]
      exact hχ x hx
    · rw [← hyt]
      exact hχ y hy
  obtain ⟨boxes, hboxes, hcover⟩ := exists_finite_missed_box_catalog
    (show 2 ≤ d by omega) hK hKO hV hVne hVK C hC hi
  exact ⟨boxes, hboxes, fun c hc => hcover c.1 ⟨c, hc, rfl⟩⟩

#print axioms isEmbeddedIntervalSubset_quotient_trace
#print axioms exists_missed_rationalCube
#print axioms exists_finite_missed_box_catalog
#print axioms exists_finite_missed_box_catalog_for_obstacles

end PositiveQMetric
