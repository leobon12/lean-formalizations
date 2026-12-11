import PositiveQMetric.S20.Inputs
import PositiveQMetric.S12.IntrinsicPaths
import HigherDimLQGMetric.DGZ.NiceBoxShell
import Mathlib.Topology.Connected.Basic
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Separation.Regular
import Mathlib.Tactic

/-!
# Actual-contact germ charts for tree gates

The local analytic and chronological ingredients of SV-20.11, Lemma 13.41,
paper pp. 91–92, text lines 4819–4843. All chart neighborhoods are the source's
open coordinate cubes. The original path remains explicit in every contact
conclusion; no access from an arbitrary boundary point is asserted.

This file separates the germ-chart construction from the missing adapter
which extracts the two compact truncated branches from a finite embedded
rectifiable tree. Its compact-set lemmas do not assert that adapter.
-/

set_option autoImplicit false
noncomputable section

open Set
open scoped ENNReal
open HigherDimLFPP.DGZ (obox)

namespace PositiveQMetric

/-- A coordinate cube with compact closure fits in every open Euclidean
neighborhood. The explicit Euclidean/sup-norm estimate also covers `d = 0`. -/
theorem s20_exists_cube_closure_subset {d : ℕ} {x : Space d} {O : Set (Space d)}
    (hO : IsOpen O) (hxO : x ∈ O) :
    ∃ R : ℝ, 0 < R ∧ closure (obox x R) ⊆ O := by
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hO x hxO
  let R : ℝ := ε / (4 * (Real.sqrt d + 1))
  have hden : 0 < 4 * (Real.sqrt (d : ℝ) + 1) := by positivity
  have hR : 0 < R := div_pos hε hden
  refine ⟨R, hR, ?_⟩
  intro z hz
  have hzc : z ∈ HigherDimLFPP.DGZ.cbox x R :=
    closure_minimal (HigherDimLFPP.DGZ.obox_subset_cbox x R)
      (HigherDimLFPP.DGZ.isClosed_cbox x R) hz
  have hxc : x ∈ HigherDimLFPP.DGZ.cbox x R := fun i => by
    simp only [sub_self, abs_zero]
    exact hR.le
  apply hball
  rw [Metric.mem_ball, dist_eq_norm]
  apply (HigherDimLQGMetric.DGZ.norm_sub_le_of_mem_cbox hzc hxc).trans_lt
  dsimp [R]
  rw [← mul_div_assoc, ← mul_div_assoc, div_lt_iff₀ hden]
  nlinarith [Real.sqrt_nonneg (d : ℝ)]

/-- A source germ chart at one anchor: an inner and an outer coordinate cube,
and the bounded-path selected-contact property inside its connection region.
The property is supplied by Lemma 13.12, rather than by boundary continuity. -/
structure S20GermChartAt {d : ℕ} (E : ExtMetric (Space d))
    (x : Space d) (O : Set (Space d)) (B η : ℝ) where
  innerRadius : ℝ
  outerRadius : ℝ
  inner_pos : 0 < innerRadius
  inner_lt_outer : innerRadius < outerRadius
  outer_closure_subset : closure (obox x outerRadius) ⊆ O
  anchor_mem : x ∈ O
  contact : ∀ (P : ℝ → Space d) (a b : ℝ), E.IsCurve P a b →
    ContinuousOn P (Icc a b) → E.len P a b ≤ ENNReal.ofReal B →
    (∃ t ∈ Icc a b, P t ∈ obox x innerRadius) →
    (∃ t ∈ Icc a b, P t ∉ obox x outerRadius) →
      ∃ t, ∃ _ht : t ∈ Icc a b, ∃ hPt : P t ∈ O,
        E.internal O (⟨P t, hPt⟩, ⟨x, anchor_mem⟩) < ENNReal.ofReal η

/-- Lemma 13.12 supplies the literal cube chart, with any prescribed open
connection region, finite original canonical cap, and positive access error. -/
theorem s20_exists_germ_chart {d : ℕ} (E : ExtMetric (Space d))
    (haccess : GermAccessInput E) {x : Space d} (hx : E.Nonsingular x)
    {O : Set (Space d)} (hO : IsOpen O) (hxO : x ∈ O)
    (B η : ℝ) (hη : 0 < η) : Nonempty (S20GermChartAt E x O B η) := by
  obtain ⟨ρ, R, hρ, hρR, _, hRO, hcontact⟩ :=
    haccess x hx O hO hxO B η hη
  exact ⟨⟨ρ, R, hρ, hρR, hRO, hxO, hcontact⟩⟩

/-- Finite global germ cover, selected before any approaching path. This
is the compact-cover argument of Lemma 13.41; nonsingularity of the compact
anchor set is the only pointwise analytic premise beyond Lemma 13.12. -/
theorem s20_exists_finite_cube_germ_charts {d : ℕ} (E : ExtMetric (Space d))
    (haccess : GermAccessInput E) (K O : Set (Space d))
    (hK : IsCompact K) (hO : IsOpen O) (hKO : K ⊆ O)
    (hnonsingular : ∀ x ∈ K, E.Nonsingular x)
    (B η : ℝ) (hη : 0 < η) :
    ∃ (F : Finset K) (charts : ∀ x : K, S20GermChartAt E x O B η),
      K ⊆ ⋃ x ∈ F, obox (x : Space d) (charts x).innerRadius := by
  classical
  have hex : ∀ x : K, Nonempty (S20GermChartAt E x O B η) := fun x =>
    s20_exists_germ_chart E haccess (hnonsingular x x.2) hO (hKO x.2) B η hη
  let charts := fun x : K => Classical.choice (hex x)
  have hcover : K ⊆ ⋃ x : K, obox (x : Space d) (charts x).innerRadius := by
    intro x hx
    exact mem_iUnion.mpr ⟨⟨x, hx⟩,
      HigherDimLFPP.DGZ.mem_obox_self x (charts ⟨x, hx⟩).inner_pos⟩
  obtain ⟨F, hF⟩ := hK.elim_finite_subcover
    (fun x : K => obox (x : Space d) (charts x).innerRadius)
    (fun _ => HigherDimLFPP.DGZ.isOpen_obox _ _) hcover
  exact ⟨F, charts, hF⟩

/-- A chart meeting at an entry time selects a contact on the incoming
original chunk. The conclusion retains the upper time bound `t ≤ entry`;
no new contact is chosen from the erased or future path. -/
theorem s20_selected_contact_before_entry {d : ℕ} (E : ExtMetric (Space d))
    {x : Space d} {O : Set (Space d)} {B η : ℝ}
    (chart : S20GermChartAt E x O B η)
    {P : ℝ → Space d} {a entry : ℝ} (hP : E.IsCurve P a entry)
    (hcont : ContinuousOn P (Icc a entry))
    (hlen : E.len P a entry ≤ ENNReal.ofReal B)
    (hstart : P a ∉ obox x chart.outerRadius)
    (hentry : P entry ∈ obox x chart.innerRadius) :
    ∃ t ∈ Icc a entry, ∃ hPt : P t ∈ O,
      E.internal O (⟨P t, hPt⟩, ⟨x, chart.anchor_mem⟩) < ENNReal.ofReal η := by
  obtain ⟨t, ht, hPt, hacc⟩ := chart.contact P a entry hP hcont hlen
    ⟨entry, right_mem_Icc.mpr hP.1, hentry⟩
    ⟨a, left_mem_Icc.mpr hP.1, hstart⟩
  exact ⟨t, ht, hPt, hacc⟩

/-- A trigger is chosen only after its cut chart, with the source's strict
quarter-radius reserve. A trigger-to-outer-chart arm selects access to the
cut on the arm itself, rather than from its arbitrary hitting point. -/
theorem s20_cut_trigger_contacts {d : ℕ} (E : ExtMetric (Space d))
    {x : Space d} {O : Set (Space d)} {B η : ℝ}
    (chart : S20GermChartAt E x O B η) :
    ∃ ρ : ℝ, 0 < ρ ∧ ρ < chart.innerRadius / 4 ∧
      ∀ (P : ℝ → Space d) (a b : ℝ), E.IsCurve P a b →
        ContinuousOn P (Icc a b) → E.len P a b ≤ ENNReal.ofReal B →
        (∃ t ∈ Icc a b, P t ∈ obox x ρ) →
        (∃ t ∈ Icc a b, P t ∉ obox x chart.outerRadius) →
        ∃ t ∈ Icc a b, ∃ hPt : P t ∈ O,
          E.internal O (⟨P t, hPt⟩, ⟨x, chart.anchor_mem⟩) <
            ENNReal.ofReal η := by
  have hpos := chart.inner_pos
  refine ⟨chart.innerRadius / 8, by positivity, by linarith, ?_⟩
  intro P a b hP hcont hlen hmeet hleave
  have hmeet' : ∃ t ∈ Icc a b, P t ∈ obox x chart.innerRadius := by
    obtain ⟨t, ht, hPt⟩ := hmeet
    refine ⟨t, ht, fun i => (hPt i).trans_le ?_⟩
    linarith
  obtain ⟨t, ht, hPt, hacc⟩ := chart.contact P a b hP hcont hlen hmeet' hleave
  exact ⟨t, ht, hPt, hacc⟩

/-- A continuous original chunk joining disjoint open regions must have
a time outside both. This is the chronological split needed to apply the
two endpoint charts independently on ordered original subchunks. -/
theorem s20_exists_time_outside_disjoint_regions {X : Type*} [TopologicalSpace X]
    {OL OR : Set X} (hOL : IsOpen OL) (hOR : IsOpen OR)
    (hdisj : Disjoint OL OR) {P : ℝ → X} {a b : ℝ} (hab : a ≤ b)
    (hcont : ContinuousOn P (Icc a b)) (ha : P a ∈ OL) (hb : P b ∈ OR) :
    ∃ c ∈ Icc a b, P c ∉ OL ∪ OR := by
  by_contra hn
  have hsubset : P '' Icc a b ⊆ OL ∪ OR := by
    rintro _ ⟨t, ht, rfl⟩
    by_contra hbad
    exact hn ⟨t, ht, hbad⟩
  have hconn : IsPreconnected (P '' Icc a b) :=
    isPreconnected_Icc.image P hcont
  rcases hconn.subset_or_subset hOL hOR hdisj hsubset with hleft | hright
  · exact Set.disjoint_left.mp hdisj (hleft ⟨b, right_mem_Icc.mpr hab, rfl⟩) hb
  · exact Set.disjoint_left.mp hdisj ha (hright ⟨a, left_mem_Icc.mpr hab, rfl⟩)

/-- Opposite endpoint charts with disjoint connection regions give strictly
ordered actual contacts, with original canonical access to opposite anchors.
This includes the exterior-excursion case of Lemma 13.41 once its branch
labels select these charts. The stronger statement needs no global labeling
of the ambient complement and no boundary access premise. -/
theorem s20_ordered_contacts_of_disjoint_charts {d : ℕ} (E : ExtMetric (Space d))
    {xL xR : Space d} {OL OR : Set (Space d)} {B η : ℝ}
    (left : S20GermChartAt E xL OL B η) (right : S20GermChartAt E xR OR B η)
    (hOL : IsOpen OL) (hOR : IsOpen OR) (hdisj : Disjoint OL OR)
    {P : ℝ → Space d} {a b : ℝ} (hP : E.IsCurve P a b)
    (hcont : ContinuousOn P (Icc a b)) (hlen : E.len P a b ≤ ENNReal.ofReal B)
    (ha : P a ∈ obox xL left.innerRadius)
    (hb : P b ∈ obox xR right.innerRadius) :
    ∃ s ∈ Icc a b, ∃ t ∈ Icc a b, s < t ∧
      ∃ hs : P s ∈ OL, ∃ ht : P t ∈ OR,
        E.internal OL (⟨P s, hs⟩, ⟨xL, left.anchor_mem⟩) < ENNReal.ofReal η ∧
        E.internal OR (⟨P t, ht⟩, ⟨xR, right.anchor_mem⟩) < ENNReal.ofReal η := by
  have hinnerL : obox xL left.innerRadius ⊆ OL := by
    intro z hz
    exact left.outer_closure_subset (subset_closure (fun i =>
      (hz i).trans left.inner_lt_outer))
  have hinnerR : obox xR right.innerRadius ⊆ OR := by
    intro z hz
    exact right.outer_closure_subset (subset_closure (fun i =>
      (hz i).trans right.inner_lt_outer))
  obtain ⟨c, hc, hcO⟩ := s20_exists_time_outside_disjoint_regions
    hOL hOR hdisj hP.1 hcont (hinnerL ha) (hinnerR hb)
  have hcleft : P c ∉ obox xL left.outerRadius := fun h =>
    hcO (Or.inl (left.outer_closure_subset (subset_closure h)))
  have hcright : P c ∉ obox xR right.outerRadius := fun h =>
    hcO (Or.inr (right.outer_closure_subset (subset_closure h)))
  have hsubL : Icc a c ⊆ Icc a b := Icc_subset_Icc le_rfl hc.2
  have hsubR : Icc c b ⊆ Icc a b := Icc_subset_Icc hc.1 le_rfl
  obtain ⟨s, hs, hsO, haccessL⟩ := left.contact P a c
    ⟨hc.1, hP.2.mono hsubL⟩ (hcont.mono hsubL)
    ((E.len_subinterval_le P le_rfl hc.2).trans hlen)
    ⟨a, left_mem_Icc.mpr hc.1, ha⟩ ⟨c, right_mem_Icc.mpr hc.1, hcleft⟩
  obtain ⟨t, ht, htO, haccessR⟩ := right.contact P c b
    ⟨hc.2, hP.2.mono hsubR⟩ (hcont.mono hsubR)
    ((E.len_subinterval_le P hc.1 le_rfl).trans hlen)
    ⟨b, right_mem_Icc.mpr hc.2, hb⟩ ⟨c, left_mem_Icc.mpr hc.2, hcright⟩
  have hst : s < t := lt_of_le_of_ne (hs.2.trans ht.1) (by
    intro heq
    exact Set.disjoint_left.mp hdisj hsO (heq ▸ htO))
  exact ⟨s, hsubL hs, t, hsubR ht, hst, hsO, htO, haccessL, haccessR⟩

/-- Disjoint compact truncated branches have finite germ covers whose
outer charts and connection regions lie in disjoint open neighborhoods.
The branches themselves are geometric data; this lemma does not assume a
selected-contact or chronological conclusion about paths. -/
theorem s20_exists_separated_branch_charts {d : ℕ} (E : ExtMetric (Space d))
    (haccess : GermAccessInput E) (L R H : Set (Space d))
    (hL : IsCompact L) (hR : IsCompact R) (hdisj : Disjoint L R)
    (hH : IsOpen H) (hLH : L ⊆ H) (hRH : R ⊆ H)
    (hnsL : ∀ x ∈ L, E.Nonsingular x) (hnsR : ∀ x ∈ R, E.Nonsingular x)
    (B η : ℝ) (hη : 0 < η) :
    ∃ OL OR : Set (Space d), IsOpen OL ∧ IsOpen OR ∧
      OL ⊆ H ∧ OR ⊆ H ∧ Disjoint OL OR ∧
      ∃ (FL : Finset L) (FR : Finset R)
        (left : ∀ x : L, S20GermChartAt E x OL B η)
        (right : ∀ x : R, S20GermChartAt E x OR B η),
        L ⊆ (⋃ x ∈ FL, obox (x : Space d) (left x).innerRadius) ∧
        R ⊆ (⋃ x ∈ FR, obox (x : Space d) (right x).innerRadius) := by
  obtain ⟨UL, UR, hUL, hUR, hLUL, hRUR, hsep⟩ :=
    SeparatedNhds.of_isCompact_isCompact hL hR hdisj
  have hL' : L ⊆ UL ∩ H := fun x hx => ⟨hLUL hx, hLH hx⟩
  have hR' : R ⊆ UR ∩ H := fun x hx => ⟨hRUR hx, hRH hx⟩
  obtain ⟨FL, left, hcoverL⟩ := s20_exists_finite_cube_germ_charts
    E haccess L (UL ∩ H) hL (hUL.inter hH) hL' hnsL B η hη
  obtain ⟨FR, right, hcoverR⟩ := s20_exists_finite_cube_germ_charts
    E haccess R (UR ∩ H) hR (hUR.inter hH) hR' hnsR B η hη
  exact ⟨UL ∩ H, UR ∩ H, hUL.inter hH, hUR.inter hH,
    inter_subset_right, inter_subset_right,
    hsep.mono inter_subset_left inter_subset_left, FL, FR, left, right,
    hcoverL, hcoverR⟩

/-- Choose the tube last, after the global finite germ cover and the
finitely many cut covers have been fixed. Outside a cut trigger its entire
closure lies in that cut's two label holes. The prescribed thin neighborhood
is included in `H`, so the choice is arbitrarily thin. -/
theorem s20_exists_thin_tube_inside_cut_covers {X J : Type*}
    [TopologicalSpace X] [LocallyCompactSpace X] [RegularSpace X] [Finite J]
    (K H global : Set X) (trigger leftHole rightHole : J → Set X)
    (hK : IsCompact K) (hH : IsOpen H) (hglobal : IsOpen global)
    (hKH : K ⊆ H) (hKglobal : K ⊆ global)
    (htrigger : ∀ j, IsOpen (trigger j))
    (hleft : ∀ j, IsOpen (leftHole j)) (hright : ∀ j, IsOpen (rightHole j))
    (hcover : ∀ j, K ⊆ trigger j ∪ leftHole j ∪ rightHole j) :
    ∃ N : Set X, IsOpen N ∧ K ⊆ N ∧ IsCompact (closure N) ∧
      closure N ⊆ H ∩ global ∧
      ∀ j, closure N \ trigger j ⊆ leftHole j ∪ rightHole j := by
  let G : Set X := H ∩ global ∩ ⋂ j, (trigger j ∪ leftHole j ∪ rightHole j)
  have hG : IsOpen G := (hH.inter hglobal).inter
    (isOpen_iInter_of_finite fun j => ((htrigger j).union (hleft j)).union (hright j))
  have hKG : K ⊆ G := fun x hx =>
    ⟨⟨hKH hx, hKglobal hx⟩, mem_iInter.mpr fun j => hcover j hx⟩
  obtain ⟨N, hN, hKN, hNG, hcN⟩ :=
    exists_open_between_and_isCompact_closure hK hG hKG
  refine ⟨N, hN, hKN, hcN, fun x hx => (hNG hx).1, ?_⟩
  intro j x hx
  rcases mem_iInter.mp (hNG hx.1).2 j with (htr | hl) | hr
  · exact (hx.2 htr).elim
  · exact Or.inl hl
  · exact Or.inr hr

/-- Finite branch labels select the actual charts at an excursion's two
endpoints. The resulting original contacts are strictly ordered and have
access within the common working region. Neither the exterior excursion
nor any tree arc is required to be rectifiable for a second metric. -/
theorem s20_ordered_contacts_from_branch_covers {d : ℕ} (E : ExtMetric (Space d))
    {L R H OL OR : Set (Space d)} {B η : ℝ}
    (FL : Finset L) (FR : Finset R)
    (left : ∀ x : L, S20GermChartAt E x OL B η)
    (right : ∀ x : R, S20GermChartAt E x OR B η)
    (hOL : IsOpen OL) (hOR : IsOpen OR) (hdisj : Disjoint OL OR)
    (hLH : OL ⊆ H) (hRH : OR ⊆ H)
    {P : ℝ → Space d} {a b : ℝ} (hP : E.IsCurve P a b)
    (hcont : ContinuousOn P (Icc a b)) (hlen : E.len P a b ≤ ENNReal.ofReal B)
    (ha : P a ∈ ⋃ x ∈ FL, obox (x : Space d) (left x).innerRadius)
    (hb : P b ∈ ⋃ x ∈ FR, obox (x : Space d) (right x).innerRadius) :
    ∃ x : L, ∃ y : R, ∃ s ∈ Icc a b, ∃ t ∈ Icc a b, s < t ∧
      ∃ hs : P s ∈ H, ∃ ht : P t ∈ H,
        E.internal H (⟨P s, hs⟩, ⟨x, hLH (left x).anchor_mem⟩) <
          ENNReal.ofReal η ∧
        E.internal H (⟨P t, ht⟩, ⟨y, hRH (right y).anchor_mem⟩) <
          ENNReal.ofReal η := by
  obtain ⟨x, _, hx⟩ := mem_iUnion₂.mp ha
  obtain ⟨y, _, hy⟩ := mem_iUnion₂.mp hb
  obtain ⟨s, hs, t, ht, hst, hsO, htO, haccL, haccR⟩ :=
    s20_ordered_contacts_of_disjoint_charts E (left x) (right y)
      hOL hOR hdisj hP hcont hlen hx hy
  refine ⟨x, y, s, hs, t, ht, hst, hLH hsO, hRH htO, ?_, ?_⟩
  · exact (E.internal_anti hLH _ _).trans_lt haccL
  · exact (E.internal_anti hRH _ _).trans_lt haccR

/-- The geometric data of the two closed branches at a degree-two cut.
This is a compact subset decomposition, without any metric or gate premise.
It does not introduce a second finite-tree or extended-metric carrier. -/
structure S20CutBranchDecomposition {X : Type*} [TopologicalSpace X]
    (K : Set X) (cut : X) where
  left : Set X
  right : Set X
  left_compact : IsCompact left
  right_compact : IsCompact right
  union_eq : left ∪ right = K
  inter_eq : left ∩ right = {cut}

/-- The half-trigger truncations of the literal closed branches are
disjoint compact sets and cover the tree outside the trigger. This supplies
the compact separation used in the proof of Lemma 13.41, before any label
or branch chart has been chosen. -/
theorem s20_cut_branch_truncations {d : ℕ} {K : Set (Space d)} {cut : Space d}
    (branches : S20CutBranchDecomposition K cut) {ρ : ℝ} (hρ : 0 < ρ) :
    IsCompact (branches.left \ obox cut (ρ / 2)) ∧
    IsCompact (branches.right \ obox cut (ρ / 2)) ∧
    Disjoint (branches.left \ obox cut (ρ / 2))
      (branches.right \ obox cut (ρ / 2)) ∧
    K ⊆ obox cut ρ ∪ (branches.left \ obox cut (ρ / 2)) ∪
      (branches.right \ obox cut (ρ / 2)) := by
  have hc : cut ∈ obox cut (ρ / 2) :=
    HigherDimLFPP.DGZ.mem_obox_self _ (by positivity)
  refine ⟨branches.left_compact.diff (HigherDimLFPP.DGZ.isOpen_obox _ _),
    branches.right_compact.diff (HigherDimLFPP.DGZ.isOpen_obox _ _), ?_, ?_⟩
  · apply Set.disjoint_left.mpr
    intro x hx hy
    have hcut : x = cut := by
      have : x ∈ branches.left ∩ branches.right := ⟨hx.1, hy.1⟩
      rwa [branches.inter_eq, mem_singleton_iff] at this
    exact hx.2 (hcut ▸ hc)
  · intro x hx
    by_cases htr : x ∈ obox cut ρ
    · exact Or.inl (Or.inl htr)
    have hsmall : x ∉ obox cut (ρ / 2) := by
      intro h
      apply htr
      intro i
      exact (h i).trans (by linarith)
    rw [← branches.union_eq] at hx
    rcases hx with hl | hr
    · exact Or.inl (Or.inr ⟨hl, hsmall⟩)
    · exact Or.inr ⟨hr, hsmall⟩

/-- The single-cut geometric construction: first the cut chart and a
strictly smaller trigger, then disjoint open branch regions and their finite
germ covers. The covering assertion permits the eventual tube to be chosen
last. Every premise is pointwise germ access or literal compact branch data;
the branch labels and selected-path conclusions are not assumptions. -/
theorem s20_exists_cut_germ_cover {d : ℕ} (E : ExtMetric (Space d))
    (haccess : GermAccessInput E) {K H : Set (Space d)} {cut : Space d}
    (branches : S20CutBranchDecomposition K cut) (hH : IsOpen H) (hKH : K ⊆ H)
    (hns : ∀ x ∈ K, E.Nonsingular x) (B η : ℝ) (hη : 0 < η) :
    ∃ cutChart : S20GermChartAt E cut H B η,
    ∃ ρ : ℝ, 0 < ρ ∧ ρ < cutChart.innerRadius / 4 ∧
    ∃ OL OR : Set (Space d), IsOpen OL ∧ IsOpen OR ∧
      OL ⊆ H ∧ OR ⊆ H ∧ Disjoint OL OR ∧
      ∃ (FL : Finset ↥(branches.left \ obox cut (ρ / 2)))
        (FR : Finset ↥(branches.right \ obox cut (ρ / 2)))
        (left : ∀ x : ↥(branches.left \ obox cut (ρ / 2)), S20GermChartAt E x OL B η)
        (right : ∀ x : ↥(branches.right \ obox cut (ρ / 2)), S20GermChartAt E x OR B η),
        K ⊆ obox cut ρ ∪
          (⋃ x ∈ FL, obox (x : Space d) (left x).innerRadius) ∪
          (⋃ x ∈ FR, obox (x : Space d) (right x).innerRadius) := by
  have hcutLeft : cut ∈ branches.left := by
    have hcut : cut ∈ branches.left ∩ branches.right := by
      rw [branches.inter_eq]
      exact mem_singleton _
    exact hcut.1
  have hcut : cut ∈ K := branches.union_eq ▸ Or.inl hcutLeft
  obtain ⟨cutChart⟩ := s20_exists_germ_chart E haccess (hns cut hcut) hH (hKH hcut) B η hη
  let ρ : ℝ := cutChart.innerRadius / 8
  have hρ : 0 < ρ := div_pos cutChart.inner_pos (by norm_num)
  have hρquarter : ρ < cutChart.innerRadius / 4 := by
    dsimp [ρ]
    linarith [cutChart.inner_pos]
  obtain ⟨hL, hR, hdisj, hcover⟩ := s20_cut_branch_truncations branches hρ
  have hLK : branches.left \ obox cut (ρ / 2) ⊆ K := fun _ hx =>
    branches.union_eq ▸ Or.inl hx.1
  have hRK : branches.right \ obox cut (ρ / 2) ⊆ K := fun _ hx =>
    branches.union_eq ▸ Or.inr hx.1
  obtain ⟨OL, OR, hOL, hOR, hOLH, hORH, hsep, FL, FR, left, right, hcoverL, hcoverR⟩ :=
    s20_exists_separated_branch_charts E haccess
      (branches.left \ obox cut (ρ / 2)) (branches.right \ obox cut (ρ / 2)) H
      hL hR hdisj hH (hLK.trans hKH) (hRK.trans hKH)
      (fun x hx => hns x (hLK hx)) (fun x hx => hns x (hRK hx)) B η hη
  refine ⟨cutChart, ρ, hρ, hρquarter, OL, OR, hOL, hOR, hOLH, hORH,
    hsep, FL, FR, left, right, ?_⟩
  intro x hx
  rcases hcover hx with (htr | hl) | hr
  · exact Or.inl (Or.inl htr)
  · exact Or.inl (Or.inr (hcoverL hl))
  · exact Or.inr (hcoverR hr)

/-- The finite chart data at one cut. The two anchor families are the
literal half-trigger truncations of its two closed branches. -/
structure S20CutGermCoverData {d : ℕ} (E : ExtMetric (Space d))
    {K : Set (Space d)} {cut : Space d}
    (branches : S20CutBranchDecomposition K cut) (H : Set (Space d)) (B η : ℝ) where
  cutChart : S20GermChartAt E cut H B η
  triggerRadius : ℝ
  trigger_pos : 0 < triggerRadius
  trigger_lt_quarter : triggerRadius < cutChart.innerRadius / 4
  leftRegion : Set (Space d)
  rightRegion : Set (Space d)
  left_open : IsOpen leftRegion
  right_open : IsOpen rightRegion
  left_subset : leftRegion ⊆ H
  right_subset : rightRegion ⊆ H
  disjoint : Disjoint leftRegion rightRegion
  leftCenters : Finset ↥(branches.left \ obox cut (triggerRadius / 2))
  rightCenters : Finset ↥(branches.right \ obox cut (triggerRadius / 2))
  leftCharts : ∀ x : ↥(branches.left \ obox cut (triggerRadius / 2)),
    S20GermChartAt E x leftRegion B η
  rightCharts : ∀ x : ↥(branches.right \ obox cut (triggerRadius / 2)),
    S20GermChartAt E x rightRegion B η
  cover : K ⊆ obox cut triggerRadius ∪
    (⋃ x ∈ leftCenters, obox (x : Space d) (leftCharts x).innerRadius) ∪
    (⋃ x ∈ rightCenters, obox (x : Space d) (rightCharts x).innerRadius)

namespace S20CutGermCoverData

variable {d : ℕ} {E : ExtMetric (Space d)} {K H : Set (Space d)} {cut : Space d}
  {branches : S20CutBranchDecomposition K cut} {B η : ℝ}

/-- The left label hole is exactly the finite union of left inner charts. -/
def leftHole (g : S20CutGermCoverData E branches H B η) : Set (Space d) :=
  ⋃ x ∈ g.leftCenters, obox (x : Space d) (g.leftCharts x).innerRadius

/-- The right label hole is exactly the finite union of right inner charts. -/
def rightHole (g : S20CutGermCoverData E branches H B η) : Set (Space d) :=
  ⋃ x ∈ g.rightCenters, obox (x : Space d) (g.rightCharts x).innerRadius

theorem leftHole_open (g : S20CutGermCoverData E branches H B η) : IsOpen g.leftHole :=
  isOpen_iUnion fun _ => isOpen_iUnion fun _ => HigherDimLFPP.DGZ.isOpen_obox _ _

theorem rightHole_open (g : S20CutGermCoverData E branches H B η) : IsOpen g.rightHole :=
  isOpen_iUnion fun _ => isOpen_iUnion fun _ => HigherDimLFPP.DGZ.isOpen_obox _ _

theorem leftHole_subset (g : S20CutGermCoverData E branches H B η) :
    g.leftHole ⊆ g.leftRegion := by
  intro z hz
  obtain ⟨x, _, hx⟩ := mem_iUnion₂.mp hz
  exact (g.leftCharts x).outer_closure_subset
    (subset_closure (fun i => (hx i).trans (g.leftCharts x).inner_lt_outer))

theorem rightHole_subset (g : S20CutGermCoverData E branches H B η) :
    g.rightHole ⊆ g.rightRegion := by
  intro z hz
  obtain ⟨x, _, hx⟩ := mem_iUnion₂.mp hz
  exact (g.rightCharts x).outer_closure_subset
    (subset_closure (fun i => (hx i).trans (g.rightCharts x).inner_lt_outer))

theorem holes_disjoint (g : S20CutGermCoverData E branches H B η) :
    Disjoint g.leftHole g.rightHole :=
  g.disjoint.mono g.leftHole_subset g.rightHole_subset

/-- The trigger arm statement retains both entry and outer-exit conditions. -/
theorem trigger_contact (g : S20CutGermCoverData E branches H B η)
    {P : ℝ → Space d} {a b : ℝ} (hP : E.IsCurve P a b)
    (hc : ContinuousOn P (Icc a b)) (hlen : E.len P a b ≤ ENNReal.ofReal B)
    (hmeet : ∃ t ∈ Icc a b, P t ∈ obox cut g.triggerRadius)
    (hleave : ∃ t ∈ Icc a b, P t ∉ obox cut g.cutChart.outerRadius) :
    ∃ t ∈ Icc a b, ∃ hPt : P t ∈ H,
      E.internal H (⟨P t, hPt⟩, ⟨cut, g.cutChart.anchor_mem⟩) < ENNReal.ofReal η := by
  have hsmall : g.triggerRadius < g.cutChart.innerRadius := by
    linarith [g.cutChart.inner_pos, g.trigger_lt_quarter]
  have hmeet' : ∃ t ∈ Icc a b, P t ∈ obox cut g.cutChart.innerRadius := by
    obtain ⟨t, ht, hPt⟩ := hmeet
    exact ⟨t, ht, fun i => (hPt i).trans hsmall⟩
  obtain ⟨t, ht, hPt, hacc⟩ := g.cutChart.contact P a b hP hc hlen hmeet' hleave
  exact ⟨t, ht, hPt, hacc⟩

/-- Opposite labels supply strictly ordered actual contacts to anchors in
the corresponding original branches, with all access inside `H`. -/
theorem ordered_contacts (g : S20CutGermCoverData E branches H B η)
    {P : ℝ → Space d} {a b : ℝ} (hP : E.IsCurve P a b)
    (hc : ContinuousOn P (Icc a b)) (hlen : E.len P a b ≤ ENNReal.ofReal B)
    (ha : P a ∈ g.leftHole) (hb : P b ∈ g.rightHole) :
    ∃ x ∈ branches.left, ∃ y ∈ branches.right,
      ∃ s ∈ Icc a b, ∃ t ∈ Icc a b, s < t ∧
      ∃ hs : P s ∈ H, ∃ ht : P t ∈ H, ∃ hx : x ∈ H, ∃ hy : y ∈ H,
        E.internal H (⟨P s, hs⟩, ⟨x, hx⟩) < ENNReal.ofReal η ∧
        E.internal H (⟨P t, ht⟩, ⟨y, hy⟩) < ENNReal.ofReal η := by
  obtain ⟨x, y, s, hs, t, ht, hst, hsH, htH, haccL, haccR⟩ :=
    s20_ordered_contacts_from_branch_covers E g.leftCenters g.rightCenters
      g.leftCharts g.rightCharts g.left_open g.right_open g.disjoint
      g.left_subset g.right_subset hP hc hlen ha hb
  exact ⟨x, x.2.1, y, y.2.1, s, hs, t, ht, hst, hsH, htH,
    g.left_subset (g.leftCharts x).anchor_mem,
    g.right_subset (g.rightCharts y).anchor_mem, haccL, haccR⟩

end S20CutGermCoverData

/-- The per-cut chart construction returns the complete literal chart
data. This is proved from the compact branch decomposition and Lemma 13.12. -/
theorem s20_exists_cut_germ_cover_data {d : ℕ} (E : ExtMetric (Space d))
    (haccess : GermAccessInput E) {K H : Set (Space d)} {cut : Space d}
    (branches : S20CutBranchDecomposition K cut) (hH : IsOpen H) (hKH : K ⊆ H)
    (hns : ∀ x ∈ K, E.Nonsingular x) (B η : ℝ) (hη : 0 < η) :
    Nonempty (S20CutGermCoverData E branches H B η) := by
  obtain ⟨chart, ρ, hρ, hρq, OL, OR, hOL, hOR, hOLH, hORH, hsep,
    FL, FR, left, right, hcover⟩ :=
    s20_exists_cut_germ_cover E haccess branches hH hKH hns B η hη
  exact ⟨⟨chart, ρ, hρ, hρq, OL, OR, hOL, hOR, hOLH, hORH,
    hsep, FL, FR, left, right, hcover⟩⟩

/-- Finite germ gate geometry on a compact carrier with finitely many
specified two-branch cuts. It consists of the finite charts and the tube
chosen after them. The selected-path implications are the theorems below. -/
structure S20FiniteGermGates {d : ℕ} {J : Type*} (E : ExtMetric (Space d))
    (K H : Set (Space d)) (B η : ℝ) (cuts : J → Space d)
    (branches : ∀ j, S20CutBranchDecomposition K (cuts j)) where
  globalCenters : Finset K
  globalCharts : ∀ x : K, S20GermChartAt E x H B η
  cutData : ∀ j, S20CutGermCoverData E (branches j) H B η
  tube : Set (Space d)
  tube_open : IsOpen tube
  carrier_subset : K ⊆ tube
  closure_compact : IsCompact (closure tube)
  closure_subset : closure tube ⊆ H
  global_cover : closure tube ⊆
    ⋃ x ∈ globalCenters, obox (x : Space d) (globalCharts x).innerRadius
  cut_cover : ∀ j, closure tube \ obox (cuts j) (cutData j).triggerRadius ⊆
    (cutData j).leftHole ∪ (cutData j).rightHole

/-- Joint finite gate construction from the literal compact branch
geometry. Its open tube can lie inside any prescribed thinner open `H`.
All charts and cut triggers are selected before the tube and before paths. -/
theorem s20_exists_finite_germ_gates_of_cut_branches {d : ℕ} {J : Type*} [Finite J]
    (E : ExtMetric (Space d)) (haccess : GermAccessInput E)
    (K H : Set (Space d)) (hK : IsCompact K) (hH : IsOpen H) (hKH : K ⊆ H)
    (hns : ∀ x ∈ K, E.Nonsingular x) (cuts : J → Space d)
    (branches : ∀ j, S20CutBranchDecomposition K (cuts j))
    (B η : ℝ) (hη : 0 < η) :
    Nonempty (S20FiniteGermGates E K H B η cuts branches) := by
  classical
  obtain ⟨F, charts, hcover⟩ :=
    s20_exists_finite_cube_germ_charts E haccess K H hK hH hKH hns B η hη
  have hex : ∀ j, Nonempty (S20CutGermCoverData E (branches j) H B η) := fun j =>
    s20_exists_cut_germ_cover_data E haccess (branches j) hH hKH hns B η hη
  let data := fun j => Classical.choice (hex j)
  let global : Set (Space d) := ⋃ x ∈ F, obox (x : Space d) (charts x).innerRadius
  have hg : IsOpen global := isOpen_iUnion fun _ => isOpen_iUnion fun _ =>
    HigherDimLFPP.DGZ.isOpen_obox _ _
  obtain ⟨N, hN, hKN, hcN, hNH, hcuts⟩ :=
    s20_exists_thin_tube_inside_cut_covers K H global
      (fun j => obox (cuts j) (data j).triggerRadius)
      (fun j => (data j).leftHole) (fun j => (data j).rightHole)
      hK hH hg hKH hcover (fun _ => HigherDimLFPP.DGZ.isOpen_obox _ _)
      (fun j => (data j).leftHole_open) (fun j => (data j).rightHole_open)
      (fun j => (data j).cover)
  exact ⟨⟨F, charts, data, N, hN, hKN, hcN,
    fun x hx => (hNH hx).1, fun x hx => (hNH hx).2, hcuts⟩⟩

namespace S20FiniteGermGates

variable {d : ℕ} {J : Type*} {E : ExtMetric (Space d)} {K H : Set (Space d)}
  {B η : ℝ} {cuts : J → Space d}
  {branches : ∀ j, S20CutBranchDecomposition K (cuts j)}

/-- Labels are restricted to the tube closure. No label is assigned to
the whole ambient complement. -/
def leftLabel (g : S20FiniteGermGates E K H B η cuts branches) (j : J) : Set (Space d) :=
  closure g.tube ∩ (g.cutData j).leftHole

/-- The opposite branch label, on the same tube closure. -/
def rightLabel (g : S20FiniteGermGates E K H B η cuts branches) (j : J) : Set (Space d) :=
  closure g.tube ∩ (g.cutData j).rightHole

theorem labels_disjoint (g : S20FiniteGermGates E K H B η cuts branches) (j : J) :
    Disjoint (g.leftLabel j) (g.rightLabel j) :=
  (g.cutData j).holes_disjoint.mono inter_subset_right inter_subset_right

/-- Outside its trigger, both the tube and its boundary are covered by
the two disjoint branch labels. -/
theorem labels_cover (g : S20FiniteGermGates E K H B η cuts branches) (j : J) :
    closure g.tube \ obox (cuts j) (g.cutData j).triggerRadius ⊆
      g.leftLabel j ∪ g.rightLabel j := by
  intro x hx
  rcases g.cut_cover j hx with hl | hr
  · exact Or.inl ⟨hx.1, hl⟩
  · exact Or.inr ⟨hx.1, hr⟩

/-- Lemma 13.41(1), on the compact-carrier gate data: the selected contact
belongs to the original incoming interval and accesses a tree anchor in `H`.
The start is explicitly outside every chart buffer. -/
theorem entry_contact (g : S20FiniteGermGates E K H B η cuts branches)
    {P : ℝ → Space d} {a entry : ℝ} (hP : E.IsCurve P a entry)
    (hc : ContinuousOn P (Icc a entry))
    (hlen : E.len P a entry ≤ ENNReal.ofReal B)
    (hstart : ∀ x ∈ g.globalCenters, P a ∉ obox (x : Space d) (g.globalCharts x).outerRadius)
    (hentry : P entry ∈ closure g.tube) :
    ∃ x : K, ∃ t ∈ Icc a entry, ∃ hPt : P t ∈ H,
      E.internal H (⟨P t, hPt⟩, ⟨x, (g.globalCharts x).anchor_mem⟩) <
        ENNReal.ofReal η := by
  obtain ⟨x, hxF, hx⟩ := mem_iUnion₂.mp (g.global_cover hentry)
  obtain ⟨t, ht, hPt, hacc⟩ := s20_selected_contact_before_entry E
    (g.globalCharts x) hP hc hlen (hstart x hxF) hx
  exact ⟨x, t, ht, hPt, hacc⟩

/-- Lemma 13.41(2): hitting the trigger gives a selected contact on an
arm that also exits the cut's outer chart. -/
theorem trigger_contact (g : S20FiniteGermGates E K H B η cuts branches) (j : J)
    {P : ℝ → Space d} {a b : ℝ} (hP : E.IsCurve P a b)
    (hc : ContinuousOn P (Icc a b)) (hlen : E.len P a b ≤ ENNReal.ofReal B)
    (hmeet : ∃ t ∈ Icc a b, P t ∈ obox (cuts j) (g.cutData j).triggerRadius)
    (hleave : ∃ t ∈ Icc a b, P t ∉ obox (cuts j) (g.cutData j).cutChart.outerRadius) :
    ∃ t ∈ Icc a b, ∃ hPt : P t ∈ H,
      E.internal H (⟨P t, hPt⟩, ⟨cuts j, (g.cutData j).cutChart.anchor_mem⟩) <
        ENNReal.ofReal η :=
  (g.cutData j).trigger_contact hP hc hlen hmeet hleave

/-- Lemma 13.41(3): an original excursion with opposite labels supplies
strictly ordered actual selected contacts accessing opposite-branch anchors.
This stronger implication applies regardless of its interior tube visits;
in particular it applies to every trigger-avoiding exterior excursion. -/
theorem opposite_label_contacts (g : S20FiniteGermGates E K H B η cuts branches) (j : J)
    {P : ℝ → Space d} {a b : ℝ} (hP : E.IsCurve P a b)
    (hc : ContinuousOn P (Icc a b)) (hlen : E.len P a b ≤ ENNReal.ofReal B)
    (ha : P a ∈ g.leftLabel j) (hb : P b ∈ g.rightLabel j) :
    ∃ x ∈ (branches j).left, ∃ y ∈ (branches j).right,
      ∃ s ∈ Icc a b, ∃ t ∈ Icc a b, s < t ∧
      ∃ hs : P s ∈ H, ∃ ht : P t ∈ H, ∃ hx : x ∈ H, ∃ hy : y ∈ H,
        E.internal H (⟨P s, hs⟩, ⟨x, hx⟩) < ENNReal.ofReal η ∧
        E.internal H (⟨P t, ht⟩, ⟨y, hy⟩) < ENNReal.ofReal η :=
  (g.cutData j).ordered_contacts hP hc hlen ha.2 hb.2

end S20FiniteGermGates

#print axioms s20_exists_finite_cube_germ_charts
#print axioms s20_cut_trigger_contacts
#print axioms s20_ordered_contacts_of_disjoint_charts
#print axioms s20_exists_separated_branch_charts
#print axioms s20_exists_thin_tube_inside_cut_covers
#print axioms s20_ordered_contacts_from_branch_covers
#print axioms s20_cut_branch_truncations
#print axioms s20_exists_cut_germ_cover
#print axioms s20_exists_finite_germ_gates_of_cut_branches
#print axioms S20FiniteGermGates.entry_contact
#print axioms S20FiniteGermGates.trigger_contact
#print axioms S20FiniteGermGates.opposite_label_contacts

end PositiveQMetric
