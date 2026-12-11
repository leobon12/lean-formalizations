import PositiveQMetric.S17.GateReadings
import PositiveQMetric.S17.OriginalRestoration
import PositiveQMetric.S17.WallCrossing
import PositiveQMetric.S17.PathTests

/-!
# SV-17.13, SV-17.15, SV-17.16: from literal gate data to strict restorations

Lemma 13.25 (paper pp. 74–75, text lines 3931–3982), the chronological part.

* `slab_interval_hits_hole`, `bodyVisitWitness_of_outerWall` (SV-17.13): a
  weighted-span-`≤ A` path cannot cross the recorded outer-wall slab outside its
  holes, by the compact lower test and (13.18). Hence every carrier visit in the
  inner body is bracketed, inside the body, by two leaf-hole visits.
* `GateAccessProperty`: the universal conclusion of one finite gate chart at
  original-arm cutoff `T` (Definition 13.24(4)); `gate_contact_before`,
  `gate_contact_after` apply it to the *original* arms of an admissible path,
  whose `E`-length is `≤ C A / λ₋ ≤ T` by SV-17.13.
* `inactive_strictRestoration_of_gates` (SV-17.15): without an active interval,
  the one-charge-per-leaf ledger gives a strict restoration of total original
  `E`-cost `< ε₀`. Deletion endpoints are original contacts in the leaf contact
  sets, which avoid the carrier (ruling Q7 C1; cut contacts are not involved).
* `general_strictRestoration_of_gates` (SV-17.16, general restoration): one
  deletion from the first to the last necessary contact through the whole
  network, cost `≤ 2δ + L_T ≤ L_gen < r_rest`.

All paths are actual paths of the shared extended metric; no attainment of an
intrinsic infimum is assumed.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology
open scoped ENNReal

namespace PositiveQMetric.S17

/-- The weighted span bound on every original interval whose image lies in the
working region. Every use of the span bound in Lemma 13.25 is of this form
(wall slabs, gate arms and cut traversals all lie in `W`), so the restoration
and activity arguments apply verbatim to locally admissible codes and to
hybrids whose inserted images avoid `W`. -/
def WSpan {X : Type*} (D : ExtMetric X) (w : X → ℝ) (W : Set X) (A : ℝ) (P : ℝ → X) : Prop :=
  ∀ s t, 0 ≤ s → s ≤ t → t ≤ 1 → MapsTo P (Icc s t) W →
    D.weightedLen w P s t ≤ ENNReal.ofReal A

/-- Metric continuity on every original interval whose image lies in `W`. -/
def WCurve {X : Type*} (D : ExtMetric X) (W : Set X) (P : ℝ → X) : Prop :=
  ∀ s t, 0 ≤ s → s ≤ t → t ≤ 1 → MapsTo P (Icc s t) W → D.IsCurve P s t

/-- The global first-to-last span bound gives the local one. -/
theorem PathSpanBound.wSpan {X : Type*} {D : ExtMetric X} {w : X → ℝ} {W : Set X} {A : ℝ}
    {P : ℝ → X} (h : PathSpanBound D w W A P) : WSpan D w W A P :=
  fun s t hs hst ht hW => h s t hs hst ht (hW (left_mem_Icc.mpr hst)) (hW (right_mem_Icc.mpr hst))

/-- A global metric curve is a local one. -/
theorem wCurve_of_isCurve {X : Type*} {D : ExtMetric X} {W : Set X} {P : ℝ → X}
    (h : D.IsCurve P 0 1) : WCurve D W P :=
  fun s t hs hst ht _ => ⟨hst, h.2.mono (Icc_subset_Icc hs ht)⟩

/-! ## SV-17.13: the wall slab forces a hole -/

/-- SV-17.13: a subinterval on which the wall coordinate stays in the slab and
runs between the two levels (in either order) meets a hole, if its weighted
length is at most `A`. -/
theorem slab_interval_hits_hole {X : Type*} [TopologicalSpace X] {D : ExtMetric X}
    (wall : CompactWallTest D) {w : X → ℝ} {P : ℝ → X} {s t A B : ℝ} (hst : s ≤ t)
    (hcurve : D.IsCurve P s t) (hregion : MapsTo P (Icc s t) wall.region)
    (hslab : ∀ r ∈ Icc s t, wall.coordinate (P r) ∈ Icc wall.low wall.high)
    (hends : (wall.coordinate (P s) = wall.low ∧ wall.coordinate (P t) = wall.high) ∨
      (wall.coordinate (P s) = wall.high ∧ wall.coordinate (P t) = wall.low))
    (hA : 0 ≤ A) (hB : 0 < B) (hreserve : 2 * A < B * wall.lowerCost)
    (hweight : ∀ x ∈ wall.constraint, x ∉ wall.holes →
      wall.low ≤ wall.coordinate x → wall.coordinate x ≤ wall.high → B ≤ w x)
    (hspan : D.weightedLen w P s t ≤ ENNReal.ofReal A) :
    ∃ u ∈ Icc s t, P u ∈ wall.holes := by
  by_contra hn
  have hno : ∀ u ∈ Icc s t, P u ∉ wall.holes := by
    simpa only [not_exists, not_and] using hn
  have hK : MapsTo P (Icc s t) wall.constraint := fun u hu =>
    wall.slab_confinement ⟨hregion hu, hslab u hu⟩
  have hint : ENNReal.ofReal wall.lowerCost ≤
      D.internal wall.constraint (⟨P s, hK (left_mem_Icc.mpr hst)⟩,
        ⟨P t, hK (right_mem_Icc.mpr hst)⟩) := by
    rcases hends with ⟨hs, ht⟩ | ⟨hs, ht⟩
    · exact wall.lower_test _ _ hs ht
    · have h := wall.lower_test ⟨P t, hK (right_mem_Icc.mpr hst)⟩
        ⟨P s, hK (left_mem_Icc.mpr hst)⟩ ht hs
      unfold ExtMetric.internal at h ⊢
      rwa [LQGMetric.MetricGeometry.internalEDist_comm] at h
  have hlen : ENNReal.ofReal wall.lowerCost ≤ D.len P s t :=
    hint.trans (D.internal_le_len wall.constraint hcurve hK)
  have hw : ENNReal.ofReal B * D.len P s t ≤ D.weightedLen w P s t :=
    HigherDimLQGMetric.ofReal_mul_curveLength_le_weightedLength hst
      (fun u hu => hweight (P u) (hK hu) (hno u hu) (hslab u hu).1 (hslab u hu).2)
  have hupper : ENNReal.ofReal (B * wall.lowerCost) ≤ ENNReal.ofReal A := by
    rw [ENNReal.ofReal_mul hB.le]
    exact ((mul_le_mul' le_rfl hlen).trans hw).trans hspan
  have hcontra : A < B * wall.lowerCost := (by linarith : A ≤ 2 * A).trans_lt hreserve
  exact (not_le_of_gt ((ENNReal.ofReal_lt_ofReal_iff
    (mul_pos hB wall.lowerCost_pos)).mpr hcontra)) hupper

/-- SV-17.13 applied to carrier visits in the inner body: every such visit is
bracketed, inside `L` (plus the two hole endpoints), by a past and a future
leaf-hole visit. The traversal tested is a literal last-exit/first-exit segment
of the original path; its weighted span is `≤ A` because the wall constraint
lies in the working region. -/
theorem bodyVisitWitness_of_outerWall {X I : Type*} [TopologicalSpace X]
    {D : ExtMetric X} (wall : CompactWallTest D) {w : X → ℝ} {A B : ℝ}
    (hA : 0 ≤ A) (hB : 0 < B) (hreserve : 2 * A < B * wall.lowerCost)
    (hweight : ∀ x ∈ wall.constraint, x ∉ wall.holes →
      wall.low ≤ wall.coordinate x → wall.coordinate x ≤ wall.high → B ≤ w x)
    {L Lin W body : Set X} (hLinL : Lin ⊆ L)
    (hregion : ∀ x, (x ∈ L ∨ wall.coordinate x = wall.high) → x ∈ wall.region)
    (hconstraintW : wall.constraint ⊆ W)
    (hin : ∀ x ∈ Lin, wall.coordinate x ≤ wall.low)
    (hout : ∀ x, x ∉ L → wall.high ≤ wall.coordinate x)
    (hole : I → Set X) (hholes : wall.holes ⊆ ⋃ i, hole i)
    (hLbody : L ⊆ body) (hholebody : ∀ i, hole i ⊆ body)
    {P : ℝ → X} (hPc : ContinuousOn P (Icc 0 1)) (hcurve : WCurve D W P)
    (hspan : WSpan D w W A P) (h0 : P 0 ∉ L) (h1 : P 1 ∉ L)
    {Z : Set X} (hZ : Z ⊆ Lin ∪ ⋃ i, hole i)
    {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) (huZ : P u ∈ Z) :
    Nonempty (BodyVisitWitness P hole body u) := by
  classical
  rcases hZ huZ with hLin | hhole
  swap
  · obtain ⟨i, hi⟩ := mem_iUnion.mp hhole
    exact ⟨⟨i, i, u, u, hu.1, le_rfl, le_rfl, hu.2, hi, hi, fun r hr => by
      rw [show r = u from le_antisymm hr.2 hr.1]; exact hholebody i hi⟩⟩
  have hφ : ContinuousOn (fun r => wall.coordinate (P r)) (Icc 0 1) :=
    wall.coordinate.continuous.comp_continuousOn hPc
  have hlowu : wall.coordinate (P u) ≤ wall.low := hin _ hLin
  have hspanI : ∀ s t, 0 ≤ s → s ≤ t → t ≤ 1 →
      MapsTo P (Icc s t) wall.constraint → D.weightedLen w P s t ≤ ENNReal.ofReal A :=
    fun s t hs hst ht hK => hspan s t hs hst ht (fun r hr => hconstraintW (hK hr))
  -- one traversal on `[a, b]`, with the slab extracted inside it
  have htrav : ∀ a b, 0 ≤ a → a ≤ b → b ≤ 1 →
      (∀ r ∈ Icc a b, P r ∈ L ∨ wall.coordinate (P r) = wall.high ∨
        wall.high < wall.coordinate (P r)) →
      ((wall.coordinate (P a) ≤ wall.low ∧ wall.high ≤ wall.coordinate (P b)) ∨
        (wall.high ≤ wall.coordinate (P a) ∧ wall.coordinate (P b) ≤ wall.low)) →
      ∃ v ∈ Icc a b, P v ∈ wall.holes := by
    intro a b ha hab hb hreg hdir
    have hsub : Icc a b ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc ha hb
    rcases hdir with ⟨hla, hhb⟩ | ⟨hha, hlb⟩
    · obtain ⟨s, t, hs, ht, hst, hqs, hqt, hslab, -, -⟩ :=
        s16_exists_last_lower_first_upper hab (hφ.mono hsub) wall.low_lt_high hla hhb
      have hstI : Icc s t ⊆ Icc a b := Icc_subset_Icc hs.1 ht.2
      have hslab' : ∀ r ∈ Icc s t, wall.coordinate (P r) ∈ Icc wall.low wall.high :=
        fun r hr => hslab hr
      have hreg' : MapsTo P (Icc s t) wall.region := by
        intro r hr
        apply hregion
        rcases hreg r (hstI hr) with h | h | h
        · exact Or.inl h
        · exact Or.inr h
        · exact absurd (hslab' r hr).2 (not_le.mpr h)
      have hK : MapsTo P (Icc s t) wall.constraint := fun r hr =>
        wall.slab_confinement ⟨hreg' hr, hslab' r hr⟩
      obtain ⟨v, hv, hvh⟩ := slab_interval_hits_hole wall hst.le
        (hcurve s t (hsub (hstI (left_mem_Icc.mpr hst.le))).1 hst.le
          (hsub (hstI (right_mem_Icc.mpr hst.le))).2 (fun r hr => hconstraintW (hK hr)))
        hreg' hslab' (Or.inl ⟨hqs, hqt⟩)
        hA hB hreserve hweight
        (hspanI s t (hsub (hstI (left_mem_Icc.mpr hst.le))).1 hst.le
          (hsub (hstI (right_mem_Icc.mpr hst.le))).2 hK)
      exact ⟨v, hstI hv, hvh⟩
    · have hφneg : ContinuousOn (fun r => -wall.coordinate (P r)) (Icc a b) :=
        (hφ.mono hsub).neg
      obtain ⟨s, t, hs, ht, hst, hqs, hqt, hslab, -, -⟩ :=
        s16_exists_last_lower_first_upper hab hφneg (neg_lt_neg wall.low_lt_high)
          (neg_le_neg hha) (neg_le_neg hlb)
      have hstI : Icc s t ⊆ Icc a b := Icc_subset_Icc hs.1 ht.2
      have hslab' : ∀ r ∈ Icc s t, wall.coordinate (P r) ∈ Icc wall.low wall.high := by
        intro r hr
        have h := hslab hr
        exact ⟨by linarith [h.2], by linarith [h.1]⟩
      have hreg' : MapsTo P (Icc s t) wall.region := by
        intro r hr
        apply hregion
        rcases hreg r (hstI hr) with h | h | h
        · exact Or.inl h
        · exact Or.inr h
        · exact absurd (hslab' r hr).2 (not_le.mpr h)
      have hK : MapsTo P (Icc s t) wall.constraint := fun r hr =>
        wall.slab_confinement ⟨hreg' hr, hslab' r hr⟩
      obtain ⟨v, hv, hvh⟩ := slab_interval_hits_hole wall hst.le
        (hcurve s t (hsub (hstI (left_mem_Icc.mpr hst.le))).1 hst.le
          (hsub (hstI (right_mem_Icc.mpr hst.le))).2 (fun r hr => hconstraintW (hK hr)))
        hreg' hslab' (Or.inr ⟨by linarith, by linarith⟩) hA hB hreserve hweight
        (hspanI s t (hsub (hstI (left_mem_Icc.mpr hst.le))).1 hst.le
          (hsub (hstI (right_mem_Icc.mpr hst.le))).2 hK)
      exact ⟨v, hstI hv, hvh⟩
  -- the last time before `u` at the upper level or beyond
  let Kpast : Set ℝ := Icc 0 u ∩ (fun r => wall.coordinate (P r)) ⁻¹' Ici wall.high
  have hKpast : IsCompact Kpast :=
    isCompact_Icc.of_isClosed_subset ((hφ.mono (Icc_subset_Icc le_rfl hu.2)).preimage_isClosed_of_isClosed
      isClosed_Icc isClosed_Ici) inter_subset_left
  obtain ⟨a, ha, hamax⟩ := hKpast.exists_isMaxOn
    (⟨0, ⟨le_rfl, hu.1⟩, (hout _ h0 : wall.high ≤ wall.coordinate (P 0))⟩ : Kpast.Nonempty)
    continuousOn_id
  have ha2 : wall.high ≤ wall.coordinate (P a) := ha.2
  have hafter_a : ∀ r ∈ Ioc a u, P r ∈ L := by
    intro r hr
    by_contra hrL
    have hrK : r ∈ Kpast := ⟨⟨ha.1.1.trans hr.1.le, hr.2⟩,
      (hout _ hrL : wall.high ≤ wall.coordinate (P r))⟩
    exact (not_le.mpr hr.1) (hamax hrK)
  have hau : a ≤ u := ha.1.2
  obtain ⟨v, hv, hvh⟩ := htrav a u ha.1.1 hau hu.2 (by
      intro r hr
      rcases eq_or_lt_of_le hr.1 with rfl | hlt
      · rcases eq_or_lt_of_le ha2 with h | h
        · exact Or.inr (Or.inl h.symm)
        · exact Or.inr (Or.inr h)
      · exact Or.inl (hafter_a r ⟨hlt, hr.2⟩))
    (Or.inr ⟨ha2, hlowu⟩)
  obtain ⟨i, hi⟩ := mem_iUnion.mp (hholes hvh)
  -- the first time after `u` at the upper level or beyond
  let Kfut : Set ℝ := Icc u 1 ∩ (fun r => wall.coordinate (P r)) ⁻¹' Ici wall.high
  have hKfut : IsCompact Kfut :=
    isCompact_Icc.of_isClosed_subset ((hφ.mono (Icc_subset_Icc hu.1 le_rfl)).preimage_isClosed_of_isClosed
      isClosed_Icc isClosed_Ici) inter_subset_left
  obtain ⟨b, hb, hbmin⟩ := hKfut.exists_isMinOn
    (⟨1, ⟨hu.2, le_rfl⟩, (hout _ h1 : wall.high ≤ wall.coordinate (P 1))⟩ : Kfut.Nonempty)
    continuousOn_id
  have hb2 : wall.high ≤ wall.coordinate (P b) := hb.2
  have hbefore_b : ∀ r ∈ Ico u b, P r ∈ L := by
    intro r hr
    by_contra hrL
    have hrK : r ∈ Kfut := ⟨⟨hr.1, hr.2.le.trans hb.1.2⟩,
      (hout _ hrL : wall.high ≤ wall.coordinate (P r))⟩
    exact (not_le.mpr hr.2) (hbmin hrK)
  have hub : u ≤ b := hb.1.1
  obtain ⟨v', hv', hvh'⟩ := htrav u b hu.1 hub hb.1.2 (by
      intro r hr
      rcases eq_or_lt_of_le hr.2 with heq | hlt
      · subst heq
        rcases eq_or_lt_of_le hb2 with h | h
        · exact Or.inr (Or.inl h.symm)
        · exact Or.inr (Or.inr h)
      · exact Or.inl (hbefore_b r ⟨hr.1, hlt⟩))
    (Or.inl ⟨hlowu, hb2⟩)
  obtain ⟨j, hj⟩ := mem_iUnion.mp (hholes hvh')
  refine ⟨⟨i, j, v, v', ha.1.1.trans hv.1, hv.2, hv'.1, hv'.2.trans hb.1.2, hi, hj, ?_⟩⟩
  intro r hr
  rcases lt_or_eq_of_le hr.1 with hvr | rfl
  · rcases le_or_gt r u with hru | hur
    · exact hLbody (hafter_a r ⟨hv.1.trans_lt hvr, hru⟩)
    · rcases lt_or_eq_of_le hr.2 with hrv | rfl
      · exact hLbody (hbefore_b r ⟨hur.le, hrv.trans_le hv'.2⟩)
      · exact hholebody j hj
  · exact hholebody i hi

/-! ## Gate charts applied to original arms -/

/-- Definition 13.24(4): the universal conclusion of one finite gate chart at
original-arm cutoff `T`. Every actual local arm of `E`-length `≤ T` that runs
between the outside of the gate buffer and the gate hole, staying in the buffer,
has an original contact in the compact contact set `Γ`. This is the statement
proved from the recorded successful annuli (`gateAccess_of_annuli`); it is not a
restoration or contract statement. -/
def GateAccessProperty {X : Type*} [TopologicalSpace X] (E : ExtMetric X)
    (outer hole Γ : Set X) (T : ℝ) : Prop :=
  ∀ (P : ℝ → X) (a b : ℝ), a ≤ b → ContinuousOn P (Icc a b) → E.IsCurve P a b →
    E.len P a b ≤ ENNReal.ofReal T →
    ((P a ∉ outer ∧ P b ∈ hole ∧ MapsTo P (Ioc a b) outer) ∨
      (P a ∈ hole ∧ P b ∉ outer ∧ MapsTo P (Ico a b) outer)) →
    ∃ s ∈ Icc a b, P s ∈ Γ

/-- The local original arm bound of SV-17.13, in the form used by the gate
charts: an arm with both endpoints in the working region has original `E`-length
at most `C A / λ₋`. -/
theorem arm_len_le_of_span {X : Type*} {D E : ExtMetric X} {c C : ℝ}
    (hcomp : MetricComparable D E c C) {w : X → ℝ} {W : Set X} {A lam T : ℝ} {P : ℝ → X}
    (hA : 0 ≤ A) (hlam : 0 < lam) (hw : ∀ x, lam ≤ w x) (hT : C * A / lam ≤ T)
    (hspan : WSpan D w W A P) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1)
    (hW : MapsTo P (Icc a b) W) :
    E.len P a b ≤ ENNReal.ofReal T :=
  (original_arm_length_le hcomp hab hA hlam (fun u _ => hw (P u))
    (hspan a b ha hab hb hW)).trans (ENNReal.ofReal_le_ofReal hT)

/-- The past gate reading (`hpast` of `fresh_contacts_of_body_witnesses`):
reading backward from a hole visit to the last exit from the gate buffer gives an
original arm inside the closed buffer; the chart gives a contact on it. -/
theorem gate_contact_before {X : Type*} [TopologicalSpace X] {D E : ExtMetric X}
    {c C : ℝ} (hcomp : MetricComparable D E c C) {w : X → ℝ} {W : Set X}
    {A lam T : ℝ} (hA : 0 ≤ A) (hlam : 0 < lam) (hw : ∀ x, lam ≤ w x)
    (hT : C * A / lam ≤ T) {outer hole Γ : Set X} (houter : IsOpen outer)
    (hholeouter : hole ⊆ outer) (hclW : closure outer ⊆ W)
    (hchart : GateAccessProperty E outer hole Γ T)
    {P : ℝ → X} (hPc : ContinuousOn P (Icc 0 1)) (hcurveE : WCurve E W P)
    (hspan : WSpan D w W A P)
    {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1)
    (hPa : P a ∉ outer) (hPb : P b ∈ hole) :
    ∃ s, s ∈ Icc a b ∧ P s ∈ Γ := by
  classical
  have hsub : Icc a b ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc ha hb
  let K : Set ℝ := Icc a b ∩ (P ⁻¹' outer)ᶜ
  have hK : IsCompact K :=
    isCompact_Icc.of_isClosed_subset ((hPc.mono hsub).preimage_isClosed_of_isClosed
      isClosed_Icc houter.isClosed_compl) inter_subset_left
  obtain ⟨a', ha', hmax⟩ := hK.exists_isMaxOn ⟨a, ⟨left_mem_Icc.mpr hab, hPa⟩⟩ continuousOn_id
  have hin : ∀ r ∈ Ioc a' b, P r ∈ outer := by
    intro r hr
    by_contra hn
    exact (not_le.mpr hr.1) (hmax ⟨⟨ha'.1.1.trans hr.1.le, hr.2⟩, hn⟩)
  have ha'b : a' < b := lt_of_le_of_ne ha'.1.2 (fun h => ha'.2 (h ▸ hholeouter hPb))
  -- `P a'` is a limit of points of the buffer from the right
  have hcl : P a' ∈ closure outer := by
    have hcw : ContinuousWithinAt P (Icc a' b) a' :=
      (hPc.mono (Icc_subset_Icc (ha.trans ha'.1.1) hb)) a' (left_mem_Icc.mpr ha'b.le)
    have hmem : a' ∈ closure (Ioc a' b) := by
      rw [closure_Ioc ha'b.ne]; exact left_mem_Icc.mpr ha'b.le
    exact closure_mono (image_subset_iff.mpr hin) ((hcw.mono Ioc_subset_Icc_self).mem_closure_image hmem)
  have hmapW : MapsTo P (Icc a' b) W := by
    intro r hr
    rcases eq_or_lt_of_le hr.1 with h | h
    · rw [← h]; exact hclW hcl
    · exact hclW (subset_closure (hin r ⟨h, hr.2⟩))
  have hEab : E.len P a' b ≤ ENNReal.ofReal T :=
    arm_len_le_of_span hcomp hA hlam hw hT hspan (ha.trans ha'.1.1) ha'b.le hb hmapW
  obtain ⟨s, hs, hsΓ⟩ := hchart P a' b ha'b.le
    (hPc.mono (Icc_subset_Icc (ha.trans ha'.1.1) hb))
    (hcurveE a' b (ha.trans ha'.1.1) ha'b.le hb hmapW) hEab
    (Or.inl ⟨ha'.2, hPb, fun r hr => hin r hr⟩)
  exact ⟨s, ⟨ha'.1.1.trans hs.1, hs.2⟩, hsΓ⟩

/-- The future gate reading (`hfuture` of `fresh_contacts_of_body_witnesses`). -/
theorem gate_contact_after {X : Type*} [TopologicalSpace X] {D E : ExtMetric X}
    {c C : ℝ} (hcomp : MetricComparable D E c C) {w : X → ℝ} {W : Set X}
    {A lam T : ℝ} (hA : 0 ≤ A) (hlam : 0 < lam) (hw : ∀ x, lam ≤ w x)
    (hT : C * A / lam ≤ T) {outer hole Γ : Set X} (houter : IsOpen outer)
    (hholeouter : hole ⊆ outer) (hclW : closure outer ⊆ W)
    (hchart : GateAccessProperty E outer hole Γ T)
    {P : ℝ → X} (hPc : ContinuousOn P (Icc 0 1)) (hcurveE : WCurve E W P)
    (hspan : WSpan D w W A P)
    {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1)
    (hPa : P a ∈ hole) (hPb : P b ∉ outer) :
    ∃ s, s ∈ Icc a b ∧ P s ∈ Γ := by
  classical
  have hsub : Icc a b ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc ha hb
  let K : Set ℝ := Icc a b ∩ (P ⁻¹' outer)ᶜ
  have hK : IsCompact K :=
    isCompact_Icc.of_isClosed_subset ((hPc.mono hsub).preimage_isClosed_of_isClosed
      isClosed_Icc houter.isClosed_compl) inter_subset_left
  obtain ⟨b', hb', hmin⟩ := hK.exists_isMinOn ⟨b, ⟨right_mem_Icc.mpr hab, hPb⟩⟩ continuousOn_id
  have hin : ∀ r ∈ Ico a b', P r ∈ outer := by
    intro r hr
    by_contra hn
    exact (not_le.mpr hr.2) (hmin ⟨⟨hr.1, hr.2.le.trans hb'.1.2⟩, hn⟩)
  have hab' : a < b' := lt_of_le_of_ne hb'.1.1 (fun h => hb'.2 (h ▸ hholeouter hPa))
  have hcl : P b' ∈ closure outer := by
    have hcw : ContinuousWithinAt P (Icc a b') b' :=
      (hPc.mono (Icc_subset_Icc ha (hb'.1.2.trans hb))) b' (right_mem_Icc.mpr hab'.le)
    have hmem : b' ∈ closure (Ico a b') := by
      rw [closure_Ico hab'.ne]; exact right_mem_Icc.mpr hab'.le
    exact closure_mono (image_subset_iff.mpr hin) ((hcw.mono Ico_subset_Icc_self).mem_closure_image hmem)
  have hmapW : MapsTo P (Icc a b') W := by
    intro r hr
    rcases eq_or_lt_of_le hr.2 with h | h
    · rw [h]; exact hclW hcl
    · exact hclW (subset_closure (hin r ⟨hr.1, h⟩))
  have hEab : E.len P a b' ≤ ENNReal.ofReal T :=
    arm_len_le_of_span hcomp hA hlam hw hT hspan ha hab'.le (hb'.1.2.trans hb) hmapW
  obtain ⟨s, hs, hsΓ⟩ := hchart P a b' hab'.le
    (hPc.mono (Icc_subset_Icc ha (hb'.1.2.trans hb)))
    (hcurveE a b' ha hab'.le (hb'.1.2.trans hb) hmapW) hEab
    (Or.inr ⟨hPa, hb'.2, fun r hr => hin r hr⟩)
  exact ⟨s, ⟨hs.1, hs.2.trans hb'.1.2⟩, hsΓ⟩

/-! ## SV-17.15: the inactive one-charge-per-leaf restoration -/

/-- Common chronological setting of the two restoration theorems: the carrier
visit times and the leaf contact times are compact; contact times lie strictly
inside `(0,1)` and their positions are carrier-free endpoints of the buffer. -/
theorem contactTime_props {X : Type*} [MetricSpace X] (f : X → ℝ) (buffers : ℕ → Set X)
    {k : ℕ} {outer Γ W Z : Set X} (houter : IsOpen outer) (hZ : IsClosed Z)
    (hΓouter : Γ ⊆ outer) (hΓZ : Disjoint Γ Z) (hfZ : ∀ x, 0 < f x → x ∈ Z)
    (houterbuf : outer ⊆ buffers k) (hclW : closure outer ⊆ W)
    {Pe : ℝ → X} (h0 : Pe 0 ∉ W) (h1 : Pe 1 ∉ W) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1)
    (hsΓ : Pe s ∈ Γ) :
    0 < s ∧ s < 1 ∧ Pe s ∈ restorationSafe f (buffers k) := by
  have hout : ∀ t, Pe t ∉ W → Pe t ∉ outer := fun t ht h => ht (hclW (subset_closure h))
  refine ⟨lt_of_le_of_ne hs.1 ?_, lt_of_le_of_ne hs.2 ?_, ?_⟩
  · rintro rfl; exact hout 0 h0 (hΓouter hsΓ)
  · rintro rfl; exact hout 1 h1 (hΓouter hsΓ)
  · refine mem_restorationSafe_iff.mpr ⟨outer ∩ Zᶜ, houter.inter hZ.isOpen_compl,
      ⟨hΓouter hsΓ, fun hz => Set.disjoint_left.mp hΓZ hsΓ hz⟩,
      inter_subset_left.trans houterbuf, fun y hy => not_lt.mp fun h => hy.2 (hfZ y h)⟩

/-- With no carrier visit the empty deletion list is a strict restoration. -/
theorem strictRestoration_of_no_visit {X : Type*} [MetricSpace X] (E : ExtMetric X)
    (f : X → ℝ) (buffers : ℕ → Set X) (P : C(unitInterval, X)) {r : ℝ} (hr : 0 < r)
    (hno : ∀ u : unitInterval, f (P u) ≤ 0) :
    StrictRestoration E f buffers (ENNReal.ofReal r) P :=
  ⟨0, Fin.elim0, Fin.elim0, Fin.elim0, ⟨fun i => i.elim0, fun i => i.elim0⟩,
    fun u _ => hno u, fun i => i.elim0, by simpa using hr⟩

/-- SV-17.15 (Lemma 13.25, inactive case): from literal gate data — disjoint
open leaf buffers inside the working region, compact carrier-free contact sets,
the gate charts at cutoff `T ≥ C A / λ₋`, actual gate routes of cost
`≤ 2δ + ℓ_{K_i}`, body-visit witnesses (from `bodyVisitWitness_of_outerWall`)
and the active-shortcut conclusion for cross-leaf body excursions — an
inactive admissible path has a strict restoration of original `E`-cost `< ε₀`.
-/
theorem inactive_strictRestoration_of_gates {X : Type*} [MetricSpace X]
    {D E : ExtMetric X} {c C : ℝ} (hcomp : MetricComparable D E c C)
    (f w : X → ℝ) {W : Set X} {A lam T : ℝ} (hA : 0 ≤ A) (hlam : 0 < lam)
    (hw : ∀ x, lam ≤ w x) (hT : C * A / lam ≤ T)
    (buffers : ℕ → Set X) {m : ℕ} (gateIndex : Fin m → ℕ)
    (outer hole Γ : Fin m → Set X) (body Z : Set X)
    (houter : ∀ i, IsOpen (outer i)) (hholeouter : ∀ i, hole i ⊆ outer i)
    (hclW : ∀ i, closure (outer i) ⊆ W)
    (houterbuf : ∀ i, outer i ⊆ buffers (gateIndex i))
    (hdisj : Pairwise (fun i j => Disjoint (outer i) (outer j)))
    (hΓ : ∀ i, IsClosed (Γ i)) (hΓouter : ∀ i, Γ i ⊆ outer i)
    (hZ : IsCompact Z) (hΓZ : ∀ i, Disjoint (Γ i) Z) (hfZ : ∀ x, 0 < f x → x ∈ Z)
    (hchart : ∀ i, GateAccessProperty E (outer i) (hole i) (Γ i) T)
    (P : C(unitInterval, X)) (hcurveE : WCurve E W (IccExtend zero_le_one P))
    (hspan : WSpan D w W A (IccExtend zero_le_one P))
    (h0 : IccExtend zero_le_one P 0 ∉ W) (h1 : IccExtend zero_le_one P 1 ∉ W)
    (witness : ∀ u ∈ Icc (0 : ℝ) 1, IccExtend zero_le_one P u ∈ Z →
      Nonempty (BodyVisitWitness (IccExtend zero_le_one P) hole body u))
    (Active : Prop) (hinactive : ¬ Active)
    (hcross : ∀ i j, i ≠ j → ∀ a b, 0 ≤ a → a ≤ b → b ≤ 1 →
      IccExtend zero_le_one P a ∈ outer i → IccExtend zero_le_one P b ∈ outer j →
      MapsTo (IccExtend zero_le_one P) (Icc a b) body → Active)
    (stub : Fin m → ℝ) {δ eps : ℝ} (hδ : 0 ≤ δ) (hstub : ∀ i, 0 ≤ stub i)
    (hreserve : (∑ i, (2 * δ + stub i)) < eps)
    (hroute : ∀ i x y, x ∈ Γ i → y ∈ Γ i → ∃ Q : Path (E.pt x) (E.pt y),
      (∀ u, Q u ∈ E.pt '' buffers (gateIndex i)) ∧
      LQGMetric.MetricGeometry.pathLength Q ≤ ENNReal.ofReal (2 * δ + stub i)) :
    StrictRestoration E f buffers (ENNReal.ofReal eps) P := by
  classical
  set Pe : ℝ → X := IccExtend zero_le_one P with hPe
  have hPc : Continuous Pe := P.continuous.Icc_extend'
  let Cset : Set ℝ := Icc 0 1 ∩ Pe ⁻¹' Z
  have hC : IsCompact Cset := isCompact_Icc.of_isClosed_subset
    (hPc.continuousOn.preimage_isClosed_of_isClosed isClosed_Icc hZ.isClosed) inter_subset_left
  let contacts : Fin m → Set ℝ := fun i => Icc 0 1 ∩ Pe ⁻¹' Γ i
  have hcontacts : ∀ i, IsCompact (contacts i) := fun i => isCompact_Icc.of_isClosed_subset
    (hPc.continuousOn.preimage_isClosed_of_isClosed isClosed_Icc (hΓ i)) inter_subset_left
  have hout : ∀ t i, Pe t ∉ W → Pe t ∉ outer i :=
    fun t i ht h => ht (hclW i (subset_closure h))
  have heps : 0 < eps := (Finset.sum_nonneg fun i _ => by linarith [hstub i]).trans_lt hreserve
  by_cases hCne : Cset.Nonempty
  swap
  · refine strictRestoration_of_no_visit E f buffers P heps fun u => not_lt.mp fun hpos => ?_
    refine hCne ⟨u, u.2, ?_⟩
    change Pe u ∈ Z
    rw [hPe, IccExtend_val]
    exact hfZ _ hpos
  obtain ⟨u0, hu0⟩ := hCne
  obtain ⟨wit⟩ := witness u0 hu0.1 hu0.2
  haveI : Nonempty (Fin m) := ⟨wit.pastLeaf⟩
  obtain ⟨label, hbefore, hafter, hfresh⟩ := fresh_contacts_of_body_witnesses Pe hole outer body
    hholeouter contacts Cset (fun i t ht => hΓouter i ht.2)
    (fun i => Set.disjoint_left.mpr fun t ht htC => Set.disjoint_left.mp (hΓZ i) ht.2 htC.2)
    hdisj (fun i => hout 0 i h0) (fun i => hout 1 i h1)
    (fun i a b ha hab hb hPa hPb => by
      obtain ⟨s, hs, hsΓ⟩ := gate_contact_before hcomp hA hlam hw hT (houter i) (hholeouter i)
        (hclW i) (hchart i) hPc.continuousOn hcurveE hspan ha hab hb hPa hPb
      exact ⟨s, ⟨⟨ha.trans hs.1, hs.2.trans hb⟩, hsΓ⟩, hs.1, hs.2⟩)
    (fun i a b ha hab hb hPa hPb => by
      obtain ⟨s, hs, hsΓ⟩ := gate_contact_after hcomp hA hlam hw hT (houter i) (hholeouter i)
        (hclW i) (hchart i) hPc.continuousOn hcurveE hspan ha hab hb hPa hPb
      exact ⟨s, ⟨⟨ha.trans hs.1, hs.2.trans hb⟩, hsΓ⟩, hs.1, hs.2⟩)
    Active hinactive hcross (fun u hu => Classical.choice (witness u hu.1 hu.2))
  obtain ⟨hres, -⟩ := strictRestoration_of_fresh_contacts E f buffers P gateIndex contacts label
    hcontacts Cset hC
    (fun u hpos => ⟨u.2, by
      change Pe u ∈ Z
      rw [hPe, IccExtend_val]
      exact hfZ _ hpos⟩)
    (fun i => Set.disjoint_left.mpr fun t ht htC => Set.disjoint_left.mp (hΓZ i) ht.2 htC.2)
    (fun u hu => hu.1.1) hbefore hafter hfresh
    (fun i s hs => contactTime_props f buffers (houter i) hZ.isClosed (hΓouter i) (hΓZ i) hfZ
      (houterbuf i) (hclW i) h0 h1 hs.1 hs.2)
    stub hδ hstub hreserve
    (fun i s hs t ht _ => hroute i _ _ hs.2 ht.2)
  exact hres

/-! ## SV-17.16: general restoration through the whole network -/

/-- SV-17.16 (general restoration, Proposition 13.19(3) in strict form): one
deletion from the first necessary leaf contact before the first carrier visit
to the last necessary contact after the last visit, joined through the whole
recorded network at cost `≤ 2δ + L_T`, is a strict restoration below any
`r > 2δ + L_T`. No inactivity is used. -/
theorem general_strictRestoration_of_gates {X : Type*} [MetricSpace X]
    {D E : ExtMetric X} {c C : ℝ} (hcomp : MetricComparable D E c C)
    (f w : X → ℝ) {W : Set X} {A lam T : ℝ} (hA : 0 ≤ A) (hlam : 0 < lam)
    (hw : ∀ x, lam ≤ w x) (hT : C * A / lam ≤ T)
    (buffers : ℕ → Set X) {m : ℕ} (kgen : ℕ)
    (outer hole Γ : Fin m → Set X) (body Z : Set X)
    (houter : ∀ i, IsOpen (outer i)) (hholeouter : ∀ i, hole i ⊆ outer i)
    (hclW : ∀ i, closure (outer i) ⊆ W) (houterbuf : ∀ i, outer i ⊆ buffers kgen)
    (hΓ : ∀ i, IsClosed (Γ i)) (hΓouter : ∀ i, Γ i ⊆ outer i)
    (hZ : IsCompact Z) (hΓZ : ∀ i, Disjoint (Γ i) Z) (hfZ : ∀ x, 0 < f x → x ∈ Z)
    (hchart : ∀ i, GateAccessProperty E (outer i) (hole i) (Γ i) T)
    (P : C(unitInterval, X)) (hcurveE : WCurve E W (IccExtend zero_le_one P))
    (hspan : WSpan D w W A (IccExtend zero_le_one P))
    (h0 : IccExtend zero_le_one P 0 ∉ W) (h1 : IccExtend zero_le_one P 1 ∉ W)
    (witness : ∀ u ∈ Icc (0 : ℝ) 1, IccExtend zero_le_one P u ∈ Z →
      Nonempty (BodyVisitWitness (IccExtend zero_le_one P) hole body u))
    {δ Ltree r : ℝ} (hδ : 0 ≤ δ) (hL : 0 ≤ Ltree) (hr : 2 * δ + Ltree < r)
    (hroute : ∀ i j x y, x ∈ Γ i → y ∈ Γ j → ∃ Q : Path (E.pt x) (E.pt y),
      (∀ u, Q u ∈ E.pt '' buffers kgen) ∧
      LQGMetric.MetricGeometry.pathLength Q ≤ ENNReal.ofReal (2 * δ + Ltree)) :
    StrictRestoration E f buffers (ENNReal.ofReal r) P := by
  classical
  set Pe : ℝ → X := IccExtend zero_le_one P with hPe
  have hPc : Continuous Pe := P.continuous.Icc_extend'
  let Cset : Set ℝ := Icc 0 1 ∩ Pe ⁻¹' Z
  have hC : IsCompact Cset := isCompact_Icc.of_isClosed_subset
    (hPc.continuousOn.preimage_isClosed_of_isClosed isClosed_Icc hZ.isClosed) inter_subset_left
  have hout : ∀ t i, Pe t ∉ W → Pe t ∉ outer i :=
    fun t i ht h => ht (hclW i (subset_closure h))
  have hr0 : 0 < r := by linarith
  by_cases hCne : Cset.Nonempty
  swap
  · refine strictRestoration_of_no_visit E f buffers P hr0 fun u => not_lt.mp fun hpos => ?_
    refine hCne ⟨u, u.2, ?_⟩
    change Pe u ∈ Z
    rw [hPe, IccExtend_val]
    exact hfZ _ hpos
  obtain ⟨u0, hu0, hmin⟩ := hC.exists_isMinOn hCne continuousOn_id
  obtain ⟨u1, hu1, hmax⟩ := hC.exists_isMaxOn hCne continuousOn_id
  obtain ⟨w0⟩ := witness u0 hu0.1 hu0.2
  obtain ⟨w1⟩ := witness u1 hu1.1 hu1.2
  obtain ⟨s, hs, hsΓ⟩ := gate_contact_before hcomp hA hlam hw hT (houter _) (hholeouter _)
    (hclW _) (hchart w0.pastLeaf) hPc.continuousOn hcurveE hspan le_rfl w0.past_nonneg
    (w0.past_le.trans hu0.1.2) (hout 0 _ h0) w0.past_trigger
  obtain ⟨t, ht, htΓ⟩ := gate_contact_after hcomp hA hlam hw hT (houter _) (hholeouter _)
    (hclW _) (hchart w1.futureLeaf) hPc.continuousOn hcurveE hspan
    (hu1.1.1.trans w1.le_future) w1.future_le_one le_rfl w1.future_trigger (hout 1 _ h1)
  have hsI : s ∈ Icc (0 : ℝ) 1 := ⟨hs.1, hs.2.trans (w0.past_le.trans hu0.1.2)⟩
  have htI : t ∈ Icc (0 : ℝ) 1 := ⟨(hu1.1.1.trans w1.le_future).trans ht.1, ht.2⟩
  have hsu0 : s < u0 := lt_of_le_of_ne (hs.2.trans w0.past_le) fun h =>
    Set.disjoint_left.mp (hΓZ _) hsΓ (h ▸ hu0.2)
  have hu1t : u1 < t := lt_of_le_of_ne (w1.le_future.trans ht.1) fun h =>
    Set.disjoint_left.mp (hΓZ _) htΓ (h.symm ▸ hu1.2)
  have hsprops := contactTime_props f buffers (houter _) hZ.isClosed (hΓouter _) (hΓZ _) hfZ
    (houterbuf _) (hclW _) h0 h1 hsI hsΓ
  have htprops := contactTime_props f buffers (houter _) hZ.isClosed (hΓouter _) (hΓZ _) hfZ
    (houterbuf _) (hclW _) h0 h1 htI htΓ
  obtain ⟨Q, hQU, hQlen⟩ := hroute _ _ _ _ hsΓ htΓ
  have hst : s < t := (hsu0.trans_le (hmin hu1)).trans hu1t
  refine ⟨1, fun _ => s, fun _ => t, fun _ => kgen, ⟨⟨fun _ => ⟨hsprops.1, hst, htprops.2.1⟩,
      fun i j hij => absurd hij (by omega)⟩, ?_, fun _ => ⟨hsprops.2.2, htprops.2.2⟩, ?_⟩⟩
  · intro u hu
    by_contra hpos
    have huC : (u : ℝ) ∈ Cset := ⟨u.2, by
      change Pe u ∈ Z
      rw [hPe, IccExtend_val]
      exact hfZ _ (lt_of_not_ge hpos)⟩
    exact hu 0 ⟨hsu0.trans_le (hmin huC), (hmax huC).trans_lt hu1t⟩
  · simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton]
    exact (LQGMetric.MetricGeometry.internalEDist_le_pathLength Q hQU).trans_lt
      (hQlen.trans_lt ((ENNReal.ofReal_lt_ofReal_iff hr0).mpr hr))

end PositiveQMetric.S17

#print axioms PositiveQMetric.S17.slab_interval_hits_hole
#print axioms PositiveQMetric.S17.bodyVisitWitness_of_outerWall
#print axioms PositiveQMetric.S17.gate_contact_before
#print axioms PositiveQMetric.S17.gate_contact_after
#print axioms PositiveQMetric.S17.inactive_strictRestoration_of_gates
#print axioms PositiveQMetric.S17.general_strictRestoration_of_gates
