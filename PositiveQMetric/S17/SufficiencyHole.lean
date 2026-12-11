import PositiveQMetric.S17.Sufficiency
import PositiveQMetric.S17.HoleContacts
import PositiveQMetric.S17.StrictCharts

/-!
# SV-17.15–16 under Repair D: gate contact sets avoid only the gate hole

Lemma 13.25 (paper pp. 74–75, text lines 3954–3982) and Lemma 13.26 (text lines 4023–4053),
in the form compatible with Proposition 13.19's literal construction (finding F1 of this packet).

`inactive_strictRestoration_of_gates` and `general_strictRestoration_of_gates`
(`Sufficiency.lean`) assumed the leaf contact sets `Γ i` disjoint from the positive carrier `Z`.
Under Prop. 13.19's construction (weight `λ < 1` on the whole tree `T`) the carrier can enter
the leaf holes, and contact sets cannot be kept off `Z`. Here the only geometric requirement is
`Disjoint (Γ i) (hole i)` — the contact bands of an annular chart lie outside its inner cube —
and the strict restoration event `B_21.StrictRestoration` follows unchanged: strict bracketing
comes from the hole, endpoint safety from the ordering of the deletions
(`HoleContacts.lean`).
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology
open scoped ENNReal

namespace PositiveQMetric.S17

/-- Endpoint safety from a carrier-free position: a point of the open gate buffer not in the
closed carrier is a safe restoration endpoint. -/
theorem restorationSafe_of_not_mem_carrier {X : Type*} [MetricSpace X] (f : X → ℝ)
    {U O Z : Set X} (hO : IsOpen O) (hOU : O ⊆ U) (hZ : IsClosed Z)
    (hfZ : ∀ x, 0 < f x → x ∈ Z) {x : X} (hxO : x ∈ O) (hxZ : x ∉ Z) :
    x ∈ restorationSafe f U :=
  mem_restorationSafe_iff.mpr ⟨O ∩ Zᶜ, hO.inter hZ.isOpen_compl, ⟨hxO, hxZ⟩,
    inter_subset_left.trans hOU, fun y hy => not_lt.mp fun h => hy.2 (hfZ y h)⟩

/-- SV-17.15 (Lemma 13.25, inactive case) under Repair D: as
`inactive_strictRestoration_of_gates`, with the carrier condition `Disjoint (Γ i) Z` on the
contact sets replaced by `Disjoint (Γ i) (hole i)`. -/
theorem inactive_strictRestoration_of_gates_hole {X : Type*} [MetricSpace X]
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
    (hΓhole : ∀ i, Disjoint (Γ i) (hole i))
    (hZ : IsCompact Z) (hfZ : ∀ x, 0 < f x → x ∈ Z)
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
  have hZC : ∀ u : unitInterval, P u ∈ Z → (u : ℝ) ∈ Cset := fun u hu => ⟨u.2, by
    change Pe u ∈ Z
    rw [hPe, IccExtend_val]
    exact hu⟩
  by_cases hCne : Cset.Nonempty
  swap
  · refine strictRestoration_of_no_visit E f buffers P heps fun u => not_lt.mp fun hpos => ?_
    exact hCne ⟨u, hZC u (hfZ _ hpos)⟩
  obtain ⟨u0, hu0⟩ := hCne
  obtain ⟨wit⟩ := witness u0 hu0.1 hu0.2
  have : Nonempty (Fin m) := ⟨wit.pastLeaf⟩
  obtain ⟨label, hbefore, hafter, hfresh⟩ := fresh_contacts_of_body_witnesses_hole Pe hole outer
    body hholeouter contacts Cset (fun i t ht => hΓouter i ht.2)
    (fun i t ht hth => Set.disjoint_left.mp (hΓhole i) ht.2 hth)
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
  have hgate : ∀ i s, s ∈ contacts i → 0 < s ∧ s < 1 ∧ Pe s ∈ outer i := by
    intro i s hs
    refine ⟨lt_of_le_of_ne hs.1.1 ?_, lt_of_le_of_ne hs.1.2 ?_, hΓouter i hs.2⟩
    · rintro rfl; exact hout 0 i h0 (hΓouter i hs.2)
    · rintro rfl; exact hout 1 i h1 (hΓouter i hs.2)
  obtain ⟨hres, -⟩ := strictRestoration_of_fresh_contacts_hole E f buffers P gateIndex contacts
    label hcontacts Z hZ.isClosed hfZ Cset hC hZC (fun u hu => hu.1.1) hbefore hafter hfresh
    outer houter houterbuf hgate stub hδ hstub hreserve
    (fun i s hs t ht _ => hroute i _ _ hs.2 ht.2)
  exact hres

/-- SV-17.16 (general restoration) under Repair D: as `general_strictRestoration_of_gates`,
with `Disjoint (Γ i) Z` replaced by `Disjoint (Γ i) (hole i)`. The first contact precedes the
first carrier visit and the last contact follows the last one, so both endpoints are
carrier-free. -/
theorem general_strictRestoration_of_gates_hole {X : Type*} [MetricSpace X]
    {D E : ExtMetric X} {c C : ℝ} (hcomp : MetricComparable D E c C)
    (f w : X → ℝ) {W : Set X} {A lam T : ℝ} (hA : 0 ≤ A) (hlam : 0 < lam)
    (hw : ∀ x, lam ≤ w x) (hT : C * A / lam ≤ T)
    (buffers : ℕ → Set X) {m : ℕ} (kgen : ℕ)
    (outer hole Γ : Fin m → Set X) (body Z : Set X)
    (houter : ∀ i, IsOpen (outer i)) (hholeouter : ∀ i, hole i ⊆ outer i)
    (hclW : ∀ i, closure (outer i) ⊆ W) (houterbuf : ∀ i, outer i ⊆ buffers kgen)
    (hΓouter : ∀ i, Γ i ⊆ outer i) (hΓhole : ∀ i, Disjoint (Γ i) (hole i))
    (hZ : IsCompact Z) (hfZ : ∀ x, 0 < f x → x ∈ Z)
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
  -- strictness from the hole: equality would put the contact at the hole visit
  have hspast : s < w0.past := lt_of_le_of_ne hs.2 fun h =>
    Set.disjoint_left.mp (hΓhole _) hsΓ (h ▸ w0.past_trigger)
  have hsu0 : s < u0 := hspast.trans_le w0.past_le
  have hfutt : w1.future < t := lt_of_le_of_ne ht.1 fun h =>
    Set.disjoint_left.mp (hΓhole _) htΓ (h.symm ▸ w1.future_trigger)
  have hu1t : u1 < t := w1.le_future.trans_lt hfutt
  -- the endpoints are carrier-free: they lie outside `[min C, max C]`
  have hsZ : Pe s ∉ Z := fun hz => absurd (hmin ⟨hsI, hz⟩) (not_le.mpr hsu0)
  have htZ : Pe t ∉ Z := fun hz => absurd (hmax ⟨htI, hz⟩) (not_le.mpr hu1t)
  have hs0 : 0 < s := lt_of_le_of_ne hsI.1 (by rintro rfl; exact hout 0 _ h0 (hΓouter _ hsΓ))
  have ht1 : t < 1 := lt_of_le_of_ne htI.2 (by rintro rfl; exact hout 1 _ h1 (hΓouter _ htΓ))
  obtain ⟨Q, hQU, hQlen⟩ := hroute _ _ _ _ hsΓ htΓ
  have hst : s < t := (hsu0.trans_le (hmin hu1)).trans hu1t
  refine ⟨1, fun _ => s, fun _ => t, fun _ => kgen, ⟨⟨fun _ => ⟨hs0, hst, ht1⟩,
      fun i j hij => absurd hij (by omega)⟩, ?_, fun _ =>
        ⟨restorationSafe_of_not_mem_carrier f (houter _) (houterbuf _) hZ.isClosed hfZ
          (hΓouter _ hsΓ) hsZ,
         restorationSafe_of_not_mem_carrier f (houter _) (houterbuf _) hZ.isClosed hfZ
          (hΓouter _ htΓ) htZ⟩, ?_⟩⟩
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


/-! ## Strict gate charts (`StrictCharts.lean`): no carrier or hole condition on contacts -/

/-- The strict past gate reading (`hpast` of `fresh_contacts_of_body_witnesses_strict`):
reading backward from a hole visit to the last exit from the gate buffer gives an
original arm inside the closed buffer; the chart gives a contact on it. -/
theorem gate_contact_before_strict {X : Type*} [TopologicalSpace X] {D E : ExtMetric X}
    {c C : ℝ} (hcomp : MetricComparable D E c C) {w : X → ℝ} {W : Set X}
    {A lam T : ℝ} (hA : 0 ≤ A) (hlam : 0 < lam) (hw : ∀ x, lam ≤ w x)
    (hT : C * A / lam ≤ T) {outer hole Γ : Set X} (houter : IsOpen outer)
    (hholeouter : hole ⊆ outer) (hclW : closure outer ⊆ W)
    (hchart : StrictGateAccess E outer hole Γ T)
    {P : ℝ → X} (hPc : ContinuousOn P (Icc 0 1)) (hcurveE : WCurve E W P)
    (hspan : WSpan D w W A P)
    {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1)
    (hPa : P a ∉ outer) (hPb : P b ∈ hole) :
    ∃ s, s ∈ Ico a b ∧ P s ∈ Γ := by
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
  obtain ⟨s, hs, hsΓ⟩ := (hchart P a' b ha'b.le
    (hPc.mono (Icc_subset_Icc (ha.trans ha'.1.1) hb))
    (hcurveE a' b (ha.trans ha'.1.1) ha'b.le hb hmapW) hEab).1
    ⟨ha'.2, hPb, fun r hr => hin r hr⟩
  exact ⟨s, ⟨ha'.1.1.trans hs.1, hs.2⟩, hsΓ⟩

/-- The strict future gate reading (`hfuture` of `fresh_contacts_of_body_witnesses_strict`). -/
theorem gate_contact_after_strict {X : Type*} [TopologicalSpace X] {D E : ExtMetric X}
    {c C : ℝ} (hcomp : MetricComparable D E c C) {w : X → ℝ} {W : Set X}
    {A lam T : ℝ} (hA : 0 ≤ A) (hlam : 0 < lam) (hw : ∀ x, lam ≤ w x)
    (hT : C * A / lam ≤ T) {outer hole Γ : Set X} (houter : IsOpen outer)
    (hholeouter : hole ⊆ outer) (hclW : closure outer ⊆ W)
    (hchart : StrictGateAccess E outer hole Γ T)
    {P : ℝ → X} (hPc : ContinuousOn P (Icc 0 1)) (hcurveE : WCurve E W P)
    (hspan : WSpan D w W A P)
    {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1)
    (hPa : P a ∈ hole) (hPb : P b ∉ outer) :
    ∃ s, s ∈ Ioc a b ∧ P s ∈ Γ := by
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
  obtain ⟨s, hs, hsΓ⟩ := (hchart P a b' hab'.le
    (hPc.mono (Icc_subset_Icc ha (hb'.1.2.trans hb)))
    (hcurveE a b' ha hab'.le (hb'.1.2.trans hb) hmapW) hEab).2
    ⟨hPa, hb'.2, fun r hr => hin r hr⟩
  exact ⟨s, ⟨hs.1, hs.2.trans hb'.1.2⟩, hsΓ⟩

/-- SV-17.15 (Lemma 13.25, inactive case) with strict gate charts (F1 resolved): as
`inactive_strictRestoration_of_gates`, with no condition relating the contact sets to the
carrier `Z` or to the holes; the charts are `StrictGateAccess`. -/
theorem inactive_strictRestoration_of_strictGates {X : Type*} [MetricSpace X]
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
    (hZ : IsCompact Z) (hfZ : ∀ x, 0 < f x → x ∈ Z)
    (hchart : ∀ i, StrictGateAccess E (outer i) (hole i) (Γ i) T)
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
  have hZC : ∀ u : unitInterval, P u ∈ Z → (u : ℝ) ∈ Cset := fun u hu => ⟨u.2, by
    change Pe u ∈ Z
    rw [hPe, IccExtend_val]
    exact hu⟩
  by_cases hCne : Cset.Nonempty
  swap
  · refine strictRestoration_of_no_visit E f buffers P heps fun u => not_lt.mp fun hpos => ?_
    exact hCne ⟨u, hZC u (hfZ _ hpos)⟩
  obtain ⟨u0, hu0⟩ := hCne
  obtain ⟨wit⟩ := witness u0 hu0.1 hu0.2
  have : Nonempty (Fin m) := ⟨wit.pastLeaf⟩
  obtain ⟨label, hbefore, hafter, hfresh⟩ := fresh_contacts_of_body_witnesses_strict Pe hole
    outer body hholeouter contacts Cset (fun i t ht => hΓouter i ht.2)
    hdisj (fun i => hout 0 i h0) (fun i => hout 1 i h1)
    (fun i a b ha hab hb hPa hPb => by
      obtain ⟨s, hs, hsΓ⟩ := gate_contact_before_strict hcomp hA hlam hw hT (houter i)
        (hholeouter i) (hclW i) (hchart i) hPc.continuousOn hcurveE hspan ha hab hb hPa hPb
      exact ⟨s, ⟨⟨ha.trans hs.1, hs.2.le.trans hb⟩, hsΓ⟩, hs.1, hs.2⟩)
    (fun i a b ha hab hb hPa hPb => by
      obtain ⟨s, hs, hsΓ⟩ := gate_contact_after_strict hcomp hA hlam hw hT (houter i)
        (hholeouter i) (hclW i) (hchart i) hPc.continuousOn hcurveE hspan ha hab hb hPa hPb
      exact ⟨s, ⟨⟨ha.trans hs.1.le, hs.2.trans hb⟩, hsΓ⟩, hs.1, hs.2⟩)
    Active hinactive hcross (fun u hu => Classical.choice (witness u hu.1 hu.2))
  have hgate : ∀ i s, s ∈ contacts i → 0 < s ∧ s < 1 ∧ Pe s ∈ outer i := by
    intro i s hs
    refine ⟨lt_of_le_of_ne hs.1.1 ?_, lt_of_le_of_ne hs.1.2 ?_, hΓouter i hs.2⟩
    · rintro rfl; exact hout 0 i h0 (hΓouter i hs.2)
    · rintro rfl; exact hout 1 i h1 (hΓouter i hs.2)
  obtain ⟨hres, -⟩ := strictRestoration_of_fresh_contacts_hole E f buffers P gateIndex contacts
    label hcontacts Z hZ.isClosed hfZ Cset hC hZC (fun u hu => hu.1.1) hbefore hafter hfresh
    outer houter houterbuf hgate stub hδ hstub hreserve
    (fun i s hs t ht _ => hroute i _ _ hs.2 ht.2)
  exact hres

/-- SV-17.16 (general restoration) with strict gate charts: as
`general_strictRestoration_of_gates`, with no condition relating contact sets to the carrier.
The first contact precedes the first carrier visit and the last contact follows the last one,
so both endpoints are carrier-free. -/
theorem general_strictRestoration_of_strictGates {X : Type*} [MetricSpace X]
    {D E : ExtMetric X} {c C : ℝ} (hcomp : MetricComparable D E c C)
    (f w : X → ℝ) {W : Set X} {A lam T : ℝ} (hA : 0 ≤ A) (hlam : 0 < lam)
    (hw : ∀ x, lam ≤ w x) (hT : C * A / lam ≤ T)
    (buffers : ℕ → Set X) {m : ℕ} (kgen : ℕ)
    (outer hole Γ : Fin m → Set X) (body Z : Set X)
    (houter : ∀ i, IsOpen (outer i)) (hholeouter : ∀ i, hole i ⊆ outer i)
    (hclW : ∀ i, closure (outer i) ⊆ W) (houterbuf : ∀ i, outer i ⊆ buffers kgen)
    (hΓouter : ∀ i, Γ i ⊆ outer i)
    (hZ : IsCompact Z) (hfZ : ∀ x, 0 < f x → x ∈ Z)
    (hchart : ∀ i, StrictGateAccess E (outer i) (hole i) (Γ i) T)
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
  obtain ⟨s, hs, hsΓ⟩ := gate_contact_before_strict hcomp hA hlam hw hT (houter _) (hholeouter _)
    (hclW _) (hchart w0.pastLeaf) hPc.continuousOn hcurveE hspan le_rfl w0.past_nonneg
    (w0.past_le.trans hu0.1.2) (hout 0 _ h0) w0.past_trigger
  obtain ⟨t, ht, htΓ⟩ := gate_contact_after_strict hcomp hA hlam hw hT (houter _) (hholeouter _)
    (hclW _) (hchart w1.futureLeaf) hPc.continuousOn hcurveE hspan
    (hu1.1.1.trans w1.le_future) w1.future_le_one le_rfl w1.future_trigger (hout 1 _ h1)
  have hsI : s ∈ Icc (0 : ℝ) 1 := ⟨hs.1, hs.2.le.trans (w0.past_le.trans hu0.1.2)⟩
  have htI : t ∈ Icc (0 : ℝ) 1 := ⟨(hu1.1.1.trans w1.le_future).trans ht.1.le, ht.2⟩
  -- strictness from the strict charts
  have hspast : s < w0.past := hs.2
  have hsu0 : s < u0 := hspast.trans_le w0.past_le
  have hfutt : w1.future < t := ht.1
  have hu1t : u1 < t := w1.le_future.trans_lt hfutt
  -- the endpoints are carrier-free: they lie outside `[min C, max C]`
  have hsZ : Pe s ∉ Z := fun hz => absurd (hmin ⟨hsI, hz⟩) (not_le.mpr hsu0)
  have htZ : Pe t ∉ Z := fun hz => absurd (hmax ⟨htI, hz⟩) (not_le.mpr hu1t)
  have hs0 : 0 < s := lt_of_le_of_ne hsI.1 (by rintro rfl; exact hout 0 _ h0 (hΓouter _ hsΓ))
  have ht1 : t < 1 := lt_of_le_of_ne htI.2 (by rintro rfl; exact hout 1 _ h1 (hΓouter _ htΓ))
  obtain ⟨Q, hQU, hQlen⟩ := hroute _ _ _ _ hsΓ htΓ
  have hst : s < t := (hsu0.trans_le (hmin hu1)).trans hu1t
  refine ⟨1, fun _ => s, fun _ => t, fun _ => kgen, ⟨⟨fun _ => ⟨hs0, hst, ht1⟩,
      fun i j hij => absurd hij (by omega)⟩, ?_, fun _ =>
        ⟨restorationSafe_of_not_mem_carrier f (houter _) (houterbuf _) hZ.isClosed hfZ
          (hΓouter _ hsΓ) hsZ,
         restorationSafe_of_not_mem_carrier f (houter _) (houterbuf _) hZ.isClosed hfZ
          (hΓouter _ htΓ) htZ⟩, ?_⟩⟩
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

#print axioms PositiveQMetric.S17.restorationSafe_of_not_mem_carrier
#print axioms PositiveQMetric.S17.inactive_strictRestoration_of_gates_hole
#print axioms PositiveQMetric.S17.general_strictRestoration_of_gates_hole
#print axioms PositiveQMetric.S17.gate_contact_before_strict
#print axioms PositiveQMetric.S17.gate_contact_after_strict
#print axioms PositiveQMetric.S17.inactive_strictRestoration_of_strictGates
#print axioms PositiveQMetric.S17.general_strictRestoration_of_strictGates
