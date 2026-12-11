import PositiveQMetric.S17.Sufficiency
import PositiveQMetric.S17.OrderedCuts
import PositiveQMetric.S17.Certificates

/-!
# SV-17.12 contact paths and SV-17.14: cross-leaf body excursions are active

Definition 13.24(3)–(4) and Lemma 13.25, paper pp. 73–74, text lines
3887–3895 and 3948–3959.

* `exists_access_path_of_closedGate`: a point of a recorded closed contact
  test (`closedGateAccessSet`, threshold `δ₀`) has an actual `E`-path of cost
  `< δ` to an anchor, inside the compact connector constraint, for every
  `δ > δ₀` (the strict reserve `δ₀ < δ` absorbs the near-infimum choice).
* `active_of_cross_leaf_excursion` (SV-17.14): an original body excursion from
  one leaf gate to a different leaf gate crosses both cut slabs of the first
  leaf's protected mark in the order forced by `Φ_u < 1 ⇒ Φ_v = -1`,
  `Φ_v > -1 ⇒ Φ_u = 1`; each slab traversal meets its cut hole (SV-17.13);
  the cut gate charts give ordered original contacts in the two compact cut
  contact sets; the cut lower test and (13.20) make the intervening interval an
  active shortcut confined to `U`. Cut contacts may meet the positive carrier
  (ruling Q7 C1): no carrier condition is used here.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology
open scoped ENNReal

namespace PositiveQMetric.S17

/-- A point of a closed contact test has an actual short path to an anchor,
inside the compact connector constraint. -/
theorem exists_access_path_of_closedGate {X : Type*} (E : ExtMetric X)
    {K J H : Set X} (hJK : J ⊆ K) (hHK : H ⊆ K) {δ₀ δ : ℝ} (hδ₀ : 0 ≤ δ₀) (hδ : δ₀ < δ)
    {x : X} (hx : x ∈ closedGateAccessSet E K J H δ₀) :
    ∃ y ∈ H, ∃ γ : Path (E.pt x) (E.pt y), (∀ t, γ t ∈ E.pt '' K) ∧
      LQGMetric.MetricGeometry.pathLength γ < ENNReal.ofReal δ := by
  obtain ⟨y, hy, hxy⟩ := closedGateAccessSet_actual E hJK hHK hx
  have hlt : E.internal K (⟨x, hJK hx.1⟩, ⟨y, hHK hy⟩) < ENNReal.ofReal δ :=
    hxy.trans_lt ((ENNReal.ofReal_lt_ofReal_iff (hδ₀.trans_lt hδ)).mpr hδ)
  change (⨅ γ : {γ : Path (E.pt x) (E.pt y) // ∀ t, γ t ∈ E.pt '' K},
    LQGMetric.MetricGeometry.pathLength γ.1) < _ at hlt
  obtain ⟨γ, hγ⟩ := iInf_lt_iff.mp hlt
  exact ⟨y, hy, γ.1, γ.2, hγ⟩

/-- SV-17.14 (Lemma 13.25): an original body excursion between two different
leaf gates is an active shortcut. All data are literal: the fixed cut walls
(coordinates, slabs, compact lower tests in `D`), the cut gate charts at
cutoff `T ≥ C A / λ₋`, the compact cut contact sets with their cut lower test,
and the actual access/cut-arc/marked routes with their weight bounds. The
conclusion is the literal `ActiveInterval` with its interval inside `U`. -/
theorem active_of_cross_leaf_excursion {X : Type*} [MetricSpace X]
    {D E : ExtMetric X} {c C : ℝ} (hcomp : MetricComparable D E c C)
    {w : X → ℝ} {W U body : Set X}
    {A lamMinus lamPlus Bminus Bplus T δ ηcut b c1 cprime : ℝ}
    (hA : 0 ≤ A) (hlamMinus : 0 < lamMinus) (hwlow : ∀ x, lamMinus ≤ w x)
    (hT : C * A / lamMinus ≤ T) (hBminus : 0 < Bminus) (hBplus : 0 ≤ Bplus)
    (hlamPlus : 0 ≤ lamPlus) (hδ : 0 ≤ δ) (hηcut : 0 ≤ ηcut)
    (hcprime : 0 < cprime) (hc1 : cprime < c1)
    {m nr : ℕ} (leafOuter : Fin m → Set X) (leafMark : Fin m → Fin nr)
    (hmark : Function.Injective leafMark)
    (cutWall : Fin nr → Bool → CompactWallTest D)
    (hcutlow : ∀ R s, (cutWall R s).low = -(1 / 2))
    (hcuthigh : ∀ R s, (cutWall R s).high = 1 / 2)
    (hcompat : ∀ R x, x ∈ body →
      ((cutWall R false).coordinate x < 1 → (cutWall R true).coordinate x = -1) ∧
      (-1 < (cutWall R true).coordinate x → (cutWall R false).coordinate x = 1))
    (hown : ∀ i x, x ∈ leafOuter i →
      (cutWall (leafMark i) false).coordinate x = -1 ∧
      (cutWall (leafMark i) true).coordinate x = -1)
    (hother : ∀ i R x, R ≠ leafMark i → x ∈ leafOuter i →
      (cutWall R false).coordinate x = 1 ∧ (cutWall R true).coordinate x = 1)
    (hregion : ∀ R s, body ⊆ (cutWall R s).region)
    (hbodyW : body ⊆ W) (hbodyU : body ⊆ U)
    (hcutweight : ∀ R s x, x ∈ (cutWall R s).constraint → x ∉ (cutWall R s).holes →
      (cutWall R s).low ≤ (cutWall R s).coordinate x →
      (cutWall R s).coordinate x ≤ (cutWall R s).high → Bminus ≤ w x)
    (hwallres : ∀ R s, 2 * A < Bminus * (cutWall R s).lowerCost)
    (cutOuter cutHole cutΓ : Fin nr → Bool → Set X)
    (hcutOuter : ∀ R s, IsOpen (cutOuter R s))
    (hcutHole : ∀ R s, cutHole R s ⊆ cutOuter R s)
    (hcutW : ∀ R s, closure (cutOuter R s) ⊆ W)
    (hcutHoles : ∀ R s, (cutWall R s).holes ⊆ cutHole R s)
    (hleafcut : ∀ i R s, Disjoint (leafOuter i) (cutOuter R s))
    (hcutchart : ∀ R s, GateAccessProperty E (cutOuter R s) (cutHole R s) (cutΓ R s) T)
    (cutK : Fin nr → Set X) (hbodyK : ∀ R, body ⊆ cutK R)
    (cutLow markUpper : Fin nr → ℝ) (hcutLow : ∀ R, 0 < cutLow R)
    (hmarkUpper : ∀ R, 0 ≤ markUpper R)
    (hcutlower : ∀ R x y (hx : x ∈ cutK R) (hy : y ∈ cutK R),
      x ∈ cutΓ R false → y ∈ cutΓ R true →
      ENNReal.ofReal (cutLow R) ≤ D.internal (cutK R) (⟨x, hx⟩, ⟨y, hy⟩))
    (hroute : ∀ R x y, x ∈ cutΓ R false → y ∈ cutΓ R true →
      ∃ (p q : X) (left : Path (E.pt x) (E.pt p)) (right : Path (E.pt y) (E.pt q))
        (middle : Path (E.pt p) (E.pt q)),
        LQGMetric.MetricGeometry.pathLength left ≤ ENNReal.ofReal δ ∧
        LQGMetric.MetricGeometry.pathLength right ≤ ENNReal.ofReal δ ∧
        LQGMetric.MetricGeometry.pathLength middle ≤ ENNReal.ofReal (markUpper R + 2 * ηcut) ∧
        (∀ r, w (E.val (left r)) ≤ Bplus) ∧ (∀ r, w (E.val (right r)) ≤ Bplus) ∧
        (∀ r, w (E.val (middle r)) ≤ lamPlus) ∧
        (∀ r, E.val (left r) ∈ U) ∧ (∀ r, E.val (right r) ∈ U) ∧
        (∀ r, E.val (middle r) ∈ U))
    (hshort : ∀ R, 2 * Bplus * δ + lamPlus * (markUpper R + 2 * ηcut) <
      cprime * lamMinus * cutLow R)
    (hthr : ∀ R, b < lamMinus * cutLow R)
    {P : ℝ → X} (hPc : ContinuousOn P (Icc 0 1)) (hcurveD : WCurve D W P)
    (hcurveE : WCurve E W P) (hspan : WSpan D w W A P) :
    ∀ i j, i ≠ j → ∀ a e, 0 ≤ a → a ≤ e → e ≤ 1 → P a ∈ leafOuter i →
      P e ∈ leafOuter j → MapsTo P (Icc a e) body → ActiveInterval D E w U b c1 P := by
  intro i j hij a e ha hae he hPa hPe hbody
  set R := leafMark i with hRdef
  have hRj : R ≠ leafMark j := fun h => hij (hmark h)
  have hsub : Icc a e ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc ha he
  have hu : ContinuousOn (fun r => (cutWall R false).coordinate (P r)) (Icc a e) :=
    (cutWall R false).coordinate.continuous.comp_continuousOn (hPc.mono hsub)
  have hv : ContinuousOn (fun r => (cutWall R true).coordinate (P r)) (Icc a e) :=
    (cutWall R true).coordinate.continuous.comp_continuousOn (hPc.mono hsub)
  obtain ⟨a0, a1, b0, b1, ha0, ha01, ha1b0, hb01, hb1, hua0, hua1, hvb0, hvb1, huint,
      hvint⟩ := ordered_cut_traversals hae hu hv (hown i _ hPa).1 (hown i _ hPa).2
    (hother j R _ hRj hPe).1 (hother j R _ hRj hPe).2
    (fun r hr hlt => (hcompat R _ (hbody hr)).1 hlt)
    (fun r hr hlt => (hcompat R _ (hbody hr)).2 hlt)
  -- each cut slab traversal meets its cut hole (SV-17.13)
  have hole_of (side : Bool) {s t : ℝ} (hs : a ≤ s) (hst : s ≤ t) (ht : t ≤ e)
      (hslab : MapsTo (fun r => (cutWall R side).coordinate (P r)) (Icc s t)
        (Icc (-(1 / 2 : ℝ)) (1 / 2)))
      (hends : (cutWall R side).coordinate (P s) = -(1 / 2) ∧
        (cutWall R side).coordinate (P t) = 1 / 2) :
      ∃ h ∈ Icc s t, P h ∈ cutHole R side := by
    have hst01 : Icc s t ⊆ Icc (0 : ℝ) 1 := (Icc_subset_Icc hs ht).trans hsub
    have hstW : MapsTo P (Icc s t) W := fun r hr => hbodyW (hbody (Icc_subset_Icc hs ht hr))
    obtain ⟨h, hh, hhole⟩ := slab_interval_hits_hole (cutWall R side) hst
      (hcurveD s t (hst01 (left_mem_Icc.mpr hst)).1 hst (hst01 (right_mem_Icc.mpr hst)).2 hstW)
      (fun r hr => hregion R side (hbody (Icc_subset_Icc hs ht hr)))
      (fun r hr => by rw [hcutlow, hcuthigh]; exact hslab hr)
      (Or.inl ⟨by rw [hcutlow]; exact hends.1, by rw [hcuthigh]; exact hends.2⟩)
      hA hBminus (hwallres R side) (hcutweight R side)
      (hspan s t (hst01 (left_mem_Icc.mpr hst)).1 hst (hst01 (right_mem_Icc.mpr hst)).2 hstW)
    exact ⟨h, hh, hcutHoles R side hhole⟩
  obtain ⟨hu', hhu', hholeu⟩ := hole_of false ha0 ha01 (ha1b0.le.trans (hb01.trans hb1))
    huint ⟨hua0, hua1⟩
  obtain ⟨hv', hhv', hholev⟩ := hole_of true ((ha0.trans ha01).trans ha1b0.le) hb01 hb1
    hvint ⟨hvb0, hvb1⟩
  -- ordered original contacts in the two compact cut contact sets
  obtain ⟨s, hs, hsΓ⟩ := gate_contact_before hcomp hA hlamMinus hwlow hT (hcutOuter R false)
    (hcutHole R false) (hcutW R false) (hcutchart R false) hPc hcurveE hspan ha
    (ha0.trans hhu'.1) (hhu'.2.trans (ha1b0.le.trans (hb01.trans hb1)) |>.trans he)
    (fun h => Set.disjoint_left.mp (hleafcut i R false) hPa h) hholeu
  obtain ⟨t, ht, htΓ⟩ := gate_contact_after hcomp hA hlamMinus hwlow hT (hcutOuter R true)
    (hcutHole R true) (hcutW R true) (hcutchart R true) hPc hcurveE hspan
    (ha.trans ((ha0.trans ha01).trans (ha1b0.le.trans hhv'.1))) (hhv'.2.trans hb1) he
    hholev (fun h => Set.disjoint_left.mp (hleafcut j R true) hPe h)
  have hst : s < t := (hs.2.trans hhu'.2).trans_lt (ha1b0.trans_le (hhv'.1.trans ht.1))
  have hsae : Icc s t ⊆ Icc a e := Icc_subset_Icc hs.1 ht.2
  have hPU : MapsTo P (Icc s t) U := fun r hr => hbodyU (hbody (hsae hr))
  have hPK : MapsTo P (Icc s t) (cutK R) := fun r hr => hbodyK R (hbody (hsae hr))
  obtain ⟨p, q, left, right, middle, hl, hr, hm, hwl, hwr, hwm, hlU, hrU, hmU⟩ :=
    hroute R (P s) (P t) hsΓ htΓ
  exact active_of_cut_access_paths D E w U (cutK R) P (ha.trans hs.1) hst (ht.2.trans he)
    (hcurveD s t (ha.trans hs.1) hst.le (ht.2.trans he) fun r hr => hbodyW (hbody (hsae hr)))
    hPU hPK hlamMinus
    (hcutLow R) (fun r _ => hwlow _)
    (hcutlower R (P s) (P t) (hPK (left_mem_Icc.mpr hst.le)) (hPK (right_mem_Icc.mpr hst.le))
      hsΓ htΓ)
    (hthr R) hcprime hc1 hBplus hδ (by linarith [hmarkUpper R]) hlamPlus left right middle
    hl hr hm hwl hwr hwm hlU hrU hmU (hshort R)

end PositiveQMetric.S17

#print axioms PositiveQMetric.S17.exists_access_path_of_closedGate
#print axioms PositiveQMetric.S17.active_of_cross_leaf_excursion
