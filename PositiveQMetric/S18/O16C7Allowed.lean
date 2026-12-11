import PositiveQMetric.S18.O16C7Cap

/-!
# O16C7: the survivor scene with its forbidden pairs exposed, and record C7d

The record's span conjunct (R8 repair 1) asks for event 4's span clause at **every** `Z ⊆ S0`.
O11C7 in its corrected forms (`t18F4_o11C7b`, `t18F4_o11C7pc`) proves it only for the **allowed** subsets
(no two labels closer than `Hsep`), and the landed form "for all `Z ⊆ S0`" is false in general without
the separation premise (S) (planning/reports/O11C7.md §1.5). The survivor scene only needs outputs on
allowed subsets for its own `Fpair`, but the landed scene chain returns `Nonempty (scene …)`, which hides
`Fpair`. This file copies that chain (`survivorSceneAVisE_of_labelsPdF`, `…_full_of_labelsPdF`,
`…_full_on_commonPathPdF`, `…2_of_full`, `…2_of_labelsPdF`, `.scene`, `.data`, `.core`), changing only the
conclusions to `∃ sc, sc.Fpair = s18Forbidden S0 z Hsep` (and `L'.z = L.z ∧ L'.Hsep = L.Hsep` for the core
and data steps). The proofs are verbatim. Then record **C7d** = record C7c with the span conjunct on the
core's allowed subsets, and its field theorem.
-/

set_option autoImplicit false

noncomputable section

namespace PositiveQMetric

open Set
open scoped _root_.ENNReal

section
open Set LQGMetric.MetricGeometry
open scoped _root_.ENNReal

open Classical in
/-- **A survivor scene from the labels' working data** (insertion only from entrance contacts to the last visit). The window fields
(`V`, `c`, `d`, closedness, disjointness, charges), the insertion routes, the
profile vanishing and separation of `S18SurvivorScene` are **constructed** from:
the labels' sites, radii and closed contact regions `Γ i` (containing the middle
shells), the cover's visit and far points, the labels' middle-shell lower crossings
`m i` (`≥ a q S` and `≥ a_i`), S17's strict insertion obligation on each `Γ i` in the
label's region `W i`, profiles supported in `interior (Γ i)`, contact regions of
non-forbidden labels disjoint and their profiles vanishing on each other's `W`, and
menu endpoints outside the contact regions. The selector, activity count,
restoration (`hrestore_of_pathObligations`), near-maximality (`hnear_of_nearMax`),
constants and the output event are passed through. -/
theorem o16c7d_sceneOfLabelsPdF {d : ℕ} {α : Type*} [DecidableEq α]
    (D E : ExtMetric (Space d)) (K : Set (Space d)) (S0 : Finset α) (k r : ℕ) (q : ℝ)
    (Out : Finset α → Prop) (f : α → Space d → ℝ) {ξ : ℝ} (hξ : 0 ≤ ξ)
    (P : ℝ → Space d) {L : ℝ} (hL : 0 ≤ L) (hP : D.IsCurve P 0 L) (hPK : MapsTo P (Icc 0 L) K)
    (hunit : HasUnitSpeedOn (D.pt ∘ P) (Icc 0 L)) (hcont : ContinuousOn P (Icc 0 L))
    (hk : 1 ≤ k) (Xf : ℕ) (Fpair : α → Finset α) (hF : ∀ i ∈ S0, (Fpair i).card ≤ Xf)
    (hNk : 2 * k ≤ S0.card) (hN : 2 * Xf * (k * (k - 1)) + 1 ≤ S0.card)
    -- the labels' geometry
    (z : α → Space d) (rad m : α → ℝ) (hrad : ∀ i ∈ S0, 0 < rad i)
    (Γ W : α → Set (Space d)) (hΓ : ∀ i ∈ S0, IsClosed (Γ i))
    (hshell : ∀ i ∈ S0, {x | rad i ≤ cubicalRadius (x - z i) ∧
      cubicalRadius (x - z i) ≤ 2 * rad i} ⊆ Γ i)
    (τ₀ : α → ℝ) (hτ₀ : ∀ i ∈ S0, τ₀ i ∈ Icc 0 L)
    (hvisit : ∀ i ∈ S0, cubicalRadius (P (τ₀ i) - z i) < rad i / 2)
    (hfar : ∀ i ∈ S0, ∃ t ∈ Icc (τ₀ i) L, 3 * rad i ≤ cubicalRadius (P t - z i))
    (hlow : ∀ i ∈ S0, MiddleShellLowerCrossing D (z i) (rad i) (m i))
    (hΓdisj : ∀ i ∈ S0, ∀ j ∈ S0, i ≠ j → j ∉ Fpair i → Disjoint (Γ i) (Γ j))
    (hend0 : ∀ i ∈ S0, P 0 ∉ Γ i) (hendL : ∀ i ∈ S0, P L ∉ Γ i)
    (hsupp : ∀ i ∈ S0, tsupport (f i) ⊆ interior (Γ i))
    (hWK : ∀ i ∈ S0, W i ⊆ K)
    (hsepW : ∀ i ∈ S0, ∀ j ∈ S0, i ≠ j → j ∉ Fpair i → Disjoint (tsupport (f j)) (W i))
    -- C7-Core: the far radius of each label (far gaps start at `ρ ≥ fr`)
    (fr : α → ℝ) (hΓfr : ∀ i ∈ S0, ∀ w ∈ Γ i, cubicalRadius (w - z i) < fr i)
    (hfr0 : ∀ i ∈ S0, fr i < cubicalRadius (P 0 - z i))
    (hfrdisj : ∀ i ∈ S0, ∀ j ∈ S0, i ≠ j → j ∉ Fpair i → ∀ w,
      cubicalRadius (w - z i) ≤ fr i → fr j < cubicalRadius (w - z j))
    (aI : α → ℝ) (haI : ∀ i ∈ S0, 0 ≤ aI i)
    -- S17's insertion obligation on the contact regions
    (hinsΓ : ∀ i ∈ S0, ∀ τ ∈ Ioo 0 L, P τ ∈ Γ i → ∀ σ, 0 ≤ σ → σ < τ → fr i ≤ cubicalRadius (P σ - z i) →
      (∀ s ∈ Ico σ τ, P s ∉ Γ i) →
      D.weightedDistOn (fun z' => Real.exp (-ξ * f i z')) (W i)
        (P τ, P (s18pdLastVisit P L (Γ i))) < ENNReal.ofReal (aI i / 2))
    {a S : ℝ} (hq : 0 < q) (hS : 0 < S)
    (hmcharge : ∀ i ∈ S0, aI i ≤ m i) (hmLB : ∀ i ∈ S0, a * q * S ≤ m i)
    -- passed through
    (sel : Finset α → (ℝ → Space d) × ℝ × ℝ)
    (hsel : ∀ Z, S18AllowedSubset S0 Fpair Z → D.IsCurve (sel Z).1 (sel Z).2.1 (sel Z).2.2 ∧
      MapsTo (sel Z).1 (Icc (sel Z).2.1 (sel Z).2.2) K ∧
      (sel Z).1 (sel Z).2.1 = P 0 ∧ (sel Z).1 (sel Z).2.2 = P L ∧
      D.weightedLen (discountWeight f ξ Z) (sel Z).1 (sel Z).2.1 (sel Z).2.2 =
        D.weightedDistOn (discountWeight f ξ Z) K (P 0, P L))
    (act : Finset α → ℕ) (hact : ∀ Z, act Z ≤ Z.card)
    {C Arest inactive δ H : ℝ} (hC : 0 < C) (ha : 0 < a) (hH : 1 ≤ H)
    (hArest0 : 0 ≤ Arest) (hrest : Arest ≤ H) (hinact0 : 0 ≤ inactive)
    (hinactH : inactive ≤ H) (hinactive : inactive < C * (a / 2) / 16)
    (herror : δ / q ≤ C * (a / 2) / 4)
    (hrestore : ∀ Z, S18AllowedSubset S0 Fpair Z →
      (∀ i ∈ Z, ∃ t ∈ Icc (sel Z).2.1 (sel Z).2.2, 0 < f i ((sel Z).1 t)) →
      E.internal K (⟨P 0, hPK (left_mem_Icc.mpr hL)⟩, ⟨P L, hPK (right_mem_Icc.mpr hL)⟩) ≤
        ENNReal.ofReal C * D.weightedDistOn (discountWeight f ξ Z) K (P 0, P L) +
          ENNReal.ofReal (2 * Arest * act Z * q * S +
            2 * inactive * ((Z.card : ℝ) - act Z) * q * S))
    (hnear : ENNReal.ofReal (C * L - δ * S) ≤
      E.internal K (⟨P 0, hPK (left_mem_Icc.mpr hL)⟩, ⟨P L, hPK (right_mem_Icc.mpr hL)⟩))
    (hr : (r : ℝ) ≤ min (1 / 2) (C * (a / 2) / (8 * H)) * k)
    (hout : ∀ Z, S18AllowedSubset S0 Fpair Z → S18SurvivorCert D K f ξ P L sel act C a H q S k Z → Out Z) :
    ∃ sc : S18SurvivorSceneAVisE D E K S0 k r q Out, sc.Fpair = Fpair := by
  let V : α → Set ℝ := fun i => {τ | τ ∈ Icc 0 L ∧ P τ ∈ Γ i}
  have hwin : ∀ i ∈ S0, IsClosed (V i) ∧ ∃ c e : ℝ, c < e ∧ Icc c e ⊆ V i ∧ m i ≤ e - c :=
    fun i hi => label_window D P hcont hunit (z i) (hrad i hi) (Γ i) (hΓ i hi) (hshell i hi)
      (hτ₀ i hi) (hvisit i hi) (hfar i hi) (hlow i hi)
  have hcross : ∀ i ∈ S0, ∃ c e : ℝ, c < e ∧ Icc c e ⊆ V i ∧ m i ≤ e - c :=
    fun i hi => (hwin i hi).2
  choose! c e hce hceV hcem using hcross
  -- C7-Core: the enlarged windows (`c7c_window_enlarge`)
  have hen : ∀ i, ∃ V' : Set ℝ, i ∈ S0 → (IsClosed V' ∧ V i ⊆ V' ∧ V' ⊆ Icc 0 L ∧
      (∀ τ ∈ V', cubicalRadius (P τ - z i) ≤ fr i) ∧ sSup V' = sSup (V i) ∧
      ∀ τ ∈ V', ∀ σ, 0 ≤ σ → σ < τ → (∀ s ∈ Ico σ τ, s ∉ V') →
        P τ ∈ Γ i ∧ ∃ σ', 0 ≤ σ' ∧ σ' < τ ∧ fr i ≤ cubicalRadius (P σ' - z i) ∧
          ∀ s ∈ Ico σ' τ, P s ∉ Γ i) := by
    intro i
    by_cases hi : i ∈ S0
    · obtain ⟨V', h1⟩ := c7c_window_enlarge P hcont (Γ i) (hΓ i hi) (z i) (fr i) (hΓfr i hi)
        (hfr0 i hi)
      exact ⟨V', fun _ => h1⟩
    · exact ⟨∅, fun h => absurd h hi⟩
  choose V' hV' using hen
  refine ⟨{
      f := f
      ξ := ξ
      hξ := hξ
      P := P
      L := L
      hL := hL
      hP := hP
      hPK := hPK
      hunit := hunit
      hk := hk
      Xf := Xf
      Fpair := Fpair
      hF := hF
      hNk := hNk
      hN := hN
      V := V'
      hVc := fun i hi => (hV' i hi).1
      hVsub := fun i hi => (hV' i hi).2.2.1
      hVdisj := ?_
      hvanish := ?_
      W := W
      hWK := hWK
      hsep := ?_
      aI := aI
      haI := haI
      hroute := ?_
      h0V := ?_
      c := c
      d := e
      hcd := hce
      hcross := fun i hi => (hceV i hi).trans (hV' i hi).2.1
      hcharge := ?_
      a := a
      S := S
      hq := hq
      hS := hS
      hchargeLB := ?_
      sel := sel
      hsel := hsel
      act := act
      hact := hact
      C := C
      Arest := Arest
      inactive := inactive
      δ := δ
      H := H
      hC := hC
      ha := ha
      hH := hH
      hArest0 := hArest0
      hrest := hrest
      hinact0 := hinact0
      hinactH := hinactH
      hinactive := hinactive
      herror := herror
      hrestore := hrestore
      hnear := hnear
      hr := hr
      hout := hout }, rfl⟩
  · intro i hi j hj hij hjF
    refine Set.disjoint_left.mpr fun τ hτi hτj => ?_
    have h1 := (hV' i hi).2.2.2.1 τ hτi
    have h2 := (hV' j hj).2.2.2.1 τ hτj
    exact absurd h2 (not_le.mpr (hfrdisj i hi j hj hij hjF (P τ) h1))
  · intro i hi τ hτ hint
    exact hvanish_of_contactRegion (f i) (Γ i) (hsupp i hi) P hcont (hend0 i hi) (hendL i hi) τ hτ
      (fun h => hint (interior_mono (hV' i hi).2.1 h))
  · intro i hi j hj hij hjF x hx
    by_contra hne
    exact Set.disjoint_left.mp (hsepW i hi j hj hij hjF)
      (subset_tsupport _ (Function.mem_support.mpr hne)) hx
  · intro i hi g hg τ hτ σ hσ0 hστ hgapσ
    obtain ⟨hPτ, σ', hσ'0, hσ'τ, hfarσ', hgap'⟩ := (hV' i hi).2.2.2.2.2 τ hτ σ hσ0 hστ hgapσ
    have hτI : τ ∈ Icc 0 L := (hV' i hi).2.2.1 hτ
    have hτL : τ ∈ Ioo 0 L := s18pc_mem_Ioo_of_contact (hend0 i hi) (hendL i hi) hτI hPτ
    rw [(hV' i hi).2.2.2.2.1]
    exact hroute_of_weightedDistOn_lt D (f i) ξ (aI i) (W i) (P τ) (P (s18pdLastVisit P L (Γ i)))
      (hinsΓ i hi τ hτL hPτ σ' hσ'0 hσ'τ hfarσ' hgap') g hg
  · intro i hi h0
    have := (hV' i hi).2.2.2.1 0 h0
    exact absurd this (not_le.mpr (hfr0 i hi))
  · intro i hi
    exact (hmcharge i hi).trans (hcem i hi)
  · intro i hi
    exact (hmLB i hi).trans (hcem i hi)


open Assembly Interfaces HigherDimLQGMetric in
open Classical in
/-- **The canonical survivor scene with the full output event** (visit ∩ drop ∩ activity):
the scene's activity count is the event's count `s18EvActCount`. -/
theorem o16c7d_fullOfLabelsPdF (p : Parameters) (Dr Er : Rule p) {α : Type*} [DecidableEq α]
    (h : Distribution p.d) {K : Set (Space p.d)} (hKc : IsCompact K) (S0 : Finset α) (k r : ℕ) (q : ℝ)
    (f : α → Space p.d → ℝ) {ξ : ℝ} (hξ : 0 ≤ ξ)
    (P : ℝ → Space p.d) {L : ℝ} (hL : 0 ≤ L) (hP : (Dr h).toExtMetric.IsCurve P 0 L) (hPK : MapsTo P (Icc 0 L) K)
    (hunit : HasUnitSpeedOn ((Dr h).toExtMetric.pt ∘ P) (Icc 0 L)) (hcont : ContinuousOn P (Icc 0 L))
    (hk : 1 ≤ k) (Xf : ℕ) (Fpair : α → Finset α) (hF : ∀ i ∈ S0, (Fpair i).card ≤ Xf)
    (hNk : 2 * k ≤ S0.card) (hN : 2 * Xf * (k * (k - 1)) + 1 ≤ S0.card)
    -- the labels' geometry
    (z : α → Space p.d) (rad m : α → ℝ) (hrad : ∀ i ∈ S0, 0 < rad i)
    (Γ W : α → Set (Space p.d)) (hΓ : ∀ i ∈ S0, IsClosed (Γ i))
    (hshell : ∀ i ∈ S0, {x | rad i ≤ cubicalRadius (x - z i) ∧
      cubicalRadius (x - z i) ≤ 2 * rad i} ⊆ Γ i)
    (τ₀ : α → ℝ) (hτ₀ : ∀ i ∈ S0, τ₀ i ∈ Icc 0 L)
    (hvisit : ∀ i ∈ S0, cubicalRadius (P (τ₀ i) - z i) < rad i / 2)
    (hfar : ∀ i ∈ S0, ∃ t ∈ Icc (τ₀ i) L, 3 * rad i ≤ cubicalRadius (P t - z i))
    (hlow : ∀ i ∈ S0, MiddleShellLowerCrossing (Dr h).toExtMetric (z i) (rad i) (m i))
    (hΓdisj : ∀ i ∈ S0, ∀ j ∈ S0, i ≠ j → j ∉ Fpair i → Disjoint (Γ i) (Γ j))
    (hend0 : ∀ i ∈ S0, P 0 ∉ Γ i) (hendL : ∀ i ∈ S0, P L ∉ Γ i)
    (hsupp : ∀ i ∈ S0, tsupport (f i) ⊆ interior (Γ i))
    (hWK : ∀ i ∈ S0, W i ⊆ K)
    (hsepW : ∀ i ∈ S0, ∀ j ∈ S0, i ≠ j → j ∉ Fpair i → Disjoint (tsupport (f j)) (W i))
    -- C7-Core: the far radius of each label (far gaps start at `ρ ≥ fr`)
    (fr : α → ℝ) (hΓfr : ∀ i ∈ S0, ∀ w ∈ Γ i, cubicalRadius (w - z i) < fr i)
    (hfr0 : ∀ i ∈ S0, fr i < cubicalRadius (P 0 - z i))
    (hfrdisj : ∀ i ∈ S0, ∀ j ∈ S0, i ≠ j → j ∉ Fpair i → ∀ w,
      cubicalRadius (w - z i) ≤ fr i → fr j < cubicalRadius (w - z j))
    (aI : α → ℝ) (haI : ∀ i ∈ S0, 0 ≤ aI i)
    -- S17's insertion obligation on the contact regions
    (hinsΓ : ∀ i ∈ S0, ∀ τ ∈ Ioo 0 L, P τ ∈ Γ i → ∀ σ, 0 ≤ σ → σ < τ → fr i ≤ cubicalRadius (P σ - z i) →
      (∀ s ∈ Ico σ τ, P s ∉ Γ i) →
      (Dr h).toExtMetric.weightedDistOn (fun z' => Real.exp (-ξ * f i z')) (W i)
        (P τ, P (s18pdLastVisit P L (Γ i))) < ENNReal.ofReal (aI i / 2))
    {a S : ℝ} (hq : 0 < q) (hS : 0 < S)
    (hmcharge : ∀ i ∈ S0, aI i ≤ m i) (hmLB : ∀ i ∈ S0, a * q * S ≤ m i)
    -- passed through
    -- the base-path selector (A.8) and the metric at the pinned base fields
    (Sel : Distribution p.d → C(unitInterval, Space p.d)) (x y : K) (hxy : (x : Space p.d) ≠ y)
    (hSelRel : ∀ g, (∃ P', (g, P') ∈ S18ConstrainedGeodesicRel Dr (x : Space p.d) y K
        (s18ConstrainedSpeed Dr K x y)) →
      (g, Sel g) ∈ S18ConstrainedGeodesicRel Dr (x : Space p.d) y K (s18ConstrainedSpeed Dr K x y))
    (hP0 : P 0 = x) (hPL : P L = y)
    (Fof : Finset α → C(Space p.d, ℝ)) (hFof : ∀ Z z, Fof Z z = ∑ i ∈ Z, f i z)
    (hlenD : (Dr h).toExtMetric.IsLength)
    (hw : ∀ Z, Continuous (discountWeight f ξ Z ∘ (Dr h).toExtMetric.val))
    (mw : Finset α → ℝ) (hmw : ∀ Z, 0 < mw Z) (hwm : ∀ Z z, mw Z ≤ discountWeight f ξ Z z)
    (lam : Finset α → ℝ) (hlam : ∀ Z, 0 < lam Z)
    (hM : ∀ Z, S18AllowedSubset S0 Fpair Z → (Dr (s18Pin (addFun h (-Fof Z)))).toExtMetric =
      ((Dr h).toExtMetric.weighted (discountWeight f ξ Z) (hw Z)
        (fun _ => Real.exp_pos _)).scale (lam Z) (hlam Z))
    (hfin : ∀ Z, S18AllowedSubset S0 Fpair Z → (Dr (s18Pin (addFun h (-Fof Z)))).toExtMetric.internal K (x, y) < ⊤)
    -- the activity of the full output event
    (c : ℝ → ℝ) (R θ : ℝ) (U : α → Set (Space p.d)) (b c1 κ : ℝ)
    {C Arest inactive δ H : ℝ} (hC : 0 < C) (ha : 0 < a) (hH : 1 ≤ H)
    (hArest0 : 0 ≤ Arest) (hrest : Arest ≤ H) (hinact0 : 0 ≤ inactive)
    (hinactH : inactive ≤ H) (hinactive : inactive < C * (a / 2) / 16)
    (herror : δ / q ≤ C * (a / 2) / 4)
    (hrestore : ∀ Z, S18AllowedSubset S0 Fpair Z →
      (∀ i ∈ Z, ∃ t ∈ Icc (0 : ℝ) 1, 0 < f i (IccExtend zero_le_one (s18BasePath Sel (Fof Z) h) t)) →
      (Er h).toExtMetric.internal K (⟨P 0, hPK (left_mem_Icc.mpr hL)⟩, ⟨P L, hPK (right_mem_Icc.mpr hL)⟩) ≤
        ENNReal.ofReal C * (Dr h).toExtMetric.weightedDistOn (discountWeight f ξ Z) K (P 0, P L) +
          ENNReal.ofReal (2 * Arest * s18EvActCount p Dr Er Sel U (fun g => i11RawUnit p c R 0 g) b c1 Fof h Z * q * S +
            2 * inactive * ((Z.card : ℝ) -
              s18EvActCount p Dr Er Sel U (fun g => i11RawUnit p c R 0 g) b c1 Fof h Z) * q * S))
    (hnear : ENNReal.ofReal (C * L - δ * S) ≤
      (Er h).toExtMetric.internal K (⟨P 0, hPK (left_mem_Icc.mpr hL)⟩, ⟨P L, hPK (right_mem_Icc.mpr hL)⟩))
    (hr : (r : ℝ) ≤ min (1 / 2) (C * (a / 2) / (8 * H)) * k)
    -- the output event: Weyl identity at the base fields, the length and the unit
    (hWeyl : ∀ Z, S18AllowedSubset S0 Fpair Z → (Dr (addFun h (-Fof Z))).toExtMetric.internal K (x, y) =
      (Dr h).toExtMetric.weightedDistOn (fun z' => Real.exp (-ξ * Fof Z z')) K (x, y))
    (hLint : (Dr h).toExtMetric.internal K (x, y) = ENNReal.ofReal L)
    (hθL : θ * i11RawUnit p c R 0 h ≤ L) (hθu0 : 0 ≤ θ * i11RawUnit p c R 0 h)
    (hθ : θ = a / 2 * k * q) (hSu : S = i11RawUnit p c R 0 h)
    (hκ : κ ≤ min (1 / 2) (C * (a / 2) / (8 * H))) :
    ∃ sc : S18SurvivorSceneAVisE (Dr h).toExtMetric (Er h).toExtMetric K S0 k r q
      (fun Z => h ∈ i11FullOutputEvent p Dr Er Sel f U Z (Fof Z) K x y c R θ b c1
        ⌈κ * (Z.card : ℝ)⌉₊), sc.Fpair = Fpair := by
  have hdisc : ∀ Z, discountWeight f ξ Z = fun z' => Real.exp (-ξ * Fof Z z') := by
    intro Z; funext z'; unfold discountWeight; rw [hFof Z z']
  refine o16c7d_sceneOfLabelsPdF (Dr h).toExtMetric (Er h).toExtMetric K S0 k r q _ f hξ P hL hP
    hPK hunit hcont hk Xf Fpair hF hNk hN z rad m hrad Γ W hΓ hshell τ₀ hτ₀ hvisit hfar hlow
    hΓdisj hend0 hendL hsupp hWK hsepW fr hΓfr hfr0 hfrdisj aI haI hinsΓ hq hS hmcharge hmLB
    (fun Z => (⇑(ContinuousMap.IccExtendCM (s18BasePath Sel (Fof Z) h)), 0, 1))
    (fun Z hZ => i11_hsel_of_basePath p Dr Sel hKc x y hxy hSelRel f Z (Fof Z) h hlenD (hw Z)
      (fun _ => Real.exp_pos _) (hmw Z) (hwm Z) (hlam Z) (hM Z hZ) (hfin Z hZ) P hP0 hPL)
    (s18EvActCount p Dr Er Sel U (fun g => i11RawUnit p c R 0 g) b c1 Fof h)
    (fun Z => Finset.card_filter_le _ _) hC ha hH hArest0 hrest hinact0 hinactH hinactive herror hrestore hnear hr ?_
  intro Z hZ hcert
  obtain ⟨hc1, hc2, hc3, hc4⟩ := hcert
  refine ⟨i11_hout_of_basePath p Dr Sel f Z (Fof Z) (hFof Z) K x y c h P hP0 hPL (hWeyl Z hZ)
    hLint hθL hθu0 _ hθ hSu ⟨hc1, hc2, hc3, hc4⟩, ?_⟩
  show ⌈κ * (Z.card : ℝ)⌉₊ ≤ s18EvActCount p Dr Er Sel U (fun g => i11RawUnit p c R 0 g) b c1 Fof h Z
  rw [Nat.ceil_le]
  have hZ0 : (0 : ℝ) ≤ Z.card := Nat.cast_nonneg _
  calc κ * (Z.card : ℝ) ≤ min (1 / 2) (C * (a / 2) / (8 * H)) * Z.card :=
        mul_le_mul_of_nonneg_right hκ hZ0
    _ ≤ _ := hc2


open Assembly Interfaces HigherDimLQGMetric in
open Classical in
/-- **The canonical survivor scene on the common path.** -/
theorem o16c7d_fullOnCommonPathPdF (p : Parameters) (Dr Er : Rule p) {α : Type*} [DecidableEq α]
    (h : Distribution p.d) {K : Set (Space p.d)} (hKc : IsCompact K) (S0 : Finset α) (k r : ℕ) (q : ℝ)
    (f : α → Space p.d → ℝ) {ξ : ℝ} (hξ : 0 ≤ ξ)
    -- the A.8 selector, its common path at `h` and the metric at the pinned field
    (Sel : Distribution p.d → C(unitInterval, Space p.d)) (x y : K) (hxy : (x : Space p.d) ≠ y)
    (hSelRel : ∀ g, (∃ P', (g, P') ∈ S18ConstrainedGeodesicRel Dr (x : Space p.d) y K
        (s18ConstrainedSpeed Dr K x y)) →
      (g, Sel g) ∈ S18ConstrainedGeodesicRel Dr (x : Space p.d) y K (s18ConstrainedSpeed Dr K x y))
    {lam0 : ℝ} (hlam0 : 0 < lam0)
    (hM0 : (Dr (s18Pin h)).toExtMetric = (Dr h).toExtMetric.scale lam0 hlam0)
    (hfin0 : (Dr h).toExtMetric.internal K (x, y) < ⊤)
    (hk : 1 ≤ k) (Xf : ℕ) (Fpair : α → Finset α) (hF : ∀ i ∈ S0, (Fpair i).card ≤ Xf)
    (hNk : 2 * k ≤ S0.card) (hN : 2 * Xf * (k * (k - 1)) + 1 ≤ S0.card)
    -- the labels' geometry
    (z : α → Space p.d) (rad m : α → ℝ) (hrad : ∀ i ∈ S0, 0 < rad i)
    (Γ W : α → Set (Space p.d)) (hΓ : ∀ i ∈ S0, IsClosed (Γ i))
    (hshell : ∀ i ∈ S0, {x | rad i ≤ cubicalRadius (x - z i) ∧
      cubicalRadius (x - z i) ≤ 2 * rad i} ⊆ Γ i)
    (τ₀ : α → ℝ) (hτ₀ : ∀ i ∈ S0, τ₀ i ∈ Icc 0 (s18CommonLength Dr K x y h))
    (hvisit : ∀ i ∈ S0, cubicalRadius ((s18CommonUnitPath Dr Sel K x y h) (τ₀ i) - z i) < rad i / 2)
    (hfar : ∀ i ∈ S0, 3 * rad i ≤ cubicalRadius ((y : Space p.d) - z i))
    (hlow : ∀ i ∈ S0, MiddleShellLowerCrossing (Dr h).toExtMetric (z i) (rad i) (m i))
    (hΓdisj : ∀ i ∈ S0, ∀ j ∈ S0, i ≠ j → j ∉ Fpair i → Disjoint (Γ i) (Γ j))
    (hend0 : ∀ i ∈ S0, (x : Space p.d) ∉ Γ i) (hendL : ∀ i ∈ S0, (y : Space p.d) ∉ Γ i)
    (hsupp : ∀ i ∈ S0, tsupport (f i) ⊆ interior (Γ i))
    (hWK : ∀ i ∈ S0, W i ⊆ K)
    (hsepW : ∀ i ∈ S0, ∀ j ∈ S0, i ≠ j → j ∉ Fpair i → Disjoint (tsupport (f j)) (W i))
    -- C7-Core: the far radius of each label (far gaps start at `ρ ≥ fr`)
    (fr : α → ℝ) (hΓfr : ∀ i ∈ S0, ∀ w ∈ Γ i, cubicalRadius (w - z i) < fr i)
    (hfr0 : ∀ i ∈ S0, fr i < cubicalRadius ((x : Space p.d) - z i))
    (hfrdisj : ∀ i ∈ S0, ∀ j ∈ S0, i ≠ j → j ∉ Fpair i → ∀ w,
      cubicalRadius (w - z i) ≤ fr i → fr j < cubicalRadius (w - z j))
    (aI : α → ℝ) (haI : ∀ i ∈ S0, 0 ≤ aI i)
    -- S17's insertion obligation on the contact regions
    (hinsΓ : ∀ i ∈ S0, ∀ τ ∈ Ioo 0 (s18CommonLength Dr K x y h),
      s18CommonUnitPath Dr Sel K x y h τ ∈ Γ i → ∀ σ, 0 ≤ σ → σ < τ → fr i ≤ cubicalRadius (s18CommonUnitPath Dr Sel K x y h σ - z i) →
      (∀ s ∈ Ico σ τ, s18CommonUnitPath Dr Sel K x y h s ∉ Γ i) →
      (Dr h).toExtMetric.weightedDistOn (fun z' => Real.exp (-ξ * f i z')) (W i)
        (s18CommonUnitPath Dr Sel K x y h τ, s18CommonUnitPath Dr Sel K x y h
          (s18pdLastVisit (s18CommonUnitPath Dr Sel K x y h) (s18CommonLength Dr K x y h) (Γ i))) <
        ENNReal.ofReal (aI i / 2))
    {a S : ℝ} (hq : 0 < q) (hS : 0 < S)
    (hmcharge : ∀ i ∈ S0, aI i ≤ m i) (hmLB : ∀ i ∈ S0, a * q * S ≤ m i)
    -- passed through
    -- the base-path selector (A.8) and the metric at the pinned base fields
    (Fof : Finset α → C(Space p.d, ℝ)) (hFof : ∀ Z z, Fof Z z = ∑ i ∈ Z, f i z)
    (hlenD : (Dr h).toExtMetric.IsLength)
    (hw : ∀ Z, Continuous (discountWeight f ξ Z ∘ (Dr h).toExtMetric.val))
    (mw : Finset α → ℝ) (hmw : ∀ Z, 0 < mw Z) (hwm : ∀ Z z, mw Z ≤ discountWeight f ξ Z z)
    (lam : Finset α → ℝ) (hlam : ∀ Z, 0 < lam Z)
    (hM : ∀ Z, S18AllowedSubset S0 Fpair Z → (Dr (s18Pin (addFun h (-Fof Z)))).toExtMetric =
      ((Dr h).toExtMetric.weighted (discountWeight f ξ Z) (hw Z)
        (fun _ => Real.exp_pos _)).scale (lam Z) (hlam Z))
    (hfin : ∀ Z, S18AllowedSubset S0 Fpair Z → (Dr (s18Pin (addFun h (-Fof Z)))).toExtMetric.internal K (x, y) < ⊤)
    -- the activity of the full output event
    (c : ℝ → ℝ) (R θ : ℝ) (U : α → Set (Space p.d)) (b c1 κ : ℝ)
    {C Arest inactive δ H : ℝ} (hC : 0 < C) (ha : 0 < a) (hH : 1 ≤ H)
    (hArest0 : 0 ≤ Arest) (hrest : Arest ≤ H) (hinact0 : 0 ≤ inactive)
    (hinactH : inactive ≤ H) (hinactive : inactive < C * (a / 2) / 16)
    (herror : δ / q ≤ C * (a / 2) / 4)
    (hrestore : ∀ Z, S18AllowedSubset S0 Fpair Z →
      (∀ i ∈ Z, ∃ t ∈ Icc (0 : ℝ) 1, 0 < f i (IccExtend zero_le_one (s18BasePath Sel (Fof Z) h) t)) →
      (Er h).toExtMetric.internal K (x, y) ≤
        ENNReal.ofReal C * (Dr h).toExtMetric.weightedDistOn (discountWeight f ξ Z) K (x, y) +
          ENNReal.ofReal (2 * Arest * s18EvActCount p Dr Er Sel U (fun g => i11RawUnit p c R 0 g) b c1 Fof h Z * q * S +
            2 * inactive * ((Z.card : ℝ) -
              s18EvActCount p Dr Er Sel U (fun g => i11RawUnit p c R 0 g) b c1 Fof h Z) * q * S))
    (hnear : ENNReal.ofReal (C * (s18CommonLength Dr K x y h) - δ * S) ≤ (Er h).toExtMetric.internal K (x, y))
    (hr : (r : ℝ) ≤ min (1 / 2) (C * (a / 2) / (8 * H)) * k)
    -- the output event: Weyl identity at the base fields, the length and the unit
    (hWeyl : ∀ Z, S18AllowedSubset S0 Fpair Z → (Dr (addFun h (-Fof Z))).toExtMetric.internal K (x, y) =
      (Dr h).toExtMetric.weightedDistOn (fun z' => Real.exp (-ξ * Fof Z z')) K (x, y))
    (hθL : θ * i11RawUnit p c R 0 h ≤ (s18CommonLength Dr K x y h)) (hθu0 : 0 ≤ θ * i11RawUnit p c R 0 h)
    (hθ : θ = a / 2 * k * q) (hSu : S = i11RawUnit p c R 0 h)
    (hκ : κ ≤ min (1 / 2) (C * (a / 2) / (8 * H))) :
    ∃ sc : S18SurvivorSceneAVisE (Dr h).toExtMetric (Er h).toExtMetric K S0 k r q
      (fun Z => h ∈ i11FullOutputEvent p Dr Er Sel f U Z (Fof Z) K x y c R θ b c1
        ⌈κ * (Z.card : ℝ)⌉₊), sc.Fpair = Fpair := by
  obtain ⟨L', hL'pos, hIL, hγc, hγK, hγ0, hγ1, hspeed⟩ :=
    i11_commonPath_speed p Dr Sel hKc x y hxy hSelRel h hlam0 hM0 hfin0
  set γ : ℝ → Space p.d := Set.IccExtend zero_le_one (Sel (s18Pin h)) with hγ
  set L : ℝ := s18CommonLength Dr K x y h with hLdef
  have hLL' : (L' : ℝ) = L := by
    rw [hLdef, s18CommonLength, hIL, ENNReal.coe_toReal]
  have hL : 0 < L := hLL' ▸ hL'pos
  set P : ℝ → Space p.d := s18CommonUnitPath Dr Sel K x y h with hPdef
  have hPγ : ∀ τ, P τ = γ (τ / L) := fun _ => rfl
  obtain ⟨hP, hPK, hunit, hP0, hPL⟩ :=
    s18_unitPath_of_geodesic (Dr h).toExtMetric x y γ hγc hγK hγ0 hγ1 hLL' hL hspeed hIL P hPγ
  have hγcont : Continuous γ := (ContinuousMap.IccExtendCM (Sel (s18Pin h))).continuous
  have hPcont : ContinuousOn P (Icc 0 L) :=
    (hγcont.comp (continuous_id.div_const L)).continuousOn
  have hLint : (Dr h).toExtMetric.internal K (x, y) = ENNReal.ofReal L := by
    rw [hIL, ← hLL', ENNReal.ofReal_coe_nnreal]
  have e0 : (⟨P 0, hPK (left_mem_Icc.mpr hL.le)⟩ : K) = x := Subtype.ext hP0
  have e1 : (⟨P L, hPK (right_mem_Icc.mpr hL.le)⟩ : K) = y := Subtype.ext hPL
  refine o16c7d_fullOfLabelsPdF p Dr Er h hKc S0 k r q f hξ P hL.le hP hPK hunit hPcont
    hk Xf Fpair hF hNk hN z rad m hrad Γ W hΓ hshell τ₀ hτ₀ hvisit
    (fun i hi => ⟨L, ⟨(hτ₀ i hi).2, le_rfl⟩, by rw [hPL]; exact hfar i hi⟩) hlow hΓdisj
    (fun i hi => by rw [hP0]; exact hend0 i hi) (fun i hi => by rw [hPL]; exact hendL i hi)
    hsupp hWK hsepW fr hΓfr (fun i hi => by rw [hP0]; exact hfr0 i hi) hfrdisj aI haI hinsΓ hq hS
    hmcharge hmLB Sel x y hxy hSelRel hP0 hPL Fof hFof hlenD hw
    mw hmw hwm lam hlam hM hfin c R θ U b c1 κ hC ha hH hArest0 hrest hinact0 hinactH hinactive
    herror (fun Z hZ hv => ?_) ?_ hr hWeyl hLint hθL hθu0 hθ hSu hκ
  · rw [e0, e1, hP0, hPL]
    exact hrestore Z hZ hv
  · rw [e0, e1]
    exact hnear

end

section
open Set MeasureTheory
open scoped _root_.ENNReal
open Assembly Interfaces HigherDimLQGMetric

open Assembly Interfaces HigherDimLQGMetric in
/-- **The canonical survivor scene for the output events with the near-maximal clause**
(`A_Z = i11FullOutputEvent2`): from a scene for `i11FullOutputEvent` (e.g.
`i11_survivorScene_full_on_commonPath`) and the realization's near-maximality on the common path
(`C·D_h[K](x,y) − δ·u(h) ≤ E_h[K](x,y)`), which puts `h` in the clause for every output. -/
theorem o16c7d_ofFull (p : Parameters) (Dr Er : Rule p) {α : Type*} [DecidableEq α]
    (h : Distribution p.d) {K : Set (Space p.d)} (S0 : Finset α) (k r : ℕ) (q : ℝ)
    (Sel : Distribution p.d → C(unitInterval, Space p.d)) (f : α → Space p.d → ℝ)
    (U : α → Set (Space p.d)) (Fof : Finset α → C(Space p.d, ℝ)) (x y : K) (c : ℝ → ℝ)
    (R θ b c1 κ C' δ' S : ℝ) (hC' : 0 ≤ C') (Fp : α → Finset α)
    (hsc : ∃ sc : S18SurvivorSceneAVisE (Dr h).toExtMetric (Er h).toExtMetric K S0 k r q
      (fun Z => h ∈ i11FullOutputEvent p Dr Er Sel f U Z (Fof Z) K x y c R θ b c1
        ⌈κ * (Z.card : ℝ)⌉₊), sc.Fpair = Fp)
    (hfin : (Dr h).toExtMetric.internal K (x, y) < ⊤) (hSu : S = i11RawUnit p c R 0 h)
    (hnear : ENNReal.ofReal (C' * s18CommonLength Dr K x y h - δ' * S) ≤
      (Er h).toExtMetric.internal K (x, y)) :
    ∃ sc : S18SurvivorSceneAVisE (Dr h).toExtMetric (Er h).toExtMetric K S0 k r q
      (fun Z => h ∈ i11FullOutputEvent2 p Dr Er Sel f U Z (Fof Z) K x y c R θ b c1
        ⌈κ * (Z.card : ℝ)⌉₊ C' δ'), sc.Fpair = Fp := by
  obtain ⟨sc, hFp⟩ := hsc
  have hLint : (Dr h).toExtMetric.internal K (x, y) =
      ENNReal.ofReal (s18CommonLength Dr K x y h) := by
    rw [s18CommonLength, ENNReal.ofReal_toReal hfin.ne]
  have hN : h ∈ s18NearEvent Dr Er K x y C' δ' (fun g => i11RawUnit p c R 0 g) :=
    i11_nearEvent_of_hnear p Dr Er h K x y hC' _ hSu.symm hLint hnear
  exact ⟨{ sc with hout := fun Z hZ hcert => ⟨sc.hout Z hZ hcert, hN⟩ }, hFp⟩
end

section
open Set MeasureTheory
open scoped _root_.ENNReal
open Assembly Interfaces HigherDimLQGMetric

open Classical in
/-- **The survivor scene from label-level data** (C7-Core: far-gap insertion). -/
theorem o16c7d_ofLabelsPdF (p : Parameters) (Dr Er : Rule p) {α : Type*} [DecidableEq α]
    (h : Distribution p.d) {R : ℝ} (S0 : Finset α) (k r : ℕ) (q : ℝ)
    (f : α → Space p.d → ℝ) {ξ : ℝ} (hξ : 0 ≤ ξ)
    (Sel : Distribution p.d → C(unitInterval, Space p.d))
    (x y : cappedConstraint (0 : Space p.d) R) (hxy : (x : Space p.d) ≠ y)
    (hSelRel : ∀ g, (∃ P', (g, P') ∈ S18ConstrainedGeodesicRel Dr (x : Space p.d) y
        (cappedConstraint (0 : Space p.d) R)
        (s18ConstrainedSpeed Dr (cappedConstraint (0 : Space p.d) R) x y)) →
      (g, Sel g) ∈ S18ConstrainedGeodesicRel Dr (x : Space p.d) y
        (cappedConstraint (0 : Space p.d) R)
        (s18ConstrainedSpeed Dr (cappedConstraint (0 : Space p.d) R) x y))
    {lam0 : ℝ} (hlam0 : 0 < lam0)
    (hM0 : (Dr (s18Pin h)).toExtMetric = (Dr h).toExtMetric.scale lam0 hlam0)
    (hfin0 : (Dr h).toExtMetric.internal (cappedConstraint (0 : Space p.d) R) (x, y) < ⊤)
    (hk : 1 ≤ k) (hNk : 2 * k ≤ S0.card)
    -- the labels: sites, radii, cubical regions, color separation of the bin
    (z : α → Space p.d) (rad m : α → ℝ) (hrad : ∀ i ∈ S0, 0 < rad i) {gm wm : ℝ}
    (hgm : 2 ≤ gm) (hgw : gm ≤ wm) (hgw2 : 2 * gm ≤ wm)
    (hsuppf : ∀ i ∈ S0, tsupport (f i) ⊆ {x | cubicalRadius (x - z i) < gm * rad i})
    (hcolor : ∀ i ∈ S0, ∀ j ∈ S0, i ≠ j → wm * (rad i + rad j) < cubicalRadius (z i - z j))
    (hxfar : ∀ i ∈ S0, gm * rad i < cubicalRadius ((x : Space p.d) - z i))
    (hxfar2 : ∀ i ∈ S0, 2 * gm * rad i < cubicalRadius ((x : Space p.d) - z i))
    (hyfar : ∀ i ∈ S0, max (gm * rad i) (3 * rad i) < cubicalRadius ((y : Space p.d) - z i))
    (hlo : ∀ i ∈ S0, R / 4 + wm * rad i ≤ cubicalRadius (z i - 0))
    (hhi : ∀ i ∈ S0, cubicalRadius (z i - 0) + wm * rad i ≤ 4 * R)
    -- the cover's visits, Lemma 2.9's lower crossings, S17's insertion obligation
    (τ₀ : α → ℝ)
    (hτ₀ : ∀ i ∈ S0, τ₀ i ∈ Icc 0 (s18CommonLength Dr (cappedConstraint (0 : Space p.d) R) x y h))
    (hvisit : ∀ i ∈ S0, cubicalRadius
      ((s18CommonUnitPath Dr Sel (cappedConstraint (0 : Space p.d) R) x y h) (τ₀ i) - z i) < rad i / 2)
    (hlow : ∀ i ∈ S0, MiddleShellLowerCrossing (Dr h).toExtMetric (z i) (rad i) (m i))
    (aI : α → ℝ) (haI : ∀ i ∈ S0, 0 ≤ aI i)
    (hinsΓ : ∀ i ∈ S0, ∀ τ ∈ Ioo 0 (s18CommonLength Dr (cappedConstraint (0 : Space p.d) R) x y h),
      s18CommonUnitPath Dr Sel (cappedConstraint (0 : Space p.d) R) x y h τ ∈ s18CBall (z i) (gm * rad i) → ∀ σ, 0 ≤ σ → σ < τ → 2 * gm * rad i ≤ cubicalRadius (s18CommonUnitPath Dr Sel (cappedConstraint (0 : Space p.d) R) x y h σ - z i) →
      (∀ s ∈ Ico σ τ, s18CommonUnitPath Dr Sel (cappedConstraint (0 : Space p.d) R) x y h s ∉ s18CBall (z i) (gm * rad i)) →
      (Dr h).toExtMetric.weightedDistOn (fun z' => Real.exp (-ξ * f i z'))
        (s18CBall (z i) (wm * rad i)) (s18CommonUnitPath Dr Sel (cappedConstraint (0 : Space p.d) R) x y h τ, s18CommonUnitPath Dr Sel (cappedConstraint (0 : Space p.d) R) x y h
          (s18pdLastVisit (s18CommonUnitPath Dr Sel (cappedConstraint (0 : Space p.d) R) x y h) (s18CommonLength Dr (cappedConstraint (0 : Space p.d) R) x y h) (s18CBall (z i) (gm * rad i)))) <
        ENNReal.ofReal (aI i / 2))
    {a S : ℝ} (hq : 0 < q) (hS : 0 < S) (ha : 0 < a)
    (hmcharge : ∀ i ∈ S0, aI i ≤ m i) (hmLB : ∀ i ∈ S0, a * q * S ≤ m i)
    -- the forbidden partners: mesoscopic spans (Lemma 13.14) and the count condition
    {Hsep Λ radM : ℝ} (hradM : ∀ i ∈ S0, rad i ≤ radM)
    (hspanF : ∀ i ∈ S0, ∃ t₁ t₂ : ℝ, t₁ ≤ t₂ ∧ t₂ - t₁ ≤ Λ ∧
      ∀ τ ∈ Icc 0 (s18CommonLength Dr (cappedConstraint (0 : Space p.d) R) x y h),
        cubicalRadius ((s18CommonUnitPath Dr Sel (cappedConstraint (0 : Space p.d) R) x y h) τ - z i)
          ≤ Hsep + gm * radM → τ ∈ Icc t₁ t₂)
    (hN : 2 * ⌊Λ / (a * q * S)⌋₊ * (k * (k - 1)) + 1 ≤ S0.card)
    -- the selector, metric and output inputs on allowed subsets
    (Fof : Finset α → C(Space p.d, ℝ)) (hFof : ∀ Z z, Fof Z z = ∑ i ∈ Z, f i z)
    (hlenD : (Dr h).toExtMetric.IsLength)
    (hw : ∀ Z, Continuous (discountWeight f ξ Z ∘ (Dr h).toExtMetric.val))
    (mw : Finset α → ℝ) (hmw : ∀ Z, 0 < mw Z) (hwm : ∀ Z z, mw Z ≤ discountWeight f ξ Z z)
    (lam : Finset α → ℝ) (hlam : ∀ Z, 0 < lam Z)
    (hM : ∀ Z, S18AllowedSubset S0 (s18Forbidden S0 z Hsep) Z →
      (Dr (s18Pin (addFun h (-Fof Z)))).toExtMetric =
        ((Dr h).toExtMetric.weighted (discountWeight f ξ Z) (hw Z)
          (fun _ => Real.exp_pos _)).scale (lam Z) (hlam Z))
    (hfin : ∀ Z, S18AllowedSubset S0 (s18Forbidden S0 z Hsep) Z →
      (Dr (s18Pin (addFun h (-Fof Z)))).toExtMetric.internal
        (cappedConstraint (0 : Space p.d) R) (x, y) < ⊤)
    (c : ℝ → ℝ) (θ : ℝ) (U : α → Set (Space p.d)) (b c1 κ : ℝ)
    {C Arest inactive δ H : ℝ} (hC : 0 < C) (hH : 1 ≤ H)
    (hArest0 : 0 ≤ Arest) (hrest : Arest ≤ H) (hinact0 : 0 ≤ inactive)
    (hinactH : inactive ≤ H) (hinactive : inactive < C * (a / 2) / 16)
    (herror : δ / q ≤ C * (a / 2) / 4)
    (hrestore : ∀ Z, S18AllowedSubset S0 (s18Forbidden S0 z Hsep) Z →
      (∀ i ∈ Z, ∃ t ∈ Icc (0 : ℝ) 1, 0 < f i (IccExtend zero_le_one (s18BasePath Sel (Fof Z) h) t)) →
      (Er h).toExtMetric.internal (cappedConstraint (0 : Space p.d) R) (x, y) ≤
        ENNReal.ofReal C * (Dr h).toExtMetric.weightedDistOn (discountWeight f ξ Z)
          (cappedConstraint (0 : Space p.d) R) (x, y) +
          ENNReal.ofReal (2 * Arest * s18EvActCount p Dr Er Sel U (fun g => i11RawUnit p c R 0 g) b
              c1 Fof h Z * q * S +
            2 * inactive * ((Z.card : ℝ) -
              s18EvActCount p Dr Er Sel U (fun g => i11RawUnit p c R 0 g) b c1 Fof h Z) * q * S))
    (hnear : ENNReal.ofReal (C * (s18CommonLength Dr (cappedConstraint (0 : Space p.d) R) x y h) -
      δ * S) ≤ (Er h).toExtMetric.internal (cappedConstraint (0 : Space p.d) R) (x, y))
    (hr : (r : ℝ) ≤ min (1 / 2) (C * (a / 2) / (8 * H)) * k)
    (hWeyl : ∀ Z, S18AllowedSubset S0 (s18Forbidden S0 z Hsep) Z →
      (Dr (addFun h (-Fof Z))).toExtMetric.internal (cappedConstraint (0 : Space p.d) R) (x, y) =
        (Dr h).toExtMetric.weightedDistOn (fun z' => Real.exp (-ξ * Fof Z z'))
          (cappedConstraint (0 : Space p.d) R) (x, y))
    (hθL : θ * i11RawUnit p c R 0 h ≤ s18CommonLength Dr (cappedConstraint (0 : Space p.d) R) x y h)
    (hθu0 : 0 ≤ θ * i11RawUnit p c R 0 h)
    (hθ : θ = a / 2 * k * q) (hSu : S = i11RawUnit p c R 0 h)
    (hκ : κ ≤ min (1 / 2) (C * (a / 2) / (8 * H))) (C' δ' : ℝ) (hC' : 0 ≤ C')
    (hnear' : ENNReal.ofReal (C' * s18CommonLength Dr (cappedConstraint (0 : Space p.d) R) x y h -
      δ' * S) ≤ (Er h).toExtMetric.internal (cappedConstraint (0 : Space p.d) R) (x, y)) :
    ∃ sc : S18SurvivorSceneAVisE (Dr h).toExtMetric (Er h).toExtMetric
      (cappedConstraint (0 : Space p.d) R) S0 k r q
      (fun Z => h ∈ i11FullOutputEvent2 p Dr Er Sel f U Z (Fof Z)
        (cappedConstraint (0 : Space p.d) R) x y c R θ b c1 ⌈κ * (Z.card : ℝ)⌉₊ C' δ'),
      sc.Fpair = s18Forbidden S0 z Hsep := by
  have hKc : IsCompact (cappedConstraint (0 : Space p.d) R) := isCompact_cappedConstraint _ _
  -- the labels' geometry
  obtain ⟨hΓ, hshell, hΓdisj, hend0, hendL, hfar, hsupp, hWK, hsepW⟩ :=
    labelGeometry_of_cubical S0 (s18Forbidden S0 z Hsep) z rad hgm hgw hrad f hsuppf
      (fun i hi j hj hij _ => hcolor i hi j hj hij) x y hxfar hyfar hlo hhi
  -- the common path at unit speed
  obtain ⟨L', hL'pos, hIL, hγc, hγK, hγ0, hγ1, hspeed⟩ :=
    i11_commonPath_speed p Dr Sel hKc x y hxy hSelRel h hlam0 hM0 hfin0
  set γp : ℝ → Space p.d := Set.IccExtend zero_le_one (Sel (s18Pin h)) with hγp
  set L : ℝ := s18CommonLength Dr (cappedConstraint (0 : Space p.d) R) x y h with hLdef
  have hLL' : (L' : ℝ) = L := by rw [hLdef, s18CommonLength, hIL, ENNReal.coe_toReal]
  have hL : 0 < L := hLL' ▸ hL'pos
  set P : ℝ → Space p.d := s18CommonUnitPath Dr Sel (cappedConstraint (0 : Space p.d) R) x y h with hPdef
  have hPγ : ∀ τ, P τ = γp (τ / L) := fun _ => rfl
  obtain ⟨-, -, hunit, -, hPL⟩ :=
    s18_unitPath_of_geodesic (Dr h).toExtMetric x y γp hγc hγK hγ0 hγ1 hLL' hL hspeed hIL P hPγ
  have hPcont : ContinuousOn P (Icc 0 L) :=
    (((ContinuousMap.IccExtendCM (Sel (s18Pin h))).continuous).comp
      (continuous_id.div_const L)).continuousOn
  -- the charge intervals of the labels (`label_window`)
  have hwin : ∀ j ∈ S0, ∃ cj ej : ℝ, cj < ej ∧
      Icc cj ej ⊆ {τ | τ ∈ Icc 0 L ∧ P τ ∈ s18CBall (z j) (gm * rad j)} ∧ m j ≤ ej - cj := by
    intro j hj
    have hfar' : ∃ t ∈ Icc (τ₀ j) L, 3 * rad j ≤ cubicalRadius (P t - z j) :=
      ⟨L, ⟨(hτ₀ j hj).2, le_rfl⟩, by rw [hPL]; exact hfar j hj⟩
    exact (label_window (Dr h).toExtMetric P hPcont hunit (z j) (hrad j hj) _ (hΓ j hj)
      (hshell j hj) (hτ₀ j hj) (hvisit j hj) hfar' (hlow j hj)).2
  choose! cw ew hcew hsubw hmw' using hwin
  -- the separation count
  have hF : ∀ i ∈ S0, (s18Forbidden S0 z Hsep i).card ≤ ⌊Λ / (a * q * S)⌋₊ := by
    intro i hi
    obtain ⟨t₁, t₂, ht, htΛ, hspan⟩ := hspanF i hi
    have hℓ : 0 < a * q * S := by positivity
    have hcount := forbidden_card_le (Hsep := Hsep) (Λ := Λ) S0 (z i) z cw ew hℓ
      (fun j hj => (hcew j hj).le)
      (fun j hj => (hmLB j hj).trans (hmw' j hj))
      (fun j hj j' hj' hjj' => by
        refine Set.disjoint_left.mpr fun τ hτ hτ' => ?_
        have h1 := (hsubw j hj hτ).2
        have h2 := (hsubw j' hj' hτ').2
        have hd : Disjoint (s18CBall (z j) (gm * rad j)) (s18CBall (z j') (gm * rad j')) := by
          refine s18CBall_disjoint ?_
          have := hcolor j hj j' hj' hjj'
          have hr1 := hrad j hj
          have hr2 := hrad j' hj'
          nlinarith
        exact Set.disjoint_left.mp hd h1 h2)
      (fun j hj hji => by
        have hsub := hsubw j hj
        have hin : ∀ τ ∈ Icc (cw j) (ew j), τ ∈ Icc t₁ t₂ := by
          intro τ hτ
          obtain ⟨hτL, hτΓ⟩ := hsub hτ
          refine hspan τ hτL ?_
          have h1 := cubicalRadius_sub_le (P τ) (z j) (z i)
          have h2 : cubicalRadius (P τ - z j) ≤ gm * rad j := hτΓ
          have h3 : gm * rad j ≤ gm * radM :=
            mul_le_mul_of_nonneg_left (hradM j hj) (by linarith)
          linarith
        exact ⟨(hin _ (left_mem_Icc.mpr (hcew j hj).le)).1,
          (hin _ (right_mem_Icc.mpr (hcew j hj).le)).2⟩) ht htΛ
    exact Nat.le_floor hcount
  -- the scene for the full event, then the near-maximal clause
  -- C7-Core: the far geometry at `fr = 2·gm·rad`
  have hΓfr : ∀ i ∈ S0, ∀ w ∈ s18CBall (z i) (gm * rad i),
      cubicalRadius (w - z i) < 2 * gm * rad i := by
    intro i hi w hw
    have hr := hrad i hi
    have hw' : cubicalRadius (w - z i) ≤ gm * rad i := hw
    nlinarith
  have hfrdisj : ∀ i ∈ S0, ∀ j ∈ S0, i ≠ j → j ∉ s18Forbidden S0 z Hsep i → ∀ w,
      cubicalRadius (w - z i) ≤ 2 * gm * rad i → 2 * gm * rad j < cubicalRadius (w - z j) := by
    intro i hi j hj hij _ w hw
    have h1 := hcolor i hi j hj hij
    have h2 := cubicalRadius_sub_le (z i) w (z j)
    have h3 : cubicalRadius (z i - w) = cubicalRadius (w - z i) := cubicalRadius_sub_comm _ _
    have h4 : 2 * gm * rad i ≤ wm * rad i := mul_le_mul_of_nonneg_right hgw2 (hrad i hi).le
    have h5 : 2 * gm * rad j ≤ wm * rad j := mul_le_mul_of_nonneg_right hgw2 (hrad j hj).le
    have h6 : wm * (rad i + rad j) = wm * rad i + wm * rad j := by ring
    linarith
  have hsc := o16c7d_fullOnCommonPathPdF p Dr Er h hKc S0 k r q f hξ Sel x y hxy hSelRel
    hlam0 hM0 hfin0 hk ⌊Λ / (a * q * S)⌋₊ (s18Forbidden S0 z Hsep) hF hNk hN z rad m hrad
    (fun i => s18CBall (z i) (gm * rad i)) (fun i => s18CBall (z i) (wm * rad i)) hΓ hshell τ₀ hτ₀
    hvisit hfar hlow hΓdisj hend0 hendL hsupp hWK hsepW (fun i => 2 * gm * rad i) hΓfr hxfar2 hfrdisj
    aI haI hinsΓ hq hS hmcharge hmLB Fof hFof
    hlenD hw mw hmw hwm lam hlam hM hfin c R θ U b c1 κ hC ha hH hArest0 hrest hinact0 hinactH
    hinactive herror hrestore hnear hr hWeyl hθL hθu0 hθ hSu hκ
  exact o16c7d_ofFull p Dr Er h S0 k r q Sel f U Fof x y c R θ b c1 κ C' δ' S hC'
    (s18Forbidden S0 z Hsep) hsc
    hfin0 hSu hnear'


end

section
open Set MeasureTheory
open scoped _root_.ENNReal
open Assembly Interfaces HigherDimLQGMetric

open Classical in
/-- **The survivor scene from the label data.** -/
theorem S18SurvivorLabelDataVisPdF.sceneF {p : Parameters} {Dr Er : Rule p} {α : Type*} [DecidableEq α]
    {h : Distribution p.d} {R : ℝ} {k r : ℕ} {q : ℝ} {f : α → Space p.d → ℝ}
    {Sel : Distribution p.d → C(unitInterval, Space p.d)}
    {x y : cappedConstraint (0 : Space p.d) R} {Fof : Finset α → C(Space p.d, ℝ)} {c : ℝ → ℝ}
    {θ : ℝ} {U : α → Set (Space p.d)} {b c1 κ C' δ' : ℝ}
    (L : S18SurvivorLabelDataVisPdF p Dr Er h R k r q f Sel x y Fof c θ U b c1 κ C' δ')
    (hxy : (x : Space p.d) ≠ y)
    (hSelRel : ∀ g, (∃ P', (g, P') ∈ S18ConstrainedGeodesicRel Dr (x : Space p.d) y
        (cappedConstraint (0 : Space p.d) R)
        (s18ConstrainedSpeed Dr (cappedConstraint (0 : Space p.d) R) x y)) →
      (g, Sel g) ∈ S18ConstrainedGeodesicRel Dr (x : Space p.d) y
        (cappedConstraint (0 : Space p.d) R)
        (s18ConstrainedSpeed Dr (cappedConstraint (0 : Space p.d) R) x y))
    (hC' : 0 ≤ C') :
    ∃ sc : S18SurvivorSceneAVisE (Dr h).toExtMetric (Er h).toExtMetric
      (cappedConstraint (0 : Space p.d) R) L.S0 k r q
      (fun Z => h ∈ i11FullOutputEvent2 p Dr Er Sel f U Z (Fof Z)
        (cappedConstraint (0 : Space p.d) R) x y c R θ b c1 ⌈κ * (Z.card : ℝ)⌉₊ C' δ'),
      sc.Fpair = s18Forbidden L.S0 L.z L.Hsep :=
  o16c7d_ofLabelsPdF (p := p) (Dr := Dr) (Er := Er) (α := α) (h := h) (R := R) (S0 := L.S0) (k := k) (r := r) (q :=
    q) (f := f) (ξ := L.ξ) (hξ := L.hξ) (Sel := Sel) (x := x) (y := y) (hxy := hxy) (hSelRel :=
    hSelRel) (lam0 := L.lam0) (hlam0 := L.hlam0) (hM0 := L.hM0) (hfin0 := L.hfin0) (hk := L.hk)
    (hNk := L.hNk) (z := L.z) (rad := L.rad) (m := L.m) (hrad := L.hrad) (gm := L.gm) (wm :=
    L.wm) (hgm := L.hgm) (hgw := L.hgw) (hgw2 := L.hgw2) (hsuppf := L.hsuppf) (hcolor := L.hcolor) (hxfar :=
    L.hxfar) (hxfar2 := L.hxfar2) (hyfar := L.hyfar) (hlo := L.hlo) (hhi := L.hhi) (τ₀ := L.τ₀) (hτ₀ := L.hτ₀)
    (hvisit := L.hvisit) (hlow := L.hlow) (aI := L.aI) (haI := L.haI) (hinsΓ := L.hinsΓ) (a :=
    L.a) (S := L.S) (hq := L.hq) (hS := L.hS) (ha := L.ha) (hmcharge := L.hmcharge) (hmLB :=
    L.hmLB) (Hsep := L.Hsep) (Λ := L.Λ) (radM := L.radM) (hradM := L.hradM) (hspanF := L.hspanF)
    (hN := L.hN) (Fof := Fof) (hFof := L.hFof) (hlenD := L.hlenD) (hw := L.hw) (mw := L.mw) (hmw
    := L.hmw) (hwm := L.hwm) (lam := L.lam) (hlam := L.hlam) (hM := L.hM) (hfin := L.hfin) (c :=
    c) (θ := θ) (U := U) (b := b) (c1 := c1) (κ := κ) (C := L.C) (Arest := L.Arest) (inactive :=
    L.inactive) (δ := L.δ) (H := L.H) (hC := L.hC) (hH := L.hH) (hArest0 := L.hArest0) (hrest :=
    L.hrest) (hinact0 := L.hinact0) (hinactH := L.hinactH) (hinactive := L.hinactive) (herror :=
    L.herror) (hrestore := L.hrestore) (hnear := L.hnear) (hr := L.hr) (hWeyl := L.hWeyl) (hθL
    := L.hθL) (hθu0 := L.hθu0) (hθ := L.hθ) (hSu := L.hSu) (hκ := L.hκ) (C' := C') (δ' := δ')
    (hC' := hC') (hnear' := L.hnear')


open Classical in
/-- **The survivor label data from the core**, a good field and the near-maximal inequality. -/
theorem S18SurvivorLabelCoreVisPdF.dataF {p : Parameters} {Dr Er : Rule p} {α : Type*} [DecidableEq α]
    {h : Distribution p.d} {R : ℝ} {k r : ℕ} {q : ℝ} {f : α → Space p.d → ℝ}
    {Sel : Distribution p.d → C(unitInterval, Space p.d)}
    {x y : cappedConstraint (0 : Space p.d) R} {Fof : Finset α → C(Space p.d, ℝ)} {c : ℝ → ℝ}
    {θ : ℝ} {U : α → Set (Space p.d)} {b c1 κ C' δ' : ℝ}
    (L : S18SurvivorLabelCoreVisPdF p Dr Er h R k r q f Sel x y Fof c θ U b c1 κ C' δ')
    (hf : ∀ i, Continuous (f i)) (hg : h ∈ s18GoodField p Dr)
    (hDfin : (Dr h).toExtMetric.internal (cappedConstraint (0 : Space p.d) R) (x, y) < ⊤)
    (hC' : 0 ≤ C') (hδ'S : 0 ≤ δ' * i11RawUnit p c R 0 h)
    (hnm : ENNReal.ofReal C' * (Dr h).toExtMetric.internal (cappedConstraint (0 : Space p.d) R) (x, y) ≤
      (Er h).toExtMetric.internal (cappedConstraint (0 : Space p.d) R) (x, y) +
        ENNReal.ofReal (δ' * i11RawUnit p c R 0 h)) :
    ∃ L' : S18SurvivorLabelDataVisPdF p Dr Er h R k r q f Sel x y Fof c θ U b c1 κ C' δ',
      L'.S0 = L.S0 ∧ L'.z = L.z ∧ L'.Hsep = L.Hsep := by
  have hpin := s18_pin_eq p Dr hg
  have hcF : ∀ Z, Continuous fun z => ∑ i ∈ Z, f i z := fun Z => continuous_finsetSum _ fun i _ => hf i
  have hw : ∀ Z, Continuous (discountWeight f L.ξ Z ∘ (Dr h).toExtMetric.val) := by
    intro Z
    unfold discountWeight
    exact (Real.continuous_exp.comp (continuous_const.mul (hcF Z))).comp hg.2.2
  have hsum : ∀ (Z : Finset α) z, |∑ i ∈ Z, f i z| ≤ (Z.card : ℝ) * L.fb := by
    intro Z z
    calc |∑ i ∈ Z, f i z| ≤ ∑ i ∈ Z, |f i z| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i ∈ Z, L.fb := Finset.sum_le_sum fun i _ => L.hfb i z
      _ = (Z.card : ℝ) * L.fb := by rw [Finset.sum_const, nsmul_eq_mul]
  have hξ0 : 0 ≤ L.ξ := L.hξ
  have hwm : ∀ Z z, Real.exp (-L.ξ * ((Z.card : ℝ) * L.fb)) ≤ discountWeight f L.ξ Z z := by
    intro Z z
    unfold discountWeight
    apply Real.exp_le_exp.mpr
    have := (abs_le.mp (hsum Z z)).2
    nlinarith
  have hweq : ∀ Z, (fun z => Real.exp (-p.ξ.1 * Fof Z z)) = discountWeight f L.ξ Z := by
    intro Z
    funext z
    unfold discountWeight
    rw [L.hFof Z z, L.hξeq]
  have hM : ∀ Z, (Dr (s18Pin (addFun h (-Fof Z)))).toExtMetric =
      ((Dr h).toExtMetric.weighted (discountWeight f L.ξ Z) (hw Z)
        (fun _ => Real.exp_pos _)).scale (Real.exp (p.ξ.1 * -(sphereAvg (addFun h (-Fof Z)) 1 0)))
        (Real.exp_pos _) := by
    intro Z
    rw [s18_pinBase_eq p Dr hg (Fof Z)]
    ext ⟨u, v⟩
    simp only [ExtMetric.scale_apply, ExtMetric.weighted_apply]
    rw [hweq Z]
    rfl
  have hWeyl : ∀ Z, (Dr (addFun h (-Fof Z))).toExtMetric.internal (cappedConstraint (0 : Space p.d) R) (x, y) =
      (Dr h).toExtMetric.weightedDistOn (fun z' => Real.exp (-L.ξ * Fof Z z')) (cappedConstraint (0 : Space p.d) R) (x, y) := by
    intro Z
    rw [s18_baseField_eq_weighted p Dr hg (Fof Z), ExtMetric.internal_weighted, L.hξeq]
  have hfin : ∀ Z, (Dr (s18Pin (addFun h (-Fof Z)))).toExtMetric.internal
      (cappedConstraint (0 : Space p.d) R) (x, y) < ⊤ := by
    intro Z
    rw [s18_pinBase_eq p Dr hg (Fof Z), ExtMetric.internal_scale, ExtMetric.internal_weighted]
    refine ENNReal.mul_lt_top ENNReal.ofReal_lt_top ?_
    have hwmax : ∀ z ∈ cappedConstraint (0 : Space p.d) R,
        Real.exp (-p.ξ.1 * Fof Z z) ≤ Real.exp (p.ξ.1 * ((Z.card : ℝ) * L.fb)) := by
      intro z _
      apply Real.exp_le_exp.mpr
      have h1 := (abs_le.mp (hsum Z z)).1
      rw [← L.hFof Z z] at h1
      have hξp : 0 ≤ p.ξ.1 := L.hξeq ▸ hξ0
      nlinarith
    calc (Dr h).toExtMetric.weightedDistOn (fun z => Real.exp (-p.ξ.1 * Fof Z z))
          (cappedConstraint (0 : Space p.d) R) (x, y)
        ≤ (Dr h).toExtMetric.weightedDistOn (fun _ => Real.exp (p.ξ.1 * ((Z.card : ℝ) * L.fb)))
            (cappedConstraint (0 : Space p.d) R) (x, y) :=
          (Dr h).toExtMetric.weightedDistOn_mono_weight _ hwmax _
      _ = ENNReal.ofReal (Real.exp (p.ξ.1 * ((Z.card : ℝ) * L.fb))) *
            (Dr h).toExtMetric.internal (cappedConstraint (0 : Space p.d) R) (x, y) :=
          (Dr h).toExtMetric.weightedDistOn_const _ (Real.exp_pos _) x y
      _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top hDfin
  have hLint : (Dr h).toExtMetric.internal (cappedConstraint (0 : Space p.d) R) (x, y) =
      ENNReal.ofReal (s18CommonLength Dr (cappedConstraint (0 : Space p.d) R) x y h) := by
    rw [s18CommonLength, ENNReal.ofReal_toReal hDfin.ne]
  have hnear' : ENNReal.ofReal (C' * s18CommonLength Dr (cappedConstraint (0 : Space p.d) R) x y h - δ' * L.S) ≤
      (Er h).toExtMetric.internal (cappedConstraint (0 : Space p.d) R) (x, y) := by
    rw [L.hSu]
    exact hnear_of_nearMax (Dr h).toExtMetric (Er h).toExtMetric (cappedConstraint (0 : Space p.d) R) x y hC' hδ'S hnm hLint
  have hnear : ENNReal.ofReal (L.C * s18CommonLength Dr (cappedConstraint (0 : Space p.d) R) x y h - L.δ * L.S) ≤
      (Er h).toExtMetric.internal (cappedConstraint (0 : Space p.d) R) (x, y) := by
    rw [L.hCeq, L.hδeq]
    exact hnear'
  exact ⟨{
    S0 := L.S0
    ξ := L.ξ
    hξ := L.hξ
    lam0 := Real.exp (p.ξ.1 * -(sphereAvg h 1 0))
    hlam0 := Real.exp_pos _
    hM0 := hpin
    hfin0 := hDfin
    hk := L.hk
    hNk := L.hNk
    z := L.z
    rad := L.rad
    m := L.m
    hrad := L.hrad
    gm := L.gm
    wm := L.wm
    hgm := L.hgm
    hgw := L.hgw
    hgw2 := L.hgw2
    hsuppf := L.hsuppf
    hcolor := L.hcolor
    hxfar := L.hxfar
    hxfar2 := L.hxfar2
    hyfar := L.hyfar
    hlo := L.hlo
    hhi := L.hhi
    τ₀ := L.τ₀
    hτ₀ := L.hτ₀
    hvisit := L.hvisit
    hlow := L.hlow
    aI := L.aI
    haI := L.haI
    hinsΓ := L.hinsΓ
    a := L.a
    S := L.S
    hq := L.hq
    hS := L.hS
    ha := L.ha
    hmcharge := L.hmcharge
    hmLB := L.hmLB
    Hsep := L.Hsep
    Λ := L.Λ
    radM := L.radM
    hradM := L.hradM
    hspanF := L.hspanF
    hN := L.hN
    hFof := L.hFof
    hlenD := hg.2.1
    hw := hw
    mw := fun Z => Real.exp (-L.ξ * ((Z.card : ℝ) * L.fb))
    hmw := fun Z => Real.exp_pos _
    hwm := hwm
    lam := fun Z => Real.exp (p.ξ.1 * -(sphereAvg (addFun h (-Fof Z)) 1 0))
    hlam := fun Z => Real.exp_pos _
    hM := fun Z _ => hM Z
    hfin := fun Z _ => hfin Z
    C := L.C
    Arest := L.Arest
    inactive := L.inactive
    δ := L.δ
    H := L.H
    hC := L.hC
    hH := L.hH
    hArest0 := L.hArest0
    hrest := L.hrest
    hinact0 := L.hinact0
    hinactH := L.hinactH
    hinactive := L.hinactive
    herror := L.herror
    hrestore := L.hrestore
    hnear := hnear
    hr := L.hr
    hWeyl := fun Z _ => hWeyl Z
    hθL := L.hθL
    hθu0 := L.hθu0
    hθ := L.hθ
    hSu := L.hSu
    hκ := L.hκ
    hnear' := hnear' }, rfl, rfl, rfl⟩


open Classical in
/-- **The survivor label core (visiting form) with constructed windows**, at a good realization. -/
theorem S18SurvivorLabelCoreRWPdF.coreF {p : Parameters} {Dr Er : Rule p} {α : Type*} [DecidableEq α]
    {h : Distribution p.d} {R : ℝ} {k r : ℕ} {q : ℝ} {f : α → Space p.d → ℝ}
    {Sel : Distribution p.d → C(unitInterval, Space p.d)}
    {x y : cappedConstraint (0 : Space p.d) R} {Fof : Finset α → C(Space p.d, ℝ)} {c : ℝ → ℝ}
    {θ : ℝ} {U : α → Set (Space p.d)} {b c1 κ C' δ' : ℝ}
    (L : S18SurvivorLabelCoreRWPdF p Dr Er h R k r q f Sel x y Fof c θ U b c1 κ C' δ')
    (hf : ∀ i, Continuous (f i)) (hgD : h ∈ s18GoodField p Dr) (hgE : h ∈ s18GoodField p Er)
    (hcomp : ∀ a a', (Er h).toExtMetric (a, a') ≤ ENNReal.ofReal C' * (Dr h).toExtMetric (a, a'))
    (hxy : (x : Space p.d) ≠ y)
    (hSelRel : ∀ g, (∃ P', (g, P') ∈ S18ConstrainedGeodesicRel Dr (x : Space p.d) y
        (cappedConstraint (0 : Space p.d) R)
        (s18ConstrainedSpeed Dr (cappedConstraint (0 : Space p.d) R) x y)) →
      (g, Sel g) ∈ S18ConstrainedGeodesicRel Dr (x : Space p.d) y
        (cappedConstraint (0 : Space p.d) R)
        (s18ConstrainedSpeed Dr (cappedConstraint (0 : Space p.d) R) x y))
    (hDfin : (Dr h).toExtMetric.internal (cappedConstraint (0 : Space p.d) R) (x, y) < ⊤) :
    ∃ L' : S18SurvivorLabelCoreVisPdF p Dr Er h R k r q f Sel x y Fof c θ U b c1 κ C' δ',
      L'.S0 = L.S0 ∧ L'.z = L.z ∧ L'.Hsep = L.Hsep := by
  have hcompC : ∀ a a', (Er h).toExtMetric (a, a') ≤
      ENNReal.ofReal L.C * (Dr h).toExtMetric (a, a') := by
    rw [L.hCeq]; exact hcomp
  have hrestore : ∀ Z, S18AllowedSubset L.S0 (s18Forbidden L.S0 L.z L.Hsep) Z →
      (∀ i ∈ Z, ∃ t ∈ Icc (0 : ℝ) 1, 0 < f i (IccExtend zero_le_one (s18BasePath Sel (Fof Z) h) t)) →
      (Er h).toExtMetric.internal (cappedConstraint (0 : Space p.d) R) (x, y) ≤
        ENNReal.ofReal L.C * (Dr h).toExtMetric.weightedDistOn (discountWeight f L.ξ Z)
          (cappedConstraint (0 : Space p.d) R) (x, y) +
        ENNReal.ofReal (2 * L.Arest * s18EvActCount p Dr Er Sel U (fun g => i11RawUnit p c R 0 g)
            b c1 Fof h Z * q * L.S + 2 * L.inactive * ((Z.card : ℝ) -
            s18EvActCount p Dr Er Sel U (fun g => i11RawUnit p c R 0 g) b c1 Fof h Z) * q * L.S) := by
    intro Z hZ hvis
    have hZS : Z ⊆ L.S0 := hZ.1
    have hvw : ∀ i ∈ Z, ∀ w ∈ U i, discountWeight f p.ξ.1 Z w = L.wS i w := by
      intro i hi w hw
      rw [L.hwS i (hZS hi) w hw]
      unfold discountWeight
      congr 1
      rw [Finset.sum_eq_single i (fun j hj hji => L.f_eq_zero (hZS hi) (hZS hj) (Ne.symm hji) hw)
        (fun hi' => absurd hi hi')]
    rw [L.hξeq]
    exact s18_hrestore_of_firstLast p Dr Er h hgD hgE (isCompact_cappedConstraint _ _) x y hxy Sel
      hSelRel hDfin L.hC.le hcompC f hf L.hfb Z Fof (L.hFof Z) U c R b c1 L.hArest0 L.hinact0
      L.hq.le L.hS.le L.W (fun i hi => L.hWopen i (hZS hi)) (fun i hi => L.hposW i (hZS hi))
      (fun i hi => L.hxW i (hZS hi)) (fun i hi => L.hyW i (hZS hi)) hvis (L.hinter Z hZ hvis)
      L.buffers (fun i hi => L.hbufK i (hZS hi)) L.wS (L.thr Z) hvw (L.hthr Z hZ) (L.hobl Z hZ hvis)
  exact ⟨{
    S0 := L.S0
    ξ := L.ξ
    hξ := L.hξ
    hk := L.hk
    hNk := L.hNk
    z := L.z
    rad := L.rad
    m := L.m
    hrad := L.hrad
    gm := L.gm
    wm := L.wm
    hgm := L.hgm
    hgw := L.hgw
    hgw2 := L.hgw2
    hsuppf := L.hsuppf
    hcolor := L.hcolor
    hxfar := L.hxfar
    hxfar2 := L.hxfar2
    hyfar := L.hyfar
    hlo := L.hlo
    hhi := L.hhi
    τ₀ := L.τ₀
    hτ₀ := L.hτ₀
    hvisit := L.hvisit
    hlow := L.hlow
    aI := L.aI
    haI := L.haI
    hinsΓ := L.hinsΓ
    a := L.a
    S := L.S
    hq := L.hq
    hS := L.hS
    ha := L.ha
    hmcharge := L.hmcharge
    hmLB := L.hmLB
    Hsep := L.Hsep
    Λ := L.Λ
    radM := L.radM
    hradM := L.hradM
    hspanF := L.hspanF
    hN := L.hN
    hFof := L.hFof
    C := L.C
    Arest := L.Arest
    inactive := L.inactive
    δ := L.δ
    H := L.H
    hC := L.hC
    hH := L.hH
    hArest0 := L.hArest0
    hrest := L.hrest
    hinact0 := L.hinact0
    hinactH := L.hinactH
    hinactive := L.hinactive
    herror := L.herror
    hr := L.hr
    hθL := L.hθL
    hθu0 := L.hθu0
    hθ := L.hθ
    hSu := L.hSu
    hκ := L.hκ
    hξeq := L.hξeq
    fb := L.fb
    hfb := L.hfb
    hCeq := L.hCeq
    hδeq := L.hδeq
    hrestore := hrestore }, rfl, rfl, rfl⟩


end

section
open Set MeasureTheory Filter Topology
open scoped _root_.ENNReal
open Assembly Interfaces HigherDimLQGMetric
open LQGMetric.MetricGeometry

/-- A survivor scene whose output clause implies another **on the scene's allowed subsets** is a scene
for the other clause (`S18SurvivorSceneAVisE.mono_out` reads only `Z ⊆ S0`). -/
def S18SurvivorSceneAVisE.mono_outA {X α : Type*} [DecidableEq α] {D E : ExtMetric X} {K : Set X}
    {S0 : Finset α} {k r : ℕ} {q : ℝ} {Out Out' : Finset α → Prop}
    (sc : S18SurvivorSceneAVisE D E K S0 k r q Out)
    (h : ∀ Z, S18AllowedSubset S0 sc.Fpair Z → Out Z → Out' Z) :
    S18SurvivorSceneAVisE D E K S0 k r q Out' :=
  { sc with hout := fun Z hZ hc => h Z hZ (sc.hout Z hZ hc) }

open Classical in
/-- **C7d: the record's survivor clause with outputs in the capped event 7** (cores over the uncapped sums `Fs`; on `|Z| ≤ k` the capped `F` agrees with `Fs`). The C7 core `L`
(`S18SurvivorLabelCoreRWSPdC6`) gives the far-gap chain's core (`L.toRWF`), hence windows, label data
and the existing survivor scene for event 2 (`.core`, `.data`, `.scene`); every output of the scene lies
in event 7 at the survivor field: the cap is `hDle`; the crossing of each label of `Z` on the outer shell
`[4·radR, 8·radR] = [8·L.rad, 16·L.rad]` is `L.hlowO` moved to the discounted field by lemma L1
(`c7r_event3_outer`; `F_Z` vanishes there by `c7r_profileSum_vanish_outer` at `s = 8`, from `hsuppA`,
`L.hsuppf`, `L.hcolor` and `16 ≤ 2·K.wm = L.wm`), with charge `aD·q·u ≤ a·q·S ≤ mO i` (`L.hmOLB`); the
certificate and the span event are `hlabCR`'s conjuncts. -/
theorem s18_hsurvL_of_coreC7d (p : Parameters) {D E : Rule p} (c : ℝ → ℝ) (hc : ∀ r, 0 ≤ c r)
    {C : ℝ} (hC : 0 < C) (pt₁ pt₂ : ℝ → (Fin p.d → ℚ) → Space p.d)
    (hpt₁ : ∀ R, 0 < R → ∀ q, pt₁ R q ∈ cappedConstraint (0 : Space p.d) R)
    (hpt₂ : ∀ R, 0 < R → ∀ q, pt₂ R q ∈ cappedConstraint (0 : Space p.d) R)
    (Wm₁ Wm₂ : ℝ → Finset (Fin p.d → ℚ)) (B₀ : ℝ) {Lab : Type} [DecidableEq Lab] (nc J : ℕ)
    (θ₀ : ℝ) (grid : ℝ → ℝ → (Fin p.d → ℚ) × (Fin p.d → ℚ) → ℕ × Fin nc × Fin J × ℕ → Finset Lab)
    (f : Lab → Space p.d → ℝ) (hf : ∀ i, Continuous (f i)) (U : Lab → Set (Space p.d))
    (F : ℝ → ℝ → (Fin p.d → ℚ) × (Fin p.d → ℚ) → ℕ × Fin nc × Fin J × ℕ → ℕ → Finset Lab →
      C(Space p.d, ℝ))
    (Fs : ℝ → ℝ → (Fin p.d → ℚ) × (Fin p.d → ℚ) → ℕ × Fin nc × Fin J × ℕ → Finset Lab →
      C(Space p.d, ℝ))
    (Gprof : Set ℤ) (r k : ℕ)
    (hFs : ∀ ε R e b m Z, Z.card ≤ k → F ε R e b m Z = Fs ε R e b Z) (θ v₀ κ : ℝ) (θb bA : ℕ × Fin nc × Fin J × ℕ → ℝ) (c₁ : ℝ)
    (εMax₀ : ℝ) (badL : ℝ → ℝ → Set (Distribution p.d))
    (hxy : ∀ ε ∈ Ioo 0 εMax₀, ∀ R : ℝ, 0 < R →
      ∀ e ∈ s18RecW Wm₁ C (ε ^ (B₀ + 1)) ×ˢ s18RecW Wm₂ C (ε ^ (B₀ + 1)), pt₁ R e.1 ≠ pt₂ R e.2)
    (AUp : ℝ) (zR : Lab → Space p.d) (radR : Lab → ℝ)
    (hsuppA : ∀ i, tsupport (f i) ⊆
      {w | radR i < cubicalRadius (w - zR i) ∧ cubicalRadius (w - zR i) < 2 * radR i})
    (K : T18C7Consts)
    (aD : ℝ) (Θ : Lab → T18PDc3bArmData p.d) (Λ' : ℝ)
    (hlabCR : ∀ Sel, S18RecordSelector p D pt₁ pt₂ Sel →
      ∀ ε ∈ Ioo 0 εMax₀, ∀ R : ℝ, ∀ hR : 0 < R, S18ScaleDensityAt θ Gprof ε R →
      ∀ ω ∈ menuNearMaxEvent (i11Metric D) (i11Metric E) (fun R h => i11RawUnit p c R 0 h) C AUp
          (fun ε => s18RecW Wm₁ C (ε ^ (B₀ + 1))) (fun ε => s18RecW Wm₂ C (ε ^ (B₀ + 1))) pt₁ pt₂
          (fun ε => ε ^ (B₀ + 1)) (s18RecEta B₀ C) ε R,
        ω ∉ badL ε R → ω ∈ s18GoodSet p D E C →
        ∀ e ∈ s18RecW Wm₁ C (ε ^ (B₀ + 1)) ×ˢ s18RecW Wm₂ C (ε ^ (B₀ + 1)),
        (i11Metric D ω).internal (cappedConstraint (0 : Space p.d) R)
            (⟨pt₁ R e.1, hpt₁ R hR e.1⟩, ⟨pt₂ R e.2, hpt₂ R hR e.2⟩) ≤
          ENNReal.ofReal ((AUp + 2 * s18RecEta B₀ C ε) * i11RawUnit p c R 0 ω) →
        ENNReal.ofReal C * (i11Metric D ω).internal (cappedConstraint (0 : Space p.d) R)
            (⟨pt₁ R e.1, hpt₁ R hR e.1⟩, ⟨pt₂ R e.2, hpt₂ R hR e.2⟩) ≤
          (i11Metric E ω).internal (cappedConstraint (0 : Space p.d) R)
            (⟨pt₁ R e.1, hpt₁ R hR e.1⟩, ⟨pt₂ R e.2, hpt₂ R hR e.2⟩) +
            ENNReal.ofReal (ε ^ (B₀ + 1) * i11RawUnit p c R 0 ω) →
        ∃ b ∈ assemblyBins nc J B₀ θ₀ ε,
        ∃ L : S18SurvivorLabelCoreRWSPdC6 p D E ω R k r (assemblyQ b) f (Sel R e)
            ⟨pt₁ R e.1, hpt₁ R hR e.1⟩ ⟨pt₂ R e.2, hpt₂ R hR e.2⟩
            (fun Z => Fs ε R e b Z) c (θb b) U (bA b) c₁ κ C (ε ^ (B₀ + 1)),
          L.S0 ⊆ grid ε R e b ∧ v₀ / (Real.log ε⁻¹) ^ 2 ≤ (L.S0.card : ℝ) * assemblyQ b
          ∧ (∀ i ∈ L.S0, L.z i = zR i ∧ L.rad i = radR i / 2)
          ∧ (L.gm = 4 ∧ L.wm = 2 * K.wm)
          ∧ (∀ i ∈ L.S0, ω ∈ t18Cert D E zR radR Θ i)
          ∧ aD ≤ L.a
          ∧ (2 + L.gm) * L.radM ≤ L.Hsep
          -- R8 repair 1: the span clause of event 4 at the survivor's outputs (O11's conclusion)
          ∧ (∀ Z, S18AllowedSubset L.S0 (s18Forbidden L.S0 L.z L.Hsep) Z →
              ω ∈ i11SpanEvent p D (Sel R e) Z (Fs ε R e b Z)
              (cappedConstraint (0 : Space p.d) R) ⟨pt₁ R e.1, hpt₁ R hR e.1⟩
              ⟨pt₂ R e.2, hpt₂ R hR e.2⟩ c R zR radR Λ' (assemblyQ b) (fun i => (Θ i).base.W))) :
    ∀ Sel, S18RecordSelector p D pt₁ pt₂ Sel →
      ∀ ε ∈ Ioo 0 εMax₀, ∀ R : ℝ, 0 < R → S18ScaleDensityAt θ Gprof ε R →
      ∀ ω ∈ menuNearMaxEvent (i11Metric D) (i11Metric E) (fun R h => i11RawUnit p c R 0 h) C AUp
          (fun ε => s18RecW Wm₁ C (ε ^ (B₀ + 1))) (fun ε => s18RecW Wm₂ C (ε ^ (B₀ + 1))) pt₁ pt₂
          (fun ε => ε ^ (B₀ + 1)) (s18RecEta B₀ C) ε R,
        ω ∉ badL ε R → ω ∈ (fun _ _ => s18GoodSet p D E C) ε R →
        ∃ e ∈ s18RecW Wm₁ C (ε ^ (B₀ + 1)) ×ˢ s18RecW Wm₂ C (ε ^ (B₀ + 1)),
        ∃ b ∈ assemblyBins nc J B₀ θ₀ ε, ∃ S0 : Finset Lab, S0 ⊆ grid ε R e b ∧
          v₀ / (Real.log ε⁻¹) ^ 2 ≤ (S0.card : ℝ) * assemblyQ b ∧
          Nonempty (S18SurvivorSceneAVisE (i11Metric D ω) (i11Metric E ω)
            (cappedConstraint (0 : Space p.d) R) S0 k r (assemblyQ b)
            (fun Z => ω ∈ s18RecordEvent7c p D E Sel pt₁ pt₂ f U F c θb bA c₁ κ C B₀ AUp zR radR (fun i => 4 * radR i) aD Θ Λ' k
              ε R e b Z.card Z)) := by
  intro Sel hSel ε hε R hR hdens ω hω hbad hgood
  obtain ⟨⟨hgD, hgE⟩, hcomp⟩ := hgood
  obtain ⟨q₁, hq₁, q₂, hq₂, h₁, h₂, hDle, hnm⟩ := hω
  have he : (q₁, q₂) ∈ s18RecW Wm₁ C (ε ^ (B₀ + 1)) ×ˢ s18RecW Wm₂ C (ε ^ (B₀ + 1)) :=
    Finset.mem_product.mpr ⟨hq₁, hq₂⟩
  obtain ⟨b, hb, L, hL0, hunit, hzr, hgmwm, hcert, haDa, -, hspan⟩ := hlabCR Sel hSel ε hε R hR hdens ω
    ⟨q₁, hq₁, q₂, hq₂, h₁, h₂, hDle, hnm⟩ hbad ⟨⟨hgD, hgE⟩, hcomp⟩ (q₁, q₂) he hDle hnm
  have hxR := hpt₁ R hR q₁
  have hyR := hpt₂ R hR q₂
  have hDfin : (i11Metric D ω).internal (cappedConstraint (0 : Space p.d) R)
      (⟨pt₁ R q₁, hxR⟩, ⟨pt₂ R q₂, hyR⟩) < ⊤ :=
    hDle.trans_lt ENNReal.ofReal_lt_top
  obtain ⟨Lc, hSc, hzc, hHc⟩ := (L.toRWF hcomp).coreF hf hgD hgE hcomp (hxy ε hε R hR _ he)
    (fun g hg => hSel R (q₁, q₂) hxR hyR g hg) hDfin
  have hu0 : 0 ≤ i11RawUnit p c R 0 ω := mul_nonneg (hc R) (Real.exp_pos _).le
  have hδS : 0 ≤ ε ^ (B₀ + 1) * i11RawUnit p c R 0 ω :=
    mul_nonneg (Real.rpow_nonneg hε.1.le _) hu0
  obtain ⟨L', hS0, hz', hH'⟩ := Lc.dataF hf hgD hDfin hC.le hδS hnm
  have hS : L'.S0 = L.S0 := hS0.trans hSc
  obtain ⟨sc, hFp⟩ := L'.sceneF (hxy ε hε R hR _ he) (fun g hg => hSel R (q₁, q₂) hxR hyR g hg) hC.le
  have hmono : ∀ Z, S18AllowedSubset L'.S0 sc.Fpair Z →
      ω ∈ i11FullOutputEvent2 p D E (Sel R (q₁, q₂)) f U Z (Fs ε R (q₁, q₂) b Z)
        (cappedConstraint (0 : Space p.d) R) ⟨pt₁ R q₁, hxR⟩ ⟨pt₂ R q₂, hyR⟩ c R (θb b) (bA b) c₁
        ⌈κ * (Z.card : ℝ)⌉₊ C (ε ^ (B₀ + 1)) →
      ω ∈ s18RecordEvent7c p D E Sel pt₁ pt₂ f U F c θb bA c₁ κ C B₀ AUp zR radR (fun i => 4 * radR i) aD Θ Λ' k
        ε R (q₁, q₂) b Z.card Z := by
    intro Z hZA hout
    have hZ : Z ⊆ L'.S0 := hZA.1
    have hZ' : Z ⊆ L.S0 := hS ▸ hZ
    have hZal : S18AllowedSubset L.S0 (s18Forbidden L.S0 L.z L.Hsep) Z := by
      have h1 : sc.Fpair = s18Forbidden L.S0 L.z L.Hsep := by
        rw [hFp, hS, hz', hH', hzc, hHc]; rfl
      have h2 := hZA
      rw [h1, hS] at h2
      exact h2
    unfold s18RecordEvent7c
    split_ifs with hZk
    swap
    · exact Set.mem_univ _
    unfold s18RecordEvent7
    simp only [hR, hxR, hyR, and_self, ↓reduceDIte]
    rw [hFs ε R (q₁, q₂) b Z.card Z hZk]
    refine ⟨⟨⟨⟨hout, hDle⟩, ?_⟩, fun i hi => hcert i (hZ' hi)⟩, hspan Z hZal⟩
    intro i hi
    obtain ⟨hz, hr⟩ := hzr i (hZ' hi)
    have hradi := L.hrad i (hZ' hi)
    have hrR : 0 < radR i := by rw [hr] at hradi; linarith
    have hsuppi : tsupport (f i) ⊆ {w | cubicalRadius (w - L.z i) < 8 * L.rad i} := by
      intro w hw
      have h2 := (hsuppA i hw).2
      show cubicalRadius (w - L.z i) < 8 * L.rad i
      rw [hz, hr]
      linarith
    have hvan := c7r_profileSum_vanish_outer f L.S0 Z hZ' L.z L.rad L.hrad
      (gm := L.gm) (wm := L.wm) (s := 8) (by linarith [L.hgw, L.hgm])
      (by rw [hgmwm.2]; linarith [K.wm_ge]) L.hsuppf L.hcolor hi hsuppi
      (Fs ε R (q₁, q₂) b Z) (fun w => L.hFof Z w)
    have hcr := c7r_event3_outer p D hgD (Fs ε R (q₁, q₂) b Z) hradi hvan
      (L.hlowO i (hZ' hi)) (L.hmOLB i (hZ' hi)) haDa L.hq.le L.hS.le
    rw [hz, hr, show 8 * (radR i / 2) = 4 * radR i by ring, L.hSu] at hcr
    exact hcr
  exact ⟨(q₁, q₂), he, b, hb, L'.S0, hS ▸ hL0, hS ▸ hunit, ⟨sc.mono_outA hmono⟩⟩



open Classical in
/-- **C7d (F-CM repair): field 4's per-pair record at C7 with the C7 ledger core and the CM bound only
on capped sums** — `S18PairPredecessorDataRPdC7b` with `Fs`, `hFs`; `hlabCR`'s core and span conjunct
and `hlabLCV` over the uncapped `Fs`. Docstring of the C7 original follows. **C7-Core: field 4's per-pair record at C7** (QAUDIT-9 §K2, §K′1, §L2). `S18PairPredecessorDataRPdC5`
with: `hsuppA` (each bump supported in the signed band `radR < ρ < 2·radR`) for `hsuppR`; the label
constants `K : T18C7Consts` and the adopted contract `hΘ : T18C7CtrR …`; §L2's exponent `ν ∈ (0, 1)`;
`hlabCR` over the C7 survivor core `S18SurvivorLabelCoreRWSPdC6` with `L.z = zR`, `L.rad = radR / 2`,
`L.gm = 4`, `L.wm = 2·K.wm` (so contacts on `ρ = 2r`, far gaps beyond `4r`, outer shell `[4r, 8r]`);
`hlabLCV` over the counted outputs of event 7 (crossing at `4·radR`, certificates and span at `radR`),
with the ledger core `S18LedgerLabelCoreWV` unchanged. Every other field verbatim. -/
inductive S18PairPredecessorDataRPdC7d (p : Parameters) (D E : Rule p) (c : ℝ → ℝ)
    (AUp pUp ARev pRev : ℝ) (pt₁ pt₂ : ℝ → (Fin p.d → ℚ) → Space p.d) (U₁ U₂ : ℝ → Set (Space p.d))
    (Wm₁ Wm₂ : ℝ → Finset (Fin p.d → ℚ)) (Cm K₀ δ₀ b₂ : ℝ) : Prop where
  | intro
      (C : ℝ)
      (hCdef : C = i11Upper p D E)
      (hpt₁ : ∀ R, 0 < R → ∀ q, pt₁ R q ∈ cappedConstraint (0 : Space p.d) R)
      (hpt₂ : ∀ R, 0 < R → ∀ q, pt₂ R q ∈ cappedConstraint (0 : Space p.d) R)
      (hU₁ : ∀ R, U₁ R ⊆ cappedConstraint (0 : Space p.d) R)
      (hU₂ : ∀ R, U₂ R ⊆ cappedConstraint (0 : Space p.d) R)
      (B₀ : ℝ)
      (hB₀ : 0 ≤ B₀)
      (Lab : Type)
      [decLab : DecidableEq Lab]
      (nc : ℕ)
      (J : ℕ)
      (θ₀ : ℝ)
      (H : ℝ)
      (hθ₀ : 0 ≤ θ₀)
      (hH : 1 ≤ H)
      (grid : ℝ → ℝ → (Fin p.d → ℚ) × (Fin p.d → ℚ) → ℕ × Fin nc × Fin J × ℕ → Finset Lab)
      (f : Lab → Space p.d → ℝ)
      (hf : ∀ i, Continuous (f i))
      (U : Lab → Set (Space p.d))
      (hUo : ∀ j, IsOpen (U j))
      (hUb : ∀ j, Bornology.IsBounded (U j))
      (F : ℝ → ℝ → (Fin p.d → ℚ) × (Fin p.d → ℚ) → ℕ × Fin nc × Fin J × ℕ → ℕ → Finset Lab → C(Space p.d, ℝ))
      (M : ℝ)
      (hF : ∀ ε R e b m Z, IsCMBounded (F ε R e b m Z) M)
      (σ : ℤ)
      (r : ℕ)
      (k : ℕ)
      (hk : 1 ≤ k)
      (θ : ℝ)
      (v₀ : ℝ)
      (α : ℝ)
      (κ : ℝ)
      (hθ : θ < 3 / 4)
      (hv₀ : 0 < v₀)
      (hv₀1 : v₀ ≤ 1)
      (hα0 : 0 < α)
      (hα1 : α < 1)
      (hκ : 0 ≤ κ)
      (hγ : 0 ≤ α * κ * θ₀ - 2 * (p.d : ℝ) * (1 - α))
      (hdecay : 0 < (α * κ * θ₀ - 2 * (p.d : ℝ) * (1 - α)) * (r : ℝ) - 2 * K₀ * (B₀ + 1))
      (hrk : ∀ m ∈ Finset.Icc r k, ⌈κ * (m : ℝ)⌉₊ ≤ m)
      -- F-CM: the uncapped sums the cores and the ledger use; `F` (capped, CM-bounded) agrees on `|Z| ≤ k`
      (Fs : ℝ → ℝ → (Fin p.d → ℚ) × (Fin p.d → ℚ) → ℕ × Fin nc × Fin J × ℕ → Finset Lab → C(Space p.d, ℝ))
      (hFs : ∀ ε R e b m Z, Z.card ≤ k → F ε R e b m Z = Fs ε R e b Z)
      (θb : ℕ × Fin nc × Fin J × ℕ → ℝ)
      (bA : ℕ × Fin nc × Fin J × ℕ → ℝ)
      (hθb : ∀ b, 0 ≤ θb b)
      (c₁ : ℝ)
      (bl : ℝ)
      (Arest : ℝ)
      (H₀ : ℝ)
      (hc₁ : 0 ≤ c₁)
      (hCc : c₁ < C)
      (hbl : 0 < bl)
      (hArest : 0 ≤ Arest)
      (εMax₀ : ℝ)
      (hεMax₀ : 0 < εMax₀)
      (hεsmall : ∀ ε ∈ Ioo 0 εMax₀, ε ^ (B₀ + 1) / (8 * C) < δ₀ ∧ ε ^ (B₀ + 1) ≤ C * AUp)
      (hgrid : ∀ ε ∈ Ioo 0 εMax₀, ∀ R : ℝ, 0 < R → ∀ e ∈ s18RecW Wm₁ C (ε ^ (B₀ + 1)) ×ˢ s18RecW Wm₂ C (ε ^ (B₀ + 1)), ∀ b ∈ assemblyBins nc J B₀ θ₀ ε, ((grid ε R e b).card : ℝ) ≤ H * ε ^ (-2 * (p.d : ℝ)))
      (hxy : ∀ ε ∈ Ioo 0 εMax₀, ∀ R : ℝ, 0 < R → ∀ e ∈ s18RecW Wm₁ C (ε ^ (B₀ + 1)) ×ˢ s18RecW Wm₂ C (ε ^ (B₀ + 1)), pt₁ R e.1 ≠ pt₂ R e.2)
      -- R-D4(0): additive record data
      (zR : Lab → Space p.d)
      (radR : Lab → ℝ)
      (hradR : ∀ i, 0 < radR i)
      -- every label's bump lives inside the inner hole of its own middle shell
      (hsuppA : ∀ i, tsupport (f i) ⊆
        {w | radR i < cubicalRadius (w - zR i) ∧ cubicalRadius (w - zR i) < 2 * radR i})
      -- §I1/§I2: the label constants and the strengthened contract (replaces `ρc Hm αm βm hΘ`)
      (K : T18C7Consts)
      (Θ : Lab → T18PDc3bArmData p.d)
      (hΘ : ∀ i, T18C7CtrR p.ξ.1 c K (Θ i) (zR i) (radR i) (f i) (U i) c₁)
      -- unchanged: the certificates are null-measurable
      (hCertM : ∀ i, NullMeasurableSet (t18Cert D E zR radR Θ i) (i11Law p))
      (aD : ℝ)
      (haD : 0 < aD)
      -- §I1: the crossing charge is at most the insertion charge the contract certifies
      (haDK : aD ≤ K.a')
      -- QAUDIT-9 §L2 (ruling Q65): the mesoscopic exponent (the assembly reads `c7Nν ε ν`)
      (ν : ℝ)
      (hν : 0 < ν ∧ ν < 1)
      -- D4-LedgerC4 repairs (orchestrator addendum 04:22): (v) the bin universe is `wm`-separated
      (hsep : ∀ ε R e b, ∀ i ∈ grid ε R e b, ∀ j ∈ grid ε R e b, i ≠ j →
        K.wm * (radR i + radR j) < cubicalRadius (zR i - zR j))
      -- (ii) every bump of the bin universe vanishes on the macro sphere `∂B(0, R)`
      (hvanR : ∀ ε R e b, ∀ i ∈ grid ε R e b, ∀ u : Space p.d, ‖u‖ = 1 →
        f i ((0 : Space p.d) + R • u) = 0)
      -- (vi) the menu points lie in the open shell `R/4 < ρ < 4R` (for Corollary 12.12's `hfinae`)
      (hptS : ∀ R, 0 < R → ∀ q,
        (R / 4 < cubicalRadius (pt₁ R q - 0) ∧ cubicalRadius (pt₁ R q - 0) < 4 * R) ∧
        (R / 4 < cubicalRadius (pt₂ R q - 0) ∧ cubicalRadius (pt₂ R q - 0) < 4 * R))
      (Work : Distribution p.d → Space p.d → ℤ → Prop)
      (G : Set ℤ)
      (Lcap : ℝ)
      (ρ : ℝ)
      (Ex : ℝ → ℝ → Set (Distribution p.d))
      (hbadW : ∀ ε ∈ Ioo 0 εMax₀, ∀ R : ℝ, 0 < R → (i11Law p).real (t18pdbBadL (i11Metric D) (i11RawUnit p c) Work G AUp Lcap ρ ε R) ≤ pUp / 48)
      (hEx : ∀ ε ∈ Ioo 0 εMax₀, ∀ R : ℝ, 0 < R → (i11Law p).real (Ex ε R) ≤ pUp / 48)
      (hlabCR : ∀ Sel, S18RecordSelector p D pt₁ pt₂ Sel → ∀ ε ∈ Ioo 0 εMax₀, ∀ R : ℝ, ∀ hR : 0 < R, S18ScaleDensityAt θ (t18pdaProfLevels p D E c ARev pRev σ) ε R → ∀ ω ∈ menuNearMaxEvent (i11Metric D) (i11Metric E) (fun R h => i11RawUnit p c R 0 h) C AUp (fun ε => s18RecW Wm₁ C (ε ^ (B₀ + 1))) (fun ε => s18RecW Wm₂ C (ε ^ (B₀ + 1))) pt₁ pt₂ (fun ε => ε ^ (B₀ + 1)) (s18RecEta B₀ C) ε R, ω ∉ t18pdbBadL (i11Metric D) (i11RawUnit p c) Work G AUp Lcap ρ ε R ∪ Ex ε R → ω ∈ s18GoodSet p D E C → ∀ e ∈ s18RecW Wm₁ C (ε ^ (B₀ + 1)) ×ˢ s18RecW Wm₂ C (ε ^ (B₀ + 1)), (i11Metric D ω).internal (cappedConstraint (0 : Space p.d) R) (⟨pt₁ R e.1, hpt₁ R hR e.1⟩, ⟨pt₂ R e.2, hpt₂ R hR e.2⟩) ≤ ENNReal.ofReal ((AUp + 2 * s18RecEta B₀ C ε) * i11RawUnit p c R 0 ω) → ENNReal.ofReal C * (i11Metric D ω).internal (cappedConstraint (0 : Space p.d) R) (⟨pt₁ R e.1, hpt₁ R hR e.1⟩, ⟨pt₂ R e.2, hpt₂ R hR e.2⟩) ≤ (i11Metric E ω).internal (cappedConstraint (0 : Space p.d) R) (⟨pt₁ R e.1, hpt₁ R hR e.1⟩, ⟨pt₂ R e.2, hpt₂ R hR e.2⟩) + ENNReal.ofReal (ε ^ (B₀ + 1) * i11RawUnit p c R 0 ω) → ∃ b ∈ assemblyBins nc J B₀ θ₀ ε, ∃ L : S18SurvivorLabelCoreRWSPdC6 p D E ω R k r (assemblyQ b) f (Sel R e) ⟨pt₁ R e.1, hpt₁ R hR e.1⟩ ⟨pt₂ R e.2, hpt₂ R hR e.2⟩ (fun Z => Fs ε R e b Z) c (θb b) U (bA b) c₁ κ C (ε ^ (B₀ + 1)), L.S0 ⊆ grid ε R e b ∧ v₀ / (Real.log ε⁻¹) ^ 2 ≤ (L.S0.card : ℝ) * assemblyQ b
          -- R-D4(2): the four additive conjuncts
          ∧ (∀ i ∈ L.S0, L.z i = zR i ∧ L.rad i = radR i / 2)
          ∧ (L.gm = 4 ∧ L.wm = 2 * K.wm)
          ∧ (∀ i ∈ L.S0, ω ∈ t18Cert D E zR radR Θ i)
          ∧ aD ≤ L.a
          ∧ (2 + L.gm) * L.radM ≤ L.Hsep
          -- R8 repair 1: the span clause of event 4 at the survivor's outputs (O11's conclusion)
          ∧ (∀ Z, S18AllowedSubset L.S0 (s18Forbidden L.S0 L.z L.Hsep) Z →
              ω ∈ i11SpanEvent p D (Sel R e) Z (Fs ε R e b Z)
              (cappedConstraint (0 : Space p.d) R) ⟨pt₁ R e.1, hpt₁ R hR e.1⟩
              ⟨pt₂ R e.2, hpt₂ R hR e.2⟩ c R zR radR K.Λ' (assemblyQ b) (fun i => (Θ i).base.W)))
      -- R-D4(1): the ledger clause over the counted outputs' labels, event 3
      (hlabLCV : ∀ Sel, S18RecordSelector p D pt₁ pt₂ Sel → ∀ ε ∈ Ioo 0 εMax₀, ∀ R : ℝ, ∀ hR : 0 < R,
        S18ScaleDensityAt θ (t18pdaProfLevels p D E c ARev pRev σ) ε R →
        ∀ e ∈ s18RecW Wm₁ C (ε ^ (B₀ + 1)) ×ˢ s18RecW Wm₂ C (ε ^ (B₀ + 1)),
        ∀ b ∈ assemblyBins nc J B₀ θ₀ ε, ∀ m ∈ Finset.Icc r k, ∀ᵐ ω ∂(i11Law p),
        let fam := ((grid ε R e b).powersetCard m).filter (fun Z => addFun ω (Fs ε R e b Z) ∈
          i11FullOutputEvent7 p D E (Sel R e) f U Z (Fs ε R e b Z) (cappedConstraint 0 R)
            ⟨pt₁ R e.1, hpt₁ R hR e.1⟩ ⟨pt₂ R e.2, hpt₂ R hR e.2⟩ c R (θb b) (bA b) c₁
            ⌈κ * (m : ℝ)⌉₊ C (ε ^ (B₀ + 1))
            (AUp + 2 * s18RecEta B₀ C ε) zR radR (fun i => 4 * radR i) aD (assemblyQ b) (t18Cert D E zR radR Θ) K.Λ' (fun i => (Θ i).base.W))
        Nonempty (S18LedgerLabelCoreWVC7 p D E (Sel R e) R ⟨pt₁ R e.1, hpt₁ R hR e.1⟩
          ⟨pt₂ R e.2, hpt₂ R hR e.2⟩ ω U f
          (fam.biUnion id) fam (i11RawUnit p c R 0) (bA b) ⌈κ * (m : ℝ)⌉₊ (assemblyQ b)
          (ε ^ (B₀ + 1)) C c₁ Arest bl H₀ (fun Z => Fs ε R e b Z) c))
      : S18PairPredecessorDataRPdC7d p D E c AUp pUp ARev pRev pt₁ pt₂ U₁ U₂ Wm₁ Wm₂ Cm K₀ δ₀ b₂

open Classical in
/-- **C7: IF-11's predecessors at one threshold `b₂`** (`i11_suppressionPredecessors_of_coresFLSgPdC5` with the C7 core, `hsuppA`, event 7) from the record's two clauses with
R-D4 (`hlabCR` with the four conjuncts, `hlabLCV` over the counted outputs' labels in event 4). -/
theorem i11_suppressionPredecessors_of_coresC7d (p : Parameters)
    {D E : Rule p} (hgDae : ∀ᵐ h ∂i11Law p, h ∈ s18GoodField p D)
    (hgEae : ∀ᵐ h ∂i11Law p, h ∈ s18GoodField p E)
    (hD : Canonical p D) (hDpre : PreStrong p D) (hE : Canonical p E) (hEpre : PreStrong p E)
    (c : ℝ → ℝ) (hc : ∀ r, 0 ≤ c r) {C AUp pUp ARev pRev : ℝ} (hCdef : C = i11Upper p D E)
    (hAUp : 0 < AUp) (hpUp : 0 < pUp)
    -- Corollary 13.9 for `(D, E)`
    {c₀ C₀ : ℝ} (hc₀ : 0 < c₀) (hlow : LowerConst (i11Law p) (i11Metric D) (i11Metric E) c₀)
    (hup₀ : UpperConst (i11Law p) (i11Metric D) (i11Metric E) C₀)
    (hnd : ¬ ∀ᵐ h ∂i11Law p, ∀ x y, i11Metric D h (x, y) = 0 ∨ i11Metric D h (x, y) = ⊤)
    -- SV-18.3: menus at the two collars, at every mesh `δ < δ₀`
    (pt₁ pt₂ : ℝ → (Fin p.d → ℚ) → Space p.d)
    (hpt₁ : ∀ R, 0 < R → ∀ q, pt₁ R q ∈ cappedConstraint (0 : Space p.d) R)
    (hpt₂ : ∀ R, 0 < R → ∀ q, pt₂ R q ∈ cappedConstraint (0 : Space p.d) R)
    (U₁ U₂ : ℝ → Set (Space p.d)) (hU₁ : ∀ R, U₁ R ⊆ cappedConstraint (0 : Space p.d) R)
    (hU₂ : ∀ R, U₂ R ⊆ cappedConstraint (0 : Space p.d) R)
    (Wm₁ Wm₂ : ℝ → Finset (Fin p.d → ℚ)) {Cm K₀ δ₀ B₀ : ℝ} (hCm : 0 ≤ Cm) (hδ₀ : 0 < δ₀)
    (hB₀ : 0 ≤ B₀)
    (hWm₁ : ∀ δ ∈ Ioo 0 δ₀, ((Wm₁ δ).card : ℝ) ≤ Cm * δ ^ (-K₀))
    (hWm₂ : ∀ δ ∈ Ioo 0 δ₀, ((Wm₂ δ).card : ℝ) ≤ Cm * δ ^ (-K₀))
    (hacc₁ : ∀ δ ∈ Ioo 0 δ₀, ∀ R : ℝ, 0 < R → (i11Law p).real {ω | ¬ ∀ x,
      cubicalRadius (x - 0) = R → S08GeodesicContact (i11Metric D ω) R (AUp * i11RawUnit p c R 0 ω) x →
        ∃ q ∈ Wm₁ δ, ∃ (hx : x ∈ U₁ R) (hq : pt₁ R q ∈ U₁ R),
          (i11Metric D ω).internal (U₁ R) (⟨x, hx⟩, ⟨pt₁ R q, hq⟩) ≤
            ENNReal.ofReal (δ * i11RawUnit p c R 0 ω)} ≤ pUp / 24)
    (hacc₂ : ∀ δ ∈ Ioo 0 δ₀, ∀ R : ℝ, 0 < R → (i11Law p).real {ω | ¬ ∀ x,
      cubicalRadius (x - 0) = 2 * R → S08GeodesicContact (i11Metric D ω) R (AUp * i11RawUnit p c R 0 ω) x →
        ∃ q ∈ Wm₂ δ, ∃ (hx : x ∈ U₂ R) (hq : pt₂ R q ∈ U₂ R),
          (i11Metric D ω).internal (U₂ R) (⟨x, hx⟩, ⟨pt₂ R q, hq⟩) ≤
            ENNReal.ofReal (δ * i11RawUnit p c R 0 ω)} ≤ pUp / 24)
    -- the label universe: bins, grids, profiles, activity regions
    (Lab : Type) [DecidableEq Lab] (nc J : ℕ) {θ₀ H : ℝ} (hθ₀ : 0 ≤ θ₀) (hH : 1 ≤ H)
    (grid : ℝ → ℝ → (Fin p.d → ℚ) × (Fin p.d → ℚ) → ℕ × Fin nc × Fin J × ℕ → Finset Lab)
    (f : Lab → Space p.d → ℝ) (hf : ∀ i, Continuous (f i)) (U : Lab → Set (Space p.d))
    (hUo : ∀ j, IsOpen (U j)) (hUb : ∀ j, Bornology.IsBounded (U j))
    (F : ℝ → ℝ → (Fin p.d → ℚ) × (Fin p.d → ℚ) → ℕ × Fin nc × Fin J × ℕ → ℕ → Finset Lab →
      C(Space p.d, ℝ)) {M : ℝ} (hF : ∀ ε R e b m Z, IsCMBounded (F ε R e b m Z) M)
    -- counting constants (SV-18.22, `exists_assembly_constants`)
    (Gprof : Set ℤ) (σ : ℤ) (r k : ℕ) (hk : 1 ≤ k) {θ v₀ α κ : ℝ} (hθ : θ < 3 / 4)
    (hv₀ : 0 < v₀) (hv₀1 : v₀ ≤ 1) (hα0 : 0 < α) (hα1 : α < 1) (hκ : 0 ≤ κ)
    (hγ : 0 ≤ α * κ * θ₀ - 2 * (p.d : ℝ) * (1 - α))
    (hdecay : 0 < (α * κ * θ₀ - 2 * (p.d : ℝ) * (1 - α)) * (r : ℝ) - 2 * K₀ * (B₀ + 1))
    (hrk : ∀ m ∈ Finset.Icc r k, ⌈κ * (m : ℝ)⌉₊ ≤ m)
    (Fs : ℝ → ℝ → (Fin p.d → ℚ) × (Fin p.d → ℚ) → ℕ × Fin nc × Fin J × ℕ → Finset Lab →
      C(Space p.d, ℝ))
    (hFs : ∀ ε R e b m Z, Z.card ≤ k → F ε R e b m Z = Fs ε R e b Z)
    -- event and ledger constants
    (θb bA : ℕ × Fin nc × Fin J × ℕ → ℝ) (hθb : ∀ b, 0 ≤ θb b)
    {c₁ bl Arest H₀ : ℝ} (hc₁ : 0 ≤ c₁) (hCc : c₁ < C) (hbl : 0 < bl) (hArest : 0 ≤ Arest)
    -- smallness of `ε`
    {εMax₀ : ℝ} (hεMax₀ : 0 < εMax₀)
    (hεsmall : ∀ ε ∈ Ioo 0 εMax₀, ε ^ (B₀ + 1) / (8 * C) < δ₀ ∧ ε ^ (B₀ + 1) ≤ C * AUp)
    (hgrid : ∀ ε ∈ Ioo 0 εMax₀, ∀ R : ℝ, 0 < R →
      ∀ e ∈ s18RecW Wm₁ C (ε ^ (B₀ + 1)) ×ˢ s18RecW Wm₂ C (ε ^ (B₀ + 1)),
      ∀ b ∈ assemblyBins nc J B₀ θ₀ ε, ((grid ε R e b).card : ℝ) ≤ H * ε ^ (-2 * (p.d : ℝ)))
    (hxy : ∀ ε ∈ Ioo 0 εMax₀, ∀ R : ℝ, 0 < R →
      ∀ e ∈ s18RecW Wm₁ C (ε ^ (B₀ + 1)) ×ˢ s18RecW Wm₂ C (ε ^ (B₀ + 1)), pt₁ R e.1 ≠ pt₂ R e.2)
    -- §I's data and the one named hypothesis
    (hspanM : S18SpanClauseNullMeas p)
    (zR : Lab → Space p.d) (radR : Lab → ℝ) (hradR : ∀ i, 0 < radR i) (aD : ℝ)
    (Θ : Lab → T18PDc3bArmData p.d) (Λ' : ℝ)
    (hCertM : ∀ i, NullMeasurableSet (t18Cert D E zR radR Θ i) (i11Law p))
    (hsuppA : ∀ i, tsupport (f i) ⊆
      {w | radR i < cubicalRadius (w - zR i) ∧ cubicalRadius (w - zR i) < 2 * radR i})
    (K : T18C7Consts)
    -- the label system: its failure event, the survivor side's a.s. set, and its two clauses
    (badL : ℝ → ℝ → Set (Distribution p.d))
    (hbadL : ∀ ε ∈ Ioo 0 εMax₀, ∀ R : ℝ, 0 < R → (i11Law p).real (badL ε R) ≤ pUp / 24)
    (hlabCR : ∀ Sel, S18RecordSelector p D pt₁ pt₂ Sel →
      ∀ ε ∈ Ioo 0 εMax₀, ∀ R : ℝ, ∀ hR : 0 < R, S18ScaleDensityAt θ Gprof ε R →
      ∀ ω ∈ menuNearMaxEvent (i11Metric D) (i11Metric E) (fun R h => i11RawUnit p c R 0 h) C AUp
          (fun ε => s18RecW Wm₁ C (ε ^ (B₀ + 1))) (fun ε => s18RecW Wm₂ C (ε ^ (B₀ + 1))) pt₁ pt₂
          (fun ε => ε ^ (B₀ + 1)) (s18RecEta B₀ C) ε R,
        ω ∉ badL ε R → ω ∈ s18GoodSet p D E C →
        ∀ e ∈ s18RecW Wm₁ C (ε ^ (B₀ + 1)) ×ˢ s18RecW Wm₂ C (ε ^ (B₀ + 1)),
        (i11Metric D ω).internal (cappedConstraint (0 : Space p.d) R)
            (⟨pt₁ R e.1, hpt₁ R hR e.1⟩, ⟨pt₂ R e.2, hpt₂ R hR e.2⟩) ≤
          ENNReal.ofReal ((AUp + 2 * s18RecEta B₀ C ε) * i11RawUnit p c R 0 ω) →
        ENNReal.ofReal C * (i11Metric D ω).internal (cappedConstraint (0 : Space p.d) R)
            (⟨pt₁ R e.1, hpt₁ R hR e.1⟩, ⟨pt₂ R e.2, hpt₂ R hR e.2⟩) ≤
          (i11Metric E ω).internal (cappedConstraint (0 : Space p.d) R)
            (⟨pt₁ R e.1, hpt₁ R hR e.1⟩, ⟨pt₂ R e.2, hpt₂ R hR e.2⟩) +
            ENNReal.ofReal (ε ^ (B₀ + 1) * i11RawUnit p c R 0 ω) →
        ∃ b ∈ assemblyBins nc J B₀ θ₀ ε,
        ∃ L : S18SurvivorLabelCoreRWSPdC6 p D E ω R k r (assemblyQ b) f (Sel R e)
            ⟨pt₁ R e.1, hpt₁ R hR e.1⟩ ⟨pt₂ R e.2, hpt₂ R hR e.2⟩
            (fun Z => Fs ε R e b Z) c (θb b) U (bA b) c₁ κ C (ε ^ (B₀ + 1)),
          L.S0 ⊆ grid ε R e b ∧ v₀ / (Real.log ε⁻¹) ^ 2 ≤ (L.S0.card : ℝ) * assemblyQ b
          ∧ (∀ i ∈ L.S0, L.z i = zR i ∧ L.rad i = radR i / 2)
          ∧ (L.gm = 4 ∧ L.wm = 2 * K.wm)
          ∧ (∀ i ∈ L.S0, ω ∈ t18Cert D E zR radR Θ i)
          ∧ aD ≤ L.a
          ∧ (2 + L.gm) * L.radM ≤ L.Hsep
          -- R8 repair 1: the span clause of event 4 at the survivor's outputs (O11's conclusion)
          ∧ (∀ Z, S18AllowedSubset L.S0 (s18Forbidden L.S0 L.z L.Hsep) Z →
              ω ∈ i11SpanEvent p D (Sel R e) Z (Fs ε R e b Z)
              (cappedConstraint (0 : Space p.d) R) ⟨pt₁ R e.1, hpt₁ R hR e.1⟩
              ⟨pt₂ R e.2, hpt₂ R hR e.2⟩ c R zR radR Λ' (assemblyQ b) (fun i => (Θ i).base.W)))
    (hlabLCV : ∀ Sel, S18RecordSelector p D pt₁ pt₂ Sel →
      ∀ ε ∈ Ioo 0 εMax₀, ∀ R : ℝ, ∀ hR : 0 < R, S18ScaleDensityAt θ Gprof ε R →
      ∀ e ∈ s18RecW Wm₁ C (ε ^ (B₀ + 1)) ×ˢ s18RecW Wm₂ C (ε ^ (B₀ + 1)),
      ∀ b ∈ assemblyBins nc J B₀ θ₀ ε, ∀ m ∈ Finset.Icc r k, ∀ᵐ ω ∂(i11Law p),
      let fam := ((grid ε R e b).powersetCard m).filter (fun Z => addFun ω (Fs ε R e b Z) ∈
        i11FullOutputEvent7 p D E (Sel R e) f U Z (Fs ε R e b Z) (cappedConstraint 0 R)
          ⟨pt₁ R e.1, hpt₁ R hR e.1⟩ ⟨pt₂ R e.2, hpt₂ R hR e.2⟩ c R (θb b) (bA b) c₁
          ⌈κ * (m : ℝ)⌉₊ C (ε ^ (B₀ + 1))
          (AUp + 2 * s18RecEta B₀ C ε) zR radR (fun i => 4 * radR i) aD (assemblyQ b) (t18Cert D E zR radR Θ) Λ' (fun i => (Θ i).base.W))
      Nonempty (S18LedgerLabelCoreWVC7 p D E (Sel R e) R ⟨pt₁ R e.1, hpt₁ R hR e.1⟩
        ⟨pt₂ R e.2, hpt₂ R hR e.2⟩ ω U f
        (fam.biUnion id) fam (i11RawUnit p c R 0) (bA b) ⌈κ * (m : ℝ)⌉₊ (assemblyQ b)
        (ε ^ (B₀ + 1)) C c₁ Arest bl H₀ (fun Z => Fs ε R e b Z) c))
    (b₂ : ℝ)
    (htransport : ∀ j ∈ S18CappedGoodLevels (i11Law p) (i11Metric E) (i11Metric D)
        (fun R h => i11RawUnit p c R 0 h) ARev pRev b₂, j + σ ∈ Gprof) :
    ∃ ι β L : Type, S18SuppressionPredecessors ι β L (i11Law p) id
      (i11Metric D) (i11Metric E) (fun R h => i11RawUnit p c R 0 h)
      (i11Upper p D E) AUp pUp ARev pRev b₂ := by
  subst hCdef
  obtain ⟨hcpos, hcC, hae, -, -⟩ := exists_optimal_comparison_constants hc₀ hlow hup₀ hnd
  have hCpos : 0 < i11Upper p D E := lt_of_lt_of_le hcpos hcC
  have hup : UpperConst (i11Law p) (i11Metric D) (i11Metric E) (i11Upper p D E) :=
    ⟨hcpos.le.trans hcC, hae.mono fun ω h x y => (h x y).2⟩
  have hAUp' := hAUp
  obtain ⟨X, hG, hσ⟩ := s18_sceneRecordAVisGE_canonical7c p hD hDpre hE hEpre c hCpos hpUp hup pt₁ pt₂
    hpt₁ hpt₂ U₁ U₂ hU₁ hU₂ Wm₁ Wm₂ hCm hδ₀ hB₀ hWm₁ hWm₂ hacc₁ hacc₂ Lab nc J hθ₀ hH grid f hf U
    hUo hUb F hF Gprof σ r k hk hθ hv₀ hv₀1 hα0 hα1 hκ hγ hdecay hrk θb bA hθb hc₁ hCc hbl hArest
    hεMax₀ hεsmall hgrid hxy hspanM zR radR (fun i => 4 * radR i) hradR aD Θ Λ' hCertM badL hbadL
    (fun _ _ => s18GoodSet p D E (i11Upper p D E))
    (fun _ _ _ _ => s18GoodSet_ae_of_good p hgDae hgEae hup)
    (s18_hsurvL_of_coreC7d p c hc hCpos pt₁ pt₂ hpt₁ hpt₂ Wm₁ Wm₂ B₀ nc J θ₀ grid f hf U F Fs Gprof r
      k hFs θ v₀ κ θb bA c₁ εMax₀ badL hxy AUp zR radR hsuppA K aD Θ Λ' hlabCR)
    (s18_hgeomL_of_coreWVg7c p hgDae hgEae c hc hCpos hup pt₁ pt₂ hpt₁ hpt₂ Wm₁ Wm₂ B₀ nc J θ₀ grid f U
      F Fs Gprof r k θ κ hFs θb bA hθb hc₁ hArest εMax₀ hxy AUp zR radR (fun i => 4 * radR i) aD Θ Λ' hlabLCV)
  exact ⟨X.G₁ × X.G₂, ℕ × Fin X.nc × Fin X.J × ℕ, Finset X.Lab,
    X.predecessors (i11_two_le_dim p) (i11_isNormalizedLGF_id p) measurable_id
      (fun R h => mul_nonneg (hc R) (Real.exp_pos _).le) hCpos hAUp'
      (by rw [hG, hσ]; exact htransport)⟩

open Classical in
/-- **C7-Core: the field `pairPredecessors` from the C7 record** (`S18PairPredecessorDataRPdC7d`; as the C5 theorem) — the binders of
`s18_asm5PairPredecessorField_of_pathMenusPdC4` with `hdata` producing `S18PairPredecessorDataRPdC7d`,
the crossing measurability discharged (`s18ShiftedCrossingNullMeas_holds`), and the one named
hypothesis `hspanM : S18SpanClauseNullMeas p` (null-measurability of event 4's span clause). -/
theorem s18_asm5PairPredecessorField_of_pathMenusPdC7d (p : Parameters)
    (hspanM : S18SpanClauseNullMeas p)
    (hB : I13CanonicalBoundedBallsInput p) (hcor : S18PairCor139Input p)
    (pt₁ pt₂ : Rule p → (ℝ → ℝ) → ℝ → (Fin p.d → ℚ) → Space p.d)
    (U₁ U₂ : Rule p → (ℝ → ℝ) → ℝ → Set (Space p.d))
    (hmenu : ∀ D E : Rule p, Canonical p D → PreStrong p D → Canonical p E → PreStrong p E →
      ∀ c : ℝ → ℝ, (∀ r, 0 ≤ c r) → I11RescalingProfile p E c →
      S08CollarGeodesicMenuInput p D c (pt₁ D c) (pt₂ D c) (U₁ D c) (U₂ D c))
    (hdata : ∀ D E : Rule p, Canonical p D → PreStrong p D → Canonical p E → PreStrong p E →
      ∀ c : ℝ → ℝ, (∀ r, 0 ≤ c r) → I11RescalingProfile p E c →
      ∀ p₀ A₀ : ℝ, 0 < p₀ → 0 < A₀ →
      ∃ AUp pUp ARev pRev : ℝ, A₀ ≤ AUp ∧ 0 < pUp ∧ pUp ≤ p₀ ∧ A₀ ≤ ARev ∧ 0 < pRev ∧
        pRev ≤ p₀ ∧ ∀ (Wm₁ Wm₂ : ℝ → Finset (Fin p.d → ℚ)) (Cm K₀ δ₀ : ℝ),
          S18MenuOutputG p D c AUp pUp (pt₁ D c) (pt₂ D c) (U₁ D c) (U₂ D c) Wm₁ Wm₂ Cm K₀ δ₀ →
          ∀ b₂ : ℝ, (i11Upper p D E)⁻¹ < b₂ → i11Upper p E D / 2 ≤ b₂ → b₂ < i11Upper p E D →
          S18PairPredecessorDataRPdC7d p D E c AUp pUp ARev pRev (pt₁ D c) (pt₂ D c) (U₁ D c)
            (U₂ D c) Wm₁ Wm₂ Cm K₀ δ₀ b₂) :
    S01.ASM5PairPredecessorField p := by
  intro D E hD hDpre hE hEpre c hc hprof p₀ A₀ hp₀ hA₀
  obtain ⟨c₀, C₀, hc₀, hlow, hup₀, hnd⟩ := hcor D E hD hDpre hE hEpre
  obtain ⟨AUp, pUp, ARev, pRev, h1, h2, h3, h4, h5, h6, X⟩ :=
    hdata D E hD hDpre hE hEpre c hc hprof p₀ A₀ hp₀ hA₀
  have hAUp : 0 < AUp := hA₀.trans_le h1
  obtain ⟨nrm₁, nrm₂, Bn, hBn, hBn₁, hBn₂, hin₁, hin₂⟩ :=
    hmenu D E hD hDpre hE hEpre c hc hprof AUp hAUp
  obtain ⟨Wm₁, Wm₂, Cm, K₀, δ₀, hM⟩ :=
    s18_recordMenus_of_geoMesh p D c AUp (pt₁ D c) (pt₂ D c) (U₁ D c) (U₂ D c) nrm₁ nrm₂ hBn
      hBn₁ hBn₂ hin₁ hin₂ h2
  refine ⟨AUp, pUp, ARev, pRev, h1, h2, h3, h4, h5, h6, ?_⟩
  intro b₂ hb1 hb2 hb3
  obtain ⟨C, hCdef, hpt₁, hpt₂, hU₁, hU₂, B₀, hB₀, Lab, nc, J, θ₀, H, hθ₀, hH, grid, f, hf, U, hUo, hUb, F, M, hF, σ, r, k, hk, θ, v₀, α, κ, hθ, hv₀, hv₀1, hα0, hα1, hκ, hγ, hdecay, hrk, Fs, hFs, θb, bA, hθb, c₁, bl, Arest, H₀, hc₁, hCc, hbl, hArest, εMax₀, hεMax₀, hεsmall, hgrid, hxy, zR, radR, hradR, hsuppA, K, Θ, hΘ, hCertM, aD, haD, haDK, -, -, -, -, -,
    Work, G, Lcap, ρ, Ex, hbadW, hEx, hlabCR, hlabLCV⟩ :=
    X Wm₁ Wm₂ Cm K₀ δ₀ hM b₂ hb1 hb2 hb3
  obtain ⟨hCm, hδ₀, hWm₁, hWm₂, hacc₁, hacc₂⟩ := hM
  have hbadL : ∀ ε ∈ Ioo 0 εMax₀, ∀ R : ℝ, 0 < R → (i11Law p).real
      (t18pdbBadL (i11Metric D) (i11RawUnit p c) Work G AUp Lcap ρ ε R ∪ Ex ε R) ≤ pUp / 24 := by
    intro ε hε R hR
    have h1 := hbadW ε hε R hR
    have h2 := hEx ε hε R hR
    calc (i11Law p).real (t18pdbBadL (i11Metric D) (i11RawUnit p c) Work G AUp Lcap ρ ε R ∪ Ex ε R)
        ≤ (i11Law p).real (t18pdbBadL (i11Metric D) (i11RawUnit p c) Work G AUp Lcap ρ ε R) +
            (i11Law p).real (Ex ε R) := measureReal_union_le _ _
      _ ≤ pUp / 24 := by linarith
  exact
    i11_suppressionPredecessors_of_coresC7d p (s18GoodField_ae_of_balls p hB hD hDpre)
      (s18GoodField_ae_of_balls p hB hE hEpre) hD hDpre hE hEpre c hc hCdef hAUp h2 hc₀ hlow
      hup₀ hnd (pt₁ D c) (pt₂ D c) hpt₁ hpt₂ (U₁ D c) (U₂ D c) hU₁ hU₂ Wm₁ Wm₂ hCm hδ₀ hB₀ hWm₁
      hWm₂ hacc₁ hacc₂ Lab nc J hθ₀ hH grid f hf U hUo hUb F hF (t18pdaProfLevels p D E c ARev pRev σ) σ r k hk hθ hv₀ hv₀1 hα0 hα1
      hκ hγ hdecay hrk Fs hFs θb bA hθb hc₁ hCc hbl hArest hεMax₀ hεsmall hgrid hxy
      hspanM zR radR hradR aD Θ K.Λ' hCertM hsuppA K
      (fun ε R => t18pdbBadL (i11Metric D) (i11RawUnit p c) Work G AUp Lcap ρ ε R ∪ Ex ε R) hbadL
      hlabCR hlabLCV b₂ (t18pda_htransport p D E c ARev pRev σ b₂ hb1 hb2 hb3)




/-- **Field 4's C7 record data at T1's collar menus, C7 ledger core, capped CM bound** (`T12F4RecordDataC7` with
`S18PairPredecessorDataRPdC7d`). -/
def T12F4RecordDataC7d (p : Parameters) : Prop :=
  ∀ D E : Rule p, Canonical p D → PreStrong p D → Canonical p E → PreStrong p E →
    ∀ c : ℝ → ℝ, (∀ r, 0 ≤ c r) → I11RescalingProfile p E c →
    ∀ p₀ A₀ : ℝ, 0 < p₀ → 0 < A₀ →
    ∃ AUp pUp ARev pRev : ℝ, A₀ ≤ AUp ∧ 0 < pUp ∧ pUp ≤ p₀ ∧ A₀ ≤ ARev ∧ 0 < pRev ∧
      pRev ≤ p₀ ∧ ∀ (Wm₁ Wm₂ : ℝ → Finset (Fin p.d → ℚ)) (Cm K₀ δ₀ : ℝ),
        S18MenuOutputG p D c AUp pUp (t08gaPt₁ p D c) (t08gaPt₂ p D c) (t08gaU₁ p D c)
          (t08gaU₂ p D c) Wm₁ Wm₂ Cm K₀ δ₀ →
        ∀ b₂ : ℝ, (i11Upper p D E)⁻¹ < b₂ → i11Upper p E D / 2 ≤ b₂ → b₂ < i11Upper p E D →
        S18PairPredecessorDataRPdC7d p D E c AUp pUp ARev pRev (t08gaPt₁ p D c) (t08gaPt₂ p D c)
          (t08gaU₁ p D c) (t08gaU₂ p D c) Wm₁ Wm₂ Cm K₀ δ₀ b₂

/-- **The field `pairPredecessors` from the switched C7 record data**. -/
theorem s18_asm5PairPredecessorField_of_recordDataC7d (p : Parameters) (hQ : 0 < Q p)
    (hspanM : S18SpanClauseNullMeas p) (h : T12F4RecordDataC7d p) :
    S01.ASM5PairPredecessorField p :=
  s18_asm5PairPredecessorField_of_pathMenusPdC7d p hspanM
    (I13CanonicalBoundedBallsInput_holdsA (t18pdbc_xferA p hQ))
    (S15.t13acm_pairCor139A p (t18pdbc_xferA p hQ) (s09_uniformEstimates_holds p hQ))
    (t08gaPt₁ p) (t08gaPt₂ p) (t08gaU₁ p) (t08gaU₂ p) (t08ga_hmenu p hQ) h

end

end PositiveQMetric

#print axioms PositiveQMetric.o16c7d_sceneOfLabelsPdF
#print axioms PositiveQMetric.o16c7d_fullOfLabelsPdF
#print axioms PositiveQMetric.o16c7d_fullOnCommonPathPdF
#print axioms PositiveQMetric.o16c7d_ofFull
#print axioms PositiveQMetric.o16c7d_ofLabelsPdF
#print axioms PositiveQMetric.S18SurvivorLabelDataVisPdF.sceneF
#print axioms PositiveQMetric.S18SurvivorLabelCoreVisPdF.dataF
#print axioms PositiveQMetric.S18SurvivorLabelCoreRWPdF.coreF
#print axioms PositiveQMetric.S18SurvivorSceneAVisE.mono_outA
#print axioms PositiveQMetric.s18_hsurvL_of_coreC7d
#print axioms PositiveQMetric.i11_suppressionPredecessors_of_coresC7d
#print axioms PositiveQMetric.s18_asm5PairPredecessorField_of_pathMenusPdC7d
#print axioms PositiveQMetric.s18_asm5PairPredecessorField_of_recordDataC7d
