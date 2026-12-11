import PositiveQMetric.S18.AssemblyVisBuilders

/-!
# SV-18: the survivor builders with insertion at contact times of the common path

Copies of `survivorSceneAVis_of_labels`, `i11_survivorSceneAVis_full_of_labels`,
`i11_survivorSceneAVis_full_on_commonPath`, `i11_survivorSceneAVis2_of_labels`,
`S18SurvivorLabelDataVis` (+ `.scene`) and `s18_hsurvL_of_labelDataVis` (suffix `Pc`), in which
the insertion field `hinsΓ` is asked only at two interior times `τ, τ' ∈ (0, L)` of the path whose points
lie in the contact region (Proposition 13.19 item 1 at path contacts), not between every two
points of the region. The only consumer, the insertion routes of the scene, uses it exactly there.
-/

namespace PositiveQMetric

section
open Set LQGMetric.MetricGeometry
open scoped ENNReal

/-- A path time whose point lies in a region avoided by both endpoints is interior. -/
theorem s18pc_mem_Ioo_of_contact {d : ℕ} {Γ : Set (Space d)} {P : ℝ → Space d} {L τ : ℝ}
    (h0 : P 0 ∉ Γ) (hL : P L ∉ Γ) (hτ : τ ∈ Icc 0 L) (hΓ : P τ ∈ Γ) : τ ∈ Ioo 0 L := by
  refine ⟨lt_of_le_of_ne hτ.1 ?_, lt_of_le_of_ne hτ.2 ?_⟩
  · rintro rfl
    exact h0 hΓ
  · rintro rfl
    exact hL hΓ

open Classical in
/-- **A survivor scene from the labels' working data.** The window fields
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
theorem survivorSceneAVis_of_labelsPc {d : ℕ} {α : Type*} [DecidableEq α]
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
    (aI : α → ℝ) (haI : ∀ i ∈ S0, 0 ≤ aI i)
    -- S17's insertion obligation on the contact regions
    (hinsΓ : ∀ i ∈ S0, ∀ τ ∈ Ioo 0 L, ∀ τ' ∈ Ioo 0 L, P τ ∈ Γ i → P τ' ∈ Γ i →
      D.weightedDistOn (fun z' => Real.exp (-ξ * f i z')) (W i) (P τ, P τ') <
        ENNReal.ofReal (aI i / 2))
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
    Nonempty (S18SurvivorSceneAVis D E K S0 k r q Out) := by
  let V : α → Set ℝ := fun i => {τ | τ ∈ Icc 0 L ∧ P τ ∈ Γ i}
  have hwin : ∀ i ∈ S0, IsClosed (V i) ∧ ∃ c e : ℝ, c < e ∧ Icc c e ⊆ V i ∧ m i ≤ e - c :=
    fun i hi => label_window D P hcont hunit (z i) (hrad i hi) (Γ i) (hΓ i hi) (hshell i hi)
      (hτ₀ i hi) (hvisit i hi) (hfar i hi) (hlow i hi)
  have hcross : ∀ i ∈ S0, ∃ c e : ℝ, c < e ∧ Icc c e ⊆ V i ∧ m i ≤ e - c :=
    fun i hi => (hwin i hi).2
  choose! c e hce hceV hcem using hcross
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
      V := V
      hVc := fun i hi => (hwin i hi).1
      hVsub := fun i _ τ hτ => hτ.1
      hVdisj := ?_
      hvanish := ?_
      W := W
      hWK := hWK
      hsep := ?_
      aI := aI
      haI := haI
      hroute := ?_
      c := c
      d := e
      hcd := hce
      hcross := hceV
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
      hout := hout }⟩
  · intro i hi j hj hij hjF
    refine Set.disjoint_left.mpr fun τ hτi hτj => ?_
    exact Set.disjoint_left.mp (hΓdisj i hi j hj hij hjF) hτi.2 hτj.2
  · intro i hi
    exact hvanish_of_contactRegion (f i) (Γ i) (hsupp i hi) P hcont (hend0 i hi) (hendL i hi)
  · intro i hi j hj hij hjF x hx
    by_contra hne
    exact Set.disjoint_left.mp (hsepW i hi j hj hij hjF)
      (subset_tsupport _ (Function.mem_support.mpr hne)) hx
  · intro i hi g hg τ hτ τ' hτ'
    exact hroute_of_weightedDistOn_lt D (f i) ξ (aI i) (W i) (P τ) (P τ')
      (hinsΓ i hi τ (s18pc_mem_Ioo_of_contact (hend0 i hi) (hendL i hi) hτ.1 hτ.2) τ'
        (s18pc_mem_Ioo_of_contact (hend0 i hi) (hendL i hi) hτ'.1 hτ'.2) hτ.2 hτ'.2) g hg
  · intro i hi
    exact (hmcharge i hi).trans (hcem i hi)
  · intro i hi
    exact (hmLB i hi).trans (hcem i hi)

open Assembly Interfaces HigherDimLQGMetric in
open Classical in
/-- **The canonical survivor scene with the full output event** (visit ∩ drop ∩ activity):
the scene's activity count is the event's count `s18EvActCount`. -/
theorem i11_survivorSceneAVis_full_of_labelsPc (p : Parameters) (Dr Er : Rule p) {α : Type*} [DecidableEq α]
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
    (aI : α → ℝ) (haI : ∀ i ∈ S0, 0 ≤ aI i)
    -- S17's insertion obligation on the contact regions
    (hinsΓ : ∀ i ∈ S0, ∀ τ ∈ Ioo 0 L, ∀ τ' ∈ Ioo 0 L, P τ ∈ Γ i → P τ' ∈ Γ i →
      (Dr h).toExtMetric.weightedDistOn (fun z' => Real.exp (-ξ * f i z')) (W i) (P τ, P τ') <
        ENNReal.ofReal (aI i / 2))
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
    Nonempty (S18SurvivorSceneAVis (Dr h).toExtMetric (Er h).toExtMetric K S0 k r q
      (fun Z => h ∈ i11FullOutputEvent p Dr Er Sel f U Z (Fof Z) K x y c R θ b c1
        ⌈κ * (Z.card : ℝ)⌉₊)) := by
  have hdisc : ∀ Z, discountWeight f ξ Z = fun z' => Real.exp (-ξ * Fof Z z') := by
    intro Z; funext z'; unfold discountWeight; rw [hFof Z z']
  refine survivorSceneAVis_of_labelsPc (Dr h).toExtMetric (Er h).toExtMetric K S0 k r q _ f hξ P hL hP
    hPK hunit hcont hk Xf Fpair hF hNk hN z rad m hrad Γ W hΓ hshell τ₀ hτ₀ hvisit hfar hlow
    hΓdisj hend0 hendL hsupp hWK hsepW aI haI hinsΓ hq hS hmcharge hmLB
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
theorem i11_survivorSceneAVis_full_on_commonPathPc (p : Parameters) (Dr Er : Rule p) {α : Type*} [DecidableEq α]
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
    (aI : α → ℝ) (haI : ∀ i ∈ S0, 0 ≤ aI i)
    -- S17's insertion obligation on the contact regions
    (hinsΓ : ∀ i ∈ S0, ∀ τ ∈ Ioo 0 (s18CommonLength Dr K x y h),
      ∀ τ' ∈ Ioo 0 (s18CommonLength Dr K x y h),
      s18CommonUnitPath Dr Sel K x y h τ ∈ Γ i → s18CommonUnitPath Dr Sel K x y h τ' ∈ Γ i →
      (Dr h).toExtMetric.weightedDistOn (fun z' => Real.exp (-ξ * f i z')) (W i)
        (s18CommonUnitPath Dr Sel K x y h τ, s18CommonUnitPath Dr Sel K x y h τ') <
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
    Nonempty (S18SurvivorSceneAVis (Dr h).toExtMetric (Er h).toExtMetric K S0 k r q
      (fun Z => h ∈ i11FullOutputEvent p Dr Er Sel f U Z (Fof Z) K x y c R θ b c1
        ⌈κ * (Z.card : ℝ)⌉₊)) := by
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
  refine i11_survivorSceneAVis_full_of_labelsPc p Dr Er h hKc S0 k r q f hξ P hL.le hP hPK hunit hPcont
    hk Xf Fpair hF hNk hN z rad m hrad Γ W hΓ hshell τ₀ hτ₀ hvisit
    (fun i hi => ⟨L, ⟨(hτ₀ i hi).2, le_rfl⟩, by rw [hPL]; exact hfar i hi⟩) hlow hΓdisj
    (fun i hi => by rw [hP0]; exact hend0 i hi) (fun i hi => by rw [hPL]; exact hendL i hi)
    hsupp hWK hsepW aI haI hinsΓ hq hS hmcharge hmLB Sel x y hxy hSelRel hP0 hPL Fof hFof hlenD hw
    mw hmw hwm lam hlam hM hfin c R θ U b c1 κ hC ha hH hArest0 hrest hinact0 hinactH hinactive
    herror (fun Z hZ hv => ?_) ?_ hr hWeyl hLint hθL hθu0 hθ hSu hκ
  · rw [e0, e1, hP0, hPL]
    exact hrestore Z hZ hv
  · rw [e0, e1]
    exact hnear

end

section
open Set MeasureTheory
open scoped ENNReal
open Assembly Interfaces HigherDimLQGMetric

open Classical in
/-- **The survivor scene from label-level data.** -/
theorem i11_survivorSceneAVis2_of_labelsPc (p : Parameters) (Dr Er : Rule p) {α : Type*} [DecidableEq α]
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
    (hgm : 2 ≤ gm) (hgw : gm ≤ wm)
    (hsuppf : ∀ i ∈ S0, tsupport (f i) ⊆ {x | cubicalRadius (x - z i) < gm * rad i})
    (hcolor : ∀ i ∈ S0, ∀ j ∈ S0, i ≠ j → wm * (rad i + rad j) < cubicalRadius (z i - z j))
    (hxfar : ∀ i ∈ S0, gm * rad i < cubicalRadius ((x : Space p.d) - z i))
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
    (hinsΓ : ∀ i ∈ S0, ∀ τ ∈ Ioo 0 (s18CommonLength Dr (cappedConstraint (0 : Space p.d) R) x y h), ∀ τ' ∈ Ioo 0 (s18CommonLength Dr (cappedConstraint (0 : Space p.d) R) x y h),
      s18CommonUnitPath Dr Sel (cappedConstraint (0 : Space p.d) R) x y h τ ∈ s18CBall (z i) (gm * rad i) →
      s18CommonUnitPath Dr Sel (cappedConstraint (0 : Space p.d) R) x y h τ' ∈ s18CBall (z i) (gm * rad i) →
      (Dr h).toExtMetric.weightedDistOn (fun z' => Real.exp (-ξ * f i z'))
        (s18CBall (z i) (wm * rad i)) (s18CommonUnitPath Dr Sel (cappedConstraint (0 : Space p.d) R) x y h τ, s18CommonUnitPath Dr Sel (cappedConstraint (0 : Space p.d) R) x y h τ') <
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
    Nonempty (S18SurvivorSceneAVis (Dr h).toExtMetric (Er h).toExtMetric
      (cappedConstraint (0 : Space p.d) R) S0 k r q
      (fun Z => h ∈ i11FullOutputEvent2 p Dr Er Sel f U Z (Fof Z)
        (cappedConstraint (0 : Space p.d) R) x y c R θ b c1 ⌈κ * (Z.card : ℝ)⌉₊ C' δ')) := by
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
  have hsc := i11_survivorSceneAVis_full_on_commonPathPc p Dr Er h hKc S0 k r q f hξ Sel x y hxy hSelRel
    hlam0 hM0 hfin0 hk ⌊Λ / (a * q * S)⌋₊ (s18Forbidden S0 z Hsep) hF hNk hN z rad m hrad
    (fun i => s18CBall (z i) (gm * rad i)) (fun i => s18CBall (z i) (wm * rad i)) hΓ hshell τ₀ hτ₀
    hvisit hfar hlow hΓdisj hend0 hendL hsupp hWK hsepW aI haI hinsΓ hq hS hmcharge hmLB Fof hFof
    hlenD hw mw hmw hwm lam hlam hM hfin c R θ U b c1 κ hC ha hH hArest0 hrest hinact0 hinactH
    hinactive herror hrestore hnear hr hWeyl hθL hθu0 hθ hSu hκ
  exact i11_survivorSceneAVis2_of_full p Dr Er h S0 k r q Sel f U Fof x y c R θ b c1 κ C' δ' S hC' hsc
    hfin0 hSu hnear'

open Classical in
/-- **The survivor side's label-level data at one realization.** -/
structure S18SurvivorLabelDataVisPc (p : Parameters) (Dr Er : Rule p) {α : Type*} [DecidableEq α]
    (h : Distribution p.d) (R : ℝ) (k r : ℕ) (q : ℝ) (f : α → Space p.d → ℝ)
    (Sel : Distribution p.d → C(unitInterval, Space p.d))
    (x y : cappedConstraint (0 : Space p.d) R) (Fof : Finset α → C(Space p.d, ℝ)) (c : ℝ → ℝ)
    (θ : ℝ) (U : α → Set (Space p.d)) (b c1 κ C' δ' : ℝ) where
S0 : Finset α
ξ : ℝ
hξ : 0 ≤ ξ
lam0 : ℝ
hlam0 : 0 < lam0
hM0 : (Dr (s18Pin h)).toExtMetric = (Dr h).toExtMetric.scale lam0 hlam0
hfin0 : (Dr h).toExtMetric.internal (cappedConstraint (0 : Space p.d) R) (x, y) < ⊤
hk : 1 ≤ k
hNk : 2 * k ≤ S0.card
z : α → Space p.d
rad : α → ℝ
m : α → ℝ
hrad : ∀ i ∈ S0, 0 < rad i
gm : ℝ
wm : ℝ
hgm : 2 ≤ gm
hgw : gm ≤ wm
hsuppf : ∀ i ∈ S0, tsupport (f i) ⊆ {x | cubicalRadius (x - z i) < gm * rad i}
hcolor : ∀ i ∈ S0, ∀ j ∈ S0, i ≠ j → wm * (rad i + rad j) < cubicalRadius (z i - z j)
hxfar : ∀ i ∈ S0, gm * rad i < cubicalRadius ((x : Space p.d) - z i)
hyfar : ∀ i ∈ S0, max (gm * rad i) (3 * rad i) < cubicalRadius ((y : Space p.d) - z i)
hlo : ∀ i ∈ S0, R / 4 + wm * rad i ≤ cubicalRadius (z i - 0)
hhi : ∀ i ∈ S0, cubicalRadius (z i - 0) + wm * rad i ≤ 4 * R
τ₀ : α → ℝ
hτ₀ : ∀ i ∈ S0, τ₀ i ∈ Icc 0 (s18CommonLength Dr (cappedConstraint (0 : Space p.d) R) x y h)
hvisit : ∀ i ∈ S0, cubicalRadius ((s18CommonUnitPath Dr Sel (cappedConstraint (0 : Space p.d) R)
    x y h) (τ₀ i) - z i) < rad i / 2
hlow : ∀ i ∈ S0, MiddleShellLowerCrossing (Dr h).toExtMetric (z i) (rad i) (m i)
aI : α → ℝ
haI : ∀ i ∈ S0, 0 ≤ aI i
hinsΓ : ∀ i ∈ S0, ∀ τ ∈ Ioo 0 (s18CommonLength Dr (cappedConstraint (0 : Space p.d) R) x y h), ∀ τ' ∈ Ioo 0 (s18CommonLength Dr (cappedConstraint (0 : Space p.d) R) x y h),
    s18CommonUnitPath Dr Sel (cappedConstraint (0 : Space p.d) R) x y h τ ∈ s18CBall (z i) (gm * rad i) →
    s18CommonUnitPath Dr Sel (cappedConstraint (0 : Space p.d) R) x y h τ' ∈ s18CBall (z i) (gm * rad i) →
    (Dr h).toExtMetric.weightedDistOn (fun z' => Real.exp (-ξ * f i z'))
      (s18CBall (z i) (wm * rad i)) (s18CommonUnitPath Dr Sel (cappedConstraint (0 : Space p.d) R) x y h τ, s18CommonUnitPath Dr Sel (cappedConstraint (0 : Space p.d) R) x y h τ') < ENNReal.ofReal (aI i / 2)
a : ℝ
S : ℝ
hq : 0 < q
hS : 0 < S
ha : 0 < a
hmcharge : ∀ i ∈ S0, aI i ≤ m i
hmLB : ∀ i ∈ S0, a * q * S ≤ m i
Hsep : ℝ
Λ : ℝ
radM : ℝ
hradM : ∀ i ∈ S0, rad i ≤ radM
hspanF : ∀ i ∈ S0, ∃ t₁ t₂ : ℝ, t₁ ≤ t₂ ∧ t₂ - t₁ ≤ Λ ∧ ∀ τ ∈ Icc 0 (s18CommonLength Dr
    (cappedConstraint (0 : Space p.d) R) x y h), cubicalRadius ((s18CommonUnitPath Dr Sel
    (cappedConstraint (0 : Space p.d) R) x y h) τ - z i) ≤ Hsep + gm * radM → τ ∈ Icc t₁ t₂
hN : 2 * ⌊Λ / (a * q * S)⌋₊ * (k * (k - 1)) + 1 ≤ S0.card
hFof : ∀ Z z, Fof Z z = ∑ i ∈ Z, f i z
hlenD : (Dr h).toExtMetric.IsLength
hw : ∀ Z, Continuous (discountWeight f ξ Z ∘ (Dr h).toExtMetric.val)
mw : Finset α → ℝ
hmw : ∀ Z, 0 < mw Z
hwm : ∀ Z z, mw Z ≤ discountWeight f ξ Z z
lam : Finset α → ℝ
hlam : ∀ Z, 0 < lam Z
hM : ∀ Z, S18AllowedSubset S0 (s18Forbidden S0 z Hsep) Z → (Dr (s18Pin (addFun h (-Fof
    Z)))).toExtMetric = ((Dr h).toExtMetric.weighted (discountWeight f ξ Z) (hw Z) (fun _ =>
    Real.exp_pos _)).scale (lam Z) (hlam Z)
hfin : ∀ Z, S18AllowedSubset S0 (s18Forbidden S0 z Hsep) Z → (Dr (s18Pin (addFun h (-Fof
    Z)))).toExtMetric.internal (cappedConstraint (0 : Space p.d) R) (x, y) < ⊤
C : ℝ
Arest : ℝ
inactive : ℝ
δ : ℝ
H : ℝ
hC : 0 < C
hH : 1 ≤ H
hArest0 : 0 ≤ Arest
hrest : Arest ≤ H
hinact0 : 0 ≤ inactive
hinactH : inactive ≤ H
hinactive : inactive < C * (a / 2) / 16
herror : δ / q ≤ C * (a / 2) / 4
hrestore : ∀ Z, S18AllowedSubset S0 (s18Forbidden S0 z Hsep) Z →
    (∀ i ∈ Z, ∃ t ∈ Icc (0 : ℝ) 1, 0 < f i (IccExtend zero_le_one (s18BasePath Sel (Fof Z) h) t)) →
    (Er h).toExtMetric.internal
    (cappedConstraint (0 : Space p.d) R) (x, y) ≤ ENNReal.ofReal C * (Dr
    h).toExtMetric.weightedDistOn (discountWeight f ξ Z) (cappedConstraint (0 : Space p.d) R)
    (x, y) + ENNReal.ofReal (2 * Arest * s18EvActCount p Dr Er Sel U (fun g => i11RawUnit p c R
    0 g) b c1 Fof h Z * q * S + 2 * inactive * ((Z.card : ℝ) - s18EvActCount p Dr Er Sel U (fun
    g => i11RawUnit p c R 0 g) b c1 Fof h Z) * q * S)
hnear : ENNReal.ofReal (C * (s18CommonLength Dr (cappedConstraint (0 : Space p.d) R) x y h) - δ
    * S) ≤ (Er h).toExtMetric.internal (cappedConstraint (0 : Space p.d) R) (x, y)
hr : (r : ℝ) ≤ min (1 / 2) (C * (a / 2) / (8 * H)) * k
hWeyl : ∀ Z, S18AllowedSubset S0 (s18Forbidden S0 z Hsep) Z → (Dr (addFun h (-Fof
    Z))).toExtMetric.internal (cappedConstraint (0 : Space p.d) R) (x, y) = (Dr
    h).toExtMetric.weightedDistOn (fun z' => Real.exp (-ξ * Fof Z z')) (cappedConstraint (0 :
    Space p.d) R) (x, y)
hθL : θ * i11RawUnit p c R 0 h ≤ s18CommonLength Dr (cappedConstraint (0 : Space p.d) R) x y h
hθu0 : 0 ≤ θ * i11RawUnit p c R 0 h
hθ : θ = a / 2 * k * q
hSu : S = i11RawUnit p c R 0 h
hκ : κ ≤ min (1 / 2) (C * (a / 2) / (8 * H))
hnear' : ENNReal.ofReal (C' * s18CommonLength Dr (cappedConstraint (0 : Space p.d) R) x y h - δ'
    * S) ≤ (Er h).toExtMetric.internal (cappedConstraint (0 : Space p.d) R) (x, y)

open Classical in
/-- **The survivor scene from the label data.** -/
theorem S18SurvivorLabelDataVisPc.scene {p : Parameters} {Dr Er : Rule p} {α : Type*} [DecidableEq α]
    {h : Distribution p.d} {R : ℝ} {k r : ℕ} {q : ℝ} {f : α → Space p.d → ℝ}
    {Sel : Distribution p.d → C(unitInterval, Space p.d)}
    {x y : cappedConstraint (0 : Space p.d) R} {Fof : Finset α → C(Space p.d, ℝ)} {c : ℝ → ℝ}
    {θ : ℝ} {U : α → Set (Space p.d)} {b c1 κ C' δ' : ℝ}
    (L : S18SurvivorLabelDataVisPc p Dr Er h R k r q f Sel x y Fof c θ U b c1 κ C' δ')
    (hxy : (x : Space p.d) ≠ y)
    (hSelRel : ∀ g, (∃ P', (g, P') ∈ S18ConstrainedGeodesicRel Dr (x : Space p.d) y
        (cappedConstraint (0 : Space p.d) R)
        (s18ConstrainedSpeed Dr (cappedConstraint (0 : Space p.d) R) x y)) →
      (g, Sel g) ∈ S18ConstrainedGeodesicRel Dr (x : Space p.d) y
        (cappedConstraint (0 : Space p.d) R)
        (s18ConstrainedSpeed Dr (cappedConstraint (0 : Space p.d) R) x y))
    (hC' : 0 ≤ C') :
    Nonempty (S18SurvivorSceneAVis (Dr h).toExtMetric (Er h).toExtMetric
      (cappedConstraint (0 : Space p.d) R) L.S0 k r q
      (fun Z => h ∈ i11FullOutputEvent2 p Dr Er Sel f U Z (Fof Z)
        (cappedConstraint (0 : Space p.d) R) x y c R θ b c1 ⌈κ * (Z.card : ℝ)⌉₊ C' δ')) :=
  i11_survivorSceneAVis2_of_labelsPc (p := p) (Dr := Dr) (Er := Er) (α := α) (h := h) (R := R) (S0 := L.S0) (k := k) (r := r) (q :=
    q) (f := f) (ξ := L.ξ) (hξ := L.hξ) (Sel := Sel) (x := x) (y := y) (hxy := hxy) (hSelRel :=
    hSelRel) (lam0 := L.lam0) (hlam0 := L.hlam0) (hM0 := L.hM0) (hfin0 := L.hfin0) (hk := L.hk)
    (hNk := L.hNk) (z := L.z) (rad := L.rad) (m := L.m) (hrad := L.hrad) (gm := L.gm) (wm :=
    L.wm) (hgm := L.hgm) (hgw := L.hgw) (hsuppf := L.hsuppf) (hcolor := L.hcolor) (hxfar :=
    L.hxfar) (hyfar := L.hyfar) (hlo := L.hlo) (hhi := L.hhi) (τ₀ := L.τ₀) (hτ₀ := L.hτ₀)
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
/-- **The record's survivor clause from label data.** -/
theorem s18_hsurvL_of_labelDataVisPc (p : Parameters) {D E : Rule p} (c : ℝ → ℝ) {C AUp : ℝ}
    (hC : 0 < C) (pt₁ pt₂ : ℝ → (Fin p.d → ℚ) → Space p.d)
    (hpt₁ : ∀ R, 0 < R → ∀ q, pt₁ R q ∈ cappedConstraint (0 : Space p.d) R)
    (hpt₂ : ∀ R, 0 < R → ∀ q, pt₂ R q ∈ cappedConstraint (0 : Space p.d) R)
    (Wm₁ Wm₂ : ℝ → Finset (Fin p.d → ℚ)) (B₀ : ℝ) {Lab : Type} [DecidableEq Lab] (nc J : ℕ)
    (θ₀ : ℝ) (grid : ℝ → ℝ → (Fin p.d → ℚ) × (Fin p.d → ℚ) → ℕ × Fin nc × Fin J × ℕ → Finset Lab)
    (f : Lab → Space p.d → ℝ) (U : Lab → Set (Space p.d))
    (F : ℝ → ℝ → (Fin p.d → ℚ) × (Fin p.d → ℚ) → ℕ × Fin nc × Fin J × ℕ → ℕ → Finset Lab →
      C(Space p.d, ℝ))
    (Gprof : Set ℤ) (r k : ℕ) (θ v₀ κ : ℝ) (θb bA : ℕ × Fin nc × Fin J × ℕ → ℝ) (c₁ : ℝ)
    (εMax₀ : ℝ) (badL : ℝ → ℝ → Set (Distribution p.d)) (Good : ℝ → ℝ → Set (Distribution p.d))
    (hxy : ∀ ε ∈ Ioo 0 εMax₀, ∀ R : ℝ, 0 < R →
      ∀ e ∈ s18RecW Wm₁ C (ε ^ (B₀ + 1)) ×ˢ s18RecW Wm₂ C (ε ^ (B₀ + 1)), pt₁ R e.1 ≠ pt₂ R e.2)
    (hlab : ∀ Sel, S18RecordSelector p D pt₁ pt₂ Sel →
      ∀ ε ∈ Ioo 0 εMax₀, ∀ R : ℝ, ∀ hR : 0 < R, S18ScaleDensityAt θ Gprof ε R →
      ∀ ω ∈ menuNearMaxEvent (i11Metric D) (i11Metric E) (fun R h => i11RawUnit p c R 0 h) C AUp
          (fun ε => s18RecW Wm₁ C (ε ^ (B₀ + 1))) (fun ε => s18RecW Wm₂ C (ε ^ (B₀ + 1))) pt₁ pt₂
          (fun ε => ε ^ (B₀ + 1)) (s18RecEta B₀ C) ε R,
        ω ∉ badL ε R → ω ∈ Good ε R →
        ∃ e ∈ s18RecW Wm₁ C (ε ^ (B₀ + 1)) ×ˢ s18RecW Wm₂ C (ε ^ (B₀ + 1)),
        ∃ b ∈ assemblyBins nc J B₀ θ₀ ε,
        ∃ L : S18SurvivorLabelDataVisPc p D E ω R k r (assemblyQ b) f (Sel R e)
            ⟨pt₁ R e.1, hpt₁ R hR e.1⟩ ⟨pt₂ R e.2, hpt₂ R hR e.2⟩
            (fun Z => F ε R e b Z.card Z) c (θb b) U (bA b) c₁ κ C (ε ^ (B₀ + 1)),
          L.S0 ⊆ grid ε R e b ∧ v₀ / (Real.log ε⁻¹) ^ 2 ≤ (L.S0.card : ℝ) * assemblyQ b) :
    ∀ Sel, S18RecordSelector p D pt₁ pt₂ Sel →
      ∀ ε ∈ Ioo 0 εMax₀, ∀ R : ℝ, 0 < R → S18ScaleDensityAt θ Gprof ε R →
      ∀ ω ∈ menuNearMaxEvent (i11Metric D) (i11Metric E) (fun R h => i11RawUnit p c R 0 h) C AUp
          (fun ε => s18RecW Wm₁ C (ε ^ (B₀ + 1))) (fun ε => s18RecW Wm₂ C (ε ^ (B₀ + 1))) pt₁ pt₂
          (fun ε => ε ^ (B₀ + 1)) (s18RecEta B₀ C) ε R,
        ω ∉ badL ε R → ω ∈ Good ε R →
        ∃ e ∈ s18RecW Wm₁ C (ε ^ (B₀ + 1)) ×ˢ s18RecW Wm₂ C (ε ^ (B₀ + 1)),
        ∃ b ∈ assemblyBins nc J B₀ θ₀ ε, ∃ S0 : Finset Lab, S0 ⊆ grid ε R e b ∧
          v₀ / (Real.log ε⁻¹) ^ 2 ≤ (S0.card : ℝ) * assemblyQ b ∧
          Nonempty (S18SurvivorSceneAVis (i11Metric D ω) (i11Metric E ω)
            (cappedConstraint (0 : Space p.d) R) S0 k r (assemblyQ b)
            (fun Z => ω ∈ s18RecordEvent p D E Sel pt₁ pt₂ f U F c θb bA c₁ κ C B₀ ε R e b
              Z.card Z)) := by
  intro Sel hSel ε hε R hR hdens ω hω hbad hgood
  obtain ⟨e, he, b, hb, L, hL0, hunit⟩ := hlab Sel hSel ε hε R hR hdens ω hω hbad hgood
  have hxR := hpt₁ R hR e.1
  have hyR := hpt₂ R hR e.2
  have hsc := L.scene (hxy ε hε R hR e he) (fun g hg => hSel R e hxR hyR g hg) hC.le
  have hOut : (fun Z : Finset Lab => ω ∈ s18RecordEvent p D E Sel pt₁ pt₂ f U F c θb bA c₁ κ C B₀
      ε R e b Z.card Z) = (fun Z => ω ∈ i11FullOutputEvent2 p D E (Sel R e) f U Z
        (F ε R e b Z.card Z) (cappedConstraint (0 : Space p.d) R) ⟨_, hxR⟩ ⟨_, hyR⟩ c R (θb b)
        (bA b) c₁ ⌈κ * (Z.card : ℝ)⌉₊ C (ε ^ (B₀ + 1))) := by
    funext Z
    unfold s18RecordEvent
    rw [dif_pos ⟨hR, hxR, hyR⟩]
  refine ⟨e, he, b, hb, L.S0, hL0, hunit, ?_⟩
  rw [hOut]
  exact hsc

end

end PositiveQMetric

#print axioms PositiveQMetric.survivorSceneAVis_of_labelsPc
#print axioms PositiveQMetric.i11_survivorSceneAVis_full_of_labelsPc
#print axioms PositiveQMetric.i11_survivorSceneAVis_full_on_commonPathPc
#print axioms PositiveQMetric.i11_survivorSceneAVis2_of_labelsPc
#print axioms PositiveQMetric.S18SurvivorLabelDataVisPc
#print axioms PositiveQMetric.s18_hsurvL_of_labelDataVisPc
#print axioms PositiveQMetric.S18SurvivorLabelDataVisPc.scene
#print axioms PositiveQMetric.s18pc_mem_Ioo_of_contact
