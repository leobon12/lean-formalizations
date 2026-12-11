import PositiveQMetric.S18.AssemblySurvivorsAllowed
import PositiveQMetric.S18.AssemblyNesting

/-!
# The survivor builders for allowed-subset scenes

`survivorSceneA_of_labels`, `i11_survivorSceneA_full_of_labels`,
`i11_survivorSceneA_full_on_commonPath`, `i11_survivorSceneA2_of_full`: the survivor-scene builders
of run e (`survivorScene_of_labels` and its canonical versions) for `S18SurvivorSceneA`. The
selector, restoration, pinned-metric, finiteness and Weyl inputs are asked only for allowed subsets
(`S18AllowedSubset`), and the proofs are unchanged.
-/

set_option autoImplicit false
noncomputable section
open Set LQGMetric.MetricGeometry
open scoped ENNReal

namespace PositiveQMetric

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
theorem survivorSceneA_of_labels {d : ℕ} {α : Type*} [DecidableEq α]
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
    (hinsΓ : ∀ i ∈ S0, ∀ x ∈ Γ i, ∀ y ∈ Γ i,
      D.weightedDistOn (fun z' => Real.exp (-ξ * f i z')) (W i) (x, y) <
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
      E.internal K (⟨P 0, hPK (left_mem_Icc.mpr hL)⟩, ⟨P L, hPK (right_mem_Icc.mpr hL)⟩) ≤
        ENNReal.ofReal C * D.weightedDistOn (discountWeight f ξ Z) K (P 0, P L) +
          ENNReal.ofReal (2 * Arest * act Z * q * S +
            2 * inactive * ((Z.card : ℝ) - act Z) * q * S))
    (hnear : ENNReal.ofReal (C * L - δ * S) ≤
      E.internal K (⟨P 0, hPK (left_mem_Icc.mpr hL)⟩, ⟨P L, hPK (right_mem_Icc.mpr hL)⟩))
    (hr : (r : ℝ) ≤ min (1 / 2) (C * (a / 2) / (8 * H)) * k)
    (hout : ∀ Z, S18AllowedSubset S0 Fpair Z → S18SurvivorCert D K f ξ P L sel act C a H q S k Z → Out Z) :
    Nonempty (S18SurvivorSceneA D E K S0 k r q Out) := by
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
      (label_insertion D P (Γ i) (W i) _ (hinsΓ i hi) τ hτ τ' hτ') g hg
  · intro i hi
    exact (hmcharge i hi).trans (hcem i hi)
  · intro i hi
    exact (hmLB i hi).trans (hcem i hi)

open Assembly Interfaces HigherDimLQGMetric in
open Classical in
/-- **The canonical survivor scene with the full output event** (visit ∩ drop ∩ activity):
the scene's activity count is the event's count `s18EvActCount`. -/
theorem i11_survivorSceneA_full_of_labels (p : Parameters) (Dr Er : Rule p) {α : Type*} [DecidableEq α]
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
    (hinsΓ : ∀ i ∈ S0, ∀ x ∈ Γ i, ∀ y ∈ Γ i,
      (Dr h).toExtMetric.weightedDistOn (fun z' => Real.exp (-ξ * f i z')) (W i) (x, y) <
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
    Nonempty (S18SurvivorSceneA (Dr h).toExtMetric (Er h).toExtMetric K S0 k r q
      (fun Z => h ∈ i11FullOutputEvent p Dr Er Sel f U Z (Fof Z) K x y c R θ b c1
        ⌈κ * (Z.card : ℝ)⌉₊)) := by
  have hdisc : ∀ Z, discountWeight f ξ Z = fun z' => Real.exp (-ξ * Fof Z z') := by
    intro Z; funext z'; unfold discountWeight; rw [hFof Z z']
  refine survivorSceneA_of_labels (Dr h).toExtMetric (Er h).toExtMetric K S0 k r q _ f hξ P hL hP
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
theorem i11_survivorSceneA_full_on_commonPath (p : Parameters) (Dr Er : Rule p) {α : Type*} [DecidableEq α]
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
    (hinsΓ : ∀ i ∈ S0, ∀ x ∈ Γ i, ∀ y ∈ Γ i,
      (Dr h).toExtMetric.weightedDistOn (fun z' => Real.exp (-ξ * f i z')) (W i) (x, y) <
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
    Nonempty (S18SurvivorSceneA (Dr h).toExtMetric (Er h).toExtMetric K S0 k r q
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
  refine i11_survivorSceneA_full_of_labels p Dr Er h hKc S0 k r q f hξ P hL.le hP hPK hunit hPcont
    hk Xf Fpair hF hNk hN z rad m hrad Γ W hΓ hshell τ₀ hτ₀ hvisit
    (fun i hi => ⟨L, ⟨(hτ₀ i hi).2, le_rfl⟩, by rw [hPL]; exact hfar i hi⟩) hlow hΓdisj
    (fun i hi => by rw [hP0]; exact hend0 i hi) (fun i hi => by rw [hPL]; exact hendL i hi)
    hsupp hWK hsepW aI haI hinsΓ hq hS hmcharge hmLB Sel x y hxy hSelRel hP0 hPL Fof hFof hlenD hw
    mw hmw hwm lam hlam hM hfin c R θ U b c1 κ hC ha hH hArest0 hrest hinact0 hinactH hinactive
    herror (fun Z hZ => ?_) ?_ hr hWeyl hLint hθL hθu0 hθ hSu hκ
  · rw [e0, e1, hP0, hPL]
    exact hrestore Z hZ
  · rw [e0, e1]
    exact hnear


open Assembly Interfaces HigherDimLQGMetric in
/-- **The canonical survivor scene for the output events with the near-maximal clause**
(`A_Z = i11FullOutputEvent2`): from a scene for `i11FullOutputEvent` (e.g.
`i11_survivorScene_full_on_commonPath`) and the realization's near-maximality on the common path
(`C·D_h[K](x,y) − δ·u(h) ≤ E_h[K](x,y)`), which puts `h` in the clause for every output. -/
theorem i11_survivorSceneA2_of_full (p : Parameters) (Dr Er : Rule p) {α : Type*} [DecidableEq α]
    (h : Distribution p.d) {K : Set (Space p.d)} (S0 : Finset α) (k r : ℕ) (q : ℝ)
    (Sel : Distribution p.d → C(unitInterval, Space p.d)) (f : α → Space p.d → ℝ)
    (U : α → Set (Space p.d)) (Fof : Finset α → C(Space p.d, ℝ)) (x y : K) (c : ℝ → ℝ)
    (R θ b c1 κ C' δ' S : ℝ) (hC' : 0 ≤ C')
    (hsc : Nonempty (S18SurvivorSceneA (Dr h).toExtMetric (Er h).toExtMetric K S0 k r q
      (fun Z => h ∈ i11FullOutputEvent p Dr Er Sel f U Z (Fof Z) K x y c R θ b c1
        ⌈κ * (Z.card : ℝ)⌉₊)))
    (hfin : (Dr h).toExtMetric.internal K (x, y) < ⊤) (hSu : S = i11RawUnit p c R 0 h)
    (hnear : ENNReal.ofReal (C' * s18CommonLength Dr K x y h - δ' * S) ≤
      (Er h).toExtMetric.internal K (x, y)) :
    Nonempty (S18SurvivorSceneA (Dr h).toExtMetric (Er h).toExtMetric K S0 k r q
      (fun Z => h ∈ i11FullOutputEvent2 p Dr Er Sel f U Z (Fof Z) K x y c R θ b c1
        ⌈κ * (Z.card : ℝ)⌉₊ C' δ')) := by
  obtain ⟨sc⟩ := hsc
  have hLint : (Dr h).toExtMetric.internal K (x, y) =
      ENNReal.ofReal (s18CommonLength Dr K x y h) := by
    rw [s18CommonLength, ENNReal.ofReal_toReal hfin.ne]
  have hN : h ∈ s18NearEvent Dr Er K x y C' δ' (fun g => i11RawUnit p c R 0 g) :=
    i11_nearEvent_of_hnear p Dr Er h K x y hC' _ hSu.symm hLint hnear
  exact ⟨{ sc with hout := fun Z hZ hcert => ⟨sc.hout Z hZ hcert, hN⟩ }⟩

end PositiveQMetric

#print axioms PositiveQMetric.survivorSceneA_of_labels
#print axioms PositiveQMetric.i11_survivorSceneA_full_of_labels
#print axioms PositiveQMetric.i11_survivorSceneA_full_on_commonPath
#print axioms PositiveQMetric.i11_survivorSceneA2_of_full
