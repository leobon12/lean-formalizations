import PositiveQMetric.S18.AssemblyLabels
import PositiveQMetric.S18.AssemblyOutputEventsI11

/-!
# The survivor scene of canonical pairs with the base-path selector and output events

`i11_survivorScene_of_labels`: for canonical rules at the field `h`, an `S18SurvivorScene`
whose selector is the **base path** `Sel(pin(h − F_Z))` of the A.8 selector
(`s18_exists_constrained_selector`) and whose output event is the measurable
`i11OutputEvent` (visit ∩ drop, `hA`/`hinv` proved in AssemblyOutputEventsI11). The
selector clause comes from `i11_hsel_of_basePath` (with the a.s. metric identity
`i11_pinnedBase_metric_ae`), the output clause from `i11_hout_of_basePath`, the windows,
crossings, insertion, vanishing and separation from `survivorScene_of_labels`.
-/

set_option autoImplicit false
noncomputable section
open Set
open scoped ENNReal

namespace PositiveQMetric

open Assembly Interfaces HigherDimLQGMetric

open Classical in
/-- **The canonical survivor scene.** -/
theorem i11_survivorScene_of_labels (p : Parameters) (Dr Er : Rule p) {α : Type*} [DecidableEq α]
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
    (hM : ∀ Z ⊆ S0, (Dr (s18Pin (addFun h (-Fof Z)))).toExtMetric =
      ((Dr h).toExtMetric.weighted (discountWeight f ξ Z) (hw Z)
        (fun _ => Real.exp_pos _)).scale (lam Z) (hlam Z))
    (hfin : ∀ Z ⊆ S0, (Dr (s18Pin (addFun h (-Fof Z)))).toExtMetric.internal K (x, y) < ⊤)
    (act : Finset α → ℕ) (hact : ∀ Z, act Z ≤ Z.card)
    {C Arest inactive δ H : ℝ} (hC : 0 < C) (ha : 0 < a) (hH : 1 ≤ H)
    (hArest0 : 0 ≤ Arest) (hrest : Arest ≤ H) (hinact0 : 0 ≤ inactive)
    (hinactH : inactive ≤ H) (hinactive : inactive < C * (a / 2) / 16)
    (herror : δ / q ≤ C * (a / 2) / 4)
    (hrestore : ∀ Z ⊆ S0,
      (Er h).toExtMetric.internal K (⟨P 0, hPK (left_mem_Icc.mpr hL)⟩, ⟨P L, hPK (right_mem_Icc.mpr hL)⟩) ≤
        ENNReal.ofReal C * (Dr h).toExtMetric.weightedDistOn (discountWeight f ξ Z) K (P 0, P L) +
          ENNReal.ofReal (2 * Arest * act Z * q * S +
            2 * inactive * ((Z.card : ℝ) - act Z) * q * S))
    (hnear : ENNReal.ofReal (C * L - δ * S) ≤
      (Er h).toExtMetric.internal K (⟨P 0, hPK (left_mem_Icc.mpr hL)⟩, ⟨P L, hPK (right_mem_Icc.mpr hL)⟩))
    (hr : (r : ℝ) ≤ min (1 / 2) (C * (a / 2) / (8 * H)) * k)
    -- the output event: Weyl identity at the base fields, the length and the unit
    (c : ℝ → ℝ) (R θ : ℝ)
    (hWeyl : ∀ Z ⊆ S0, (Dr (addFun h (-Fof Z))).toExtMetric.internal K (x, y) =
      (Dr h).toExtMetric.weightedDistOn (fun z' => Real.exp (-ξ * Fof Z z')) K (x, y))
    (hLint : (Dr h).toExtMetric.internal K (x, y) = ENNReal.ofReal L)
    (hθL : θ * i11RawUnit p c R 0 h ≤ L) (hθu0 : 0 ≤ θ * i11RawUnit p c R 0 h)
    (hθ : θ = a / 2 * k * q) (hSu : S = i11RawUnit p c R 0 h) :
    Nonempty (S18SurvivorScene (Dr h).toExtMetric (Er h).toExtMetric K S0 k r q
      (fun Z => h ∈ i11OutputEvent p Dr Sel f Z (Fof Z) K x y c R θ)) := by
  have hdisc : ∀ Z, discountWeight f ξ Z = fun z' => Real.exp (-ξ * Fof Z z') := by
    intro Z; funext z'; unfold discountWeight; rw [hFof Z z']
  refine survivorScene_of_labels (Dr h).toExtMetric (Er h).toExtMetric K S0 k r q _ f hξ P hL hP
    hPK hunit hcont hk Xf Fpair hF hNk hN z rad m hrad Γ W hΓ hshell τ₀ hτ₀ hvisit hfar hlow
    hΓdisj hend0 hendL hsupp hWK hsepW aI haI hinsΓ hq hS hmcharge hmLB
    (fun Z => (⇑(ContinuousMap.IccExtendCM (s18BasePath Sel (Fof Z) h)), 0, 1))
    (fun Z hZ => i11_hsel_of_basePath p Dr Sel hKc x y hxy hSelRel f Z (Fof Z) h hlenD (hw Z)
      (fun _ => Real.exp_pos _) (hmw Z) (hwm Z) (hlam Z) (hM Z hZ) (hfin Z hZ) P hP0 hPL)
    act hact hC ha hH hArest0 hrest hinact0 hinactH hinactive herror hrestore hnear hr ?_
  intro Z hZ hcert
  obtain ⟨hc1, hc2, hc3, hc4⟩ := hcert
  exact i11_hout_of_basePath p Dr Sel f Z (Fof Z) (hFof Z) K x y c h P hP0 hPL (hWeyl Z hZ)
    hLint hθL hθu0 act hθ hSu ⟨hc1, hc2, hc3, hc4⟩

end PositiveQMetric

#print axioms PositiveQMetric.i11_survivorScene_of_labels
