import PositiveQMetric.S18.AssemblyCanonicalSurvivor
import PositiveQMetric.S18.AssemblyActivityEvent
import PositiveQMetric.S18.AssemblyStrictRestore

/-!
# The canonical survivor scene with the full output event

`i11_survivorScene_full_of_labels`: as `i11_survivorScene_of_labels`, with the output event
`i11FullOutputEvent` (visit ∩ drop ∩ activity) — the event whose `hA`/`hinv` are proved
(`i11_fullOutputEvent_hA`, `i11_fullOutputEvent_hinv`) and which the ledger side consumes
(`i11_ledgerSceneSw_of_outputEvents`). The scene's activity count is the event's count
`s18EvActCount` (rational activity of the labels of `Z` at the base field `h − F_Z` along the base
path, weight 1); a certified survivor (`min(1/2, C(a/2)/(8H))·|Z| ≤ act Z`) then satisfies the
activity clause `⌈κ|Z|⌉ ≤ act Z` for `κ ≤ min(1/2, C(a/2)/(8H))`. The restoration input is stated
with this count; `hpath_of_activeImplies` converts S17's path obligation (S17's own activity notion)
to it, given that S17-activity of a label implies its event activity.
-/

set_option autoImplicit false
noncomputable section
open Set
open scoped ENNReal

namespace PositiveQMetric

open Assembly Interfaces HigherDimLQGMetric

open Classical in
/-- The event's activity count of `Z` at the field `h`: labels of `Z` with a rational active
interval at the base field `h − F_Z` along the base path (weight 1, threshold `b·u(h − F_Z)`). -/
def s18EvActCount (p : Parameters) (D E : Rule p)
    (Sel : Distribution p.d → C(unitInterval, Space p.d)) {α : Type*} (U : α → Set (Space p.d))
    (u : Distribution p.d → ℝ) (b c1 : ℝ) (Fof : Finset α → C(Space p.d, ℝ))
    (h : Distribution p.d) (Z : Finset α) : ℕ :=
  (Z.filter fun j => S17.RationalActiveInterval (D (addFun h (-Fof Z))).toExtMetric
    (E (addFun h (-Fof Z))).toExtMetric (fun _ => 1) (U j) (b * u (addFun h (-Fof Z))) c1
    (Set.IccExtend zero_le_one (s18BasePath Sel (Fof Z) h))).card

open Classical in
/-- **S17's path obligation in the event's activity form**: if S17-activity of each label
(on its code) implies its event activity, the path obligation (active, or a strict restoration
within the inactive budget; and one within the general budget) holds with the event's activity. -/
theorem hpath_of_activeImplies {X α : Type*} [MetricSpace X] (E : ExtMetric X) (f : α → X → ℝ) (Z : Finset α)
    (code : α → C(unitInterval, X)) (buffers : α → ℕ → Set X) (rI rG : ℝ≥0∞)
    (s17act evact : α → Prop) (himp : ∀ i ∈ Z, s17act i → evact i)
    (hpath : ∀ i ∈ Z, (s17act i ∨ S17.StrictRestoration E (f i) (buffers i) rI (code i)) ∧
      S17.StrictRestoration E (f i) (buffers i) rG (code i)) :
    ∀ i ∈ Z, (evact i ∨ S17.StrictRestoration E (f i) (buffers i) rI (code i)) ∧
      S17.StrictRestoration E (f i) (buffers i) rG (code i) := by
  intro i hi
  obtain ⟨h1, h2⟩ := hpath i hi
  exact ⟨h1.imp_left (himp i hi), h2⟩

open Classical in
/-- **The canonical survivor scene with the full output event** (visit ∩ drop ∩ activity):
the scene's activity count is the event's count `s18EvActCount`. -/
theorem i11_survivorScene_full_of_labels (p : Parameters) (Dr Er : Rule p) {α : Type*} [DecidableEq α]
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
    -- the activity of the full output event
    (c : ℝ → ℝ) (R θ : ℝ) (U : α → Set (Space p.d)) (b c1 κ : ℝ)
    {C Arest inactive δ H : ℝ} (hC : 0 < C) (ha : 0 < a) (hH : 1 ≤ H)
    (hArest0 : 0 ≤ Arest) (hrest : Arest ≤ H) (hinact0 : 0 ≤ inactive)
    (hinactH : inactive ≤ H) (hinactive : inactive < C * (a / 2) / 16)
    (herror : δ / q ≤ C * (a / 2) / 4)
    (hrestore : ∀ Z ⊆ S0,
      (Er h).toExtMetric.internal K (⟨P 0, hPK (left_mem_Icc.mpr hL)⟩, ⟨P L, hPK (right_mem_Icc.mpr hL)⟩) ≤
        ENNReal.ofReal C * (Dr h).toExtMetric.weightedDistOn (discountWeight f ξ Z) K (P 0, P L) +
          ENNReal.ofReal (2 * Arest * s18EvActCount p Dr Er Sel U (fun g => i11RawUnit p c R 0 g) b c1 Fof h Z * q * S +
            2 * inactive * ((Z.card : ℝ) -
              s18EvActCount p Dr Er Sel U (fun g => i11RawUnit p c R 0 g) b c1 Fof h Z) * q * S))
    (hnear : ENNReal.ofReal (C * L - δ * S) ≤
      (Er h).toExtMetric.internal K (⟨P 0, hPK (left_mem_Icc.mpr hL)⟩, ⟨P L, hPK (right_mem_Icc.mpr hL)⟩))
    (hr : (r : ℝ) ≤ min (1 / 2) (C * (a / 2) / (8 * H)) * k)
    -- the output event: Weyl identity at the base fields, the length and the unit
    (hWeyl : ∀ Z ⊆ S0, (Dr (addFun h (-Fof Z))).toExtMetric.internal K (x, y) =
      (Dr h).toExtMetric.weightedDistOn (fun z' => Real.exp (-ξ * Fof Z z')) K (x, y))
    (hLint : (Dr h).toExtMetric.internal K (x, y) = ENNReal.ofReal L)
    (hθL : θ * i11RawUnit p c R 0 h ≤ L) (hθu0 : 0 ≤ θ * i11RawUnit p c R 0 h)
    (hθ : θ = a / 2 * k * q) (hSu : S = i11RawUnit p c R 0 h)
    (hκ : κ ≤ min (1 / 2) (C * (a / 2) / (8 * H))) :
    Nonempty (S18SurvivorScene (Dr h).toExtMetric (Er h).toExtMetric K S0 k r q
      (fun Z => h ∈ i11FullOutputEvent p Dr Er Sel f U Z (Fof Z) K x y c R θ b c1
        ⌈κ * (Z.card : ℝ)⌉₊)) := by
  have hdisc : ∀ Z, discountWeight f ξ Z = fun z' => Real.exp (-ξ * Fof Z z') := by
    intro Z; funext z'; unfold discountWeight; rw [hFof Z z']
  refine survivorScene_of_labels (Dr h).toExtMetric (Er h).toExtMetric K S0 k r q _ f hξ P hL hP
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

end PositiveQMetric

#print axioms PositiveQMetric.hpath_of_activeImplies
#print axioms PositiveQMetric.i11_survivorScene_full_of_labels
