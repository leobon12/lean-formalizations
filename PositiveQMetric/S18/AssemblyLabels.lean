import PositiveQMetric.S18.AssemblyInsertion
import PositiveQMetric.S18.AssemblyContracts
import PositiveQMetric.S18.SiteParent
import PositiveQMetric.S18.CappedToBuffered
import PositiveQMetric.S18.AssemblyCover

/-!
# Per-label windows, designated crossings and insertion on the menu path

The geometric part of SV-18.15–.17 for one working label (site `z`, radius `r`)
on the unit-speed menu path `P`:

* the **window** of the label is the closed set of path times in its closed contact
  region `Γ ⊇ {r ≤ ρ(·-z) ≤ 2r}` (collector visits; S17's insertion applies between
  any two of its contacts);
* the label is visited (`ρ(P τ₀ - z) < r/2`, SV-18.15's cover) and the path goes far
  (`ρ ≥ 3r` later), so it has a **designated crossing** `[c,d]` of the middle shell
  inside the window (`exists_parent_and_middle`), of length `≥ m` when the middle
  shell has the lower crossing `m` (`MiddleShellLowerCrossing`, the label's lower test);
* `label_window` packages the window fields of `S18SurvivorScene` (`V`, `hVc`, `hVsub`,
  `c`, `d`, `hcd`, `hcross`, the charge bound) and the insertion bound at all window
  contacts from S17's insertion obligation on `Γ`;
* `hvanish_of_contactRegion`: a profile supported in the interior of `Γ` vanishes at
  all path times outside the window's interior when the path endpoints avoid `Γ`.
-/

set_option autoImplicit false
noncomputable section
open Set LQGMetric.MetricGeometry
open scoped ENNReal

namespace PositiveQMetric

/-- **One label's window and designated crossing.** -/
theorem label_window {d : ℕ} (D : ExtMetric (Space d)) (P : ℝ → Space d) {L : ℝ}
    (hcont : ContinuousOn P (Icc 0 L)) (hunit : HasUnitSpeedOn (D.pt ∘ P) (Icc 0 L))
    (z : Space d) {r m : ℝ} (hr : 0 < r) (Γ : Set (Space d)) (hΓ : IsClosed Γ)
    (hshell : {x | r ≤ cubicalRadius (x - z) ∧ cubicalRadius (x - z) ≤ 2 * r} ⊆ Γ)
    {τ₀ : ℝ} (hτ₀ : τ₀ ∈ Icc 0 L) (hvisit : cubicalRadius (P τ₀ - z) < r / 2)
    (hfar : ∃ t ∈ Icc τ₀ L, 3 * r ≤ cubicalRadius (P t - z))
    (hlow : MiddleShellLowerCrossing D z r m) :
    IsClosed {τ | τ ∈ Icc 0 L ∧ P τ ∈ Γ} ∧ ∃ c e : ℝ, c < e ∧
      Icc c e ⊆ {τ | τ ∈ Icc 0 L ∧ P τ ∈ Γ} ∧ m ≤ e - c := by
  have hf : ContinuousOn (fun t => cubicalRadius (P t - z)) (Icc τ₀ L) := by
    have hc : Continuous fun x : Space d => cubicalRadius (x - z) := by
      unfold cubicalRadius
      fun_prop
    exact hc.comp_continuousOn ((hcont.mono (Icc_subset_Icc hτ₀.1 le_rfl)))
  obtain ⟨tin, u, v, tout, htin, hu, huv, hv, htout, -, -, hfu, hfv, -, hmid⟩ :=
    exists_parent_and_middle hr hf hvisit hfar
  refine ⟨hcont.preimage_isClosed_of_isClosed isClosed_Icc hΓ, u, v, huv, ?_, ?_⟩
  · intro t ht
    refine ⟨⟨hτ₀.1.trans (htin.trans (hu.le.trans ht.1)), ht.2.trans (hv.le.trans htout)⟩, ?_⟩
    exact hshell (hmid t ht)
  · have huI : u ∈ Icc 0 L := ⟨hτ₀.1.trans (htin.trans hu.le), (huv.trans hv).le.trans htout⟩
    have hvI : v ∈ Icc 0 L := ⟨hτ₀.1.trans (htin.trans (hu.trans huv).le), hv.le.trans htout⟩
    have hD : D (P u, P v) ≤ ENNReal.ofReal (v - u) := by
      have h1 := D.le_len P huv.le
      unfold ExtMetric.len at h1
      rwa [curveLength_of_hasUnitSpeedOn_Icc hunit huI hvI huv.le] at h1
    have hm := (hlow (P u) (P v) hfu hfv).trans hD
    exact (ENNReal.ofReal_le_ofReal_iff (by linarith)).mp hm

/-- The insertion bound at all window contacts, from S17's insertion obligation on
the contact region `Γ` (strict form, for the route adapter). -/
theorem label_insertion {X : Type*} (D : ExtMetric X) (P : ℝ → X) {L : ℝ} (Γ W : Set X)
    (w : X → ℝ) {a : ℝ}
    (hinsΓ : ∀ x ∈ Γ, ∀ y ∈ Γ, D.weightedDistOn w W (x, y) < ENNReal.ofReal (a / 2)) :
    ∀ τ ∈ {τ | τ ∈ Icc 0 L ∧ P τ ∈ Γ}, ∀ τ' ∈ {τ | τ ∈ Icc 0 L ∧ P τ ∈ Γ},
      D.weightedDistOn w W (P τ, P τ') < ENNReal.ofReal (a / 2) :=
  fun _ hτ _ hτ' => hinsΓ _ hτ.2 _ hτ'.2

/-- A profile supported in the interior of the contact region vanishes at all path
times outside the interior of the window, when the path endpoints avoid the region. -/
theorem hvanish_of_contactRegion {X : Type*} [TopologicalSpace X] (f : X → ℝ) (Γ : Set X)
    (hsupp : tsupport f ⊆ interior Γ) (P : ℝ → X) {L : ℝ} (hcont : ContinuousOn P (Icc 0 L))
    (h0 : P 0 ∉ Γ) (hL : P L ∉ Γ) :
    ∀ τ ∈ Icc 0 L, τ ∉ interior {τ | τ ∈ Icc 0 L ∧ P τ ∈ Γ} → f (P τ) = 0 := by
  refine hvanish_of_tsupport f (interior Γ) hsupp P _ fun τ hτ hPτ => ?_
  have hτ0 : τ ≠ 0 := fun h => h0 (h ▸ interior_subset hPτ)
  have hτL : τ ≠ L := fun h => hL (h ▸ interior_subset hPτ)
  have hτI : τ ∈ Ioo 0 L := ⟨lt_of_le_of_ne hτ.1 (Ne.symm hτ0), lt_of_le_of_ne hτ.2 hτL⟩
  have hcat : ContinuousAt P τ := hcont.continuousAt (Icc_mem_nhds hτI.1 hτI.2)
  have hnhds : P ⁻¹' interior Γ ∩ Ioo 0 L ∈ nhds τ :=
    Filter.inter_mem (hcat.preimage_mem_nhds (isOpen_interior.mem_nhds hPτ))
      (isOpen_Ioo.mem_nhds hτI)
  refine mem_interior_iff_mem_nhds.mpr (Filter.mem_of_superset hnhds ?_)
  intro t ht
  exact ⟨Ioo_subset_Icc_self ht.2, interior_subset ht.1⟩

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
theorem survivorScene_of_labels {d : ℕ} {α : Type*} [DecidableEq α]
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
    (hsel : ∀ Z ⊆ S0, D.IsCurve (sel Z).1 (sel Z).2.1 (sel Z).2.2 ∧
      MapsTo (sel Z).1 (Icc (sel Z).2.1 (sel Z).2.2) K ∧
      (sel Z).1 (sel Z).2.1 = P 0 ∧ (sel Z).1 (sel Z).2.2 = P L ∧
      D.weightedLen (discountWeight f ξ Z) (sel Z).1 (sel Z).2.1 (sel Z).2.2 =
        D.weightedDistOn (discountWeight f ξ Z) K (P 0, P L))
    (act : Finset α → ℕ) (hact : ∀ Z, act Z ≤ Z.card)
    {C Arest inactive δ H : ℝ} (hC : 0 < C) (ha : 0 < a) (hH : 1 ≤ H)
    (hArest0 : 0 ≤ Arest) (hrest : Arest ≤ H) (hinact0 : 0 ≤ inactive)
    (hinactH : inactive ≤ H) (hinactive : inactive < C * (a / 2) / 16)
    (herror : δ / q ≤ C * (a / 2) / 4)
    (hrestore : ∀ Z ⊆ S0,
      E.internal K (⟨P 0, hPK (left_mem_Icc.mpr hL)⟩, ⟨P L, hPK (right_mem_Icc.mpr hL)⟩) ≤
        ENNReal.ofReal C * D.weightedDistOn (discountWeight f ξ Z) K (P 0, P L) +
          ENNReal.ofReal (2 * Arest * act Z * q * S +
            2 * inactive * ((Z.card : ℝ) - act Z) * q * S))
    (hnear : ENNReal.ofReal (C * L - δ * S) ≤
      E.internal K (⟨P 0, hPK (left_mem_Icc.mpr hL)⟩, ⟨P L, hPK (right_mem_Icc.mpr hL)⟩))
    (hr : (r : ℝ) ≤ min (1 / 2) (C * (a / 2) / (8 * H)) * k)
    (hout : ∀ Z ⊆ S0, S18SurvivorCert D K f ξ P L sel act C a H q S k Z → Out Z) :
    Nonempty (S18SurvivorScene D E K S0 k r q Out) := by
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

/-- **The `hsurvScene` clause from the SV-18.15 cover.** On one realization, the
working labels covering the central half of the menu path (visit intervals of length
`≤ A s_i`, units in dyadic bins, inside the candidate grids) give the heavy bin and its
labels (`heavy_bin_of_cover`); a survivor scene for those labels (e.g. from
`survivorScene_of_labels`) completes the clause of `S18SceneData.hsurvScene`. -/
theorem hsurvScene_clause_of_cover {G ι Lab β : Type*} [DecidableEq β] [DecidableEq Lab]
    (menu : Finset G) {e : G} (he : e ∈ menu) (lab : ι → Lab) (hlab : Function.Injective lab)
    (α βi s : ι → ℝ) (key : ι → β) (Bins : Finset β) (qOf : β → ℝ) (grid : β → Finset Lab)
    {L A S ℓ₀ K v : ℝ} (hA : 0 < A) (hS : 0 < S) (hℓ₀ : 0 < ℓ₀) (hK : 0 < K)
    (hL : ℓ₀ * S ≤ L)
    (hcover : ∀ t ∈ Icc (L / 4) (3 * L / 4), ∃ i, α i < t ∧ t < βi i ∧ βi i - α i ≤ A * s i)
    (hkey : ∀ i, key i ∈ Bins) (hcard : (Bins.card : ℝ) ≤ K)
    (hdyadic : ∀ i, qOf (key i) * S ≤ s i ∧ s i ≤ 2 * qOf (key i) * S)
    (hgrid : ∀ i, lab i ∈ grid (key i)) (hv : v ≤ ℓ₀ / (12 * A * K))
    (Scene : β → Finset Lab → Prop)
    (hscene : ∀ b ∈ Bins, ∀ Λ : Finset ι, (∀ i ∈ Λ, key i = b) →
      (∀ i ∈ Λ, ∀ j ∈ Λ, i ≠ j → Disjoint (Icc (α i) (βi i)) (Icc (α j) (βi j))) →
      (∀ i ∈ Λ, qOf b * S ≤ s i ∧ s i ≤ 2 * qOf b * S) →
      Scene b (Λ.map ⟨lab, hlab⟩)) :
    ∃ e' ∈ menu, ∃ b ∈ Bins, ∃ S0 : Finset Lab, S0 ⊆ grid b ∧ v ≤ (S0.card : ℝ) * qOf b ∧
      Scene b S0 := by
  obtain ⟨b, hb, S0, hS0, hv0, Λ, rfl, hkeyb, hdisj, hunit⟩ := heavy_bin_of_cover lab hlab α βi s
    key Bins qOf grid hA hS hℓ₀ hK hL hcover hkey hcard hdyadic hgrid hv
  exact ⟨e, he, b, hb, _, hS0, hv0, hscene b hb Λ hkeyb hdisj hunit⟩

end PositiveQMetric

#print axioms PositiveQMetric.label_window
#print axioms PositiveQMetric.label_insertion
#print axioms PositiveQMetric.hvanish_of_contactRegion
#print axioms PositiveQMetric.survivorScene_of_labels
#print axioms PositiveQMetric.hsurvScene_clause_of_cover
