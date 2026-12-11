import PositiveQMetric.S18.AssemblyLedgerBuild
import PositiveQMetric.S18.OptimalConstants

/-!
# The `hgeomScene` field for canonical pairs and the full output events

`i11_ledgerScene_ae`: for canonical (`PreStrong`) rules under the pinned law and the output
events `A_Z = i11FullOutputEvent` (visit ∩ drop ∩ activity, `n = ⌈κm⌉`), almost surely the family
of `m`-subsets of the labels whose shifted fields lie in their output events carries a faithful
ledger scene `S18LedgerSceneSw` — the statement of `S18SceneDataSw.hgeomScene` at one index
`(ε, R, e, b, m)`. Discharged almost surely: the pinned field's metric scaling
(`i11_pin_metric_ae`) and the comparison `E ≤ C·D` (the upper constant). The remaining
per-realization inputs are bundled in `I11LedgerInputs`: the labels' geometry along the common
path (sites, radii, closed contact regions containing the middle shells, positive supports within
half a radius, menu endpoint far away, middle-shell lower crossings, disjointness), the activity
regions, finiteness of the constrained distance, the span cap `D_h[K](x,y) ≤ M S`, and the
per-output restoration and hybrid data (`S18HybridLedgerData`) on the common path.
-/

set_option autoImplicit false
noncomputable section
open Set MeasureTheory
open scoped ENNReal

namespace PositiveQMetric

open Assembly Interfaces HigherDimLQGMetric

/-- The per-realization inputs of the canonical ledger scene at the field `h`, for the labels
`labels` and the output family `fam`. -/
structure I11LedgerInputs (p : Parameters) (D E : Rule p)
    (Sel : Distribution p.d → C(unitInterval, Space p.d)) (K : Set (Space p.d)) (x y : K)
    (h : Distribution p.d) {α : Type*} [DecidableEq α] (U : α → Set (Space p.d))
    (f : α → Space p.d → ℝ) (labels : Finset α) (fam : Finset (Finset α))
    (u : Distribution p.d → ℝ) (bA : ℝ) (n : ℕ) (q δ Cl c₁ Arest bl H₀ : ℝ) where
  hfin : (D h).toExtMetric.internal K (x, y) < ⊤
  hUK : ∀ j ∈ labels, U j ⊆ K
  hUdisj : ∀ j ∈ labels, ∀ j' ∈ labels, j ≠ j' → Disjoint (U j) (U j')
  z : α → Space p.d
  rad : α → ℝ
  m : α → ℝ
  Γ : α → Set (Space p.d)
  hrad : ∀ i ∈ labels, 0 < rad i
  hΓ : ∀ i ∈ labels, IsClosed (Γ i)
  hshell : ∀ i ∈ labels, {w | rad i ≤ cubicalRadius (w - z i) ∧
    cubicalRadius (w - z i) ≤ 2 * rad i} ⊆ Γ i
  hposf : ∀ i ∈ labels, ∀ w, 0 < f i w → cubicalRadius (w - z i) < rad i / 2
  hfar : ∀ i ∈ labels, 3 * rad i ≤ cubicalRadius ((y : Space p.d) - z i)
  hlow : ∀ i ∈ labels, MiddleShellLowerCrossing (D h).toExtMetric (z i) (rad i) (m i)
  hΓdisj : ∀ i ∈ labels, ∀ j ∈ labels, i ≠ j → Disjoint (Γ i) (Γ j)
  charge : ℝ
  M : ℝ
  S : ℝ
  hq : 0 < q
  hS : 0 < S
  hcharge : 0 < charge
  hm : ∀ i ∈ labels, charge * q * S ≤ m i
  hM0 : 0 ≤ M
  hcap : (D h).toExtMetric.internal K (x, y) ≤ ENNReal.ofReal (M * S)
  hH₀ : M / charge ≤ H₀
  hbS : bl * q * S ≤ bA * u h
  hhyb : ∀ (activeOf : Finset α → Finset α) (sa sb : α → ℝ),
    (∀ Z ∈ fam, activeOf Z ⊆ Z ∧ n ≤ (activeOf Z).card) →
    (∀ j ∈ fam.biUnion activeOf, 0 ≤ sa j ∧ sa j ≤ sb j ∧ sb j ≤ s18CommonLength D K x y h ∧
      bA * u h < sb j - sa j ∧ MapsTo (s18CommonUnitPath D Sel K x y h) (Icc (sa j) (sb j)) (U j) ∧
      (E h).toExtMetric.weightedDistOn (fun _ => 1) (U j)
          (s18CommonUnitPath D Sel K x y h (sa j), s18CommonUnitPath D Sel K x y h (sb j)) <
        ENNReal.ofReal (c₁ * (sb j - sa j))) →
    (∀ j ∈ fam.biUnion activeOf, ∀ j' ∈ fam.biUnion activeOf, j ≠ j' →
      Disjoint (Icc (sa j) (sb j)) (Icc (sa j') (sb j'))) →
    S18HybridLedgerData (E h).toExtMetric K fam q δ Cl c₁ Arest (s18CommonUnitPath D Sel K x y h)
      (s18CommonLength D K x y h) S activeOf sa sb U

open Classical in
/-- **The `hgeomScene` field for canonical pairs and the full output events**, at one index. -/
theorem i11_ledgerScene_ae (p : Parameters) {D E : Rule p} (hDpre : PreStrong p D)
    {Cl : ℝ} (hup : UpperConst (i11Law p) (i11Metric D) (i11Metric E) Cl) (hCl : 0 < Cl)
    {c₁ : ℝ} (hc₁ : 0 ≤ c₁) (hCc : c₁ < Cl) {Arest : ℝ} (hArest : 0 ≤ Arest)
    (Sel : Distribution p.d → C(unitInterval, Space p.d)) {K : Set (Space p.d)}
    (hK : IsCompact K) (x y : K) (hxy : (x : Space p.d) ≠ y)
    (hSelRel : ∀ g, (∃ P, (g, P) ∈ S18ConstrainedGeodesicRel D (x : Space p.d) y K
        (s18ConstrainedSpeed D K x y)) →
      (g, Sel g) ∈ S18ConstrainedGeodesicRel D (x : Space p.d) y K (s18ConstrainedSpeed D K x y))
    {α : Type*} [DecidableEq α] (U : α → Set (Space p.d)) (f : α → Space p.d → ℝ)
    (labels : Finset α) (Fof : Finset α → C(Space p.d, ℝ)) (c : ℝ → ℝ) (R θ bA : ℝ)
    {q δ bl H₀ κ : ℝ} {k m : ℕ} (hmk : m ≤ k)
    (hin : ∀ᵐ h ∂i11Law p, Nonempty (I11LedgerInputs p D E Sel K x y h U f labels
      ((labels.powersetCard m).filter fun Z =>
        addFun (id h) (Fof Z) ∈ i11FullOutputEvent p D E Sel f U Z (Fof Z) K x y c R θ bA c₁
          ⌈κ * (m : ℝ)⌉₊)
      (fun g => i11RawUnit p c R 0 g) bA ⌈κ * (m : ℝ)⌉₊ q δ Cl c₁ Arest bl H₀)) :
    ∀ᵐ h ∂i11Law p, Nonempty (S18LedgerSceneSw (i11Metric D h) (i11Metric E h) K
      ((labels.powersetCard m).filter fun Z =>
        addFun (id h) (Fof Z) ∈ i11FullOutputEvent p D E Sel f U Z (Fof Z) K x y c R θ bA c₁
          ⌈κ * (m : ℝ)⌉₊)
      q δ k m κ Cl c₁ bl Arest H₀) := by
  filter_upwards [hin, i11_pin_metric_ae p hDpre, hup.2] with h hI hpin hcomp
  obtain ⟨I⟩ := hI
  set fam := (labels.powersetCard m).filter fun Z =>
    addFun (id h) (Fof Z) ∈ i11FullOutputEvent p D E Sel f U Z (Fof Z) K x y c R θ bA c₁
      ⌈κ * (m : ℝ)⌉₊ with hfam
  have hsub : ∀ (inst : DecidableEq α) (i : α), i ∈ @Finset.biUnion (Finset α) α inst fam id →
      i ∈ labels := by
    intro inst i hi
    obtain ⟨Z, hZ, hiZ⟩ := Finset.mem_biUnion.mp hi
    have hZl := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hZ).1).1
    exact hZl hiZ
  have hmem : ∀ Z ∈ fam, addFun h (Fof Z) ∈ i11FullOutputEvent p D E Sel f U Z (Fof Z) K x y c
      R θ bA c₁ ⌈κ * (m : ℝ)⌉₊ := fun Z hZ => (Finset.mem_filter.mp hZ).2
  exact i11_ledgerSceneSw_of_outputEvents p D E Sel hK x y hxy hSelRel h (Real.exp_pos _) hpin
    I.hfin U f Fof (fun g => i11RawUnit p c R 0 g) bA ⌈κ * (m : ℝ)⌉₊ fam
    (fun j hj => I.hUK j (hsub _ j hj))
    (fun j hj j' hj' hjj' => I.hUdisj j (hsub _ j hj) j' (hsub _ j' hj') hjj')
    (fun Z hZ => (hmem Z hZ).2) (fun Z hZ => (hmem Z hZ).1.1)
    I.z I.rad I.m I.Γ (fun i hi => I.hrad i (hsub _ i hi)) (fun i hi => I.hΓ i (hsub _ i hi))
    (fun i hi => I.hshell i (hsub _ i hi)) (fun i hi => I.hposf i (hsub _ i hi))
    (fun i hi => I.hfar i (hsub _ i hi)) (fun i hi => I.hlow i (hsub _ i hi))
    (fun i hi j hj hij => I.hΓdisj i (hsub _ i hi) j (hsub _ j hj) hij)
    I.hq I.hS hCl hc₁ hCc hArest I.hcharge (fun i hi => I.hm i (hsub _ i hi)) I.hM0 I.hcap I.hH₀
    hcomp
    (fun Z hZ => (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hZ).1).2.le.trans hmk)
    le_rfl I.hbS I.hhyb

end PositiveQMetric

#print axioms PositiveQMetric.i11_ledgerScene_ae
