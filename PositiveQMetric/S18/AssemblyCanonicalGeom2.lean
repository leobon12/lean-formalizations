import PositiveQMetric.S18.AssemblyCanonicalGeom
import PositiveQMetric.S18.AssemblyNearEvent

/-!
# The `hgeomScene` field for the output events with the near-maximal clause

`i11_ledgerScene2_ae`: `i11_ledgerScene_ae` for `A_Z = i11FullOutputEvent2` (visit ∩ drop ∩
activity ∩ near-maximality). The family filter is by the extended event; its members are in the
full event (used for the path, windows, activity and shortcuts), and their near-maximal clause gives
the ledger's lower bound (`i11_hlower_of_nearEvent`), available to the per-realization hybrid input.
-/

set_option autoImplicit false
noncomputable section
open Set MeasureTheory
open scoped ENNReal

namespace PositiveQMetric

open Assembly Interfaces HigherDimLQGMetric

open Classical in
/-- **The `hgeomScene` field for canonical pairs and the output events with the near-maximal
clause** (`i11FullOutputEvent2`), at one index. -/
theorem i11_ledgerScene2_ae (p : Parameters) {D E : Rule p} (hDpre : PreStrong p D)
    {Cl : ℝ} (hup : UpperConst (i11Law p) (i11Metric D) (i11Metric E) Cl) (hCl : 0 < Cl)
    {c₁ : ℝ} (hc₁ : 0 ≤ c₁) (hCc : c₁ < Cl) {Arest : ℝ} (hArest : 0 ≤ Arest)
    (Sel : Distribution p.d → C(unitInterval, Space p.d)) {K : Set (Space p.d)}
    (hK : IsCompact K) (x y : K) (hxy : (x : Space p.d) ≠ y)
    (hSelRel : ∀ g, (∃ P, (g, P) ∈ S18ConstrainedGeodesicRel D (x : Space p.d) y K
        (s18ConstrainedSpeed D K x y)) →
      (g, Sel g) ∈ S18ConstrainedGeodesicRel D (x : Space p.d) y K (s18ConstrainedSpeed D K x y))
    {α : Type*} [DecidableEq α] (U : α → Set (Space p.d)) (f : α → Space p.d → ℝ)
    (labels : Finset α) (Fof : Finset α → C(Space p.d, ℝ)) (c : ℝ → ℝ) (R θ bA C' δ' : ℝ)
    {q δ bl H₀ κ : ℝ} {k m : ℕ} (hmk : m ≤ k)
    (hin : ∀ᵐ h ∂i11Law p, Nonempty (I11LedgerInputs p D E Sel K x y h U f labels
      ((labels.powersetCard m).filter fun Z =>
        addFun (id h) (Fof Z) ∈ i11FullOutputEvent2 p D E Sel f U Z (Fof Z) K x y c R θ bA c₁
          ⌈κ * (m : ℝ)⌉₊ C' δ')
      (fun g => i11RawUnit p c R 0 g) bA ⌈κ * (m : ℝ)⌉₊ q δ Cl c₁ Arest bl H₀)) :
    ∀ᵐ h ∂i11Law p, Nonempty (S18LedgerSceneSw (i11Metric D h) (i11Metric E h) K
      ((labels.powersetCard m).filter fun Z =>
        addFun (id h) (Fof Z) ∈ i11FullOutputEvent2 p D E Sel f U Z (Fof Z) K x y c R θ bA c₁
          ⌈κ * (m : ℝ)⌉₊ C' δ')
      q δ k m κ Cl c₁ bl Arest H₀) := by
  filter_upwards [hin, i11_pin_metric_ae p hDpre, hup.2] with h hI hpin hcomp
  obtain ⟨I⟩ := hI
  set fam := (labels.powersetCard m).filter fun Z =>
    addFun (id h) (Fof Z) ∈ i11FullOutputEvent2 p D E Sel f U Z (Fof Z) K x y c R θ bA c₁
      ⌈κ * (m : ℝ)⌉₊ C' δ' with hfam
  have hsub : ∀ (inst : DecidableEq α) (i : α), i ∈ @Finset.biUnion (Finset α) α inst fam id →
      i ∈ labels := by
    intro inst i hi
    obtain ⟨Z, hZ, hiZ⟩ := Finset.mem_biUnion.mp hi
    have hZl := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hZ).1).1
    exact hZl hiZ
  have hmem : ∀ Z ∈ fam, addFun h (Fof Z) ∈ i11FullOutputEvent p D E Sel f U Z (Fof Z) K x y c
      R θ bA c₁ ⌈κ * (m : ℝ)⌉₊ := fun Z hZ => (Finset.mem_filter.mp hZ).2.1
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

#print axioms PositiveQMetric.i11_ledgerScene2_ae
