import PositiveQMetric.S18.AssemblyRecordSurvivor

/-!
# The ledger side's per-realization label data

`S18LedgerLabelData` is `I11LedgerInputs` with the labels' regions in the cubical model:
- contact regions `s18CBall (z i) (gm rad i)` and activity regions inside `s18CBall (z j) (wm rad j)`;
- color separation `wm (rad i + rad j) < ρ(z i − z j)` for distinct labels of the bin;
- the sites' annular position.

`S18LedgerLabelData.inputs` derives the remaining fields of `I11LedgerInputs`: closed contact regions
containing the middle shells, disjoint contact regions, activity regions inside `K` and pairwise
disjoint, and the far menu endpoint.
-/

set_option autoImplicit false
noncomputable section
open Set
open scoped ENNReal

namespace PositiveQMetric

open Assembly Interfaces HigherDimLQGMetric

/-- **The ledger side's label-level data at one realization.** -/
structure S18LedgerLabelData (p : Parameters) (D E : Rule p)
    (Sel : Distribution p.d → C(unitInterval, Space p.d)) (R : ℝ)
    (x y : cappedConstraint (0 : Space p.d) R)
    (h : Distribution p.d) {α : Type*} [DecidableEq α] (U : α → Set (Space p.d))
    (f : α → Space p.d → ℝ) (labels : Finset α) (fam : Finset (Finset α))
    (u : Distribution p.d → ℝ) (bA : ℝ) (n : ℕ) (q δ Cl c₁ Arest bl H₀ : ℝ) where
  hfin : (D h).toExtMetric.internal (cappedConstraint (0 : Space p.d) R) (x, y) < ⊤
  z : α → Space p.d
  rad : α → ℝ
  m : α → ℝ
  gm : ℝ
  wm : ℝ
  hgm : 2 ≤ gm
  hgw : gm ≤ wm
  hrad : ∀ i ∈ labels, 0 < rad i
  hcolor : ∀ i ∈ labels, ∀ j ∈ labels, i ≠ j → wm * (rad i + rad j) < cubicalRadius (z i - z j)
  hUsub : ∀ j ∈ labels, U j ⊆ s18CBall (z j) (wm * rad j)
  hlo : ∀ i ∈ labels, R / 4 + wm * rad i ≤ cubicalRadius (z i - 0)
  hhi : ∀ i ∈ labels, cubicalRadius (z i - 0) + wm * rad i ≤ 4 * R
  hposf : ∀ i ∈ labels, ∀ w, 0 < f i w → cubicalRadius (w - z i) < rad i / 2
  hyfar : ∀ i ∈ labels, 3 * rad i ≤ cubicalRadius ((y : Space p.d) - z i)
  hlow : ∀ i ∈ labels, MiddleShellLowerCrossing (D h).toExtMetric (z i) (rad i) (m i)
  charge : ℝ
  M : ℝ
  S : ℝ
  hq : 0 < q
  hS : 0 < S
  hcharge : 0 < charge
  hm : ∀ i ∈ labels, charge * q * S ≤ m i
  hM0 : 0 ≤ M
  hcap : (D h).toExtMetric.internal (cappedConstraint (0 : Space p.d) R) (x, y) ≤
    ENNReal.ofReal (M * S)
  hH₀ : M / charge ≤ H₀
  hbS : bl * q * S ≤ bA * u h
  hhyb : ∀ (activeOf : Finset α → Finset α) (sa sb : α → ℝ),
    (∀ Z ∈ fam, activeOf Z ⊆ Z ∧ n ≤ (activeOf Z).card) →
    (∀ j ∈ fam.biUnion activeOf, 0 ≤ sa j ∧ sa j ≤ sb j ∧
      sb j ≤ s18CommonLength D (cappedConstraint (0 : Space p.d) R) x y h ∧
      bA * u h < sb j - sa j ∧
      MapsTo (s18CommonUnitPath D Sel (cappedConstraint (0 : Space p.d) R) x y h)
        (Icc (sa j) (sb j)) (U j) ∧
      (E h).toExtMetric.weightedDistOn (fun _ => 1) (U j)
          (s18CommonUnitPath D Sel (cappedConstraint (0 : Space p.d) R) x y h (sa j),
            s18CommonUnitPath D Sel (cappedConstraint (0 : Space p.d) R) x y h (sb j)) <
        ENNReal.ofReal (c₁ * (sb j - sa j))) →
    (∀ j ∈ fam.biUnion activeOf, ∀ j' ∈ fam.biUnion activeOf, j ≠ j' →
      Disjoint (Icc (sa j) (sb j)) (Icc (sa j') (sb j'))) →
    S18HybridLedgerData (E h).toExtMetric (cappedConstraint (0 : Space p.d) R) fam q δ Cl c₁ Arest
      (s18CommonUnitPath D Sel (cappedConstraint (0 : Space p.d) R) x y h)
      (s18CommonLength D (cappedConstraint (0 : Space p.d) R) x y h) S activeOf sa sb U

/-- **The ledger inputs from the label data.** -/
theorem S18LedgerLabelData.inputs {p : Parameters} {D E : Rule p}
    {Sel : Distribution p.d → C(unitInterval, Space p.d)} {R : ℝ}
    {x y : cappedConstraint (0 : Space p.d) R} {h : Distribution p.d} {α : Type*} [DecidableEq α]
    {U : α → Set (Space p.d)} {f : α → Space p.d → ℝ} {labels : Finset α}
    {fam : Finset (Finset α)} {u : Distribution p.d → ℝ} {bA : ℝ} {n : ℕ}
    {q δ Cl c₁ Arest bl H₀ : ℝ}
    (L : S18LedgerLabelData p D E Sel R x y h U f labels fam u bA n q δ Cl c₁ Arest bl H₀) :
    Nonempty (I11LedgerInputs p D E Sel (cappedConstraint (0 : Space p.d) R) x y h U f labels fam u
      bA n q δ Cl c₁ Arest bl H₀) := by
  have hballs : ∀ i ∈ labels, ∀ j ∈ labels, i ≠ j →
      Disjoint (s18CBall (L.z i) (L.wm * L.rad i)) (s18CBall (L.z j) (L.wm * L.rad j)) := by
    intro i hi j hj hij
    refine s18CBall_disjoint ?_
    have := L.hcolor i hi j hj hij
    linarith
  exact ⟨{
    hfin := L.hfin
    hUK := fun j hj => (L.hUsub j hj).trans (s18CBall_subset_capped (L.hlo j hj) (L.hhi j hj))
    hUdisj := fun j hj j' hj' hjj' =>
      (hballs j hj j' hj' hjj').mono (L.hUsub j hj) (L.hUsub j' hj')
    z := L.z
    rad := L.rad
    m := L.m
    Γ := fun i => s18CBall (L.z i) (L.gm * L.rad i)
    hrad := L.hrad
    hΓ := fun i _ => isClosed_s18CBall _ _
    hshell := fun i hi => shell_subset_s18CBall _ L.hgm (L.hrad i hi).le
    hposf := L.hposf
    hfar := L.hyfar
    hlow := L.hlow
    hΓdisj := fun i hi j hj hij => by
      refine s18CBall_disjoint ?_
      have := L.hcolor i hi j hj hij
      have h1 := L.hrad i hi
      have h2 := L.hrad j hj
      have h3 := L.hgw
      nlinarith
    charge := L.charge
    M := L.M
    S := L.S
    hq := L.hq
    hS := L.hS
    hcharge := L.hcharge
    hm := L.hm
    hM0 := L.hM0
    hcap := L.hcap
    hH₀ := L.hH₀
    hbS := L.hbS
    hhyb := L.hhyb }⟩

end PositiveQMetric

#print axioms PositiveQMetric.S18LedgerLabelData.inputs
