import PositiveQMetric.Metric.Weighted

/-!
# SV-18.17: zero-cost preliminary pruning of signed profiles

Proposition 13.31, the survivor construction after (13.27), paper text lines
4436–4446 (PDF pp. 83–84): "Select the discounted normalized minimizer. If it
avoids the positive support `{f_i>0}` of a remaining `i`, remove `i` and
recompute. Along the current path `f_i ≤ 0`, so removing `i` changes its
weight by `e^{ξ f_i} ≤ 1` and cannot increase endpoint cost. Strong induction
on cardinality terminates with `Z ⊆ I`; all remaining positive supports are
visited, and the distance bound with the original `k` remains true."

The discounted metric of `h - f_Z` is the weighted metric of `D_h` with
weight `exp(-ξ Σ_{i∈Z} f_i)` (simultaneous Weyl scaling), written with the
shared `ExtMetric.weightedDistOn` on the closed constraint `K`. The selector
`sel` is an arbitrary assignment of a minimizing curve to every subfamily
(SV-18.13 supplies a measurable one; any choice works here).
-/

set_option autoImplicit false
noncomputable section
open Set
open scoped ENNReal

namespace PositiveQMetric

/-- The discount weight `exp(-ξ f_Z)` of a finite subfamily of signed profiles. -/
def discountWeight {X α : Type*} (f : α → X → ℝ) (ξ : ℝ) (Z : Finset α) (x : X) : ℝ :=
  Real.exp (-ξ * ∑ i ∈ Z, f i x)

/-- Removing a profile that is nonpositive at `x` does not increase the
discount weight at `x`. -/
theorem discountWeight_erase_le {X α : Type*} [DecidableEq α] (f : α → X → ℝ)
    {ξ : ℝ} (hξ : 0 ≤ ξ) {Z : Finset α} {i : α} (hi : i ∈ Z) {x : X}
    (hfx : f i x ≤ 0) :
    discountWeight f ξ (Z.erase i) x ≤ discountWeight f ξ Z x := by
  unfold discountWeight
  apply Real.exp_le_exp.mpr
  rw [← Finset.add_sum_erase Z (fun j => f j x) hi]
  nlinarith

/-- One pruning step: if the selected minimizer for `Z` avoids the positive
support of `i ∈ Z`, then the discounted endpoint cost of `Z.erase i` is at
most that of `Z`. -/
theorem prune_step_le {X α : Type*} [DecidableEq α] (D : ExtMetric X) (K : Set X)
    (f : α → X → ℝ) {ξ : ℝ} (hξ : 0 ≤ ξ) (p : X × X) {Z : Finset α} {i : α}
    (hi : i ∈ Z) {P : ℝ → X} {a b : ℝ} (hP : D.IsCurve P a b)
    (hK : MapsTo P (Icc a b) K) (hstart : P a = p.1) (hend : P b = p.2)
    (hmin : D.weightedLen (discountWeight f ξ Z) P a b =
      D.weightedDistOn (discountWeight f ξ Z) K p)
    (havoid : ∀ t ∈ Icc a b, f i (P t) ≤ 0) :
    D.weightedDistOn (discountWeight f ξ (Z.erase i)) K p ≤
      D.weightedDistOn (discountWeight f ξ Z) K p := by
  have h1 := D.weightedDistOn_le_weightedLen (discountWeight f ξ (Z.erase i)) K hP hK
  rw [hstart, hend] at h1
  refine h1.trans ?_
  rw [← hmin]
  exact HigherDimLQGMetric.weightedLength_mono_weight fun s hs =>
    discountWeight_erase_le f hξ hi (havoid s hs)

/-- SV-18.17, survivor existence by strong induction: there is `Z ⊆ I` whose
discounted endpoint cost is at most that of `I` and whose selected minimizer
visits the positive support of every remaining profile. -/
theorem exists_positive_support_survivor {X α : Type*} [DecidableEq α]
    (D : ExtMetric X) (K : Set X) (f : α → X → ℝ) {ξ : ℝ} (hξ : 0 ≤ ξ)
    (p : X × X) (I : Finset α) (sel : Finset α → (ℝ → X) × ℝ × ℝ)
    (hsel : ∀ Z ⊆ I, D.IsCurve (sel Z).1 (sel Z).2.1 (sel Z).2.2 ∧
      MapsTo (sel Z).1 (Icc (sel Z).2.1 (sel Z).2.2) K ∧
      (sel Z).1 (sel Z).2.1 = p.1 ∧ (sel Z).1 (sel Z).2.2 = p.2 ∧
      D.weightedLen (discountWeight f ξ Z) (sel Z).1 (sel Z).2.1 (sel Z).2.2 =
        D.weightedDistOn (discountWeight f ξ Z) K p) :
    ∃ Z ⊆ I, D.weightedDistOn (discountWeight f ξ Z) K p ≤
        D.weightedDistOn (discountWeight f ξ I) K p ∧
      ∀ i ∈ Z, ∃ t ∈ Icc (sel Z).2.1 (sel Z).2.2, 0 < f i ((sel Z).1 t) := by
  suffices h : ∀ Z ⊆ I, ∃ Z' ⊆ Z, D.weightedDistOn (discountWeight f ξ Z') K p ≤
      D.weightedDistOn (discountWeight f ξ Z) K p ∧
      ∀ i ∈ Z', ∃ t ∈ Icc (sel Z').2.1 (sel Z').2.2, 0 < f i ((sel Z').1 t) by
    obtain ⟨Z', hZ', hcost, hvisit⟩ := h I subset_rfl
    exact ⟨Z', hZ', hcost, hvisit⟩
  intro Z
  induction Z using Finset.strongInduction with
  | H Z ih =>
    intro hZI
    by_cases hall : ∀ i ∈ Z, ∃ t ∈ Icc (sel Z).2.1 (sel Z).2.2, 0 < f i ((sel Z).1 t)
    · exact ⟨Z, subset_rfl, le_rfl, hall⟩
    push Not at hall
    obtain ⟨i, hi, havoid⟩ := hall
    obtain ⟨hcurve, hK, hstart, hend, hmin⟩ := hsel Z hZI
    have hstep := prune_step_le D K f hξ p hi hcurve hK hstart hend hmin havoid
    obtain ⟨Z', hZ', hcost, hvisit⟩ := ih (Z.erase i) (Finset.erase_ssubset hi)
      ((Finset.erase_subset i Z).trans hZI)
    exact ⟨Z', hZ'.trans (Finset.erase_subset i Z), hcost.trans hstep, hvisit⟩

/-- SV-18.17, the chronological insertion ledger (13.27) in real numbers: the
retained original pieces cost at most `L - deleted` (all signed profiles
vanish there), the deleted collector visits contain the disjoint designated
crossings (`charges ≤ deleted`), each inserted route costs less than half its
own charge and swallowed labels cost nothing (`inserted ≤ charges/2`), and
the `k` crossings each charge at least `a q S`. Then the discounted endpoint
cost drops by `g k q S`, `g = a/2`. -/
theorem signed_insertion_ledger {Dcost L deleted inserted charges a q S : ℝ} {k : ℕ}
    (hcost : Dcost ≤ (L - deleted) + inserted) (hdel : charges ≤ deleted)
    (hins : inserted ≤ charges / 2) (hcharges : (k : ℝ) * (a * q * S) ≤ charges) :
    Dcost ≤ L - (a / 2) * k * q * S := by
  nlinarith

end PositiveQMetric

#print axioms PositiveQMetric.discountWeight_erase_le
#print axioms PositiveQMetric.prune_step_le
#print axioms PositiveQMetric.exists_positive_support_survivor
#print axioms PositiveQMetric.signed_insertion_ledger
