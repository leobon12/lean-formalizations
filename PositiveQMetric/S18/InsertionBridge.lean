import PositiveQMetric.S18.Chronological
import PositiveQMetric.S16.Insertion

/-!
# SV-18.17 ← SV-16.13: the insertion bound from S16's certified routes

The insertion hypothesis `hins` of `signed_insertion_drop` (SV-18.17) asks for
`D[K]_w(P τ, P τ') ≤ ins i` between any two contacts of collector `i`.
Proposition 13.19's insertion guarantee is already formalized in S16
(`s16_insertion_for_contact_menu`, blueprint SV-16.13): between any two
contacts `x,y` of a collector there is a `D`-path `Q` inside the collector
`U` with weighted length `< a/2`. `weightedDistOn_le_of_path` converts such a
path into the constrained weighted distance bound used here, for every closed
constraint `K ⊇ U`; `insertion_bound_of_s16` packages the conversion in the
exact shape of `hins`.
-/

set_option autoImplicit false
noncomputable section
open Set
open scoped ENNReal

namespace PositiveQMetric

/-- A `D`-path in `U ⊆ K` bounds the constrained weighted distance by its
weighted length. -/
theorem weightedDistOn_le_of_path {X : Type*} (D : ExtMetric X) (w : X → ℝ) {U K : Set X}
    (hUK : U ⊆ K) {x y : X} (Q : Path (D.pt x) (D.pt y)) (hQ : ∀ t, D.val (Q t) ∈ U) :
    D.weightedDistOn w K (x, y) ≤ D.weightedLen w (D.val ∘ Q.extend) 0 1 := by
  have hcurve : D.IsCurve (D.val ∘ Q.extend) 0 1 :=
    ⟨zero_le_one, Q.continuous_extend.continuousOn⟩
  have hmaps : MapsTo (D.val ∘ Q.extend) (Icc 0 1) K := fun t _ => by
    simp only [Function.comp_apply, Path.extend]
    exact hUK (hQ _)
  have h := D.weightedDistOn_le_weightedLen w K hcurve hmaps
  simpa only [Function.comp_apply, Path.extend_zero, Path.extend_one, ExtMetric.val_pt]
    using h

/-- SV-18.17's `hins` from S16-type certified routes: if between any two
contacts of collector `i` (the points `P τ`, `τ ∈ V i`) there is a `D`-path in
the collector region `U i ⊆ K` with weighted length `< a_i/2`, then `hins`
holds with `ins i = a_i/2`. -/
theorem insertion_bound_of_s16 {X α : Type*} (D : ExtMetric X) (w : X → ℝ) (K : Set X)
    (P : ℝ → X) (I : Finset α) (V : α → Set ℝ) (U : α → Set X) (hUK : ∀ i ∈ I, U i ⊆ K)
    (a : α → ℝ)
    (hroute : ∀ i ∈ I, ∀ τ ∈ V i, ∀ τ' ∈ V i, ∃ Q : Path (D.pt (P τ)) (D.pt (P τ')),
      (∀ t, D.val (Q t) ∈ U i) ∧
        D.weightedLen w (D.val ∘ Q.extend) 0 1 < ENNReal.ofReal (a i / 2)) :
    ∀ i ∈ I, ∀ τ ∈ V i, ∀ τ' ∈ V i, τ ≤ τ' →
      D.weightedDistOn w K (P τ, P τ') ≤ ENNReal.ofReal (a i / 2) := by
  intro i hi τ hτ τ' hτ' _
  obtain ⟨Q, hQU, hQlen⟩ := hroute i hi τ hτ τ' hτ'
  exact (weightedDistOn_le_of_path D w (hUK i hi) Q hQU).trans hQlen.le

end PositiveQMetric

#print axioms PositiveQMetric.weightedDistOn_le_of_path
#print axioms PositiveQMetric.insertion_bound_of_s16
