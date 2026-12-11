import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# SV-18.20: all shifted outputs live in one visited universe of size `O(1/q)`

Proposition 13.31, first half of the shifted-output count, paper text lines
4462–4470 (PDF p. 84): "Each visited label charges at least `a q S` on an
untouched confined shell along `P`. Because the bin has disjoint working
regions these charged intervals have disjoint interiors. Therefore the common
visited universe `V(h)` has `|V(h)| ≤ H₀/q`."

The common path `P` is the selected normalized geodesic of `D_h` on `[0,L]`,
`L ≤ M S` (shifted cap); each visited label `i` has a charged parameter
interval `[a_i,b_i] ⊆ [0,L]` of length `≥ a q S` (arclength parametrization),
and the open intervals are pairwise disjoint. Then
`|V| ≤ (M/a)/q`, `H₀ = M/a` (`visited_universe_card_le`). The identity of the
selected path for all shifts is the literal identity of the selector input
under simultaneous Weyl scaling (SV-18.13); it needs no proof beyond
congruence and is not restated.
-/

set_option autoImplicit false
noncomputable section
open Set MeasureTheory

namespace PositiveQMetric

/-- Pairwise disjoint open subintervals of `[0,L]` have total length `≤ L`. -/
theorem sum_length_disjoint_Ioo_le {ι : Type*} (s : Finset ι) (a b : ι → ℝ) {L : ℝ}
    (hab : ∀ i ∈ s, a i ≤ b i) (hsub : ∀ i ∈ s, 0 ≤ a i ∧ b i ≤ L)
    (hdisj : (s : Set ι).PairwiseDisjoint fun i => Ioo (a i) (b i)) (hL : 0 ≤ L) :
    ∑ i ∈ s, (b i - a i) ≤ L := by
  have hvol : volume (⋃ i ∈ s, Ioo (a i) (b i)) = ∑ i ∈ s, volume (Ioo (a i) (b i)) :=
    measure_biUnion_finset hdisj (fun i _ => measurableSet_Ioo)
  have hle : volume (⋃ i ∈ s, Ioo (a i) (b i)) ≤ volume (Icc (0 : ℝ) L) := by
    apply measure_mono
    intro x hx
    simp only [mem_iUnion] at hx
    obtain ⟨i, hi, hxi⟩ := hx
    exact ⟨(hsub i hi).1.trans hxi.1.le, hxi.2.le.trans (hsub i hi).2⟩
  rw [hvol, Real.volume_Icc, sub_zero] at hle
  simp only [Real.volume_Ioo] at hle
  rw [← ENNReal.ofReal_sum_of_nonneg (fun i hi => sub_nonneg.mpr (hab i hi))] at hle
  exact (ENNReal.ofReal_le_ofReal_iff hL).mp hle

/-- SV-18.20: the common visited universe has at most `(M/a)/q` labels. -/
theorem visited_universe_card_le {ι : Type*} (V : Finset ι) (a b : ι → ℝ)
    {L M S q charge : ℝ} (hq : 0 < q) (hS : 0 < S) (hcharge : 0 < charge)
    (hsub : ∀ i ∈ V, 0 ≤ a i ∧ b i ≤ L)
    (hlen : ∀ i ∈ V, charge * q * S ≤ b i - a i)
    (hdisj : (V : Set ι).PairwiseDisjoint fun i => Ioo (a i) (b i))
    (hL : 0 ≤ L) (hcap : L ≤ M * S) :
    (V.card : ℝ) ≤ (M / charge) / q := by
  have hab : ∀ i ∈ V, a i ≤ b i := fun i hi => by
    have := hlen i hi
    have : 0 < charge * q * S := by positivity
    linarith
  have hsum := sum_length_disjoint_Ioo_le V a b hab hsub hdisj hL
  have hlow : (V.card : ℝ) * (charge * q * S) ≤ ∑ i ∈ V, (b i - a i) := by
    rw [← nsmul_eq_mul, ← Finset.sum_const]
    exact Finset.sum_le_sum hlen
  have hpos : 0 < charge * q * S := by positivity
  rw [div_div, le_div_iff₀ (by positivity)]
  have : (V.card : ℝ) * (charge * q * S) ≤ M * S := hlow.trans (hsum.trans hcap)
  have h2 : (V.card : ℝ) * (charge * q) * S ≤ M * S := by linarith
  have h3 := le_of_mul_le_mul_right h2 hS
  linarith
end PositiveQMetric

#print axioms PositiveQMetric.sum_length_disjoint_Ioo_le
#print axioms PositiveQMetric.visited_universe_card_le
