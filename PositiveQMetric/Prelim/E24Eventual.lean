import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic

/-!
# E-24: simultaneous control at every point

The first Borel–Cantelli lemma is applied to finite spatial nets, not to an
uncountable union of point events. No independence between stages is needed.
-/

noncomputable section

open MeasureTheory Filter Classical

namespace PositiveQMetric

/-- Exponentially many net points and linearly many candidate annuli give
almost sure eventual success at every net point. The events need not be
measurable: the outer-measure first Borel–Cantelli lemma suffices. -/
theorem e24_eventually_all_net_points {Ω Z : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (net : ℕ → Finset Z)
    (n : ℕ → ℕ) (bad : ℕ → Z → Set Ω)
    {D k c B : ℝ} (hD : 0 ≤ D) (hB : 0 ≤ B)
    (hgap : k < B * c)
    (hcard : ∀ a, ((net a).card : ℝ) ≤ D * Real.exp (k * a))
    (hn : ∀ a, c * a ≤ (n a : ℝ))
    (htail : ∀ a z, z ∈ net a → P.real (bad a z) ≤ 2 * Real.exp (-B * n a)) :
    ∀ᵐ ω ∂P, ∀ᶠ a in atTop, ∀ z ∈ net a, ω ∉ bad a z := by
  let E : ℕ → Set Ω := fun a => ⋃ z ∈ net a, bad a z
  have hbound (a : ℕ) : P (E a) ≤ ENNReal.ofReal
      (2 * D * Real.exp ((k - B * c) * a)) := by
    rw [← ofReal_measureReal (μ := P) (s := E a) (measure_ne_top P _)]
    apply ENNReal.ofReal_le_ofReal
    calc
      P.real (E a) ≤ ∑ z ∈ net a, P.real (bad a z) :=
        measureReal_biUnion_finset_le _ _
      _ ≤ ∑ _z ∈ net a, 2 * Real.exp (-B * n a) :=
        Finset.sum_le_sum fun z hz => htail a z hz
      _ = ((net a).card : ℝ) * (2 * Real.exp (-B * n a)) := by simp [nsmul_eq_mul]
      _ ≤ (D * Real.exp (k * a)) * (2 * Real.exp (-B * (c * a))) := by
        apply mul_le_mul (hcard a)
        · apply mul_le_mul_of_nonneg_left _ (by norm_num)
          apply Real.exp_le_exp.2
          exact mul_le_mul_of_nonpos_left (hn a) (neg_nonpos.2 hB)
        · positivity
        · positivity
      _ = 2 * D * Real.exp ((k - B * c) * a) := by
        rw [show D * Real.exp (k * (a : ℝ)) * (2 * Real.exp (-B * (c * a))) =
          2 * D * (Real.exp (k * a) * Real.exp (-B * (c * a))) by ring,
          ← Real.exp_add]
        congr 2
        ring
  have hs : Summable (fun a : ℕ => 2 * D * Real.exp ((k - B * c) * a)) := by
    have hratio : Real.exp (k - B * c) < 1 := Real.exp_lt_one_iff.2 (by linarith)
    have hgeo := summable_geometric_of_lt_one (Real.exp_nonneg (k - B * c)) hratio
    have he : (fun a : ℕ => 2 * D * Real.exp ((k - B * c) * a)) =
        (fun a : ℕ => 2 * D * Real.exp (k - B * c) ^ a) := by
      funext a
      rw [mul_comm (k - B * c) (a : ℝ), Real.exp_nat_mul]
    rw [he]
    exact hgeo.mul_left _
  have hsum : (∑' a, P (E a)) ≠ ⊤ :=
    (lt_of_le_of_lt (ENNReal.tsum_le_tsum hbound) hs.tsum_ofReal_lt_top).ne
  filter_upwards [ae_eventually_notMem hsum] with ω hω
  filter_upwards [hω] with a ha z hz hbad
  exact ha (Set.mem_iUnion.2 ⟨z, Set.mem_iUnion.2 ⟨hz, hbad⟩⟩)

/-- Every point covered by the finite nets inherits a positive density of
successful surrounding labels. `surrounds a z i x` is a geometric relation,
not a success event recentered at x. This avoids an unjustified continuity
assumption on the labels. -/
theorem e24_eventually_every_point {Ω Z E : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (net : ℕ → Finset Z)
    (n : ℕ → ℕ) (full : ∀ a, Z → Fin (n a) → Set Ω)
    (region : Set E) (surrounds : ∀ a, Z → Fin (n a) → E → Prop)
    (hcover : ∀ a x, x ∈ region → ∃ z ∈ net a, ∀ i, surrounds a z i x)
    {D k c B : ℝ} (hD : 0 ≤ D) (hB : 0 ≤ B) (hgap : k < B * c)
    (hcard : ∀ a, ((net a).card : ℝ) ≤ D * Real.exp (k * a))
    (hn : ∀ a, c * a ≤ (n a : ℝ))
    (htail : ∀ a z, z ∈ net a →
      P.real {ω | ((Finset.univ.filter (fun i => ω ∈ full a z i)).card : ℝ) <
        (n a : ℝ) / 2} ≤ 2 * Real.exp (-B * n a)) :
    ∀ᵐ ω ∂P, ∀ᶠ a in atTop, ∀ x ∈ region,
      ∃ z ∈ net a, (∀ i, surrounds a z i x) ∧
        (n a : ℝ) / 2 ≤ ((Finset.univ.filter (fun i => ω ∈ full a z i)).card : ℝ) := by
  have ht := e24_eventually_all_net_points P net n
    (fun a z => {ω | ((Finset.univ.filter (fun i => ω ∈ full a z i)).card : ℝ) <
      (n a : ℝ) / 2}) hD hB hgap hcard hn htail
  filter_upwards [ht] with ω hω
  filter_upwards [hω] with a ha x hx
  obtain ⟨z, hz, hs⟩ := hcover a x hx
  exact ⟨z, hz, hs, not_lt.1 (ha z hz)⟩

#print axioms e24_eventually_all_net_points
#print axioms e24_eventually_every_point

end PositiveQMetric
