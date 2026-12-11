import PositiveQMetric.S13.Confinement

/-!
# Bounded metric balls from sparse barriers

Blueprint SV-13.9, paper Lemma 13.1, text lines 2805–2807. Near-minimizers
come from the literal global internal-distance identity. They are made ambient
continuous by SV-13.8 before applying the intermediate value theorem.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology Function
open scoped ENNReal
open LQGMetric.MetricGeometry

namespace PositiveQMetric.S13

/-- A finite strict upper bound on a length distance is realized by a metric curve. -/
theorem exists_curve_len_lt {X : Type*} (D : ExtMetric X) (hL : D.IsLength)
    {x y : X} {B : ℝ≥0∞} (hxy : D (x, y) < B) :
    ∃ P : ℝ → X, D.IsCurve P 0 1 ∧ P 0 = x ∧ P 1 = y ∧ D.len P 0 1 < B := by
  have hi : internalEDist univ (D.pt x) (D.pt y) < B := by rw [hL]; exact hxy
  obtain ⟨γ, hγ⟩ := iInf_lt_iff.mp hi
  exact ⟨D.val ∘ γ.1.extend,
    ⟨zero_le_one, γ.1.continuous_extend.continuousOn⟩,
    congrArg D.val γ.1.extend_zero, congrArg D.val γ.1.extend_one, hγ⟩

/-- Every continuous radial crossing pays the ambient boundary infimum.
No internal lower semicontinuity is used. -/
theorem radialCross_le_dist {X : Type*} [MetricSpace X] (D : LSCMetric X)
    (hL : D.toExtMetric.IsLength)
    (hcont : ∀ {P : ℝ → X}, D.toExtMetric.IsCurve P 0 1 →
      D.toExtMetric.len P 0 1 < ⊤ → ContinuousOn P (Icc 0 1))
    {f : X → ℝ} (hf : Continuous f) {a b : ℝ} (hab : a ≤ b)
    {x y : X} (hx : f x ≤ a) (hy : b ≤ f y) :
    (⨅ (u : {u // f u = a}) (v : {v // f v = b}), D (u, v)) ≤ D (x, y) := by
  by_contra hn
  have hlt := lt_of_not_ge hn
  obtain ⟨P, hP, h0, h1, hlen⟩ := exists_curve_len_lt D.toExtMetric hL hlt
  have hc : ContinuousOn (f ∘ P) (Icc 0 1) :=
    hf.comp_continuousOn (hcont hP (hlen.trans_le le_top))
  obtain ⟨s, hs, hPs⟩ := intermediate_value_Icc hP.1 hc
    (show a ∈ Icc ((f ∘ P) 0) ((f ∘ P) 1) by simpa [h0, h1] using ⟨hx, hab.trans hy⟩)
  obtain ⟨t, ht, hPt⟩ := intermediate_value_Icc hP.1 hc
    (show b ∈ Icc ((f ∘ P) 0) ((f ∘ P) 1) by simpa [h0, h1] using ⟨hx.trans hab, hy⟩)
  have hcost : (⨅ (u : {u // f u = a}) (v : {v // f v = b}), D (u, v)) ≤
      D (P s, P t) :=
    iInf_le_of_le (⟨P s, hPs⟩ : {u // f u = a})
      (iInf_le (fun v : {v // f v = b} => D (P s, v)) ⟨P t, hPt⟩)
  exact not_lt_of_ge
    (hcost.trans (eVariationOn.edist_le (D.toExtMetric.pt ∘ P) hs ht)) hlen

/-- SV-13.9: every finite metric ball is ambient bounded. -/
theorem bounded_balls_of_sparseBarriers {X : Type*} [MetricSpace X] [ProperSpace X]
    (D : LSCMetric X) (hL : D.toExtMetric.IsLength) (f : X → ℝ)
    (hf : Continuous f) (hf0 : ∀ x, 0 ≤ f x)
    (hcompact : ∀ r : ℝ, IsCompact {x | f x ≤ r})
    (hbar : SparseEscapeBarriers D f) (x : X) {B : ℝ≥0∞} (hB : B < ⊤) :
    Bornology.IsBounded {y | D (x, y) ≤ B} := by
  obtain ⟨R, hR, hpos, hcross⟩ := hbar
  obtain ⟨M, hM⟩ := ENNReal.exists_nat_gt hB.ne
  obtain ⟨j, hjR, hjcost, hjM⟩ :=
    ((hR.eventually (eventually_ge_atTop (f x))).and
      (hcross.and (eventually_ge_atTop M))).exists
  refine (hcompact (2 * R j)).isBounded.subset ?_
  intro y hy
  by_contra hfar
  have hfy : 2 * R j ≤ f y := (lt_of_not_ge hfar).le
  have hcont : ∀ {P : ℝ → X}, D.toExtMetric.IsCurve P 0 1 →
      D.toExtMetric.len P 0 1 < ⊤ → ContinuousOn P (Icc 0 1) :=
    fun hP hlen => (finiteCurve_euclideanContinuous D f hf hf0 hcompact
      ⟨R, hR, hpos, hcross⟩ hP hlen).2
  have hcost := radialCross_le_dist D hL hcont hf (by linarith [(hpos j).1]) hjR hfy
  have hMj : (M : ℝ≥0∞) ≤ (j : ℝ≥0∞) := by exact_mod_cast hjM
  exact not_lt_of_ge (hcost.trans hy) ((hM.trans_le hMj).trans hjcost)

/-- SV-13.9: a set with finite metric diameter is ambient bounded, including
the empty and singleton cases. -/
theorem bounded_sets_of_bounded_balls {X : Type*} [MetricSpace X]
    (D : LSCMetric X)
    (hballs : ∀ x (B : ℝ≥0∞), B < ⊤ → Bornology.IsBounded {y | D (x, y) ≤ B})
    {A : Set X} (hA : ∃ B : ℝ≥0∞, B < ⊤ ∧ ∀ x ∈ A, ∀ y ∈ A, D (x, y) ≤ B) :
    Bornology.IsBounded A := by
  rcases A.eq_empty_or_nonempty with h | ⟨x, hx⟩
  · rw [h]; exact Bornology.isBounded_empty
  · obtain ⟨B, hB, hdiam⟩ := hA
    exact (hballs x B hB).subset (fun y hy => hdiam x hx y hy)

end PositiveQMetric.S13

#print axioms PositiveQMetric.S13.exists_curve_len_lt
#print axioms PositiveQMetric.S13.radialCross_le_dist
#print axioms PositiveQMetric.S13.bounded_balls_of_sparseBarriers
#print axioms PositiveQMetric.S13.bounded_sets_of_bounded_balls
