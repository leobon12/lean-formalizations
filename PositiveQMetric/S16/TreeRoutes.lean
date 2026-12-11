import PositiveQMetric.Metric.Length
import LQGMetric.Metric.LengthSpace

/-!
# Original-length routes in the rectifiable tree

SV-16.6 and SV-16.13–16, Lemma 13.17 and Proposition 13.19,
paper text lines 3577–3597 and 3654–3685. These adapters record actual
metric-continuous paths and their original lengths. Gluing adds each edge
budget once; subarcs never cost more than the full edge.
-/

set_option autoImplicit false
noncomputable section

namespace PositiveQMetric

open Set LQGMetric.MetricGeometry
open scoped ENNReal

private theorem s16_path_between_ordered_curve_points {X : Type*} (E : ExtMetric X)
    {P : ℝ → X} {a b s t : ℝ} (hP : E.IsCurve P a b)
    (has : a ≤ s) (hst : s ≤ t) (htb : t ≤ b) :
    ∃ Q : Path (E.pt (P s)) (E.pt (P t)),
      (∀ u, E.val (Q u) ∈ P '' Icc a b) ∧ pathLength Q ≤ E.len P a b := by
  have hsub : Icc s t ⊆ Icc a b := Icc_subset_Icc has htb
  obtain ⟨Q, hQlen, hQrange⟩ := exists_path_of_curve hst (hP.2.mono hsub)
  refine ⟨Q, ?_, hQlen.trans_le (curveLength_mono (E.pt ∘ P) has htb)⟩
  intro u
  obtain ⟨r, hr, hrQ⟩ := hQrange (mem_range_self u)
  exact ⟨r, hsub hr, congrArg E.val hrQ⟩

/-- Any two points of an original curve are joined in its image at cost
at most its whole original length, in either parameter orientation. -/
theorem s16_path_between_curve_points {X : Type*} (E : ExtMetric X)
    {P : ℝ → X} {a b s t : ℝ} (hP : E.IsCurve P a b)
    (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) :
    ∃ Q : Path (E.pt (P s)) (E.pt (P t)),
      (∀ u, E.val (Q u) ∈ P '' Icc a b) ∧ pathLength Q ≤ E.len P a b := by
  rcases le_total s t with hst | hts
  · exact s16_path_between_ordered_curve_points E hP hs.1 hst ht.2
  · obtain ⟨Q, hQr, hQl⟩ := s16_path_between_ordered_curve_points E hP ht.1 hts hs.2
    exact ⟨Q.symm, fun u => hQr (unitInterval.symm u), by
      simpa only [pathLength_symm] using hQl⟩

/-- Literal actual routes in a spatial carrier with a uniform original
length budget. This is geometric tree data, with no tested original path,
weight, contact-routing conclusion, or restoration statement in its fields. -/
def S16CarrierRoutes {X : Type*} (E : ExtMetric X) (K : Set X) (L : ℝ≥0∞) : Prop :=
  ∀ x ∈ K, ∀ y ∈ K, ∃ Q : Path (E.pt x) (E.pt y),
    (∀ t, E.val (Q t) ∈ K) ∧ pathLength Q ≤ L

/-- A single rectifiable edge carries all its subroutes at its own length. -/
theorem s16_curve_carrier_routes {X : Type*} (E : ExtMetric X)
    {P : ℝ → X} {a b : ℝ} (hP : E.IsCurve P a b) :
    S16CarrierRoutes E (P '' Icc a b) (E.len P a b) := by
  rintro _ ⟨s, hs, rfl⟩ _ ⟨t, ht, rfl⟩
  exact s16_path_between_curve_points E hP hs ht

/-- A one-point tree has the zero route budget. -/
theorem s16_singleton_carrier_routes {X : Type*} (E : ExtMetric X) (p : X) :
    S16CarrierRoutes E {p} 0 := by
  intro x hx y hy
  have hx' : x = p := mem_singleton_iff.mp hx
  have hy' : y = p := mem_singleton_iff.mp hy
  subst x; subst y
  exact ⟨Path.refl (E.pt p), by simp, by rw [pathLength_refl]⟩

/-- Joining two carriers at an actual common point adds their budgets
once. In particular a forest merge adds the bridge length and the two
component edge sums without counting an edge twice. -/
theorem s16_union_carrier_routes {X : Type*} (E : ExtMetric X)
    {A B : Set X} {LA LB : ℝ≥0∞} (hA : S16CarrierRoutes E A LA)
    (hB : S16CarrierRoutes E B LB) {p : X} (hpA : p ∈ A) (hpB : p ∈ B) :
    S16CarrierRoutes E (A ∪ B) (LA + LB) := by
  intro x hx y hy
  rcases hx with hx | hx <;> rcases hy with hy | hy
  · obtain ⟨Q, hQr, hQl⟩ := hA x hx y hy
    exact ⟨Q, fun t => Or.inl (hQr t), hQl.trans (le_add_right le_rfl)⟩
  · obtain ⟨P, hPr, hPl⟩ := hA x hx p hpA
    obtain ⟨Q, hQr, hQl⟩ := hB p hpB y hy
    refine ⟨P.trans Q, ?_, ?_⟩
    · intro t
      have ht : (P.trans Q) t ∈ range (P.trans Q) := mem_range_self t
      rw [Path.trans_range] at ht
      rcases ht with ⟨u, hu⟩ | ⟨u, hu⟩
      · exact Or.inl (hu ▸ hPr u)
      · exact Or.inr (hu ▸ hQr u)
    · rw [pathLength_trans]
      exact add_le_add hPl hQl
  · obtain ⟨P, hPr, hPl⟩ := hB x hx p hpB
    obtain ⟨Q, hQr, hQl⟩ := hA p hpA y hy
    refine ⟨P.trans Q, ?_, ?_⟩
    · intro t
      have ht : (P.trans Q) t ∈ range (P.trans Q) := mem_range_self t
      rw [Path.trans_range] at ht
      rcases ht with ⟨u, hu⟩ | ⟨u, hu⟩
      · exact Or.inr (hu ▸ hPr u)
      · exact Or.inl (hu ▸ hQr u)
    · rw [pathLength_trans, add_comm LA LB]
      exact add_le_add hPl hQl
  · obtain ⟨Q, hQr, hQl⟩ := hB x hx y hy
    exact ⟨Q, fun t => Or.inr (hQr t), hQl.trans (le_add_left le_rfl)⟩

end PositiveQMetric
