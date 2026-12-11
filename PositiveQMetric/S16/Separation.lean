import PositiveQMetric.Metric.LowerSemicontinuous

/-!
# Compact wall lower tests and endpoint neighborhoods

The lower-semicontinuity ingredients of SV-16.8, Proposition 13.19,
paper p. 68, text lines 3626–3640. Distances may be infinite: the wall
lower bound is nevertheless a finite positive real number. These lemmas
do not construct the walls or the protected tree.
-/

set_option autoImplicit false

namespace PositiveQMetric

open Set
open scoped ENNReal

/-- Disjoint compact sets have a finite positive strict lower distance test
for a separating ambient-lower-semicontinuous extended metric (SV-16.8).
Empty levels are permitted, with a vacuous lower test. -/
theorem s16_compact_disjoint_lower_test {X : Type*} [TopologicalSpace X]
    (D : LSCMetric X) {K L : Set X} (hK : IsCompact K) (hL : IsCompact L)
    (hKL : Disjoint K L) :
    ∃ a : ℝ, 0 < a ∧ ∀ x ∈ K, ∀ y ∈ L, ENNReal.ofReal a < D (x, y) := by
  by_cases hne : (K ×ˢ L).Nonempty
  · obtain ⟨p, hp, hmin⟩ :=
      (D.lowerSemicontinuous.lowerSemicontinuousOn _).exists_isMinOn hne (hK.prod hL)
    have hneq : p.1 ≠ p.2 := by
      intro h
      exact Set.disjoint_left.mp hKL hp.1 (h ▸ hp.2)
    have hpos : 0 < D p := pos_iff_ne_zero.mpr fun h =>
      hneq ((D.toExtMetric.eq_zero_iff p.1 p.2).mp h)
    obtain ⟨r, hr, hrD⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hpos
    refine ⟨r, by exact_mod_cast hr, ?_⟩
    intro x hx y hy
    simpa only [ENNReal.ofReal_coe_nnreal] using hrD.trans_le (hmin ⟨hx, hy⟩)
  · refine ⟨1, zero_lt_one, ?_⟩
    intro x hx y hy
    exact (hne ⟨(x, y), hx, hy⟩).elim

/-- Strict endpoint lower bounds persist on open endpoint neighborhoods
(SV-16.8, the slack in (13.13)). No continuity or finiteness of `D` is assumed. -/
theorem s16_endpoint_lower_neighborhoods {X : Type*} [TopologicalSpace X]
    (D : LSCMetric X) {u v : X} {a : ℝ}
    (huv : ENNReal.ofReal a < D (u, v)) :
    ∃ Ou Ov : Set X, IsOpen Ou ∧ IsOpen Ov ∧ u ∈ Ou ∧ v ∈ Ov ∧
      Disjoint Ou Ov ∧ ∀ x ∈ Ou, ∀ y ∈ Ov, ENNReal.ofReal a < D (x, y) := by
  obtain ⟨Ou, Ov, hOu, hOv, hu, hv, hsub⟩ :=
    isOpen_prod_iff.mp (D.lowerSemicontinuous.isOpen_preimage (ENNReal.ofReal a))
      u v huv
  refine ⟨Ou, Ov, hOu, hOv, hu, hv, ?_, fun x hx y hy => hsub ⟨hx, hy⟩⟩
  apply Set.disjoint_left.mpr
  intro x hx hy
  have hxx := hsub (show (x, x) ∈ Ou ×ˢ Ov from ⟨hx, hy⟩)
  change ENNReal.ofReal a < D (x, x) at hxx
  rw [show D (x, x) = 0 from D.toExtMetric.self x] at hxx
  exact (not_lt_of_ge zero_le) hxx

/-- Composing all tree coordinates with the same map preserves both global
ordering implications (SV-16.8). This is why separate scalar extensions do
not suffice. -/
theorem s16_successive_coordinates_comp {X T : Type*} (π : X → T)
    (Φu Φv : T → ℝ)
    (hu : ∀ t, Φu t < 1 → Φv t = -1)
    (hv : ∀ t, -1 < Φv t → Φu t = 1) :
    (∀ x, (Φu ∘ π) x < 1 → (Φv ∘ π) x = -1) ∧
      (∀ x, -1 < (Φv ∘ π) x → (Φu ∘ π) x = 1) :=
  ⟨fun x => hu (π x), fun x => hv (π x)⟩

end PositiveQMetric
