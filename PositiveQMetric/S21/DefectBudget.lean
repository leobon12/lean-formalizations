import PositiveQMetric.S17.Comparison
import PositiveQMetric.S18.Constrained
import SupercriticalLQGUniqueness.Uniqueness.EndSaving.Choices.ChainV2
import LQGMetric.Metric.Geodesic

/-!
# SV-21.1: the finite defect budget

Lemma 13.43, paper p. 94, text lines 4959–4980. The constraint is the
actual shared `ExtMetric.internal`, including when the constraint is closed.
Finiteness is established before every real-valued distance calculation.
No auxiliary extension of the real defect outside the finite path is defined.
-/

set_option autoImplicit false
noncomputable section
open Set LQGMetric.MetricGeometry
open scoped ENNReal

namespace PositiveQMetric

/-- The upper comparison on every finite subarc of a unit-speed curve. -/
theorem s21_subarc_internal_le {X : Type*} (D E : ExtMetric X) (K : Set X)
    (P : ℝ → K) {L C : ℝ} (hC : 0 < C)
    (hCE : ∀ x y, E (x, y) ≤ ENNReal.ofReal C * D (x, y))
    (hP : D.IsCurve (fun t => (P t : X)) 0 L)
    (hunit : HasUnitSpeedOn (D.pt ∘ fun t => (P t : X)) (Icc 0 L))
    {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ L) :
    E.internal K (P a, P b) ≤ ENNReal.ofReal (C * (b - a)) := by
  have hcurve : D.IsCurve (fun t => (P t : X)) a b :=
    ⟨hab, hP.2.mono (Icc_subset_Icc ha hb)⟩
  have hlen : D.len (fun t => (P t : X)) a b = ENNReal.ofReal (b - a) :=
    curveLength_of_hasUnitSpeedOn hunit ⟨ha, hab.trans hb⟩ ⟨ha.trans hab, hb⟩
  calc
    E.internal K (P a, P b) ≤ ENNReal.ofReal C * D.internal K (P a, P b) :=
      ExtMetric.internal_le_mul_of_dist_le (Real.toNNReal_pos.mpr hC).ne' hCE K _
    _ ≤ ENNReal.ofReal C * D.len (fun t => (P t : X)) a b :=
      mul_le_mul' le_rfl (D.internal_le_len K hcurve (fun t _ => (P t).property))
    _ = ENNReal.ofReal (C * (b - a)) := by
      rw [hlen, ENNReal.ofReal_mul hC.le]

/-- All constrained endpoint costs on the finite time square are finite,
including endpoint pairs written in reverse chronological order. -/
theorem s21_subarc_internal_ne_top {X : Type*} (D E : ExtMetric X) (K : Set X)
    (P : ℝ → K) {L C : ℝ} (hC : 0 < C)
    (hCE : ∀ x y, E (x, y) ≤ ENNReal.ofReal C * D (x, y))
    (hP : D.IsCurve (fun t => (P t : X)) 0 L)
    (hunit : HasUnitSpeedOn (D.pt ∘ fun t => (P t : X)) (Icc 0 L))
    {a b : ℝ} (ha : a ∈ Icc 0 L) (hb : b ∈ Icc 0 L) :
    E.internal K (P a, P b) ≠ ⊤ := by
  rcases le_total a b with hab | hba
  · exact (lt_of_le_of_lt (s21_subarc_internal_le D E K P hC hCE hP hunit
      ha.1 hab hb.2) ENNReal.ofReal_lt_top).ne
  · rw [E.internal_comm]
    exact (lt_of_le_of_lt (s21_subarc_internal_le D E K P hC hCE hP hunit
      hb.1 hba ha.2) ENNReal.ofReal_lt_top).ne

/-- Each chronological subinterval has nonnegative real defect. -/
theorem s21_interval_defect_nonneg {X : Type*} (D E : ExtMetric X) (K : Set X)
    (P : ℝ → K) {L C : ℝ} (hC : 0 < C)
    (hCE : ∀ x y, E (x, y) ≤ ENNReal.ofReal C * D (x, y))
    (hP : D.IsCurve (fun t => (P t : X)) 0 L)
    (hunit : HasUnitSpeedOn (D.pt ∘ fun t => (P t : X)) (Icc 0 L))
    {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ L) :
    0 ≤ C * (b - a) - (E.internal K (P a, P b)).toReal := by
  have hle := ENNReal.toReal_mono ENNReal.ofReal_ne_top
    (s21_subarc_internal_le D E K P hC hCE hP hunit ha hab hb)
  rw [ENNReal.toReal_ofReal (mul_nonneg hC.le (sub_nonneg.mpr hab))] at hle
  exact sub_nonneg.mpr hle

/-- SV-21.1 (Lemma 13.43): disjoint-interior subintervals have total defect
at most the endpoint defect allowance. The result holds for any unit-speed
curve; constrained geodesicity is needed by its applications, not this estimate. -/
theorem finite_defect_budget_of_unitSpeed {X ι : Type*} (D E : ExtMetric X) (K : Set X)
    (P : ℝ → K) {L C Δ : ℝ} (hC : 0 < C) (_hΔ : 0 ≤ Δ)
    (hCE : ∀ x y, E (x, y) ≤ ENNReal.ofReal C * D (x, y))
    (hP : D.IsCurve (fun t => (P t : X)) 0 L)
    (hunit : HasUnitSpeedOn (D.pt ∘ fun t => (P t : X)) (Icc 0 L))
    (hnear : C * L - Δ ≤ (E.internal K (P 0, P L)).toReal)
    (F : Finset ι) (a b : ι → ℝ)
    (hinside : ∀ i ∈ F, 0 ≤ a i ∧ a i < b i ∧ b i ≤ L)
    (hdisjoint : ∀ i ∈ F, ∀ j ∈ F, i ≠ j → b i ≤ a j ∨ b j ≤ a i) :
    ∑ i ∈ F, (C * (b i - a i) - (E.internal K (P (a i), P (b i))).toReal) ≤ Δ := by
  classical
  have hbound (s t : ℝ) (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ L) :=
    s21_subarc_internal_le D E K P hC hCE hP hunit hs hst ht
  have hfinite (s t : ℝ) (hs : s ∈ Icc 0 L) (ht : t ∈ Icc 0 L) :=
    s21_subarc_internal_ne_top D E K P hC hCE hP hunit hs ht
  have hcostfin : ∀ i ∈ F, E.internal K (P (a i), P (b i)) ≠ ⊤ := by
    intro i hi
    obtain ⟨ha, hab, hb⟩ := hinside i hi
    exact hfinite _ _ ⟨ha, hab.le.trans hb⟩ ⟨ha.trans hab.le, hb⟩
  have hsumfin : (∑ i ∈ F, E.internal K (P (a i), P (b i))) ≠ ⊤ :=
    ENNReal.sum_ne_top.mpr hcostfin
  have hchain := SupercriticalLQGUniqueness.Uniqueness.EndSaving.Choices.chain_bound
    F a b (fun s t => E.internal K (P s, P t))
    (fun s t => ENNReal.ofReal (C * (t - s)))
    (fun s t u _ _ => E.internal_triangle K (P s) (P t) (P u))
    (by
      intro s t u hst htu
      rw [← ENNReal.ofReal_add (mul_nonneg hC.le (sub_nonneg.mpr hst))
        (mul_nonneg hC.le (sub_nonneg.mpr htu))]
      congr 1
      ring)
    0 L hP.1 (fun i hi => (hinside i hi).2.1)
    (fun i hi => ⟨(hinside i hi).1, (hinside i hi).2.2⟩) hdisjoint
    (fun s t hs hst ht _ => hbound s t hs hst ht)
  have hr := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr
    ⟨ENNReal.ofReal_ne_top, hsumfin⟩) hchain
  rw [ENNReal.toReal_add (hfinite 0 L ⟨le_rfl, hP.1⟩ ⟨hP.1, le_rfl⟩)
      (ENNReal.sum_ne_top.mpr (fun _ _ => ENNReal.ofReal_ne_top)),
    ENNReal.toReal_add ENNReal.ofReal_ne_top hsumfin,
    ENNReal.toReal_sum (fun _ _ => ENNReal.ofReal_ne_top),
    ENNReal.toReal_sum hcostfin] at hr
  simp only [sub_zero, ENNReal.toReal_ofReal (mul_nonneg hC.le hP.1)] at hr
  have heq : (∑ i ∈ F, (ENNReal.ofReal (C * (b i - a i))).toReal) =
      ∑ i ∈ F, C * (b i - a i) := by
    apply Finset.sum_congr rfl
    intro i hi
    exact ENNReal.toReal_ofReal (mul_nonneg hC.le (sub_nonneg.mpr (hinside i hi).2.1.le))
  rw [heq] at hr
  rw [Finset.sum_sub_distrib]
  linarith

/-- SV-21.1 in the blueprint's stated constrained-geodesic setting. -/
theorem finite_defect_budget {X ι : Type*} [TopologicalSpace X]
    (D E : ExtMetric X) (_hD : D.IsLength) (_hE : E.IsLength)
    (K : Set X) (_hK : IsClosed K)
    (P : ℝ → K) {L C Δ : ℝ} (hC : 0 < C) (hΔ : 0 ≤ Δ)
    (hCE : ∀ x y, E (x, y) ≤ ENNReal.ofReal C * D (x, y))
    (hP : ConstrainedGeodesic D K P 0 L)
    (hunit : HasUnitSpeedOn (D.pt ∘ fun t => (P t : X)) (Icc 0 L))
    (hnear : C * L - Δ ≤ (E.internal K (P 0, P L)).toReal)
    (F : Finset ι) (a b : ι → ℝ)
    (hinside : ∀ i ∈ F, 0 ≤ a i ∧ a i < b i ∧ b i ≤ L)
    (hdisjoint : ∀ i ∈ F, ∀ j ∈ F, i ≠ j → b i ≤ a j ∨ b j ≤ a i) :
    ∑ i ∈ F, (C * (b i - a i) - (E.internal K (P (a i), P (b i))).toReal) ≤ Δ :=
  finite_defect_budget_of_unitSpeed D E K P hC hΔ hCE hP.1 hunit hnear F a b hinside hdisjoint

end PositiveQMetric

#print axioms PositiveQMetric.s21_subarc_internal_le
#print axioms PositiveQMetric.s21_subarc_internal_ne_top
#print axioms PositiveQMetric.s21_interval_defect_nonneg
#print axioms PositiveQMetric.finite_defect_budget_of_unitSpeed
#print axioms PositiveQMetric.finite_defect_budget
