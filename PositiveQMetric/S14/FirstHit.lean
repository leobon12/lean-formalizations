import LQGMetric.Metric.InternalOps
import Mathlib.Analysis.Normed.Group.Constructions
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order

/-! # SV-14.6: a measurable coordinate first-hit section

This is the deterministic first-hit part of Lemma 13.5, paper text lines
2929–2974 (pp. 55–56). The coordinate carrier is the finite real product with
its sup norm. No metric continuity or arclength estimate is used by this step;
its only path input is the Euclidean continuity furnished by SV-14.1.
-/

set_option autoImplicit false
noncomputable section
open Set MeasureTheory
attribute [local instance] Measure.Subtype.measureSpace

namespace PositiveQMetric.S14

/-- SV-14.6 (Lemma 13.5, lines 2952–2955): the genuine first hit of every
level of a crossed interval exists and is monotone and Borel. -/
theorem exists_monotone_firstHit_section {f : ℝ → ℝ} {T l u : ℝ}
    (hT : 0 ≤ T) (hf : ContinuousOn f (Icc 0 T))
    (hstart : f 0 ≤ l) (hend : u ≤ f T) :
    ∃ τ : Icc l u → ℝ, Monotone τ ∧ Measurable τ ∧
      (∀ a, τ a ∈ Icc 0 T ∧ f (τ a) = a ∧
        ∀ t ∈ Ico 0 (τ a), f t ≠ a) := by
  have hex (a : Icc l u) : ∃ s ∈ Icc 0 T, f s = a ∧
      ∀ t ∈ Ico 0 s, f t ≠ a := by
    obtain ⟨s, hs, hfs⟩ := intermediate_value_Icc hT hf
      ⟨hstart.trans a.property.1, a.property.2.trans hend⟩
    simpa only [mem_singleton_iff] using
      LQGMetric.MetricGeometry.exists_first_hit hf (isClosed_singleton (x := (a : ℝ)))
        ⟨s, hs, hfs⟩
  choose τ hτ hhit hfirst using hex
  have hmono : Monotone τ := by
    intro a b hab
    by_contra h
    have hba : τ b < τ a := lt_of_not_ge h
    have hcont := hf.mono (Icc_subset_Icc le_rfl (hτ b).2)
    obtain ⟨s, hs, hsa⟩ := intermediate_value_Icc (hτ b).1 hcont
      ⟨hstart.trans a.property.1, (show (a : ℝ) ≤ b from hab).trans_eq (hhit b).symm⟩
    exact hfirst a s ⟨hs.1, hs.2.trans_lt hba⟩ hsa
  exact ⟨τ, hmono, hmono.measurable, fun a => ⟨hτ a, hhit a, hfirst a⟩⟩

/-- SV-14.6: a measurable section with signed coordinate equal to its level
selects each literal half-open mesh cell on a measurable set of levels of
Lebesgue measure at most the mesh width. The subtype measure is ordinary
Lebesgue measure restricted to the level interval. -/
theorem coordinate_cell_section {d : ℕ} {l u e : ℝ} {j : Fin d}
    {x : Icc l u → Fin d → ℝ} (hx : Measurable x) (z : Fin d → ℝ)
    (he : e = 1 ∨ e = -1) (hcoord : ∀ a, e * (x a j - z j) = a)
    (ρ : ℝ) (k : Fin d → ℤ) :
    MeasurableSet {a : Icc l u | ∀ i,
      z i + ρ * (k i : ℝ) ≤ x a i ∧
        x a i < z i + ρ * ((k i : ℝ) + 1)} ∧
      volume {a : Icc l u | ∀ i,
        z i + ρ * (k i : ℝ) ≤ x a i ∧
          x a i < z i + ρ * ((k i : ℝ) + 1)} ≤ ENNReal.ofReal ρ := by
  constructor
  · simp only [ofPred_forall]
    exact MeasurableSet.iInter fun i =>
      (measurableSet_le measurable_const ((measurable_pi_apply i).comp hx)).inter
        (measurableSet_lt ((measurable_pi_apply i).comp hx) measurable_const)
  · rw [Measure.Subtype.volume_def, comap_subtype_coe_apply measurableSet_Icc]
    rcases he with rfl | rfl
    · calc
        _ ≤ volume (Icc (ρ * (k j : ℝ)) (ρ * ((k j : ℝ) + 1))) := by
          apply measure_mono
          rintro a ⟨b, hb, rfl⟩
          have h := hb j
          have hc := hcoord b
          simp only [one_mul] at hc
          constructor <;> linarith
        _ = ENNReal.ofReal ρ := by rw [Real.volume_Icc]; congr 1; ring
    · calc
        _ ≤ volume (Icc (-ρ * ((k j : ℝ) + 1)) (-ρ * (k j : ℝ))) := by
          apply measure_mono
          rintro a ⟨b, hb, rfl⟩
          have h := hb j
          have hc := hcoord b
          constructor <;> linarith
        _ = ENNReal.ofReal ρ := by rw [Real.volume_Icc]; congr 1; ring

/-- SV-14.6: an outer endpoint on the sup-norm sphere of radius `2r`
supplies a signed coordinate, while the inner endpoint has signed coordinate
at most `r` (Lemma 13.5, lines 2950–2952). -/
theorem exists_signed_endpoint_coordinate {d : ℕ} (hd : 0 < d)
    (p q z : Fin d → ℝ) {r : ℝ}
    (hinner : ‖p - z‖ ≤ r) (houter : ‖q - z‖ = 2 * r) :
    ∃ j : Fin d, ∃ e : ℝ, (e = 1 ∨ e = -1) ∧
      e * (p j - z j) ≤ r ∧ e * (q j - z j) = 2 * r := by
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  obtain ⟨j, hj⟩ := (IsGreatest.pi_norm (q - z)).1
  have hjabs : |q j - z j| = 2 * r := by
    simpa only [Pi.sub_apply, Real.norm_eq_abs, houter] using hj
  have hpabs : |p j - z j| ≤ r := by
    simpa only [Pi.sub_apply, Real.norm_eq_abs] using
      (norm_le_pi_norm (p - z) j).trans hinner
  rcases le_total 0 (q j - z j) with hq | hq
  · refine ⟨j, 1, Or.inl rfl, ?_, ?_⟩
    · simpa only [one_mul] using (le_abs_self (p j - z j)).trans hpabs
    · simpa only [one_mul, abs_of_nonneg hq] using hjabs
  · refine ⟨j, -1, Or.inr rfl, ?_, ?_⟩
    · simpa only [neg_one_mul] using (neg_le_abs (p j - z j)).trans hpabs
    · simpa only [neg_one_mul, abs_of_nonpos hq] using hjabs

/-- SV-14.6 in full (Lemma 13.5, lines 2929–2974). A continuous oriented
sup-norm annular crossing has a signed-coordinate first-hit section on
`[5r/4,7r/4]`, with both endpoint margins at least `r/4`. The final two clauses
are the Borel cell sections and their Lebesgue measure bound. The conclusion
also records the exact first-hit property, not merely an arbitrary level hit.
The annular containment and arclength hypotheses are unnecessary for this
step, so the result uses only the endpoints and Euclidean continuity. -/
theorem exists_coordinate_firstHit_section {d : ℕ} (hd : 0 < d)
    {P : ℝ → Fin d → ℝ} {z : Fin d → ℝ} {r T : ℝ}
    (hr : 0 < r) (hT : 0 < T) (hP : ContinuousOn P (Icc 0 T))
    (hinner : ‖P 0 - z‖ = r) (houter : ‖P T - z‖ = 2 * r) :
    ∃ j : Fin d, ∃ e : ℝ, ∃ τ : Icc (5*r/4) (7*r/4) → ℝ,
      (e = 1 ∨ e = -1) ∧
      e * (P 0 j - z j) + r/4 ≤ 5*r/4 ∧
      7*r/4 + r/4 ≤ e * (P T j - z j) ∧
      Monotone τ ∧ Measurable τ ∧
      (∀ a, τ a ∈ Icc 0 T ∧ e * (P (τ a) j - z j) = a ∧
        ∀ t ∈ Ico 0 (τ a), e * (P t j - z j) ≠ a) ∧
      Measurable (fun a => P (τ a)) ∧
      (∀ (ρ : ℝ) (k : Fin d → ℤ),
        MeasurableSet {a : Icc (5*r/4) (7*r/4) | ∀ i,
          z i + ρ * (k i : ℝ) ≤ P (τ a) i ∧
            P (τ a) i < z i + ρ * ((k i : ℝ) + 1)} ∧
        volume {a : Icc (5*r/4) (7*r/4) | ∀ i,
          z i + ρ * (k i : ℝ) ≤ P (τ a) i ∧
            P (τ a) i < z i + ρ * ((k i : ℝ) + 1)} ≤ ENNReal.ofReal ρ) := by
  obtain ⟨j, e, he, hstart, hend⟩ :=
    exists_signed_endpoint_coordinate hd (P 0) (P T) z hinner.le houter
  have hf : ContinuousOn (fun t => e * (P t j - z j)) (Icc 0 T) :=
    continuousOn_const.mul (((continuous_apply j).comp_continuousOn hP).sub continuousOn_const)
  obtain ⟨τ, hmono, hmeas, hτ⟩ := exists_monotone_firstHit_section hT.le hf
    (show e * (P 0 j - z j) ≤ 5*r/4 by linarith)
    (show 7*r/4 ≤ e * (P T j - z j) by linarith)
  have hx : Measurable (fun a => P (τ a)) := by
    have hm : Measurable (fun a => (⟨τ a, (hτ a).1⟩ : Icc 0 T)) :=
      hmeas.subtype_mk
    exact hP.domRestrict.measurable.comp hm
  refine ⟨j, e, τ, he, ?_, ?_, hmono, hmeas, hτ, hx, ?_⟩
  · linarith
  · linarith
  · intro ρ k
    exact coordinate_cell_section hx z he (fun a => (hτ a).2.1) ρ k

#print axioms exists_coordinate_firstHit_section
#print axioms exists_signed_endpoint_coordinate
#print axioms exists_monotone_firstHit_section
#print axioms coordinate_cell_section

end PositiveQMetric.S14
