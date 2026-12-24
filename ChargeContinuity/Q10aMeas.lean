import ChargeContinuity.Q10aTwo

/-!
# `StQ10a`, part 3: spans, the two alternatives and the condition on the ends are Borel in record and code

`Y` is a space of records (codes in `LSC(F × F)`), the distance functions are jointly lsc functions `G : Y × (X × X) → [0,∞]`. Existential conditions over times are projections of closed sets along compact sets (`exists_closed`).
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology TopologicalSpace PositiveQMetric NonposCharge
open ChargeContinuity.Skel
open scoped ENNReal unitInterval

namespace ChargeContinuity.Q10a

variable {d : ℕ} {Y : Type*} [TopologicalSpace Y] [SecondCountableTopology Y] [MeasurableSpace Y] [BorelSpace Y]

/-- the space of codes -/
abbrev Cd (d : ℕ) := C(I, Space d) × ℝ

theorem exists_closed {T Q : Type*} [TopologicalSpace T] [MeasurableSpace T] [OpensMeasurableSpace T] [TopologicalSpace Q] [CompactSpace Q] {C : Set (T × Q)} (hC : IsClosed C) : MeasurableSet {t | ∃ p, (t, p) ∈ C} := by
  convert (isClosedMap_fst_of_compactSpace _ hC).measurableSet using 1
  ext t
  exact ⟨fun ⟨p, h⟩ => ⟨(t, p), h, rfl⟩, by rintro ⟨⟨t', p⟩, h, rfl⟩; exact ⟨p, h⟩⟩

/-- evaluation at a time which is a parameter -/
theorem cont_ev {T : Type*} [TopologicalSpace T] {f : T → C(I, Space d)} {x : T → I} (hf : Continuous f) (hx : Continuous x) : Continuous fun t => f t (x t) := continuous_eval.comp (hf.prodMk hx)

/-- "`x ≤ y` and `f([x,y]) ⊆ S`" is closed -/
theorem closed_sub {T : Type*} [TopologicalSpace T] {f : T → C(I, Space d)} {x y : T → I} (hf : Continuous f) (hx : Continuous x) (hy : Continuous y) {S : Set (Space d)} (hS : IsClosed S) :
    IsClosed {t | x t ≤ y t ∧ ∀ r, x t ≤ r → r ≤ y t → f t r ∈ S} := by
  have h1 : IsClosed {t | ∀ r : I, A5.ext (f t) (x t + r * (y t - x t)) ∈ S} := by
    simp only [ofPred_forall]
    exact isClosed_iInter fun r => hS.preimage (A5.continuous_ext.comp (by fun_prop : Continuous fun t => (f t, (x t : ℝ) + r * (y t - x t))))
  convert (isClosed_le hx hy).inter h1 using 1
  ext t
  refine and_congr_right fun hxy => ?_
  have h2 : ∀ r : I, (x t : ℝ) + r * (y t - x t) ∈ Icc (x t : ℝ) (y t) := fun r => by
    have h3 : (0 : ℝ) ≤ y t - x t := sub_nonneg.2 hxy
    exact ⟨by nlinarith [r.2.1], by nlinarith [r.2.2]⟩
  constructor
  · intro h r
    have h3 : (x t : ℝ) + r * (y t - x t) ∈ I := ⟨(x t).2.1.trans (h2 r).1, (h2 r).2.trans (y t).2.2⟩
    rw [A5.ext, IccExtend_of_mem _ _ h3]
    exact h ⟨_, h3⟩ (h2 r).1 (h2 r).2
  · intro h r hr hr'
    rcases (sub_nonneg.2 (show (x t : ℝ) ≤ y t from hxy)).eq_or_lt with h0 | h0
    · have h3 := h 0
      rw [show ((x t : ℝ) + ((0 : I) : ℝ) * (y t - x t)) = r by
        have h4 : (x t : ℝ) ≤ r := hr
        have h5 : (r : ℝ) ≤ y t := hr'
        simp only [Icc.coe_zero, zero_mul, add_zero]; linarith, A5.ext, IccExtend_val] at h3
      exact h3
    · have h3 := h ⟨((r : ℝ) - x t) / (y t - x t), div_nonneg (sub_nonneg.2 (show (x t : ℝ) ≤ r from hr)) h0.le, (div_le_one h0).2 (sub_le_sub_right (show (r : ℝ) ≤ y t from hr') _)⟩
      rw [div_mul_cancel₀ _ h0.ne', add_sub_cancel, A5.ext, IccExtend_val] at h3
      exact h3

/-! ### Spans, the two alternatives, the ends -/

theorem meas_span (A : ℝ) : MeasurableSet {q : Cd d | SpanC A q.1 q.2} := by
  have h1 : Continuous fun p : Cd d × (I × I) => p.1.1 p.2.1 := cont_ev (f := fun p : Cd d × (I × I) => p.1.1) (x := fun p => p.2.1) (by fun_prop) (by fun_prop)
  have h2 : Continuous fun p : Cd d × (I × I) => p.1.1 p.2.2 := cont_ev (f := fun p : Cd d × (I × I) => p.1.1) (x := fun p => p.2.2) (by fun_prop) (by fun_prop)
  have h : ∀ k : ℕ, MeasurableSet {q : Cd d | ∃ p : I × I, (q, p) ∈ {p : Cd d × (I × I) | p.1.1 p.2.1 ∈ Metric.closedBall (0 : Space d) 5 ∧ p.1.1 p.2.2 ∈ Metric.closedBall (0 : Space d) 5 ∧ A + 1 / ((k : ℝ) + 1) ≤ p.1.2 * (p.2.2 - p.2.1)}} := fun k =>
    exists_closed ((Metric.isClosed_closedBall.preimage h1).inter ((Metric.isClosed_closedBall.preimage h2).inter (isClosed_le (f := fun _ => A + 1 / ((k : ℝ) + 1)) (g := fun p : Cd d × (I × I) => p.1.2 * (p.2.2 - p.2.1)) (by fun_prop) (by fun_prop))))
  convert (MeasurableSet.iUnion h).compl using 1
  ext q
  simp only [mem_ofPred_eq, mem_compl_iff, mem_iUnion, not_exists, SpanC]
  constructor
  · rintro H k ⟨x, y⟩ ⟨a1, a2, a3⟩
    have := H x y a1 a2
    have h0 : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
    simp only at a3
    linarith
  · intro H x y a1 a2
    by_contra h3
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt (sub_pos.2 (not_le.1 h3))
    exact H k (x, y) ⟨a1, a2, by simp only; linarith⟩

theorem isClosed_Kc : IsClosed (Kc d) := A5.isClosed_cband _ _ _ _

theorem meas_act {H : Y × (Space d × Space d) → ℝ≥0∞} (hH : LowerSemicontinuous H) (c b : ℝ) : MeasurableSet {q : Y × Cd d | ActC (fun p => H (q.1, p)) c b q.2.1 q.2.2} := by
  have h1 : Continuous fun p : (Y × Cd d) × (I × I) => (p.1.1, (p.1.2.1 p.2.1, p.1.2.1 p.2.2)) := continuous_fst.fst.prodMk ((cont_ev (f := fun p : (Y × Cd d) × (I × I) => p.1.2.1) (x := fun p => p.2.1) (by fun_prop) (by fun_prop)).prodMk (cont_ev (f := fun p : (Y × Cd d) × (I × I) => p.1.2.1) (x := fun p => p.2.2) (by fun_prop) (by fun_prop)))
  have h := exists_closed ((closed_sub (T := (Y × Cd d) × (I × I)) (f := fun p => p.1.2.1) (x := fun p => p.2.1) (y := fun p => p.2.2) (by fun_prop) (by fun_prop) (by fun_prop) ((Metric.isClosed_closedBall (x := (0 : Space d)) (ε := 1)).inter isClosed_Kc)).inter
    ((isClosed_le (f := fun _ => b) (g := fun p : (Y × Cd d) × (I × I) => p.1.2.2 * (p.2.2 - p.2.1)) (by fun_prop) (by fun_prop)).inter
      (A5.isClosed_le_lsc (g := fun p : (Y × Cd d) × (I × I) => ENNReal.ofReal (c * (p.1.2.2 * (p.2.2 - p.2.1)))) (hH.comp h1) (ENNReal.continuous_ofReal.comp (by fun_prop)))))
  convert h using 1
  ext q
  exact ⟨fun ⟨x, y, a1, a2, a3, a4⟩ => ⟨(x, y), ⟨a1, a2⟩, a3, a4⟩, fun ⟨⟨x, y⟩, ⟨a1, a2⟩, a3, a4⟩ => ⟨x, y, a1, a2, a3, a4⟩⟩

theorem meas_skip {C₀ : Y × (Space d × Space d) → ℝ≥0∞} (hC : LowerSemicontinuous C₀) {φ : Space d → ℝ} (hφ : Continuous φ) (c : ℝ) : MeasurableSet {q : Y × Cd d | SkipC (fun p => C₀ (q.1, p)) φ c q.2.1} := by
  have hS : IsClosed {x | 0 ≤ φ x} := isClosed_le continuous_const hφ
  let T := (Y × Cd d) × ((I × I) × (I × I))
  have hf : Continuous fun p : T => p.1.2.1 := by fun_prop
  have k1 : Continuous fun p : T => p.2.1.1 := by fun_prop
  have k2 : Continuous fun p : T => p.2.1.2 := by fun_prop
  have k3 : Continuous fun p : T => p.2.2.1 := by fun_prop
  have k4 : Continuous fun p : T => p.2.2.2 := by fun_prop
  have hy : Continuous fun p : T => p.1.1 := by fun_prop
  have e1 := cont_ev hf k1
  have e2 := cont_ev hf k2
  have e3 := cont_ev hf k3
  have e4 := cont_ev hf k4
  have hs : LowerSemicontinuous fun p : T => C₀ (p.1.1, (p.1.2.1 p.2.1.1, p.1.2.1 p.2.1.2)) + C₀ (p.1.1, (p.1.2.1 p.2.2.1, p.1.2.1 p.2.2.2)) :=
    (hC.comp (hy.prodMk (e1.prodMk e2))).add (hC.comp (hy.prodMk (e3.prodMk e4)))
  have h := exists_closed ((isClosed_le k1 k2).inter ((closed_sub hf k2 k3 hS).inter ((isClosed_le k3 k4).inter (((isClosed_Kc.preimage e1).inter ((isClosed_Kc.preimage e2).inter ((isClosed_Kc.preimage e3).inter (isClosed_Kc.preimage e4)))).inter
    ((A5.isClosed_le_lsc hs (continuous_const (y := ENNReal.ofReal c))).inter ((closed_sub hf (continuous_const (y := (0 : I))) k1 hS).inter (closed_sub hf k4 (continuous_const (y := (1 : I))) hS)))))))
  have h0 : MeasurableSet {q : Y × Cd d | ∀ r, q.2.1 r ∈ {x | 0 ≤ φ x}} := A5.measurableSet_mapsTo_closed hS (by fun_prop)
  convert h0.union h using 1
  ext q
  refine or_congr Iff.rfl ?_
  constructor
  · rintro ⟨x, x', y, y', a1, a2, a3, a4, a5, a6, a7, a8⟩
    exact ⟨((x, x'), (y, y')), a1, ⟨a2, a7⟩, a3, a4, a5, ⟨x.2.1, fun r _ hr => a6 r hr⟩, y'.2.2, fun r hr _ => a8 r hr⟩
  · rintro ⟨⟨⟨x, x'⟩, y, y'⟩, a1, ⟨a2, a7⟩, a3, a4, a5, ⟨-, a6⟩, -, a8⟩
    exact ⟨x, x', y, y', a1, a2, a3, a4, a5, fun r hr => a6 r r.2.1 hr, a7, fun r hr => a8 r hr r.2.2⟩

theorem meas_ent {C : Y × (Space d × Space d) → ℝ≥0∞} (hC : LowerSemicontinuous C) (g₀ : ℝ) : MeasurableSet {q : Y × Cd d | EntC (fun p => C (q.1, p)) g₀ q.2.1 q.2.2} := by
  have hf : Measurable fun q : Y × Cd d => q.2.1 := by fun_prop
  have h1 : Measurable fun q : Y × Cd d => fsC q.2.1 := A5.measurable_hitAfter_ball measurable_const measurable_const hf measurable_const
  have h2 : Measurable fun q : Y × Cd d => lsC q.2.1 := A5.measurable_hitBefore_ball measurable_const measurable_const hf measurable_const
  have h3 : Measurable fun q : Y × Cd d => (q.1, (A5.ext q.2.1 (fsC q.2.1), A5.ext q.2.1 (lsC q.2.1))) := measurable_fst.prodMk ((A5.measurable_ext hf h1).prodMk (A5.measurable_ext hf h2))
  have h4 : Measurable fun q : Y × Cd d => q.2.2 * (lsC q.2.1 - fsC q.2.1) := (by fun_prop : Measurable fun q : Y × Cd d => q.2.2).mul (h2.sub h1)
  exact (measurableSet_le (hC.measurable.comp h3) (h4.sub_const _).ennreal_ofReal).inter (measurableSet_le measurable_const h4)

end ChargeContinuity.Q10a
