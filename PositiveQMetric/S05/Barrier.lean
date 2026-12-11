import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.Topology.Algebra.Order.LiminfLimsup
import Mathlib.Tactic

/-!
# Barrier slope, the literal barrier, and the relative-depth buffer

SV-05.10: equations (5.8)–(5.9) and the domain of (5.10), paper text lines
1288–1300 (PDF p. 24). The barrier is a finite maximum over
`j ∈ {0, …, n-m}` of positive parts; at `m = n` the only term is
`(H_m(x) - H_m(z))_+`. The field enters as a family of functions
`H : ℕ → X → ℝ` (one realization), so the same definition applies pointwise
in `ω` to the sharp field of §2.

No probability is used in this file.
-/

set_option autoImplicit false
noncomputable section
open Filter Topology MeasureTheory

namespace PositiveQMetric

/-- **SV-05.10, (5.8).** A barrier slope strictly between
`max 0 (Q_a - 1/ξ)` and `Q_p`, with the two positive margins
`β₀ = 1 + ξα - ξQ_a` (coordinate averages) and `g₀ = ξ(Q_p - α) log 2`
(endpoint summation). No sign of `Q_a` is assumed. -/
theorem exists_barrier_slope {xi Qp Qa : ℝ} (hxi : 0 < xi) (hQp : 0 < Qp)
    (ha : Qa ≤ Qp) :
    ∃ alpha : ℝ, max 0 (Qa - 1 / xi) < alpha ∧ alpha < Qp ∧ 0 < alpha ∧
      0 < 1 + xi * alpha - xi * Qa ∧ 0 < xi * (Qp - alpha) * Real.log 2 := by
  have hinv : 0 < 1 / xi := one_div_pos.mpr hxi
  have hlt : max 0 (Qa - 1 / xi) < Qp := max_lt hQp (by linarith)
  refine ⟨(max 0 (Qa - 1 / xi) + Qp) / 2, by linarith, by linarith, ?_, ?_, ?_⟩
  · linarith [le_max_left 0 (Qa - 1 / xi)]
  · have h1 : Qa - 1 / xi < (max 0 (Qa - 1 / xi) + Qp) / 2 := by
      linarith [le_max_right 0 (Qa - 1 / xi)]
    have h2 := mul_lt_mul_of_pos_left h1 hxi
    have h3 : xi * (Qa - 1 / xi) = xi * Qa - 1 := by field_simp
    linarith
  · have := Real.log_pos (by norm_num : (1 : ℝ) < 2)
    have h : 0 < Qp - (max 0 (Qa - 1 / xi) + Qp) / 2 := by linarith
    positivity

/-- **SV-05.10, (5.9).** The literal barrier
`Z_(m,n,z)(x) = max_{0 ≤ j ≤ n-m} (H_(m+j)(x) - H_m(z) - α j log 2)_+`,
for one realization `H` of the field. -/
def barrier {X : Type*} (alpha : ℝ) (m n : ℕ) (H : ℕ → X → ℝ) (z x : X) : ℝ :=
  (Finset.range (n - m + 1)).sup' Finset.nonempty_range_add_one
    (fun j => max 0 (H (m + j) x - H m z - alpha * j * Real.log 2))

theorem barrier_term_le {X : Type*} (alpha : ℝ) (m n : ℕ) (H : ℕ → X → ℝ)
    (z x : X) {j : ℕ} (hj : j ≤ n - m) :
    max 0 (H (m + j) x - H m z - alpha * j * Real.log 2) ≤ barrier alpha m n H z x :=
  Finset.le_sup' (fun j => max 0 (H (m + j) x - H m z - alpha * j * Real.log 2))
    (Finset.mem_range.mpr (by omega))

theorem barrier_nonneg {X : Type*} (alpha : ℝ) (m n : ℕ) (H : ℕ → X → ℝ) (z x : X) :
    0 ≤ barrier alpha m n H z x :=
  (le_max_left _ _).trans (barrier_term_le alpha m n H z x (Nat.zero_le _))

/-- The exact sublevel description: for `u ≥ 0`, `Z ≤ u` iff every term
obeys the drifted bound. -/
theorem barrier_le_iff {X : Type*} (alpha : ℝ) (m n : ℕ) (H : ℕ → X → ℝ)
    (z x : X) {u : ℝ} (hu : 0 ≤ u) :
    barrier alpha m n H z x ≤ u ↔
      ∀ j ≤ n - m, H (m + j) x ≤ H m z + alpha * j * Real.log 2 + u := by
  constructor
  · intro h j hj
    have := (le_max_right _ _).trans ((barrier_term_le alpha m n H z x hj).trans h)
    linarith
  · intro h
    apply Finset.sup'_le
    intro j hj
    have hj' : j ≤ n - m := by have := Finset.mem_range.mp hj; omega
    exact max_le hu (by linarith [h j hj'])

/-- At `m = n` there is exactly one term; no positive remaining depth is
required. -/
theorem barrier_self {X : Type*} (alpha : ℝ) (m : ℕ) (H : ℕ → X → ℝ) (z x : X) :
    barrier alpha m m H z x = max 0 (H m x - H m z) := by
  simp [barrier]

/-- Continuity in the spatial variable. -/
theorem continuous_barrier {X : Type*} [TopologicalSpace X] (alpha : ℝ) (m n : ℕ)
    (H : ℕ → X → ℝ) (hH : ∀ k, Continuous (H k)) (z : X) :
    Continuous (fun x => barrier alpha m n H z x) := by
  unfold barrier
  have : (fun x => (Finset.range (n - m + 1)).sup' Finset.nonempty_range_add_one
      (fun j => max 0 (H (m + j) x - H m z - alpha * j * Real.log 2))) =
      (Finset.range (n - m + 1)).sup' Finset.nonempty_range_add_one
        (fun j => fun x => max 0 (H (m + j) x - H m z - alpha * j * Real.log 2)) := by
    funext x
    rw [Finset.sup'_apply]
  rw [this]
  exact Continuous.finset_sup' _ fun j _ =>
    continuous_const.max (((hH _).sub continuous_const).sub continuous_const)

/-- Measurability in the sample, pointwise in `z, x`. -/
theorem measurable_barrier {X Ω : Type*} [MeasurableSpace Ω] (alpha : ℝ) (m n : ℕ)
    (H : ℕ → X → Ω → ℝ) (z x : X) (hH : ∀ k y, Measurable (H k y)) :
    Measurable (fun ω => barrier alpha m n (fun k y => H k y ω) z x) := by
  unfold barrier
  have : (fun ω => (Finset.range (n - m + 1)).sup' Finset.nonempty_range_add_one
      (fun j => max 0 (H (m + j) x ω - H m z ω - alpha * j * Real.log 2))) =
      (Finset.range (n - m + 1)).sup' Finset.nonempty_range_add_one
        (fun j => fun ω => max 0 (H (m + j) x ω - H m z ω - alpha * j * Real.log 2)) := by
    funext ω
    rw [Finset.sup'_apply]
  rw [this]
  exact Finset.measurable_sup' _ fun j _ =>
    measurable_const.max (((hH _ _).sub (hH _ _)).sub measurable_const)

/-- The drift can only decrease the positive part (`α > 0`): each barrier
term is at most the undrifted increment's positive part. -/
theorem barrier_term_le_undrifted {X : Type*} {alpha : ℝ} (halpha : 0 ≤ alpha)
    (m j : ℕ) (H : ℕ → X → ℝ) (z x : X) :
    max 0 (H (m + j) x - H m z - alpha * j * Real.log 2) ≤
      max 0 (H (m + j) x - H m z) := by
  have : 0 ≤ alpha * j * Real.log 2 :=
    mul_nonneg (mul_nonneg halpha (Nat.cast_nonneg j))
      (Real.log_nonneg (by norm_num))
  exact max_le_max le_rfl (by linarith)

/-- **SV-05.10, relative-depth buffer.** For a fixed outer shell radius
`a₂ > 0` and grid buffer `b_I > 0`, an integer `C₀` with `a₂ 2^{-C₀} < b_I/4`;
it then holds for all larger relative depths. The choice is independent of
the cutoff and of the selected arm. -/
theorem exists_depth_buffer {a2 bI : ℝ} (_ha2 : 0 < a2) (hbI : 0 < bI) :
    ∃ C0 : ℕ, ∀ j : ℕ, C0 ≤ j → a2 * ((2 : ℝ)⁻¹) ^ j < bI / 4 := by
  have ht : Tendsto (fun j : ℕ => a2 * ((2 : ℝ)⁻¹) ^ j) atTop (𝓝 0) := by
    simpa only [mul_zero] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 2⁻¹)
        (by norm_num)).const_mul a2
  obtain ⟨C0, hC0⟩ := eventually_atTop.mp (ht.eventually_lt_const (by positivity : 0 < bI / 4))
  exact ⟨C0, hC0⟩

end PositiveQMetric

#print axioms PositiveQMetric.exists_barrier_slope
#print axioms PositiveQMetric.barrier_le_iff
#print axioms PositiveQMetric.barrier_self
#print axioms PositiveQMetric.continuous_barrier
#print axioms PositiveQMetric.measurable_barrier
#print axioms PositiveQMetric.exists_depth_buffer
