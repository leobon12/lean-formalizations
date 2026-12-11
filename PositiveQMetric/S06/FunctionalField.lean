import PositiveQMetric.S06.Objective
import PositiveQMetric.S06.Barrier

/-!
# The source field parameters of the marked-network functional

The density is the literal `exp (ξ Xₙ)` and the barriers are the finite maxima
in (5.9). These definitions are shared by measurability and shift arguments.
-/

noncomputable section

open Set MeasureTheory

namespace PositiveQMetric

def s06_fieldDensity {d : ℕ} (ξ : ℝ) (X : C(Space d, ℝ)) : NetworkDensity d :=
  ⟨⟨fun x => Real.exp (ξ * X x), (continuous_const.mul X.continuous).rexp⟩,
    fun _ => Real.exp_pos _⟩

def s06_fieldBarrier {d : ℕ} (H : ℕ → C(Space d, ℝ))
    (m n : ℕ) (z : Space d) (α : ℝ) : NetworkBarrier d :=
  ⟨⟨s06_barrier (fun k => H k) m n z α,
      s06_continuous_barrier _ (fun k => (H k).continuous) m n z α⟩,
    fun x => s06_barrier_nonneg (fun k => (H k : Space d → ℝ)) m n z α x⟩

/-- The literal finite-cutoff source functional, with density and barriers fixed
by their shared continuous fields. -/
def s06_fieldF {d : ℕ} (T : NetworkGeometry d) (ξ α : ℝ)
    (H : ℕ → C(Space d, ℝ)) (X : C(Space d, ℝ))
    (m n : ℕ) (C : Scale) (lam : NetworkPenaltyParameter) : ℝ :=
  networkF T (s06_fieldDensity ξ X)
    (fun i => s06_fieldBarrier H m n (T.center i) α) C lam

theorem measurable_s06_fieldDensity {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (ξ : ℝ) {X : Ω → C(Space d, ℝ)} (hX : Measurable X) :
    Measurable (fun ω => s06_fieldDensity ξ (X ω)) := by
  apply Measurable.subtype_mk
  apply ContinuousMap.measurable_iff_eval.mpr
  intro x
  exact (((ContinuousMap.measurable_eval x).comp hX).const_mul ξ).exp

theorem measurable_s06_fieldBarrier {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {H : ℕ → Ω → C(Space d, ℝ)} (hH : ∀ k, Measurable (H k))
    (m n : ℕ) (z : Space d) (α : ℝ) :
    Measurable (fun ω => s06_fieldBarrier (fun k => H k ω) m n z α) := by
  apply Measurable.subtype_mk
  apply ContinuousMap.measurable_iff_eval.mpr
  intro x
  change Measurable (fun ω => (Finset.range (n - m + 1)).sup'
    Finset.nonempty_range_add_one
      (fun j => max ((H (m+j) ω) x - (H m ω) z - α * (j : ℝ) * Real.log 2) 0))
  apply Finset.measurable_range_sup''
  intro j _
  exact ((((ContinuousMap.measurable_eval x).comp (hH (m+j))).sub
    ((ContinuousMap.measurable_eval z).comp (hH m))).sub_const _).max measurable_const

end PositiveQMetric
