import PositiveQMetric.S21.Inputs
import Mathlib.Topology.Order.IsLUB
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic

/-!
# SV-21.4: positivity and attainment of the optimal comparison

Theorem 13.46's opening paragraph, paper p. 96, lines 5044–5047.
This is the infimum part of SV-21.4, on arbitrary shared extended-metric
carriers. Its finite distinct connection is the precise consequence of
Definition 1.1(v) used for positivity. No deterministic point finiteness,
reverse comparison, or positive deterministic lower comparison is needed.
The buffered-witness extraction is a further part of SV-21.4.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Topology
open scoped ENNReal

namespace PositiveQMetric

/-- The source set of strictly positive almost-sure upper constants. -/
def s21_upperConstants {X Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (D E : Ω → ExtMetric X) : Set ℝ :=
  {u | 0 < u ∧ ∀ᵐ ω ∂μ, ∀ x y,
    E ω (x, y) ≤ ENNReal.ofReal u * D ω (x, y)}

/-- Passing a scalar comparison to its limit at a finite competitor pair.
Every use of `toReal` has a finite-distance proof. -/
theorem s21_comparison_limit_finite {d e : ℝ≥0∞} {u : ℕ → ℝ} {C : ℝ}
    (hd : d ≠ ⊤) (hu : ∀ n, 0 < u n)
    (hcomp : ∀ n, e ≤ ENNReal.ofReal (u n) * d)
    (hlim : Tendsto u atTop (𝓝 C)) : e ≤ ENNReal.ofReal C * d := by
  have he : e ≠ ⊤ := (lt_of_le_of_lt (hcomp 0)
    (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hd.lt_top)).ne
  have hreal : e.toReal ≤ C * d.toReal := by
    apply ge_of_tendsto (hlim.mul_const d.toReal)
    apply Eventually.of_forall
    intro n
    have h := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hd) (hcomp n)
    simpa only [ENNReal.toReal_mul, ENNReal.toReal_ofReal (hu n).le] using h
  have h := ENNReal.ofReal_le_ofReal hreal
  have hC : 0 ≤ C := ge_of_tendsto hlim (Eventually.of_forall (fun n => (hu n).le))
  rwa [ENNReal.ofReal_toReal he, ENNReal.ofReal_mul hC, ENNReal.ofReal_toReal hd] at h

/-- The infimum is positive, attained, and has strict discrepancy of
positive outer probability at every strictly smaller positive constant.
This theorem proves the comparison portion of SV-21.4; it does not claim
the independent buffered-geodesic extraction. -/
theorem optimal_upper_constant_of_comparison {X Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (D E : Ω → ExtMetric X)
    (hupper : S21UpperComparisonInput μ D E)
    (hconnection : ∀ᵐ ω ∂μ, ∃ x y, x ≠ y ∧ D ω (x, y) ≠ ⊤) :
    let C := sInf (s21_upperConstants μ D E)
    0 < C ∧
      (∀ᵐ ω ∂μ, ∀ x y, E ω (x, y) ≤ ENNReal.ofReal C * D ω (x, y)) ∧
      ∀ c : ℝ, 0 < c → c < C →
        0 < μ {ω | ∃ x y, ENNReal.ofReal c * D ω (x, y) < E ω (x, y)} := by
  classical
  let U := s21_upperConstants μ D E
  have hne : U.Nonempty := hupper
  have hbb : BddBelow U := ⟨0, fun _ hu => hu.1.le⟩
  obtain ⟨u, _hanti, hlim, hu⟩ := exists_seq_tendsto_sInf hne hbb
  have hae : ∀ᵐ ω ∂μ, ∀ n : ℕ, ∀ x y,
      E ω (x, y) ≤ ENNReal.ofReal (u n) * D ω (x, y) :=
    ae_all_iff.mpr (fun n => (hu n).2)
  have hC0 : 0 ≤ sInf U := le_csInf hne (fun _ h => h.1.le)
  have hCpos : 0 < sInf U := by
    obtain ⟨ω, hω, x, y, hxy, hd⟩ := (hae.and hconnection).exists
    have hcost := s21_comparison_limit_finite hd (fun n => (hu n).1)
      (fun n => hω n x y) hlim
    by_contra! hn
    have hzero : sInf U = 0 := le_antisymm hn hC0
    rw [hzero, ENNReal.ofReal_zero, zero_mul] at hcost
    exact hxy ((E ω).eq_zero_iff x y |>.mp (le_zero_iff.mp hcost))
  refine ⟨hCpos, ?_, ?_⟩
  · filter_upwards [hae] with ω hω x y
    by_cases hd : D ω (x, y) = ⊤
    · rw [hd, ENNReal.mul_top (ENNReal.ofReal_pos.mpr hCpos).ne']
      exact le_top
    · exact s21_comparison_limit_finite hd (fun n => (hu n).1)
        (fun n => hω n x y) hlim
  · intro c hc hcC
    by_contra! hnot
    have hz : μ {ω | ∃ x y, ENNReal.ofReal c * D ω (x, y) < E ω (x, y)} = 0 :=
      le_zero_iff.mp hnot
    have hcomp : ∀ᵐ ω ∂μ, ∀ x y,
        E ω (x, y) ≤ ENNReal.ofReal c * D ω (x, y) := by
      have hbad : ∀ᵐ ω ∂μ, ω ∉ {ω | ∃ x y,
          ENNReal.ofReal c * D ω (x, y) < E ω (x, y)} :=
        ae_iff.mpr (by simpa only [not_not, mem_ofPred_eq] using hz)
      filter_upwards [hbad] with ω hω x y
      exact le_of_not_gt (fun h => hω ⟨x, y, h⟩)
    exact (not_lt_of_ge (csInf_le hbb (show c ∈ U from ⟨hc, hcomp⟩))) hcC

end PositiveQMetric

#print axioms PositiveQMetric.s21_comparison_limit_finite
#print axioms PositiveQMetric.optimal_upper_constant_of_comparison
