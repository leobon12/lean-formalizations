import PositiveQMetric.Metric.Basic
import Mathlib.MeasureTheory.Measure.MeasureSpace
import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# SV-18.13: optimal deterministic comparison constants

Proposition 13.31, setup, paper text lines 4392–4400 (PDF p. 82): "Let `C` be
the infimum of deterministic upper comparison constants and `c*` the supremum
of deterministic lower comparison constants."

`UpperConst P D E K` and `LowerConst P D E k` are the literal almost-sure,
simultaneous-in-all-pairs comparisons. Starting from one two-sided
deterministic comparison (Corollary 13.9, an input of other parts) and the
non-degeneracy that some pair has `0 < D < ∞` with positive probability,
`exists_optimal_comparison_constants` proves `0 < c* ≤ C < ∞`, the
simultaneous comparison `c* D ≤ E ≤ C D` on one probability-one event (by
countable approximation, never an uncountable intersection), and strict
optimality: every `K < C` and every `k > c*` fails.
Infinite distances are kept in `ℝ≥0∞` throughout.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Filter Topology
open scoped ENNReal

namespace PositiveQMetric

variable {X Ω : Type*} [MeasurableSpace Ω]

/-- A deterministic upper comparison constant, simultaneous in all pairs. -/
def UpperConst (P : Measure Ω) (D E : Ω → ExtMetric X) (K : ℝ) : Prop :=
  0 ≤ K ∧ ∀ᵐ ω ∂P, ∀ x y, E ω (x, y) ≤ ENNReal.ofReal K * D ω (x, y)

/-- A deterministic lower comparison constant, simultaneous in all pairs. -/
def LowerConst (P : Measure Ω) (D E : Ω → ExtMetric X) (k : ℝ) : Prop :=
  0 ≤ k ∧ ∀ᵐ ω ∂P, ∀ x y, ENNReal.ofReal k * D ω (x, y) ≤ E ω (x, y)

/-- The optimal upper constant `C`. -/
def optUpper (P : Measure Ω) (D E : Ω → ExtMetric X) : ℝ :=
  sInf {K | UpperConst P D E K}

/-- The optimal lower constant `c*`. -/
def optLower (P : Measure Ω) (D E : Ω → ExtMetric X) : ℝ :=
  sSup {k | LowerConst P D E k}

/-- Every lower constant is at most every upper constant, provided some pair
has `0 < D < ∞` with positive probability. -/
theorem lower_le_upper_of_nondeg {P : Measure Ω} {D E : Ω → ExtMetric X} {k K : ℝ}
    (hnd : ¬ ∀ᵐ ω ∂P, ∀ x y, D ω (x, y) = 0 ∨ D ω (x, y) = ∞)
    (hk : LowerConst P D E k) (hK : UpperConst P D E K) : k ≤ K := by
  have hboth : ∀ᵐ ω ∂P, ∀ x y, ENNReal.ofReal k * D ω (x, y) ≤ E ω (x, y) ∧
      E ω (x, y) ≤ ENNReal.ofReal K * D ω (x, y) := by
    filter_upwards [hk.2, hK.2] with ω h1 h2 x y using ⟨h1 x y, h2 x y⟩
  obtain ⟨ω, hω, hbad⟩ : ∃ ω, (∀ x y, ENNReal.ofReal k * D ω (x, y) ≤ E ω (x, y) ∧
      E ω (x, y) ≤ ENNReal.ofReal K * D ω (x, y)) ∧
      ¬ ∀ x y, D ω (x, y) = 0 ∨ D ω (x, y) = ∞ := by
    by_contra hne
    push Not at hne
    exact hnd (hboth.mono fun ω hω => hne ω hω)
  push Not at hbad
  obtain ⟨x, y, h0, htop⟩ := hbad
  obtain ⟨h1, h2⟩ := hω x y
  have hle : ENNReal.ofReal k * D ω (x, y) ≤ ENNReal.ofReal K * D ω (x, y) := h1.trans h2
  have := (ENNReal.mul_le_mul_iff_left h0 htop).mp hle
  exact (ENNReal.ofReal_le_ofReal_iff hK.1).mp this

/-- SV-18.13: existence, positivity, simultaneity and strict optimality of the
optimal deterministic comparison constants. -/
theorem exists_optimal_comparison_constants {P : Measure Ω} {D E : Ω → ExtMetric X}
    {c₀ C₀ : ℝ} (hc₀ : 0 < c₀) (hlow : LowerConst P D E c₀) (hup : UpperConst P D E C₀)
    (hnd : ¬ ∀ᵐ ω ∂P, ∀ x y, D ω (x, y) = 0 ∨ D ω (x, y) = ∞) :
    0 < optLower P D E ∧ optLower P D E ≤ optUpper P D E ∧
      (∀ᵐ ω ∂P, ∀ x y,
        ENNReal.ofReal (optLower P D E) * D ω (x, y) ≤ E ω (x, y) ∧
          E ω (x, y) ≤ ENNReal.ofReal (optUpper P D E) * D ω (x, y)) ∧
      (∀ K < optUpper P D E, ¬ UpperConst P D E K) ∧
      (∀ k, optLower P D E < k → ¬ LowerConst P D E k) := by
  set c := optLower P D E with hcdef
  set C := optUpper P D E with hCdef
  have hbddA : BddAbove {k | LowerConst P D E k} :=
    ⟨C₀, fun k hk => lower_le_upper_of_nondeg hnd hk hup⟩
  have hbddB : BddBelow {K | UpperConst P D E K} := ⟨0, fun K hK => hK.1⟩
  have hneA : ({k | LowerConst P D E k} : Set ℝ).Nonempty := ⟨c₀, hlow⟩
  have hneB : ({K | UpperConst P D E K} : Set ℝ).Nonempty := ⟨C₀, hup⟩
  have hcpos : 0 < c := lt_of_lt_of_le hc₀ (le_csSup hbddA hlow)
  have hcC : c ≤ C := csSup_le hneA fun k hk => le_csInf hneB fun K hK =>
    lower_le_upper_of_nondeg hnd hk hK
  have hCpos : 0 < C := lt_of_lt_of_le hcpos hcC
  -- countable approximation from above for C
  have hupn : ∀ n : ℕ, ∃ K, UpperConst P D E K ∧ K < C + 1 / ((n : ℝ) + 1) := by
    intro n
    have : C < C + 1 / ((n : ℝ) + 1) := by
      have : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      linarith
    obtain ⟨K, hK, hKlt⟩ := exists_lt_of_csInf_lt hneB this
    exact ⟨K, hK, hKlt⟩
  choose Kn hKn hKnlt using hupn
  have hlown : ∀ n : ℕ, ∃ k, LowerConst P D E k ∧ c - 1 / ((n : ℝ) + 1) < k := by
    intro n
    have : c - 1 / ((n : ℝ) + 1) < c := by
      have : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      linarith
    obtain ⟨k, hk, hklt⟩ := exists_lt_of_lt_csSup hneA this
    exact ⟨k, hk, hklt⟩
  choose kn hkn hknlt using hlown
  have hallU : ∀ᵐ ω ∂P, ∀ n, ∀ x y, E ω (x, y) ≤ ENNReal.ofReal (Kn n) * D ω (x, y) :=
    ae_all_iff.mpr fun n => (hKn n).2
  have hallL : ∀ᵐ ω ∂P, ∀ n, ∀ x y, ENNReal.ofReal (kn n) * D ω (x, y) ≤ E ω (x, y) :=
    ae_all_iff.mpr fun n => (hkn n).2
  have htend : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  refine ⟨hcpos, hcC, ?_, ?_, ?_⟩
  · filter_upwards [hallU, hallL, hlow.2] with ω hU hL h0 x y
    constructor
    · -- lower bound
      by_cases htop : D ω (x, y) = ∞
      · have : E ω (x, y) = ∞ := by
          have h := h0 x y
          rw [htop, ENNReal.mul_top (by simpa using hc₀)] at h
          exact top_le_iff.mp h
        rw [this]; exact le_top
      · have hlim : Tendsto (fun n : ℕ => ENNReal.ofReal (c - 1 / ((n : ℝ) + 1)) * D ω (x, y))
            atTop (𝓝 (ENNReal.ofReal c * D ω (x, y))) := by
          apply ENNReal.Tendsto.mul_const _ (Or.inr htop)
          apply ENNReal.tendsto_ofReal
          simpa using tendsto_const_nhds.sub htend
        refine le_of_tendsto' hlim fun n => ?_
        calc ENNReal.ofReal (c - 1 / ((n : ℝ) + 1)) * D ω (x, y)
            ≤ ENNReal.ofReal (kn n) * D ω (x, y) := by
              gcongr; exact (hknlt n).le
          _ ≤ E ω (x, y) := hL n x y
    · -- upper bound
      by_cases htop : D ω (x, y) = ∞
      · rw [htop, ENNReal.mul_top (by simpa using hCpos)]; exact le_top
      · have hlim : Tendsto (fun n : ℕ => ENNReal.ofReal (C + 1 / ((n : ℝ) + 1)) * D ω (x, y))
            atTop (𝓝 (ENNReal.ofReal C * D ω (x, y))) := by
          apply ENNReal.Tendsto.mul_const _ (Or.inr htop)
          apply ENNReal.tendsto_ofReal
          simpa using tendsto_const_nhds.add htend
        refine ge_of_tendsto' hlim fun n => ?_
        calc E ω (x, y) ≤ ENNReal.ofReal (Kn n) * D ω (x, y) := hU n x y
          _ ≤ ENNReal.ofReal (C + 1 / ((n : ℝ) + 1)) * D ω (x, y) := by
              gcongr; exact (hKnlt n).le
  · intro K hK hKup
    exact absurd (csInf_le hbddB hKup) (not_le.mpr hK)
  · intro k hk hklow
    exact absurd (le_csSup hbddA hklow) (not_le.mpr hk)

end PositiveQMetric

#print axioms PositiveQMetric.lower_le_upper_of_nondeg
#print axioms PositiveQMetric.exists_optimal_comparison_constants
