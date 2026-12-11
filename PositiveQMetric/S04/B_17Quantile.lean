import PositiveQMetric.S04.B_Inputs
import PositiveQMetric.S06.MomentLower

/-!
# High point quantiles from the finite moment maximum

SV-04.17, the last paragraph of Lemma 4.5 (paper lines 1173--1178).
The maximum is literally the one in (4.11), with arbitrary real moment order
`p > 0`. The reused quantile/moment inequality does not require `p ≥ 1`.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set

namespace PositiveQMetric

/-- The finite maximum `A_n` of (4.11). Triples record `(x,y,U)`; the
buffered family and its reference member are supplied by the caller.
Only joined source geometries are used, so `lfppDistOn` has its usual value.
-/
def s04PointMomentMaximum {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (ξ : ℝ) (Y : ℕ → Ω → C(Space d, ℝ)) (p : ℝ)
    (G : Finset (Space d × Space d × Set (Space d))) (hG : G.Nonempty) (n : ℕ) : ℝ :=
  G.sup' hG fun g =>
    (∫ ω, (HigherDimLFPP.lfppDistOn ξ (Y n ω) g.2.2 g.1 g.2.1) ^ p ∂P) ^ (1 / p)

/-- A reference member is below the literal finite maximum. -/
theorem s04_reference_moment_le_maximum {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (ξ : ℝ) (Y : ℕ → Ω → C(Space d, ℝ)) (p : ℝ)
    (G : Finset (Space d × Space d × Set (Space d))) (hG : G.Nonempty)
    (href : (0, HigherDimLFPP.e₁ d, HigherDimLFPP.cube d) ∈ G) (n : ℕ) :
    (∫ ω, pointDistance ξ Y n ω ^ p ∂P) ^ (1 / p) ≤
      s04PointMomentMaximum P ξ Y p G hG n := by
  exact Finset.le_sup' (fun g : Space d × Space d × Set (Space d) =>
    (∫ ω, (HigherDimLFPP.lfppDistOn ξ (Y n ω) g.2.2 g.1 g.2.1) ^ p ∂P) ^ (1 / p)) href

/-- The high-quantile bound needed to rerun Proposition 3.3. Its only
unfinished local predecessor is the named SV-04.15 input.
-/
theorem s04_pointQuantile_le_momentMaximum {d : ℕ} (hd : 3 ≤ d)
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (ξ Q : ℝ) (Y : ℕ → Ω → C(Space d, ℝ)) (hY : ∀ n, Measurable (Y n))
    (G : Finset (Space d × Space d × Set (Space d))) (hG : G.Nonempty)
    (href : (0, HigherDimLFPP.e₁ d, HigherDimLFPP.cube d) ∈ G)
    (hmom : SV04PointMomentsInput P ξ Q Y G)
    {p : ℝ} (hp : 0 < p) (hpQ : p < 2 * Q / ξ)
    {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (n : ℕ) :
    pointQuantile P Y ξ q n ≤ ((1 - q) ^ (1 / p))⁻¹ *
      s04PointMomentMaximum P ξ Y p G hG n := by
  obtain ⟨_, _, hbound⟩ := hmom p hp hpQ 1 zero_lt_one
  have hfinite : Integrable (fun ω => pointDistance ξ Y n ω ^ p) P :=
    (hbound n _ href).1
  have hqpos := point_quantile_pos hd P Y hY ξ q hq0 hq1 n
  have h := s06_momentRoot_ge_lowerQuantile
    (measurable_pointDistance ξ Y hY n).aemeasurable
    (Filter.Eventually.of_forall fun ω => (pointDistance_pos hd ξ Y n ω).le)
    hp hq0 hq1 hqpos rfl hfinite
  have hc : 0 < (1 - q) ^ (1 / p) := Real.rpow_pos_of_pos (sub_pos.mpr hq1) _
  have hh := h.trans (s04_reference_moment_le_maximum P ξ Y p G hG href n)
  exact (le_div_iff₀ hc).mpr (by simpa only [mul_comm] using hh) |>.trans_eq (by ring)

/-- Positivity of every `A_n` follows from the positive reference quantile. -/
theorem s04_pointMomentMaximum_pos {d : ℕ} (hd : 3 ≤ d)
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (ξ Q : ℝ) (Y : ℕ → Ω → C(Space d, ℝ)) (hY : ∀ n, Measurable (Y n))
    (G : Finset (Space d × Space d × Set (Space d))) (hG : G.Nonempty)
    (href : (0, HigherDimLFPP.e₁ d, HigherDimLFPP.cube d) ∈ G)
    (hmom : SV04PointMomentsInput P ξ Q Y G)
    {p : ℝ} (hp : 0 < p) (hpQ : p < 2 * Q / ξ) (n : ℕ) :
    0 < s04PointMomentMaximum P ξ Y p G hG n := by
  have h := s04_pointQuantile_le_momentMaximum hd P ξ Q Y hY G hG href hmom hp hpQ
    (q := 1 / 2) (by norm_num) (by norm_num) n
  have hq := point_quantile_pos hd P Y hY ξ (1 / 2) (by norm_num) (by norm_num) n
  have hprod := hq.trans_le h
  exact pos_of_mul_pos_right hprod (by positivity)

end PositiveQMetric

#print axioms PositiveQMetric.s04_pointQuantile_le_momentMaximum
#print axioms PositiveQMetric.s04_pointMomentMaximum_pos
