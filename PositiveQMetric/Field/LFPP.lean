import PositiveQMetric.Field.Mollifier
import HigherDimLQGMetric.Weak.DetLFPPMetric
import HigherDimLFPP.Paths.Measurable
import HigherDimLQGMetric.Sec4.Basic

/-!
# Literal LFPP path infima of (2.7)

Lengths and piecewise `C¹` paths are reused. Unlike `HigherDimLFPP.lfppDistOn`, the constrained
infimum here is extended-valued: the empty family has value infinity. The bridge to the real
library distance explicitly checks that the endpoints can be joined.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace PositiveQMetric

/-- The length integral in (2.7), in extended nonnegative reals. -/
abbrev weightedLength {d : ℕ} (ξ : ℝ) (φ : Space d → ℝ) (P : ℝ → Space d) :=
  HigherDimLQGMetric.lfppLen ξ φ P

/-- The literal infimum over piecewise `C¹` paths in the constraint set. -/
abbrev weightedDistanceIn {d : ℕ} (ξ : ℝ) (φ : Space d → ℝ)
    (U : Set (Space d)) (x y : Space d) : ℝ≥0∞ :=
  HigherDimLQGMetric.fieldDistIn ξ φ U x y

/-- The paper's compact-mollifier LFPP approximant, with its specified constraint. -/
def lfppDistanceIn {d : ℕ} (ξ : ℝ) (ρ : Mollifier d) (ε : Scale)
    (h : Distribution d) (U : Set (Space d)) (x y : Space d) : ℝ≥0∞ :=
  weightedDistanceIn ξ (mollify ρ ε h) U x y

/-- The unconstrained LFPP approximant `D_h^ε(x,y)`. -/
def lfppDistance {d : ℕ} (ξ : ℝ) (ρ : Mollifier d) (ε : Scale)
    (h : Distribution d) (x y : Space d) : ℝ≥0∞ := lfppDistanceIn ξ ρ ε h univ x y

/-- Exact adapter for joined endpoints. -/
theorem weightedDistanceIn_eq_ofReal {d : ℕ} (ξ : ℝ) {φ : Space d → ℝ}
    (hφ : Continuous φ) {U : Set (Space d)} {x y : Space d}
    (hjoin : HigherDimLFPP.PcwJoined U x y) :
    weightedDistanceIn ξ φ U x y = ENNReal.ofReal (HigherDimLFPP.lfppDistOn ξ φ U x y) :=
  HigherDimLQGMetric.fieldDistIn_eq_ofReal hφ hjoin

/-- No path means infinity, including for disconnected or empty constraints. -/
theorem weightedDistanceIn_eq_top {d : ℕ} (ξ : ℝ) (φ : Space d → ℝ)
    {U : Set (Space d)} {x y : Space d} (hjoin : ¬ HigherDimLFPP.PcwJoined U x y) :
    weightedDistanceIn ξ φ U x y = ∞ := HigherDimLQGMetric.fieldDistIn_eq_top hjoin

/-- Increasing the allowed domain decreases the constrained infimum. -/
theorem weightedDistanceIn_anti {d : ℕ} (ξ : ℝ) (φ : Space d → ℝ)
    {U V : Set (Space d)} (hUV : U ⊆ V) (x y : Space d) :
    weightedDistanceIn ξ φ V x y ≤ weightedDistanceIn ξ φ U x y :=
  HigherDimLQGMetric.fieldDistIn_mono hUV

/-- The constraint-free path infimum is precisely the existing extended LFPP distance. -/
theorem weightedDistanceIn_univ {d : ℕ} (ξ : ℝ) {φ : Space d → ℝ} (hφ : Continuous φ)
    (x y : Space d) : weightedDistanceIn ξ φ univ x y = HigherDimLQGMetric.fieldLfppE ξ φ x y := by
  rw [weightedDistanceIn_eq_ofReal ξ hφ
    (HigherDimLFPP.PcwJoined.of_convex convex_univ (mem_univ x) (mem_univ y)),
    HigherDimLQGMetric.fieldLfppE_eq_ofReal_lfppDistOn hφ]

/-- Global distances are finite and continuous in both endpoints. -/
theorem continuous_lfppDistance {d : ℕ} (ξ : ℝ) (ρ : Mollifier d) (ε : Scale)
    (h : Distribution d) : Continuous fun p : Space d × Space d => lfppDistance ξ ρ ε h p.1 p.2 := by
  have heq : (fun p : Space d × Space d => lfppDistance ξ ρ ε h p.1 p.2) =
      fun p => ENNReal.ofReal (HigherDimLQGMetric.fieldLfpp ξ (mollify ρ ε h) p) := by
    funext p
    exact (weightedDistanceIn_univ ξ (continuous_mollify ρ ε h) p.1 p.2).trans
      (HigherDimLQGMetric.fieldLfppE_eq_ofReal_fieldLfpp (continuous_mollify ρ ε h) p.1 p.2)
  rw [heq]
  exact ENNReal.continuous_ofReal.comp (HigherDimLQGMetric.continuous_fieldLfpp
    (continuous_mollify ρ ε h))

/-- Finiteness of the approximants in every open connected domain containing the endpoints. -/
theorem lfppDistanceIn_ne_top {d : ℕ} (ξ : ℝ) (ρ : Mollifier d) (ε : Scale)
    (h : Distribution d) {U : Set (Space d)} (hU : IsOpen U) (hUc : IsPreconnected U)
    {x y : Space d} (hx : x ∈ U) (hy : y ∈ U) : lfppDistanceIn ξ ρ ε h U x y ≠ ∞ := by
  rw [lfppDistanceIn, weightedDistanceIn_eq_ofReal ξ (continuous_mollify ρ ε h)
    (HigherDimLQGMetric.DGZ.pcwJoined_of_isPreconnected hU hUc hx hy)]
  exact ENNReal.ofReal_ne_top

/-- Continuity of internal approximants in both endpoints on an open connected domain. -/
theorem continuousOn_lfppDistanceIn {d : ℕ} (ξ : ℝ) (ρ : Mollifier d) (ε : Scale)
    (h : Distribution d) {U : Set (Space d)} (hU : IsOpen U) (hUc : IsPreconnected U) :
    ContinuousOn (fun p : Space d × Space d => lfppDistanceIn ξ ρ ε h U p.1 p.2) (U ×ˢ U) := by
  have hc := ENNReal.continuous_ofReal.comp_continuousOn
    (HigherDimLQGMetric.DGZ.continuousOn_lfppDistOn hU hUc (continuous_mollify ρ ε h) ξ)
  apply hc.congr
  rintro ⟨x, y⟩ ⟨hx, hy⟩
  exact weightedDistanceIn_eq_ofReal ξ (continuous_mollify ρ ε h)
    (HigherDimLQGMetric.DGZ.pcwJoined_of_isPreconnected hU hUc hx hy)

/-- The global approximant as the existing continuous length metric, with no fallback branch. -/
def lfppMetric {d : ℕ} (ξ : ℝ) (ρ : Mollifier d) (ε : Scale) (h : Distribution d) :
    HigherDimLQGMetric.ContMetric d :=
  HigherDimLQGMetric.fieldLfppMetric ξ (mollifiedField ρ ε h)

theorem lfppMetric_isLength {d : ℕ} (ξ : ℝ) (ρ : Mollifier d) (ε : Scale) (h : Distribution d) :
    (lfppMetric ξ ρ ε h).IsLength :=
  HigherDimLQGMetric.fieldLfppMetric_isLength ξ (mollifiedField ρ ε h)

/-- The bundled metric is the global approximation given by the literal path formula. -/
theorem lfppMetric_edist {d : ℕ} (ξ : ℝ) (ρ : Mollifier d) (ε : Scale)
    (h : Distribution d) (x y : Space d) :
    edist ((lfppMetric ξ ρ ε h).pt x) ((lfppMetric ξ ρ ε h).pt y) =
      lfppDistance ξ ρ ε h x y := by
  rw [lfppMetric, HigherDimLQGMetric.fieldLfppMetric_edist]
  exact (weightedDistanceIn_univ ξ (continuous_mollify ρ ε h) x y).symm

/-- The approximation is a Borel function of the distribution, for any fixed open constraint. -/
theorem measurable_lfppDistanceIn {d : ℕ} (ξ : ℝ) (ρ : Mollifier d) (ε : Scale)
    {U : Set (Space d)} (hU : IsOpen U) (x y : Space d) :
    Measurable fun h : Distribution d => lfppDistanceIn ξ ρ ε h U x y := by
  by_cases hjoin : HigherDimLFPP.PcwJoined U x y
  · have heq : (fun h : Distribution d => lfppDistanceIn ξ ρ ε h U x y) =
        fun h => ENNReal.ofReal (HigherDimLFPP.lfppDistOn ξ (mollify ρ ε h) U x y) := by
      funext h
      exact weightedDistanceIn_eq_ofReal ξ (continuous_mollify ρ ε h) hjoin
    rw [heq]
    exact (HigherDimLFPP.measurable_lfppDistOn
      (fun h => continuous_mollify ρ ε h)
      (fun x => HigherDimLQGMetric.measurable_distOn_apply (mollifierTest ρ ε x)) hU ξ x y).ennreal_ofReal
  · have heq : (fun h : Distribution d => lfppDistanceIn ξ ρ ε h U x y) = fun _ => ∞ := by
      funext h
      exact weightedDistanceIn_eq_top ξ _ hjoin
    rw [heq]
    exact measurable_const

/-- The fixed internal point distance appearing in (2.8). The library's `cube d` is exactly
the paper's `B₂(0)=(-2,2)^d`, and `e₁` is its first coordinate vector. -/
def internalPointDistance {d : ℕ} (ξ : ℝ) (ρ : Mollifier d) (ε : Scale)
    (h : Distribution d) : ℝ := HigherDimLFPP.lfppDistance d ξ (mollify ρ ε h)

theorem lfppDistanceIn_cube_eq {d : ℕ} (ξ : ℝ) (ρ : Mollifier d) (ε : Scale)
    (h : Distribution d) :
    lfppDistanceIn ξ ρ ε h (HigherDimLFPP.cube d) 0 (HigherDimLFPP.e₁ d) =
      ENNReal.ofReal (internalPointDistance ξ ρ ε h) := by
  rw [lfppDistanceIn, weightedDistanceIn_eq_ofReal ξ (continuous_mollify ρ ε h)
    (HigherDimLFPP.pcwJoined_cube d), internalPointDistance,
    HigherDimLFPP.lfppDistance_eq_lfppDistOn]

theorem internalPointDistance_pos {d : ℕ} (hd : 3 ≤ d) (ξ : ℝ) (ρ : Mollifier d)
    (ε : Scale) (h : Distribution d) : 0 < internalPointDistance ξ ρ ε h := by
  rw [internalPointDistance, HigherDimLFPP.lfppDistance_eq_lfppDistOn]
  exact HigherDimLFPP.lfppDistOn_pos (continuous_mollify ρ ε h)
    (Ne.symm (HigherDimLFPP.e₁_ne_zero (by omega))) (HigherDimLFPP.pcwJoined_cube d)

theorem measurable_internalPointDistance {d : ℕ} (ξ : ℝ) (ρ : Mollifier d) (ε : Scale) :
    Measurable (internalPointDistance ξ ρ ε : Distribution d → ℝ) := by
  exact HigherDimLFPP.measurable_lfppDistance (fun h => continuous_mollify ρ ε h)
    (fun x => HigherDimLQGMetric.measurable_distOn_apply (mollifierTest ρ ε x)) ξ

end PositiveQMetric
