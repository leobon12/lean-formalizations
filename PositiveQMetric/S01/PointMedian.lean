import PositiveQMetric.S01.Approximation
import PositiveQMetric.S01.MollifierSmooth
import PositiveQMetric.Field.Internal
import PositiveQMetric.Field.Exponent
import PositiveQMetric.Field.ExponentBounds
import PositiveQMetric.Assembly.Vocab

/-!
# The mollified approximation (2.7), the point median (2.8) and the upper exponent (2.9)

SV-01.17–SV-01.18; paper text lines 352–369 (PDF p. 7).

Everything is F-0's vocabulary: `lfppDistanceIn` is the literal extended path infimum (2.7)
(`∞` when no admissible path exists), `internalPointDistance` the reference variable in the open
cube `B₂(0) = (-2,2)^d`, `internalPointMedian` its lower median (2.8), and `upperExponent` the
literal upper limit (2.9). This module states SV-01.17–.18 in the source's form and bridges the
assembly vocabulary `Assembly.a`, `Assembly.Q` to these objects.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal

namespace PositiveQMetric.S01

/-- SV-01.17: properties of the constrained mollified approximation, for every distribution,
scale and constraint. (a) The mollified field `x ↦ g(ρ_{ε,x})` is smooth (`MollifierSmooth`),
in particular continuous. (b) For a Euclidean-open
connected `U` and `x, y ∈ U` the distance is finite, and positive for distinct endpoints.
(c) For open `U` it is the actual internal length distance of the global continuous path
metric (V-0/`ContMetric` internal metric), with no connectedness assumption. (d) For fixed
open `U, x, y` it is a Borel function of the distribution. (e) Two continuous log-densities
that differ by at most `M` on `U` give distances comparable by `exp(|ξ| M)` both ways,
including infinite values. -/
theorem sv01_17_approximation {d : ℕ} (ξ : ℝ) (ρ : Mollifier d) (ε : Scale) :
    (∀ g : Distribution d, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (mollify ρ ε g) ∧
      Continuous (mollify ρ ε g)) ∧
    (∀ (g : Distribution d) (U : Set (Space d)), IsOpen U → IsPreconnected U →
      ∀ x y, x ∈ U → y ∈ U → lfppDistanceIn ξ ρ ε g U x y ≠ ⊤ ∧
        (x ≠ y → 0 < lfppDistanceIn ξ ρ ε g U x y)) ∧
    (∀ (g : Distribution d) (U : Set (Space d)), IsOpen U → ∀ x y,
      lfppDistanceIn ξ ρ ε g U x y = (lfppMetric ξ ρ ε g).internal U x y) ∧
    (∀ (U : Set (Space d)), IsOpen U → ∀ x y,
      Measurable fun g : Distribution d => lfppDistanceIn ξ ρ ε g U x y) ∧
    (∀ (φ ψ : Space d → ℝ) (U : Set (Space d)) (x y : Space d) (M : ℝ),
      (∀ z ∈ U, |φ z - ψ z| ≤ M) →
      weightedDistanceIn ξ φ U x y ≤
          ENNReal.ofReal (Real.exp (|ξ| * M)) * weightedDistanceIn ξ ψ U x y ∧
        weightedDistanceIn ξ ψ U x y ≤
          ENNReal.ofReal (Real.exp (|ξ| * M)) * weightedDistanceIn ξ φ U x y) := by
  refine ⟨fun g => ⟨sv01_17_contDiff_mollify ρ ε g, continuous_mollify ρ ε g⟩,
    fun g U hU hUc x y hx hy =>
    ⟨lfppDistanceIn_ne_top ξ ρ ε g hU hUc hx hy,
      fun hxy => (lfppDistanceIn_pos_lt_top ξ ρ ε g hU hUc hx hy hxy).1⟩,
    fun g U hU x y => lfppDistanceIn_eq_internal ξ ρ ε g hU x y,
    fun U hU x y => measurable_lfppDistanceIn ξ ρ ε hU x y,
    fun φ ψ U x y M hM => weightedDistanceIn_log_comparison ξ φ ψ U x y hM⟩

/-- SV-01.18, first part: for every positive scale the reference variable
`Z_ε = D_h^ε(0, e₁; B₂(0))` is a Borel function of the field, positive and finite at every
field, and its extended value is the real one; its lower median `a_ε` is a positive real,
characterized as the least `m` with `P(Z_ε ≤ m) ≥ 1/2`. -/
theorem sv01_18_pointMedian (d : Dimension) (ξ : ℝ) (ρ : Mollifier d.1) (ε : Scale) :
    Measurable (internalPointDistance ξ ρ ε : Distribution d.1 → ℝ) ∧
    (∀ g : Distribution d.1, 0 < internalPointDistance ξ ρ ε g ∧
      lfppDistanceIn ξ ρ ε g (HigherDimLFPP.cube d.1) 0 (HigherDimLFPP.e₁ d.1) =
        ENNReal.ofReal (internalPointDistance ξ ρ ε g)) ∧
    0 < internalPointMedian d ξ ρ ε ∧
    ∀ m : ℝ, internalPointMedian d ξ ρ ε ≤ m ↔
      (2 : ℝ≥0∞)⁻¹ ≤ wholeSpaceLaw d {g | internalPointDistance ξ ρ ε g ≤ m} :=
  ⟨measurable_internalPointDistance ξ ρ ε, fun g =>
    ⟨internalPointDistance_pos d.2 ξ ρ ε g, lfppDistanceIn_cube_eq ξ ρ ε g⟩,
    pointMedian_characterization d ξ ρ ε⟩

/-- SV-01.18, logarithmic bound: there are `C` and `ε₀ ∈ (0,1)`, depending on `d, ρ, ξ` (and
not on the kernel, the field law being unique), such that `|log a_ε| ≤ C (1 + log(1/ε))` for
every `0 < ε < ε₀`. -/
theorem sv01_18_log_bound (d : Dimension) (ξ : ℝ) (ρ : Mollifier d.1) :
    ∃ C ε₀ : ℝ, 0 ≤ C ∧ 0 < ε₀ ∧ ε₀ < 1 ∧ ∀ ε : Scale, ε.1 < ε₀ →
      |Real.log (internalPointMedian d ξ ρ ε)| ≤ C * (1 + Real.log (1 / ε.1)) := by
  obtain ⟨A, ε₀, hA, hε₀, hε₀1, hb⟩ := exists_internalPointMedian_log_bounds d ρ
  refine ⟨|ξ| * A, ε₀, by positivity, hε₀, hε₀1, fun ε hε => ?_⟩
  refine (hb ξ ε hε.le).trans ?_
  have hlog : 0 ≤ Real.log (1 / ε.1) :=
    Real.log_nonneg ((one_le_div ε.2).2 (hε.le.trans hε₀1.le))
  nlinarith [abs_nonneg ξ, hA.le, mul_nonneg (abs_nonneg ξ) hA.le]

/-- SV-01.18, the upper exponent (2.9): the upper limit of `log a_ε / log(1/ε)` as `ε ↓ 0` is
a finite real number, so `Q(ξ)` is a real number with explicit two-sided bounds, defined
exactly by (2.9) (as an extended-real upper limit, it is not `±∞`). No `Q > 0` is used. -/
theorem sv01_18_upperExponent (d : Dimension) (ρ : Mollifier d.1) :
    (∀ ξ : PositiveCoupling,
      (upperExponent d ξ ρ : EReal) = (1 / ξ.1 : ℝ) *
        (1 + Filter.limsup (fun ε => (normalizerLogRatio d ξ.1 ρ ε : EReal)) smallScale) ∧
      Filter.limsup (fun ε => (normalizerLogRatio d ξ.1 ρ ε : EReal)) smallScale ≠ ⊤ ∧
      Filter.limsup (fun ε => (normalizerLogRatio d ξ.1 ρ ε : EReal)) smallScale ≠ ⊥) ∧
    ∃ A : ℝ, 0 < A ∧ ∀ ξ : PositiveCoupling,
      1 / ξ.1 - A ≤ upperExponent d ξ ρ ∧ upperExponent d ξ ρ ≤ 1 / ξ.1 + A :=
  ⟨fun ξ => ⟨upperExponent_source_formula d ξ ρ, normalizerLogRatio_limsup_finite d ξ.1 ρ⟩,
    exists_upperExponent_bounds d ρ⟩

/-- The assembly normalizer `Assembly.a p ε` is F-0's internal point median. -/
theorem assembly_a_eq (p : Assembly.Parameters) (ε : Scale) :
    Assembly.a p ε = internalPointMedian ⟨p.d, p.dimension⟩ p.ξ.1 p.ρ ε := rfl

/-- The assembly scale filter is F-0's `ε ↓ 0` filter. -/
theorem assembly_smallScales_eq : Assembly.smallScales = smallScale :=
  smallScale_eq_comap_nhds.symm

/-- The assembly exponent `Assembly.Q p` is the source upper exponent (2.9). -/
theorem assembly_Q_eq (p : Assembly.Parameters) :
    Assembly.Q p = upperExponent ⟨p.d, p.dimension⟩ p.ξ p.ρ := by
  change p.ξ.1⁻¹ * (1 + limsup (fun ε : Scale => Real.log (Assembly.a p ε) /
      Real.log (1 / ε.1)) Assembly.smallScales) =
    (1 / p.ξ.1) * (1 + Filter.limsup (normalizerLogRatio ⟨p.d, p.dimension⟩ p.ξ.1 p.ρ)
      smallScale)
  rw [assembly_smallScales_eq, one_div]
  rfl

#print axioms sv01_17_approximation
#print axioms sv01_18_pointMedian
#print axioms sv01_18_log_bound
#print axioms sv01_18_upperExponent
#print axioms assembly_Q_eq

end PositiveQMetric.S01
