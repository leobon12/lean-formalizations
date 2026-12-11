import PositiveQMetric.Metric.Weighted
import PositiveQMetric.Metric.LowerSemicontinuous

/-! # The paper's ambient-continuous positive weights

The raw arclength formula is a literal nonnegative `lintegral` over finite
unit-speed metric curves. On arbitrary ambient carriers it is a total integral
extension; continuity of the metric-to-ambient identity makes the integrand
continuous and gives the ordinary source arclength integral. The proved
comparison with the Darboux construction, and the resulting metric bundle, use
continuity of the metric-to-ambient identity. For a Euclidean LSC metric that
continuity follows from `LSCMetric.continuous_val_of_bounded_balls`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal

namespace PositiveQMetric

/-- A positive continuous function, with continuity in the ambient topology. -/
structure PositiveWeight (α : Type*) [TopologicalSpace α] where
  toContinuousMap : C(α, ℝ)
  pos : ∀ x, 0 < toContinuousMap x

namespace PositiveWeight
variable {α : Type*} [TopologicalSpace α]
instance : CoeFun (PositiveWeight α) (fun _ => α → ℝ) := ⟨fun w => w.toContinuousMap⟩

theorem continuous (w : PositiveWeight α) : Continuous w := w.toContinuousMap.continuous

/-- The Weyl weight `e^{ξf}`. No sign restriction on `ξ` is needed for positivity. -/
def exp (ξ : ℝ) (f : C(α, ℝ)) : PositiveWeight α where
  toContinuousMap := ⟨fun x => Real.exp (ξ * f x), by fun_prop⟩
  pos _ := Real.exp_pos _

@[simp] theorem exp_apply (ξ : ℝ) (f : C(α, ℝ)) (x : α) :
    exp ξ f x = Real.exp (ξ * f x) := rfl

end PositiveWeight

namespace ExtMetric
variable {α : Type*} [TopologicalSpace α]

/-- The paper's weighted distance on `U`: minimize the integral of a positive
continuous weight against `D`-arclength on finite rectifiable paths. This is the
literal `lintegral` extension; under `Continuous D.val` the integrands are
continuous and `weightedArclengthOn_eq` supplies its source characterization.
The empty infimum is infinity. Its point carrier is exactly `U × U`. -/
def weightedArclengthOn (D : ExtMetric α) (w : PositiveWeight α) (U : Set α)
    (p : U × U) : ℝ≥0∞ :=
  ⨅ (L : ℝ) (P : ℝ → D.Space) (_ : 0 ≤ L) (_ : ContinuousOn P (Icc 0 L))
    (_ : HasUnitSpeedOn P (Icc 0 L)) (_ : P 0 = D.pt p.1) (_ : P L = D.pt p.2)
    (_ : ∀ t ∈ Icc 0 L, P t ∈ D.pt '' U),
      ∫⁻ t in Icc 0 L, ENNReal.ofReal (w (D.val (P t)))

/-- The global literal weighted-arclength distance `w · D`. -/
def weightedArclength (D : ExtMetric α) (w : PositiveWeight α) (p : α × α) : ℝ≥0∞ :=
  D.weightedArclengthOn w univ (⟨p.1, mem_univ _⟩, ⟨p.2, mem_univ _⟩)

/-- The Weyl perturbation in (1.3), defined by the source arclength formula. -/
def weylScale (D : ExtMetric α) (ξ : ℝ) (f : C(α, ℝ)) : α × α → ℝ≥0∞ :=
  D.weightedArclength (PositiveWeight.exp ξ f)

/-- Exact integral/Darboux bridge when ambient-continuous weights are continuous
in the metric topology. -/
theorem weightedArclengthOn_eq (D : ExtMetric α) (hD : Continuous D.val)
    (w : PositiveWeight α) (U : Set α) (p : U × U) :
    D.weightedArclengthOn w U p = D.weightedDistOn w U (p.1, p.2) :=
  (D.weightedDistOn_eq_iInf_unitSpeed w U (w.continuous.comp hD).continuousOn
    (fun x _ => w.pos x) p.1 p.2).symm

theorem weightedArclength_eq (D : ExtMetric α) (hD : Continuous D.val)
    (w : PositiveWeight α) (p : α × α) :
    D.weightedArclength w p = D.weightedDistOn w univ p :=
  D.weightedArclengthOn_eq hD w univ _

/-- The weighted metric bundle for an ambient-continuous positive weight. -/
def weightedMetric (D : ExtMetric α) (hD : Continuous D.val) (w : PositiveWeight α) :
    ExtMetric α := D.weighted w (w.continuous.comp hD) w.pos

theorem weightedMetric_apply (D : ExtMetric α) (hD : Continuous D.val)
    (w : PositiveWeight α) (p : α × α) :
    D.weightedMetric hD w p = D.weightedArclength w p :=
  (D.weightedArclength_eq hD w p).symm

theorem weightedMetric_isLength (D : ExtMetric α) (hD : Continuous D.val)
    (w : PositiveWeight α) : (D.weightedMetric hD w).IsLength :=
  D.weighted_isLength w (w.continuous.comp hD) w.pos

theorem weightedMetric_internal (D : ExtMetric α) (hD : Continuous D.val)
    (w : PositiveWeight α) (U : Set α) (p : U × U) :
    (D.weightedMetric hD w).internal U p = D.weightedArclengthOn w U p :=
  (D.internal_weighted w (w.continuous.comp hD) w.pos U p.1 p.2).trans
    (D.weightedArclengthOn_eq hD w U p).symm

/-- Local exponential bounds for the actual weighted internal metric. The
constants are genuine bounds on `U`, without real-infimum junk values. -/
theorem weyl_internal_bounds (D : ExtMetric α) (hD : Continuous D.val)
    (ξ : ℝ) (f : C(α, ℝ)) (U : Set α) {a b : ℝ}
    (hlo : ∀ x ∈ U, a ≤ ξ * f x) (hhi : ∀ x ∈ U, ξ * f x ≤ b) (x y : U) :
    ENNReal.ofReal (Real.exp a) * D.internal U (x, y) ≤
        (D.weightedMetric hD (PositiveWeight.exp ξ f)).internal U (x, y) ∧
      (D.weightedMetric hD (PositiveWeight.exp ξ f)).internal U (x, y) ≤
        ENNReal.ofReal (Real.exp b) * D.internal U (x, y) := by
  rw [weightedMetric, D.internal_weighted]
  exact D.weightedDistOn_exp_bounds ξ f U hlo hhi x y

/-- The displayed infimum/supremum form when the extrema are finite. The
boundedness hypotheses are required to interpret real `sInf`/`sSup` faithfully;
infinite metric distances remain allowed. -/
theorem weyl_internal_inf_sup (D : ExtMetric α) (hD : Continuous D.val)
    {ξ : ℝ} (hξ : 0 ≤ ξ) (f : C(α, ℝ)) (U : Set α)
    (hbelow : BddBelow (f '' U)) (habove : BddAbove (f '' U)) (x y : U) :
    ENNReal.ofReal (Real.exp (ξ * sInf (f '' U))) * D.internal U (x, y) ≤
        (D.weightedMetric hD (PositiveWeight.exp ξ f)).internal U (x, y) ∧
      (D.weightedMetric hD (PositiveWeight.exp ξ f)).internal U (x, y) ≤
        ENNReal.ofReal (Real.exp (ξ * sSup (f '' U))) * D.internal U (x, y) :=
  D.weyl_internal_bounds hD ξ f U
    (fun z hz => mul_le_mul_of_nonneg_left (csInf_le hbelow ⟨z, hz, rfl⟩) hξ)
    (fun z hz => mul_le_mul_of_nonneg_left (le_csSup habove ⟨z, hz, rfl⟩) hξ) x y

end ExtMetric
end PositiveQMetric
