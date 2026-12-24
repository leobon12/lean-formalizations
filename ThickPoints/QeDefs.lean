import ThickPoints.StatementDefs
import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.Calculus.ContDiff.Bounds

/-! Step M8: the statement and its words, as in `SkelRT8.lean`, and the statement `StM1` which it uses. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology Set
open PositiveQMetric
open scoped ENNReal RealInnerProductSpace

namespace ThickPoints.Qe

variable {m : ℕ}

/-- The exponent `∞` of smooth functions. -/
abbrev sm : WithTop ℕ∞ := ((⊤ : ℕ∞) : WithTop ℕ∞)

/-- `u ↦ (u,0)`. -/
def incl (m : ℕ) : Space m →L[ℝ] Space (m + 1) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun u => WithLp.toLp 2 (Fin.snoc (α := fun _ => ℝ) (fun i => u i) 0)
      map_add' := fun u v => by ext i; refine Fin.lastCases ?_ (fun j => ?_) i <;> simp
      map_smul' := fun c u => by ext i; refine Fin.lastCases ?_ (fun j => ?_) i <;> simp }

/-- `(u,t) ↦ u`. -/
def hor (m : ℕ) : Space (m + 1) →L[ℝ] Space m :=
  LinearMap.toContinuousLinearMap
    { toFun := fun y => WithLp.toLp 2 fun i => y i.castSucc
      map_add' := fun u v => by ext i; simp
      map_smul' := fun c u => by ext i; simp }

/-- `(u,t) ↦ t`. -/
def ver (m : ℕ) : Space (m + 1) →L[ℝ] ℝ := EuclideanSpace.proj (Fin.last m)

/-- The last unit vector. -/
def eT (m : ℕ) : Space (m + 1) := EuclideanSpace.single (Fin.last m) 1

/-- The second-order change of the metric: blocks `Dτ + (Dτ)ᵀ + ∇w∇wᵀ`, `-γ`, `2κ + |∇w|²`; it is `B + Bᵀ + AᵀA`. -/
def delta (w : Space m → ℝ) (τ γ : Space m → Space m) (κ : Space m → ℝ) (u : Space m) : Space (m + 1) →L[ℝ] Space (m + 1) :=
  let B := (incl m).comp ((fderiv ℝ τ u).comp (hor m)) - (ver m).smulRight (incl m (γ u)) + κ u • (ver m).smulRight (eT m)
  let A := ((innerSL ℝ (gradient w u)).comp (hor m)).smulRight (eT m) - (ver m).smulRight (incl m (gradient w u))
  B + ContinuousLinearMap.adjoint B + (ContinuousLinearMap.adjoint A).comp A

/-- `f` is smooth and `‖D^j f‖ ≤ B` for `j ≤ k`. -/
def CkBound {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] (k : ℕ) (f : E → F) (B : ℝ) : Prop :=
  ContDiff ℝ sm f ∧ ∀ j ≤ k, ∀ x, ‖iteratedFDeriv ℝ j f x‖ ≤ B

/-- The four parts of a motion of size `ω`. -/
def MoveBound (w : Space m → ℝ) (τ γ : Space m → Space m) (κ : Space m → ℝ) (W ω : ℝ) : Prop :=
  CkBound 4 w (W * ω) ∧ CkBound 4 τ (W * ω ^ 2) ∧ CkBound 4 γ (W * ω ^ 2) ∧ CkBound 4 κ (W * ω ^ 2)

/-- M1: corrugation. -/
def StM1 : Prop :=
  ∀ m : ℕ, 1 ≤ m → ∀ (B : ℕ → ℝ) (ε : ℝ), 0 < ε → ∃ W : ℝ, ∀ N : Space m → Space m →L[ℝ] Space m, ContDiff ℝ sm N → (∀ u, ContinuousLinearMap.adjoint (N u) = N u) → (∀ u, ‖N u‖ ≤ 1) →
    (∀ j, 1 ≤ j → ∀ u, ‖iteratedFDeriv ℝ j N u‖ ≤ B j) →
    ∃ (w : Space m → ℝ) (τ : Space m → Space m), CkBound 5 w W ∧ CkBound 5 τ W ∧
      ∀ u, ‖(innerSL ℝ (gradient w u)).smulRight (gradient w u) + fderiv ℝ τ u + ContinuousLinearMap.adjoint (fderiv ℝ τ u) + N u - (4 * (m : ℝ)) • (1 : Space m →L[ℝ] Space m)‖ ≤ ε

/-- M8: the motion which restores the metric. -/
def StM8 : Prop :=
  ∀ m : ℕ, 1 ≤ m → ∃ W : ℝ, ∀ (η : ℝ) (G : Space m → Space (m + 1) →L[ℝ] Space (m + 1)), 0 < η → η ≤ 1 → ContDiff ℝ 1 G → (∀ u, ContinuousLinearMap.adjoint (G u) = G u) →
    (∀ u, ‖G u - (1 - 4 * m * η ^ 2 : ℝ) • (1 : Space (m + 1) →L[ℝ] Space (m + 1))‖ ≤ η ^ 2) → (∀ u, ‖fderiv ℝ G u‖ ≤ η ^ 2) →
    ∃ (w : Space m → ℝ) (τ γ : Space m → Space m) (κ : Space m → ℝ), MoveBound w τ γ κ W η ∧ ∀ u, ‖G u - 1 + delta w τ γ κ u‖ ≤ η ^ 2 / 8

end ThickPoints.Qe
