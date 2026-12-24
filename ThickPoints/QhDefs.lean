import ThickPoints.StatementDefs

/-! # Step M7: the words and the statement, as in `SkelRT8.lean`. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology Set
open PositiveQMetric
open scoped ENNReal RealInnerProductSpace

namespace ThickPoints.Qh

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

/-- The point `(u,t)`. -/
def pt (u : Space m) (t : ℝ) : Space (m + 1) := incl m u + t • eT m

/-- `χ₀`: smooth, `1` on `[-1,1]`, `0` outside `(-2,2)`. -/
def cutoff : ContDiffBump (0 : ℝ) := ⟨1, 2, one_pos, one_lt_two⟩

/-- The motion `(u,t) ↦ (u,t) + χ₀(t)(τ(u) - t(∇w(u) + γ(u)), w(u) + tκ(u))`. -/
def move (w : Space m → ℝ) (τ γ : Space m → Space m) (κ : Space m → ℝ) (y : Space (m + 1)) : Space (m + 1) :=
  y + cutoff (ver m y) • pt (τ (hor m y) - ver m y • (gradient w (hor m y) + γ (hor m y))) (w (hor m y) + ver m y * κ (hor m y))

/-- `Ψ⁺(y) = S Ψ(Φ(y/lam))`. -/
def next (S lam : ℝ) (Ψ Φ : Space (m + 1) → Space (m + 1)) (y : Space (m + 1)) : Space (m + 1) := S • Ψ (Φ (lam⁻¹ • y))

/-- `𝒢(u) = DΨ(u,0)ᵀ DΨ(u,0)`. -/
def metric (Ψ : Space (m + 1) → Space (m + 1)) (u : Space m) : Space (m + 1) →L[ℝ] Space (m + 1) :=
  (ContinuousLinearMap.adjoint (fderiv ℝ Ψ (pt u 0))).comp (fderiv ℝ Ψ (pt u 0))

/-- `Ψ` is a diffeomorphism of `ℝ^(m+1)`, with second and third derivatives at most `H` for `|t| ≤ 4`, second `t`-derivative at most `b` there, metric on `t = 0` within `e` of the identity, with derivative at most `e'`. -/
structure Frame (Ψ : Space (m + 1) → Space (m + 1)) (H e e' b : ℝ) : Prop where
  smooth : ContDiff ℝ 3 Ψ
  bij : Function.Bijective Ψ
  inv : ∀ y, (fderiv ℝ Ψ y).det ≠ 0
  d2 : ∀ y, |ver m y| ≤ 4 → ‖iteratedFDeriv ℝ 2 Ψ y‖ ≤ H
  d3 : ∀ y, |ver m y| ≤ 4 → ‖iteratedFDeriv ℝ 3 Ψ y‖ ≤ H
  dtt : ∀ y, |ver m y| ≤ 4 → ‖iteratedFDeriv ℝ 2 Ψ y fun _ => eT m‖ ≤ b
  met : ∀ u, ‖metric Ψ u - 1‖ ≤ e
  dmet : ∀ u, ‖fderiv ℝ (metric Ψ) u‖ ≤ e'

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

/-- M7: one step of the frame. -/
def StM7 : Prop :=
  ∀ (m : ℕ) (W : ℝ), 1 ≤ m → 1 ≤ W → ∃ C : ℝ, 1 ≤ C ∧ ∀ (ω S lam H e e' b : ℝ) (w : Space m → ℝ) (τ γ : Space m → Space m) (κ : Space m → ℝ) (Ψ : Space (m + 1) → Space (m + 1)),
    0 < ω → C * ω ≤ 1 → 8 ≤ S → S ≤ lam → lam ≤ 2 * S → H ≤ 1 → e ≤ 1 → e' ≤ 1 → b ≤ 1 → MoveBound w τ γ κ W ω → Frame Ψ H e e' b →
      (∀ y, ‖move w τ γ κ y - y‖ ≤ C * ω ∧ ‖fderiv ℝ (move w τ γ κ) y - 1‖ ≤ C * ω) ∧ Function.Bijective (move w τ γ κ) ∧
      (∃ e₁, Frame (next S lam Ψ (move w τ γ κ)) ((4 * H + C * ω) / S) e₁ ((2 * e' + C * (ω * H + ω ^ 2 + ω * e)) / S) ((b + C * ω * H) / S)) ∧
      ∀ u, ‖(lam / S) ^ 2 • metric (next S lam Ψ (move w τ γ κ)) (lam • u) - metric Ψ u - delta w τ γ κ u‖ ≤ C * (ω * H + ω * e + ω ^ 2 * e' + ω ^ 3)

end ThickPoints.Qh
