import ThickPoints.StatementDefs

/-!
# Step M11: the kernel and the flat vectors (statement)

`StM11` and its words `incl, eT, pt, profile, kern, vec, kVec, gVec, pVec` are those of `SkelRT8.lean`.

Extreme cases. `S > 1`, so `log S > 0` and `log lam > 0`: no division by zero. `lam = S`: `pVec S S u = kVec S (pt u 0)` and the bound is `0`.
The default value `0` of `vec` and of `bandVec` does not occur (`QgVec.lean`). `C` depends on `m` and `S`.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology Set
open PositiveQMetric
open HigherDimLFPP (bandVec)
open scoped ENNReal RealInnerProductSpace ContDiff

namespace ThickPoints.Qg

variable {m : ℕ}

/-- `u ↦ (u,0)`. -/
def incl (m : ℕ) : Space m →L[ℝ] Space (m + 1) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun u => WithLp.toLp 2 (Fin.snoc (α := fun _ => ℝ) (fun i => u i) 0)
      map_add' := fun u v => by ext i; refine Fin.lastCases ?_ (fun j => ?_) i <;> simp
      map_smul' := fun c u => by ext i; refine Fin.lastCases ?_ (fun j => ?_) i <;> simp }

/-- The last unit vector. -/
def eT (m : ℕ) : Space (m + 1) := EuclideanSpace.single (Fin.last m) 1

/-- The point `(u,t)`. -/
def pt (u : Space m) (t : ℝ) : Space (m + 1) := incl m u + t • eT m

/-- `(1 - |x|²)₊⁶`. -/
def profile (d : ℕ) (x : Space d) : ℝ := max 0 (1 - ‖x‖ ^ 2) ^ 6

/-- The kernel `K_d = c_d (1 - |x|²)₊⁶`, of norm one. -/
def kern (d : ℕ) (x : Space d) : ℝ := (√(∫ y, profile d y ^ 2))⁻¹ * profile d x

/-- The vector of a function in `L²(ℝ × ℝ^d)` (`0` if the function is not square integrable). -/
def vec {d : ℕ} (f : ℝ × Space d → ℝ) : WhiteNoiseIndex d := by
  classical
  exact if h : MemLp f 2 volume then h.toLp f else 0

/-- `k_x`: evaluation at `x` of the band with scales `(1/S, 1)`. -/
def kVec {d : ℕ} (S : ℝ) (x : Space d) : WhiteNoiseIndex d := bandVec (kern d) S⁻¹ 1 x

/-- `g_u = ∂_t k_(u,t)` at `t = 0`. -/
def gVec (S : ℝ) (u : Space m) : WhiteNoiseIndex (m + 1) :=
  vec fun p => (Ioo S⁻¹ 1).indicator (fun s => s ^ (-(((m + 1 : ℕ) : ℝ) + 3) / 2) * fderiv ℝ (kern (m + 1)) (s⁻¹ • (pt u 0 - p.2)) (eT m)) p.1

/-- `p^lam_u`: the flat vector with the scale `s` replaced by `s' = s^(log lam/log S)`. -/
def pVec (S lam : ℝ) (u : Space m) : WhiteNoiseIndex (m + 1) :=
  vec fun p => (Ioo S⁻¹ 1).indicator
    (fun s => s ^ (-(1 / 2) : ℝ) * (s ^ (Real.log lam / Real.log S)) ^ (-((m + 1 : ℕ) : ℝ) / 2) * kern (m + 1) ((s ^ (Real.log lam / Real.log S))⁻¹ • (pt u 0 - p.2))) p.1

/-- M11: the kernel and the flat vectors. -/
def StM11 : Prop :=
  (∀ d : ℕ, 1 ≤ d → IsBandKernel (kern d) ∧ ∃ κ : ℝ → ℝ, ContDiff ℝ 5 κ ∧ (∀ q, 1 ≤ q → κ q = 0) ∧ ∀ x, kern d x = κ (‖x‖ ^ 2)) ∧
  ∀ (m : ℕ) (S : ℝ), 1 ≤ m → 1 < S → ∃ σ C : ℝ, 0 < σ ∧
    (∀ u v : Space m, ⟪kVec S (pt u 0), gVec S v⟫ = 0 ∧ ‖gVec S u‖ = σ ∧ ‖gVec S u - gVec S v‖ ≤ C * ‖u - v‖ ∧ (2 < ‖u - v‖ → ⟪gVec S u, gVec S v⟫ = 0)) ∧
    ∀ lam : ℝ, S ≤ lam → lam ≤ 2 * S → ∀ u v : Space m, ‖pVec S lam u - kVec S (pt u 0)‖ ≤ C * Real.log (lam / S) ∧
      ⟪pVec S lam u, pVec S lam v⟫ = Real.log S / Real.log lam * ∫ s in Ioo lam⁻¹ 1, overlap (kern (m + 1)) (s⁻¹ • (pt u 0 - pt v 0)) / s

end ThickPoints.Qg
