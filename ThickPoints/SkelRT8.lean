import ThickPoints.SkelRT4

/-! Sections 12, 13, 14: the exact statements of the steps M1 to M20, except M13, which is `Qk.StM13w` in `QkDefs.lean`. The proofs are listed in `JnInputs.lean`. M1 to M6, M8, M12 need Mathlib and the library's white noise only.
A point of `ℝ^(m+1)` is `pt u t`, `u ∈ ℝ^m`, `t ∈ ℝ`; norms of linear maps are operator norms. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology Set
open PositiveQMetric
open HigherDimLFPP (bandVec)
open scoped ENNReal RealInnerProductSpace

namespace ThickPoints.RT8

/-! ### Words -/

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

/-- `ξ` is an isonormal process of the Hilbert space `E`. -/
structure Isonormal {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (ξ : E → Ω → ℝ) : Prop where
  measurable : ∀ f, Measurable (ξ f)
  hasLaw : ∀ {ι : Type} [Fintype ι] (f : ι → E) (c : ι → ℝ), HasLaw (fun ω => ∑ i, c i * ξ (f i) ω) (gaussianReal 0 (‖∑ i, c i • f i‖ ^ 2).toNNReal) P

/-- `(X_i)` is a centered Gaussian family with covariance `C`. -/
def IsGaussianFamily {ι Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (X : ι → Ω → ℝ) (C : ι → ι → ℝ) : Prop :=
  (∀ i, Measurable (X i)) ∧ ∀ (F : Finset ι) (c : ι → ℝ), HasLaw (fun ω => ∑ i ∈ F, c i * X i ω) (gaussianReal 0 (∑ i ∈ F, ∑ j ∈ F, c i * c j * C i j).toNNReal) P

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

/-- `U` is the pull-back `(Uf)(s,y) = |det DΨ(y)|^(1/2) f(s,Ψ(y))`. -/
def IsPull {d : ℕ} (Ψ : Space d → Space d) (U : WhiteNoiseIndex d →ₗᵢ[ℝ] WhiteNoiseIndex d) : Prop :=
  ∀ f : WhiteNoiseIndex d, (U f : ℝ × Space d → ℝ) =ᵐ[volume] fun p => √|(fderiv ℝ Ψ p.2).det| * f (p.1, Ψ p.2)

/-- `e` is a displacement of size `A η`, with tangential part `A η²`. -/
def Small (A η : ℝ) (e : Space (m + 1)) : Prop := |ver m e| ≤ A * η ∧ ‖hor m e‖ ≤ A * η ^ 2

/-- Step `l` is a reveal. -/
def IsReveal (K g l : ℕ) : Prop := l % K + g + 2 ≤ K
/-- Step `l` is a correction. -/
def IsCorr (K l : ℕ) : Prop := l % K + 1 = K

/-- The surfaces `Ψ_l` and motions `Φ_l` for given displacement functions `Y_l`: recursion, frames, and the three kinds of steps. -/
structure Surf (S lam θ η C : ℝ) (K g : ℕ) (Y : ℕ → Space m → ℝ) (Ψ Φ : ℕ → Space (m + 1) → Space (m + 1)) : Prop where
  zero : Ψ 0 = id
  succ : ∀ l, Ψ (l + 1) = next S lam (Ψ l) (Φ l)
  frame : ∀ l, Frame (Ψ l) (2 * η) (C * η ^ 2) (η ^ 2) (C * η ^ 2)
  reveal : ∀ l, IsReveal K g l → Φ l = move (fun u => θ * Y l u) 0 0 0
  corr : ∀ l, IsCorr K l → ∃ (w : Space m → ℝ) (τ γ : Space m → Space m) (κ : Space m → ℝ), MoveBound w τ γ κ C η ∧ Φ l = move w τ γ κ
  idle : ∀ l, ¬ IsReveal K g l → ¬ IsCorr K l → Φ l = id

/-- `|Y_l| ≤ 1` and derivatives at most `C_Y`. -/
def Admissible (CY : ℝ) (Y : ℕ → Space m → ℝ) : Prop := ∀ l, CkBound 4 (Y l) CY ∧ ∀ u, |Y l u| ≤ 1

/-- `zBack Φ lam k l u = z_l(u)`, seen from the step `l`, if `k` steps are still to come: `z_l(u) = Φ_l(lam⁻¹ z_(l+1)(lam u))`, `z_n(u) = (u,0)`. -/
def zBack (Φ : ℕ → Space (m + 1) → Space (m + 1)) (lam : ℝ) : ℕ → ℕ → Space m → Space (m + 1)
  | 0, _, u => pt u 0
  | k + 1, l, u => Φ l (lam⁻¹ • zBack Φ lam k (l + 1) (lam • u))

/-- An integer point as a point of `ℝ^m`. -/
def intPt (j : Fin m → ℤ) : Space m := WithLp.toLp 2 fun i => (j i : ℝ)

/-- `χ ≥ 0` is smooth, lives on `{|x|_∞ ≤ 1}`, and its integer translates sum to one. -/
structure IsPart (χ : Space m → ℝ) : Prop where
  smooth : ContDiff ℝ sm χ
  nonneg : ∀ x, 0 ≤ χ x
  supp : ∀ x, χ x ≠ 0 → ∀ i, |x i| ≤ 1
  sum : ∀ x, ∑ᶠ j : Fin m → ℤ, χ (x - intPt j) = 1

/-- Signs: `s l j` for step `l` and lattice point `j`. -/
abbrev Signs (m : ℕ) : Type := {s : ℕ → (Fin m → ℤ) → ℝ // ∀ l j, s l j = 1 ∨ s l j = -1}

/-- `Y^s_l(u) = Σ_j χ(u/δ - j) s_l(j)`. -/
def ySign (χ : Space m → ℝ) (δ : ℝ) (s : Signs m) (l : ℕ) (u : Space m) : ℝ := ∑ᶠ j : Fin m → ℤ, χ (δ⁻¹ • u - intPt j) * s.1 l j

/-! ### Tools -/

/-- M1: corrugation. -/
def StM1 : Prop :=
  ∀ m : ℕ, 1 ≤ m → ∀ (B : ℕ → ℝ) (ε : ℝ), 0 < ε → ∃ W : ℝ, ∀ N : Space m → Space m →L[ℝ] Space m, ContDiff ℝ sm N → (∀ u, ContinuousLinearMap.adjoint (N u) = N u) → (∀ u, ‖N u‖ ≤ 1) →
    (∀ j, 1 ≤ j → ∀ u, ‖iteratedFDeriv ℝ j N u‖ ≤ B j) →
    ∃ (w : Space m → ℝ) (τ : Space m → Space m), CkBound 5 w W ∧ CkBound 5 τ W ∧
      ∀ u, ‖(innerSL ℝ (gradient w u)).smulRight (gradient w u) + fderiv ℝ τ u + ContinuousLinearMap.adjoint (fderiv ℝ τ u) + N u - (4 * (m : ℝ)) • (1 : Space m →L[ℝ] Space m)‖ ≤ ε

/-- M2: a rotation which realizes a small change of vectors. -/
def StM2 : Prop :=
  ∀ {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] (m : ℕ) (B : Set (Space m)) (w ψ : Space m → E) (a l κ : ℝ) (g : Space m → ℝ),
    MeasurableSet B → Bornology.IsBounded B → Continuous w → Continuous ψ → 0 ≤ a → 0 ≤ l → (∀ v v', |⟪w v, w v'⟫| ≤ a ^ 2) → (∀ v v', l < ‖v - v'‖ → ⟪w v, w v'⟫ = 0) →
    Integrable g → (∀ x, 0 ≤ g x) → (∀ v v', |⟪ψ v, ψ v'⟫| ≤ g (v - v')) → κ = a * √(volume.real (Metric.closedBall (0 : Space m) l) * ∫ x, g x) → κ ≤ 1 / 4 →
    ∃ O : E ≃ₗᵢ[ℝ] E, (∀ h, ‖O h - h‖ ≤ 4 * κ * ‖h‖) ∧ ∀ h, (∀ v ∈ B, ⟪w v, h⟫ = 0) → ‖O h - h - ∫ v in B, ⟪ψ v, h⟫ • w v‖ ≤ 8 * κ ^ 2 * ‖h‖

/-- M3: an approximate identity from dilations of one function. -/
def StM3 : Prop :=
  ∀ (m : ℕ) (r : ℝ) (k : Space m → ℝ), 1 ≤ m → 0 < r → r < 1 → Continuous k → HasCompactSupport k → (∀ x, k (-x) = k x) → ∫ x, k x ≠ 0 → ∀ ε > 0,
    ∃ (J : ℕ) (β : Fin J → ℝ → ℝ) (χ : Fin J → SchwartzMap (Space m) ℝ), (∀ a, Continuous (β a)) ∧ ∃ φ : Space m → ℝ,
      (∀ x, φ x = ∑ a, ∫ s in Ioo r 1, β a s * ∫ y, χ a (x - y) * k (s⁻¹ • y)) ∧ Integrable φ ∧ ∫ x, φ x = 1 ∧ ∫ x, |φ x| * min 1 (√‖x‖) ≤ ε

/-- M4: isometries which depend on the past keep the law of independent white noises. -/
def StM4 : Prop :=
  ∀ {E E' : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [NormedAddCommGroup E'] [InnerProductSpace ℝ E'] (n : ℕ) (Ω : Fin n → Type) [∀ l, MeasurableSpace (Ω l)]
    (P : ∀ l, Measure (Ω l)) [∀ l, IsProbabilityMeasure (P l)] (ξ : ∀ l, E → Ω l → ℝ), (∀ l, Isonormal (P l) (ξ l)) →
    ∀ (Q : Type) [Finite Q] [MeasurableSpace Q] [MeasurableSingletonClass Q] (σ : Fin n → (∀ l, Ω l) → Q) (T : Fin n → Q → E' →ₗᵢ[ℝ] E), (∀ l, Measurable (σ l)) →
      (∀ l ω ω', (∀ l' < l, ω l' = ω' l') → σ l ω = σ l ω') → ∀ h : Fin n → E',
        HasLaw (fun ω => ∑ l, ξ l (T l (σ l ω) (h l)) (ω l)) (gaussianReal 0 (∑ l, ‖h l‖ ^ 2).toNNReal) (Measure.pi P)

/-- M5: sums with small balls. -/
def StM5 : Prop :=
  ∀ B Γ : ℝ, 0 < B → 0 < Γ → ∃ c δ : ℝ, 0 < c ∧ 0 < δ ∧ ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (r : ℕ) (X N : Fin r → Ω → ℝ),
    (∀ l, Measurable (X l)) → (∀ l, Measurable (N l)) → (∀ l ω, 0 ≤ X l ω) → (∀ l ω, 0 ≤ N l ω) → iIndepFun (fun l ω => (X l ω, N l ω)) P →
    (∀ l, ∀ x > 0, P {ω | X l ω ≤ x} ≤ ENNReal.ofReal (B * x)) → (∀ l, ∫⁻ ω, ENNReal.ofReal (Real.exp (N l ω)) ∂P ≤ ENNReal.ofReal B) →
      P {ω | ∑ l, (X l ω - δ * N l ω) ≤ c * r} ≤ ENNReal.ofReal (Real.exp (-(Γ * r)))

/-- M6: exponential moment of a small finite Gaussian family. -/
def StM6 : Prop :=
  ∀ (D : ℕ) (β : ℝ), 0 ≤ β → ∃ a > 0, ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (J : ℕ) (X : Fin (J + 1) → Ω → ℝ) (x : Fin (J + 1) → Fin D → ℝ),
    IsGaussianProcess X P → (∀ i, ∫ ω, X i ω ∂P = 0) → (∀ i k, |x i k| ≤ 1) → (∀ i, Var[X i; P] ≤ a ^ 2) → (∀ i j, ∫ ω, (X i ω - X j ω) ^ 2 ∂P ≤ a ^ 2 * ‖x i - x j‖) →
      ∫⁻ ω, ENNReal.ofReal (Real.exp (β * ⨆ i, |X i ω|)) ∂P ≤ 2

/-- M8: the motion which restores the metric. -/
def StM8 : Prop :=
  ∀ m : ℕ, 1 ≤ m → ∃ W : ℝ, ∀ (η : ℝ) (G : Space m → Space (m + 1) →L[ℝ] Space (m + 1)), 0 < η → η ≤ 1 → ContDiff ℝ 1 G → (∀ u, ContinuousLinearMap.adjoint (G u) = G u) →
    (∀ u, ‖G u - (1 - 4 * m * η ^ 2 : ℝ) • (1 : Space (m + 1) →L[ℝ] Space (m + 1))‖ ≤ η ^ 2) → (∀ u, ‖fderiv ℝ G u‖ ≤ η ^ 2) →
    ∃ (w : Space m → ℝ) (τ γ : Space m → Space m) (κ : Space m → ℝ), MoveBound w τ γ κ W η ∧ ∀ u, ‖G u - 1 + delta w τ γ κ u‖ ≤ η ^ 2 / 8

/-- M12: pull-back of the noise. -/
def StM12 : Prop :=
  ∀ (d : ℕ) (Ψ : Space d → Space d), ContDiff ℝ 1 Ψ → Function.Bijective Ψ → (∀ y, (fderiv ℝ Ψ y).det ≠ 0) → ∃ U : WhiteNoiseIndex d →ₗᵢ[ℝ] WhiteNoiseIndex d, IsPull Ψ U

/-! ### Geometry -/

/-- M7: one step of the frame. -/
def StM7 : Prop :=
  ∀ (m : ℕ) (W : ℝ), 1 ≤ m → 1 ≤ W → ∃ C : ℝ, 1 ≤ C ∧ ∀ (ω S lam H e e' b : ℝ) (w : Space m → ℝ) (τ γ : Space m → Space m) (κ : Space m → ℝ) (Ψ : Space (m + 1) → Space (m + 1)),
    0 < ω → C * ω ≤ 1 → 8 ≤ S → S ≤ lam → lam ≤ 2 * S → H ≤ 1 → e ≤ 1 → e' ≤ 1 → b ≤ 1 → MoveBound w τ γ κ W ω → Frame Ψ H e e' b →
      (∀ y, ‖move w τ γ κ y - y‖ ≤ C * ω ∧ ‖fderiv ℝ (move w τ γ κ) y - 1‖ ≤ C * ω) ∧ Function.Bijective (move w τ γ κ) ∧
      (∃ e₁, Frame (next S lam Ψ (move w τ γ κ)) ((4 * H + C * ω) / S) e₁ ((2 * e' + C * (ω * H + ω ^ 2 + ω * e)) / S) ((b + C * ω * H) / S)) ∧
      ∀ u, ‖(lam / S) ^ 2 • metric (next S lam Ψ (move w τ γ κ)) (lam • u) - metric Ψ u - delta w τ γ κ u‖ ≤ C * (ω * H + ω * e + ω ^ 2 * e' + ω ^ 3)

/-- M9: all steps. -/
def StM9 : Prop :=
  ∀ m : ℕ, 1 ≤ m → ∃ (C S₁ : ℝ) (K₁ : ℕ), 1 ≤ C ∧ 8 ≤ S₁ ∧ ∀ (S CY : ℝ) (K g : ℕ), S₁ ≤ S → 1 ≤ CY → K₁ ≤ K → g + 2 ≤ K → ∃ θ₀ > 0, ∀ θ : ℝ, 0 < θ → θ ≤ θ₀ →
    ∀ η lam : ℝ, η = 8 * C * CY * √K * θ → lam = S * √(1 + 4 * m * η ^ 2 / (K - 1)) →
      ∃ Ψ Φ : (ℕ → Space m → ℝ) → ℕ → Space (m + 1) → Space (m + 1), (∀ Y, Admissible CY Y → Surf S lam θ η C K g Y (Ψ Y) (Φ Y)) ∧
        ∀ Y Y' l, (∀ l' < l, Y l' = Y' l') → Ψ Y l = Ψ Y' l ∧ (Y l = Y' l → Φ Y l = Φ Y' l)

/-- M10: the terminal surface seen from step `l`; `X = zBack Φ lam n 0`. -/
def StM10 : Prop :=
  ∀ (m : ℕ) (C : ℝ), 1 ≤ m → 1 ≤ C → ∃ C₁ S₁ : ℝ, 1 ≤ C₁ ∧ 8 ≤ S₁ ∧ ∀ (S lam θ η CY : ℝ) (K g n : ℕ) (Y : ℕ → Space m → ℝ) (Ψ Φ : ℕ → Space (m + 1) → Space (m + 1)),
    S₁ ≤ S → S ≤ lam → lam ≤ 2 * S → 0 < θ → 1 ≤ CY → CY * θ ≤ η → C₁ * CY * η ≤ 1 → g + 2 ≤ K → C₁ * η ≤ S ^ g * θ → Admissible CY Y → Surf S lam θ η C K g Y Ψ Φ →
      (∀ v v', ‖zBack Φ lam n 0 v - zBack Φ lam n 0 v'‖ ≤ 2 ^ n * ‖v - v'‖) ∧
      ∀ l ≤ n, (∀ v, S ^ l • zBack Φ lam n 0 v = Ψ l (zBack Φ lam (n - l) l (lam ^ l • v))) ∧ (∀ u, Small C₁ η (zBack Φ lam (n - l) l u - pt u 0)) ∧
        (∀ u u', ‖(zBack Φ lam (n - l) l u - pt u 0) - (zBack Φ lam (n - l) l u' - pt u' 0)‖ ≤ C₁ * η * √‖u - u'‖) ∧
        (l < n → IsReveal K g l → ∀ u, |ver m (zBack Φ lam (n - l) l u) - θ * Y l u| ≤ θ / 8)

/-! ### The vectors -/

/-- M11: the kernel and the flat vectors. -/
def StM11 : Prop :=
  (∀ d : ℕ, 1 ≤ d → IsBandKernel (kern d) ∧ ∃ κ : ℝ → ℝ, ContDiff ℝ 5 κ ∧ (∀ q, 1 ≤ q → κ q = 0) ∧ ∀ x, kern d x = κ (‖x‖ ^ 2)) ∧
  ∀ (m : ℕ) (S : ℝ), 1 ≤ m → 1 < S → ∃ σ C : ℝ, 0 < σ ∧
    (∀ u v : Space m, ⟪kVec S (pt u 0), gVec S v⟫ = 0 ∧ ‖gVec S u‖ = σ ∧ ‖gVec S u - gVec S v‖ ≤ C * ‖u - v‖ ∧ (2 < ‖u - v‖ → ⟪gVec S u, gVec S v⟫ = 0)) ∧
    ∀ lam : ℝ, S ≤ lam → lam ≤ 2 * S → ∀ u v : Space m, ‖pVec S lam u - kVec S (pt u 0)‖ ≤ C * Real.log (lam / S) ∧
      ⟪pVec S lam u, pVec S lam v⟫ = Real.log S / Real.log lam * ∫ s in Ioo lam⁻¹ 1, overlap (kern (m + 1)) (s⁻¹ • (pt u 0 - pt v 0)) / s

/-- M14: the rotation for one step. -/
def StM14 : Prop :=
  ∀ (m : ℕ) (S A ε : ℝ), 1 ≤ m → 8 ≤ S → 1 ≤ A → 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ (η R : ℝ) (w : Space m → WhiteNoiseIndex (m + 1)), 0 < η → C * η ≤ 1 → 0 < R → (∀ u, ‖w u‖ ≤ A * η) →
    (∀ u v, ‖u - v‖ ≤ 1 → ‖w u - w v‖ ≤ A * η * √‖u - v‖) → (∀ u v, 8 < ‖u - v‖ → ⟪w u, w v⟫ = 0) → (∀ u v, ⟪w u, kVec S (pt v 0)⟫ = 0) →
      ∃ O : WhiteNoiseIndex (m + 1) ≃ₗᵢ[ℝ] WhiteNoiseIndex (m + 1), (∀ h, ‖O h - h‖ ≤ C * η * ‖h‖) ∧ ∀ u, ‖u‖ ≤ R → ‖O (kVec S (pt u 0)) - kVec S (pt u 0) - w u‖ ≤ ε * η

/-- M15: the noise of one step, for reveals (R) and for the other steps (N). -/
def StM15 : Prop :=
  ∀ (m : ℕ) (S A ε : ℝ), 1 ≤ m → 8 ≤ S → 1 ≤ A → 0 < ε → ∃ C η₀ : ℝ, 0 < η₀ ∧ ∀ (η lam R : ℝ) (Ψ : Space (m + 1) → Space (m + 1)), 0 < η → η ≤ η₀ → S ≤ lam → lam ≤ S * (1 + A * η ^ 2) → 0 < R →
    Frame Ψ (A * η) (A * η ^ 2) (A * η ^ 2) (A * η ^ 2) →
      (∃ T : WhiteNoiseIndex (m + 1) →ₗᵢ[ℝ] WhiteNoiseIndex (m + 1), ∀ u, ‖u‖ ≤ R → ∀ e e', Small A η e → Small A η e' →
        ‖T (kVec S (Ψ (pt u 0 + e))) - pVec S lam u - ver m e • gVec S u‖ ≤ ε * η ∧
        ‖T (kVec S (Ψ (pt u 0 + e))) - T (kVec S (Ψ (pt u 0 + e'))) - ver m (e - e') • gVec S u‖ ≤ C * (η * |ver m (e - e')| + ‖hor m (e - e')‖)) ∧
      ∀ e : Space m → Space (m + 1), (∀ u, Small A η (e u)) → (∀ u v, ‖e u - e v‖ ≤ A * η * √‖u - v‖) →
        ∃ T : WhiteNoiseIndex (m + 1) →ₗᵢ[ℝ] WhiteNoiseIndex (m + 1), ∀ u, ‖u‖ ≤ R → ‖T (kVec S (Ψ (pt u 0 + e u))) - pVec S lam u‖ ≤ ε * η

/-- M16: the deterministic system for all signs. -/
def StM16 : Prop :=
  ∀ (m : ℕ) (χ : Space m → ℝ), 1 ≤ m → IsPart χ → ∃ S₂ : ℝ, 8 ≤ S₂ ∧ ∀ S δ : ℝ, S₂ ≤ S → 0 < δ → δ ≤ 1 → ∃ K g : ℕ, 2 * (g + 2) ≤ K ∧ ∀ ε > 0, ∃ θ₀ > 0, ∀ θ : ℝ, 0 < θ → θ ≤ θ₀ →
    ∃ lam : ℝ, S ≤ lam ∧ lam ≤ S * (1 + ε * θ) ∧ ∀ (n : ℕ) (R : ℝ), 0 < R →
      ∃ (X : Signs m → Space m → Space (m + 1)) (T : ℕ → Signs m → WhiteNoiseIndex (m + 1) →ₗᵢ[ℝ] WhiteNoiseIndex (m + 1)) (ρ : ℕ → Signs m → Space m → (Fin (m + 1) → ℝ) → WhiteNoiseIndex (m + 1))
        (q : ℕ → Signs m → Space m → ℝ) (x : ℕ → Signs m → Space m → Fin (m + 1) → ℝ),
        (∀ s v v', ‖v‖ ≤ R → ‖v'‖ ≤ R → ‖X s v - pt v 0‖ ≤ 1 / 10 ∧ ‖X s v - X s v'‖ ≤ 2 ^ n * ‖v - v'‖) ∧
        (∀ s s' : Signs m, (∀ l < n, s.1 l = s'.1 l) → X s = X s') ∧
        (∀ l < n, IsReveal K g l → (∀ s s' : Signs m, (∀ l' < l, s.1 l' = s'.1 l') → T l s = T l s' ∧ ρ l s = ρ l s') ∧ ∀ s v, ‖v‖ ≤ R →
          T l s (kVec S (S ^ l • X s v)) = pVec S lam (lam ^ l • v) + q l s (lam ^ l • v) • gVec S (lam ^ l • v) + ρ l s (lam ^ l • v) (x l s (lam ^ l • v)) ∧
          |q l s (lam ^ l • v) - θ * ySign χ δ s l (lam ^ l • v)| ≤ θ / 8 ∧ (∀ i, |x l s (lam ^ l • v) i| ≤ 1) ∧
          ∀ y y' : Fin (m + 1) → ℝ, (∀ i, |y i| ≤ 1) → (∀ i, |y' i| ≤ 1) →
            ‖ρ l s (lam ^ l • v) y‖ ≤ ε * θ ∧ ‖ρ l s (lam ^ l • v) y - ρ l s (lam ^ l • v) y'‖ ^ 2 ≤ ε ^ 2 * θ ^ 2 * ‖y - y'‖) ∧
        (∀ l < n, ¬ IsReveal K g l → (∀ s s' : Signs m, (∀ l' < n, IsReveal K g l' → s.1 l' = s'.1 l') → T l s = T l s') ∧
          ∀ s v, ‖v‖ ≤ R → ‖T l s (kVec S (S ^ l • X s v)) - pVec S lam (lam ^ l • v)‖ ≤ ε * θ)

/-! ### Probability -/

/-- M17: the two fields on one space, with the gain `c n` at every material point; `d = m + 1`. -/
def StM17 : Prop :=
  ∀ m : ℕ, 1 ≤ m → ∃ (M₀ : ℕ) (c lam : ℝ), 1 ≤ M₀ ∧ 0 < c ∧ (2 : ℝ) ^ M₀ ≤ lam ∧ lam ≤ 2 * 2 ^ M₀ ∧ ∀ᶠ n : ℕ in atTop,
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P) (J : ℕ) (σ : Ω → Fin J) (X : Fin J → Space m → Space (m + 1)) (G : Space (m + 1) → Ω → ℝ) (Z : Space m → Ω → ℝ),
      Measurable σ ∧ IsGaussianFamily P G (fun x y => bandCov (kern (m + 1)) 0 (n * M₀) x y) ∧
      IsGaussianFamily P Z (fun v v' => Real.log (2 ^ M₀) / Real.log lam * bandCov (kern (m + 1)) 0 (n * Real.logb 2 lam) (pt v 0) (pt v' 0)) ∧
      (∀ s v v', ‖v‖ ≤ 2 * √m → ‖v'‖ ≤ 2 * √m → ‖X s v - pt v 0‖ ≤ 1 / 10 ∧ ‖X s v - X s v'‖ ≤ 2 ^ n * ‖v - v'‖) ∧
      ∀ v, ‖v‖ ≤ 2 * √m → P {ω | G (X (σ ω) v) ω < Z v ω + c * n} ≤ ENNReal.ofReal ((16 * 2 ^ M₀ : ℝ)⁻¹ ^ (2 * m * n))

/-- The trace on `{t = 0}` of the bands of `K` has crossings with slope at least `a'`. -/
def TraceSlope (m : ℕ) (K : Space (m + 1) → ℝ) (a' : ℝ) : Prop :=
  ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (W : WhiteNoiseIndex (m + 1) → Ω → ℝ) (H : ℕ → Space (m + 1) → Ω → ℝ), IsWhiteNoise P W → IsBandSequence P W K H → ∀ ζ > 0,
    Tendsto (fun n : ℕ => P {ω | (a' - ζ) * (n * Real.log 2) ≤ annularHeight fun v : Space m => H n (pt v 0) ω}) atTop (𝓝 1)

/-- M18: the slope in `ℝ^(m+1)` is larger than the slope of the trace. -/
def StM18 : Prop := ∀ (m : ℕ) (a a' : ℝ), 1 ≤ m → 0 ≤ a' → RT4.BandSlope (m + 1) (kern (m + 1)) a → TraceSlope m (kern (m + 1)) a' → a' < a

/-- M19: the trace has crossings of the critical height of dimension `m`. -/
def StM19 : Prop := ∀ (m : ℕ) (K : Space (m + 1) → ℝ), 3 ≤ m → IsBandKernel K → TraceSlope m K (alphaC m)

/-- M20: Theorem 12.1, (12.1), and the strict monotonicity in Theorem 1.2. -/
def StM20 : Prop := (∀ d : ℕ, 3 ≤ d → alphaC (d - 1) < alphaC d) ∧ StrictMonoOn alphaC (Ici 2)

end ThickPoints.RT8
