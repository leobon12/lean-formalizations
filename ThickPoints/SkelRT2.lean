import ThickPoints.StatementDefs
import Mathlib.Probability.Distributions.Gaussian.Multivariate

/-! Section 4: the exact statements of the steps G1 to G12. The proofs are listed in `JnInputs.lean`. G1–G7, G6b need Mathlib only; G8, G10–G12 use the words of `StatementDefs.lean`. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology Set
open PositiveQMetric
open scoped ENNReal

namespace ThickPoints.RT2

/-! ### Words -/

/-- Star adjacency (or equality) in the grid `{0,…,m}²`. -/
def StarNear {m : ℕ} (v w : Fin (m + 1) × Fin (m + 1)) : Prop := |(v.1.1 : ℤ) - w.1.1| ≤ 1 ∧ |(v.2.1 : ℤ) - w.2.1| ≤ 1

/-- The truncation `z ↦ z 1_{|z| ≤ A}`. -/
def cut (A z : ℝ) : ℝ := if |z| ≤ A then z else 0

/-- The truncated Gaussian rounded to `(A/m)ℤ`. -/
def rounded (A : ℝ) (m : ℕ) (z : ℝ) : ℝ := A / m * ⌊m * cut A z / A⌋

/-- `f` has a gradient without zeros, which is Lipschitz at distance `ρ` relative to its own size: `‖Df(y) - Df(x)‖ ≤ ‖Df(x)‖ ‖y - x‖/ρ`. -/
structure RelGrad {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (f : E → ℝ) (ρ : ℝ) : Prop where
  diff : Differentiable ℝ f
  ne_zero : ∀ x, fderiv ℝ f x ≠ 0
  lip : ∀ x y, ‖y - x‖ ≤ ρ → ‖fderiv ℝ f y - fderiv ℝ f x‖ ≤ ‖fderiv ℝ f x‖ * (‖y - x‖ / ρ)

/-- A finite family of cutoffs `χ_j` of scale `ℓ`, supported in the balls `B(c_j, ℓ)`, with bounded overlap. -/
structure IsCutoffs {d : ℕ} {J : Type} [Fintype J] (χ : J → Space d → ℝ) (c : J → Space d) (ℓ C : ℝ) (N₁ : ℕ) : Prop where
  diff : ∀ j, Differentiable ℝ (χ j)
  mem : ∀ j x, χ j x ∈ Icc (0 : ℝ) 1
  supp : ∀ j x, χ j x ≠ 0 → ‖x - c j‖ ≤ ℓ
  deriv_le : ∀ j x, ‖fderiv ℝ (χ j) x‖ ≤ C / ℓ
  deriv_lip : ∀ j x y, ‖fderiv ℝ (χ j) y - fderiv ℝ (χ j) x‖ ≤ C * ‖y - x‖ / ℓ ^ 2
  overlap : ∀ x, Set.ncard {j | ‖x - c j‖ ≤ 2 * ℓ} ≤ N₁

/-- The direction `V = Σ_j χ_j ∇f(c_j)/|∇f(c_j)|`. -/
def dirField {d : ℕ} {J : Type} [Fintype J] (χ : J → Space d → ℝ) (c : J → Space d) (f : Space d → ℝ) (x : Space d) : Space d :=
  ∑ j, χ j x • (‖gradient f (c j)‖⁻¹ • gradient f (c j))

/-- The function `D = Σ_j χ_j sin(f/(ℓ |∇f(c_j)|))`. -/
def driftFun {d : ℕ} {J : Type} [Fintype J] (χ : J → Space d → ℝ) (c : J → Space d) (ℓ : ℝ) (f : Space d → ℝ) (x : Space d) : ℝ :=
  ∑ j, χ j x * Real.sin (f x / (ℓ * ‖gradient f (c j)‖))

/-- `D(x) = 0` and `D` has at `x` a linear part `Λ` of size `C/ℓ`, quadratic error `C|y-x|²/ℓ²`, with `Λ(v) ≥ c/ℓ`. -/
def GoodZero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (D : E → ℝ) (x v : E) (ℓ C c : ℝ) : Prop :=
  D x = 0 ∧ ∃ Λ : E →L[ℝ] ℝ, ‖Λ‖ ≤ C / ℓ ∧ (∀ y, |D y - Λ (y - x)| ≤ C * ‖y - x‖ ^ 2 / ℓ ^ 2) ∧ c / ℓ ≤ Λ v

/-- The average `Tφ(x) = (log 2 ∫K)⁻¹ ∫_s^{2s} ∫ u^{-d} K((x-y)/u) φ(y) dy du/u`. -/
def avgOp {d : ℕ} (K : Space d → ℝ) (s : ℝ) (φ : Space d → ℝ) (x : Space d) : ℝ :=
  (Real.log 2 * ∫ y, K y)⁻¹ * ∫ u in Ioo s (2 * s), (∫ y, (u ^ d)⁻¹ * K (u⁻¹ • (x - y)) * φ y) / u

/-- The flat square: `u ↦ (u₁, u₂, 0, …, 0)`. -/
def flat (d : ℕ) (u : ℝ × ℝ) : Space d := WithLp.toLp 2 fun i => if i.1 = 0 then u.1 else if i.1 = 1 then u.2 else 0

/-- `s` and `s'` agree before step `k`. -/
def AgreeBefore {n : ℕ} {J S : Type} (k : ℕ) (s s' : Fin n → J → S) : Prop := ∀ i : Fin n, i.1 < k → s i = s' i

/-! ### The steps -/

/-- G1: two colours on a square grid: a white left–right or a black bottom–top star crossing. -/
def StG1 : Prop :=
  ∀ (m : ℕ) (W B : Fin (m + 1) × Fin (m + 1) → Prop), (∀ v, W v ∨ B v) →
    (∃ (r : ℕ) (γ : ℕ → Fin (m + 1) × Fin (m + 1)), (γ 0).1 = 0 ∧ (γ r).1 = Fin.last m ∧ (∀ i < r, StarNear (γ i) (γ (i + 1))) ∧ ∀ i ≤ r, W (γ i)) ∨
    ∃ (r : ℕ) (γ : ℕ → Fin (m + 1) × Fin (m + 1)), (γ 0).2 = 0 ∧ (γ r).2 = Fin.last m ∧ (∀ i < r, StarNear (γ i) (γ (i + 1))) ∧ ∀ i ≤ r, B (γ i)

/-- G2: a Gaussian vector `N(0,C)` made from adapted directions, with a measure-preserving reflection which fixes the truncated coefficients. -/
def StG2 : Prop :=
  ∀ (n : ℕ) (J X S : Type) [Fintype J] [Fintype X] [DecidableEq X] [Fintype S] [MeasurableSpace S] [DiscreteMeasurableSpace S] (A : ℝ) (q : ℝ → S) (C : Matrix X X ℝ)
    (F : Fin n → J → (Fin n → J → S) → X → ℝ), 0 ≤ A → Measurable q → C.IsSymm →
    (∀ k j s s', AgreeBefore k.1 s s' → F k j s = F k j s') →
    (∀ s (a : X → ℝ), ∑ k, ∑ j, (∑ x, a x * F k j s x) ^ 2 ≤ ∑ x, ∑ y, a x * a y * C x y) →
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (Z : Ω → Fin n → J → ℝ) (H : Ω → X → ℝ) (ι : Ω → Ω),
      IsProbabilityMeasure P ∧ Measurable Z ∧ Measurable H ∧ MeasurePreserving ι P P ∧
      P.map Z = Measure.pi (fun _ => Measure.pi fun _ => gaussianReal 0 1) ∧
      P.map (fun ω => WithLp.toLp 2 (H ω)) = multivariateGaussian 0 C ∧
      (∀ ω k j, cut A (Z (ι ω) k j) = cut A (Z ω k j)) ∧
      ∀ ω x, H (ι ω) x + H ω x = 2 * ∑ k, ∑ j, cut A (Z ω k j) * F k j (fun k j => q (cut A (Z ω k j))) x

/-- G3: small balls of adapted sums. -/
def StG3 : Prop :=
  ∀ (n : ℕ) (J S : Type) [Fintype J] [Fintype S] [MeasurableSpace S] [DiscreteMeasurableSpace S] (v : S → ℝ) (ν : Measure S) [IsProbabilityMeasure ν] (δ p : ℝ)
    (w : Fin n → J → (Fin n → J → S) → ℝ), 0 ≤ δ → 0 < p → p ≤ 1 → (∀ c : ℝ, ν.real {s | |v s - c| ≤ δ} ≤ p) →
    (∀ k j s s', AgreeBefore k.1 s s' → w k j s = w k j s') → (∀ k s, ∃ j, w k j s = 1) →
    (Measure.pi fun _ : Fin n => Measure.pi fun _ : J => ν).real {s | ∑ k, (∑ j, v (s k j) * w k j s) ^ 2 < δ ^ 2 * n / 2} ≤ (2 * √p) ^ n

/-- G4: small balls of the rounded truncated Gaussian. -/
def StG4 : Prop :=
  (∀ (A : ℝ) (m : ℕ) (z : ℝ), 0 < A → 1 ≤ m → |rounded A m z| ≤ A ∧ |rounded A m z - cut A z| ≤ A / m) ∧
  (∀ (A : ℝ) (m : ℕ), 0 < A → 1 ≤ m → (range (rounded A m)).Finite ∧ Measurable (rounded A m)) ∧
  ∀ p : ℝ, 0 < p → ∃ (A δ : ℝ) (m₀ : ℕ), 1 ≤ A ∧ 0 < δ ∧ 1 ≤ m₀ ∧ ∀ m ≥ m₀, ∀ c : ℝ, (gaussianReal 0 1).real {z | |rounded A m z - c| ≤ δ} ≤ p

/-- G5: the defining function after one step. -/
def StG5 : Prop :=
  ∀ (d : ℕ) (f : Space d → ℝ) (Q : Space d → Space d) (ℓ R : ℝ), 0 < ℓ → 4 ≤ R → RelGrad f (R * ℓ) → Differentiable ℝ Q →
    (∀ x, ‖fderiv ℝ Q x‖ ≤ 1 / 8) → (∀ x y, ‖fderiv ℝ Q y - fderiv ℝ Q x‖ ≤ ‖y - x‖ / (8 * ℓ)) →
    Function.Bijective (fun x => x - Q x) ∧ (∀ x y, ‖x - y‖ ≤ 2 * ‖(x - Q x) - (y - Q y)‖) ∧ RelGrad (fun x => f (x - Q x)) ℓ

/-- G6: the direction `V` and the function `D` of one step. -/
def StG6 : Prop :=
  ∀ (d : ℕ) (C₀ : ℝ) (N₁ : ℕ), ∃ C : ℝ, 1 ≤ C ∧ ∀ (J : Type) [Fintype J] (χ : J → Space d → ℝ) (c : J → Space d) (f : Space d → ℝ) (ℓ R : ℝ), 0 < ℓ → 8 ≤ R →
    IsCutoffs χ c ℓ C₀ N₁ → RelGrad f (R * ℓ) →
    (Differentiable ℝ (dirField χ c f) ∧ (∀ x, ‖dirField χ c f x‖ ≤ C) ∧ (∀ x, ‖fderiv ℝ (dirField χ c f) x‖ ≤ C / ℓ) ∧
      ∀ x y, ‖fderiv ℝ (dirField χ c f) y - fderiv ℝ (dirField χ c f) x‖ ≤ C * ‖y - x‖ / ℓ ^ 2) ∧
    ((∀ x, |driftFun χ c ℓ f x| ≤ C) ∧ (∀ x y, |driftFun χ c ℓ f y - driftFun χ c ℓ f x| ≤ C * ‖y - x‖ / ℓ) ∧
      ∀ j x y, |χ j y * driftFun χ c ℓ f y - χ j x * driftFun χ c ℓ f x| ≤ C * ‖y - x‖ / ℓ) ∧
    ∀ x, f x = 0 → (∃ j, χ j x = 1) → GoodZero (driftFun χ c ℓ f) x (dirField χ c f x) ℓ C (1 / 2)

/-- G6b: cutoff families exist, with constants independent of the scale, and one index set for all scales in `[ℓ₀,1]`. -/
def StG6b : Prop :=
  ∀ d : ℕ, ∃ (C₀ : ℝ) (N₁ : ℕ), ∀ r ℓ₀ : ℝ, 0 < r → 0 < ℓ₀ → ℓ₀ ≤ 1 → ∃ (J : Type) (_ : Fintype J), ∀ ℓ ∈ Icc ℓ₀ 1,
    ∃ (χ : J → Space d → ℝ) (c : J → Space d), IsCutoffs χ c ℓ C₀ N₁ ∧ ∀ x, ‖x‖ ≤ r → ∃ j, χ j x = 1

/-- G7: later motions do not erase the gain. -/
def StG7 : Prop :=
  ∀ C c : ℝ, 1 ≤ C → 0 < c → ∃ R₁ ε' : ℝ, 2 ≤ R₁ ∧ 0 < ε' ∧ ∀ (d : ℕ) (R ε₁ A : ℝ) (n : ℕ) (x : ℕ → Space d) (B D : ℕ → Space d → ℝ) (V : ℕ → Space d → Space d),
    R₁ ≤ R → 0 < ε₁ → ε₁ ≤ ε' → 1 ≤ A →
    (∀ k < n, (∀ y, |B k y| ≤ C * A) ∧ (∀ y z, |B k y - B k z| ≤ C * A * ‖y - z‖ / R⁻¹ ^ k) ∧
      (∀ y, ‖V k y‖ ≤ C) ∧ (∀ y z, ‖V k y - V k z‖ ≤ C * ‖y - z‖ / R⁻¹ ^ k) ∧ (∀ y z, |D k y - D k z| ≤ C * ‖y - z‖ / R⁻¹ ^ k) ∧
      GoodZero (D k) (x k) (V k (x k)) (R⁻¹ ^ k) C c ∧ x (k + 1) = x k + (ε₁ / A * R⁻¹ ^ k * B k (x (k + 1))) • V k (x (k + 1))) →
    c / 4 * (ε₁ / A) * ∑ k ∈ Finset.range n, B k (x k) ^ 2 ≤ ∑ k ∈ Finset.range n, B k (x n) * D k (x n)

/-- G8: averages of bounded local functions, in disjoint scale bands, are directions of the field with cutoff `2^{-N}`; averaging changes a Lipschitz function little. -/
def StG8 : Prop :=
  ∀ (d : ℕ) (K : Space d → ℝ), 1 ≤ d → IsBandKernel K → ∀ (C L : ℝ) (N₁ : ℕ), 0 ≤ C → 1 ≤ L → ∃ τ : ℝ, 0 < τ ∧
    (∀ (N n : ℕ) (J : Type) [Fintype J] (s : Fin n → ℝ) (c : Fin n → J → Space d) (φ : Fin n → J → Space d → ℝ),
      (∀ k, (2 : ℝ)⁻¹ ^ N ≤ s k ∧ 2 * s k ≤ 1) → (∀ k k', k < k' → 2 * s k' ≤ s k) →
      (∀ k j, Measurable (φ k j)) → (∀ k j x, |φ k j x| ≤ C) → (∀ k j x, φ k j x ≠ 0 → ‖x - c k j‖ ≤ L * s k) → (∀ k x, Set.ncard {j | ‖x - c k j‖ ≤ L * s k} ≤ N₁) →
      ∀ (X : Finset (Space d)) (a : Space d → ℝ),
        ∑ k, ∑ j, (∑ x ∈ X, a x * (τ * avgOp K (s k) (φ k j) x)) ^ 2 ≤ ∑ x ∈ X, ∑ y ∈ X, a x * a y * bandCov K 0 N x y) ∧
    ∀ (s Λ : ℝ) (φ : Space d → ℝ), 0 < s → (∀ x y, |φ x - φ y| ≤ Λ * ‖x - y‖) → ∀ x, |avgOp K s φ x - φ x| ≤ 2 * s * Λ ∧
      ((∀ y, ‖y - x‖ ≤ 2 * s → φ y = 0) → avgOp K s φ x = 0)

/-- G9: the moving surface (deterministic): positions `pos k η u` after `k` steps for reveals `η` bounded by `A`, scales `2^{-Mk}`. -/
def StG9 : Prop :=
  ∀ d : ℕ, 3 ≤ d → ∃ (C κ : ℝ) (N₁ M : ℕ), 1 ≤ C ∧ 0 < κ ∧ 1 ≤ M ∧ ∀ (A : ℝ) (n : ℕ), 1 ≤ A →
    ∃ (J : Type) (_ : Fintype J) (c : Fin n → J → Space d) (χ : Fin n → J → Space d → ℝ) (D : Fin n → (Fin n → J → ℝ) → Space d → ℝ) (pos : ℕ → (Fin n → J → ℝ) → ℝ × ℝ → Space d),
      (∀ k j x, χ k j x ∈ Icc (0 : ℝ) 1 ∧ (χ k j x ≠ 0 → ‖x - c k j‖ ≤ (2 : ℝ)⁻¹ ^ (M * k.1))) ∧
      (∀ k x, Set.ncard {j | ‖x - c k j‖ ≤ 2 * (2 : ℝ)⁻¹ ^ (M * k.1)} ≤ N₁) ∧
      ∀ η : Fin n → J → ℝ, (∀ k j, |η k j| ≤ A) →
        (∀ η', (∀ k j, |η' k j| ≤ A) → ∀ k : Fin n, AgreeBefore k.1 η η' → D k η = D k η' ∧ pos k.1 η = pos k.1 η') ∧
        (∀ k j x, |χ k j x * D k η x| ≤ C) ∧
        (∀ k j x y, |χ k j x * D k η x - χ k j y * D k η y| ≤ C * 2 ^ (M * k.1) * ‖x - y‖) ∧
        (∀ u ∈ Icc (-2 : ℝ) 2 ×ˢ Icc (-2 : ℝ) 2, ∀ k : Fin n, ∃ j, χ k j (pos k.1 η u) = 1) ∧
        (∀ u ∈ Icc (-2 : ℝ) 2 ×ˢ Icc (-2 : ℝ) 2, ‖pos n η u - flat d u‖ ≤ 1 / 10) ∧
        (∀ u u', ‖pos n η u - pos n η u'‖ ≤ 2 ^ (n + 1) * ‖u - u'‖) ∧
        ∀ u ∈ Icc (-2 : ℝ) 2 ×ˢ Icc (-2 : ℝ) 2,
          κ / A * ∑ k : Fin n, (∑ j, η k j * χ k j (pos k.1 η u)) ^ 2 ≤ ∑ k : Fin n, ∑ j, η k j * (χ k j (pos n η u) * D k η (pos n η u))

/-- G10: a chain of high points of the finite Gaussian vector `(H_N(x))_{x ∈ X}` from `Q_1` to the outside of `Q_2`, with arbitrarily small steps. -/
def StG10 : Prop :=
  ∀ (d : ℕ) (K : Space d → ℝ), 3 ≤ d → IsBandKernel K → ∃ (c p : ℝ) (N₀ : ℕ), 0 < c ∧ 0 < p ∧ ∀ N ≥ N₀, ∀ ρ : ℝ, 0 < ρ → ∃ X : Finset (Space d),
    ENNReal.ofReal p ≤ multivariateGaussian 0 (Matrix.of fun x y : X => bandCov K 0 N x y)
      {h | ∃ (r : ℕ) (γ : ℕ → X), (γ 0 : Space d) ∈ cube 1 ∧ (γ r : Space d) ∉ cube 2 ∧ (∀ i < r, ‖(γ (i + 1) : Space d) - γ i‖ ≤ ρ) ∧ ∀ i ≤ r, c * N ≤ h (γ i)}

/-- G11: annular crossings of height at least `c N` with probability at least `p`, for every kernel of Section 2 and `d ≥ 3`. -/
def StG11 : Prop :=
  ∀ (d : ℕ) (K : Space d → ℝ), 3 ≤ d → IsBandKernel K → ∃ (c p : ℝ) (N₀ : ℕ), 0 < c ∧ 0 < p ∧
    ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (W : WhiteNoiseIndex d → Ω → ℝ) (H : ℕ → Space d → Ω → ℝ), IsWhiteNoise P W → IsBandSequence P W K H →
      ∀ N ≥ N₀, ENNReal.ofReal p ≤ P {ω | c * N ≤ annularHeight (fun x => H N x ω)}

/-- G12 (Proposition 4.4, for every kernel): the annular slope is positive in `d ≥ 3`. The hypothesis is `RT4.BandSlope d K a`. -/
def StG12 : Prop :=
  ∀ (d : ℕ) (K : Space d → ℝ) (a : ℝ), 3 ≤ d → IsBandKernel K →
    (∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (W : WhiteNoiseIndex d → Ω → ℝ) (H : ℕ → Space d → Ω → ℝ), IsWhiteNoise P W → IsBandSequence P W K H →
      ∀ᵐ ω ∂P, Tendsto (fun n : ℕ => annularHeight (fun x => H n x ω) / (n * Real.log 2)) atTop (𝓝 a)) → 0 < a

end ThickPoints.RT2
