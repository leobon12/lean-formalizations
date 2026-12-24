import ThickPoints.StatementDefs
import ThickPoints.StatementBDefs
import ThickPoints.StatementDim
import Mathlib

/-! Section 11: the exact statements of the steps H0 to H14. The proofs are listed in `JnInputs.lean`.
`m = d - k` is the number of vertical directions, `φ(w) = w/(1+|w|)`, `ψ_δ(r) = r²/(1+r) - δ r`, `R = 2^J`. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology Set
open PositiveQMetric
open scoped RealInnerProductSpace NNReal ENNReal

namespace ThickPoints.RT7

variable {d m k : ℕ} {Ω : Type*} [MeasurableSpace Ω]

/-! ### Words -/

/-- `∂_e K (x)`. -/
def dK (K : Space d → ℝ) (e x : Space d) : ℝ := fderiv ℝ K x e
/-- `ψ_δ(r) = r²/(1+r) - δ r`. -/
def psi (δ r : ℝ) : ℝ := r ^ 2 / (1 + r) - δ * r
/-- `φ(w) = w/(1+|w|)`: norm `< 1`, Lipschitz with constant `2`. -/
def phi (w : Space m) : Space m := (1 + ‖w‖)⁻¹ • w
/-- `ℓ_i = ℓ₀ 2^{-J i}`. -/
def ell (J : ℕ) (ℓ₀ : ℝ) (i : ℕ) : ℝ := ℓ₀ * (2 : ℝ)⁻¹ ^ (J * i)
/-- The cube `[-1,1]^k`. -/
def box (k : ℕ) : Set (Space k) := {v | ∀ i, |v i| ≤ 1}
/-- The grid of mesh `2/n` in `[-1,1]^k`. -/
def grid (k n : ℕ) : Set (Space k) := {v | ∀ i, ∃ j : ℕ, j ≤ n ∧ v i = -1 + 2 * j / n}
/-- `(u,y) ↦ 1_{a<u<b} u^{-(d+1)/2} u^{-1} (∂_t K)((x-y)/u)`. -/
def gradKernel (K : Space d → ℝ) (a b : ℝ) (x t : Space d) : ℝ × Space d → ℝ :=
  fun p => (Ioo a b).indicator (fun u => u⁻¹ * HigherDimLFPP.scaleKernel (dK K t) u (x - p.2)) p.1
open Classical in
/-- Its class in the white-noise space (`0` if it is not square integrable, which does not occur). -/
def gradVec (K : Space d → ℝ) (a b : ℝ) (x t : Space d) : WhiteNoiseIndex d :=
  if h : MemLp (gradKernel K a b x t) 2 volume then h.toLp _ else 0
/-- The one-band estimate, a condition on numbers. -/
def Good (σ M : ℝ) (J m : ℕ) (θ η a : ℝ) : Prop :=
  Real.exp (a ^ 2 * m * (J * Real.log 2) / 2) *
    ∫ x : Space m, Real.exp (-(a * θ * m * psi (2 / ((2 : ℝ) ^ J - 1) + 2 * M * θ / σ) (σ * ‖x‖ / √m))) ∂(stdGaussian (Space m)) ≤ Real.exp (-(2 * a * η * m))

/-- `s Z_i(x) + ⟨t, g_i(x)⟩`. -/
def lin (Z : ℕ → Space d → Ω → ℝ) (g : ℕ → Space d → Ω → Space m) (p : ℕ × Space d × ℝ × Space m) (ω : Ω) : ℝ :=
  p.2.2.1 * Z p.1 p.2.1 ω + ⟪p.2.2.2, g p.1 p.2.1 ω⟫

/-- **Independent stationary bands `Z_i` with their (rescaled) vertical gradients `g_i`**, in the form in which Section 11 uses them; `j` embeds the vertical directions. -/
structure BandSystem (P : Measure Ω) (j : Space m →ₗᵢ[ℝ] Space d) (J : ℕ) (ℓ₀ σ M : ℝ) (Z : ℕ → Space d → Ω → ℝ) (g : ℕ → Space d → Ω → Space m) : Prop where
  contZ : ∀ i ω, Continuous fun x => Z i x ω
  contG : ∀ i ω, Continuous fun x => g i x ω
  measZ : ∀ i x, Measurable (Z i x)
  measG : ∀ i x, Measurable (g i x)
  gauss : IsGaussianProcess (lin Z g) P
  mean : ∀ p, ∫ ω, lin Z g p ω ∂P = 0
  uncorr : ∀ i i', i ≠ i' → ∀ x x' s s' t t', cov[lin Z g (i, x, s, t), lin Z g (i', x', s', t'); P] = 0
  stat : ∀ i x x' y s s' t t', cov[lin Z g (i, x + y, s, t), lin Z g (i, x' + y, s', t'); P] = cov[lin Z g (i, x, s, t), lin Z g (i, x', s', t'); P]
  varZ : ∀ i x, Var[Z i x; P] = J * Real.log 2
  varG : ∀ i x t, Var[fun ω => ⟪t, g i x ω⟫; P] = σ ^ 2 * ‖t‖ ^ 2
  incr : ∀ i x x' t, Var[fun ω => ⟪t, g i x ω - g i x' ω⟫; P] ≤ (M * ‖t‖ * ‖x - x'‖ / ell J ℓ₀ i) ^ 2
  cross : ∀ i x t w, |cov[fun ω => ⟪t, g i x ω⟫, Z i (x + j w); P] - σ ^ 2 / ell J ℓ₀ i * ⟪t, w⟫| ≤ σ * M * ‖t‖ * ‖w‖ ^ 2 / (2 * ell J ℓ₀ i ^ 2)

/-- `X_0 = x₀`, `X_{i+1} = X_i + θ ℓ_i j(φ(g_i(X_i)/√m))`. -/
def walk (j : Space m →ₗᵢ[ℝ] Space d) (J : ℕ) (ℓ₀ θ : ℝ) (g : ℕ → Space d → Ω → Space m) (x₀ : Space d) (ω : Ω) : ℕ → Space d
  | 0 => x₀
  | i + 1 => walk j J ℓ₀ θ g x₀ ω i + (θ * ell J ℓ₀ i) • j (phi ((√m)⁻¹ • g i (walk j J ℓ₀ θ g x₀ ω i) ω))

/-- The horizontal and the vertical embedding `v ↦ (v,0)`, `w ↦ (0,w)`. -/
def IsSplit (hor : Space k →ₗᵢ[ℝ] Space d) (ver : Space (d - k) →ₗᵢ[ℝ] Space d) : Prop :=
  (∀ v, hor v = graphPoint (fun i => v i) 0) ∧ ∀ w, ver w = graphPoint (k := k) 0 fun i => w i

/-! ### The steps -/

/-- H0. An almost sure property of `f` holds for almost every point of the law of `f`, measurable or not. -/
def StH0 : Prop := ∀ (X Y : Type) [MeasurableSpace X] [StandardBorelSpace X] [MeasurableSpace Y] [StandardBorelSpace Y] (μ : Measure X) [IsProbabilityMeasure μ]
  (f : X → Y), Measurable f → ∀ Φ : Y → Prop, (∀ᵐ x ∂μ, Φ (f x)) → ∀ᵐ y ∂(μ.map f), Φ y

/-- H1. Smooth compactly supported kernels with derivative bounds of the right order in `d`. -/
def StH1 : Prop := ∃ C : ℝ, 1 ≤ C ∧ ∀ d : ℕ, 1 ≤ d → ∃ K : Space d → ℝ, HigherDimLFPP.IsLFPPKernel K ∧ (∀ x, 1 < ‖x‖ → K x = 0) ∧
  (∀ e, ‖e‖ = 1 → (d : ℝ) / 4 ≤ ∫ x, dK K e x ^ 2 ∧ ∫ x, dK K e x ^ 2 ≤ C * d) ∧
  ∀ v e, ‖v‖ = 1 → ‖e‖ = 1 → ∫ x, dK (dK K e) v x ^ 2 ≤ C * d ^ 2

/-- H2. The gradient vectors of a band. -/
def StH2 : Prop := ∀ (d : ℕ), 1 ≤ d → ∀ K : Space d → ℝ, HigherDimLFPP.IsLFPPKernel K → ∀ (S₁ S₂ : ℝ), (∀ e, ‖e‖ = 1 → ∫ x, dK K e x ^ 2 = S₁) →
  (∀ v e, ‖v‖ = 1 → ‖e‖ = 1 → ∫ x, dK (dK K e) v x ^ 2 ≤ S₂) → ∀ a b : ℝ, 0 < a → a < b →
  let k := HigherDimLFPP.bandVec K a b; let κ := gradVec K a b
  let τ := √(S₁ * (a⁻¹ ^ 2 - b⁻¹ ^ 2) / 2); let M := √(S₂ * (a⁻¹ ^ 4 - b⁻¹ ^ 4) / 4)
  (∀ x t t' (c : ℝ), κ x (c • t + t') = c • κ x t + κ x t') ∧ (∀ x t t', ⟪κ x t, κ x t'⟫ = τ ^ 2 * ⟪t, t'⟫) ∧
  (∀ x x' t, ‖κ x t - κ x' t‖ ≤ M * ‖t‖ * ‖x - x'‖) ∧ (∀ x y t, |⟪κ x t, k (x + y)⟫ - τ ^ 2 * ⟪t, y⟫| ≤ τ * M * ‖t‖ * ‖y‖ ^ 2 / 2) ∧
  (∀ x x' y t t', ⟪k (x + y), k (x' + y)⟫ = ⟪k x, k x'⟫ ∧ ⟪κ (x + y) t, k (x' + y)⟫ = ⟪κ x t, k x'⟫ ∧ ⟪κ (x + y) t, κ (x' + y) t'⟫ = ⟪κ x t, κ x' t'⟫) ∧
  ∀ a' b' : ℝ, 0 < a' → a' < b' → b' ≤ a → ∀ x x' t t', ⟪k x, HigherDimLFPP.bandVec K a' b' x'⟫ = 0 ∧ ⟪k x, gradVec K a' b' x' t'⟫ = 0 ∧
    ⟪κ x t, HigherDimLFPP.bandVec K a' b' x'⟫ = 0 ∧ ⟪κ x t, gradVec K a' b' x' t'⟫ = 0

/-- H3. Exponential moments of the squared norm of a Gaussian vector. -/
def StH3 : Prop := ∀ (m : ℕ) (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (G : Ω → Space m) (σ : ℝ), Measurable G → 0 ≤ σ → HasGaussianLaw G P →
  (∀ t, ∫ ω, ⟪t, G ω⟫ ∂P = 0) → (∀ t, Var[fun ω => ⟪t, G ω⟫; P] ≤ σ ^ 2 * ‖t‖ ^ 2) →
  (∀ c, 0 ≤ c → 2 * c * σ ^ 2 < 1 → ∫⁻ ω, ENNReal.ofReal (Real.exp (c * ‖G ω‖ ^ 2)) ∂P ≤ ENNReal.ofReal ((1 - 2 * c * σ ^ 2) ^ (-(m : ℝ) / 2))) ∧
  ((∀ t, Var[fun ω => ⟪t, G ω⟫; P] = σ ^ 2 * ‖t‖ ^ 2) → ∀ c, 0 ≤ c → ∫ ω, Real.exp (-(c * ‖G ω‖ ^ 2)) ∂P = (1 + 2 * c * σ ^ 2) ^ (-(m : ℝ) / 2)) ∧
  ∀ θ, 0 ≤ θ → ∫⁻ ω, ENNReal.ofReal ((1 + 2 * θ * ‖G ω‖ / √m) ^ m) ∂P ≤ ENNReal.ofReal (Real.exp ((4 * θ ^ 2 * σ ^ 2 + 1 / 2) * m))

/-- H4. The choice of the constants. -/
def StH4 : Prop := ∀ σ₀ σ₁ M : ℝ, 0 < σ₀ → σ₀ ≤ σ₁ → 0 < M → ∃ (J : ℕ) (θ η a : ℝ) (m₀ : ℕ), 1 ≤ J ∧ 0 < θ ∧ θ ≤ 1 / 4 ∧ 0 < η ∧ 0 < a ∧ 1 ≤ m₀ ∧
  ∀ m ≥ m₀, ∀ σ ∈ Icc σ₀ σ₁, Good σ M J m θ η a

/-- H5. A walk in independent stationary environments: the environments seen from the walk have the original joint law. -/
def StH5 : Prop := ∀ (d m N : ℕ) (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (ξ : Fin N → Ω → C(Space d, ℝ × Space m)),
  (∀ i x, Measurable fun ω => ξ i ω x) → iIndepFun (fun i ω (x : Space d) => ξ i ω x) P →
  (∀ i y, P.map (fun ω (x : Space d) => ξ i ω (x + y)) = P.map fun ω (x : Space d) => ξ i ω x) →
  ∀ (s : Fin N → ℝ × Space m → Space d), (∀ i, Measurable (s i)) → ∀ X : ℕ → Ω → Space d, (∃ x₀, ∀ ω, X 0 ω = x₀) →
  (∀ (i : Fin N) ω, X (i + 1) ω = X i ω + s i (ξ i ω (X i ω))) →
  P.map (fun ω (p : Fin N × Space d) => ξ p.1 ω (X p.1 ω + p.2)) = P.map fun ω (p : Fin N × Space d) => ξ p.1 ω p.2

/-- H6. Kolmogorov's bound at a small mesh. -/
def StH6 : Prop := ∀ k q : ℕ, 1 ≤ k → k < q → ∃ C : ℝ, 0 ≤ C ∧ ∀ (d : ℕ) (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (F : Space k → Ω → Space d) (B : ℝ),
  0 ≤ B → (∀ v, Measurable (F v)) → (∀ ω, ContinuousOn (fun v => F v ω) (box k)) →
  (∀ v ∈ box k, ∀ v' ∈ box k, ∫⁻ ω, ENNReal.ofReal (‖F v ω - F v' ω‖ ^ q) ∂P ≤ ENNReal.ofReal (B * ‖v - v'‖ ^ q)) → ∀ (n : ℕ) (s : ℝ), 1 ≤ n → 0 < s →
  P {ω | ¬ ∀ v ∈ box k, ∃ v₀ ∈ grid k n, (∀ i, |v i - v₀ i| ≤ 2 / n) ∧ ‖F v ω - F v₀ ω‖ ≤ s} ≤ ENNReal.ofReal (C * (n : ℝ) ^ ((k : ℝ) - q) * B / s ^ q)

/-- H7. One starting point: the sum of the first `n` bands at the later position is large. -/
def StH7 : Prop := ∀ (d m : ℕ), 1 ≤ m → ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (j : Space m →ₗᵢ[ℝ] Space d) (J : ℕ) (ℓ₀ σ M θ η a : ℝ)
  (Z : ℕ → Space d → Ω → ℝ) (g : ℕ → Space d → Ω → Space m), 1 ≤ J → 0 < ℓ₀ → 0 < σ → 0 < M → 0 < θ → θ ≤ 1 / 4 → 0 < η → 0 < a →
  BandSystem P j J ℓ₀ σ M Z g → Good σ M J m θ η a → ∀ (x₀ : Space d) (n N : ℕ), n ≤ N →
  P {ω | ∑ i ∈ Finset.range n, Z i (walk j J ℓ₀ θ g x₀ ω N) ω ≤ η * n * √m} ≤ ENNReal.ofReal (Real.exp (-(a * η * m * n)))

/-- H8. Two starting points: the `m`-th moment of the distance grows at most by an absolute factor to the power `m` in each step. -/
def StH8 : Prop := ∀ (d m : ℕ), 1 ≤ m → ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (j : Space m →ₗᵢ[ℝ] Space d) (J : ℕ) (ℓ₀ σ M θ : ℝ)
  (Z : ℕ → Space d → Ω → ℝ) (g : ℕ → Space d → Ω → Space m), 0 < ℓ₀ → 0 < σ → 0 < M → 0 < θ → BandSystem P j J ℓ₀ σ M Z g → ∀ (x x' : Space d) (n : ℕ),
  ∫⁻ ω, ENNReal.ofReal (‖walk j J ℓ₀ θ g x ω n - walk j J ℓ₀ θ g x' ω n‖ ^ m) ∂P ≤ ENNReal.ofReal (Real.exp ((4 * θ ^ 2 * M ^ 2 + 1 / 2) * m * n) * ‖x - x'‖ ^ m)

/-- H9. The graph for an abstract system of bands. -/
def StH9 : Prop := ∀ σ₀ σ₁ M : ℝ, 0 < σ₀ → σ₀ ≤ σ₁ → 0 < M → ∃ (J : ℕ) (η c₀ : ℝ), 1 ≤ J ∧ 0 < η ∧ 0 < c₀ ∧ c₀ ≤ 1 / 4 ∧
  ∀ (d k : ℕ), 1 ≤ k → (k : ℝ) ≤ c₀ * d → ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (hor : Space k →ₗᵢ[ℝ] Space d) (ver : Space (d - k) →ₗᵢ[ℝ] Space d)
  (ℓ₀ σ : ℝ) (Z : ℕ → Space d → Ω → ℝ) (g : ℕ → Space d → Ω → Space (d - k)), 0 < ℓ₀ → σ ∈ Icc σ₀ σ₁ → BandSystem P ver J ℓ₀ σ M Z g → ∀ c : Space d, ∀ᵐ ω ∂P,
  ∃ Y : Space k → Space (d - k), ContinuousOn Y (box k) ∧ (∀ v ∈ box k, ‖Y v‖ ≤ ℓ₀) ∧
    let X := fun v => c + ℓ₀ • hor v + ver (Y v)
    ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ v ∈ box k, ∃ v₀ ∈ box k, ‖X v - X v₀‖ ≤ 2 * ell J ℓ₀ n ∧ η * n * √(d - k : ℕ) ≤ ∑ i ∈ Finset.range n, Z i (X v₀) ω

/-- H10. The bands of a white noise with the kernel of H1 form such a system, with constants independent of `d` and `k`. -/
def StH10 : Prop := ∃ σ₀ σ₁ M : ℝ, 0 < σ₀ ∧ σ₀ ≤ σ₁ ∧ 0 < M ∧ ∀ d : ℕ, 1 ≤ d → ∃ K : Space d → ℝ, HigherDimLFPP.IsLFPPKernel K ∧
  ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) (W : WhiteNoiseIndex d → Ω → ℝ), IsWhiteNoise P W → ∀ H : ℕ → Space d → Ω → ℝ, IsBandSequence P W K H →
  ∀ (k J i₀ : ℕ) (ver : Space (d - k) →ₗᵢ[ℝ] Space d), 1 ≤ J → ∃ σ ∈ Icc σ₀ σ₁, ∃ (Z : ℕ → Space d → Ω → ℝ) (g : ℕ → Space d → Ω → Space (d - k)),
    BandSystem P ver J ((2 : ℝ)⁻¹ ^ (J * (i₀ + 1)) / √d) σ M Z g ∧ ∀ᵐ ω ∂P, ∀ n x, ∑ i ∈ Finset.range n, Z i x ω = H (J * (i₀ + n)) x ω - H (J * i₀) x ω

/-- H11a. Two densities and two real scales of the same dyadic block give the same smoothed field up to `o(n)`, uniformly on balls (so `T_α` does not depend on `ρ`). -/
def StH11a : Prop := ∀ d : ℕ, 2 ≤ d → ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (h : Ω → Distribution d), IsLogField h P →
  ∀ (ρ ρ' : SmoothDensity d), ∀ᵐ ω ∂P, ∀ r : ℝ, ∃ e : ℕ → ℝ, Tendsto (fun n => e n / n) atTop (𝓝 0) ∧
    ∀ (n : ℕ) (ε ε' : Scale) (x : Space d), ‖x‖ ≤ r → ε.1 ∈ Icc ((2 : ℝ)⁻¹ ^ (n + 1)) ((2 : ℝ)⁻¹ ^ n) → ε'.1 ∈ Icc ((2 : ℝ)⁻¹ ^ (n + 1)) ((2 : ℝ)⁻¹ ^ n) →
      |smoothed ρ ε (h ω) x - smoothed ρ' ε' (h ω) x| ≤ e n

/-- H11. Lemma 2.2 for a smooth compactly supported kernel: a field `h` with `h ∗ ρ_ε = H_n + o(n)`, also at nearby points. -/
def StH11 : Prop := ∀ d : ℕ, 2 ≤ d → ∀ K : Space d → ℝ, HigherDimLFPP.IsLFPPKernel K → ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) (W : WhiteNoiseIndex d → Ω → ℝ), IsWhiteNoise P W →
  ∀ H : ℕ → Space d → Ω → ℝ, IsBandSequence P W K H → ∃ h : Ω → Distribution d, IsLogField h P ∧ ∀ ρ : SmoothDensity d, ∀ᵐ ω ∂P, ∀ r C : ℝ, ∃ e : ℕ → ℝ,
    Tendsto (fun n => e n / n) atTop (𝓝 0) ∧ ∀ (n : ℕ) (ε : Scale) (x y : Space d), ‖x‖ ≤ r → ‖x - y‖ ≤ C * (2 : ℝ)⁻¹ ^ n → ε.1 ∈ Icc ((2 : ℝ)⁻¹ ^ (n + 1)) ((2 : ℝ)⁻¹ ^ n) →
      |smoothed ρ ε (h ω) x - H n y ω| ≤ e n

/-- H12. Theorem 11.1, the graphs. -/
def StH12 : Prop := ∃ c₀ c₁ : ℝ, 0 < c₀ ∧ c₀ < 1 ∧ 0 < c₁ ∧ ∀ (d : ℕ) (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (h : Ω → Distribution d), IsLogField h P →
  ∀ (ρ : SmoothDensity d) (k : ℕ), 1 ≤ k → (k : ℝ) ≤ c₀ * d → ∀ᵐ ω ∂P, ∀ U : Set (Space d), IsOpen U → U.Nonempty →
    ∃ (a : Fin k → ℝ) (r : ℝ) (f : (Fin k → ℝ) → Fin (d - k) → ℝ), 0 < r ∧ ContinuousOn f (Icc a fun i => a i + r) ∧
      ∀ v ∈ Icc a fun i => a i + r, graphPoint v (f v) ∈ thick ρ (h ω) (c₁ * √d) ∩ U

/-- H13. Theorem 11.1, the covering dimension. -/
def StH13 : Prop := ∃ c₀ c₁ : ℝ, 0 < c₀ ∧ c₀ < 1 ∧ 0 < c₁ ∧ ∀ (d : ℕ) (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (h : Ω → Distribution d), IsLogField h P →
  ∀ ρ : SmoothDensity d, 1 ≤ c₀ * d → ∀ᵐ ω ∂P, ∀ U : Set (Space d), IsOpen U → U.Nonempty → ∀ α, 0 < α → α ≤ c₁ * √d →
    ((⌊c₀ * d⌋₊ : ℕ) : WithBot ℕ∞) ≤ coveringDim ↥(thick ρ (h ω) α ∩ U)

/-- H14. `α_c(d)` has order `√d`; the lower bound for every `d ≥ 3`. (Uses the bounds `0 < α_c(d) ≤ √(2(d-1))` of Theorem 1.1.) -/
def StH14 : Prop := (∀ d : ℕ, 3 ≤ d → 0 < alphaC d ∧ alphaC d ≤ √(2 * ((d : ℝ) - 1))) → ∃ c : ℝ, 0 < c ∧ ∀ d : ℕ, 3 ≤ d → c * √d ≤ alphaC d ∧ alphaC d ≤ √2 * √d

end ThickPoints.RT7
