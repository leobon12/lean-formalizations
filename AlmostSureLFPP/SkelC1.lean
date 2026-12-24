import AlmostSureLFPP.SkelVoc
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Def

/-!
# Exact statements of the steps J8 to J12 (tools of Part C)

**Remarks.**
* J8 also says that the law is determined by the covariance and that a small spectral density gives a small field on `Q_R`. Both are needed by C4, C5 (the remainder `S`), J12.
* J9 is one inequality `|ϱ̂(s)| ≤ a k̂(t)` for `|t| ≤ |s|`, `|s| ≥ S(a)`; the two forms which are used follow (`t = 2^{-L}s`; and `∫_{2^{-L}s}^{s} |K̂|² t^{d-1} dt`). The form with `∫_{2^{-L}|s|}^∞` is not enough for C5: there the upper limit is `|ζ| = 2^n s`, not `∞`.
* J11(b) is about *near*-minimizers `P_n`: in the class of the piecewise `C¹` paths the infimum is not attained, and C4, C5 need a measurable choice (from countably many polygons).
* J12(b): the supports of the kernels `κ_k → heat kernel` cannot be in one ball. They are in the ball of radius `C₀(k+1)`, and the fields are close down to `ε = 2^{-k}` (not only for `ε ≥ 2^{-V}`, `V` fixed). C3 and C2 need this rate: see `SkelC3.lean`.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology Set
open PositiveQMetric NonposCharge
open HigherDimLQGMetric (IsNormalizedLGF ofCont lfppLen IsPiecewiseC1Path)
open HigherDimLFPP.DGZ (cbox obox)
open scoped ENNReal NNReal

namespace AlmostSureLFPP.Skel

variable {d : ℕ}

/-! ### J8 -/

/-- `∫ f(x) cos(2π⟨x,ζ⟩) dx`: the Fourier transform of an integrable even function. -/
def cosT (f : Space d → ℝ) (ζ : Space d) : ℝ := ∫ x, f x * Real.cos (2 * Real.pi * inner ℝ x ζ)

/-- a spectral density with two moments: `s ≥ 0`, even, `(1+|ζ|)² s` integrable (so `s` is integrable) -/
structure IsSpec (s : Space d → ℝ) : Prop where
  nonneg : ∀ ζ, 0 ≤ s ζ
  even : ∀ ζ, s (-ζ) = s ζ
  integrable : Integrable fun ζ => (1 + ‖ζ‖) ^ 2 * s ζ

/-- a centred Gaussian field, continuous for every `ω` -/
structure IsCGauss {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (N : Ω → C(Space d, ℝ)) : Prop where
  measurable : Measurable N
  gaussian : IsGaussianProcess (fun x ω => N ω x) P
  centered : ∀ x, ∫ ω, N ω x ∂P = 0

/-- `E N(x)N(y) = ∫ s(ζ) cos(2π⟨x-y,ζ⟩) dζ` -/
def HasSpec {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (N : Ω → C(Space d, ℝ)) (s : Space d → ℝ) : Prop :=
  ∀ x y, ∫ ω, N ω x * N ω y ∂P = cosT s (x - y)

/-- **J8.** (a) Every spectral density has a continuous centred Gaussian field. (b) On `Q_R` its supremum is bounded by the density: `E sup_{Q_R} |N| ≤ C_R (∫(1+|ζ|)² s)^{1/2}`. (c) A continuous centred Gaussian field is determined in law by its covariance. -/
def StJ8 (d : ℕ) : Prop := 1 ≤ d →
  (∀ s : Space d → ℝ, IsSpec s → ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P) (N : Ω → C(Space d, ℝ)), IsCGauss P N ∧ HasSpec P N s) ∧
  (∀ R : ℝ, ∃ C : ℝ, 0 < C ∧ ∀ s : Space d → ℝ, IsSpec s → ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (N : Ω → C(Space d, ℝ)), IsCGauss P N → HasSpec P N s →
    ∫⁻ ω, ⨆ x ∈ cbox (0 : Space d) R, ENNReal.ofReal |N ω x| ∂P ≤ ENNReal.ofReal (C * √(∫ ζ, (1 + ‖ζ‖) ^ 2 * s ζ))) ∧
  ∀ {Ω Ω' : Type} [MeasurableSpace Ω] [MeasurableSpace Ω'] (P : Measure Ω) (P' : Measure Ω') [IsProbabilityMeasure P] [IsProbabilityMeasure P'] (N : Ω → C(Space d, ℝ)) (N' : Ω' → C(Space d, ℝ)),
    IsCGauss P N → IsCGauss P' N' → (∀ x y, ∫ ω, N ω x * N ω y ∂P = ∫ ω, N' ω x * N' ω y ∂P') → P.map N = P'.map N'

/-! ### J9 -/

/-- **J9 (a kernel with a fat Fourier tail).** For every `ϱ` there is `k ≥ 0` (radial, smooth, compact support, integral one) with `k̂ ≥ 0` such that for every `a > 0` there is `S` with `|ϱ̂(s)| ≤ a k̂(t)` for `|s| ≥ S`, `|t| ≤ |s|`. -/
def StJ9 (d : ℕ) : Prop := 1 ≤ d → ∀ ϱ : Mollifier d, ∃ k : Mollifier d, (∀ t, 0 ≤ cosT k.1 t) ∧ ∀ a : ℝ, 0 < a → ∃ S : ℝ, ∀ s t : Space d, S ≤ ‖s‖ → ‖t‖ ≤ ‖s‖ → |cosT ϱ.1 s| ≤ a * cosT k.1 t

/-! ### J10 -/

/-- **J10 (independent micro-noise costs a constant).** `V` a continuous centred Gaussian field with variances `≤ σ²` and covariances `≤ γ` at points which are not in a common cube of radius `ρ`; `μ` a deterministic measure of mass `≤ 1` with mass `≤ m` in every cube of radius `ρ`.
Then `∫ e^{ψV} dμ ≤ 2e^{ψ²σ²/2}` off probability `C(γ+m)`; `C` depends on `ψ, σ` only. (For a curve `P` in the metric of `e^{ψφ}`: `μ` is the image of the length measure, `wTime ψ φ P`, under `P`; `V` is the noise added to `φ`.) -/
def StJ10 : Prop := ∀ ψ σ : ℝ, ∃ C : ℝ, 0 < C ∧ ∀ {d : ℕ} {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (V : Ω → C(Space d, ℝ)), IsCGauss P V → (∀ x, ∫ ω, V ω x ^ 2 ∂P ≤ σ ^ 2) →
  ∀ ρ γ m : ℝ, 0 ≤ γ → 0 ≤ m → (∀ x y, y ∉ cbox x ρ → |∫ ω, V ω x * V ω y ∂P| ≤ γ) →
    ∀ μ : Measure (Space d), μ univ ≤ 1 → (∀ x, μ (cbox x ρ) ≤ ENNReal.ofReal m) →
      P {ω | ENNReal.ofReal (2 * Real.exp (ψ ^ 2 * σ ^ 2 / 2)) < ∫⁻ x, ENNReal.ofReal (Real.exp (ψ * V ω x)) ∂μ} ≤ ENNReal.ofReal (C * (γ + m))

/-! ### J11 -/

/-- the measure `e^{ψφ(P(t))}|P'(t)| dt` on the time interval `[0,1]` of a piecewise `C¹` path: its mass is the length of `P` in the metric of `e^{ψφ}` -/
def wTime (ψ : ℝ) (φ : Space d → ℝ) (P : ℝ → Space d) : Measure ℝ := (volume.restrict (Icc 0 1)).withDensity fun t => ENNReal.ofReal (Real.exp (ψ * φ (P t)) * ‖deriv P t‖)

theorem wTime_univ (ψ : ℝ) (φ : Space d → ℝ) (P : ℝ → Space d) : wTime ψ φ P univ = lfppLen ψ φ P := by
  rw [wTime, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]; rfl

/-- **J11(a) (cutting).** `P` a curve on `[a,b]`, `μ` a measure of mass `≤ 1` without atoms on the times. One can cut out `N ≤ 1/η` time intervals `(s_i,t_i)`, in this order and disjoint, each with its two ends in a common cube of radius `r`,
such that the times which are left give mass `≤ η` to every cube of radius `r`. -/
def StJ11a : Prop := ∀ {d : ℕ} (P : ℝ → Space d) (a b : ℝ), a ≤ b → ContinuousOn P (Icc a b) → ∀ μ : Measure ℝ, NullSingletonClass μ → μ (Icc a b) ≤ 1 → ∀ r η : ℝ, 0 < r → 0 < η →
  ∃ (N : ℕ) (s t : Fin N → ℝ), N * η ≤ 1 ∧ (∀ i, a ≤ s i ∧ s i ≤ t i ∧ t i ≤ b ∧ ∃ x, P (s i) ∈ cbox x r ∧ P (t i) ∈ cbox x r) ∧ (∀ i j, i < j → t i ≤ s j) ∧
    ∀ x, μ {τ | τ ∈ Icc a b ∧ (∀ i, τ ∉ Ioo (s i) (t i)) ∧ P τ ∈ cbox x r} ≤ ENNReal.ofReal η

/-- **J11(b) (no micro-atoms if the limit is a metric).** `F_n` the metric of `e^{ψφ_n}` (put the unit into `φ_n`: `c e^{ψφ} = e^{ψ(φ + log c/ψ)}`), `F_n → D` in the lsc topology, `D` a separating lsc metric, `A, B ⊆ Q_R` compact, `limsup F_n(A,B;Q_R) ≤ D(A,B;Q_R) < ∞`,
`P_n` paths in `Q_R` from `A` to `B` of length `≤ F_n(A,B;Q_R) + δ_n`, `δ_n → 0`. Then for all `ε_n → 0` the largest mass of `P_n` in a cube of radius `ε_n` tends to `0`. -/
def StJ11b (d : ℕ) : Prop := ∀ (ψ : ℝ), 0 < ψ → ∀ (φ : ℕ → C(Space d, ℝ)) (D : LSCMetric (Space d)), Assembly.EpiConverges (fun n p => weightedDistanceIn ψ (φ n) univ p.1 p.2) D →
  ∀ (R : ℝ) (A B : Set (Space d)), IsCompact A → IsCompact B → A ⊆ cbox 0 R → B ⊆ cbox 0 R →
    intSetDist D.toExtMetric (cbox 0 R) A B < ∞ → limsup (fun n => weightedSetDistanceIn ψ (φ n) (cbox 0 R) A B) atTop ≤ intSetDist D.toExtMetric (cbox 0 R) A B →
      ∀ (Q : ℕ → ℝ → Space d) (x y : ℕ → Space d) (δ : ℕ → ℝ≥0∞), (∀ n, x n ∈ A ∧ y n ∈ B ∧ IsPiecewiseC1Path (Q n) (x n) (y n) ∧ MapsTo (Q n) (Icc 0 1) (cbox 0 R) ∧
        lfppLen ψ (φ n) (Q n) ≤ weightedSetDistanceIn ψ (φ n) (cbox 0 R) A B + δ n) → Tendsto δ atTop (𝓝 0) →
        ∀ e : ℕ → ℝ, Tendsto e atTop (𝓝 0) → Tendsto (fun n => ⨆ z : Space d, wTime ψ (φ n) (Q n) {t | Q n t ∈ cbox z (e n)}) atTop (𝓝 0)

/-! ### J12 -/

/-- **J12(a) (the sharp field smoothed at a smaller scale)**, one cell: uniformly for all depths `v ≥ 0` and all cubes of size `2^{-v}`, `h_v ∗ ϱ_{2^{-v-k}}` is close to `h_v = H_v + G` for `k ≥ k₀`. (The difference does not see constants; the scales `≥ 2^{-v}` have a gradient of size `2^v`.)
For a fixed cube `Q_R` and `v ≤ V` one gets the same by covering `Q_R` with `≤ C(R 2^V + 1)^d` cells; this is what C3 uses. CU uses the cells. -/
def StJ12a (d : ℕ) [NeZero d] : Prop := ∀ (K : NoiseKernel d) (ϱ : Mollifier d) (η : ℝ), 0 < η → ∃ k₀ : ℕ, ∀ k : ℕ, k₀ ≤ k → ∀ v : ℝ, 0 ≤ v → ∀ {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} (S : Setup K P) (y : Space d),
  P {ω | ∃ x ∈ cbox y ((2 : ℝ) ^ (-v)), η < |mollify ϱ ⟨(2 : ℝ) ^ (-(v + k)), Real.rpow_pos_of_pos two_pos _⟩ (ofCont (S.hcut .sphere ((2 : ℝ) ^ (-v)) ω)) x - S.hcut .sphere ((2 : ℝ) ^ (-v)) ω x|} ≤ ENNReal.ofReal η

/-- **a sequence of kernels near the heat kernel** (`d = 2`): the support of `κ_k` is in the ball of radius `C₀(k+1)`, and on a cube of size `ε` the fields `h ∗ κ_{k,ε}` and `h ∗ p_{ε²/2}` differ by more than `η` with probability `≤ C e^{-cη²(k+1)²}`, for all `k`, `η`, `ε`.
(The difference of the kernels has mass `0`, so the law of the difference of the fields in units of `ε` does not depend on the cube and on `ε`; its standard deviation and gradient are `O(1/k)`.) The rate is needed: CU compares with a power of the radius `C₀(k+1)`.
Consequence, used in C3: for `R`, `η` and `k ≥ k₀(R,η)` the fields differ by at most `η` on `Q_R` off probability `η`, for every `ε ∈ [2^{-k},1]` (`≤ C(R2^k+1)²` cells). -/
structure NearHeat (κ : ℕ → Mollifier 2) : Prop where
  supp : ∃ C₀ : ℝ, 0 < C₀ ∧ ∀ (k : ℕ), tsupport (κ k).1 ⊆ Metric.closedBall 0 (C₀ * (k + 1))
  cell : ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ (k : ℕ) (η : ℝ), 0 < η → ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (h : Ω → Distribution 2) (X : Scale → Ω → C(Space 2, ℝ)),
    IsNormalizedLGF h P → IsHeatConvolution P h X → ∀ (ε : Scale) (y : Space 2), P {ω | ∃ x ∈ cbox y ε.1, η < |mollify (κ k) ε (h ω) x - X ε ω x|} ≤ ENNReal.ofReal (C * Real.exp (-(c * η ^ 2 * (k + 1) ^ 2)))

/-- **J12(b).** For every `ϱ` there are kernels near the heat kernel
(low) with `|κ̂_k(2^k t)| ≤ |ϱ̂(t)|` for all `t` (`κ_k = θ_k ∗ ϱ_{2^{-k}}`, `θ_k` a cut-off heat kernel), and
(high) with `|ϱ̂(s)| ≤ κ̂_k(2^{-L}s)` for all `s`, for some `L = L(k)` (`κ_k = (1-1/(k+1))θ_k + (1/(k+1)) k_fat`, `k_fat` from J9). -/
def StJ12b : Prop := ∀ ϱ : Mollifier 2,
  (∃ κ : ℕ → Mollifier 2, NearHeat κ ∧ ∀ (k : ℕ) (t : Space 2), |cosT (κ k).1 ((2 : ℝ) ^ k • t)| ≤ |cosT ϱ.1 t|) ∧
  ∃ κ : ℕ → Mollifier 2, NearHeat κ ∧ ∀ k : ℕ, ∃ L : ℕ, ∀ s : Space 2, |cosT ϱ.1 s| ≤ cosT (κ k).1 (((2 : ℝ) ^ L)⁻¹ • s)

end AlmostSureLFPP.Skel
