import OddDimQuantumCones.BrTheoremA
import OddDimQuantumCones.BrTheoremB
import OddDimQuantumCones.BrTheoremC
import OddDimQuantumCones.BrCorollary74
import OddDimQuantumCones.TfMain
import OddDimQuantumCones.ShFinal
import OddDimQuantumCones.RsMain
import OddDimQuantumCones.MsTheorem73
import LBMHigherDim.Frozen.CopyIsBMPath
import LBMHigherDim.Frozen.CopyQd
import GMCTilings.Frozen.LgfRadialLaw
import HigherDimLQGMetric.Frozen.IsNormalizedLGF
import HigherDimLQGMetric.Frozen.SphereAvg
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import LBMHigherDim.Frozen.Subcritical
import GMCTilings.Frozen.Coupling
import GMCTilings.Frozen.FirstPassage
import GMCTilings.Frozen.IsFirstPassageLimit
import OddDimQuantumCones.Frozen.IsQuantumCone
import LBMHigherDim.Frozen.TvDist
import LBMHigherDim.Frozen.ZoomField
import LBMHigherDim.Frozen.ZoomPassage
import LBMHigherDim.Frozen.BallOpens
import HigherDimLQGMetric.Frozen.DistOnMeasurableSpace
import HigherDimLQGMetric.Frozen.RestrictTo
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Data.Matrix.Mul
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Def
import OddDimQuantumCones.Frozen.IsWienerIntegral
import GMCTilings.Frozen.PathShift
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
import Mathlib.Probability.Kernel.Composition.Comp
import Mathlib.Topology.Instances.NNReal.Lemmas
import Mathlib.Analysis.Asymptotics.Defs

/-!
# Odd-dimensional log-correlated fields and quantum cones: the main theorems

The main results of the paper *Odd-Dimensional Fields and Quantum Cones*. Numbers in brackets are those of the paper. `q_d` is
`LBMHigherDim.Copy.qd d`; its Fourier transform is written out as an integral.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

namespace OddDimQuantumCones.Proofs

section
open MeasureTheory
open HigherDimLQGMetric

/-- **Theorem A, (2.3)** (`d` odd, `d > 2`). For a whole-space log-correlated Gaussian field `h` with `h_1(0) = 0` and a standard
two-sided Brownian motion `B` (possibly on another probability space), the radial process `S_t = h_{e^{−t}}(0)` and the moving average
`t ↦ ∫_0^∞ q_d(u)(B_{t−u} − B_{−u}) du` (almost surely a Lebesgue integral for every `t`) have measurable continuous versions with the
same law on `C(ℝ, ℝ)`, namely `lgfRadialLaw d`. -/
theorem theoremA (d : ℕ) (hodd : Odd d) (hd : 2 < d)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {h : Ω → DistRd d}
    (hh : IsNormalizedLGF h P)
    {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P'] {B : Ω' → C(ℝ, ℝ)}
    (hB : LBMHigherDim.Copy.IsBMPath B P') :
    ∃ (X : Ω → C(ℝ, ℝ)) (Y : Ω' → C(ℝ, ℝ)), Measurable X ∧ Measurable Y ∧
      (∀ᵐ ω ∂P, ∀ t : ℝ, X ω t = sphereAvg (h ω) (Real.exp (-t)) 0) ∧
      (∀ᵐ ω ∂P', ∀ t : ℝ,
        MeasureTheory.IntegrableOn (fun u => LBMHigherDim.Copy.qd d u * (B ω (t - u) - B ω (-u))) (Set.Ioi 0) ∧
          Y ω t = ∫ u in Set.Ioi (0 : ℝ), LBMHigherDim.Copy.qd d u * (B ω (t - u) - B ω (-u))) ∧
      P.map X = GMCTilings.lgfRadialLaw d ∧ P'.map Y = GMCTilings.lgfRadialLaw d :=
  @OddDimQuantumCones.Br.theoremA d hodd hd _ _ _ _ _ hh _ _ _ _ _ hB
end

section
open MeasureTheory

/-- **(2.4), Lemma 4.2** (`d` odd, `d > 2`): `q_d ∈ L¹(0, ∞)` and, for every real `ξ`,
`∫_0^∞ q_d(t) e^{−iξt} dt = Γ(d/2) Γ(1 + iξ/2) / Γ(d/2 + iξ/2)`. -/
theorem transferFunction_eq (d : ℕ) (hodd : Odd d) (hd : 2 < d) (ξ : ℝ) :
    IntegrableOn (LBMHigherDim.Copy.qd d) (Set.Ioi 0) ∧
      ∫ t in Set.Ioi (0 : ℝ), (LBMHigherDim.Copy.qd d t : ℂ) * Complex.exp (-((ξ : ℂ) * t * Complex.I)) =
        Complex.Gamma ((d : ℂ) / 2) * Complex.Gamma (1 + (ξ : ℂ) / 2 * Complex.I) /
          Complex.Gamma ((d : ℂ) / 2 + (ξ : ℂ) / 2 * Complex.I) :=
  @OddDimQuantumCones.Tf.transferFunction_eq d hodd hd ξ
end

section
open MeasureTheory Filter Topology

/-- **(2.5), Corollary 4.3** (`d = 2m + 1 > 2`): for `ξ ≠ 0`,
`|∫_0^∞ q_d(t) e^{−iξt} dt|² = 2^{d−2} Γ(d/2)² ξ coth(πξ/2) / ∏_{j<m} (ξ² + (2j+1)²)`, and the right side tends to the value of the left
side at `ξ = 0` as `ξ → 0`. (The paper defines the right side at `ξ = 0` by continuity.) -/
theorem corollary43 (d m : ℕ) (hdm : d = 2 * m + 1) (hd : 2 < d) :
    (∀ ξ : ℝ, ξ ≠ 0 →
      ‖∫ t in Set.Ioi (0 : ℝ), (LBMHigherDim.Copy.qd d t : ℂ) * Complex.exp (-((ξ : ℂ) * t * Complex.I))‖ ^ 2 =
        2 ^ (d - 2) * Real.Gamma ((d : ℝ) / 2) ^ 2 *
            (ξ * Real.cosh (Real.pi * ξ / 2) / Real.sinh (Real.pi * ξ / 2)) /
          ∏ j ∈ Finset.range m, (ξ ^ 2 + (2 * (j : ℝ) + 1) ^ 2)) ∧
    Tendsto (fun ξ : ℝ => 2 ^ (d - 2) * Real.Gamma ((d : ℝ) / 2) ^ 2 *
            (ξ * Real.cosh (Real.pi * ξ / 2) / Real.sinh (Real.pi * ξ / 2)) /
          ∏ j ∈ Finset.range m, (ξ ^ 2 + (2 * (j : ℝ) + 1) ^ 2)) (𝓝[≠] 0)
      (𝓝 (‖∫ t in Set.Ioi (0 : ℝ), (LBMHigherDim.Copy.qd d t : ℂ) * Complex.exp (-((0 : ℂ) * t * Complex.I))‖ ^ 2)) :=
  @OddDimQuantumCones.Tf.corollary43 d m hdm hd
end

section
open MeasureTheory

/-- **Theorem B** (`d` odd, `d > 2`, `γ ∈ (0, √(2d))`, `β < Q = d/γ + γ/2`, `a = Q − β`): almost surely every first passage `σ_b`
(`b > 0`) of `S_t − at` to `−b` is attained; and there is a probability law `μ` on `C(ℝ, ℝ)` such that, for every `T`, the law of
`(S_{σ_b+s} − S_{σ_b})_{s ≥ T}` tends to the restriction of `μ` in total variation as `b → ∞`, and `S_0 = 0` `μ`-almost surely. -/
theorem theoremB (d : ℕ) (hodd : Odd d) (hd : 2 < d) {γ : ℝ} (hγ : LBMHigherDim.Subcritical d γ) {β : ℝ}
    (hβ : β < GMCTilings.coupling d γ) :
    (∀ᵐ S ∂(GMCTilings.lgfRadialLaw d), ∀ b : ℝ, 0 < b →
      S (GMCTilings.firstPassage (GMCTilings.coupling d γ - β) S b) -
          (GMCTilings.coupling d γ - β) * GMCTilings.firstPassage (GMCTilings.coupling d γ - β) S b = -b ∧
        ∀ t < GMCTilings.firstPassage (GMCTilings.coupling d γ - β) S b,
          -b < S t - (GMCTilings.coupling d γ - β) * t) ∧
    ∃ μ : Measure C(ℝ, ℝ), IsProbabilityMeasure μ ∧
      GMCTilings.IsFirstPassageLimit d (GMCTilings.coupling d γ - β) μ ∧ ∀ᵐ S ∂μ, S 0 = 0 :=
  @OddDimQuantumCones.Br.theoremB d hodd hd _ hγ _ hβ
end

section
open MeasureTheory Filter Topology
open HigherDimLQGMetric
open HigherDimLFPP (Rd)

/-- **Theorem C** (`d` odd, `d > 2`, `γ ∈ (0, √(2d))`, `β < Q`): a β-quantum cone (Definition 2.1) exists; and for every deterministic
centre `z`, every `R > 0`, every whole-space field `h` with `h_1(0) = 0` and every β-quantum cone `h⋆`, the laws of `h^{σ_b,b}|_{B(0,R)}`
converge to the law of `h⋆|_{B(0,R)}` in total variation as `b → ∞`. -/
theorem theoremC (d : ℕ) (hodd : Odd d) (hd : 2 < d) {γ : ℝ} (hγ : LBMHigherDim.Subcritical d γ) {β : ℝ}
    (hβ : β < GMCTilings.coupling d γ) :
    (∃ (Ω' : Type) (_ : MeasurableSpace Ω') (P' : Measure Ω') (_ : IsProbabilityMeasure P') (hs : Ω' → DistRd d),
      IsQuantumCone hodd hd hγ hβ hs P') ∧
    ∀ (z : Rd d) (R : ℝ), 0 < R →
      ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {h : Ω → DistRd d},
        IsNormalizedLGF h P →
      ∀ {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P'] {hs : Ω' → DistRd d},
        IsQuantumCone hodd hd hγ hβ hs P' →
        (∀ b : ℝ, AEMeasurable (fun ω => restrictTo (LBMHigherDim.ballOpens d R)
          (LBMHigherDim.zoomField (GMCTilings.coupling d γ) β z
            (LBMHigherDim.zoomPassage (GMCTilings.coupling d γ) β z b (h ω)) b (h ω))) P) ∧
        Tendsto (fun b : ℝ => LBMHigherDim.tvDist
          (P.map fun ω => restrictTo (LBMHigherDim.ballOpens d R)
            (LBMHigherDim.zoomField (GMCTilings.coupling d γ) β z
              (LBMHigherDim.zoomPassage (GMCTilings.coupling d γ) β z b (h ω)) b (h ω)))
          (P'.map fun ω => restrictTo (LBMHigherDim.ballOpens d R) (hs ω))) atTop (𝓝 0) :=
  @OddDimQuantumCones.Br.theoremC d hodd hd _ hγ _ hβ
end

section
open MeasureTheory Filter Topology
open HigherDimLQGMetric

/-- **Theorem 7.1** (`d = 2m + 1 ≥ 3`): the radial process `S_t = h_{e^{−t}}(0)` has a modification `X` whose paths are `C^{m−1}` with
locally `α`-Hölder `(m−1)`st derivative for every `α ∈ (0, 1)`; the increment variance of `X^{(m−1)}` is of order `r² log(1/|r|)` as
`r → 0`, from above and below, uniformly in `t`; and at no `t` do the difference quotients of `X^{(m−1)}` converge in `L²(P)`. -/
theorem theorem71 (d m : ℕ) (hdm : d = 2 * m + 1) (hd : 3 ≤ d)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {h : Ω → DistRd d}
    (hh : IsNormalizedLGF h P) :
    ∃ X : Ω → ℝ → ℝ,
      (∀ t : ℝ, ∀ᵐ ω ∂P, X ω t = sphereAvg (h ω) (Real.exp (-t)) 0) ∧
      (∀ ω, ContDiff ℝ ((m - 1 : ℕ) : WithTop ℕ∞) (X ω) ∧
        ∀ α ∈ Set.Ioo (0 : ℝ) 1, ∀ T : ℝ, ∃ C : ℝ, ∀ s ∈ Set.Icc (-T) T, ∀ t ∈ Set.Icc (-T) T,
          |iteratedDeriv (m - 1) (X ω) s - iteratedDeriv (m - 1) (X ω) t| ≤ C * |s - t| ^ α) ∧
      (∃ c C δ : ℝ, 0 < c ∧ 0 < C ∧ 0 < δ ∧ ∀ t r : ℝ, r ≠ 0 → |r| < δ →
        c * (r ^ 2 * Real.log (1 / |r|)) ≤
            ∫ ω, (iteratedDeriv (m - 1) (X ω) (t + r) - iteratedDeriv (m - 1) (X ω) t) ^ 2 ∂P ∧
          ∫ ω, (iteratedDeriv (m - 1) (X ω) (t + r) - iteratedDeriv (m - 1) (X ω) t) ^ 2 ∂P ≤
            C * (r ^ 2 * Real.log (1 / |r|))) ∧
      ∀ t : ℝ, ¬ ∃ Z : Ω → ℝ, MemLp Z 2 P ∧
        Tendsto (fun r : ℝ => eLpNorm (fun ω =>
            (iteratedDeriv (m - 1) (X ω) (t + r) - iteratedDeriv (m - 1) (X ω) t) / r - Z ω) 2 P)
          (𝓝[≠] 0) (𝓝 0) :=
  @OddDimQuantumCones.Sh.theorem71 d m hdm hd _ _ _ _ _ hh
end

section
open MeasureTheory ProbabilityTheory

/-- **Proposition 7.2** (`d = 2m + 1 > 2`): (i) `ξ ↦ |Q_d(ξ)|²` is not a rational function on `ℝ`; (ii) there is no finite-dimensional
linear time-invariant Gaussian state-space model `dY = AY dt + b dW` (stationary, driven by a two-sided Brownian motion) whose
integrated scalar output `t ↦ ∫_0^t c^⊤ Y_u du` has the law of the radial process `S`, that is, whose output `c^⊤ Y` has the law of
`∂_t S`. No condition on `A` is made, and `Y` need not be adapted to `W`. -/
theorem proposition72 (d m : ℕ) (hdm : d = 2 * m + 1) (hd : 2 < d) :
    (¬ ∃ p q : Polynomial ℝ, q ≠ 0 ∧ ∀ ξ : ℝ,
      ‖∫ t in Set.Ioi (0 : ℝ), (LBMHigherDim.Copy.qd d t : ℂ) * Complex.exp (-((ξ : ℂ) * t * Complex.I))‖ ^ 2 *
          q.eval ξ = p.eval ξ) ∧
    ¬ ∃ (n : ℕ) (A : Matrix (Fin n) (Fin n) ℝ) (b c : Fin n → ℝ) (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω)
        (_ : IsProbabilityMeasure P) (W : Ω → C(ℝ, ℝ)) (Y : Ω → C(ℝ, Fin n → ℝ)),
      LBMHigherDim.Copy.IsBMPath W P ∧ Measurable Y ∧
      IsGaussianProcess (fun (p : ℝ × Fin n) (ω : Ω) => Y ω p.1 p.2) P ∧
      (∀ r : ℝ, P.map (fun ω (t : ℝ) => Y ω (t + r)) = P.map (fun ω (t : ℝ) => Y ω t)) ∧
      (∀ᵐ ω ∂P, ∀ s t : ℝ, s ≤ t →
        Y ω t - Y ω s = (∫ u in s..t, A.mulVec (Y ω u)) + (W ω t - W ω s) • b) ∧
      P.map (fun ω (t : ℝ) => ∫ u in (0 : ℝ)..t, c ⬝ᵥ Y ω u) =
        (GMCTilings.lgfRadialLaw d).map (fun S (t : ℝ) => S t) :=
  @OddDimQuantumCones.Rs.proposition72 d m hdm hd
end

section
open MeasureTheory ProbabilityTheory
open scoped NNReal

/-- **Theorem 7.3** (every integer `d > 2`; `B` a two-sided Brownian motion, `S` its moving average with kernel `q_d`, `H_d = 1 − K_d`,
`K_d(x) = (1 − e^{−2x})^{(d−2)/2}`). The memory profile `M_t(r) = −∫_{−∞}^t H_d(r + t − s) dB_s` has a version with measurable states
`M_t ∈ C(ℝ≥0, ℝ)`, jointly continuous in `(t, r)`; it evolves by (7.7) and (7.8) with `W = θ_t B`; `M` (for `t ∈ ℝ`) and `(S, M)` (for
`t ≥ 0`) are time-homogeneous Markov processes for the filtration `σ(B_v − B_s : s, v ≤ t)`, whose kernels are the laws of the solutions
of (7.7) and (7.8) from arbitrary initial states and form semigroups. -/
theorem theorem73 (d : ℕ) (hd : 2 < d) {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {B : Ω → C(ℝ, ℝ)} (hB : LBMHigherDim.Copy.IsBMPath B P) :
    ∃ M : Ω → ℝ → C(ℝ≥0, ℝ),
      -- (7.6) and the version: `M_t(r) = −∫_{−∞}^t H_d(r + t − s) dB_s` a.s.; measurable states; joint continuity
      (∀ (t : ℝ) (r : ℝ≥0), IsWienerIntegral B
        (fun s => -(Set.Iic t).indicator
          (fun s => 1 - (1 - Real.exp (-2 * ((r : ℝ) + t - s))) ^ (((d : ℝ) - 2) / 2)) s)
        (fun ω => M ω t r) P) ∧
      (∀ t : ℝ, Measurable fun ω => M ω t) ∧
      (∀ ω, Continuous fun p : ℝ × ℝ≥0 => M ω p.1 p.2) ∧
      -- (7.7): `∫_0^u H_d(r + u − v) dW_v = M_t(r + u) − M_{t+u}(r)`, `W = θ_t B`
      (∀ (t : ℝ) (u r : ℝ≥0), IsWienerIntegral (fun ω => GMCTilings.pathShift t (B ω))
        ((Set.Icc 0 (u : ℝ)).indicator
          (fun v => 1 - (1 - Real.exp (-2 * ((r : ℝ) + u - v))) ^ (((d : ℝ) - 2) / 2)))
        (fun ω => M ω t (r + u) - M ω (t + u) r) P) ∧
      -- (7.8): `∫_0^u K_d(u − v) dW_v = S_{t+u} − S_t − M_t(u) + M_t(0)`, `W = θ_t B`
      (∀ (t : ℝ) (u : ℝ≥0), IsWienerIntegral (fun ω => GMCTilings.pathShift t (B ω))
        ((Set.Icc 0 (u : ℝ)).indicator (fun v => (1 - Real.exp (-2 * ((u : ℝ) - v))) ^ (((d : ℝ) - 2) / 2)))
        (fun ω => (∫ x in Set.Ioi (0 : ℝ), LBMHigherDim.Copy.qd d x * (B ω (t + u - x) - B ω (-x))) -
          (∫ x in Set.Ioi (0 : ℝ), LBMHigherDim.Copy.qd d x * (B ω (t - x) - B ω (-x))) - M ω t u + M ω t 0) P) ∧
      -- the Markov property of `M` and of `(S, M)`, the kernels, and the evolution from any initial state
      ∃ (κ : ℝ≥0 → Kernel C(ℝ≥0, ℝ) C(ℝ≥0, ℝ)) (κ' : ℝ≥0 → Kernel (ℝ × C(ℝ≥0, ℝ)) (ℝ × C(ℝ≥0, ℝ))),
        (∀ u, IsMarkovKernel (κ u)) ∧ (∀ u, IsMarkovKernel (κ' u)) ∧
        (∀ (t : ℝ) (u : ℝ≥0) (A : Set C(ℝ≥0, ℝ)), MeasurableSet A →
          condExp (MeasurableSpace.comap (fun ω (p : Set.Iic t × Set.Iic t) => B ω p.1 - B ω p.2)
              MeasurableSpace.pi) P (fun ω => A.indicator (fun _ => (1 : ℝ)) (M ω (t + u)))
            =ᵐ[P] fun ω => (κ u (M ω t)).real A) ∧
        (∀ (t u : ℝ≥0) (A : Set (ℝ × C(ℝ≥0, ℝ))), MeasurableSet A →
          condExp (MeasurableSpace.comap (fun ω (p : Set.Iic (t : ℝ) × Set.Iic (t : ℝ)) => B ω p.1 - B ω p.2)
              MeasurableSpace.pi) P
            (fun ω => A.indicator (fun _ => (1 : ℝ))
              (∫ x in Set.Ioi (0 : ℝ), LBMHigherDim.Copy.qd d x * (B ω (t + u - x) - B ω (-x)), M ω (t + u)))
            =ᵐ[P] fun ω => (κ' u (∫ x in Set.Ioi (0 : ℝ), LBMHigherDim.Copy.qd d x * (B ω (t - x) - B ω (-x)),
              M ω t)).real A) ∧
        (∀ u v : ℝ≥0, κ (u + v) = Kernel.comp (κ v) (κ u)) ∧
        (∀ u v : ℝ≥0, κ' (u + v) = Kernel.comp (κ' v) (κ' u)) ∧
        ∀ (x : ℝ) (m : C(ℝ≥0, ℝ)) {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} {W : Ω' → C(ℝ, ℝ)},
          LBMHigherDim.Copy.IsBMPath W P' →
          ∃ (X : Ω' → ℝ≥0 → ℝ) (Y : Ω' → ℝ≥0 → C(ℝ≥0, ℝ)),
            (∀ u, Measurable fun ω => X ω u) ∧ (∀ u, Measurable fun ω => Y ω u) ∧
            (∀ ω, Continuous fun p : ℝ≥0 × ℝ≥0 => Y ω p.1 p.2) ∧
            (∀ u r : ℝ≥0, IsWienerIntegral W
              ((Set.Icc 0 (u : ℝ)).indicator
                (fun v => 1 - (1 - Real.exp (-2 * ((r : ℝ) + u - v))) ^ (((d : ℝ) - 2) / 2)))
              (fun ω => m (r + u) - Y ω u r) P') ∧
            (∀ u : ℝ≥0, IsWienerIntegral W
              ((Set.Icc 0 (u : ℝ)).indicator (fun v => (1 - Real.exp (-2 * ((u : ℝ) - v))) ^ (((d : ℝ) - 2) / 2)))
              (fun ω => X ω u - x - m u + m 0) P') ∧
            ∀ u : ℝ≥0, P'.map (fun ω => Y ω u) = κ u m ∧ P'.map (fun ω => (X ω u, Y ω u)) = κ' u (x, m) :=
  @OddDimQuantumCones.Ms.theorem73 d hd _ _ _ _ _ hB
end

section
open MeasureTheory Asymptotics

/-- **Corollary 7.4** (every integer `d > 2`): for the moving average `S_t = ∫_0^∞ q_d(x)(B_{t−x} − B_{−x}) dx`, `E[S_t²] − |t| = O(1)` as
`|t| → ∞`. -/
theorem corollary74 (d : ℕ) (hd : 2 < d) {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {B : Ω → C(ℝ, ℝ)} (hB : LBMHigherDim.Copy.IsBMPath B P) :
    (fun t : ℝ => (∫ ω, (∫ x in Set.Ioi (0 : ℝ), LBMHigherDim.Copy.qd d x * (B ω (t - x) - B ω (-x))) ^ 2 ∂P) - |t|)
      =O[Filter.cocompact ℝ] (fun _ => (1 : ℝ)) :=
  @OddDimQuantumCones.Br.corollary74 d hd _ _ _ _ _ hB
end

end OddDimQuantumCones.Proofs
