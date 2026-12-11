import LBMHigherDim.Sphere.Holder

/-!
# Provider of the frozen theorem `theoremA`

Implementation module of the theorem anchor `LBMHigherDim/Frozen/TheoremA.lean` (packet LBM-FROZEN). It declares `LBMHigherDim.theoremA_impl` with the
frozen statement verbatim (copied from `LBMHigherDim/Prototype/TierC.lean` by `planning/tools/gen_frozen.py`), proved by `LBMHigherDim.theoremA'` (`LBMHigherDim.Sphere.Holder`, LBM-SPHERE (L45)).
It imports library modules only, never the anchor. Sealing (orchestrator, `planning/tools/seal_anchor.py`): the anchor's
body becomes `by exact LBMHigherDim.theoremA_impl` applied to the explicit binder names.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal

namespace LBMHigherDim

open BouRabeeGwynne ParameterizedWalk HigherDimLQGMetric
open HigherDimLFPP (Rd)
variable {d : ℕ}

/-- **Theorem A** (LBM-A (A1)–(A5)). -/
theorem theoremA_impl (hd : Even d) (hd4 : 4 ≤ d) {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {h : Ω → DistRd d} (hh : IsWholeSpaceLGF h P) (x : Rd d) :
    -- (A1) `S ∈ C^𝔠`, `S^{(𝔠)}` locally `δ`-Hölder for every `δ < 1/2`
    (∀ᵐ ω ∂P, ContDiff ℝ (cD d) (sphPath (h ω) x) ∧ ∀ δ ∈ Set.Ioo (0 : ℝ) (1 / 2), ∀ T : ℝ, ∃ C : ℝ,
      ∀ s ∈ Set.Icc (-T) T, ∀ t ∈ Set.Icc (-T) T,
        |iteratedDeriv (cD d) (sphPath (h ω) x) s - iteratedDeriv (cD d) (sphPath (h ω) x) t| ≤ C * |s - t| ^ δ) ∧
    -- (A2) the moving-average law (2.4), with the a.e.-measurability of the left map (SV#03)
    AEMeasurable (fun ω => sphPath (h ω) x) P ∧
    P.map (fun ω => sphPath (h ω) x) = Copy.twoSidedWienerLaw.map (Copy.maPath d) ∧
    -- (A3) `𝐒` is a stationary centred Gaussian process with covariance `e^{Au}Σ`, Markov with kernels `N(e^{Ar}y, Σ_r)`
    IsGaussianProcess (fun (p : ℝ × Fin (cD d)) ω => derivVec d (sphPath (h ω) x) p.1 p.2) P ∧
    (∀ t i, ∫ ω, derivVec d (sphPath (h ω) x) t i ∂P = 0) ∧
    (∀ r : ℝ, P.map (fun ω t => derivVec d (sphPath (h ω) x) (t + r)) = P.map (fun ω t => derivVec d (sphPath (h ω) x) t)) ∧
    (∀ t u : ℝ, 0 ≤ u → ∀ i j, cov[fun ω => derivVec d (sphPath (h ω) x) (t + u) i,
      fun ω => derivVec d (sphPath (h ω) x) t j; P] = (NormedSpace.exp (u • matA d) * sigmaInf d) i j) ∧
    (∀ t r : ℝ, 0 ≤ r →
      IndepFun (fun ω => derivVec d (sphPath (h ω) x) (t + r) -
          (NormedSpace.exp (r • matA d)).mulVec (derivVec d (sphPath (h ω) x) t))
        (fun ω (u : Set.Iic t) => derivVec d (sphPath (h ω) x) u) P ∧
      ∀ i j, cov[fun ω => (derivVec d (sphPath (h ω) x) (t + r) -
          (NormedSpace.exp (r • matA d)).mulVec (derivVec d (sphPath (h ω) x) t)) i,
        fun ω => (derivVec d (sphPath (h ω) x) (t + r) -
          (NormedSpace.exp (r • matA d)).mulVec (derivVec d (sphPath (h ω) x) t)) j; P] = sigmaR d r i j) ∧
    -- (A3), increment-filtration form (Cor L4.17, ruling L18): `𝐒_{t+r} − e^{Ar} Ξ♭(W)_t` is independent of
    -- `𝒢_t = σ(W_u − W_v : u, v ≤ t)`, with covariance `Σ_r`
    (∀ t r : ℝ, 0 ≤ r →
      IndepFun (fun ω => derivVec d (sphPath (h ω) x) (t + r) -
          (NormedSpace.exp (r • matA d)).mulVec (xiFlat d (drivingPath d (sphPath (h ω) x)) t))
        (fun ω (p : Set.Iic t × Set.Iic t) =>
          drivingPath d (sphPath (h ω) x) p.1 - drivingPath d (sphPath (h ω) x) p.2) P ∧
      ∀ i j, cov[fun ω => (derivVec d (sphPath (h ω) x) (t + r) -
          (NormedSpace.exp (r • matA d)).mulVec (xiFlat d (drivingPath d (sphPath (h ω) x)) t)) i,
        fun ω => (derivVec d (sphPath (h ω) x) (t + r) -
          (NormedSpace.exp (r • matA d)).mulVec (xiFlat d (drivingPath d (sphPath (h ω) x)) t)) j; P] = sigmaR d r i j) ∧
    -- (A4) the driving path is a two-sided BM, `𝐒` solves (2.3) in integral form, `S = S_d(W)` and `𝐒 = Ξ♭(W)`
    -- SA#02: an a.s.-equal version of the driving path is a two-sided BM (no everywhere-measurability of `drivingPath ∘ sphPath`)
    (∃ W : Ω → C(ℝ, ℝ), Copy.IsBMPath W P ∧ ∀ᵐ ω ∂P, W ω = drivingPath d (sphPath (h ω) x)) ∧
    (∀ᵐ ω ∂P, SolvesLangevin d (derivVec d (sphPath (h ω) x)) (drivingPath d (sphPath (h ω) x)) ∧
      sphPath (h ω) x = Copy.maPath d (drivingPath d (sphPath (h ω) x)) ∧
      ∀ t, derivVec d (sphPath (h ω) x) t = xiFlat d (drivingPath d (sphPath (h ω) x)) t) ∧
    -- (A5) uniqueness: a continuous solution with tight laws on `s ≤ 0` is `Ξ♭(W′)` a.s. and has the law of `𝐒`
    (∀ {Ω' : Type*} [MeasurableSpace Ω'] (P' : Measure Ω') [IsProbabilityMeasure P'] (W : Ω' → C(ℝ, ℝ))
      (Y : Ω' → C(ℝ, Fin (cD d) → ℝ)), Copy.IsBMPath W P' → Measurable Y →
      (∀ᵐ ω ∂P', SolvesLangevin d (Y ω) (W ω)) →
      IsTightMeasureSet {μ | ∃ s ≤ (0 : ℝ), μ = P'.map fun ω => Y ω s} →
      (∀ᵐ ω ∂P', ∀ t, Y ω t = xiFlat d (W ω) t) ∧
      P'.map (fun ω t => Y ω t) = P.map (fun ω t => derivVec d (sphPath (h ω) x) t)) :=
  by exact LBMHigherDim.theoremA' hd hd4 hh x

end LBMHigherDim
