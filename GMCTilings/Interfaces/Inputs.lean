import GMCTilings.Interfaces.Model

/-!
# Interfaces: the inputs between the proof blocks (ARCHITECTURE §4)

A consumer's theorem takes a `…Input` as a hypothesis; the assembly discharges it. Each input is a statement of the blueprint, over the
prototype definitions, and some block proves it. The docstring of each says which blueprint results it is and who provides it. No input
assumes anything about the conclusion of Theorem 1.1.

Seven inputs are ARCHITECTURE §4's: `RadialLawInput`, `GMCInput`, `MassBoundsInput`, `ClockInput`, `ExteriorTailInput`, `RerootingInput`,
`ClockLawInput`. The other four name what block J uses from the blocks of clause (a) and of the Poisson process: `NormalizerInput`,
`PoissonInput`, `GoodConfigInput`, `RetainedTilingInput`. `Theorem11Inputs` bundles what `theorem11_of_inputs` consumes.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal

namespace GMCTilings

open BouRabeeGwynne ParameterizedWalk HigherDimLQGMetric

/-- **Blocks A, C.** The law of the radial process and of the cone: T2 (I1) with Definition 2.A and Lemmas 2.B, 2.C (moving average, stationary
increments, sublinearity); T2 Lemma 2.2 and T2C.4 (the law (2.2) is a probability, sublinearity, positivity before time `0`, finite
passages, level stationarity (2.3)); T2 Proposition 2.3 (the scaling (2.6) and the measurability of `r_a` in the field). -/
structure RadialLawInput : Prop where
  /-- (I1): `S` is the moving average `∫_0^∞ q_d(u) (B_{t-u} - B_{-u}) du` of a two-sided Brownian motion, in finite-dimensional laws, for a
  kernel `q_d` of unit mass with exponential decay. -/
  movingAverage : ∀ d : ℕ, 3 ≤ d → ∃ q : ℝ → ℝ, MeasureTheory.IntegrableOn q (Set.Ioi 0) ∧ (∫ u in Set.Ioi (0 : ℝ), q u) = 1 ∧
    (∃ C : ℝ, ∀ u : ℝ, 1 ≤ u → |q u| ≤ C * Real.exp (-2 * u)) ∧
    ∀ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P) (B : ℝ → Ω → ℝ), IsTwoSidedBM B P →
      ∀ (n : ℕ) (t : Fin n → ℝ), P.map (fun ω i => ∫ u in Set.Ioi (0 : ℝ), q u * (B (t i - u) ω - B (-u) ω)) =
        (lgfRadialLaw d).map fun S i => S (t i)
  /-- `radialPath` is measurable for the LGF. At this Mathlib pin `Measure.map` of a non-a.e.-measurable map is a Dirac mass, so this is not implied by `lgfRadialLaw` being a probability. -/
  aemeasurable_radialPath : ∀ d : ℕ, 3 ≤ d → AEMeasurable radialPath (normLGFLaw d)
  /-- The spherical part is measurable for the LGF (T1 Lemma 1.D), for the same reason. -/
  aemeasurable_sphericalPart : ∀ d : ℕ, 3 ≤ d → AEMeasurable sphericalPart (normLGFLaw d)
  /-- Stationarity of the increments of `S` (T2, after Lemma 2.B). -/
  lgf_shift : ∀ d : ℕ, 3 ≤ d → ∀ t : ℝ, (lgfRadialLaw d).map (pathShift t) = lgfRadialLaw d
  /-- `S_t/|t| → 0` in both directions (T2 Lemma 2.C). -/
  lgf_sublinear : ∀ d : ℕ, 3 ≤ d → ∀ᵐ S ∂lgfRadialLaw d, Tendsto (fun t : ℝ => S t / |t|) (cocompact ℝ) (𝓝 0)
  /-- Lemma 2.K, T2 Lemma 2.2: (2.2) defines a probability law, through a measurable kernel. -/
  cone_prob : ∀ d : ℕ, 3 ≤ d → ∀ κ : ℝ, 0 < κ → IsProbabilityMeasure (coneRadialLaw d κ) ∧
    AEMeasurable (fun S => ((recordMeasure κ S).restrict (Set.Ioc 0 1)).map fun t => pathShift t S) (lgfRadialLaw d)
  /-- T2C.4(a). -/
  cone_sublinear : ∀ d : ℕ, 3 ≤ d → ∀ κ : ℝ, 0 < κ →
    ∀ᵐ S ∂coneRadialLaw d κ, Tendsto (fun t : ℝ => S t / |t|) (cocompact ℝ) (𝓝 0)
  /-- T2C.4(b). -/
  cone_positive : ∀ d : ℕ, 3 ≤ d → ∀ κ : ℝ, 0 < κ →
    ∀ᵐ S ∂coneRadialLaw d κ, ∀ t : ℝ, t < 0 → 0 < S t - κ * t
  /-- T2C.4(a), (c): `τ_a` is finite and (2.3) holds. -/
  level_stationary : ∀ d : ℕ, 3 ≤ d → ∀ κ a : ℝ, 0 < κ →
    (∀ᵐ S ∂coneRadialLaw d κ, {t : ℝ | S t - κ * t = -a}.Nonempty) ∧
    (coneRadialLaw d κ).map (fun S => pathShift (firstPassage κ S a) S) = coneRadialLaw d κ
  /-- Proposition 2.3: `h(r_a ·) + Q log r_a + a` has the law of `h`, with `r_a = e^{-τ_a}` a measurable function of the field. -/
  scaling : ∀ (d : ℕ) (γ : ℝ), InRange d γ →
    ∀ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P) (h : Ω → DistRd d),
      IsAlphaQuantumCone d (alpha d γ) (kappa d γ) h P → ∀ a : ℝ,
      ∃ r : DistRd d → ℝ, Measurable r ∧ (∀ f, 0 < r f) ∧
        (∀ᵐ ω ∂P, r (h ω) = Real.exp (-firstPassage (kappa d γ) (conePath (alpha d γ) (h ω)) a)) ∧
        AEMeasurable (fun ω => coneMove (coupling d γ) 0 (r (h ω)) a (h ω)) P ∧
        P.map (fun ω => coneMove (coupling d γ) 0 (r (h ω)) a (h ω)) = P.map h

/-- **Block D.** Ruling G8: `gmc` is a measurable function of the field (T3 Definition 4.B, "the existence event and the limit are measurable"); the
limits exist almost surely on the cone (T1 Proposition 1.I(d)); and (1.6) is deterministic and simultaneous in `(z, r, b)` (T3 (D1), T1
Lemma 1.H(a)). -/
structure GMCInput : Prop where
  measurable_gmc : ∀ (d : ℕ) (β : ℝ), Measurable (gmc β : DistRd d → Measure _)
  ae_isGMCLimit : ∀ (d : ℕ) (γ : ℝ), InRange d γ →
    ∀ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P) (h : Ω → DistRd d),
      IsAlphaQuantumCone d (alpha d γ) (kappa d γ) h P →
      ∀ᵐ ω ∂P, IsGMCLimit γ (h ω) (gmc γ (h ω)) ∧ IsGMCLimit (alpha d γ) (h ω) (gmc (alpha d γ) (h ω))
  coneMove : ∀ {d : ℕ} {β Q : ℝ} (z : Euc d) {r : ℝ}, 0 < r → ∀ (b : ℝ) (h : DistRd d), (∃ μ, IsGMCLimit β h μ) →
    IsGMCLimit β (coneMove Q z r b h)
      ((ENNReal.ofReal (Real.exp (β * b) * r ^ (β * Q - β ^ 2 / 2 - d))) •
        (gmc β h).map (fun x => r⁻¹ • (x - z)))

/-- **Block D.** T1 Lemma 3.1, on the cone, with `M_h = μ_{h,γ}` and `ν_h = μ_{h,α}`. -/
def MassBoundsInput : Prop :=
  ∀ (d : ℕ) (γ : ℝ), InRange d γ →
    ∀ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P) (h : Ω → DistRd d),
      IsAlphaQuantumCone d (alpha d γ) (kappa d γ) h P →
      ∀ᵐ ω ∂P, IsMassBounded (gmc γ (h ω)) (gmc (alpha d γ) (h ω))

/-- **Block E, with bridge 3 of ruling G9.** T7 (In5) with Lemma 7.8.G (T4 Lemma 5.1, T5 Lemmas 6.F, 6.O): from every start, for almost every
cone field, the clock is continuous, starts at `0`, is strictly increasing and tends to `∞`. T1 Lemma 1.S(a) for `𝐋`. T6 Remark 7.7.b(3):
PW's PCAF of `2ν|_D` is the killed clock on bounded open `D`, it has full support, and the target path of PW is the stopped LBM. -/
structure ClockInput : Prop where
  clock_spec : ∀ (d : ℕ) (γ : ℝ), InRange d γ →
    ∀ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P) (h : Ω → DistRd d),
      IsAlphaQuantumCone d (alpha d γ) (kappa d γ) h P →
      ∀ᵐ ω ∂P, ∀ x : Euc d, ∀ᵐ w ∂euclideanWienerLaw d,
        let F := clock (gmc (alpha d γ) (h ω)) (ContinuousMap.const _ x + w)
        F 0 = 0 ∧ Continuous F ∧ StrictMono F ∧ Tendsto F atTop atTop
  aemeasurable_lbmPath : ∀ (d : ℕ) (γ : ℝ), InRange d γ →
    ∀ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P) (h : Ω → DistRd d),
      IsAlphaQuantumCone d (alpha d γ) (kappa d γ) h P →
      ∀ᵐ ω ∂P, AEMeasurable (lbmPath (gmc (alpha d γ) (h ω))) (euclideanWienerLaw d)
  aemeasurable_lbmLaw : ∀ (d : ℕ) (γ : ℝ), InRange d γ →
    ∀ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P) (h : Ω → DistRd d),
      IsAlphaQuantumCone d (alpha d γ) (kappa d γ) h P →
      AEMeasurable (fun f => lbmLaw (gmc (alpha d γ) f)) (P.map h)
  pcaf_eq : ∀ (d : ℕ) (γ : ℝ), InRange d γ →
    ∀ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P) (h : Ω → DistRd d),
      IsAlphaQuantumCone d (alpha d γ) (kappa d γ) h P →
      ∀ᵐ ω ∂P, ∀ D : Set (Euc d), IsOpen D → Bornology.IsBounded D → ∀ x ∈ D, ∀ᵐ w ∂euclideanWienerLaw d, ∀ s,
        measurePCAF ((2 : ℝ≥0∞) • (gmc (alpha d γ) (h ω)).restrict D) D (startAt x w) s =
          pwClock (gmc (alpha d γ) (h ω)) D (startAt x w) s
  full_support : ∀ (d : ℕ) (γ : ℝ), InRange d γ →
    ∀ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P) (h : Ω → DistRd d),
      IsAlphaQuantumCone d (alpha d γ) (kappa d γ) h P →
      ∀ᵐ ω ∂P, ∀ D : Set (Euc d), IsOpen D → Bornology.IsBounded D →
        HasFullSupport D (measurePCAF ((2 : ℝ≥0∞) • (gmc (alpha d γ) (h ω)).restrict D) D)
  target_eq : ∀ (d : ℕ) (γ : ℝ), InRange d γ →
    ∀ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P) (h : Ω → DistRd d),
      IsAlphaQuantumCone d (alpha d γ) (kappa d γ) h P →
      ∀ᵐ ω ∂P, ∀ U D : Set (Euc d), StandingDomains d U D → (0 : Euc d) ∈ D →
        ∀ᵐ w ∂euclideanWienerLaw d,
          targetPath U D (measurePCAF ((2 : ℝ≥0∞) • (gmc (alpha d γ) (h ω)).restrict D) D) 0 w =
            stoppedPath U (lbmPath (gmc (alpha d γ) (h ω)) w).path

/-- **Block B.** T2 Theorem 2.5 (with T5 (I3)): the tail `⋂_R 𝓔_R` of the cone with its marked unit-intensity Poisson process is trivial, with
completion under the joint law. -/
def ExteriorTailInput : Prop :=
  ∀ (d : ℕ) (γ : ℝ), InRange d γ →
    ∀ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P) (h : Ω → DistRd d),
      IsAlphaQuantumCone d (alpha d γ) (kappa d γ) h P →
      ∀ N : Ω → Config (Euc d × ℝ), IsCoxGiven h N (fun f => markedIntensity (gmc γ f)) P →
      ∀ A : Set Ω, (∀ R : ℕ, 1 ≤ R → ∃ A', MeasurableSet[exteriorSigma R h N] A' ∧ A =ᵐ[P] A') → P A = 0 ∨ P A = 1

/-- The left side of (5.2), (6.D): the environment and the path rerooted at `X_t`, at scale `R`. -/
noncomputable def rerootedEnv {d : ℕ} (γ t R : ℝ) (f : DistRd d) (X : ℝ → Euc d) :
    DistRd d × Measure (Euc d) × Measure (Euc d) × (ℝ → Euc d) :=
  (coneMove (coupling d γ) (X t) R 0 f,
    (gmc γ f).map (fun y => R⁻¹ • (y - X t)),
    ENNReal.ofReal (R ^ (2 - (d : ℝ))) • (gmc (alpha d γ) f).map (fun y => R⁻¹ • (y - X t)),
    fun s => R⁻¹ • (X (t + s) - X t))

/-- **Block F.** T4 Theorem 5.8 in the form (6.D) of T5 (I4), with the measures: for each deterministic `t`, there is a random scale `R_t`, a
measurable function of the field, the two-sided LBM and an independent uniform variable, such that the environment and path rerooted at
`X_t` at scale `R_t` have the law of the environment and the path. The branches of `X` are conditionally i.i.d. given the field, by the
definition of `twoSidedLBM`. -/
def RerootingInput : Prop :=
  ∀ (d : ℕ) (γ : ℝ), InRange d γ →
    ∀ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P) (h : Ω → DistRd d),
      IsAlphaQuantumCone d (alpha d γ) (kappa d γ) h P →
      let Q : Measure (DistRd d × BrownianPath d × BrownianPath d × ℝ) :=
        (P.map h).prod ((euclideanWienerLaw d).prod ((euclideanWienerLaw d).prod (volume.restrict (Set.Ioo 0 1))))
      let X : DistRd d × BrownianPath d × BrownianPath d × ℝ → ℝ → Euc d :=
        fun x => twoSidedLBM (gmc (alpha d γ) x.1) x.2.1 x.2.2.1
      ∀ t : ℝ, ∃ Rt : DistRd d × (ℝ → Euc d) × ℝ → ℝ, Measurable Rt ∧ (∀ y, 0 < Rt y) ∧
        Q.map (fun x => rerootedEnv γ t (Rt (x.1, X x, x.2.2.2)) x.1 (X x)) =
          Q.map (fun x => (x.1, gmc γ x.1, gmc (alpha d γ) x.1, X x))

/-- **Block I.** T6 Lemma 7.1 under the initial law `Q_c`, in probability (Remark 7.4.a(b), ruling G11). The environment rooted at the walk modulo
dilation enters only through the scale-invariant `g`, so the statement is about the cone with its unit-intensity process and the walk from
the root: `n⁻¹ ∑_{j<n} g(V_j) E_j → 1/Z` in probability under the annealed law. -/
def ClockLawInput : Prop :=
  ∀ (d : ℕ) (γ : ℝ), InRange d γ →
    ∀ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P) (h : Ω → DistRd d),
      IsAlphaQuantumCone d (alpha d γ) (kappa d γ) h P →
      ∀ N : Ω → Config (Euc d), IsCoxGiven h N (gmc γ) P →
      ∀ η : ℝ, 0 < η → Tendsto (fun n : ℕ => ∫⁻ ω,
        clockLaw (gmc (alpha d γ) (h ω)) (nuclei (N ω)) (clockDeviation (normalizer d γ (P.map h)) n η) ∂P) atTop (𝓝 0)

/-- **Block H.** T3 Proposition 4.4: `0 < Z < ∞`. Clause (a) of Theorem 1.1. -/
def NormalizerInput : Prop :=
  ∀ (d : ℕ) (γ : ℝ), InRange d γ →
    ∀ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P) (h : Ω → DistRd d),
      IsAlphaQuantumCone d (alpha d γ) (kappa d γ) h P →
      0 < normalizer d γ (P.map h) ∧ normalizer d γ (P.map h) < ⊤

/-- **Block G.** T1 Definition 1.K: `pppLaw` is the Poisson law for σ-finite intensity, the only one, and it is a kernel of a measurable family of
σ-finite intensities. -/
structure PoissonInput : Prop where
  spec : ∀ {X : Type} [MeasurableSpace X] (M : Measure X) [SFinite M] [SigmaFinite M],
    IsPoissonLaw M (pppLaw M) ∧ ∀ L, IsPoissonLaw M L → L = pppLaw M
  measurable_apply : ∀ {X : Type} [MeasurableSpace X] {B : Set (Config X)}, MeasurableSet B →
    ∀ {F : Type} [MeasurableSpace F] {I : F → Measure X}, Measurable I → (∀ f, SigmaFinite (I f)) →
      Measurable fun f => pppLaw (I f) B

open Classical in
/-- **Block G.** T1 Lemma 3.2 and Lemma 1.S(a). There is a measurable set `G` of good configurations, of full measure at every intensity for
almost every cone field, on which the walk with its speed ratios is a measurable kernel of the field and the configuration. The walk law exists
on good sets of nuclei (T1 Definition 1.O). -/
structure GoodConfigInput : Prop where
  exists_good : ∀ (d : ℕ) (γ : ℝ), InRange d γ → ∃ G : Set (Config (Euc d)), MeasurableSet G ∧
    (∀ N ∈ G, IsGoodNuclei (nuclei N)) ∧
    (∀ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P) (h : Ω → DistRd d),
      IsAlphaQuantumCone d (alpha d γ) (kappa d γ) h P →
      ∀ᵐ ω ∂P, ∀ c : ℝ, 0 < c → pppLaw (ENNReal.ofReal c • gmc γ (h ω)) Gᶜ = 0) ∧
    Measurable (fun p : DistRd d × Config (Euc d) =>
      if p.2 ∈ G then walkSpeedLaw (gmc (alpha d γ) p.1) (nuclei p.2) else 0)
  exists_walkLaw : ∀ {d : ℕ} {S : Set (Euc d)}, IsGoodNuclei S → ∀ o ∈ S, ∃ L, IsWalkLaw S o L

/-- **Block G.** T7 Lemma 7.9 (the Poisson rain), with bridges 1 and 2 of ruling G9 (T6 Remark 7.7.b(1),(2)). For a pair of measures with the bounds of
Lemma 3.1 and intensities `m_n → ∞` there are Poisson processes with intensities `m_n M` on one probability space such that almost surely, for
every `R₀`, after a shift of the index, the retained cells form a finite tiling sequence for `B(0, R₀ + 1)` with the shape condition, as patches
that are complete around `B(0, R₀)`. -/
def RetainedTilingInput : Prop :=
  ∀ {d : ℕ}, 3 ≤ d → ∀ M ν : Measure (Euc d), IsMassBounded M ν → ∀ m : ℕ → ℝ, (∀ n, 0 < m n) → Tendsto m atTop atTop →
    ∃ (Ω' : Type) (_ : MeasurableSpace Ω') (P' : Measure Ω') (_ : IsProbabilityMeasure P') (R : ℕ → Ω' → Config (Euc d)),
      (∀ n, Measurable (R n)) ∧ (∀ n, P'.map (R n) = pppLaw (ENNReal.ofReal (m n) • M)) ∧
      ∀ᵐ w ∂P', ∀ R₀ : ℕ, 1 ≤ R₀ → ∃ (n₀ : ℕ) (G : ℕ → OrthogonalTiling d),
        IsTilingSequenceFor G (Metric.ball 0 (R₀ + 1)) ∧ (∀ n, Finite (G n).V) ∧ ShapeCondition G ∧
        ∀ n, IsCompletePatch (nuclei (R (n₀ + n) w)) (G n) (Metric.ball 0 R₀) (Metric.ball 0 (R₀ + 1))

/-- What `theorem11_of_inputs` consumes. `ExteriorTailInput` and `RerootingInput` enter through `ClockLawInput`, in block I. -/
structure Theorem11Inputs : Prop where
  radial : RadialLawInput
  gmc : GMCInput
  mass : MassBoundsInput
  clock : ClockInput
  clockLaw : ClockLawInput
  normalizer : NormalizerInput
  poisson : PoissonInput
  good : GoodConfigInput
  retained : RetainedTilingInput

end GMCTilings
