# Odd-dimensional fields and quantum cones

A Lean formalization of *Odd-Dimensional Fields and Quantum Cones* (consolidated edition of 11 October 2026, 30 pages;
SHA-256 `b7ceebfcdb20257bcc065d9f0032fa7d7096eb9737f51afb0ff0c4ef65be8447`; AI-generated and unrefereed), developed under Leonardo
Bonanno's direction with AI assistance. [Paper](https://leobon12.github.io/papers/odd-dimensional-fields-and-quantum-cones.pdf)

All main results of the paper are proved: **Theorems A, B and C**, the formulas **(2.4)** and **(2.5)** (Lemma 4.2 and Corollary 4.3), **Theorem 7.1**,
**Proposition 7.2**, **Theorem 7.3** and **Corollary 7.4**, under the hypotheses of the paper and with **no other assumptions**. The proofs depend only on
`propext`, `Classical.choice` and `Quot.sound`. The remark with (7.5) after Proposition 7.2 is not formalized.

Several proofs take a different route from the paper. The intermediate statements which they replace are not formalized, and nothing is asserted about
them; [RESULTS.md](RESULTS.md) lists them.

[Theorem A](../../OddDimQuantumCones/Proofs.lean#L64) ·
[(2.4)](../../OddDimQuantumCones/Proofs.lean#L83) ·
[(2.5)](../../OddDimQuantumCones/Proofs.lean#L97) ·
[Theorem B](../../OddDimQuantumCones/Proofs.lean#L116) ·
[Theorem C](../../OddDimQuantumCones/Proofs.lean#L136) ·
[Theorem 7.1](../../OddDimQuantumCones/Proofs.lean#L163) ·
[Proposition 7.2](../../OddDimQuantumCones/Proofs.lean#L190) ·
[Theorem 7.3](../../OddDimQuantumCones/Proofs.lean#L215) ·
[Corollary 7.4](../../OddDimQuantumCones/Proofs.lean#L272) ·
[Numbered results](RESULTS.md) · [Focused certificate](Check.lean)

## The theorems

Let h be the whole-space log-correlated Gaussian field on ℝ^d, d > 2, with average zero on the unit sphere, and S_t = h_(e^(−t))(0) its average over the sphere of
radius e^(−t) around the origin. Put

  K_d(u) = (1 − e^(−2u))^((d−2)/2), q_d(u) = K_d′(u) = (d − 2) e^(−2u) (1 − e^(−2u))^((d−4)/2) for u > 0, H_d = 1 − K_d.

Except in Theorem 7.3 and Corollary 7.4, d = 2m + 1 is odd.

**Theorem A.** For a standard two-sided Brownian motion B, the process S has the law of t ↦ ∫_0^∞ q_d(u)(B_(t−u) − B_(−u)) du (2.3), as a random continuous path. The integral
is an ordinary Lebesgue integral.

```lean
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
      P.map X = GMCTilings.lgfRadialLaw d ∧ P'.map Y = GMCTilings.lgfRadialLaw d
```

**The spectrum.** The Fourier transform of q_d is Q_d(ξ) = ∫_0^∞ q_d(t) e^(−iξt) dt = Γ(d/2) Γ(1 + iξ/2)/Γ(d/2 + iξ/2) (2.4), and
\|Q_d(ξ)\|² = 2^(d−2) Γ(d/2)² ξ coth(πξ/2) / ∏_(j<m) (ξ² + (2j+1)²) (2.5).

```lean
theorem transferFunction_eq (d : ℕ) (hodd : Odd d) (hd : 2 < d) (ξ : ℝ) :
    IntegrableOn (LBMHigherDim.Copy.qd d) (Set.Ioi 0) ∧
      ∫ t in Set.Ioi (0 : ℝ), (LBMHigherDim.Copy.qd d t : ℂ) * Complex.exp (-((ξ : ℂ) * t * Complex.I)) =
        Complex.Gamma ((d : ℂ) / 2) * Complex.Gamma (1 + (ξ : ℂ) / 2 * Complex.I) /
          Complex.Gamma ((d : ℂ) / 2 + (ξ : ℂ) / 2 * Complex.I)

theorem corollary43 (d m : ℕ) (hdm : d = 2 * m + 1) (hd : 2 < d) :
    (∀ ξ : ℝ, ξ ≠ 0 →
      ‖∫ t in Set.Ioi (0 : ℝ), (LBMHigherDim.Copy.qd d t : ℂ) * Complex.exp (-((ξ : ℂ) * t * Complex.I))‖ ^ 2 =
        2 ^ (d - 2) * Real.Gamma ((d : ℝ) / 2) ^ 2 *
            (ξ * Real.cosh (Real.pi * ξ / 2) / Real.sinh (Real.pi * ξ / 2)) /
          ∏ j ∈ Finset.range m, (ξ ^ 2 + (2 * (j : ℝ) + 1) ^ 2)) ∧
    Tendsto (fun ξ : ℝ => 2 ^ (d - 2) * Real.Gamma ((d : ℝ) / 2) ^ 2 *
            (ξ * Real.cosh (Real.pi * ξ / 2) / Real.sinh (Real.pi * ξ / 2)) /
          ∏ j ∈ Finset.range m, (ξ ^ 2 + (2 * (j : ℝ) + 1) ^ 2)) (𝓝[≠] 0)
      (𝓝 (‖∫ t in Set.Ioi (0 : ℝ), (LBMHigherDim.Copy.qd d t : ℂ) * Complex.exp (-((0 : ℂ) * t * Complex.I))‖ ^ 2))
```

**Theorem B.** Fix 0 < γ < √(2d), Q = d/γ + γ/2, β < Q and a = Q − β. Let σ_b be the first time t with S_t − at = −b. For every T ∈ ℝ, the process
(S_(σ_b+s) − S_(σ_b))_(s≥T) converges in total variation as b → ∞. The limits for different T are compatible and define one continuous process S_∞ on ℝ with S_(∞,0) = 0.

```lean
theorem theoremB (d : ℕ) (hodd : Odd d) (hd : 2 < d) {γ : ℝ} (hγ : LBMHigherDim.Subcritical d γ) {β : ℝ}
    (hβ : β < GMCTilings.coupling d γ) :
    (∀ᵐ S ∂(GMCTilings.lgfRadialLaw d), ∀ b : ℝ, 0 < b →
      S (GMCTilings.firstPassage (GMCTilings.coupling d γ - β) S b) -
          (GMCTilings.coupling d γ - β) * GMCTilings.firstPassage (GMCTilings.coupling d γ - β) S b = -b ∧
        ∀ t < GMCTilings.firstPassage (GMCTilings.coupling d γ - β) S b,
          -b < S t - (GMCTilings.coupling d γ - β) * t) ∧
    ∃ μ : Measure C(ℝ, ℝ), IsProbabilityMeasure μ ∧
      GMCTilings.IsFirstPassageLimit d (GMCTilings.coupling d γ - β) μ ∧ ∀ᵐ S ∂μ, S 0 = 0
```

**Theorem C.** The β-quantum cone of Definition 2.1 exists: the field h⋆ which is the sum of the radial function equal to S_(∞,s) + βs on the sphere of radius e^(−s), and an
independent copy of the part of h with zero averages on all spheres around the origin. For every z ∈ ℝ^d and R > 0 the rescaled field

  h(z + e^(−σ_b) x) − h_1(z) − β log \|e^(−σ_b) x\| − Qσ_b + b

restricted to B(0, R) converges to h⋆ in total variation as b → ∞. Here σ_b is the first passage for the averages around z (2.12).

```lean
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
          (P'.map fun ω => restrictTo (LBMHigherDim.ballOpens d R) (hs ω))) atTop (𝓝 0)
```

**Theorem 7.1.** S has a modification with paths in C^(m−1) whose derivative of order m − 1 is locally α-Hölder for every α < 1. The variance of its increment over [t, t + r] lies
between two constant multiples of r² log(1/\|r\|) as r → 0, uniformly in t (7.2). S has no m-th derivative in the mean-square sense.

```lean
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
          (𝓝[≠] 0) (𝓝 0)
```

**Proposition 7.2.** ξ ↦ \|Q_d(ξ)\|² is not a rational function, and X = ∂_t S is not the scalar output c^⊤Y of a finite-dimensional linear Gaussian system dY = AY dt + b dW.

```lean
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
        (GMCTilings.lgfRadialLaw d).map (fun S (t : ℝ) => S t)
```

**Theorem 7.3** (every integer d > 2). The memory M_t(r) = −∫_(−∞)^t H_d(r + t − s) dB_s (7.6) has a version which is jointly continuous in (t, r). It evolves by (7.7), and S by
(7.8), driven by the Brownian increments after time t. M and the pair (S, M) are time-homogeneous Markov processes, and the same equations define the evolution from any initial state.

```lean
theorem theorem73 (d : ℕ) (hd : 2 < d) {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {B : Ω → C(ℝ, ℝ)} (hB : LBMHigherDim.Copy.IsBMPath B P) :
    ∃ M : Ω → ℝ → C(ℝ≥0, ℝ),
      (∀ (t : ℝ) (r : ℝ≥0), IsWienerIntegral B
        (fun s => -(Set.Iic t).indicator
          (fun s => 1 - (1 - Real.exp (-2 * ((r : ℝ) + t - s))) ^ (((d : ℝ) - 2) / 2)) s)
        (fun ω => M ω t r) P) ∧
      (∀ t : ℝ, Measurable fun ω => M ω t) ∧
      (∀ ω, Continuous fun p : ℝ × ℝ≥0 => M ω p.1 p.2) ∧
      (∀ (t : ℝ) (u r : ℝ≥0), IsWienerIntegral (fun ω => GMCTilings.pathShift t (B ω))
        ((Set.Icc 0 (u : ℝ)).indicator
          (fun v => 1 - (1 - Real.exp (-2 * ((r : ℝ) + u - v))) ^ (((d : ℝ) - 2) / 2)))
        (fun ω => M ω t (r + u) - M ω (t + u) r) P) ∧
      (∀ (t : ℝ) (u : ℝ≥0), IsWienerIntegral (fun ω => GMCTilings.pathShift t (B ω))
        ((Set.Icc 0 (u : ℝ)).indicator (fun v => (1 - Real.exp (-2 * ((u : ℝ) - v))) ^ (((d : ℝ) - 2) / 2)))
        (fun ω => (∫ x in Set.Ioi (0 : ℝ), LBMHigherDim.Copy.qd d x * (B ω (t + u - x) - B ω (-x))) -
          (∫ x in Set.Ioi (0 : ℝ), LBMHigherDim.Copy.qd d x * (B ω (t - x) - B ω (-x))) - M ω t u + M ω t 0) P) ∧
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
            ∀ u : ℝ≥0, P'.map (fun ω => Y ω u) = κ u m ∧ P'.map (fun ω => (X ω u, Y ω u)) = κ' u (x, m)
```

**Corollary 7.4** (every integer d > 2). E[S_t²] = \|t\| + O(1) as \|t\| → ∞.

```lean
theorem corollary74 (d : ℕ) (hd : 2 < d) {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {B : Ω → C(ℝ, ℝ)} (hB : LBMHigherDim.Copy.IsBMPath B P) :
    (fun t : ℝ => (∫ ω, (∫ x in Set.Ioi (0 : ℝ), LBMHigherDim.Copy.qd d x * (B ω (t - x) - B ω (-x))) ^ 2 ∂P) - |t|)
      =O[Filter.cocompact ℝ] (fun _ => (1 : ℝ))
```

### How to read them

| Paper | Lean | File |
|---|---|---|
| h, with average zero on the unit sphere | `IsNormalizedLGF h P` | [`IsNormalizedLGF.lean`](../../HigherDimLQGMetric/Frozen/IsNormalizedLGF.lean#L26) |
| random distributions on ℝ^d | `DistRd d` | [`DistRd.lean`](../../HigherDimLQGMetric/Frozen/DistRd.lean#L24) |
| h_r(z) | `sphereAvg h r z` | [`SphereAvg.lean`](../../HigherDimLQGMetric/Frozen/SphereAvg.lean#L30) |
| the law of S on C(ℝ, ℝ) | `GMCTilings.lgfRadialLaw d` | [`LgfRadialLaw.lean`](../../GMCTilings/Frozen/LgfRadialLaw.lean#L28) |
| standard two-sided Brownian motion | `LBMHigherDim.Copy.IsBMPath B P` | [`CopyIsBMPath.lean`](../../LBMHigherDim/Frozen/CopyIsBMPath.lean#L27) |
| q_d (2.2) | `LBMHigherDim.Copy.qd d` | [`CopyQd.lean`](../../LBMHigherDim/Frozen/CopyQd.lean#L27) |
| 0 < γ < √(2d); Q | `LBMHigherDim.Subcritical d γ`; `GMCTilings.coupling d γ` | [`Subcritical.lean`](../../LBMHigherDim/Frozen/Subcritical.lean#L17), [`Coupling.lean`](../../GMCTilings/Frozen/Coupling.lean#L17) |
| σ_b (2.7) | `GMCTilings.firstPassage a S b` | [`FirstPassage.lean`](../../GMCTilings/Frozen/FirstPassage.lean#L41) |
| convergence in total variation on every [T, ∞) | `GMCTilings.IsFirstPassageLimit d a μ` | [`IsFirstPassageLimit.lean`](../../GMCTilings/Frozen/IsFirstPassageLimit.lean#L43) |
| the path u ↦ S_(t+u) − S_t | `GMCTilings.pathShift t S` | [`PathShift.lean`](../../GMCTilings/Frozen/PathShift.lean#L27) |
| Definition 2.1 | `IsQuantumCone hodd hd hγ hβ h P` | [`IsQuantumCone.lean`](../../OddDimQuantumCones/Frozen/IsQuantumCone.lean#L44) |
| (2.11), and σ_b of (2.12) | `LBMHigherDim.zoomField`, `LBMHigherDim.zoomPassage` | [`ZoomField.lean`](../../LBMHigherDim/Frozen/ZoomField.lean#L30), [`ZoomPassage.lean`](../../LBMHigherDim/Frozen/ZoomPassage.lean#L27) |
| total variation (2.1); restriction to B(0, R) | `LBMHigherDim.tvDist`; `restrictTo (LBMHigherDim.ballOpens d R)` | [`TvDist.lean`](../../LBMHigherDim/Frozen/TvDist.lean#L26), [`RestrictTo.lean`](../../HigherDimLQGMetric/Frozen/RestrictTo.lean#L25) |
| ∫ f(s) dB_s for deterministic f ∈ L²(ℝ) | `IsWienerIntegral B f I P`: I is a version of the integral | [`IsWienerIntegral.lean`](../../OddDimQuantumCones/Frozen/IsWienerIntegral.lean#L31) |
| C_loc([0, ∞)) | `C(ℝ≥0, ℝ)`, with the topology of locally uniform convergence | Mathlib |

- **Theorem A** says that S and the moving average have continuous versions with one common law, `lgfRadialLaw d`. That the integral exists for every t, almost surely, is part of the statement.
- **(2.4) and (2.5).** Integrability of q_d is part of the first theorem. At ξ = 0 the right side of (2.5) is 0/0; as in the paper, its value there is the limit, and the second half of
  `corollary43` says that this limit is \|Q_d(0)\|².
- **Theorem B.** The first half says that almost surely every σ_b is attained and is the first hitting time, so the infimum in its definition is over a nonempty set. The one law μ on
  paths on ℝ contains the compatibility for different T.
- **Definition 2.1.** The condition h⋆_1(0) = 0 follows from the other clauses and is not listed. The law of the cone is unique, since the limit of Theorem B is
  ([`eq_coneRadialLaw_of_isFirstPassageLimit`](../../GMCTilings/Frozen/EqConeRadialLawOfIsFirstPassageLimit.lean#L49)).
- **Theorem C.** The laws are on the space of distributions on B(0, R) with the σ-field generated by the pairings with test functions. σ_b is defined with ≤ 0 in place of = 0 in (2.12). The two
  infima agree almost surely, because the averages are continuous in t and S_t − at → +∞ as t → −∞.
- **Theorem 7.1.** One modification serves all α. A mean-square derivative of order m is one of S^(m−1); the theorem excludes it at every t.
- **Proposition 7.2.** "∂_t S is the output" is stated in integrated form: t ↦ ∫_0^t c^⊤Y_u du has the law of S. For d = 3 the derivative of S is not a function, so this form is needed.
  No condition on the matrix A is made, and Y need not be adapted to W. So the class of systems is larger than in the paper, and the negative statement is stronger.
- **Theorem 7.3.** Equations between Wiener integrals are written with `IsWienerIntegral`, which determines the integral up to almost sure equality and is satisfied by it
  ([`ae_eq`](../../OddDimQuantumCones/WiBasic.lean#L131), [`exists_isWienerIntegral`](../../OddDimQuantumCones/WiBasic.lean#L136)). The Markov property is with respect to the σ-field generated by the increments of B
  up to time t. This is the filtration of the paper's proof; the theorem there names none. `κ` and `κ'` are the transition kernels of M and of (S, M); they form semigroups, and they are
  the laws of the solutions from an arbitrary initial state.
- "Almost surely" is `∀ᵐ`.

**What is not included.** The remark after Proposition 7.2, that the Fourier multiplier (7.5) maps ∂_t S to white noise. The paper says that Theorem A, (2.4) and the
memory formulas hold for every integer d > 2. The nine theorems have the hypotheses of the paper; forms for every d ≥ 3 are in the last table of [RESULTS.md](RESULTS.md).

## The proofs

- **Theorem A.** The paper computes the Fourier transform of the covariance. Here the derivatives of the two variance functions are shown to solve the same linear differential
  equation of first order, which has only one bounded solution; both variances vanish at 0, so they agree. This is
  [`GMCTilings.map_twoSidedWienerLaw_maPath`](../../GMCTilings/Field/RadialLaw.lean#L195), for every d ≥ 3.
- **Theorems B and C.** Both follow from theorems on [Liouville Brownian motion and quantum cones](../liouville-brownian-motion/) which this repository proves for every d ≥ 2:
  [`isFirstPassageLimit_coneRadialLaw`](../../LBMHigherDim/Cone/TheoremC.lean#L59) (the radial limit), [`exists_isAlphaQuantumCone_final`](../../GMCTilings/Cone/Discharged.lean#L38)
  (existence of the cone, for d ≥ 3) and [`tendsto_tvDist_zoom`](../../LBMHigherDim/Cone/TheoremD.lean#L127) (the local limit). The estimate (2.13), that the future forgets the memory, is proved there in another form
  ([`tv_future`](../../GMCTilings/Forgetting/Forget.lean#L339)): with a Cameron–Martin shift as in Section 5, but with an explicit inverse of the convolution with q_d in place of Hardy spaces, and with a weighted
  L¹ norm of the past path in place of the space E_(λ,m). Section 6 is not followed: in place of the comparison with a Brownian path, the limit law is constructed as a Palm measure of the process of record levels.
- **(2.4), (2.5).** As in the paper: the beta integral, then the functional equation and the reflection formula of Γ.
- **Theorem 7.1.** The paper uses the spectral representation and the Kolmogorov–Chentsov theorem. Here the regularity holds for the moving average of *every* continuous path of polynomial growth: the
  derivative of order m − 1 is a convolution with a kernel of size x^(−1/2) near 0, which raises the Hölder exponent of the path by one half. The variance comes from the covariance of Brownian
  motion. The last assertion follows from the lower bound in (7.2).
- **Proposition 7.2.** The first half: ξ coth(πξ/2) − \|ξ\| decays exponentially, which no rational function allows. The second half: finite differences of S and of the output of a
  linear system have second moments of different orders as the step tends to 0. No spectrum and no stationarity is used.
- **Theorem 7.3.** The memory is defined path by path, so that the evolution is an identity between paths, and joint continuity follows by dominated convergence.
- **Corollary 7.4.** From the variance function; \|E[S_t²] − \|t\|\| ≤ max((d−2)/2, 1) for every t ([`abs_secondMoment_sub_le`](../../OddDimQuantumCones/BrCorollary74.lean#L95)).

| Part | Lean files in `OddDimQuantumCones` | Content |
|---|---|---|
| Statements | `Proofs`, `Frozen/IsQuantumCone`, `Frozen/IsWienerIntegral` | the nine theorems, two definitions |
| Theorems A, B, C; Corollary 7.4 | `Br*` | from the earlier libraries; the variance |
| (2.4), (2.5) | `Tf*` | beta integral, Gamma function |
| Theorem 7.1 | `Kd*`, `Hk*`, `Vk*`, `Vb*`, `Sh*` | derivatives of q_d and of the moving average, Hölder estimate, second moments, transfer to the field |
| Proposition 7.2 | `Rs*`, `Fd*`, `Lt*` | comparison, differences of S, differences of the output of a linear system |
| Theorem 7.3 | `Wi*`, `Mm*`, `Mk*`, `Ms*` | Wiener integrals, the memory and its evolution, Markov property, the theorem |

[RESULTS.md](RESULTS.md) goes through the numbered results of the paper one by one.

## How the statements were checked

- **Axioms.** [`Check.lean`](Check.lean) runs `assert_no_sorry` and `#print axioms` on the theorems. It also walks through every declaration of
  the project modules which they import and fails on any axiom other than the three standard ones.
- **Statements.** The Lean statements and all definitions below them were compared with the paper by two independent reviewers (AI agents). The statements were then fixed by checksum before the theorems were
  proved, and the types of the theorems were compared with them by Lean.
- **Kernel.** The modules of the development sources below the theorems were built from scratch in a separate copy, without an error, on 24 December 2026, and Lean's `leanchecker`
  replayed all of them which have declarations in the kernel, again without an error. It also replayed the 59 modules here (the library root only imports them), each against its compiled imports.
- **Public certificate.** `scripts/verify.py` compiles [`Check.lean`](Check.lean) after the fresh build of all modules.

The library has 60 Lean files (about 7,800 lines). It uses the released libraries `GMCTilings`, `LBMHigherDim`, `HigherDimLQGMetric` and those below them.

## Reproduce

```sh
lake exe cache get
lake build OddDimQuantumCones
lake env lean results/odd-dimensional-fields-and-quantum-cones/Check.lean
```
