import ChargeContinuity.SkelDDef
import ChargeContinuity.D5Span

/-!
# The statements `StD1` to `StD5`: exact statements (Section 4.1, 4.2 of the paper)

The statement of each step is a proposition `StDx d`; the proofs are in the files with the names of the steps. `StD5`: `D5.span_recursion`.

**Order of the constants** (the same in all steps; "`A → B`" = `B` is chosen after `A`):
`K → p₀, p₁ → a, b, Λ → b₁ → χ, D, β, θ, R → margins and rates of decay of costs (δ⋆, c₁) → pin ν, density φ, region ρ → C, c, Φ → noise S, t ∈ [a,b], N ≥ 1 → event → everything else` (points, paths, `ε, δ, H, k₀, K', …`, all at once on one event).
`Λ` is a bound of `|χ|` on `[a,b]`; there is one by `StB7`(a). `b₁` depends on `K, a, b, Λ` only, so it is the same for `D_t` and `κ_t D_t`: `StD7` needs this, because the exponent `P > b₁ + 1` is chosen before the units `E log Z_t = 0`.
One parameter `t` at a time: for a finite set of parameters intersect the events (`Off.and`).
**Thresholds** are linear in the depth data `N, k₀` with a fixed `C`, and of any growth `Φ ∈ 𝒯` in the accuracy data `1/ε, 1/δ, …`.
The averages `h_k` are made with any smooth probability density `φ` of compact support (`A2Osc.H_osc_tail` holds for each).
The margins do not depend on `ν`, `φ`, `ρ`; the thresholds and probabilities do.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory TopologicalSpace Set Filter Topology
open PositiveQMetric StrongConfluence
open NonposCharge (Setup intDist intSetDist)
open scoped Distributions ENNReal NNReal

namespace ChargeContinuity.Skel
open A1 (InT)

variable {d : ℕ}

/-! ### `StD1` -/

/-- **The local estimates of Lemma 4.1(a), (b)** for one realization: `M = D_t^g`, region `B̄(0,ρ)`. -/
structure LocEv (M : ExtMetric (Space d)) (φ : PinDensity (Space d)) (g : Distr d) (χ : ℝ → ℝ) (t b₁ c₁ ρ L w₀ C N : ℝ) (Φ : ℝ → ℝ) : Prop where
  /-- (a) `D_t(x,y) ≥ e^{-CN} (|x-y| ∧ 1)^{b₁}` -/
  low : ∀ x ∈ Metric.closedBall (0 : Space d) ρ, ∀ y ∈ Metric.closedBall (0 : Space d) ρ, ENNReal.ofReal (Real.exp (-(C * N)) * min ‖x - y‖ 1 ^ b₁) ≤ M (x, y)
  /-- (a) `|h_k(x)| ≤ Ck` for `k ≥ N` -/
  avg : ∀ k : ℕ, N ≤ k → ∀ x ∈ Metric.closedBall (0 : Space d) ρ, |smoothAvg φ g k x| ≤ C * k
  /-- (a) a path from `x` to distance `2^{-k}` costs at least `e^{-εk} 2^{-kχ(t)} e^{t h_k(x)}`, for `k ≥ CN + Φ(1/ε)` -/
  exit : ∀ ε : ℝ, 0 < ε → ε ≤ 1 → ∀ k : ℕ, C * N + Φ (1 / ε) ≤ k → ∀ x ∈ Metric.closedBall (0 : Space d) ρ, ∀ (γ : ℝ → Space d) (u v : ℝ), IsPath M γ u v → γ u = x → msh k ≤ ‖γ v - x‖ →
    ENNReal.ofReal (Real.exp (-(ε * k)) * msh k ^ χ t * Real.exp (t * smoothAvg φ g k x)) ≤ M.len γ u v
  /-- (b), (4.2): regular points at distance `≤ 2^{-k}` are joined in `B(x, 5·2^{-k})` at cost `≤ C e^{tH - c₁δk}`, for `k ≥ C(N+k₀) + Φ(1/δ)`. `H` is any real number, with the exact factor `e^{tH}` -/
  join : ∀ δ H k₀ : ℝ, 0 < δ → δ ≤ 1 → 0 ≤ k₀ → ∀ k : ℕ, C * (N + k₀) + Φ (1 / δ) ≤ k → ∀ x ∈ Metric.closedBall (0 : Space d) ρ, ∀ y ∈ Metric.closedBall (0 : Space d) ρ,
    RegPt φ g (chg χ t) δ H k₀ x → RegPt φ g (chg χ t) δ H k₀ y → ‖x - y‖ ≤ msh k →
      intDist M (Metric.ball x (5 * msh k)) x y ≤ ENNReal.ofReal (C * Real.exp (t * H - c₁ * δ * k))
  /-- (b): a regular point reaches distance `2^{-k}` at the same cost -/
  reach : ∀ δ H k₀ : ℝ, 0 < δ → δ ≤ 1 → 0 ≤ k₀ → ∀ k : ℕ, C * (N + k₀) + Φ (1 / δ) ≤ k → ∀ x ∈ Metric.closedBall (0 : Space d) ρ, RegPt φ g (chg χ t) δ H k₀ x →
    ∃ y, msh k ≤ ‖y - x‖ ∧ intDist M (Metric.ball x (5 * msh k)) x y ≤ ENNReal.ofReal (C * Real.exp (t * H - c₁ * δ * k))
  /-- (b), last sentence: regular points `x`, `y` are joined along every route `σ` in the region with speed `≤ L`, in the closed tube of width `w₀`, at cost `≤ exp(C(N+k₀+|H|) + Φ(1/δ))` -/
  route : ∀ δ H k₀ : ℝ, 0 < δ → δ ≤ 1 → 0 ≤ k₀ → ∀ σ : ℝ → Space d, (∀ s ∈ Icc (0 : ℝ) 1, ∀ s' ∈ Icc (0 : ℝ) 1, ‖σ s - σ s'‖ ≤ L * |s - s'|) → MapsTo σ (Icc 0 1) (Metric.closedBall 0 ρ) →
    RegPt φ g (chg χ t) δ H k₀ (σ 0) → RegPt φ g (chg χ t) δ H k₀ (σ 1) →
      intDist M (Metric.cthickening w₀ (σ '' Icc 0 1)) (σ 0) (σ 1) ≤ ENNReal.ofReal (Real.exp (C * (N + k₀ + |H|) + Φ (1 / δ)))

/-- **`StD1`, Lemma 4.1(a),(b).** `L`, `w₀` occur in the clause `route` only; for the other clauses take `L = 0`, `w₀ = 1`. -/
def StD1 (d : ℕ) [NeZero d] : Prop := ∀ K : NoiseKernel d, ∃ p₀ p₁ : ℝ, 0 < p₀ ∧ 0 < p₁ ∧ ∀ a b Λ : ℝ, ∃ b₁ c₁ : ℝ, 0 < b₁ ∧ 0 < c₁ ∧ c₁ ≤ 1 ∧
  ∀ (χ : ℝ → ℝ) (D : ℝ → Distr d → LSCMetric (Space d)) (β θ R : ℝ), IsWork K χ D a b β θ R p₀ p₁ → (∀ t ∈ Icc a b, |χ t| ≤ Λ) →
  ∀ (ν : Nm d) (φ : PinDensity (Space d)) (ρ L w₀ : ℝ), 0 < ρ → 0 ≤ L → 0 < w₀ →
  ∃ (C c : ℝ) (Φ : ℝ → ℝ), 0 < C ∧ 0 < c ∧ InT Φ ∧
  ∀ {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} (S : Setup K P), ∀ t ∈ Icc a b, ∀ N : ℝ, 1 ≤ N →
    Off P (C * Real.exp (-(c * N))) fun ω => LocEv (D t (nf S ν ω)).toExtMetric φ (nf S ν ω) χ t b₁ c₁ ρ L w₀ C N Φ

/-! ### `StD2` -/

/-- the levels `σ` in the middle half of `ϑ(B(y,2^{-k}))` at which no point `v ∈ B(y,2^{-k})` with `ϑ(v) = σ` has the property `Q` -/
def badLev (ϑ : Space d → ℝ) (y : Space d) (k : ℕ) (Q : Space d → Prop) : Set ℝ := {σ | σ ∈ Icc (ϑ y - msh k / 2) (ϑ y + msh k / 2) ∧ ¬ ∃ v ∈ Metric.ball y (msh k), ϑ v = σ ∧ Q v}

/-- the functions whose levels are used at the ball `B(y,2^{-k})`: the coordinates, and `|z|` if `|y| ≥ 2·2^{-k}` -/
def LevFn (y : Space d) (k : ℕ) (ϑ : Space d → ℝ) : Prop := (∃ i, ϑ = fun z => z i) ∨ (ϑ = fun z => ‖z‖) ∧ 2 * msh k ≤ ‖y‖

/-- **`StD2`, Lemma 4.1(c), with many levels.** At all but `1/4` of the levels (Lebesgue measure) there is a point `v ∈ B(y,2^{-k})` with (4.3). Near a regular point the same `v` are regular with fixed data; their depth does not depend on `k`. -/
def StD2 (d : ℕ) [NeZero d] : Prop := ∀ K : NoiseKernel d, ∃ p₀ p₁ : ℝ, 0 < p₀ ∧ 0 < p₁ ∧
  ∀ (χ : ℝ → ℝ) (D : ℝ → Distr d → LSCMetric (Space d)) (a b β θ R : ℝ), IsWork K χ D a b β θ R p₀ p₁ →
  ∃ δs c₂ : ℝ, 0 < δs ∧ δs < 1 ∧ 0 < c₂ ∧
  ∀ (ν : Nm d) (φ : PinDensity (Space d)) (ρ : ℝ), 0 < ρ →
  ∃ (C c : ℝ) (Φ : ℝ → ℝ), 0 < C ∧ 0 < c ∧ InT Φ ∧
  ∀ {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} (S : Setup K P), ∀ t ∈ Icc a b, ∀ N : ℝ, 1 ≤ N →
    Off P (C * Real.exp (-(c * N))) fun ω =>
      (∀ ε : ℝ, 0 < ε → ε ≤ 1 → ∀ k : ℕ, C * N + Φ (1 / ε) ≤ k → ∀ y ∈ Metric.closedBall (0 : Space d) ρ, ∀ ϑ, LevFn y k ϑ →
        volume (badLev ϑ y k fun v => ∀ l : ℕ, ∀ s ∈ Icc a b, |s - t| ≤ c₂ →
          smoothAvg φ (nf S ν ω) (k + l) v ≤ smoothAvg φ (nf S ν ω) k y + ε * k + (chg χ s - δs) * (l * Real.log 2)) ≤ ENNReal.ofReal (msh k / 4)) ∧
      ∀ δ H k₀ C₀ : ℝ, 0 < δ → δ ≤ 1 → 0 ≤ k₀ → 0 ≤ C₀ → ∀ k : ℕ, C * (N + k₀) + Φ (1 / δ + C₀) ≤ k → ∀ x ∈ Metric.closedBall (0 : Space d) ρ, RegPt φ (nf S ν ω) (chg χ t) δ H k₀ x →
        ∀ y ∈ Metric.closedBall (0 : Space d) ρ, ‖y - x‖ ≤ C₀ * msh k → ∀ ϑ, LevFn y k ϑ →
          volume (badLev ϑ y k fun v => RegPt φ (nf S ν ω) (chg χ t) (min δ δs / 2) (H + C) (C * (N + k₀) + Φ (1 / δ + C₀)) v) ≤ ENNReal.ofReal (msh k / 4)

/-! ### `StD3` -/

/-- **`StD3`, Remark 4.2.** (a) From a regular point `x`, in every closed cone, there are regular points `y_j` near `x + 2^{-j}e` and connections `x ← … ← y_{j+1} ← y_j` in the cone; the pieces from `y_j` to `y_i`, `i ≥ j`, stay at distance `≥ 2^{-i}/4` from `x`.
(b) Two regular points are joined in the tube of width `w₀` about any route of speed `≤ L`. -/
def StD3 (d : ℕ) [NeZero d] : Prop := ∀ K : NoiseKernel d, ∃ p₀ p₁ : ℝ, 0 < p₀ ∧ 0 < p₁ ∧
  ∀ (χ : ℝ → ℝ) (D : ℝ → Distr d → LSCMetric (Space d)) (a b β θ R : ℝ), IsWork K χ D a b β θ R p₀ p₁ →
  ∃ c₁ : ℝ, 0 < c₁ ∧ c₁ < 1 ∧
  ∀ (ν : Nm d) (φ : PinDensity (Space d)) (ρ : ℝ), 0 < ρ →
  ∃ (C c : ℝ) (Φ : ℝ → ℝ), 0 < C ∧ 0 < c ∧ InT Φ ∧
  ∀ {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} (S : Setup K P), ∀ t ∈ Icc a b, ∀ N : ℝ, 1 ≤ N →
    Off P (C * Real.exp (-(c * N))) fun ω =>
      (∀ δ H k₀ κ : ℝ, 0 < δ → δ ≤ 1 → 0 ≤ k₀ → 0 < κ → κ ≤ 1 / 2 → ∀ x ∈ Metric.closedBall (0 : Space d) ρ, RegPt φ (nf S ν ω) (chg χ t) δ H k₀ x → ∀ e : Space d, ‖e‖ = 1 →
        ∃ y : ℕ → Space d, ∀ j : ℕ, C * (N + k₀) + Φ (1 / δ + 1 / κ) ≤ j →
          ‖y j - (x + msh j • e)‖ ≤ κ * msh j ∧
          RegPt φ (nf S ν ω) (chg χ t) (c₁ * δ) (H + C) (C * (N + k₀) + Φ (1 / δ + 1 / κ)) (y j) ∧
          intDist (D t (nf S ν ω)).toExtMetric (Cone x e κ ∩ Metric.closedBall x (2 * msh j)) x (y j) ≤ ENNReal.ofReal (Φ (1 / κ) * Real.exp (t * H - c₁ * δ * j)) ∧
          ∀ i : ℕ, j ≤ i → intDist (D t (nf S ν ω)).toExtMetric (Cone x e κ ∩ {z | msh i / 4 ≤ ‖z - x‖ ∧ ‖z - x‖ ≤ 2 * msh j}) (y j) (y i) ≤ ENNReal.ofReal (Φ (1 / κ) * Real.exp (t * H - c₁ * δ * j))) ∧
      ∀ δ H k₀ L w₀ : ℝ, 0 < δ → δ ≤ 1 → 0 ≤ k₀ → 0 ≤ L → 0 < w₀ → ∀ σ : ℝ → Space d, (∀ s ∈ Icc (0 : ℝ) 1, ∀ s' ∈ Icc (0 : ℝ) 1, ‖σ s - σ s'‖ ≤ L * |s - s'|) → MapsTo σ (Icc 0 1) (Metric.closedBall 0 ρ) →
        RegPt φ (nf S ν ω) (chg χ t) δ H k₀ (σ 0) → RegPt φ (nf S ν ω) (chg χ t) δ H k₀ (σ 1) →
          intDist (D t (nf S ν ω)).toExtMetric (Metric.cthickening w₀ (σ '' Icc 0 1)) (σ 0) (σ 1) ≤ ENNReal.ofReal (Φ (N + k₀ + |H| + 1 / δ + 1 / w₀ + L))

/-! ### `StD4` -/

/-- **`StD4`, Lemma 4.3, occupation and regularity.** `γ` is any path with a length `ℓ` which near `x`, in `B(x,u)`, is at least the `D_t`-length and at most `K'` times the cost of a competitor; the ends are outside `B(x,u)`. The balls are centered at `x` itself, no rounding.
(a) Between the radii `r₁` and `r₂` the span decays by `(r₁/r₂)^{c₁/K'}`, if `r₁ ≤ e^{-CN}` and `r₁^{7/8} ≤ r₂ ≤ u` (a window which contains a fixed part of all scales above `r₁`). With `r₂ = u`, `r₁ ≤ u²` this is `T ≤ M r₁^{c₁/(2K')}`.
(b) If `x` is on `γ` and the whole length is `≤ M`, then `x` is regular with margin `c₁/K'`, height `0` and depth `C K'(N + log M + log 1/u) + Φ(K')`. (`K'` in front of `log M` is needed.) -/
def StD4 (d : ℕ) [NeZero d] : Prop := ∀ K : NoiseKernel d, ∃ p₀ p₁ : ℝ, 0 < p₀ ∧ 0 < p₁ ∧
  ∀ (χ : ℝ → ℝ) (D : ℝ → Distr d → LSCMetric (Space d)) (a b β θ R : ℝ), IsWork K χ D a b β θ R p₀ p₁ →
  ∃ c₁ : ℝ, 0 < c₁ ∧ c₁ ≤ 1 ∧
  ∀ (ν : Nm d) (φ : PinDensity (Space d)) (ρ : ℝ), 0 < ρ →
  ∃ (C c : ℝ) (Φ : ℝ → ℝ), 0 < C ∧ 0 < c ∧ InT Φ ∧
  ∀ {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} (S : Setup K P), ∀ t ∈ Icc a b, ∀ N : ℝ, 1 ≤ N →
    Off P (C * Real.exp (-(c * N))) fun ω =>
      ∀ K' : ℝ, 1 ≤ K' → ∀ x ∈ Metric.closedBall (0 : Space d) ρ, ∀ u : ℝ, 0 < u → u ≤ 1 → ∀ (γ : ℝ → Space d) (ℓ : ℝ → ℝ) (s₀ s₁ : ℝ),
        IsRun (D t (nf S ν ω)).toExtMetric (Metric.ball x u) (Metric.ball x u) K' γ ℓ s₀ s₁ → u ≤ ‖γ s₀ - x‖ → u ≤ ‖γ s₁ - x‖ →
          (∀ r₁ r₂ : ℝ, 0 < r₁ → r₁ ≤ Real.exp (-(C * N)) → r₁ ^ (7 / 8 : ℝ) ≤ r₂ → r₂ ≤ u →
            rspan γ ℓ s₀ s₁ (Metric.closedBall x r₁) ≤ (r₁ / r₂) ^ (c₁ / K') * rspan γ ℓ s₀ s₁ (Metric.closedBall x r₂)) ∧
          ∀ M : ℝ, 1 ≤ M → ℓ s₁ - ℓ s₀ ≤ M → x ∈ γ '' Icc s₀ s₁ → RegPt φ (nf S ν ω) (chg χ t) (c₁ / K') 0 (C * K' * (N + Real.log M + Real.log (1 / u)) + Φ K') x

/-! ### `StD5` -/

open Finset in
open scoped Classical in
/-- **`StD5`, the span recursion** (deterministic): the indices `I` are chosen before the spans `T`, and only the levels `(i - ⌊n/3⌋, i]` are used. -/
def StD5 : Prop := ∀ C₄ C₅ C₆ : ℝ, ∃ θ : ℝ, 0 < θ ∧ θ < 1 ∧ ∀ B : ℝ, 0 ≤ B →
  ∃ M : ℝ, 0 < M ∧ ∀ (n : ℕ) (s : ℕ → ℝ) (G : ℕ → Prop), (∀ j, 0 < s j) → (#{j ∈ Finset.Icc 1 (2 * n) | ¬ G j} : ℝ) ≤ 1 / 8 * n →
    ∑ j ∈ Finset.Icc 2 (2 * n), |Real.log (s j / s (j - 1))| ≤ C₆ * n → (∀ i ∈ Finset.Icc n (2 * n), Real.exp (-(C₅ * n)) ≤ s i) →
    ∃ I : Finset ℕ, I ⊆ Finset.Icc n (2 * n) ∧ (n : ℝ) / 2 ≤ #I ∧ (∀ i ∈ I, G i) ∧ ∀ i ∈ I, ∀ T : ℕ → ℝ≥0∞,
      (∀ j ∈ Finset.Ioc (i - n / 3) i, T j ≤ T (j - 1)) → (∀ j ∈ Finset.Ioc (i - n / 3) i, G j → T j ≤ ENNReal.ofReal θ * T (j - 1) + ENNReal.ofReal (B * s j)) →
      T (i - n / 3) ≤ ENNReal.ofReal (Real.exp (C₄ * n)) → T i ≤ ENNReal.ofReal (M * s i)

/-! ### The steps -/

section Nodes
variable [NeZero d]

theorem nD5 : StD5 := D5.span_recursion

end Nodes

end ChargeContinuity.Skel
