import ChargeContinuity.SkelA
import ChargeContinuity.B4Elig

/-!
# The exact statements `StB1` to `StB6`

**Order of the constants.** `d`, `K` first; then the bound `b` for the parameters, the bound `Λ` for `|χ|` on `T`, the region; then the constants; only then `χ`, `D`, `T`, `θ`, `R`, the noise, `ε`, `k`.
After `StB7`(a) one takes `Λ = |χ(a)| + √(2d)(b-a)` for `T ⊆ [a,b]`.
**`p₀`, `p₁`.** A step says `∃ pm > 0` (from `d`, `K` only) and assumes (low) or (up) with an allowance `≤ pm`. By `Low.mono`, `Up.mono` one fixes at the end `p₀ = p₁ =` the smallest of the finitely many `pm`.
**Derivations.** Behind `StB5` and `StB6` it is written which step is used where and with which constants.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory TopologicalSpace Set Filter Topology
open PositiveQMetric StrongConfluence
open NonposCharge (Setup intDist IsKernelRadius)
open HigherDimLFPP.Perc (Zd LAdj)
open scoped Distributions ENNReal NNReal

namespace ChargeContinuity.Skel

variable {d : ℕ} [NeZero d]

/-- the family, and a countable set `T ⊆ (0,b]` of parameters with `|χ| ≤ Λ` on `T` -/
structure IsPar (K : NoiseKernel d) (χ : ℝ → ℝ) (D : ℝ → Distr d → LSCMetric (Space d)) (b Λ : ℝ) (T : Set ℝ) : Prop where
  fam : IsFam K χ D
  countable : T.Countable
  pos : ∀ t ∈ T, 0 < t
  le : ∀ t ∈ T, t ≤ b
  chi : ∀ t ∈ T, |χ t| ≤ Λ

/-! ### `StB1`, `StB2` -/

/-- **`StB1` (lower tail of displacements).** Off probability `C exp(-c u²/log(2+u))`: for all `t ∈ T` every path in `V` of diameter `≥ ρ` has `D_t^X`-length `≥ θe^{-u}`. `C`, `c` depend on `K, V, ρ, b, Λ` only. -/
def StB1 (d : ℕ) [NeZero d] (K : NoiseKernel d) : Prop := 2 ≤ d → ∃ pm : ℝ, 0 < pm ∧ ∀ (b Λ : ℝ) (V : Set (Space d)) (ρ : ℝ), IsCompact V → 0 < ρ → ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
  ∀ (χ : ℝ → ℝ) (D : ℝ → Distr d → LSCMetric (Space d)) (T : Set ℝ) (θ : ℝ), IsPar K χ D b Λ T → 0 < θ → θ ≤ 1 → Low K D T θ pm →
    ∀ {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} (S : Setup K P) (u : ℝ), 1 ≤ u → Off P (C * Real.exp (-c * u ^ 2 / Real.log (2 + u))) fun ω =>
      ∀ t ∈ T, ∀ (Q : ℝ → Space d) (v v' : ℝ), IsPath (D t (S.Hfine ω)).toExtMetric Q v v' → MapsTo Q (Icc v v') V → ρ ≤ Metric.diam (Q '' Icc v v') → ENNReal.ofReal (θ * Real.exp (-u)) ≤ (D t (S.Hfine ω)).toExtMetric.len Q v v'

/-- **`StB2` (exits, Hölder lower bound)**, for `g = X` and `g = h`.
(a) For `0 < ε ≤ 1`, `k ≥ Φ(1/ε)`, off probability `C exp(Ck - cε²k²/log(k+2))`: for all `t ∈ T`, `x` in the region, every path from `x` which reaches distance `2^{-k}` has `D_t^g`-length `≥ θe^{-εk}u_k(t,x)`.
(b) `b₁` depends on `K, b, Λ` only, `c, C` also on the region. Off probability `Ce^{-cn}`: `D_t^g(x,y) ≥ θe^{-Cn}(|x-y| ∧ 1)^{b₁}`. -/
def StB2 (d : ℕ) [NeZero d] (K : NoiseKernel d) : Prop := 2 ≤ d → ∃ pm : ℝ, 0 < pm ∧ ∀ b Λ : ℝ,
  (∀ F : Set (Space d), Bornology.IsBounded F → ∃ (c C : ℝ) (Φ : ℝ → ℝ), 0 < c ∧ 0 < C ∧ A1.InT Φ ∧
    ∀ (χ : ℝ → ℝ) (D : ℝ → Distr d → LSCMetric (Space d)) (T : Set ℝ) (θ : ℝ), IsPar K χ D b Λ T → 0 < θ → θ ≤ 1 → Low K D T θ pm →
      ∀ {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} (S : Setup K P) (g : Ω → Distr d), IsXh S g → ∀ (ε : ℝ) (k : ℕ), 0 < ε → ε ≤ 1 → Φ (1 / ε) ≤ k →
        Off P (C * Real.exp (C * k - c * ε ^ 2 * k ^ 2 / Real.log (k + 2))) fun ω => ∀ t ∈ T, ∀ x ∈ F, ∀ (Q : ℝ → Space d) (v v' : ℝ), IsPath (D t (g ω)).toExtMetric Q v v' → Q v = x → msh k ≤ ‖Q v' - x‖ →
          ENNReal.ofReal (θ * Real.exp (-ε * k) * uk S χ k t x ω) ≤ (D t (g ω)).toExtMetric.len Q v v') ∧
  ∃ b₁ : ℝ, 0 < b₁ ∧ ∀ F : Set (Space d), Bornology.IsBounded F → ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
    ∀ (χ : ℝ → ℝ) (D : ℝ → Distr d → LSCMetric (Space d)) (T : Set ℝ) (θ : ℝ), IsPar K χ D b Λ T → 0 < θ → θ ≤ 1 → Low K D T θ pm →
      ∀ {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} (S : Setup K P) (g : Ω → Distr d), IsXh S g → ∀ n : ℕ,
        Off P (C * Real.exp (-c * n)) fun ω => ∀ t ∈ T, ∀ x ∈ F, ∀ y ∈ F, ENNReal.ofReal (θ * Real.exp (-C * n) * min ‖x - y‖ 1 ^ b₁) ≤ D t (g ω) (x, y)

/-! ### `StB3`, `StB4` -/

/-- **`StB3` (open sites, good points).** Edges are directed: the edges OF `(k,i)` go to the `2d` neighbours and to the child; the parent does not count.
(a) "`(k,i)` is open" is, up to a null set, a function of the noise of the scales `< 2^{-k}` within `(C₀+c)2^{-k}` of the centre (so of finite range in lattice units); its probability is the same for all `(k,i)` and all noises.
(b) (up) with `p₁ ≤ c_d p` gives `P(not open) ≤ p` (`c_d = 1/(100(2d+1))`).
(c) For every `ω`, costs in the balls of radius `2L₀2^{-k}`: two good points of one open site: `≤ 2R`; good points of open neighbours: `≤ 3R`; from a good point `z` of `(k,i)` to a good point `z'` of the open child: a point `w` with cost `≤ R` in units of level `k` from `z` and `≤ 2R` in units of level `k+1` to `z'`; `w` does not depend on `t`. -/
def StB3 (d : ℕ) [NeZero d] (K : NoiseKernel d) : Prop := 2 ≤ d →
  (∃ C₀ : ℝ, 0 < C₀ ∧ ∀ (χ : ℝ → ℝ) (D : ℝ → Distr d → LSCMetric (Space d)) (β : ℝ) (T : Set ℝ) (R : ℝ), IsFam K χ D → 0 ≤ β → β < √(2 * d) → T.Countable → (∀ t ∈ T, 0 < t) → 1 ≤ R →
    (∀ {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} (S : Setup K P) (c : ℝ), IsKernelRadius K c → ∀ (k : ℕ) (i : Zd d),
      Sep.Loc P (nearSigma S c (Metric.closedBall (sctr k i) (C₀ * msh k)) (msh k)) {ω | OpenSite S χ D β T R k i ω}) ∧
    ∀ {Ω Ω' : Type} [MeasurableSpace Ω] [MeasurableSpace Ω'] {P : Measure Ω} {P' : Measure Ω'} (S : Setup K P) (S' : Setup K P') (k k' : ℕ) (i i' : Zd d),
      P {ω | OpenSite S χ D β T R k i ω} = P' {ω | OpenSite S' χ D β T R k' i' ω}) ∧
  (∃ cd : ℝ, 0 < cd ∧ ∀ (χ : ℝ → ℝ) (D : ℝ → Distr d → LSCMetric (Space d)) (β : ℝ) (T : Set ℝ) (R p p₁ : ℝ), IsFam K χ D → 0 ≤ β → β < √(2 * d) → T.Countable → (∀ t ∈ T, 0 < t) → 1 ≤ R → 0 < p → p₁ ≤ cd * p → Up K χ D β T R p₁ →
    ∀ {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} (S : Setup K P) (k : ℕ) (i : Zd d), Off P p (OpenSite S χ D β T R k i)) ∧
  ∀ (χ : ℝ → ℝ) (D : ℝ → Distr d → LSCMetric (Space d)) (β : ℝ) (T : Set ℝ) (R : ℝ), 0 ≤ R → ∀ {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} (S : Setup K P) (ω : Ω) (k : ℕ) (i : Zd d) (z : Space d), OpenSite S χ D β T R k i ω → GoodPt S χ D β T R k i ω z →
    (∀ z', GoodPt S χ D β T R k i ω z' → ∀ t ∈ T, ecost S χ D (2 * L0 d) t k i z z' ω ≤ ENNReal.ofReal (2 * R)) ∧
    (∀ i' z', LAdj i i' → OpenSite S χ D β T R k i' ω → GoodPt S χ D β T R k i' ω z' → ∀ t ∈ T, ecost S χ D (2 * L0 d) t k i z z' ω ≤ ENNReal.ofReal (3 * R)) ∧
    ∀ z', OpenSite S χ D β T R (k + 1) (child i) ω → GoodPt S χ D β T R (k + 1) (child i) ω z' →
      ∃ w, ∀ t ∈ T, ecost S χ D (2 * L0 d) t k i z w ω ≤ ENNReal.ofReal R ∧ ecost S χ D (2 * L0 d) t (k + 1) (child i) w z' ω ≤ ENNReal.ofReal (2 * R)

/-- **`StB4` (routes around bad clusters)**: the theorem `B4.routes` (for the noise: `B4.routes_noise`). The representatives are the MAIN sites: the infinite cluster of the eligible sites, all sites outside a box declared eligible. Use it with `ℓ = 8`, `a = e1`; then `B4.pt 8 k i = sctr k i`, `B4.child e1 i = child i`. -/
def StB4 (d : ℕ) : Prop := 2 ≤ d → ∀ {ℓ : ℝ}, 0 < ℓ → ∀ (a : Zd d) {A B : ℝ}, d * ℓ ≤ A → 0 ≤ B → ∀ n : ℕ, ∃ C Λ : ℝ, 0 < C ∧ 0 < Λ ∧
  ∀ {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {r : ℕ} {O E : ℕ → Ω → Set (Zd d)}, (∀ k ω, E k ω ⊆ O k ω) →
    (∀ k ω, ∀ z ∈ E k ω, B4.child a z ∈ O (k + 1) ω ∧ ∀ w, LAdj (B4.child a z) w → w ∈ O (k + 1) ω) →
    (∀ k, HigherDimLFPP.Perc.ProductBound P (fun z => {ω | z ∉ O k ω}) r) → (∀ k, HigherDimLFPP.Perc.ProductBound P (fun z => {ω | z ∉ E k ω}) r) → (∀ k z, P {ω | z ∉ E k ω} ≤ B4.thr d r) →
    ∀ k : ℕ, ∃ N, MeasurableSet N ∧ P N ≤ ENNReal.ofReal (C * Real.exp (d * (n + 3) * k - (k : ℝ) ^ 2)) ∧
      ∀ ω ∉ N, B4.Routed ℓ a (fun j => O j ω) (fun j => E j ω) (fun j => B4.mainSites (E j ω) (B4.side ℓ a A B n j)) (B4.reg d B n k) A Λ k
theorem nB4 (d : ℕ) : StB4 d := fun hd {_} hℓ a {_ _} hA hB n => let ⟨C, Λ, h1, h2, h⟩ := B4.routes hd hℓ a hA hB n; ⟨C, Λ, h1, h2, fun hE hc iO iE hp => h hE hc iO iE hp⟩

/-! ### `StB5` -/

/-- the ball of radius `A(k+1)² 2^{-k}` about `x` -/
def nr (A : ℝ) (k : ℕ) (x : Space d) : Set (Space d) := Metric.closedBall x (A * (k + 1) ^ 2 * msh k)

/-- **The links of the level `k` at `x`** for the metrics `E t`, `t ∈ T`: `Rep k` is the set of representatives of level `k`, `c t` the cost allowed at `t`.
There is a representative within `A(k+1)²2^{-k}` of `x`. ANY two representatives of level `k` near `x` and near `y`, `|x-y| ≤ A(k+1)²2^{-k}`, and ANY representatives of the levels `k` and `k+1` near `x` are joined inside `B̄(x, Λ(k+1)²2^{-k})` at cost `≤ c t`. -/
structure Linked (E : ℝ → ExtMetric (Space d)) (T : Set ℝ) (Rep : ℕ → Set (Space d)) (A Λ : ℝ) (c : ℝ → ℝ) (k : ℕ) (x : Space d) : Prop where
  rep : ∃ v ∈ Rep k, v ∈ nr A k x
  join : ∀ y ∈ nr A k x, ∀ v ∈ Rep k, ∀ w ∈ Rep k, v ∈ nr A k x → w ∈ nr A k y → ∀ t ∈ T, intDist (E t) (nr Λ k x) v w ≤ ENNReal.ofReal (c t)
  link : ∀ v ∈ Rep k, ∀ w ∈ Rep (k + 1), v ∈ nr A k x → w ∈ nr A (k + 1) x → ∀ t ∈ T, intDist (E t) (nr Λ k x) v w ≤ ENNReal.ofReal (c t)

/-- **`StB5` (links, Lemma 2.1(b))**, with one system `Rep` of representatives for all `ε`, all `t ∈ T`, for `X` and `h`: they are good points of open sites (the good points of the main eligible sites). "Any good point of an eligible site" would be false.
`c, C, Φ, Λ'` do not depend on `χ, D, β, T, R`. -/
def StB5 (d : ℕ) [NeZero d] (K : NoiseKernel d) : Prop := 2 ≤ d → ∃ pm : ℝ, 0 < pm ∧ ∀ b Λ R₀ A : ℝ, 0 ≤ R₀ → 8 * (d + 1) ≤ A → ∃ (Λ' c C : ℝ) (Φ : ℝ → ℝ), 0 < Λ' ∧ 0 < c ∧ 0 < C ∧ A1.InT Φ ∧
  ∀ (χ : ℝ → ℝ) (D : ℝ → Distr d → LSCMetric (Space d)) (β : ℝ) (T : Set ℝ) (R : ℝ), IsPar K χ D b Λ T → 0 ≤ β → β < √(2 * d) → 1 ≤ R → Up K χ D β T R pm →
    ∀ {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} (S : Setup K P), ∃ Rep : Ω → ℕ → Set (Space d),
      (∀ ω k, ∀ z ∈ Rep ω k, ∃ i, OpenSite S χ D β T R k i ω ∧ GoodPt S χ D β T R k i ω z) ∧
      ∀ g : Ω → Distr d, IsXh S g → ∀ (ε : ℝ) (k : ℕ), 0 < ε → ε ≤ 1 → Φ (1 / ε) ≤ k →
        Off P (C * Real.exp (C * k - c * ε ^ 2 * k ^ 2 / Real.log (k + 2))) fun ω => ∀ x ∈ Metric.closedBall (0 : Space d) R₀,
          Linked (fun t => (D t (g ω)).toExtMetric) T (Rep ω) A Λ' (fun t => R * Real.exp (ε * k) * uk S χ k t x ω) k x

/-!
**Derivation of `StB5`.** `c_K` a kernel radius, `C₀, cd` from `StB3`.
1. *Sites.* `O k ω = {i | OpenSite … k i ω}`, `E k ω = EligSite O k`. By `StB3`(a) and `B4.productBound_noise` both have `ProductBound` with a range `r = r(d, c_K, C₀)`. `EligSite` asks for `2d+2` open sites, so `P(i ∉ E) ≤ (2d+2)p ≤ thr d r` for `p = thr d r/(2d+2)`; by `StB3`(b) `pm = cd·p`. It depends on `d, K` only.
2. *Representatives.* `StB4` with `ℓ = 8`, `a = e1`, `n = 0`, `B = R₀ + 1`. `Rep ω k` = the good points of the sites in `B4.mainSites (E k ω) M_k` which are in `O k ω`. `M_k` must be ONE box for two radii: a good point is within `2^{-k}/32` of its site, so `rep` needs `StB4` at the radius `A - 1/32` (`≥ 8d`, therefore `A ≥ 8(d+1)`)
   and `join`, `link` need it at `A + 1/32`. The deterministic theorem `B4.routed_of_clusterBound` allows this: the box enters only by a lower bound for its side; take the box of `A + 1/32`. The events `Lat.ClusterBound` are the same.
3. *Cost.* An open path of `≤ Λ_4(k+1)^4` sites: each step `≤ 3R` by `StB3`(c), the edge to the child `≤ R` (units `k`) `+ 2R` (units `k+1`), the last step inside one site `≤ 2R`. All balls `B̄(sctr, 2L₀2^{-k})` are in `B̄(x, Λ'(k+1)²2^{-k})`, `Λ' = Λ_4 + A + 2L₀ + 9`.
4. *From `X_k` to `g`.* `X = X_k + H_k` and the Weyl rule on the ball: the factor is at most `e^{t(H_k(x)+osc)}`, `osc` by `StA2`(c) with `u = εk/(8(b+1))`; the units of the level `k+1` cost `2^Λ e^{b sup|H_{k,k+1}|}` more (`A2.Hband_sup_tail` on `2^{dk}` cells); `h = X + G`: `A2.G_tail`.
   All together `≤ Λ''(k+1)^4 e^{εk/2} R u_k ≤ R e^{εk}u_k` for `k ≥ Φ(1/ε)`, `Φ` a polynomial. Failure: `C exp(Ck - k²) + C exp(Ck - cε²k²/log(k+2))`; the first is of the second form since `ε ≤ 1`.
It fits. `R` enters only as a factor of the cost, `Λ` only through 4.
-/

/-! ### `StB6` -/

/-- the points where the field is thinner than the charge: `limsup_k H_k(x)/(k log 2) < q` -/
def IsThin (S' : ℕ → ℝ) (q : ℝ) : Prop := limsup (fun k : ℕ => ((S' k / (k * Real.log 2) : ℝ) : EReal)) atTop < (q : EReal)

/-- **`StB6` (chains to thick points, `R_t < ∞`)**, one parameter `t > 0`, no normalization.
(a) If `R_t(β') < ∞` for some `β' ∈ [0,√(2d))` (allowance `pm`), then almost surely for all connected open `U` any two points of `U` with `limsup H_k/(k log 2) < q(t)` have finite `D_t^X(·,·;U)`.
(b) By `sampled` there is `β` with `R_t(β) < ∞` for every allowance `p₁ > 0`. (c) `R_t(β) < ∞` for every `β ∈ [0,√(2d))` with `q(t) + β > 0` and every `p₁ > 0`. This is the only use of clause (iii). -/
def StB6 (d : ℕ) [NeZero d] (K : NoiseKernel d) : Prop := 2 ≤ d →
  (∃ pm : ℝ, 0 < pm ∧ ∀ (χ : ℝ → ℝ) (D : ℝ → Distr d → LSCMetric (Space d)) (t β' : ℝ), IsFam K χ D → 0 < t → 0 ≤ β' → β' < √(2 * d) → Rq K χ D β' pm t < ∞ →
    ∀ {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} (S : Setup K P), ∀ᵐ ω ∂P, ∀ U : Set (Space d), IsOpen U → IsConnected U → ∀ x ∈ U, ∀ y ∈ U,
      IsThin (fun k => S.H 0 k x ω) (chg χ t) → IsThin (fun k => S.H 0 k y ω) (chg χ t) → intDist (D t (S.Hfine ω)).toExtMetric U x y < ∞) ∧
  ∀ (χ : ℝ → ℝ) (D : ℝ → Distr d → LSCMetric (Space d)) (t : ℝ), IsFam K χ D → 0 < t →
    (∃ β : ℝ, 0 ≤ β ∧ β < √(2 * d) ∧ ∀ p₁ : ℝ, 0 < p₁ → Rq K χ D β p₁ t < ∞) ∧
    ∀ β : ℝ, 0 ≤ β → β < √(2 * d) → 0 < chg χ t + β → ∀ p₁ : ℝ, 0 < p₁ → Rq K χ D β p₁ t < ∞

/-!
**Derivation of `StB6`.** `pm` is the one of `StB5`.
(a) `up_of_Rq_lt` gives `R ≥ 1` with `Up K χ D β' {t} R pm`. `StB5` with `T = {t}`, `b = t`, `Λ = |χ(t)|`, `A = 8(d+1)`, `R₀ = 1, 2, …`, `g = X`, `ε = 1/m`: the failure probabilities are summable in `k`, so for a.e. `ω`, all `m, R₀`: `Linked` at all `x` of the ball for `k ≥ k(ω)`. If `limsup H_k(x)/(k log 2) < q - δ`, then `u_k(t,x) ≤ 2^{-tδk}` for large `k`;
with `ε < tδ log 2/2` the costs of `link` are summable and the balls `nr Λ' k x` shrink to `x`, so they are in `U` for large `k`; `A7.intDist_le_tsum` joins `v_k(x)` to `x`. Two representatives at one deep level `k`: a polygon in `U` with steps `≤ 2^{-k}`, `join` at its vertices (finite costs, no thinness needed). (`A7.ae_reg` for `Reg`.)
(b) `sampled` with `U = B(sctr 0 0, L₀)`: the pairs of the edges at level `0`, `β` from the clause. For the edge to the child the second point is sampled from `chaosK S β 1`, which has the null sets of `chaos S β` (`CanHi.ae_null_iff`, or `StCH` with `m = 1`). A finite random cost has mass `≤ p₁` above some `R` (finite measure `P ⊗ μ ⊗ μ`; joint measurability by `StA4`(a) and `measurable_chaosK`).
(c) `StCH`: `chaosK S β k`-almost every point has `lim H_i/(i log 2) = -β < q(t)`, so it is thin; (a) with `β' =` the `β` of (b) and `U = B(sctr 0 0, L₀)`; then as in (b).
It fits. No circle: `StB11` is not used.
-/

end ChargeContinuity.Skel
