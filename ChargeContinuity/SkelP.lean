import ChargeContinuity.SkelPDef

/-!
# The statements `StP1` to `StP7` (Section 5): exact statements

The statement of each step is a proposition `StPx`; the proofs are in the files with the names of the steps. The derivations between the steps are in `SkelPJoin.lean`, with the propositions as hypotheses.
`D = D_t`, `E = D_s`; the ordered pair `(t,s)` is arbitrary in `I`, so every statement also holds with `s`, `t` exchanged. All events are for ONE pair `(t,s)`; inside an event everything (points, paths, weights, regularity data) is quantified at once.

**Order of the constants.** `K` → `p₀`, `p₁` → the family, `I`, `β`, `θ`, `R` (`IsWork`) → `A`, `p_*`, `M_*`, `b₁` → `φ` → `C₀` (bound for `b'`) → `U`, `w`, `p`, `Kc` → all other constants → `ε`, `b'`, `s`, `t`, `n`.
`p₀`, `p₁` depend on `d`, `K` only (a smaller one is always allowed, `IsWork.mono`). `φ` is the smoothing density of `h_k(x)`.

**Remarks on the form of the statements:**
* `StP1`: three hypotheses more (`L ≤ e^{C₇ n}`, a same-metric level about `y`, exits `≤ ζ/3`). Bands of radii `6r`, `7r`.
* `StP3`: the cap `M` is free; `StP5` uses `M_* = 2·M_*(D6)`.
* `StP5`: the condition is `|P(z) - P(e)| > 4r_m` for ANY later time `e` of `P*`, not for the end of `P*` (`StP6` uses it on all subintervals).
* `StP7`(b): the claim without `𝓗` has its own constant `C₀` and follows from `StP2` on the trimmed path.
* `H ≥ 0`, `k₀ ≥ 0`, `δ ≤ 1` are written out in `StP2` and `StP7`: without the first two `H + k₀ + Φ(1/δ) ≤ …` would not bound `k₀`.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory TopologicalSpace Set Filter Topology
open PositiveQMetric StrongConfluence
open NonposCharge (Setup intDist intSetDist)
open scoped Distributions ENNReal NNReal

namespace ChargeContinuity.Skel

/-! ### `StP1` -/

open Classical in
/-- **`StP1` Rough comparison, deterministic** (one realization; `d` arbitrary). `D`, `E` locally regular length metrics, `V` compact, `w > 0` continuous on `V`; `r_i = A^{-i}`; `P` a `D`-path in `V` from `x = P(u)` to `y = P(v)` of `w`-length `≤ L`.
(H1) about every point of `P` at least `3n/4` of the levels `i ∈ [n,2n]` are mixed with the coefficients `η` (for `E`), `B` (for `D`);
(H2) about `y` one level `i ∈ [n/2,3n/4]` joins any two `E`-arms at cost `≤ C(ℓ_E + ℓ_E')`;
(H3) in both metrics the way from a point of `P` to distance `r_{2n}` costs `≥ e^{-C₇ n}`;
(H4) `x` and `y` reach distance `10 r_{⌊n/2⌋}` at `E`-cost `≤ ζ/3`; if `x`, `y` are closer than this, they are joined at cost `≤ ζ`.
Then `(w·E)(x,y;V) ≤ C₀(L + ζ)`. **Order:** `A`, `C₇` → `η` → `B`, `C` → `C₀`, `n₀` → everything else. (`θ = e^{-8(2C₇+1)}`, `η < θ/2`, `C' = 2B/θ + 1`, `C₀ = (1+C)(C'+2)`.) -/
def StP1 (d : ℕ) : Prop := ∀ A C₇ : ℝ, 2 ≤ A → 1 ≤ C₇ → ∃ η : ℝ, 0 < η ∧ ∀ B C : ℝ, 0 ≤ B → 0 ≤ C → ∃ (C₀ : ℝ) (n₀ : ℕ), 1 ≤ C₀ ∧
  ∀ (D E : LSCMetric (Space d)) (V : Set (Space d)) (w : Space d → ℝ) (P : ℝ → Space d) (u v L ζ : ℝ) (n : ℕ) (z : ℕ → Space d → Space d),
    Tkt.Reg D.toExtMetric → Tkt.Reg E.toExtMetric → IsCompact V → ContinuousOn w V → (∀ p ∈ V, 0 < w p) →
    IsPath D.toExtMetric P u v → MapsTo P (Icc u v) V → n₀ ≤ n → 0 < ζ → ζ ≤ 1 → 0 ≤ L → L ≤ Real.exp (C₇ * n) → wlen D.toExtMetric w P u v ≤ ENNReal.ofReal L →
    (∀ i, ∀ q ∈ Icc u v, ‖z i (P q) - P q‖ ≤ A⁻¹ ^ i / 1000) →
    (∀ q ∈ Icc u v, 3 / 4 * (n : ℝ) ≤ ((Finset.Icc n (2 * n)).filter fun i => MixLvl D.toExtMetric E.toExtMetric w V (z i (P q)) (A⁻¹ ^ i) η B).card) →
    (∃ i ∈ Finset.Icc (n / 2) (3 * n / 4), MixLvl E.toExtMetric E.toExtMetric w V (z i (P v)) (A⁻¹ ^ i) C C) →
    (∀ q ∈ Icc u v, ∀ y ∈ V, A⁻¹ ^ (2 * n) ≤ ‖y - P q‖ → ENNReal.ofReal (Real.exp (-(C₇ * n))) ≤ wdist D.toExtMetric w V (P q) y ∧ ENNReal.ofReal (Real.exp (-(C₇ * n))) ≤ wdist E.toExtMetric w V (P q) y) →
    (∀ q ∈ ({u, v} : Set ℝ), ∃ y, 10 * A⁻¹ ^ (n / 2) ≤ ‖y - P q‖ ∧ wdist E.toExtMetric w V (P q) y ≤ ENNReal.ofReal (ζ / 3)) →
    (‖P u - P v‖ ≤ 10 * A⁻¹ ^ (n / 2) → wdist E.toExtMetric w V (P u) (P v) ≤ ENNReal.ofReal ζ) →
      wdist E.toExtMetric w V (P u) (P v) ≤ ENNReal.ofReal (C₀ * (L + ζ))

variable {d : ℕ} [NeZero d]

/-! ### `StP2` -/

/-- **`StP2` Rough comparison with exact end points, Lemma 5.1.** In the ball `B̄(0,ρ)`, off probability `C e^{-cn}`, if `|t-s| n ≤ c₀`: for every `D_t`-path `P` in the ball whose ends are regular FOR `s` with data `(δ,H,k₀)`, every `V` which contains the closed tube of radius `e^{-c₀δn}` about `P`,
and every weight `w > 0` with `|log w| ≤ c₀δn` on the tube and `log w` Lipschitz with constant `e^{c₀δn}` at distances `≤ e^{-c₀δn}` there: if `∫_P w ds_D ≤ e^{c₀δn}` and `H + k₀ + Φ(1/δ) ≤ c₀δn`, then `(w·D_s)(x,y;V) ≤ C₀ ∫_P w ds_D + e^{-c₀δn}`.
`C₀`, `c₀`, `Φ` do not depend on `δ`, `H`, `k₀`, `w`, `P`, `n`, `s`, `t`. Take `V` the tube itself to have the target paths there. -/
def StP2 (K : NoiseKernel d) : Prop := ∃ p₀ p₁ : ℝ, 0 < p₀ ∧ 0 < p₁ ∧
  ∀ (χ : ℝ → ℝ) (D : ℝ → Distr d → LSCMetric (Space d)) (a b β θ R : ℝ), IsWork K χ D a b β θ R p₀ p₁ →
    ∀ (φ : PinDensity (Space d)) (ρ : ℝ), 0 < ρ → ∃ (C₀ c₀ : ℝ) (Φ : ℝ → ℝ) (C c : ℝ), 4 ≤ C₀ ∧ 0 < c₀ ∧ A1.InT Φ ∧ 0 < C ∧ 0 < c ∧
      ∀ {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} (S : Setup K μ) (g : Ω → Distr d), IsWorkField S g →
        ∀ t ∈ Icc a b, ∀ s ∈ Icc a b, ∀ n : ℕ, |t - s| * n ≤ c₀ → Off μ (C * Real.exp (-(c * n))) fun ω =>
          ∀ (P : ℝ → Space d) (u v : ℝ) (V : Set (Space d)) (w : Space d → ℝ) (δ H k₀ : ℝ),
            IsPath (D t (g ω)).toExtMetric P u v → MapsTo P (Icc u v) (Metric.closedBall 0 ρ) → Metric.cthickening (Real.exp (-(c₀ * δ * n))) (P '' Icc u v) ⊆ V →
            0 < δ → δ ≤ 1 → 0 ≤ H → 0 ≤ k₀ → H + k₀ + Φ (1 / δ) ≤ c₀ * δ * n → RegPt φ (g ω) (chg χ s) δ H k₀ (P u) → RegPt φ (g ω) (chg χ s) δ H k₀ (P v) →
            (∀ x ∈ Metric.cthickening (Real.exp (-(c₀ * δ * n))) (P '' Icc u v), 0 < w x ∧ |Real.log (w x)| ≤ c₀ * δ * n) →
            (∀ x ∈ Metric.cthickening (Real.exp (-(c₀ * δ * n))) (P '' Icc u v), ∀ y ∈ Metric.cthickening (Real.exp (-(c₀ * δ * n))) (P '' Icc u v), ‖x - y‖ ≤ Real.exp (-(c₀ * δ * n)) →
              |Real.log (w x) - Real.log (w y)| ≤ Real.exp (c₀ * δ * n) * ‖x - y‖) →
            wlen (D t (g ω)).toExtMetric w P u v ≤ ENNReal.ofReal (Real.exp (c₀ * δ * n)) →
              wdist (D s (g ω)).toExtMetric w V (P u) (P v) ≤ ENNReal.ofReal C₀ * wlen (D t (g ω)).toExtMetric w P u v + ENNReal.ofReal (Real.exp (-(c₀ * δ * n)))

/-! ### `StP3` -/

/-- **`StP3` The annular test.** Only Definition 1.1 is used. (a) The test at `(z,r)` for the field pinned there is, up to null sets, an event of the field modulo constants in the open annulus `r/4 < |x-z| < 4r`. (b) Its probability is the same for every `(z,r)`, every noise and both work fields.
(c) Fixed `(z,r)`, almost surely, for all `M`, `b'`, `κ`: if `s_s(z,r) ≤ e^κ s_t(z,r)`, the test for the pinned field gives the test in the metrics of `g` itself, for parents of length `≤ M s_t(z,r)` and with `b'e^κ`. Monotone in `M` and `b'`: `HTest.mono`. -/
def StP3 (K : NoiseKernel d) : Prop := ∀ (χ : ℝ → ℝ) (D : ℝ → Distr d → LSCMetric (Space d)), IsFam K χ D → ∀ s t : ℝ, 0 < s → 0 < t →
  ∀ {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} (S : Setup K μ) (g : Ω → Distr d), IsWorkField S g → ∀ (z : Space d) (r : ℝ), 0 < r →
    (∀ M b' : ℝ, Sep.Loc μ (restrictionSigma g (oband .round z r (1 / 4) 4)) {ω | HTest (D t (pinF (pinA d) (g ω) z r)).toExtMetric (D s (pinF (pinA d) (g ω) z r)).toExtMetric M b'}) ∧
    (∀ {Ω' : Type} [MeasurableSpace Ω'] {μ' : Measure Ω'} (S' : Setup K μ') (M b' : ℝ),
      μ {ω | ¬ HTest (D t (pinF (pinA d) (g ω) z r)).toExtMetric (D s (pinF (pinA d) (g ω) z r)).toExtMetric M b'} =
        μ' {ω | ¬ HTest (D t (pinF (pinA d) (S'.h ω) 0 1)).toExtMetric (D s (pinF (pinA d) (S'.h ω) 0 1)).toExtMetric M b'}) ∧
    ∀ᵐ ω ∂μ, ∀ M b' κ : ℝ, HTest (D t (pinF (pinA d) (g ω) z r)).toExtMetric (D s (pinF (pinA d) (g ω) z r)).toExtMetric M b' →
      unitS (pinA d) χ s (g ω) z r ≤ Real.exp κ * unitS (pinA d) χ t (g ω) z r →
        HTestAt (D t (g ω)).toExtMetric (D s (g ω)).toExtMetric z r (M * unitS (pinA d) χ t (g ω) z r) (b' * Real.exp κ)

/-! ### `StP4` -/

/-- **`StP4` Penalized geodesics are regular.** There is a fixed `b₁` such that for `U`, `w`, `Kc` with an exponent `p > b₁` there are fixed `δ₀`, `C₁₀`, `C`, `c`: for `|t-s| ≤ c`, off probability `C e^{-cN}`, every minimizing path `P` for `M_D` with ends in `Kc`, at distance `> 4e^{-N}`, and of cost `≤ e^N` keeps clearance `≥ e^{-C₁₀ N}` from `∂U`, and
every point of the trimmed path `P*` (radius `e^{-N}`) is regular at `t` AND at `s` with the margin `δ₀`, `H = 0` and depth `k₀ ≤ C₁₀ N`. The depth is LINEAR in `N` with a fixed factor: `StP6` needs this. -/
def StP4 (K : NoiseKernel d) : Prop := ∃ p₀ p₁ : ℝ, 0 < p₀ ∧ 0 < p₁ ∧
  ∀ (χ : ℝ → ℝ) (D : ℝ → Distr d → LSCMetric (Space d)) (a b β θ R : ℝ), IsWork K χ D a b β θ R p₀ p₁ → ∃ b₁ : ℝ, 0 < b₁ ∧
    ∀ (φ : PinDensity (Space d)) (U : Set (Space d)) (w : Space d → ℝ) (p : ℝ) (Pl Kc : Set (Space d)), IsPen U w p Pl Kc → b₁ < p → ∃ δ₀ C₁₀ C c : ℝ, 0 < δ₀ ∧ δ₀ ≤ 1 ∧ 0 < C₁₀ ∧ 0 < C ∧ 0 < c ∧
      ∀ {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} (S : Setup K μ) (g : Ω → Distr d), IsWorkField S g →
        ∀ t ∈ Icc a b, ∀ s ∈ Icc a b, |t - s| ≤ c → ∀ N : ℕ, Off μ (C * Real.exp (-(c * N))) fun ω =>
          ∀ (P : ℝ → Space d) (u v : ℝ), IsMin (D t (g ω)).toExtMetric w U P u v → P u ∈ Kc → P v ∈ Kc → wdist (D t (g ω)).toExtMetric w U (P u) (P v) ≤ ENNReal.ofReal (Real.exp N) → 4 * Real.exp (-N) < ‖P u - P v‖ →
            (∀ q ∈ Icc u v, Real.exp (-(C₁₀ * N)) ≤ Metric.infDist (P q) Uᶜ) ∧
            ∀ u' v', IsTrim P u v (Real.exp (-N)) u' v' → ∀ q ∈ Icc u' v', RegPt φ (g ω) (chg χ t) δ₀ 0 (C₁₀ * N) (P q) ∧ RegPt φ (g ω) (chg χ s) δ₀ 0 (C₁₀ * N) (P q)

/-! ### `StP5` -/

/-- **`StP5` One improvement step**, (5.9). `A` (ratio of the scales), `p_*`, `M_*`, `b₁` are fixed before `C₀`, `U`, `w`, `Kc`. If `P(𝓗(b')) ≥ 1 - p_*` for the pair `(t,s)`, `1 ≤ b' ≤ C₀`, `N ≥ C(1 + log 1/ε)`, `m ≥ C₁₁N`, `|t-s| m ≤ cε`, then off probability `C e^{-cm} + C e^{-cN}`, for every `P`, `P*` as in `StP4`:
**for all times `q ≤ e` of `P*` with `|P(q) - P(e)| > 4A^{-m}`** there is an interval `[q,q₁] ⊆ [q,e]` of `w`-length `l ≥ e^{-C₁₃ m}`, and in it an interval `[s₁,s₂]` of `w`-length `l' ≥ c_* l` with `M_E(P(s₁),P(s₂)) ≤ (b' + ε/6) l'`. -/
def StP5 (K : NoiseKernel d) : Prop := ∃ p₀ p₁ : ℝ, 0 < p₀ ∧ 0 < p₁ ∧
  ∀ (χ : ℝ → ℝ) (D : ℝ → Distr d → LSCMetric (Space d)) (a b β θ R : ℝ), IsWork K χ D a b β θ R p₀ p₁ → ∃ A pS MS b₁ : ℝ, 2 ≤ A ∧ 0 < pS ∧ pS < 1 ∧ 1 ≤ MS ∧ 0 < b₁ ∧
    ∀ C₀ : ℝ, 1 ≤ C₀ → ∀ (U : Set (Space d)) (w : Space d → ℝ) (p : ℝ) (Pl Kc : Set (Space d)), IsPen U w p Pl Kc → b₁ < p →
      ∃ cS C₁₁ C₁₃ C c : ℝ, 0 < cS ∧ cS < 1 ∧ 1 ≤ C₁₁ ∧ 0 < C₁₃ ∧ 0 < C ∧ 0 < c ∧
        ∀ t ∈ Icc a b, ∀ s ∈ Icc a b, ∀ ε b' : ℝ, 0 < ε → ε < 1 / 4 → 1 ≤ b' → b' ≤ C₀ → HProb K D t s MS b' pS →
          ∀ N m : ℕ, C * (1 + Real.log (1 / ε)) ≤ N → C₁₁ * N ≤ m → |t - s| * m ≤ c * ε →
            ∀ {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} (S : Setup K μ) (g : Ω → Distr d), IsWorkField S g → Off μ (C * Real.exp (-(c * m)) + C * Real.exp (-(c * N))) fun ω =>
              ∀ (P : ℝ → Space d) (u v u' v' : ℝ), IsMin (D t (g ω)).toExtMetric w U P u v → P u ∈ Kc → P v ∈ Kc → wdist (D t (g ω)).toExtMetric w U (P u) (P v) ≤ ENNReal.ofReal (Real.exp N) →
                4 * Real.exp (-N) < ‖P u - P v‖ → IsTrim P u v (Real.exp (-N)) u' v' → ∀ q e, u' ≤ q → q ≤ e → e ≤ v' → 4 * A⁻¹ ^ m < ‖P q - P e‖ →
                  ∃ q₁ s₁ s₂, q ≤ s₁ ∧ s₁ ≤ s₂ ∧ s₂ ≤ q₁ ∧ q₁ ≤ e ∧ ENNReal.ofReal (Real.exp (-(C₁₃ * m))) ≤ wlen (D t (g ω)).toExtMetric w P q q₁ ∧
                    ENNReal.ofReal cS * wlen (D t (g ω)).toExtMetric w P q q₁ ≤ wlen (D t (g ω)).toExtMetric w P s₁ s₂ ∧
                    wdist (D s (g ω)).toExtMetric w U (P s₁) (P s₂) ≤ ENNReal.ofReal (b' + ε / 6) * wlen (D t (g ω)).toExtMetric w P s₁ s₂

/-! ### `StP6` -/

/-- **`StP6` Amplification with free end points, (5.6).** `P(𝓗(b')) ≥ 1 - p_*` for `(t,s)`, `1 ≤ b' ≤ C₀`, `0 < ε < 1/4`, `λ = 1/Λ(1/ε)`, `n ≥ Φ(1/ε)`, `|t-s| n ≤ cε`: off probability `C e^{-cλn}`, all `x, y ∈ Kc` with `M_D(x,y) ≤ e^{λn}` have `x', y' ∈ U` with `|x-x'| + |y-y'| ≤ e^{-cλn}`
and `M_E(x',y') ≤ (b'+ε) M_D(x,y) + e^{-cλn}`. `Λ`, `Φ ∈ 𝒯`, `c`, `C` do not depend on `ε`, `b'`, `s`, `t`, `n`. -/
def StP6 (K : NoiseKernel d) : Prop := ∃ p₀ p₁ : ℝ, 0 < p₀ ∧ 0 < p₁ ∧
  ∀ (χ : ℝ → ℝ) (D : ℝ → Distr d → LSCMetric (Space d)) (a b β θ R : ℝ), IsWork K χ D a b β θ R p₀ p₁ → ∃ pS MS b₁ : ℝ, 0 < pS ∧ pS < 1 ∧ 1 ≤ MS ∧ 0 < b₁ ∧
    ∀ C₀ : ℝ, 1 ≤ C₀ → ∀ (U : Set (Space d)) (w : Space d → ℝ) (p : ℝ) (Pl Kc : Set (Space d)), IsPen U w p Pl Kc → b₁ < p →
      ∃ (Λ Φ : ℝ → ℝ) (C c : ℝ), A1.InT Λ ∧ A1.InT Φ ∧ 0 < C ∧ 0 < c ∧
        ∀ t ∈ Icc a b, ∀ s ∈ Icc a b, ∀ ε b' : ℝ, 0 < ε → ε < 1 / 4 → 1 ≤ b' → b' ≤ C₀ → HProb K D t s MS b' pS → ∀ n : ℕ, Φ (1 / ε) ≤ n → |t - s| * n ≤ c * ε →
          ∀ {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} (S : Setup K μ) (g : Ω → Distr d), IsWorkField S g → Off μ (C * Real.exp (-(c * (n / Λ (1 / ε))))) fun ω =>
            ∀ x ∈ Kc, ∀ y ∈ Kc, wdist (D t (g ω)).toExtMetric w U x y ≤ ENNReal.ofReal (Real.exp (n / Λ (1 / ε))) →
              ∃ x' ∈ U, ∃ y' ∈ U, ‖x - x'‖ + ‖y - y'‖ ≤ Real.exp (-(c * (n / Λ (1 / ε)))) ∧
                wdist (D s (g ω)).toExtMetric w U x' y' ≤ ENNReal.ofReal (b' + ε) * wdist (D t (g ω)).toExtMetric w U x y + ENNReal.ofReal (Real.exp (-(c * (n / Λ (1 / ε)))))

/-! ### `StP7` -/

/-- **`StP7`(a) Exact end points, (5.7).** As `StP6`, for `x, y ∈ Kc` regular FOR `s` with data `(δ,H,k₀)`: if `H + k₀ + Φ(1/δ) ≤ cδλn`, then `M_E(x,y) ≤ (b'+ε) M_D(x,y) + e^{-cδλn}`. One event for all `δ`, `H`, `k₀`. -/
def StP7a (K : NoiseKernel d) : Prop := ∃ p₀ p₁ : ℝ, 0 < p₀ ∧ 0 < p₁ ∧
  ∀ (χ : ℝ → ℝ) (D : ℝ → Distr d → LSCMetric (Space d)) (a b β θ R : ℝ), IsWork K χ D a b β θ R p₀ p₁ → ∃ pS MS b₁ : ℝ, 0 < pS ∧ pS < 1 ∧ 1 ≤ MS ∧ 0 < b₁ ∧
    ∀ (φ : PinDensity (Space d)) (C₀ : ℝ), 1 ≤ C₀ → ∀ (U : Set (Space d)) (w : Space d → ℝ) (p : ℝ) (Pl Kc : Set (Space d)), IsPen U w p Pl Kc → b₁ < p →
      ∃ (Λ Φ : ℝ → ℝ) (C c : ℝ), A1.InT Λ ∧ A1.InT Φ ∧ 0 < C ∧ 0 < c ∧
        ∀ t ∈ Icc a b, ∀ s ∈ Icc a b, ∀ ε b' : ℝ, 0 < ε → ε < 1 / 4 → 1 ≤ b' → b' ≤ C₀ → HProb K D t s MS b' pS → ∀ n : ℕ, Φ (1 / ε) ≤ n → |t - s| * n ≤ c * ε →
          ∀ {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} (S : Setup K μ) (g : Ω → Distr d), IsWorkField S g → Off μ (C * Real.exp (-(c * (n / Λ (1 / ε))))) fun ω =>
            ∀ x ∈ Kc, ∀ y ∈ Kc, wdist (D t (g ω)).toExtMetric w U x y ≤ ENNReal.ofReal (Real.exp (n / Λ (1 / ε))) →
              ∀ δ H k₀ : ℝ, 0 < δ → δ ≤ 1 → 0 ≤ H → 0 ≤ k₀ → H + k₀ + Φ (1 / δ) ≤ c * δ * (n / Λ (1 / ε)) → RegPt φ (g ω) (chg χ s) δ H k₀ x → RegPt φ (g ω) (chg χ s) δ H k₀ y →
                wdist (D s (g ω)).toExtMetric w U x y ≤ ENNReal.ofReal (b' + ε) * wdist (D t (g ω)).toExtMetric w U x y + ENNReal.ofReal (Real.exp (-(c * δ * (n / Λ (1 / ε)))))

/-- **`StP7`(b) The same without a hypothesis on `𝓗`**, with a fixed constant `C₀` for `b' + ε`; here no `ε` occurs and `λ` is a fixed number (contained in `c`). It starts the induction of `StR9`. -/
def StP7b (K : NoiseKernel d) : Prop := ∃ p₀ p₁ : ℝ, 0 < p₀ ∧ 0 < p₁ ∧
  ∀ (χ : ℝ → ℝ) (D : ℝ → Distr d → LSCMetric (Space d)) (a b β θ R : ℝ), IsWork K χ D a b β θ R p₀ p₁ → ∃ b₁ : ℝ, 0 < b₁ ∧
    ∀ (φ : PinDensity (Space d)) (U : Set (Space d)) (w : Space d → ℝ) (p : ℝ) (Pl Kc : Set (Space d)), IsPen U w p Pl Kc → b₁ < p →
      ∃ (C₀ : ℝ) (Φ : ℝ → ℝ) (C c : ℝ), 1 ≤ C₀ ∧ A1.InT Φ ∧ 0 < C ∧ 0 < c ∧
        ∀ t ∈ Icc a b, ∀ s ∈ Icc a b, ∀ n : ℕ, |t - s| * n ≤ c →
          ∀ {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} (S : Setup K μ) (g : Ω → Distr d), IsWorkField S g → Off μ (C * Real.exp (-(c * n))) fun ω =>
            ∀ x ∈ Kc, ∀ y ∈ Kc, wdist (D t (g ω)).toExtMetric w U x y ≤ ENNReal.ofReal (Real.exp (c * n)) →
              ∀ δ H k₀ : ℝ, 0 < δ → δ ≤ 1 → 0 ≤ H → 0 ≤ k₀ → H + k₀ + Φ (1 / δ) ≤ c * δ * n → RegPt φ (g ω) (chg χ s) δ H k₀ x → RegPt φ (g ω) (chg χ s) δ H k₀ y →
                wdist (D s (g ω)).toExtMetric w U x y ≤ ENNReal.ofReal C₀ * wdist (D t (g ω)).toExtMetric w U x y + ENNReal.ofReal (Real.exp (-(c * δ * n)))

/-- **`StP7`**: both claims. -/
def StP7 (K : NoiseKernel d) : Prop := StP7a K ∧ StP7b K

end ChargeContinuity.Skel
