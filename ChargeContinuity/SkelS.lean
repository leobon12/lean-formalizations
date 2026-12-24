import ChargeContinuity.SkelSDef

/-!
# The statements `S4a` to `StS10`: exact statements (`StS1`, `StS2`: `SkelS1.lean`)

The statement of step XX is the proposition `StXX d`; the proof is in the file `XX.lean`. The derivations between the steps are in `SkelSJoin*.lean`, with the propositions as hypotheses.

**Where the units enter.** Only `StS1` and `StS2` speak about a calibrated family (`E log Z_t = 0`, `StD7`). Their conclusion is the word `Incr`, and `S4a` to `StS10`, `StU1` to `StU3` use only `Incr`. This is enough, since a mesh for all parameters is made again in `S6a`, with its own numbers `θ`, `R`.

**The field.** `StS1` to `StS8` are about `S.h`, the pinned field of a noise `S : Setup K P`; `StS9`, `StS10` and U are about every pinned field on every probability space. `SkelS.ae_transfer` goes from the first to the second.

**The countable set `S` of parameters** is arbitrary in `S4a` to `S6a`: not dense, no order between the choice of `S` and the constants `p₀`. So one may add one deterministic parameter `t` to `S` (this is used in `StS5` and `StS9`).

**Constants.** `p₀`, the smallest exponent of the weights, depends on the family and on `I`, in `StS2` and `StS4b` also on the density `φ`. `StS1`, `StS2`: `SkelS1.lean`.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory TopologicalSpace Set Filter Topology
open PositiveQMetric StrongConfluence
open NonposCharge (Setup)
open scoped Distributions ENNReal NNReal

namespace ChargeContinuity.Skel

/-! ### `StS1`, `StS2`: increments -/

section Inc
variable {d : ℕ} [NeZero d]

/-- **Increments of the epigraph**: for every template with exponent `p` and every test function, `Y_t = sup{f(x,y,a) : a ≥ φ(M_t(x,y))}` satisfies (8.1). `Ψ` depends on the template and on `f`. -/
def Inc1 (K : NoiseKernel d) (D : ℝ → Distr d → LSCMetric (Space d)) (I : Set ℝ) (p : ℝ) : Prop :=
  ∀ (c : Space d) (R : ℝ) (w : Space d → ℝ) (Pl : Set (Space d)), IsTpl p c R w Pl → ∀ f : Space d × Space d × ℝ → ℝ, IsTest (Metric.ball c R) f →
    ∃ Ψ : ℝ → ℝ, A1.InT Ψ ∧ ∀ {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} (S : Setup K P),
      S3.Tail P Ψ I fun ω s t => edist (Yt (Metric.ball c R) f (Mloc D w (Metric.ball c R) (S.h ω) s)) (Yt (Metric.ball c R) f (Mloc D w (Metric.ball c R) (S.h ω) t))

/-- **Increments on regular points**: for every template with exponent `p`, every closed ball `B̄(z,r)` in the plateau and all regularity data `(q,δ,H,k₀)`: the supremum over the regular points `x, y` of `|log(1+M_s(x,y)) - log(1+M_t(x,y))|` satisfies (8.1) for the parameters `s, t` with
`q ≤ q(s), q(t)`; and `M_t` is bounded on the pairs of regular points, almost surely for each such `t`. `Ψ` depends on all of this, not on `s, t`. -/
def Inc2 (K : NoiseKernel d) (χ : ℝ → ℝ) (D : ℝ → Distr d → LSCMetric (Space d)) (φ : PinDensity (Space d)) (I : Set ℝ) (p : ℝ) : Prop :=
  ∀ (c : Space d) (R : ℝ) (w : Space d → ℝ) (Pl : Set (Space d)), IsTpl p c R w Pl →
    ∀ (z : Space d) (r : ℝ), Metric.closedBall z r ⊆ Pl → ∀ q δ H k₀ : ℝ, 0 < δ →
      ∃ Ψ : ℝ → ℝ, A1.InT Ψ ∧ ∀ {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} (S : Setup K P),
        (S3.Tail P Ψ (parI χ I q) fun ω s t => ⨆ x ∈ Reg φ (S.h ω) q δ H k₀ (Metric.closedBall z r), ⨆ y ∈ Reg φ (S.h ω) q δ H k₀ (Metric.closedBall z r),
          ldist (Mloc D w (Metric.ball c R) (S.h ω) s x y) (Mloc D w (Metric.ball c R) (S.h ω) t x y)) ∧
        ∀ t ∈ parI χ I q, ∀ᵐ ω ∂P, ∃ C : ℝ, ∀ x ∈ Reg φ (S.h ω) q δ H k₀ (Metric.closedBall z r), ∀ y ∈ Reg φ (S.h ω) q δ H k₀ (Metric.closedBall z r),
          Mloc D w (Metric.ball c R) (S.h ω) t x y ≤ ENNReal.ofReal C

/-- **The conclusion of `StS1` and `StS2`**, all that the later steps use of Sections 5 to 7: for all large exponents `p` of the weights. For `StS2` "large" may depend on the density `φ` of the averages, as in `StP7`. -/
def Incr (K : NoiseKernel d) (χ : ℝ → ℝ) (D : ℝ → Distr d → LSCMetric (Space d)) (I : Set ℝ) : Prop :=
  (∃ p₀ : ℝ, ∀ p : ℝ, p₀ ≤ p → Inc1 K D I p) ∧ ∀ φ : PinDensity (Space d), tsupport φ.toFun ⊆ Metric.closedBall 0 1 → ∃ p₀ : ℝ, ∀ p : ℝ, p₀ ≤ p → Inc2 K χ D φ I p

end Inc

variable (d : ℕ) [NeZero d]

/-- **`StS4a`, continuous local families.** For each template with exponent `p ≥ p₀` and each countable `S ⊆ I`, almost surely: `M_s` is lsc on `U × U` for `s ∈ S`, and `s ↦ M_s` extends from `S` to `t ∈ I`, continuously for the epigraph topology over `U × U`.
(For countably many templates intersect. At `s ∈ S` the extension is `M_s`, by the constant sequence and lower semicontinuity.) -/
def StS4a : Prop := ∀ (K : NoiseKernel d) (χ : ℝ → ℝ) (D : ℝ → Distr d → LSCMetric (Space d)), IsFam K χ D → ∀ a b : ℝ, 0 < a → a < b → Incr K χ D (Icc a b) →
  ∃ p₀ : ℝ, ∀ p : ℝ, p₀ ≤ p → ∀ (c : Space d) (R : ℝ) (w : Space d → ℝ) (Pl : Set (Space d)), IsTpl p c R w Pl → ∀ S : Set ℝ, S.Countable → S ⊆ Icc a b →
    ∀ {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} (N : Setup K P), ∀ᵐ ω ∂P,
      (∀ s ∈ S, LowerSemicontinuousOn (fun q : Space d × Space d => Mloc D w (Metric.ball c R) (N.h ω) s q.1 q.2) (Metric.ball c R ×ˢ Metric.ball c R)) ∧
      ∃ F : ℝ → Space d → Space d → ℝ≥0∞, EpiExt S (Icc a b) (Metric.ball c R) (Mloc D w (Metric.ball c R) (N.h ω)) F

/-- **`StS4b`, values at regular points.** Template, ball in the plateau and data `(q,δ,H,k₀)` as in `StS2`, `S ⊆ I` countable. Almost surely, over the parameters `s ∈ S` with `q ≤ q(s)` and all pairs of regular points: `M_s(x,y)` is bounded by one number, and `s ↦ M_s(x,y)` is
uniformly continuous, uniformly in the pair. Derived from `Incr` and `S3` in `SkelSJoin1.lean`. -/
def StS4b : Prop := ∀ (K : NoiseKernel d) (χ : ℝ → ℝ) (D : ℝ → Distr d → LSCMetric (Space d)) (a b : ℝ), Incr K χ D (Icc a b) →
  ∀ φ : PinDensity (Space d), tsupport φ.toFun ⊆ Metric.closedBall 0 1 → ∃ p₀ : ℝ, ∀ p : ℝ, p₀ ≤ p → ∀ (c : Space d) (R : ℝ) (w : Space d → ℝ) (Pl : Set (Space d)), IsTpl p c R w Pl →
    ∀ (z : Space d) (r : ℝ), Metric.closedBall z r ⊆ Pl → ∀ q δ H k₀ : ℝ, 0 < δ → ∀ S : Set ℝ, S.Countable → S ⊆ Icc a b →
      ∀ {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} (N : Setup K P), ∀ᵐ ω ∂P,
        (∃ C : ℝ, ∀ s ∈ parI χ S q, ∀ x ∈ Reg φ (N.h ω) q δ H k₀ (Metric.closedBall z r), ∀ y ∈ Reg φ (N.h ω) q δ H k₀ (Metric.closedBall z r), Mloc D w (Metric.ball c R) (N.h ω) s x y ≤ ENNReal.ofReal C) ∧
        ∀ ε : ℝ, 0 < ε → ∃ ρ : ℝ, 0 < ρ ∧ ∀ s ∈ parI χ S q, ∀ s' ∈ parI χ S q, |s - s'| ≤ ρ →
          ∀ x ∈ Reg φ (N.h ω) q δ H k₀ (Metric.closedBall z r), ∀ y ∈ Reg φ (N.h ω) q δ H k₀ (Metric.closedBall z r), Mloc D w (Metric.ball c R) (N.h ω) s x y ≤ Mloc D w (Metric.ball c R) (N.h ω) s' x y + ENNReal.ofReal ε

/-- **`StS5`, simultaneous separation (8.2).** For `F ⊂ U` compact and `a' > 0`, almost surely one `m > 0` bounds `M_s(x,y)` from below for all `s ∈ S` and all `x, y ∈ F` with `|x-y| ≥ a'`. (By (R) this is the same as (8.2) for the extension to `t ∈ I`, on a slightly smaller `F`.) -/
def StS5 : Prop := ∀ (K : NoiseKernel d) (χ : ℝ → ℝ) (D : ℝ → Distr d → LSCMetric (Space d)), IsFam K χ D → ∀ a b : ℝ, 0 < a → a < b → Incr K χ D (Icc a b) →
  ∃ p₀ : ℝ, ∀ p : ℝ, p₀ ≤ p → ∀ (c : Space d) (R : ℝ) (w : Space d → ℝ) (Pl : Set (Space d)), IsTpl p c R w Pl → ∀ S : Set ℝ, S.Countable → S ⊆ Icc a b →
    ∀ F : Set (Space d), IsCompact F → F ⊆ Metric.ball c R → ∀ a' : ℝ, 0 < a' →
      ∀ {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} (N : Setup K P), ∀ᵐ ω ∂P, ∃ m : ℝ, 0 < m ∧
        ∀ s ∈ S, ∀ x ∈ F, ∀ y ∈ F, a' ≤ ‖x - y‖ → ENNReal.ofReal m ≤ Mloc D w (Metric.ball c R) (N.h ω) s x y

/-- **`StS6a`, the simultaneous data (low), (up) for a countable `S ⊆ I`**, for every `β ∈ [0,√(2d))` with `inf_I (q + β) > 0` and all allowances `p₀, p₁ > 0`. -/
def StS6a : Prop := ∀ (K : NoiseKernel d) (χ : ℝ → ℝ) (D : ℝ → Distr d → LSCMetric (Space d)), IsFam K χ D → ∀ a b : ℝ, 0 < a → a < b → Incr K χ D (Icc a b) →
  ∀ β c : ℝ, 0 ≤ β → β < √(2 * d) → 0 < c → (∀ t ∈ Icc a b, c ≤ chg χ t + β) → ∀ S : Set ℝ, S.Countable → S ⊆ Icc a b → ∀ p₀ p₁ : ℝ, 0 < p₀ → 0 < p₁ →
    ∃ θ R : ℝ, IsSimData K χ D β (Icc a b) S θ R p₀ p₁

/-- **`StS6b`, (8.3) at infinitely many scales.** For a countable `S ⊆ I` there is `C_*` such that almost surely, for all `s ∈ S` at once: about EVERY point `x` there are good bands at arbitrarily small scales (with centre `z`, `|x-z| ≤ r`), and about `0` at arbitrarily large scales. -/
def StS6b : Prop := ∀ (K : NoiseKernel d) (χ : ℝ → ℝ) (D : ℝ → Distr d → LSCMetric (Space d)), IsFam K χ D → ∀ a b : ℝ, 0 < a → a < b → Incr K χ D (Icc a b) →
  ∀ S : Set ℝ, S.Countable → S ⊆ Icc a b → ∃ C : ℝ, 1 ≤ C ∧ ∀ {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} (N : Setup K P), ∀ᵐ ω ∂P,
    (∀ (x : Space d) (ε : ℝ), 0 < ε → ∃ (z : Space d) (r : ℝ), 0 < r ∧ r ≤ ε ∧ ‖x - z‖ ≤ r ∧ ∀ s ∈ S, JoinBand (D s (N.h ω)).toExtMetric z r C) ∧
    ∀ M : ℝ, ∃ r : ℝ, M ≤ r ∧ 0 < r ∧ ∀ s ∈ S, JoinBand (D s (N.h ω)).toExtMetric 0 r C

/-- **`StS6c`, exits of regular points are cheap, uniformly in `s ∈ S`.** For regularity data `(q,δ,H,k₀)` and a bounded ball, almost surely for every `ε > 0` there is `ρ > 0`: every regular `x` in the ball has, for every `s ∈ S` with `q ≤ q(s)`, a point `y` with `|y-x| ≥ ρ` and `D_s(x,y) ≤ ε`. -/
def StS6c : Prop := ∀ (K : NoiseKernel d) (χ : ℝ → ℝ) (D : ℝ → Distr d → LSCMetric (Space d)), IsFam K χ D → ∀ a b : ℝ, 0 < a → a < b → Incr K χ D (Icc a b) →
  ∀ S : Set ℝ, S.Countable → S ⊆ Icc a b → ∀ φ : PinDensity (Space d), tsupport φ.toFun ⊆ Metric.closedBall 0 1 → ∀ q δ H k₀ r : ℝ, 0 < δ →
    ∀ {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} (N : Setup K P), ∀ᵐ ω ∂P, ∀ ε : ℝ, 0 < ε → ∃ ρ : ℝ, 0 < ρ ∧
      ∀ s ∈ parI χ S q, ∀ x ∈ Reg φ (N.h ω) q δ H k₀ (Metric.closedBall 0 r), ∃ y : Space d, ρ ≤ ‖y - x‖ ∧ D s (N.h ω) (x, y) ≤ ENNReal.ofReal ε

/-- **`StS7`, from local to whole space (8.4)**, deterministic: on the simultaneous event, for every ball `B̄(0,ρ₀)` and `ε > 0`, for all large `j` and all `s ∈ S`: `E_s ≤ M^{(j)}_s ≤ (1+ε) E_s` on the ball. (`1 + ε` is `1 + C_*/N` in the proof.) -/
def StS7 : Prop := ∀ (S I : Set ℝ) (E : ℝ → LSCMetric (Space d)) (p : ℝ) (w : ℕ → Space d → ℝ) (C : ℝ), SimEvent S I E p w C → ∀ ε ρ₀ : ℝ, 0 < ε → ∃ J : ℕ, ∀ j : ℕ, J ≤ j →
  ∀ s ∈ S, ∀ x ∈ Metric.closedBall (0 : Space d) ρ₀, ∀ y ∈ Metric.closedBall (0 : Space d) ρ₀,
    E s (x, y) ≤ wdist (E s).toExtMetric (w j) (Uj d j) x y ∧ wdist (E s).toExtMetric (w j) (Uj d j) x y ≤ ENNReal.ofReal (1 + ε) * E s (x, y)

/-- **`StS8`, the limits are length metrics**, deterministic. On the simultaneous event, with `S` dense in `I`: there is a family `Ê_t`, `t ∈ I`, of separating lsc length metrics with `Ê_s = E_s` for `s ∈ S` and `E_{s_n} → Ê_t` in the lsc topology for every sequence `s_n ∈ S`, `s_n → t`.
(Continuity of `t ↦ Ê_t` on `I` follows: `SkelS.lscContOn_of_ext`.) -/
def StS8 : Prop := ∀ (S I : Set ℝ) (E : ℝ → LSCMetric (Space d)) (p : ℝ) (w : ℕ → Space d → ℝ) (C : ℝ), SimEvent S I E p w C → S ⊆ I → I ⊆ closure S →
  ∃ Eh : ℝ → LSCMetric (Space d), (∀ s ∈ S, Eh s = E s) ∧ (∀ t ∈ I, ∀ sn : ℕ → ℝ, (∀ n, sn n ∈ S) → Tendsto sn atTop (𝓝 t) → LscConverges (fun n => E (sn n)) (Eh t)) ∧ ∀ t ∈ I, (Eh t).toExtMetric.IsLength

/-- **`StS9b`, the Borel version** (no probability). `S` countable and dense in `J`, `D_s` Borel in the field for `s ∈ S`. There is one jointly Borel map `D̂` which at every `(g,t)`, `t ∈ J`, for which `D_{s_n}(g)` has one and the same limit metric along all `s_n ∈ S`, `s_n → t`, is this limit.
(Elsewhere the Euclidean metric.) -/
def StS9b : Prop := ∀ (S J : Set ℝ) (D : ℝ → Distr d → LSCMetric (Space d)), S.Countable → S ⊆ J → J ⊆ closure S → (∀ s ∈ S, Measurable[AllChargeCovariance.cylinder ⊤] (D s)) →
  ∃ Dhat : Distr d → ℝ → LSCMetric (Space d), (Measurable[(AllChargeCovariance.cylinder ⊤).prod inferInstance] fun p : Distr d × J => Dhat p.1 p.2) ∧
    ∀ (g : Distr d), ∀ t ∈ J, ∀ L : LSCMetric (Space d), (∀ sn : ℕ → ℝ, (∀ n, sn n ∈ S) → Tendsto sn atTop (𝓝 t) → LscConverges (fun n => D (sn n) g) L) → Dhat g t = L

/-- **`StS9`, continuous modification on `I`** (Proposition 8.2). Derived in `SkelSJoin2.lean` from `StS4a`, `StS5`, `StS6b`, `StS8`, `StS9b`. -/
def StS9 : Prop := ∀ (K : NoiseKernel d) (χ : ℝ → ℝ) (D : ℝ → Distr d → LSCMetric (Space d)), IsFam K χ D → ∀ a b : ℝ, 0 < a → a < b → Incr K χ D (Icc a b) →
  ∃ Dhat : Distr d → ℝ → LSCMetric (Space d), IsModOn (Icc a b) D Dhat

/-- **`StS10d`, exact end points**, deterministic. Data: the simultaneous event; the limits `Ê` of `StS8`; a set `Rg ⊆ B̄(0,ρ₀)` of end points; a set `T ⊆ S` of parameters over which, for every `j` with `Rg` in the plateau, `M^{(j)}_s` is bounded and uniformly continuous on `Rg × Rg` (`StS4b`), and over which exits
from the points of `Rg` are cheap (`StS6c`). If `t ∈ I` and all `s ∈ S` near `t` are in `T`, then for `x, y ∈ Rg` the value `Ê_t(x,y)` is finite and `s ↦ Ê_s(x,y)`, `s ∈ I`, is continuous at `t`. -/
def StS10d : Prop := ∀ (S I : Set ℝ) (E Eh : ℝ → LSCMetric (Space d)) (p : ℝ) (w : ℕ → Space d → ℝ) (C : ℝ), SimEvent S I E p w C → S ⊆ I → I ⊆ closure S →
  (∀ t ∈ I, ∀ sn : ℕ → ℝ, (∀ n, sn n ∈ S) → Tendsto sn atTop (𝓝 t) → LscConverges (fun n => E (sn n)) (Eh t)) →
  ∀ (Rg : Set (Space d)) (ρ₀ : ℝ) (T : Set ℝ), Rg ⊆ Metric.closedBall 0 ρ₀ → T ⊆ S →
    (∀ j : ℕ, ρ₀ ≤ 2 * (j + 1) → (∃ B : ℝ, ∀ s ∈ T, ∀ x ∈ Rg, ∀ y ∈ Rg, wdist (E s).toExtMetric (w j) (Uj d j) x y ≤ ENNReal.ofReal B) ∧
      ∀ ε : ℝ, 0 < ε → ∃ ρ : ℝ, 0 < ρ ∧ ∀ s ∈ T, ∀ s' ∈ T, |s - s'| ≤ ρ → ∀ x ∈ Rg, ∀ y ∈ Rg, wdist (E s).toExtMetric (w j) (Uj d j) x y ≤ wdist (E s').toExtMetric (w j) (Uj d j) x y + ENNReal.ofReal ε) →
    (∀ ε : ℝ, 0 < ε → ∃ ρ : ℝ, 0 < ρ ∧ ∀ s ∈ T, ∀ x ∈ Rg, ∃ y : Space d, ρ ≤ ‖y - x‖ ∧ E s (x, y) ≤ ENNReal.ofReal ε) →
    ∀ t ∈ I, (∃ η : ℝ, 0 < η ∧ ∀ s ∈ S, |s - t| < η → s ∈ T) → ∀ x ∈ Rg, ∀ y ∈ Rg, Eh t (x, y) < ∞ ∧ ContinuousWithinAt (fun s => Eh s (x, y)) I t

/-- **`StS10`, Corollary 8.3 on `I`**, for every continuous modification on `I` (any two agree). At an end point of `I` the continuity is one-sided. Derived in `SkelSJoin3.lean` from `StS4a`, `StS4b`, `StS5`, `StS6b`, `StS6c`, `StS8`, `StS10d` and continuity of `q`. -/
def StS10 : Prop := ∀ (K : NoiseKernel d) (χ : ℝ → ℝ) (D : ℝ → Distr d → LSCMetric (Space d)), IsFam K χ D → ∀ a b : ℝ, 0 < a → a < b → Incr K χ D (Icc a b) →
  ∀ Dhat : Distr d → ℝ → LSCMetric (Space d), IsModOn (Icc a b) D Dhat → ∀ φ : PinDensity (Space d), tsupport φ.toFun ⊆ Metric.closedBall 0 1 →
    ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (h : Ω → Distr d), IsSpherePinnedField h P →
      ∀ᵐ ω ∂P, ∀ t ∈ Icc a b, ∀ x y : Space d, max (upperThickness φ (h ω) x) (upperThickness φ (h ω) y) < ((chg χ t : ℝ) : EReal) →
        Dhat (h ω) t (x, y) < ∞ ∧ ContinuousWithinAt (fun s => Dhat (h ω) s (x, y)) (Icc a b) t

/-!
### How the steps follow from each other, with the constants

`I = [a,b]`, `U = B(c,R)`, `M_s = Mloc D w U g s`, `S' = S ∪ (I ∩ ℚ)` (all statements are monotone in `S`).

**`StS4a` from `StS1`, `S3`, `StA6`, `StB2`(b).** `p₀ = max(p₀(S1), b₁+1, 0)`, `b₁` the exponent of `StB2`(b) on `I`. Lsc of `M_s`, `s ∈ S`: `StA6`(b) with `m = θe^{-Cn}`, `n` random (`StB2`(b) for `T = {s}`; Borel–Cantelli). For each `f` of a countable set of test functions which determines closed sets in `U² × [0,1]`: `ρ(s,t) = |Y_s - Y_t|` is a pseudometric on `S'` with `Tail`,
so by `S3.chaining` `s ↦ Y_s^f` is uniformly continuous on `S'`. The closed subsets of `U² × [0,1]` are a compact metrizable space; so the epigraphs converge along every `s_n → t`. The limit is closed under increasing `a`, contains `{a = 1}`: it is the epigraph of `φ(F_t)`, `F_t` lsc. (L), (R) at the points of `U` are this convergence.

**`StS5` from `StS4a`, `StA3`.** Use `S'`, `F` from `StS4a`. `𝒵 = {t ∈ I : min F_t = 0 on {x, y ∈ K, |x-y| ≥ a'}}` is closed (joint lsc). A bounded continuous shift `f` changes `M_s` by a factor in `[e^{-b sup|f|}, e^{b sup|f|}]`, so `𝒵` does not change; `{𝒵 ∩ J ≠ ∅}`, `J` rational, has probability `0` or `1` by the strictly invariant Borel set
`A' = {g : g + f_v ∈ A for all rational v}`. If `𝒵 ≠ ∅` with positive probability, nested intervals of probability `1` give a deterministic `t₀ ∈ 𝒵`; but at `t₀`, with `S' ∪ {t₀}` in `StS4a`, `F_{t₀} = M_{t₀} ≥ D_{t₀}` is lsc and positive
on the compact set. So `𝒵 = ∅`; lsc in `(t,x,y)` on a compact set gives `m > 0` for all `t ∈ I`, so for `s ∈ S`. `F_s = M_s` for `s ∈ S`: `SkelS.Test.epiExt_self`.

**`StS6a` from `StS4b`, `StS5`, `StCH`, `StA2`(c).** (low): template with plateau `⊇ Q(2)`: a path in the shell between the boundaries of `Q(1)`, `Q(2)` moves by `≥ 1` and has `D_s^h`-length `≥ M_s(x,y) ≥ m`; `D_s^X ≥ e^{-b sup_{Q(2)}|G|} D_s^h`; take `θ ≤ 1` below the `p₀`-quantile of `m e^{-b sup|G|}`. (up): sample points `v` of the chaos at `β` in the balls of the edge have
`H_k(v)/(k log 2) → -β` (`StCH`), so by `StA2`(c) they are regular for `h` with the data `(q,δ,0,k₀)`, `q = c - β`, `δ = c/2`, `k₀` random; `q ≤ q(t)` for all `t ∈ I`, so `parI χ S q = S`. `StS4b` with a template in the ball of radius `L₀` with the segment in its plateau bounds the cost for `h`, and `e^{b sup|G|}` gives `X`. `R` is a quantile. For the edge to the next level: `μ^{(1)}` is equivalent to `μ`.

**`StS6b` from `StS6a`, `StB7`(b), `StB9`, `StB10`.** `β`, `κ` from `StB7`(b); `StS6a` with `p₀ = p₁ = pm` of `StB9`; `StB9` with `T = T' = S`, round, `11/2, 6, 7, 15/2`, `ζ = 1`, failure `p'` = the `p` of `StB10` for `κ = 1/2`, `α = 1/200`, `α' = 12`, `C₁ = 1`. On `G`: arms cost `≥ b₀s`, joins `≤ R(ℓ+ℓ'+Bs) ≤ C(ℓ+ℓ')`, `C = max(1, R(1 + B/(2b₀)))`. `StB10`(ii) for the ball of radius `j` and all `n ≥ n₀`, Borel–Cantelli:
for all large `n` every `x` has good indices in `[n,2n]`, `|z - x| ≤ r/1000`. Large scales: `Sep.frequently_good`. `C` depends on `S` (through `θ`, `R`); nobody needs more.

**`StS6c` from `StS6a`, `StB5`, `StA2`(c).** `StB5` with `T = S`, `ε = tδ log 2/4` at worst (`t ≥ a`), all `k ≥ K₀(ω)`: links at `x` cost `≤ R e^{εk}u_k(s,x)`, and for `x` regular with `(q,δ,H,k₀)`, `q ≤ q(s)`: `u_k(s,x) ≤ C(ω) e^{sH} 2^{-sδk + o(k)}`. So `D_s(x, v_K(x)) ≤ C 2^{-aδK/2}` for all `s ∈ S` with `q ≤ q(s)`; then `≤ CΠ(K)` more links of level `K` lead to a point at distance `≥ ρ = 2^{-K}`.

**`StS7` from `SimEvent` and `StA7`** (deterministic). `N ≥ C/ε`; by `large` radii `r_1 < … < r_N` with disjoint buffers outside `B̄(0,ρ₀)`; `J`: `8r_N ≤ 2(J+1)`. `E_s ≤ M_s` since `w ≥ 1` (`A6.le_wdist`). If `E_s(x,y) < ∞`: a path of length `≤ (1+ε')E_s(x,y)` which leaves `B(0,7r_N)` has in each band a first outward and a last inward arm; in one band these cost `≤ len/N` together;
join them: a path in the plateau, `w = 1`, of length `≤ (1+C/N) len`. No constant depends on `s`.

**`StS8` from `SimEvent`, `StS7`, `StA7`** (deterministic). On `B(0,ρ₀)²` two limits of `E_{s_n}`, `s_n → t`, are both between `F_{j,t}/(1+ε)` and `F_{j,t}` for `j ≥ J(ε)`: equal. Separating: `sep` and `StS7`. Triangle inequality at `y ≠ x, z`: `N` disjoint `small` bands about `y`, joining costs `≤ C(ℓ+ℓ')/N`. Length: near geodesics of `E_{s_n}` with the arclength as time, in a bounded set by `large`, equicontinuous by `sep` and `StS7`;
the limit path `P` has `Ê_t(P(u),P(v)) ≤ |u-v|` by lsc. `Ê_s = E_s`, `s ∈ S`: constant sequence.

**`StS9b`.** `s_n(t)` = a Borel choice of a point of `S` with `|s_n(t)-t| ≤ 1/n` (countable `S`: the first one in a list). `(g,t) ↦ D_{s_n(t)}(g)` is Borel. `LSCMetric` is separable metrizable and standard Borel (`AllChargeCovariance.Pul.std_lscMetric`); the set where the sequence converges in it is Borel; there `D̂` = the limit, elsewhere the Euclidean metric.

**`StS10d` from `SimEvent`, `StS7`, `StS8`.** Finite: lsc and the bound. `s_n → t` in `S`: `E_{s_n}(x,y)` against `Ê_t(x,y)`. Lower bound: (L). Upper bound: `M^{(j)}_{s_n}(x,y)` converges (uniform continuity) to some `ℓ_j`; recovery points `x_n → x`, `y_n → y` with `E_{s_n}(x_n,y_n) → Ê_t(x,y)`; if `x_n ≠ x`: `N` small bands about `x`; the path from `x_n` and an exit from `x` of cost `≤ 1/N` (`StS6c`, uniform in `s ∈ T`)
cross them (`ρ` of `StS6c` is chosen first, then the bands inside `B(x,ρ)`, then `n`); joined at cost `≤ C(ℓ+1/N)/N`. So `limsup E_{s_n}(x,y) ≤ Ê_t(x,y)`. For `x = y` trivial. For `s ∈ I` near `t`: `Ê_s(x,y) = lim E_{s'}(x,y)`, `s' → s`, `s' ∈ S`, uniform continuity on `T`.
-/

end ChargeContinuity.Skel
