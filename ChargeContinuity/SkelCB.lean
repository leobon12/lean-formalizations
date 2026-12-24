import ChargeContinuity.SkelCDef

/-!
# Section 3, `StC7` to `StC11`: exact statements

Conventions as in `SkelC.lean`. `StC8` is stated in two parts: `StC8m` (the mean of `g`), `StC8` (the graph). `StC11` is cut into `StC11t` (transfer to any two points of an edge by similarity), `StC11q` (the masses are not small), `StC11h` (halving: (up) for `R` implies (up) for `R/2` when `R` is large) and `StC11`.
`StC8` from `StC8m`, `StC11h` from `StC8`, `StC9`, `StC10`, `StC11t`, `StC11q`, and `StC11` from `StC11h` are PROVED in `SkelCJoin.lean`, `SkelCJoin2.lean`; so their theorems here only fix the names.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory TopologicalSpace Set Filter Topology
open PositiveQMetric StrongConfluence NonposCharge
open NonposCharge.Proofs.Mean (Fld lev hypInt)
open HigherDimLFPP.DGZ (cbox)
open HigherDimLFPP.Perc (Zd)
open scoped Distributions ENNReal NNReal

namespace ChargeContinuity.Skel
open Sec3
variable (d : ℕ) [NeZero d]

/-- **`StC7`, the energy is `O(S+1)`** (no metric: a statement on random subprobabilities `ν` on `V̄`). `C' = C'(K)` is the radius factor which `StC4` has to serve. If `ν(B̄(x,C'2^{-k})) ≤ C₀R/k + C₀λm2^{m-c₀k}` for all `x`, off probability `C₀e^{-c₀k}`, for all `k ≥ C₀(log R + 1)`, and `λm ≤ log R`,
then the energy of `M(v,y;q) = t∫k_{0,L,x+v}(q) ν_y(dx)`, `v` uniform in the translation ball, is `≤ C(log R + 1)`, uniformly in `L`. -/
def StC7 : Prop := ∀ K : NoiseKernel d, ∃ C' : ℝ, 0 < C' ∧ ∀ b c₀ C₀ : ℝ, 0 < b → 0 < c₀ → 0 < C₀ → ∃ C : ℝ, 0 < C ∧
  ∀ {Y : Type} [MeasurableSpace Y] (μ : Measure Y) [IsProbabilityMeasure μ] (ν : Y → Measure (Space d)), Measurable ν → (∀ y, ν y univ ≤ 1) → (∀ y, ν y (V3c d)ᶜ = 0) →
    ∀ (t lam R : ℝ) (m : ℕ), 0 < t → t ≤ b → 1 ≤ R → 2 ≤ m → 1 ≤ lam → lam * m ≤ Real.log R →
      (∀ k : ℕ, C₀ * (Real.log R + 1) ≤ k → Off μ (C₀ * Real.exp (-(c₀ * k))) fun y => ∀ x : Space d, ν y (Metric.closedBall x (C' * msh k)) ≤ ENNReal.ofReal (C₀ * R / k + C₀ * lam * m * (2 : ℝ) ^ ((m : ℝ) - c₀ * k))) →
      ∀ L : ℕ, ∫⁻ q : ℝ × Space d, hypInt ((tru d m).prod μ) (fun p => Mden K t L p.1 (ν p.2) q) ≤ ENNReal.ofReal (C * (Real.log R + 1))

/-- **`StC8`, the mean.** `D_*`, `C` fixed; `ε`; `m ≥ m₀(ε)`; `log R ≥ S₀(ε,m)`; `λ = e^{D_* m}√(log R)`. Then for some target `E g ≤ λm(ε + C/√m)`, and `λ ≥ 1`. (The term `Ce^{-m}/m` of (3.15) and the additive constant, divided by `λm`, are below `C/√m`.) -/
def StC8m : Prop := 2 ≤ d → ∀ K : NoiseKernel d, ∃ ps : ℝ, 0 < ps ∧ ∀ Y : Dat d, Y.Ok K → Y.p₀ ≤ ps → Y.p₁ ≤ ps → ∃ Ds C : ℝ, 0 < Ds ∧ 0 < C ∧
  ∀ ε : ℝ, 0 < ε → ∃ m₀ : ℕ, 2 ≤ m₀ ∧ ∀ m : ℕ, m₀ ≤ m → ∃ S₀ : ℝ, 1 ≤ S₀ ∧ ∀ t ∈ Icc Y.a Y.b, ∀ R : ℝ, 1 ≤ R → Up K Y.χ Y.D Y.β {t} R Y.p₁ → S₀ ≤ Real.log R → ∃ T : Tgt d, T.Ok ∧
    ∀ {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} (S : Setup K P), ∫ ω, (Y.par t (Real.exp (Ds * m) * √(Real.log R)) m T).g (stX S ω) ∂P ≤ Real.exp (Ds * m) * √(Real.log R) * m * (ε + C / √m)

/-- **`StC8`, the graph.** For `0 < τ₀ < 1/8`, off probability `(ε + C/√m)/τ₀`: a competitor `G` with `𝓜(G) ≤ 2e^{τ₀λm}` and points `x_i ∈ G ∩ W_i` with `B_i(x_i) ≤ 3τ₀m`. -/
def StC8 : Prop := 2 ≤ d → ∀ K : NoiseKernel d, ∃ ps : ℝ, 0 < ps ∧ ∀ Y : Dat d, Y.Ok K → Y.p₀ ≤ ps → Y.p₁ ≤ ps → ∃ Ds C : ℝ, 0 < Ds ∧ 0 < C ∧
  ∀ ε τ₀ : ℝ, 0 < ε → 0 < τ₀ → τ₀ < 1 / 8 → ∃ m₀ : ℕ, 2 ≤ m₀ ∧ ∀ m : ℕ, m₀ ≤ m → ∃ S₀ : ℝ, 1 ≤ S₀ ∧ ∀ t ∈ Icc Y.a Y.b, ∀ R : ℝ, 1 ≤ R → Up K Y.χ Y.D Y.β {t} R Y.p₁ → S₀ ≤ Real.log R → ∃ T : Tgt d, T.Ok ∧
    ∀ {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} (S : Setup K P), Off P ((ε + C / √m) / τ₀) fun ω =>
      ∃ G : Gr d, IsGr (Y.D t (S.Hfine ω)).toExtMetric (V3 d) G ∧ G.mass (Y.D t (S.Hfine ω)).toExtMetric Y.w univ ≤ ENNReal.ofReal (2 * Real.exp (τ₀ * (Real.exp (Ds * m) * √(Real.log R) * m))) ∧
        ∃ x : Fin 2 → Space d, ∀ i, x i ∈ G.im ∩ T.W m i ∧ lexc (chg Y.χ t - Y.δ₀) m (T.z i) (lev S ω) (x i) ≤ ENNReal.ofReal (3 * τ₀ * m)

/-- **`StC9`, from the graph to two roots**, (3.16). `τ_*`, `c`, `C` fixed. Off probability `Ce^{-cm}`, for EVERY competitor `G` with points `x_i ∈ G ∩ W_i`, `B_i(x_i) ≤ 3τ₀m`, and every `0 < a' ≤ 1/16`: the `W_β`-weighted punctured distance of the two centres in `V̄` is `≤ 𝓜(G) + CRe^{-cm}`.
`a' ≤ 1/16` is needed (`punD_eq_top`); the centres have distance `≥ 1/4`. -/
def StC9 : Prop := 2 ≤ d → ∀ K : NoiseKernel d, ∃ ps : ℝ, 0 < ps ∧ ∀ Y : Dat d, Y.Ok K → Y.p₀ ≤ ps → Y.p₁ ≤ ps → ∃ τs c C : ℝ, 0 < τs ∧ 0 < c ∧ 0 < C ∧
  ∀ t ∈ Icc Y.a Y.b, ∀ R : ℝ, 1 ≤ R → Up K Y.χ Y.D Y.β {t} R Y.p₁ → ∀ m : ℕ, 2 ≤ m → ∀ τ₀ : ℝ, 0 < τ₀ → τ₀ ≤ τs → ∀ T : Tgt d, T.Ok →
    ∀ {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} (S : Setup K P), Off P (C * Real.exp (-(c * m))) fun ω =>
      ∀ G : Gr d, IsGr (Y.D t (S.Hfine ω)).toExtMetric (V3 d) G → ∀ x : Fin 2 → Space d, (∀ i, x i ∈ G.im ∩ T.W m i ∧ lexc (chg Y.χ t - Y.δ₀) m (T.z i) (lev S ω) (x i) ≤ ENNReal.ofReal (3 * τ₀ * m)) →
        ∀ a' ∈ Ioc (0 : ℝ) (1 / 16), punD (Y.D t (S.Hfine ω)).toExtMetric (Wb K t Y.β 0 (T.z 0) (T.z 1)) (V3c d) (T.z 0) (T.z 1) a' ≤
          G.mass (Y.D t (S.Hfine ω)).toExtMetric Y.w univ + ENNReal.ofReal (C * R * Real.exp (-(c * m)))

/-- **`StC10`, tilting at finite depth**, for the unit edges from the site `0`. `C = C(β,K)`. If for all small `a'` (`a₀ > 0` is arbitrary: only `a' ↓ 0` matters) and all `z`, `z'` in the two balls the weighted punctured distance is `≤ c` off probability `p`, then the unnormalized product of the two chaos measures of the pairs with
`D_t^X(z,z';F) > c` has mean `≤ Cp`. The insertion at `z'` has the starting depth `k'` of its chaos. -/
def StC10 : Prop := 2 ≤ d → ∀ (K : NoiseKernel d) (β : ℝ), 0 ≤ β → β < √(2 * d) → ∃ C : ℝ, 0 < C ∧ ∀ (t χ : ℝ) (D : Distr d → LSCMetric (Space d)), 0 < t → IsMetricAssignment K t χ D →
  ∀ {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} (S : Setup K P) (k' : ℕ) (i' : Zd d), IsEdge 0 0 k' i' → ∀ c p a₀ : ℝ, 0 ≤ c → 0 ≤ p → 0 < a₀ →
    (∀ z ∈ sball 0 (0 : Zd d), ∀ z' ∈ sball k' i', ∀ a' ∈ Ioc 0 a₀, Off P p fun ω => punD (D (S.Hfine ω)).toExtMetric (Wb K t β k' z z') (Metric.closedBall (sctr 0 (0 : Zd d)) (L0 d)) z z' a' ≤ ENNReal.ofReal c) →
    ∫⁻ ω, (((chaosK S β 0 ω).restrict (sball 0 0)).prod ((chaosK S β k' ω).restrict (sball k' i')))
      {p | ENNReal.ofReal c < intDist (D (S.Hfine ω)).toExtMetric (Metric.closedBall (sctr 0 (0 : Zd d)) (L0 d)) p.1 p.2} ∂P ≤ ENNReal.ofReal (C * p)

/-- **`StC11`, transfer to the edges.** For `p > 0` there are `M ≥ 1`, `a₀ > 0` such that for `t ∈ I`: if for two centres as in `StC8` the punctured distance in `V̄` is `≤ c` off probability `q`, for every noise, then for all `z`, `z'` in the balls of any unit edge the punctured distance in the ball of the edge, with
the insertion of the right depth at `z'`, is `≤ Mc` off probability `q + p`. -/
def StC11t : Prop := 2 ≤ d → ∀ K : NoiseKernel d, ∃ ps : ℝ, 0 < ps ∧ ∀ Y : Dat d, Y.Ok K → Y.p₀ ≤ ps → Y.p₁ ≤ ps → ∀ p : ℝ, 0 < p → ∃ M a₀ : ℝ, 1 ≤ M ∧ 0 < a₀ ∧
  ∀ t ∈ Icc Y.a Y.b, ∀ (T : Tgt d), T.Ok → ∀ c q : ℝ, 0 ≤ c → 0 ≤ q →
    (∀ {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} (S : Setup K P), Off P q fun ω => ∀ a' ∈ Ioc (0 : ℝ) (1 / 16),
      punD (Y.D t (S.Hfine ω)).toExtMetric (Wb K t Y.β 0 (T.z 0) (T.z 1)) (V3c d) (T.z 0) (T.z 1) a' ≤ ENNReal.ofReal c) →
    ∀ {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} (S : Setup K P) (k' : ℕ) (i' : Zd d), IsEdge 0 0 k' i' → ∀ z ∈ sball 0 (0 : Zd d), ∀ z' ∈ sball k' i', ∀ a' ∈ Ioc 0 a₀,
      Off P (q + p) fun ω => punD (Y.D t (S.Hfine ω)).toExtMetric (Wb K t Y.β k' z z') (Metric.closedBall (sctr 0 (0 : Zd d)) (L0 d)) z z' a' ≤ ENNReal.ofReal (M * c)

/-- **`StC11`, the masses are not small.** For `p > 0` there is `a' > 0` such that the chaos of every noise gives mass `> a'` to the two balls of each unit edge, off probability `p`. (`StCH`, and the law of the chaos is the same for every noise.) -/
def StC11q : Prop := 2 ≤ d → ∀ (K : NoiseKernel d) (β : ℝ), 0 ≤ β → β < √(2 * d) → ∀ p : ℝ, 0 < p → ∃ a' : ℝ, 0 < a' ∧
  ∀ {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} (S : Setup K P) (k' : ℕ) (i' : Zd d), IsEdge 0 0 k' i' →
    Off P p fun ω => ENNReal.ofReal a' < chaosK S β 0 ω (sball 0 (0 : Zd d)) ∧ ENNReal.ofReal a' < chaosK S β k' ω (sball k' i')

/-- **`StC11`, halving.** There is `S₀` such that for all `t ∈ I` and `R` with `log R ≥ S₀`: (up) for `R` implies (up) for `R/2`. No sequence `t_n` is needed. -/
def StC11h : Prop := 2 ≤ d → ∀ K : NoiseKernel d, ∃ ps : ℝ, 0 < ps ∧ ∀ Y : Dat d, Y.Ok K → Y.p₀ ≤ ps → Y.p₁ ≤ ps → ∃ S₀ : ℝ,
  ∀ t ∈ Icc Y.a Y.b, ∀ R : ℝ, 1 ≤ R → Up K Y.χ Y.D Y.β {t} R Y.p₁ → S₀ ≤ Real.log R → Up K Y.χ Y.D Y.β {t} (R / 2) Y.p₁

/-- **`StC11`, Proposition 3.1**: `sup_{t ∈ I} R_t(β) < ∞`, for every `β ∈ (0,√(2d))` with `inf_I (q + β) > 0`. Stated without `Dat`: this is the form for the users. -/
def StC11 : Prop := 2 ≤ d → ∀ K : NoiseKernel d, ∃ ps : ℝ, 0 < ps ∧ ∀ (χ : ℝ → ℝ) (D : ℝ → Distr d → LSCMetric (Space d)) (a b β p₀ p₁ : ℝ), 0 < a → a ≤ b → 0 < p₀ → p₀ ≤ ps → 0 < p₁ → p₁ ≤ ps →
  IsFam K χ D → IsUnit2 K D (Icc a b) p₀ → 0 < β → β < √(2 * d) → (∃ κ : ℝ, 0 < κ ∧ ∀ t ∈ Icc a b, κ ≤ chg χ t + β) → ∃ Rb : ℝ, 1 ≤ Rb ∧ ∀ t ∈ Icc a b, Up K χ D β {t} Rb p₁

end ChargeContinuity.Skel
