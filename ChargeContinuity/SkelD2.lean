import ChargeContinuity.SkelDDef

/-!
# The statements `StD6` to `StD9`: exact statements (Lemma 4.4, Section 4.3 of the paper)

`StD7` is cut into: `StD7` ((a), (b): the optimizer, its bounds, the second moment), `StD7w` (a weight and a pin as in (4.8) exist), `StD7c` ((c): the units `E log Z_t = 0`). `StD7`(d) and `StD7`(e) are proved from these in `SkelDSeam.lean` (`stD7d`, `stD7e`).
Order of the constants: see `SkelD.lean`. The exponent `b₁` is chosen before the family, so that `P > b₁ + 1` can be fixed before the units are changed.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory TopologicalSpace Set Filter Topology
open PositiveQMetric StrongConfluence
open NonposCharge (Setup intDist intSetDist)
open HigherDimLQGMetric (ann)
open scoped Distributions ENNReal NNReal

namespace ChargeContinuity.Skel
open A1 (InT)

variable {d : ℕ}

/-! ### `StD6` -/

/-- `r_i = A^{-i}`. The full name is `Lvl.rad`, because `SkelRDef` has the same word `rad`; the two are equal by `rfl`. -/
def Lvl.rad (A : ℝ) (i : ℕ) : ℝ := A ^ (-(i : ℤ))
-- the short name in Section 5 (`SkelPJoin2`)
namespace PJoin
export Lvl (rad)
end PJoin
open Lvl (rad)
/-- **`z_i(x)`** for the finest level `2n` -/
def ctr (w A : ℝ) (n i : ℕ) (x : Space d) : Space d := Sep.site w A ((2 * n : ℕ) : ℤ) (i : ℤ) x

/-- **The paths of Lemma 4.4** at the index `i`, for the center sequence of `x`: `γ` is continuous, `ℓ` its (normalized) length. On the levels `j ∈ (i-⌊n/3⌋, i]`: the ends of `γ` are outside `B(z_j,8r_j)`; on arcs in the band `6r_j ≤ |z-z_j| ≤ 7r_j` the length `ℓ` is at least the
`D`-length; between two contacts with this band it is at most `K₁` times the cost in the buffer `5.5r_j < |z-z_j| < 8r_j`; and `T_{i-⌊n/3⌋} ≤ e^{C₄n}`. Nothing is asked about `γ`, `ℓ` or the metric inside `B(z_i,5.5r_i)`.
For a weight `ω` with `ω/ω(x) ∈ [1/2,2]` on these buffers, and a path whose `ω`-length between contacts is at most twice the `ω`-cost: `ℓ = 2ω(x)⁻¹ ∫ω ds`, `K₁ = 8`; the conclusion is `T^ω_i ≤ ½M ω(x) s_i`. -/
structure IsSpanRun (M : ExtMetric (Space d)) (w A C₄ K₁ : ℝ) (n i : ℕ) (x : Space d) (γ : ℝ → Space d) (ℓ : ℝ → ℝ) (s₀ s₁ : ℝ) : Prop where
  le : s₀ ≤ s₁
  cont : ContinuousOn γ (Icc s₀ s₁)
  mono : MonotoneOn ℓ (Icc s₀ s₁)
  ends : ∀ j ∈ Finset.Ioc (i - n / 3) i, 8 * rad A j ≤ ‖γ s₀ - ctr w A n j x‖ ∧ 8 * rad A j ≤ ‖γ s₁ - ctr w A n j x‖
  run : ∀ j ∈ Finset.Ioc (i - n / 3) i, IsRun M (cband .round (ctr w A n j x) (rad A j) 6 7) (oband .round (ctr w A n j x) (rad A j) (11 / 2) 8) K₁ γ ℓ s₀ s₁
  start : rspan γ ℓ s₀ s₁ (Metric.closedBall (ctr w A n (i - n / 3) x) (5 * rad A (i - n / 3))) ≤ Real.exp (C₄ * n)

/-- **`StD6`, Lemma 4.4, spans in local units.** The window of a level is `r_i/200 < |z - z_i| < 12r_i`. `w₀`, `A₀` depend on `d` only. `ps`, `Ms`, `C₅` do not depend on the tests, on the list of crossings, on the region or on the pin; `bs` depends on the list.
The tests `Tst z i` are events of `h` in the window modulo constants, each of probability `≥ 1 - ps`. On one event, for every `x` of the region, one set `I` of at least `n/2` good indices serves all paths and all lengths. -/
def StD6 (d : ℕ) [NeZero d] : Prop := ∀ K : NoiseKernel d, ∃ p₀ p₁ w₀ A₀ : ℝ, 0 < p₀ ∧ 0 < p₁ ∧ 0 < w₀ ∧ d * w₀ ≤ 1 / 1000 ∧ 2 ≤ A₀ ∧
  ∀ w A : ℝ, 0 < w → w ≤ w₀ → A₀ ≤ A →
  ∀ (χ : ℝ → ℝ) (D : ℝ → Distr d → LSCMetric (Space d)) (a b β θ R : ℝ), IsWork K χ D a b β θ R p₀ p₁ →
  ∀ C₄ K₁ : ℝ, 0 ≤ C₄ → 1 ≤ K₁ → ∃ ps Ms C₅ : ℝ, 0 < ps ∧ 0 < Ms ∧ 0 < C₅ ∧
  ∀ lst : Finset (ℝ × ℝ), (∀ e ∈ lst, 1 / 200 < e.1 ∧ e.1 < e.2 ∧ e.2 < 12) → ∃ bs c : ℝ, 0 < bs ∧ 0 < c ∧
  ∀ (ν : Nm d) (ρ : ℝ), 0 < ρ → ∃ C : ℝ, 0 < C ∧
  ∀ {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} (S : Setup K P), ∀ t ∈ Icc a b, ∀ (n : ℕ) (Tst : Space d → ℕ → Set Ω),
    (∀ z, ∀ i ∈ Finset.Icc 1 (2 * n), Sep.Loc P (restrictionSigma S.h (ann z (1 / 200 * rad A i) (12 * rad A i))) (Tst z i)) → (∀ z, ∀ i ∈ Finset.Icc 1 (2 * n), P (Tst z i)ᶜ ≤ ENNReal.ofReal ps) →
    Off P (C * Real.exp (-(c * n))) fun ω => ∀ x ∈ Metric.closedBall (0 : Space d) ρ, ∃ I : Finset ℕ, I ⊆ Finset.Icc n (2 * n) ∧ (n : ℝ) / 2 ≤ I.card ∧ ∀ i ∈ I,
      (1 ≤ n → ω ∈ Tst (ctr w A n i x) i) ∧
      Real.exp (-(C₅ * n)) ≤ unitS (pinA d) χ t (nf S ν ω) (ctr w A n i x) (rad A i) ∧ unitS (pinA d) χ t (nf S ν ω) (ctr w A n i x) (rad A i) ≤ Real.exp (C₅ * n) ∧
      (∀ e ∈ lst, ENNReal.ofReal (bs * unitS (pinA d) χ t (nf S ν ω) (ctr w A n i x) (rad A i)) ≤ armCost .round (D t (nf S ν ω)).toExtMetric (ctr w A n i x) (rad A i) e.1 e.2) ∧
      ∀ (γ : ℝ → Space d) (ℓ : ℝ → ℝ) (s₀ s₁ : ℝ), IsSpanRun (D t (nf S ν ω)).toExtMetric w A C₄ K₁ n i x γ ℓ s₀ s₁ →
        rspan γ ℓ s₀ s₁ (Metric.closedBall (ctr w A n i x) (5 * rad A i)) ≤ Ms * unitS (pinA d) χ t (nf S ν ω) (ctr w A n i x) (rad A i)

section
variable [NeZero d]

/-! ### `StD7` -/

/-- the quantitative part of Lemma 4.5 for one realization `M = D_t^g`, `g` pinned by `η` in the unit ball: (4.9) for `Z` and for every optimizing path -/
structure CalEv (M : ExtMetric (Space d)) (w : Space d → ℝ) (Pw E : ℝ) : Prop where
  lower : ENNReal.ofReal (Real.exp (-E)) ≤ Zt M w Pw
  upper : Zt M w Pw ≤ ENNReal.ofReal (Real.exp E)
  exists_opt : ∃ γ u v, IsOpt M w Pw γ u v
  width : ∀ γ u v, IsOpt M w Pw γ u v → Real.exp (-E) ≤ γ v 0 - γ u 0
  clear : ∀ γ u v, IsOpt M w Pw γ u v → ∀ s ∈ Icc u v, Real.exp (-E) ≤ 1 - ‖γ s‖
  between : ∀ γ u v, IsOpt M w Pw γ u v → ∀ s ∈ Icc u v, γ u 0 ≤ γ s 0 ∧ γ s 0 ≤ γ v 0

/-- **`StD7`(a),(b), Lemma 4.5 without regularity**, in any units: `e^{-CN} ≤ Z_t ≤ e^{CN}`, attained, optimizers with displacement and clearance `≥ e^{-CN}`, off probability `Ce^{-cN}`; `Z_t` is measurable (up to null sets) and `E (log Z_t)² ≤ C`. -/
def StD7 (d : ℕ) [NeZero d] : Prop := ∀ K : NoiseKernel d, ∃ p₀ p₁ : ℝ, 0 < p₀ ∧ 0 < p₁ ∧ ∀ a b Λ : ℝ, ∃ b₁ : ℝ, 0 < b₁ ∧
  ∀ (w : Space d → ℝ) (Pw p : ℝ) (η : PinDensity (Space d)), IsCal b₁ w Pw p η →
  ∀ (χ : ℝ → ℝ) (D : ℝ → Distr d → LSCMetric (Space d)) (β θ R : ℝ), IsWork K χ D a b β θ R p₀ p₁ → (∀ t ∈ Icc a b, |χ t| ≤ Λ) →
  ∃ C c : ℝ, 0 < C ∧ 0 < c ∧
  ∀ {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} (S : Setup K P), ∀ t ∈ Icc a b,
    (∀ N : ℝ, 1 ≤ N → Off P (C * Real.exp (-(c * N))) fun ω => CalEv (D t (nf S (.pin η) ω)).toExtMetric w Pw (C * N)) ∧
    AEMeasurable (fun ω => Zt (D t (nf S (.pin η) ω)).toExtMetric w Pw) P ∧
    ∫⁻ ω, ENNReal.ofReal (Real.log (Zt (D t (nf S (.pin η) ω)).toExtMetric w Pw).toReal ^ 2) ∂P ≤ ENNReal.ofReal C

/-- **the data of (4.8) exist**, for every `b₁` -/
def StD7w (d : ℕ) [NeZero d] : Prop := ∀ b₁ : ℝ, 0 < b₁ → ∃ (w : Space d → ℝ) (Pw p : ℝ) (η : PinDensity (Space d)), IsCal b₁ w Pw p η

/-- **`StD7`(c), the units (4.11).** There are factors `κ_t ∈ [1/C,C]` such that `κ_t D_t` has `E log Z_t = 0` for all `t ∈ [a,b]`; the new family satisfies the standing hypothesis with `θ/C`, `CR` and the same `p₀`, `p₁`. -/
def StD7c (d : ℕ) [NeZero d] : Prop := ∀ K : NoiseKernel d, ∃ p₀ p₁ : ℝ, 0 < p₀ ∧ 0 < p₁ ∧ ∀ a b Λ : ℝ, ∃ b₁ : ℝ, 0 < b₁ ∧
  ∀ (w : Space d → ℝ) (Pw p : ℝ) (η : PinDensity (Space d)), IsCal b₁ w Pw p η →
  ∀ (χ : ℝ → ℝ) (D : ℝ → Distr d → LSCMetric (Space d)) (β θ R p₀' p₁' : ℝ), p₀' ≤ p₀ → p₁' ≤ p₁ → IsWork K χ D a b β θ R p₀' p₁' → (∀ t ∈ Icc a b, |χ t| ≤ Λ) →
  ∃ (κ : ℝ → ℝ) (C : ℝ), 1 ≤ C ∧ (∀ t, 0 < κ t) ∧ (∀ t ∈ Icc a b, 1 / C ≤ κ t ∧ κ t ≤ C) ∧ IsWork K χ (scalF κ D) a b β (θ / C) (C * R) p₀' p₁' ∧ IsCalib K (scalF κ D) w Pw η a b

/-! ### `StD8` -/

/-- **`StD8`, the optimizer is regular.** Off probability `Ce^{-cN}` every point of every optimizing path of `Z_t` is regular at `t`, with a fixed margin `δ₁`, height `0` and depth `CN`, for the averages of the field pinned by `η`. In any units. -/
def StD8 (d : ℕ) [NeZero d] : Prop := ∀ K : NoiseKernel d, ∃ p₀ p₁ : ℝ, 0 < p₀ ∧ 0 < p₁ ∧ ∀ a b Λ : ℝ, ∃ b₁ : ℝ, 0 < b₁ ∧
  ∀ (w : Space d → ℝ) (Pw p : ℝ) (η : PinDensity (Space d)), IsCal b₁ w Pw p η →
  ∀ (χ : ℝ → ℝ) (D : ℝ → Distr d → LSCMetric (Space d)) (β θ R : ℝ), IsWork K χ D a b β θ R p₀ p₁ → (∀ t ∈ Icc a b, |χ t| ≤ Λ) →
  ∃ δ₁ : ℝ, 0 < δ₁ ∧ δ₁ ≤ 1 ∧ ∀ φ : PinDensity (Space d), ∃ C c : ℝ, 0 < C ∧ 0 < c ∧
  ∀ {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} (S : Setup K P), ∀ t ∈ Icc a b, ∀ N : ℝ, 1 ≤ N →
    Off P (C * Real.exp (-(c * N))) fun ω => ∀ γ u v, IsOpt (D t (nf S (.pin η) ω)).toExtMetric w Pw γ u v → ∀ s ∈ Icc u v, RegPt φ (nf S (.pin η) ω) (chg χ t) δ₁ 0 (C * N) (γ s)

/-! ### `StD9` -/

/-- **One trial** `(o,r)` for the rotated field `g(O·)`, at the parameter `u`, all numbers bounded by `F`: the unit of the trial, `Z`, and all optimizing paths. The trial ball is `O(B(o,r))`; a point `y` of the unit ball stands for `O(o + ry)`.
Regularity is meant at both parameters `s`, `t`, and for the averages of the working field `g` itself. -/
structure TrialEv (D : ℝ → Distr d → LSCMetric (Space d)) (χ : ℝ → ℝ) (w : Space d → ℝ) (Pw : ℝ) (η φ : PinDensity (Space d)) (g : Distr d) (O : Space d ≃ₗᵢ[ℝ] Space d) (o : Space d) (r u s t δ₁ F : ℝ) : Prop where
  unit : 1 / F ≤ unitS η χ u (rotF O g) o r ∧ unitS η χ u (rotF O g) o r ≤ F
  scalar : ENNReal.ofReal (1 / F) ≤ Zt (D u (pinF η (rotF O g) o r)).toExtMetric w Pw ∧ Zt (D u (pinF η (rotF O g) o r)).toExtMetric w Pw ≤ ENNReal.ofReal F
  exists_opt : ∃ γ p q, IsOpt (D u (pinF η (rotF O g) o r)).toExtMetric w Pw γ p q
  opt : ∀ γ p q, IsOpt (D u (pinF η (rotF O g) o r)).toExtMetric w Pw γ p q → 1 / F ≤ γ q 0 - γ p 0 ∧ ∀ z ∈ Icc p q, 1 / F ≤ 1 - ‖γ z‖ ∧
    RegPt φ g (chg χ s) δ₁ F F (O (o + r • γ z)) ∧ RegPt φ g (chg χ t) δ₁ F F (O (o + r • γ z))

/-- **`StD9`, trials.** In the units `E log Z_t = 0`. `z₀`, `r₀`: the ball in which the trial balls are placed (`e₂/3`, `1/100` in Section 6). `Φ` depends on the failure probability `p'` and on the finite set `𝒪` of rotations, not on `v`; the balls depend on `v` only, not on `s, t`, nor on the field.
Off probability `p'`, for every rotation at least one trial has `Z_s ≤ (1 + v/4) Z_t`, and all trials have all their data bounded by `Φ(1/v)`, with ratios of units in `[e^{-v/10}, e^{v/10}]`. The radii are dyadic. -/
def StD9 (d : ℕ) [NeZero d] : Prop := ∀ K : NoiseKernel d, ∃ p₀ p₁ : ℝ, 0 < p₀ ∧ 0 < p₁ ∧ ∀ a b Λ : ℝ, ∃ b₁ : ℝ, 0 < b₁ ∧
  ∀ (w : Space d → ℝ) (Pw p : ℝ) (η : PinDensity (Space d)), IsCal b₁ w Pw p η →
  ∀ (χ : ℝ → ℝ) (D : ℝ → Distr d → LSCMetric (Space d)) (β θ R : ℝ), IsWork K χ D a b β θ R p₀ p₁ → (∀ t ∈ Icc a b, |χ t| ≤ Λ) → IsCalib K D w Pw η a b →
  ∃ δ₁ : ℝ, 0 < δ₁ ∧ δ₁ ≤ 1 ∧ ∀ (ν : Nm d) (φ : PinDensity (Space d)) (z₀ : Space d) (r₀ : ℝ), 0 < r₀ →
  ∀ (𝒪 : Finset (Space d ≃ₗᵢ[ℝ] Space d)) (p' : ℝ), 0 < p' → ∃ Φ : ℝ → ℝ, InT Φ ∧
  ∀ v : ℝ, 0 < v → v < 1 / 10 → ∃ (J k : ℕ) (o : Fin J → Space d), (J : ℝ) ≤ Φ (1 / v) ∧ 1 / Φ (1 / v) ≤ msh k ∧ (∀ l, Metric.closedBall (o l) (msh k) ⊆ Metric.ball z₀ r₀) ∧
    Pairwise (fun l l' => Disjoint (Metric.closedBall (o l) (msh k)) (Metric.closedBall (o l') (msh k))) ∧
  ∀ {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} (S : Setup K P), ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, |s - t| ≤ 1 / Φ (1 / v) →
    Off P p' fun ω => ∀ O ∈ 𝒪,
      (∃ l, Zt (D s (pinF η (rotF O (nf S ν ω)) (o l) (msh k))).toExtMetric w Pw ≤ ENNReal.ofReal (1 + v / 4) * Zt (D t (pinF η (rotF O (nf S ν ω)) (o l) (msh k))).toExtMetric w Pw) ∧
      ∀ l, (∀ u ∈ ({s, t} : Set ℝ), TrialEv D χ w Pw η φ (nf S ν ω) O (o l) (msh k) u s t δ₁ (Φ (1 / v))) ∧
        |Real.log (unitS η χ s (rotF O (nf S ν ω)) (o l) (msh k) / unitS η χ t (rotF O (nf S ν ω)) (o l) (msh k))| ≤ v / 10

end

end ChargeContinuity.Skel
