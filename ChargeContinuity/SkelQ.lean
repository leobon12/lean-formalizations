import ChargeContinuity.SkelQDef
import ChargeContinuity.SkelDDef

/-!
# The statements `StQ1` to `StQ10` (Section 6: a change of field with two entrances): exact statements

`StQx` is the statement of step Qx; the proof is in the file `Qx.lean`. `Q2b` is cut into `StQ2a` (frames, geometry) and `StQ2b` (trials), `Q5b` into `StQ5a` (cost of a displacement), `StQ5b` (the entrances), `StQ5c` (the opening radius `ι`), `StQ6` into `StQ6a` (cutoffs) and `StQ6`.
`StQ10u` is Proposition 6.1 on the unit scale, a statement "off probability `p'`"; `StQ10` is the form for Section 7: at every `(z,r)`, for every whole-space field, with a LOCAL event. The derivations: `StQ10u` from `StQ1` to `StQ9` in `SkelQNum`, `SkelQJoin`, `SkelQMain` (`q10u_of`), `StQ10` from `StQ10u` and the measurability `StQ10a` in `SkelQSim`, `SkelQTrans` (`q10_of`). `StQ6a`, `StQ6` are proved in `SkelQ6Seam` (`stQ6a`, `stQ6`).

**Order of the constants.** `K → p₀, p₁ → χ, [a,b] → b₀ → D, β, θ, R → w_B, P, p, η, φ → p' → a₀ (g₀ = a₀/8) → A₀ → a₁, Λ₀ → 𝓕 → C₁ ≤ C₀ → ρ → v → Λ, W_m (trial) → T (leads) → λ, λ', h → w₀ → B → ι → m → 𝓛 → τ_v → s, t → noise → event → everything else`.
The field is `gA S = h - m_{0,1}`, pinned by the pin `pinA d` at `(0,1)`. `M = D_t(gA)`, `N = D_s(gA)`. One event serves all contacts, frames, paths and weights.
**One function `Φ ∈ 𝒯`** for each step; it is applied to a bound `X` of all numbers chosen before (`1/v`, `Λ`, …). `τ_v` is `1/Φ(X)`.
**Remarks on the form of the statements:**
* "Path" is `IsVis`: only the internal metric in `𝓥`, time = length. So the conclusions of `StQ1`, `StQ8`, `StQ9` depend on `M`, `N` only through the internal metrics in the compact `inspC ⊂ 𝓥`, and in `𝓥`.
* `h₀ = a_* = 1/Λ` and `L_* ∈ [1/Λ,Λ]`, but the bound `W_m` of the weight on the central ball is another number: with `W_m = Λ` the trial would not exist (`W ~ Λ^p` at the distance `1/Λ` from the boundary, `p > 1`).
* The list `𝓛` depends on `v` only (not on `s`, `t`), and `1/Φ(1/v) ≤ e^{t'f} ≤ Φ(1/v)` for ALL `t' ∈ [a,b]` and all `f ∈ 𝓛`. This is weaker than `[λ'/2,2B]` and enough for Section 7, where only the class `𝒯` counts; no sublist is needed.
* Frames are orthonormal pairs `(e₁,e₂)`; the orthogonal maps are inside the proof of `StQ2b`.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory TopologicalSpace Set Filter Topology
open PositiveQMetric StrongConfluence
open NonposCharge (Setup intDist intSetDist)
open scoped Distributions ENNReal NNReal RealInnerProductSpace

namespace ChargeContinuity.Skel
open A1 (InT)

section Frame
variable {d : ℕ} [NeZero d] {K : NoiseKernel d}

/-- **the field of Section 6**: `h` pinned by the pin `pinA d` at `(0,1)` -/
def gA {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} (S : Setup K μ) (ω : Ω) : Distr d := pinF (pinA d) (S.h ω) 0 1

theorem gA_eq_nf {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} (S : Setup K μ) : gA S = nf S (.pin (pinA d)) := rfl
theorem isWorkField_gA {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} (S : Setup K μ) : IsWorkField S (gA S) := Or.inr rfl

/-- **The frame of the steps of Section 6**, as `RNode` of Section 7: `K`; `p₀`, `p₁`; the exponents and the interval; `b₀`; the family; the calibration `E log Z_t = 0` with its weight `wB`; the density `φ` of the averages. -/
def QNode (K : NoiseKernel d) (body : (ℝ → ℝ) → (ℝ → Distr d → LSCMetric (Space d)) → ℝ → ℝ → (Space d → ℝ) → PinDensity (Space d) → Prop) : Prop :=
  ∃ p₀ p₁ : ℝ, 0 < p₀ ∧ 0 < p₁ ∧ ∀ (χ : ℝ → ℝ) (a b : ℝ), ∃ b₀ : ℝ, ∀ (D : ℝ → Distr d → LSCMetric (Space d)) (β θ R : ℝ), IsWork K χ D a b β θ R p₀ p₁ →
    ∀ (wB : Space d → ℝ) (Pw pw : ℝ) (η : PinDensity (Space d)), IsCal b₀ wB Pw pw η → IsCalib K D wB Pw η a b → ∀ φ : PinDensity (Space d), tsupport φ.toFun ⊆ Metric.closedBall 0 1 → body χ D a b wB φ

end Frame

variable {d : ℕ} [NeZero d]

/-! ### `StQ1` -/

/-- **`StQ1` The two contacts.** `a₀` depends on `p'`, `a₁` and `Λ₀` on `p'` and the span bound `A₀`. Off probability `p'`: for every visiting path `P` for `D_t` of span `≤ A₀` which meets `B̄_{1/1000}`, at least the time `a₀` passes between the first and the last visit `x`, `y` to `B̄_1`; and `|x| = |y| = 1`, `|x-y| ≥ a₁`, `x`, `y` are regular at `t` and `s`
with data `≤ Λ₀`. (`g₀ = a₀/8`.) -/
def StQ1 (K : NoiseKernel d) : Prop := QNode K fun χ D a b _ φ => ∀ p' : ℝ, 0 < p' → ∃ a₀ : ℝ, 0 < a₀ ∧ a₀ ≤ 1 ∧ ∀ A₀ : ℝ, 1 ≤ A₀ → ∃ a₁ Λ₀ : ℝ, 0 < a₁ ∧ 1 ≤ Λ₀ ∧
  ∀ t ∈ Icc a b, ∀ s ∈ Icc a b, |t - s| ≤ Λ₀⁻¹ → ∀ {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} (S : Setup K μ), Off μ p' fun ω =>
    ∀ (P : ℝ → Space d) (p q : ℝ), IsVis (D t (gA S ω)).toExtMetric (fun _ => 1) 0 1 P p q → SpanLe P p q 0 1 A₀ → (∃ τ ∈ Icc p q, ‖P τ - 0‖ ≤ 1 / 1000) →
      a₀ ≤ lstV P p q (Metric.closedBall 0 1) - fstV P p q (Metric.closedBall 0 1) ∧
        IsCtc (Reg2 φ (gA S ω) χ t s Λ₀) a₁ (P (fstV P p q (Metric.closedBall 0 1))) (P (lstV P p q (Metric.closedBall 0 1)))

/-! ### `Q2b` -/

/-- **`Q2b`(a) Frames.** A finite set `𝓕` of orthonormal pairs `(e₁,e₂)`: for `|x| = |y| = 1`, `|x-y| ≥ a₁` one of them has `x = (-a,c,0) + e`, `y = (a,c,0) + e'` with `a ≥ a₁/2`, `c ≥ 0`, `|e|, |e'| ≤ a₁/500`; this is the clause `frame` of `Q3.Config`. -/
def StQ2a (d : ℕ) : Prop := ∀ a₁ : ℝ, 0 < a₁ → ∃ 𝓕 : Finset (Space d × Space d), (∀ e ∈ 𝓕, ‖e.1‖ = 1 ∧ ‖e.2‖ = 1 ∧ ⟪e.1, e.2⟫ = 0) ∧
  ∀ x y : Space d, ‖x‖ = 1 → ‖y‖ = 1 → a₁ ≤ ‖x - y‖ → ∃ e ∈ 𝓕, ∃ a c : ℝ, a₁ / 2 ≤ a ∧ 0 ≤ c ∧ ‖x - (-a • e.1 + c • e.2)‖ ≤ a₁ / 500 ∧ ‖y - (a • e.1 + c • e.2)‖ ≤ a₁ / 500

/-- **`Q2b`(b) The experiment in the interior.** For a finite set `𝓕` of frames and `p'` there are `Φ`, `Ψ ∈ 𝒯`: for `0 < v < 1/100`, `Λ = Φ(1/v)`, `|t-s| ≤ 1/Λ`, off probability `p'`, for EVERY frame of `𝓕` there is a successful trial with the data `Λ`, `W_m = Ψ(1/v)`. The points of `γ` are regular at `t` and `s` with data `≤ Λ`. -/
def StQ2b (K : NoiseKernel d) : Prop := QNode K fun χ D a b wB φ => ∀ (𝓕 : Finset (Space d × Space d)), (∀ e ∈ 𝓕, ‖e.1‖ = 1 ∧ ‖e.2‖ = 1 ∧ ⟪e.1, e.2⟫ = 0) → ∀ p' : ℝ, 0 < p' →
  ∃ Φ Ψ : ℝ → ℝ, InT Φ ∧ InT Ψ ∧ (∀ x, 1 ≤ x → 100 ≤ Φ x) ∧ ∀ v : ℝ, 0 < v → v < 1 / 100 →
    ∀ t ∈ Icc a b, ∀ s ∈ Icc a b, |t - s| ≤ (Φ v⁻¹)⁻¹ → ∀ {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} (S : Setup K μ), Off μ p' fun ω =>
      ∀ e ∈ 𝓕, ∃ (o pm pp : Space d) (r' L : ℝ) (γ : ℝ → Space d),
        Trial (D t (gA S ω)).toExtMetric (D s (gA S ω)).toExtMetric (Reg2 φ (gA S ω) χ t s (Φ v⁻¹)) wB v (Φ v⁻¹) (Ψ v⁻¹) e.1 e.2 o pm pp r' L γ

/-! ### `StQ3` -/

/-- **`StQ3` Layout of the corridors** (`Q3.layout`) -/
def StQ3 (d : ℕ) : Prop := ∀ (e₁ e₂ : Space d) (a₁ ρ s₀ : ℝ) (x y gm gp o pm pp : Space d) (r' h₀ aS : ℝ), Q3.Config e₁ e₂ a₁ ρ s₀ x y gm gp o pm pp r' h₀ aS →
  ∃ O₁ Om Op : Set (Space d), Q3.Layout e₁ ρ s₀ gm gp o pm pp r' h₀ aS O₁ Om Op (Metric.ball o (r' - aS / 5))

/-! ### `StQ4` -/

/-- **`StQ4` Entrances, exterior paths, leads.** Given `p'`, `a₁`, `Λ₀` and a cost `c₁` there are a FIXED `ρ` and `Φ ∈ 𝒯`. For `Λ ≥ 1`, `T = Φ(Λ)`, `|t-s| ≤ 1/T`, off probability `p'`, for all contacts `x`, `y` with the data of `StQ1`: a radius `s₀ ∈ [1-10ρ,1-9ρ]`, points `g_±` on the sphere `|z| = s₀` near `s₀x`, `s₀y`,
exterior paths of cost `≤ c₁` each; and for EVERY configuration of `StQ3` with these points and ends `pm`, `pp` regular with data `≤ Λ`: leads of cost `≤ T` each. All paths are `D_s`-paths; the exterior ones and `g_±` do not depend on the configuration. -/
def StQ4 (K : NoiseKernel d) : Prop := QNode K fun χ D a b _ φ => ∀ p' a₁ Λ₀ c₁ : ℝ, 0 < p' → 0 < a₁ → 1 ≤ Λ₀ → 0 < c₁ → ∃ (ρ : ℝ) (Φ : ℝ → ℝ), 0 < ρ ∧ ρ ≤ 1 / 100 ∧ ρ ≤ a₁ / 100 ∧ InT Φ ∧
  ∀ Λ : ℝ, 1 ≤ Λ → ∀ t ∈ Icc a b, ∀ s ∈ Icc a b, |t - s| ≤ (Φ Λ)⁻¹ → ∀ {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} (S : Setup K μ), Off μ p' fun ω =>
    ∀ x y : Space d, IsCtc (Reg2 φ (gA S ω) χ t s Λ₀) a₁ x y → ∃ (s₀ : ℝ) (gm gp : Space d) (αm αp : ℝ → Space d),
      1 - 10 * ρ ≤ s₀ ∧ s₀ ≤ 1 - 9 * ρ ∧ ‖gm‖ = s₀ ∧ ‖gp‖ = s₀ ∧ ‖gm - s₀ • x‖ ≤ ρ / 100 ∧ ‖gp - s₀ • y‖ ≤ ρ / 100 ∧
      ExtPath (D s (gA S ω)).toExtMetric (Reg2 φ (gA S ω) χ t s (Φ Λ)) x gm s₀ ρ c₁ (Φ Λ) αm ∧
      ExtPath (D s (gA S ω)).toExtMetric (Reg2 φ (gA S ω) χ t s (Φ Λ)) y gp s₀ ρ c₁ (Φ Λ) αp ∧
      ∀ (e₁ e₂ o pm pp : Space d) (r' : ℝ), Q3.Config e₁ e₂ a₁ ρ s₀ x y gm gp o pm pp r' Λ⁻¹ Λ⁻¹ → Reg2 φ (gA S ω) χ t s Λ pm → Reg2 φ (gA S ω) χ t s Λ pp →
        ∃ βm βp : ℝ → Space d, LeadPath (D s (gA S ω)).toExtMetric (Reg2 φ (gA S ω) χ t s (Φ Λ)) e₁ gm pm s₀ ρ Λ (Φ Λ) βm ∧
          LeadPath (D s (gA S ω)).toExtMetric (Reg2 φ (gA S ω) χ t s (Φ Λ)) (-e₁) gp pp s₀ ρ Λ (Φ Λ) βp

/-! ### `Q5b` -/

/-- **`Q5b`(a) A displacement has a price.** Off probability `p'`, for all `X ≥ 1` at once: a `D_t`-path in `{1/20 ≤ |z| ≤ 2}` between points at distance `≥ 1/X` has length `≥ 1/Φ(X)`. With `B = 3A₀ Φ(X)` this is `Barr`: the requirements (a) and (b) on the height `B`, which do not contain `ι`. -/
def StQ5a (K : NoiseKernel d) : Prop := QNode K fun _ D a b _ _ => ∀ p' : ℝ, 0 < p' → ∃ Φ : ℝ → ℝ, InT Φ ∧
  ∀ t ∈ Icc a b, ∀ {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} (S : Setup K μ), Off μ p' fun ω =>
    ∀ X : ℝ, 1 ≤ X → ∀ (π : ℝ → Space d) (α β : ℝ), IsPath (D t (gA S ω)).toExtMetric π α β → MapsTo π (Icc α β) (cband .round 0 1 (1 / 20) 2) → X⁻¹ ≤ dist (π α) (π β) →
      ENNReal.ofReal (Φ X)⁻¹ ≤ (D t (gA S ω)).toExtMetric.len π α β

/-- **`Q5b`(b) The entrances.** Fixed `ρ`. For `X ≥ 1`, `|t-s| ≤ 1/Φ(X)`, off probability `p'`: for every exterior path and every lead at the same `g`, with data `≤ X`, there are stopping times and an entrance `γ_±` of cost `≤ 1/X` with `w₀ = 1/Φ(X)`; the points of `γ_±` near the surface are regular with data `≤ Φ(X)`. -/
def StQ5b (K : NoiseKernel d) : Prop := QNode K fun χ D a b _ φ => ∀ p' ρ : ℝ, 0 < p' → 0 < ρ → ρ ≤ 1 / 100 → ∃ Φ : ℝ → ℝ, InT Φ ∧ (∀ x, 1 ≤ x → 100 / ρ ≤ Φ x) ∧
  ∀ X : ℝ, 1 ≤ X → ∀ t ∈ Icc a b, ∀ s ∈ Icc a b, |t - s| ≤ (Φ X)⁻¹ → ∀ {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} (S : Setup K μ), Off μ p' fun ω =>
    ∀ (x g e p : Space d) (s₀ c Λ : ℝ) (α β : ℝ → Space d), 1 - 10 * ρ ≤ s₀ → s₀ ≤ 1 - 9 * ρ → ‖g‖ = s₀ →
      ExtPath (D s (gA S ω)).toExtMetric (Reg2 φ (gA S ω) χ t s X) x g s₀ ρ c X α → LeadPath (D s (gA S ω)).toExtMetric (Reg2 φ (gA S ω) χ t s X) e g p s₀ ρ Λ X β →
        ∃ (τα τβ : ℝ) (γ : ℝ → Space d), Door (D s (gA S ω)).toExtMetric (Reg2 φ (gA S ω) χ t s (Φ X)) g s₀ ρ X⁻¹ (Φ X)⁻¹ α β τα τβ γ

/-- **`Q5b`(c) The opening radius.** Fixed `ρ`. For `X ≥ 1`, `|t-s| ≤ 1/Φ(X)`, off probability `p'`: for every `D_s`-path `γ` in `B̄(g,ρ/8)` whose points in `0 ≤ d₀ ≤ 3w₀` are regular with data `≤ X`, `1/X ≤ w₀ ≤ ρ/100`, the property `Snap` holds with span bound `X`, weights in `[1/X,X]`, `ι = 1/Φ(X)`, cost `1/X`, and the contacts are regular with data `≤ Φ(X)`.
(The contacts have the margin `c/K'`, `K' = X²`, by `StD4`(b).) -/
def StQ5c (K : NoiseKernel d) : Prop := QNode K fun χ D a b _ φ => ∀ p' ρ : ℝ, 0 < p' → 0 < ρ → ρ ≤ 1 / 100 → ∃ Φ : ℝ → ℝ, InT Φ ∧ (∀ x, 1 ≤ x → 10 * x ≤ Φ x) ∧
  ∀ X : ℝ, 1 ≤ X → ∀ t ∈ Icc a b, ∀ s ∈ Icc a b, |t - s| ≤ (Φ X)⁻¹ → ∀ {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} (S : Setup K μ), Off μ p' fun ω =>
    ∀ (g : Space d) (s₀ w₀ : ℝ) (γ : ℝ → Space d), 1 - 10 * ρ ≤ s₀ → s₀ ≤ 1 - 9 * ρ → ‖g‖ = s₀ → X⁻¹ ≤ w₀ → w₀ ≤ ρ / 100 → IsPath (D s (gA S ω)).toExtMetric γ 0 1 → MapsTo γ (Icc 0 1) (Metric.closedBall g (ρ / 8)) →
      (∀ τ ∈ Icc (0 : ℝ) 1, 0 ≤ ‖γ τ‖ - s₀ → ‖γ τ‖ - s₀ ≤ 3 * w₀ → Reg2 φ (gA S ω) χ t s X (γ τ)) →
        Snap (D t (gA S ω)).toExtMetric (D s (gA S ω)).toExtMetric (Reg2 φ (gA S ω) χ t s (Φ X)) g s₀ ρ w₀ X X⁻¹ X (Φ X)⁻¹ X⁻¹ γ

/-! ### `StQ6` -/

/-- **`StQ6`(a) Cutoffs.** Two sets at distance `≥ η` (any sets, also empty ones). -/
def StQ6a (d : ℕ) : Prop := ∃ C : ℕ → ℝ, ∀ (A₁ A₂ : Set (Space d)) (η : ℝ), 0 < η → (∀ x ∈ A₁, ∀ y ∈ A₂, η ≤ dist x y) →
  ∃ ψ : Space d → ℝ, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ψ ∧ (∀ x, 0 ≤ ψ x ∧ ψ x ≤ 1) ∧ (∀ x ∈ A₁, ψ x = 1) ∧ (∀ x ∈ A₂, ψ x = 0) ∧ ∀ (j : ℕ) (x : Space d), ‖iteratedFDeriv ℝ j ψ x‖ ≤ C j * η⁻¹ ^ j

/-- **`StQ6`(b) The multiplier** (deterministic). For every package with numbers bounded by `X` there is `m` with the specifications (i), (ii), (iii), and the derivatives of `log m` up to the order `d+2` are `≤ Φ(X)`. `Φ` depends on the weight `w_B` only. No property of the metrics is used. -/
def StQ6 (d : ℕ) : Prop := ∀ (wB : Space d → ℝ) (pw : ℝ), 0 < pw → IsBdyWeight (Metric.ball 0 1) wB pw (Metric.closedBall 0 (1 / 2)) → ∃ Φ : ℝ → ℝ, InT Φ ∧
  ∀ (M N : ExtMetric (Space d)) (reg : Space d → Prop) (n : QNum) (G : QGeo d) (X : ℝ), n.Ok → 1 ≤ X → n.Bdd X → QPkg M N reg wB n G →
    ∃ m : Space d → ℝ, IsMult wB n G m ∧ ∀ j ≤ d + 2, ∀ z, ‖iteratedFDeriv ℝ j (fun y => Real.log (m y)) z‖ ≤ Φ X

/-! ### `StQ7` -/

/-- **`StQ7` A finite list of shifts.** Fixed `ρ`. For `Y ≥ 1`, `0 < κ ≤ 1` there is a finite set `𝓛` of at most `Φ(Y + 1/κ)` shifts with norms `≤ CY` such that every smooth `f₀` which vanishes for `|z| ≤ 0.06` and for `|z| ≥ 1-ρ` and has derivatives `≤ Y` up to the order `d+2` has `f ∈ 𝓛` with `f₀ ≤ f ≤ f₀ + 2κ` everywhere. -/
def StQ7 (d : ℕ) : Prop := ∀ ρ : ℝ, 0 < ρ → ρ ≤ 1 / 100 → ∃ (C : ℝ) (Φ : ℝ → ℝ), 1 ≤ C ∧ InT Φ ∧ ∀ Y κ : ℝ, 1 ≤ Y → 0 < κ → κ ≤ 1 → ∃ 𝓛 : Finset (Space d → ℝ), (𝓛.card : ℝ) ≤ Φ (Y + κ⁻¹) ∧ (∀ f ∈ 𝓛, IsShift f (C * Y)) ∧
  ∀ f₀ : Space d → ℝ, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f₀ → (∀ z, ‖z‖ ≤ 3 / 50 ∨ 1 - ρ ≤ ‖z‖ → f₀ z = 0) → (∀ j ≤ d + 2, ∀ z, ‖iteratedFDeriv ℝ j f₀ z‖ ≤ Y) → ∃ f ∈ 𝓛, ∀ z, f₀ z ≤ f z ∧ f z ≤ f₀ z + 2 * κ

/-! ### `StQ8`, `StQ9` -/

/-- **`StQ8` The new path is shorter, (6.1).** `C₁` is the constant of `StP2` for the ball `B̄_12`. For `X ≥ 1`, `|t-s| ≤ 1/Φ(X)`, off probability `p'`: for every package with numbers `≤ X`, `C₀ ≥ C₁`, every multiplier `m` and every shift `f` near `log m / t` with norms `≤ X`: `D_t^f(x,y;F) ≤ a₀/2`. (Then (6.1) with `g₀ = a₀/8`, since `len(P_xy) ≥ a₀`.) -/
def StQ8 (K : NoiseKernel d) : Prop := QNode K fun χ D a b wB φ => ∃ C₁ : ℝ, 4 ≤ C₁ ∧ ∀ p' : ℝ, 0 < p' → ∃ Φ : ℝ → ℝ, InT Φ ∧
  ∀ X : ℝ, 1 ≤ X → ∀ t ∈ Icc a b, ∀ s ∈ Icc a b, |t - s| ≤ (Φ X)⁻¹ → ∀ {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} (S : Setup K μ), Off μ p' fun ω =>
    ∀ (n : QNum) (G : QGeo d) (m f : Space d → ℝ), n.Ok → n.Bdd X → C₁ ≤ n.C₀ → QPkg (D t (gA S ω)).toExtMetric (D s (gA S ω)).toExtMetric (Reg2 φ (gA S ω) χ t s n.R) wB n G →
      IsMult wB n G m → IsShift f X → IsNear t s n.v m f → wdist (D t (gA S ω)).toExtMetric (ew t f) (inspC 0 1) G.x G.y ≤ ENNReal.ofReal (n.a₀ / 2)

/-- **`StQ9` The two alternatives.** As `StQ8`; for every visiting path `Q` for `e^{tf}·D_t` of span `≤ A₀`: either a subarc with `l ≥ λL₋/2 = λ/(2Λ)` and `D_s^f ≤ (1+12v) l`, or at most two jumps of total `D_t`-cost `≤ g₀/4 = a₀/32` and `f ≥ 0` on the rest of `Q`. -/
def StQ9 (K : NoiseKernel d) : Prop := QNode K fun χ D a b wB φ => ∃ C₁ : ℝ, 4 ≤ C₁ ∧ ∀ p' : ℝ, 0 < p' → ∃ Φ : ℝ → ℝ, InT Φ ∧
  ∀ X : ℝ, 1 ≤ X → ∀ t ∈ Icc a b, ∀ s ∈ Icc a b, |t - s| ≤ (Φ X)⁻¹ → ∀ {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} (S : Setup K μ), Off μ p' fun ω =>
    ∀ (n : QNum) (G : QGeo d) (m f : Space d → ℝ), n.Ok → n.Bdd X → C₁ ≤ n.C₀ → QPkg (D t (gA S ω)).toExtMetric (D s (gA S ω)).toExtMetric (Reg2 φ (gA S ω) χ t s n.R) wB n G →
      IsMult wB n G m → IsShift f X → IsNear t s n.v m f → ∀ (Q : ℝ → Space d) (p q : ℝ), IsVis (D t (gA S ω)).toExtMetric (ew t f) 0 1 Q p q → SpanLe Q p q 0 1 n.A₀ →
        QActive (D s (gA S ω)).toExtMetric s f 0 1 1 1 (n.lam * n.Λ⁻¹ / 2) n.v Q p q ∨ QSkip (D t (gA S ω)).toExtMetric f 0 1 (n.a₀ / 32) Q p q

/-! ### `StQ10` -/

/-- The frame of `StQ10`: as `QNode`, without the density `φ` (it does not occur in the statement). -/
def QNode' (K : NoiseKernel d) (body : (ℝ → ℝ) → (ℝ → Distr d → LSCMetric (Space d)) → ℝ → ℝ → Prop) : Prop :=
  ∃ p₀ p₁ : ℝ, 0 < p₀ ∧ 0 < p₁ ∧ ∀ (χ : ℝ → ℝ) (a b : ℝ), ∃ b₀ : ℝ, ∀ (D : ℝ → Distr d → LSCMetric (Space d)) (β θ R : ℝ), IsWork K χ D a b β θ R p₀ p₁ →
    ∀ (wB : Space d → ℝ) (Pw pw : ℝ) (η : PinDensity (Space d)), IsCal b₀ wB Pw pw η → IsCalib K D wB Pw η a b → body χ D a b

/-- **the list of Proposition 6.1** for the bound `Y`: at most `Y` shifts, norms `≤ Y`, all weights `e^{tf}`, `t ∈ [a,b]`, in `[1/Y,Y]` -/
structure IsQList (a b Y : ℝ) (𝓛 : Finset (Space d → ℝ)) : Prop where
  card : (𝓛.card : ℝ) ≤ Y
  shift : ∀ f ∈ 𝓛, IsShift f Y
  weight : ∀ f ∈ 𝓛, ∀ t ∈ Icc a b, ∀ z, Y⁻¹ ≤ ew t f z ∧ ew t f z ≤ Y

/-- **`StQ10` on the unit scale.** `g₀` depends on `p'`; `Φ ∈ 𝒯` on `p'` and `A₀`. For `0 < v < 1/100`, `Y = Φ(1/v)`: the list `𝓛` is chosen before `s`, `t` and the field; `|t-s| ≤ 1/Y`; `b_v = 1/Y`. -/
def StQ10u (K : NoiseKernel d) : Prop := QNode' K fun _ D a b => ∀ p' : ℝ, 0 < p' → ∃ g₀ : ℝ, 0 < g₀ ∧ ∀ A₀ : ℝ, 1 ≤ A₀ → ∃ Φ : ℝ → ℝ, InT Φ ∧
  ∀ v : ℝ, 0 < v → v < 1 / 100 → ∃ 𝓛 : Finset (Space d → ℝ), IsQList a b (Φ v⁻¹) 𝓛 ∧
    ∀ t ∈ Icc a b, ∀ s ∈ Icc a b, |t - s| ≤ (Φ v⁻¹)⁻¹ → ∀ {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} (S : Setup K μ), Off μ p' fun ω =>
      TwoEnt (D t (gA S ω)).toExtMetric (D s (gA S ω)).toExtMetric t s 𝓛 0 1 1 1 A₀ g₀ (Φ v⁻¹)⁻¹ v

/-- **`StQ10`(a) The event is measurable and local** (`StA5` with `StA4`). `𝓛` is a finite list of shifts, `D`, `E` metrics as in Definition 1.1 at `t`, `s`. (i) The event `TwoEnt` for the field pinned at `(z,r)` is, up to a null set, an event of `g|_{𝓥(z,r)}` modulo constants. (ii) It is null-measurable for the law of every admissible field.
The unknowns of `StA5` are the paths `P`, `Q`. The distances "for all competitors" in `IsVis` are not unknowns: `(e^{tf}·D)(·,·;F)` is the internal distance of `D^{g+f}` (Weyl), a random lsc function, and `𝓥` is a countable union of compact `F`; so the condition on `(P,Q)` is Borel. This needs that `𝓛` is finite and deterministic. -/
def StQ10a (K : NoiseKernel d) : Prop := ∀ (t s χt χs : ℝ) (D E : Distr d → LSCMetric (Space d)), 0 < t → 0 < s → IsMetricAssignment K t χt D → IsMetricAssignment K s χs E → ∀ (𝓛 : Finset (Space d → ℝ)) (Y A₀ g₀ b v : ℝ), (∀ f ∈ 𝓛, IsShift f Y) →
  (∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (g : Ω → Distr d), AllChargeCovariance.IsAdmissible g P → ∀ (z : Space d) (r : ℝ), 0 < r →
    Sep.Loc P (restrictionSigma g (insp z r)) {ω | TwoEnt (D (pinF (pinA d) (g ω) z r)).toExtMetric (E (pinF (pinA d) (g ω) z r)).toExtMetric t s 𝓛 0 1 1 1 A₀ g₀ b v}) ∧
  ∀ (P : Measure (Distr d)) [IsProbabilityMeasure P], AllChargeCovariance.IsAdmissible (fun k : Distr d => k) P → NullMeasurableSet {k : Distr d | TwoEnt (D k).toExtMetric (E k).toExtMetric t s 𝓛 0 1 1 1 A₀ g₀ b v} P

/-- **`StQ10`, Proposition 6.1.** `g₀` depends on `p'`; `Φ ∈ 𝒯` on `p'` and the span bound `A₀`; for `0 < v < 1/100`, `Y = Φ(1/v)` (so `b_v = λ₀ = 1/B₀ = τ_v = 1/Y`) a finite list `𝓛` of shifts, chosen before `s`, `t`, the field and the place. For `|t-s| ≤ 1/Y`, EVERY whole-space field `g` with any normalization, on any probability space, and every `(z,r)` there is an event `E`
of probability `≥ 1-p'` which is, up to a null set, an event of `g|_{𝓥(z,r)}` modulo constants, and on which (i), (ii) hold at `(z,r)` for all paths `P`, `Q`, in the metrics `D_t^g`, `D_s^g` themselves with the units `s_t(z,r)`, `s_s(z,r)`, each metric with its own unit. -/
def StQ10 (K : NoiseKernel d) : Prop := QNode' K fun χ D a b => ∀ p' : ℝ, 0 < p' → ∃ g₀ : ℝ, 0 < g₀ ∧ ∀ A₀ : ℝ, 1 ≤ A₀ → ∃ Φ : ℝ → ℝ, InT Φ ∧
  ∀ v : ℝ, 0 < v → v < 1 / 100 → ∃ 𝓛 : Finset (Space d → ℝ), IsQList a b (Φ v⁻¹) 𝓛 ∧
    ∀ t ∈ Icc a b, ∀ s ∈ Icc a b, |t - s| ≤ (Φ v⁻¹)⁻¹ → ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (g : Ω → Distr d), AllChargeCovariance.IsWholeSpaceField g P → ∀ (z : Space d) (r : ℝ), 0 < r →
      ∃ E : Set Ω, Sep.Loc P (restrictionSigma g (insp z r)) E ∧ P Eᶜ ≤ ENNReal.ofReal p' ∧ ∀ ω ∈ E,
        TwoEnt (D t (g ω)).toExtMetric (D s (g ω)).toExtMetric t s 𝓛 z r (unitS (pinA d) χ t (g ω) z r) (unitS (pinA d) χ s (g ω) z r) A₀ g₀ (Φ v⁻¹)⁻¹ v

/-! ### The steps -/

theorem nQ3 (d : ℕ) : StQ3 d := fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ H => ⟨_, _, _, Q3.layout H⟩

end ChargeContinuity.Skel
