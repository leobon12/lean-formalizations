import MinkowskiContent.Cube.Mark
import MinkowskiContent.Profile.Constant
import MinkowskiContent.Profile.Star
import MinkowskiContent.Chaos.Measure

/-!
# Cube assembly (packet MA-6): the interfaces B-OCC and B-TOLL (blueprint A §A13.I)

The two part-B/C interfaces whose packets had not landed when MA-6 started, stated exactly as `Prop`s in terms of the
existing Lean objects, and consumed as hypotheses by the cube assembly (paper 1's ASM-pre pattern). The producing
packets prove exactly these statements:

* **`BOccStatement d γ δ Q ρp`** — Theorem 12.1 (packet MC-6), in the weakest form §13 uses: abstract marks with
  (Z1)–(Z3) (`IsLocalMarks`, field by field MC-4's `Occupation.IsMarks`), a jointly measurable characteristic
  `φ : ℝ × C(B̄(0,ρp)) × 𝒵 → ℝ` with (12.1)–(12.2) for `r = 1` and some `r = p > 1` (MC-5's `ProfChar`), weights
  `w_n → w` uniformly (bounded, Borel, common compact support `K`), grid `t_n = t₀ + nℓ`, `T_j = √j + b₀`:
  (i) a.s., for every `j`, `Σ_n e^{d t_n} ∫ |w_n| |φ(Y^a_{t_n}(x) − T_j, g_{t_n,x}, Z_n(x))| dx < ∞`;
  (ii) a.s. on `E_a(K)`, `e^{−γ T_j} Σ_n e^{d t_n} ∫ w_n(x) φ(Y^a_{t_n}(x) − T_j, g_{t_n,x}, Z_n(x)) dx → c_φ H^a_∞(w)`,
  `c_φ = cPhi ℓ γ (profLaw d ρp γ) ν φ` (MC-5). No killing indicators (on `E_a(K)` every point of `K` is alive); the
  monotone interpolation (iii) of Theorem 12.1 is not needed (MA-6 does it for its own sums).
* **`BTollStatement d ξ γ D m`** — Proposition 9.2′ + (9.8) (packet MB-4): for every smooth probability density `ρ`
  supported in a compact subset of `(0, ∞)`, the characteristic `φ_ρ = phiRho ξ m` satisfies (12.1)–(12.2) (`r = 1` and
  some `r = p > 1`) under the mark law `markLaw D ρ m`. By `ae_phiRho_markMap` (this file), under `markLaw D ρ m` the
  value `φ_ρ(u, g, Z)` is a.s. `χ̄_{e^{ξu}}([0,1]^d; D_{X + g})` with `X` the fine field (`fieldXLaw d`), i.e. the
  smoothed characteristic of the unit cube (parent minus `m`-adic children, internal counts in the open triples).

Also defined here: the mark law `markLaw D ρ m = (fieldXLaw d).map (markMap D ρ m)`, the marks
`fineMark D ρ m t₀ ℓ n x = markMap D ρ m (X'_{t_n, x})` and the constant `c_ρ = cRho ξ γ δ D ρ m`
(`= c_{φ_ρ} / b_γ`, `b_γ = 2δ`).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped ENNReal NNReal

namespace MinkowskiContent.Cube

open HigherDimLQGMetric
open HigherDimLFPP (Rd WN IsWhiteNoise)
open MinkowskiContent.Profile (PBall extendP ProfChar prof profLaw cPhi)
open MinkowskiContent.Chaos (IsParam barrier harmLim)
open MinkowskiContent.Filtration (height)
open MinkowskiContent.Field (fieldXLaw fineShift)

variable {d : ℕ}

/-- **The mark hypotheses (Z1)–(Z3)** of blueprint C.11.2 on the grid `t_n = t₀ + nℓ`, radius `R`, law `ν` (field by
field MC-4's `Occupation.IsMarks`): (Z1) joint measurability; (Z2) `Z_n(x)` is measurable for the (complete) white-noise
σ-algebra of scales `< e^{-t_n}` in `B(x, R e^{-t_n})`; (Z3) every `Z_n(x)` has law `ν`. -/
structure IsLocalMarks {Ω 𝒵 : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝒵] (P : Measure Ω)
    (W : WN d → Ω → ℝ) (R t₀ ℓ : ℝ) (Z : ℕ → Rd d → Ω → 𝒵) (ν : Measure 𝒵) : Prop where
  meas : ∀ n : ℕ, Measurable fun p : Rd d × Ω => Z n p.1 p.2
  loc : ∀ (n : ℕ) (x : Rd d), Measurable[wnsSigma P W (Metric.ball x (R * Real.exp (-(t₀ + n * ℓ))))
    (Real.exp (-(t₀ + n * ℓ)))] (Z n x)
  law : ∀ (n : ℕ) (x : Rd d), P.map (Z n x) = ν

/-- **B-OCC** (Theorem 12.1, packet MC-6), in the weakest form used by §13 (see the module docstring). -/
def BOccStatement (d : ℕ) [NeZero d] (γ δ Q ρp : ℝ) : Prop :=
  IsParam d γ δ Q → 0 < ρp →
  ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (W : WN d → Ω → ℝ),
    IsWhiteNoise P W →
  ∀ {𝒵 : Type} [MeasurableSpace 𝒵] (ν : Measure 𝒵) [IsProbabilityMeasure ν] (Z : ℕ → Rd d → Ω → 𝒵)
    (R t₀ ℓ : ℝ), 1 ≤ R → 0 ≤ t₀ → 0 < ℓ → IsLocalMarks P W R t₀ ℓ Z ν →
  ∀ (φ : ℝ → C(PBall d ρp, ℝ) → 𝒵 → ℝ) (η κ C p : ℝ), 0 < η → 0 < κ → 0 ≤ C → 1 < p →
    ProfChar ν φ γ η κ C 1 → ProfChar ν φ γ η κ C p →
  ∀ (a b₀ : ℝ), 0 < a → ∀ K : Set (Rd d), IsCompact K →
  ∀ (w : Rd d → ℝ) (ws : ℕ → Rd d → ℝ) (M : ℝ), Measurable w → (∀ n, Measurable (ws n)) →
    (∀ x, |w x| ≤ M) → (∀ n x, |ws n x| ≤ M) → (∀ x ∉ K, w x = 0) → (∀ n, ∀ x ∉ K, ws n x = 0) →
    (∀ ε > 0, ∀ᶠ n in atTop, ∀ x, |ws n x - w x| ≤ ε) →
    (∀ᵐ ω ∂P, ∀ j : ℕ, ∑' n : ℕ, ∫⁻ x, ENNReal.ofReal (Real.exp (d * (t₀ + n * ℓ)) * |ws n x| *
        |φ (height P W Q a (t₀ + n * ℓ) x ω - (Real.sqrt j + b₀)) (prof P W ρp (t₀ + n * ℓ) x ω) (Z n x ω)|) < ⊤) ∧
    (∀ᵐ ω ∂P, ω ∈ barrier P W Q a K →
      Tendsto (fun j : ℕ => Real.exp (-(γ * (Real.sqrt j + b₀))) *
          ∑' n : ℕ, Real.exp (d * (t₀ + n * ℓ)) * ∫ x, ws n x *
            φ (height P W Q a (t₀ + n * ℓ) x ω - (Real.sqrt j + b₀)) (prof P W ρp (t₀ + n * ℓ) x ω) (Z n x ω))
        atTop (𝓝 (cPhi ℓ γ (profLaw d ρp γ) ν φ * harmLim P W γ δ Q a w ω)))

/-- **The mark law** `ν_ρ = law(markMap X)`, `X` the fine field. -/
def markLaw [NeZero d] (D : DistRd d → ContMetric d) (ρ : ℝ → ℝ) (m : ℕ) : Measure (MarkSp d m) :=
  (fieldXLaw d).map (markMap D ρ m)

instance [NeZero d] (D : DistRd d → ContMetric d) (ρ : ℝ → ℝ) (m : ℕ) : IsProbabilityMeasure (markLaw D ρ m) := by
  unfold markLaw
  infer_instance

/-- **B-TOLL** (Proposition 9.2′ + (9.8), packet MB-4): `φ_ρ` satisfies (12.1)–(12.2) under `markLaw D ρ m`. -/
def BTollStatement (d : ℕ) [NeZero d] (ξ γ : ℝ) (D : DistRd d → ContMetric d) (m : ℕ) : Prop :=
  ∀ (ρ : ℝ → ℝ) (vl vu : ℝ), IsRadDensity ρ vl vu →
    ∃ η κ C p : ℝ, 0 < η ∧ 0 < κ ∧ 0 ≤ C ∧ 1 < p ∧
      ProfChar (markLaw D ρ m) (phiRho ξ m) γ η κ C 1 ∧ ProfChar (markLaw D ρ m) (phiRho ξ m) γ η κ C p

/-- **The constant** `c_ρ = c_{φ_ρ} / b_γ` (blueprint A §A13.2; `b_γ = 2δ`, `ℓ = log m`). -/
def cRho [NeZero d] (ξ γ δ : ℝ) (D : DistRd d → ContMetric d) (ρ : ℝ → ℝ) (m : ℕ) : ℝ :=
  cPhi (Real.log m) γ (profLaw d (profR d) γ) (markLaw D ρ m) (phiRho ξ m) / (2 * δ)

/-- The marks of §13: `Z_n(x) = markMap(X'_{t_n, x})`, `t_n = t₀ + nℓ`. -/
def fineMark [NeZero d] {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (W : WN d → Ω → ℝ)
    (D : DistRd d → ContMetric d) (ρ : ℝ → ℝ) (m : ℕ) (t₀ ℓ : ℝ) (n : ℕ) (x : Rd d) (ω : Ω) : MarkSp d m :=
  markMap D ρ m (fineShift P W (t₀ + n * ℓ) x ω)

/-- **Evaluation of `φ_ρ` under the mark law** (for MB-4): for every LGF-plus-continuous field `h`, a.s., for all `u`
and `g`, `φ_ρ(u, g, markMap(h)) = χ̄_{e^{ξu}}([0,1]^d; D_{h + g})`. With `h = X` (law `fieldXLaw d`) this computes every
integral against `markLaw D ρ m`. -/
theorem ae_phiRho_markMap {ξ Q : ℝ} {D : DistRd d → ContMetric d} (hD : IsStrongExpMetric d ξ Q D) {ρ : ℝ → ℝ}
    {vl vu : ℝ} (hρ : IsRadDensity ρ vl vu) {m : ℕ} (hm : 0 < m) {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {h : Ω → DistRd d} (hh : IsLGFPlusCont h P) :
    ∀ᵐ ω ∂P, ∀ (u : ℝ) (g : C(PBall d (profR d), ℝ)),
      phiRho ξ m u g (markMap D ρ m (h ω)) = chiBar ρ m (D (addFun (h ω) (extendP profR_pos g))) 0 1
        (Real.exp (ξ * u)) := by
  filter_upwards [ae_isGoodField hD P hh] with ω hω u g
  exact phiRho_markMap hρ hm hω u g

/-- Integrals against the mark law are expectations over the fine field. -/
theorem lintegral_markLaw [NeZero d] {D : DistRd d → ContMetric d} (hDm : Measurable D) {ρ : ℝ → ℝ}
    (hρ : Measurable ρ) (m : ℕ) {F : MarkSp d m → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ Z, F Z ∂(markLaw D ρ m) = ∫⁻ k, F (markMap D ρ m k) ∂(fieldXLaw d) := by
  rw [markLaw, lintegral_map hF (measurable_markMap hDm hρ m)]

end MinkowskiContent.Cube
