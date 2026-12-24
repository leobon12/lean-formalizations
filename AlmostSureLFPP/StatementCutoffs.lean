import AlmostSureLFPP.StatementMetric
import SupercriticalLQGUniqueness.Frozen.IsHeatSmoothing
import Mathlib.Topology.ContinuousMap.Bounded.Basic

/-!
# The cutoffs and the normalizers of Corollary 1.1 (paper.pdf, page 3)

| paper | Lean |
|---|---|
| `F(x,y \| U)`, for all `U` | `F : InternalDist d`, `F U x y` |
| `F(C_a, ∂C_{2a})` | `shell a F` |
| `F(0, e₁ \| B₂)`, `B₂ = (-2,2)^d` | `pointPair F` |
| "left-to-right crossing of the unit square", paths in `[0,1]²` | `squareCrossing F` |
| "these normalizers": which one is allowed for which `d` and `q` | `IsNormalizer q N` |
| the median `a_ε` for the functional `N` and a cutoff field | `medianNormalizer P ψ N φ` |
| "the corresponding deterministic normalization of the limit": `Med N(D_h) = 1` | `IsNormalizedBy N D` |
| `h ∗ p_{ε²/2}`, `p_s(z) = (2πs)^{-1} e^{-\|z\|²/(2s)}` | `X` with `IsHeatConvolution P h X`; `heatConv ε f` for a function `f` |
| "the sharp white-noise cutoff of [N]", `h_t = H_t + G`, `ε = 2^{-t}` | `S.hcut .sphere ε` for `S : NonposCharge.Setup K P`, with `HasJointSharpField S` |
| "the convergence", "simultaneously after adding any bounded continuous function `f` to `h`" | `ConvergesAlmostSurely` |

**Versions.** `h ∗ ϱ_ε` is a pathwise function of `h`. The heat kernel has no compact support and the sharp cutoff is a white noise integral, so for them each cutoff field is determined only up to a null set which depends on `ε`. For uncountably many `ε` this is not enough: with versions chosen separately
for each `ε` the almost sure statement is false (`SupercriticalLFPPAS.RefutedV1.not_thm11v1`). As in the paper ("Use the version continuous in space and real depth", page 5) the theorems are about every family of versions which is almost surely continuous in cutoff and position jointly. Such
families exist: `exists_isHeatConvolution`, `exists_hasJointSharpField`.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Filter Topology Set
open PositiveQMetric NonposCharge AllChargeCovariance
open HigherDimLQGMetric (normLGFLaw)
open HigherDimLFPP.DGZ (obox)
open scoped ENNReal NNReal BoundedContinuousFunction

namespace AlmostSureLFPP

/-! ### The normalizers -/

/-- The internal distances of a metric on `ℝ^d`: `F U x y = F(x,y | U)`, the infimum of the lengths of the paths from `x` to `y` in `U`, for all sets `U`. For the metric of a field `φ` this is `weightedDistanceIn ψ φ`, for a limit metric `D` it is `AllChargeCovariance.intDist D`, the infimum of the `D`-lengths of the `D`-continuous paths in `U`. -/
abbrev InternalDist (d : ℕ) : Type := Set (Space d) → Space d → Space d → ℝ≥0∞

variable {d : ℕ}

/-- `T(F) = F(C_a, ∂C_{2a})`, page 1. The paths are in `ℝ^d`. -/
def shell (a : ℝ) (F : InternalDist d) : ℝ≥0∞ := crossT (fun p => F univ p.1 p.2) a (2 * a)

/-- `F(0, e₁ | B₂)`, Corollary 1.1(a): `B₂ = (-2,2)^d` is the open cube, `e₁` the first unit vector. -/
def pointPair (F : InternalDist d) : ℝ≥0∞ := F (obox 0 2) 0 (HigherDimLFPP.e₁ d)

/-- **The left-to-right crossing of the unit square**, Corollary 1.1(b): the infimum over `x` in the left side `{0} × [0,1]`, `y` in the right side `{1} × [0,1]` of the distance in the closed square `[0,1]²` (Section 10.4: "Paths must stay in the closed rectangle"). -/
def squareCrossing (F : InternalDist 2) : ℝ≥0∞ :=
  ⨅ (x : Space 2) (_ : x 0 = 0 ∧ x 1 ∈ Icc (0 : ℝ) 1) (y : Space 2) (_ : y 0 = 1 ∧ y 1 ∈ Icc (0 : ℝ) 1), F {z | ∀ i, z i ∈ Icc (0 : ℝ) 1} x y

/-- **The normalizers of the theorem and of Corollary 1.1**, for the charge `q`: the crossing of a shell as on page 1, in every dimension and for every sign of `q`; the point distance, if `q > 0`; the crossing of the unit square, in the plane. -/
inductive IsNormalizer (q : ℝ) : {d : ℕ} → (InternalDist d → ℝ≥0∞) → Prop
  | shell {d : ℕ} {a : ℝ} (ha : 0 < a) (ha' : a < 1 / (100 * √d)) : IsNormalizer q (shell (d := d) a)
  | point {d : ℕ} (hq : 0 < q) : IsNormalizer q (pointPair (d := d))
  | square : IsNormalizer q squareCrossing

/-- **The median normalizer** `Med N(D^φ)` of a random field `φ` on `ℝ^d`, `D^φ(x,y | U) = inf ∫_P e^{ψφ} |dz|` over the paths `P` in `U`. For the normalizers above and a random continuous field the median is in `(0,∞)`, so `toReal` loses nothing (`ST.medianNormalizer_pos`, `ST.ofReal_medianNormalizer`). For
`φ = h ∗ ϱ_ε` and the shell it is `a_ε` (`ST.medianNormalizer_shell`). -/
def medianNormalizer {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (ψ : ℝ) (N : InternalDist d → ℝ≥0∞) (φ : Ω → Space d → ℝ) : ℝ := (lowerMed P fun ω => N (weightedDistanceIn ψ (φ ω))).toReal

/-- **"after the corresponding deterministic normalization of the limit"**: `Med N(D_h) = 1`, for the internal distances of `D_h`. For `N = shell a` this is the normalization of page 1, since `D_h` is a length metric (`ST.isNormalizedBy_shell_iff`). -/
def IsNormalizedBy (N : InternalDist d → ℝ≥0∞) (D : Distribution d → LSCMetric (Space d)) : Prop := lowerMed (normLGFLaw d) (fun h => N (AllChargeCovariance.intDist (D h).toExtMetric)) = 1

/-! ### The heat kernel cutoff in the plane -/

/-- **`X ε = h ∗ p_{ε²/2}` for all `ε > 0`**, `p_s(z) = (2πs)^{-1} e^{-|z|²/(2s)}`, in one family of versions which is almost surely continuous in `(ε, x) ∈ (0,∞) × ℝ²`. -/
structure IsHeatConvolution {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (h : Ω → Distribution 2) (X : Scale → Ω → C(Space 2, ℝ)) : Prop where
  /-- For each `ε` and each `x`, almost surely `X ε x` is the limit as `n → ∞` of `⟨h, p_{ε²/2}(x - ·) χ_n⟩`, where the smooth functions `χ_n` of compact support increase to `1`. This is the notion of the planar library, for the field on `ℂ` which corresponds to `h`. -/
  version : ∀ ε : Scale, SupercriticalLQGUniqueness.IsHeatSmoothing P (fun ω => toPlane (h ω)) ⟨ε.1, ε.2⟩ fun ω => (X ε ω).comp ⟨planeIso, planeIso.continuous⟩
  joint : ∀ᵐ ω ∂P, Continuous fun p : Scale × Space 2 => X p.1 ω p.2

/-- **`f ∗ p_{ε²/2}`** for a bounded continuous function `f` on `ℝ²`; `heatKernel s z w = (2πs)^{-1} e^{-|z-w|²/(2s)}`. The integrand is bounded by `‖f‖` times a probability density, so the integral converges. -/
def heatConv (ε : Scale) (f : Space 2 →ᵇ ℝ) (x : Space 2) : ℝ := ∫ w : ℂ, LQGMetric.heatKernel (ε.1 ^ 2 / 2) (planeIso.symm x) w * f (planeIso w)

/-! ### The sharp white-noise cutoff -/

/-- **The sharp cutoff fields are continuous in depth and position jointly.** `S : Setup K P` is a white noise on `ℝ^d × (0,∞)` with the fields made from it: `S.sharp t = H_t`, the part of the field from the scales `u ∈ (2^{-t}, 1)`, one continuous version for each `t ≥ 0`; the pinned field
`h = S.hp .sphere`; and `h_t = H_t + G = S.hcut .sphere ε` for `ε = 2^{-t}`, the field with the scales `u ≥ ε` and the full pinning constant. (For `ε > 1` the library has `t = 0`; only `ε → 0` matters.) -/
def HasJointSharpField [NeZero d] {K : NoiseKernel d} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} (S : Setup K P) : Prop :=
  ∀ᵐ ω ∂P, Continuous fun p : ℝ≥0 × Space d => S.sharp p.1 ω p.2

/-! ### The conclusion -/

/-- **The conclusion of the theorem and of the last sentence of Corollary 1.1**, for one family of random fields `φ ε` (the field `h` at the cutoff `ε`), deterministic normalizers `m ε` and a random metric `D`. `φf ε ω f` is the cutoff field of `h + f`. -/
structure ConvergesAlmostSurely {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (ψ : ℝ) (m : Scale → ℝ) (φ : Scale → Ω → Space d → ℝ) (φf : Scale → Ω → (Space d →ᵇ ℝ) → Space d → ℝ) (D : Ω → LSCMetric (Space d)) : Prop where
  /-- On one event of probability one `m_ε^{-1} D_h^ε → D_h` in the lsc topology, as `ε ↓ 0` through all positive reals. -/
  convergence : ∀ᵐ ω ∂P, LscConverges (fun ε p => ENNReal.ofReal (m ε)⁻¹ * lfppDist ψ (φ ε ω) p) (D ω)
  /-- "With the same unperturbed normalizers, almost surely the convergence holds simultaneously after adding any bounded continuous function `f` to `h`, with limit `e^{ψf} · D_h`." The event does not depend on `f`. -/
  perturbed : ∀ᵐ ω ∂P, ∀ f : Space d →ᵇ ℝ, LscConverges (fun ε p => ENNReal.ofReal (m ε)⁻¹ * lfppDist ψ (φf ε ω f) p) (expWeight ψ f (D ω))

/-- **`lim_{ε ↓ 0} m_{λε} / m_ε = λ^{1-ψq}` for every fixed `λ > 0`**, Corollary 1.1. -/
def HasScalingRatio (ψ q : ℝ) (m : Scale → ℝ) : Prop :=
  ∀ l : Scale, Tendsto (fun ε : Scale => m ⟨l.1 * ε.1, mul_pos l.2 ε.2⟩ / m ε) Assembly.smallScales (𝓝 (l.1 ^ (1 - ψ * q)))

end AlmostSureLFPP
