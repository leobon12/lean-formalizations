import NonposCharge.Defs.S04
import NonposCharge.Defs.S14
import NonposCharge.Defs.ABAssign
import Mathlib.MeasureTheory.Measure.Tilted

/-!
# Definitions for Section 16: Theorem B

The notions of Theorem B itself (singular points, the component of the nonsingular points, geodesics, escaping curves, continua, `σ`-finite Hausdorff measure) are in `Defs/ABMetric.lean`, the pinned field `h^pin` is `S.hp pin`
(`Defs/ABField.lean`).

| text | Lean |
|---|---|
| `X`, any strong exponential metric with parameters `(ξ,q)` | any `X` with `IsStrongExpMetric ξ (charge K ξ) X` |
| `𝖣 = e^{ξG} · D_∞(W)` | `S.metD ξ Dinf`, for any `Dinf` with `IsLocalLimitMetric K ξ Dinf` |
| `X_η` as an extended metric | `(X (η ω)).toExtMetric` |
| link property, Definition 16.3 | `HasLinkProperty D` |
| `𝖳_r(z) = X_h(C_r(z), ∂C_{2r}(z))` | `S.crossAt X r z` |
| `𝖳_{m,z}` in Lemma 16.13 | `S.cellCross ξ X m z` |
| `𝓜_A^I(t)`, `M_t(ν)`, Definition 16.16 | `IsSpread I A t ν`, `S.massM b t ν` |
| `ν̂`, `ν^t` | Mathlib's `ν.tilted (fun x => -b * S.H 0 t x ω)`, `ν.tilted (fun x => -b * S.ht t ω x)` |
| `H_t^{x,y;𝖻}` | `S.insertedB b t x y` |
| `2^k 𝖰`, `𝖥_k`, `ν_{k,n}` | `escQ k`, `escF k`, `gridNu k n` |
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology Set
open PositiveQMetric HigherDimLQGMetric
open HigherDimLFPP.DGZ (cbox obox latPt)
open HigherDimLQGMetric.DGZ
open HigherDimLFPP.Perc (Zd)
open scoped NNReal ENNReal RealInnerProductSpace

namespace NonposCharge

variable {d : ℕ}

/-- **Definition 16.3** (`def:link`). For every `x` and `r > 0` there is `s ∈ (0,r)` such that any two `D`-paths of finite length which meet `C_s(x)` and are not contained in `C_r(x)` have finite distance from each other. The contact
property (`HasContactProperty`) does not suffice: there the bound `A` for the lengths is chosen before the radius `ϱ`. The paths are given on arbitrary parameter intervals; the text uses the definition for locally regular metrics. -/
def HasLinkProperty (D : ExtMetric (Space d)) : Prop :=
  ∀ (x : Space d) (r : ℝ), 0 < r → ∃ s ∈ Ioo 0 r, ∀ (P P' : ℝ → Space d) (a b a' b' : ℝ), D.IsCurve P a b → D.IsCurve P' a' b' →
    D.len P a b < ∞ → D.len P' a' b' < ∞ → (P '' Icc a b ∩ cbox x s).Nonempty → (P' '' Icc a' b' ∩ cbox x s).Nonempty →
    ¬ P '' Icc a b ⊆ cbox x r → ¬ P' '' Icc a' b' ⊆ cbox x r → ∀ y ∈ P '' Icc a b, ∀ y' ∈ P' '' Icc a' b', D (y, y') < ∞

/-- A point with rational coordinates, the centers of the rational balls in Lemma 16.5 (`lem:compdet`). -/
def IsRationalPt (z : Space d) : Prop := ∀ i, ∃ q : ℚ, z i = q

/-! ### Measures with finite support -/

/-- **Definition 16.16** (`def:masses`), the class `𝓜_A^I(t)`: `ν` is a probability measure with finite support such that `ν(π_I^{-1}(Q)) ≤ A ϱ^{|I|}` for every closed cube `Q ⊂ ℝ^I` of side length `ϱ ≥ 2^{-t}`. The cube is
`∏_{i ∈ I} [a_i, a_i + ϱ]`. "`I` is not empty" is a hypothesis of the statements. -/
structure IsSpread (I : Finset (Fin d)) (A t : ℝ) (ν : Measure (Space d)) : Prop where
  isProbabilityMeasure : IsProbabilityMeasure ν
  finite_support : ∃ F : Finset (Space d), ν (F : Set (Space d))ᶜ = 0
  le_side : ∀ (a : Fin d → ℝ) (ϱ : ℝ), (2 : ℝ) ^ (-t) ≤ ϱ →
    ν {x | ∀ i ∈ I, a i ≤ x i ∧ x i ≤ a i + ϱ} ≤ ENNReal.ofReal (A * ϱ ^ I.card)

/-! ### The escaping chain of cubes -/

section Cubes

variable [NeZero d]

/-- `2^k 𝖰`, `𝖰 = [3/4,5/4] × [-1/4,1/4]^{d-1}`. The first coordinate has the index `0 : Fin d`. -/
def escQ (k : ℕ) : Set (Space d) :=
  {x | (2 : ℝ) ^ k * (3 / 4) ≤ x 0 ∧ x 0 ≤ (2 : ℝ) ^ k * (5 / 4) ∧ ∀ i, i ≠ 0 → |x i| ≤ (2 : ℝ) ^ k * (1 / 4)}

/-- `𝖥_k = 2^k 𝖥`, `𝖥 = [1/2,3] × [-1,1]^{d-1}`. The set `2^k Ω` of the text is `interior (escF k)`. -/
def escF (k : ℕ) : Set (Space d) :=
  {x | (2 : ℝ) ^ k * (1 / 2) ≤ x 0 ∧ x 0 ≤ (2 : ℝ) ^ k * 3 ∧ ∀ i, i ≠ 0 → |x i| ≤ (2 : ℝ) ^ k}

/-- `ν_{k,n}`, the uniform probability measure on `2^k 𝖰 ∩ 2^{-n}ℤ^d`. For `n ≥ 2` this finite set is not empty (it contains `2^k e₁`), so Mathlib's `uniformOn` is a probability measure. -/
def gridNu (k n : ℕ) : Measure (Space d) := uniformOn (escQ k ∩ range (latPt ((2 : ℝ) ^ (-(n : ℝ)))))

end Cubes

namespace Setup

variable [NeZero d] {K : NoiseKernel d} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- `𝖳_r(z) = X_h(C_r(z), ∂C_{2r}(z))`, the infimum of `X_h` over the two sets, Section 16.3. `crossT` of `Defs/ABPath.lean` has the center `0` only. -/
def crossAt (S : Setup K P) (X : Distribution d → LSCMetric (Space d)) (r : ℝ) (z : Space d) (ω : Ω) : ℝ≥0∞ :=
  setDist (X (S.h ω)) (cbox z r) (lsph z (2 * r))

/-- `𝖳_{m,z}` of **Lemma 16.13** (`lem:polarcell`): the distance of `∂C_{2^{-m}}(z)` and `∂C_{2^{1-m}}(z)` for the internal metric of `e^{-ξH_m} · D̄` on the closed shell between them, `D̄ = X_{H_{0,∞}} = S.barMet X`. -/
def cellCross (S : Setup K P) (ξ : ℝ) (X : Distribution d → LSCMetric (Space d)) (m : ℕ) (z : Space d) (ω : Ω) : ℝ≥0∞ :=
  intSetDist (weylMet (S.barMet X ω) fun x => Real.exp (-ξ * S.H 0 m x ω)) (cbox z ((2 : ℝ) ^ (1 - (m : ℝ))) \ obox z ((2 : ℝ) ^ (-(m : ℝ))))
    (lsph z ((2 : ℝ) ^ (-(m : ℝ)))) (lsph z ((2 : ℝ) ^ (1 - (m : ℝ))))

/-- `M_t(ν) = ∫ exp{-𝖻 H_t(x) - ½ 𝖻² t log 2} ν(dx)`, **Definition 16.16** (`def:masses`), as a number in `[0,∞]`. For a probability measure with finite support it is in `(0,∞)`. `S.mu` of Section 4 has the charge `β` and Lebesgue measure. -/
def massM (S : Setup K P) (b : ℝ) (t : ℝ≥0) (ν : Measure (Space d)) (ω : Ω) : ℝ≥0∞ :=
  ∫⁻ x, ENNReal.ofReal (Real.exp (-b * S.H 0 t x ω - 1 / 2 * b ^ 2 * t * Real.log 2)) ∂ν

theorem continuous_bandCov_left (S : Setup K P) {s t : ℝ} (hst : s ≤ t) (y : Space d) : Continuous fun x => S.bandCov s t x y := by
  simp only [S.bandCov_eq_inner hst]
  exact (HigherDimLFPP.Upper.continuous_bandVec K.2 (Real.rpow_pos_of_pos (by norm_num) _) _).inner continuous_const

/-- `H_t^{x,y;𝖻} = H_t - 𝖻 C_t(·,x) - 𝖻 C_t(·,y)` of **Lemma 16.18** (`lem:tilt2`), as a random continuous function. `S.inserted` of Section 4 is the case `𝖻 = β`. -/
def insertedB (S : Setup K P) (b : ℝ) (t : ℝ≥0) (x y : Space d) (ω : Ω) : C(Space d, ℝ) :=
  ⟨fun z => S.H 0 t z ω - b * S.bandCov 0 t z x - b * S.bandCov 0 t z y,
    ((S.continuous_H t.2 ω).sub ((S.continuous_bandCov_left t.2 x).const_mul b)).sub ((S.continuous_bandCov_left t.2 y).const_mul b)⟩

theorem insertedB_betaPar (S : Setup K P) (ξ : ℝ) (t : ℝ≥0) (x y z : Space d) (ω : Ω) :
    S.insertedB (betaPar d ξ) t x y ω z = S.inserted ξ t x y z ω := rfl

end Setup

end NonposCharge
