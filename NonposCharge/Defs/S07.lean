import NonposCharge.Defs.S05
import NonposCharge.Defs.S09Cert
import Mathlib.MeasureTheory.Measure.Hausdorff

/-!
# Definitions for Section 7: envelopes, graphs, targets and barriers

| text | Lean |
|---|---|
| `𝒞_n, R_n, B_n`, Definition 7.1 | `S.envC ξ η n`, `S.envR ξ η n`, `S.envB ξ η n`; `B` as a profile on `Θ = ℕ₀`: `S.envProfile ξ η` |
| `n` is a record | `S.IsRecord ξ η n` |
| `s_n = 1 + log R_n` | `S.sN ξ η n` |
| `V⁺ = C°_8` | `obox 0 8` |
| `C''` with (7.1) (`eq:Cpp`); the exponent `a` | any `Cpp` with `IsFloorConst K Cpp`; `expA ξ Cpp` |
| `Φ(x)` | `phiW a x` |
| `𝔊`; graphs with rational endpoints | `segGraphs`, `ratSegGraphs` |
| `len_{f,Φ}(G)` | `graphLen ξ a f G` |
| `m_*` | `mStar d` |
| target `𝗐 = (z,i,I)` of depth `m`; `𝖶 = C°_{2r}(z)` | `w : Target d m`: `w.center`, `w.dir`, `I = [w.lo, w.hi]`; `w.win` |
| `X^𝗐(x)`, `U^𝗐(G)` | `w.barrier α f n x`, `w.mark α κ f n G`, with `f j = H_j`, `κ = K̂` |
| `n, m, λ, 𝗐₀, 𝗐₁`; the conditions on them | `M : MarkData d`; `M.Valid` |
| `K̂ = m + s_n + 10` | `S.kHat ξ η M` |
| `𝒥(G)`, `F`, (7.2) (`eq:F`) | `S.markJ ξ η a M f G`, `S.markF ξ η a M f`, with values in `[0,∞]` |
| the shifted noise `τ_u W` | `shiftLevels u f`, `f j ↦ f j (· + u)` |
| the noise `W + v` | `S.shiftedLevels v ω` |

All functionals are functions of the sequence `f = (H_j)_{j ≥ 0}` of the fields at one outcome (`S.levels ω`). So `U(τ_uW)`, `F(τ_uW)` and `U(W+v)`, `F(W+v)` are the values of the same
functionals at other sequences.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Filter Topology Set
open PositiveQMetric HigherDimLQGMetric
open HigherDimLFPP.DGZ (cbox obox latPt)
open HigherDimLFPP.Perc (Zd)
open scoped NNReal ENNReal

namespace NonposCharge

variable {d : ℕ}

/-! ### Envelopes -/

namespace Setup

variable [NeZero d] {K : NoiseKernel d} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- **Definition 7.1** (`def:envelope`): `𝒞_n = min_{0 ≤ j ≤ n} a_j 2^{-(χ-η)(n-j)}`. -/
def envC (S : Setup K P) (ξ η : ℝ) (n : ℕ) : ℝ :=
  (Finset.range (n + 1)).inf' Finset.nonempty_range_add_one fun j =>
    S.a ξ j * (2 : ℝ) ^ (-(chi K ξ - η) * ((n : ℝ) - j))

/-- **Definition 7.1** (`def:envelope`): `R_n = max{1, max_{0 ≤ j ≤ n} A_j/𝒞_j}`. The number `A_j` is defined in `[0,∞]`; it is finite by Lemma 4.2(a) (`inserted_distance_comparison`), so `toReal` has no effect.
`𝒞_j > 0` is `envC_pos`. -/
def envR (S : Setup K P) (ξ η : ℝ) (n : ℕ) : ℝ :=
  max 1 ((Finset.range (n + 1)).sup' Finset.nonempty_range_add_one fun j => (S.A ξ j).toReal / S.envC ξ η j)

/-- **Definition 7.1** (`def:envelope`): `B_n = R_n 𝒞_n`. -/
def envB (S : Setup K P) (ξ η : ℝ) (n : ℕ) : ℝ := S.envR ξ η n * S.envC ξ η n

/-- `B` as a function on `[0,∞)`, for use as an upper profile on `Θ = ℕ₀`; the values outside `ℕ₀` are irrelevant (`IsUpperProfile`). -/
def envProfile (S : Setup K P) (ξ η : ℝ) (t : ℝ≥0) : ℝ := S.envB ξ η ⌊t⌋₊

/-- **Definition 7.1** (`def:envelope`): `n` is a record if `A_n = B_n` and `R_n > 1`. -/
def IsRecord (S : Setup K P) (ξ η : ℝ) (n : ℕ) : Prop := S.A ξ n = ENNReal.ofReal (S.envB ξ η n) ∧ 1 < S.envR ξ η n

/-- `s_n = 1 + log R_n`, Definition 7.4. -/
def sN (S : Setup K P) (ξ η : ℝ) (n : ℕ) : ℝ := 1 + Real.log (S.envR ξ η n)

theorem envC_pos (S : Setup K P) {ξ : ℝ} (hξ : 0 < ξ) (η : ℝ) (n : ℕ) : 0 < S.envC ξ η n :=
  (Finset.lt_inf'_iff _).2 fun j _ => mul_pos (S.a_pos hξ _) (Real.rpow_pos_of_pos (by norm_num) _)

theorem one_le_envR (S : Setup K P) (ξ η : ℝ) (n : ℕ) : 1 ≤ S.envR ξ η n := le_max_left _ _

theorem envB_pos (S : Setup K P) {ξ : ℝ} (hξ : 0 < ξ) (η : ℝ) (n : ℕ) : 0 < S.envB ξ η n :=
  mul_pos (one_pos.trans_le (S.one_le_envR ξ η n)) (S.envC_pos hξ η n)

theorem one_le_sN (S : Setup K P) (ξ η : ℝ) (n : ℕ) : 1 ≤ S.sN ξ η n :=
  le_add_of_nonneg_right (Real.log_nonneg (S.one_le_envR ξ η n))

/-- The fields `H_j(W + v)`, `j ∈ ℕ₀`, of the noise `W + v` at one outcome. -/
def shiftedLevels (S : Setup K P) (v : WhiteNoiseIndex d) (ω : Ω) : ℕ → Space d → ℝ := fun j x => S.shifted v 0 j x ω

end Setup

/-- The fields of the shifted noise `τ_uW`: `H_t(τ_uW)(x) = H_t(W)(x+u)`. -/
def shiftLevels (u : Space d) (f : ℕ → Space d → ℝ) : ℕ → Space d → ℝ := fun j x => f j (x + u)

/-! ### Weight and graphs -/

/-- `C''` is a constant with (7.1) (`eq:Cpp`): `P[inf_{V⁺} H_i < -C'' i] ≤ C e^{-i}`, `i ∈ ℕ`, with some constant `C`. The text fixes one such number, which depends on `K` only (existence:
`exists_isFloorConst` in `Checks/S07.lean`). The statements are made for all such numbers. -/
def IsFloorConst [NeZero d] (K : NoiseKernel d) (Cpp : ℝ) : Prop :=
  0 < Cpp ∧ ∃ C : ℝ, 0 < C ∧ ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} (S : Setup K P) (i : ℕ),
    P {ω | ∃ x ∈ obox (0 : Space d) 8, S.H 0 i x ω < -Cpp * i} ≤ ENNReal.ofReal (C * Real.exp (-(i : ℝ)))

/-- **Definition 7.3** (`def:graphs`): `a` is the smallest integer with `a ≥ 6 + 3 ξ C''`. -/
def expA (ξ Cpp : ℝ) : ℕ := ⌈6 + 3 * ξ * Cpp⌉₊

/-- **Definition 7.3** (`def:graphs`): `Φ(x) = max{1, dist_∞(x,∂V⁺)^{-a}}`, `x ∈ V⁺ = C°_8`. For such `x` the distance is `8 - |x|_∞`, where `|x|_∞` is the norm of `x` in `Fin d → ℝ`
(`supDist_boundary` in `Checks/S07.lean`). -/
def phiW (a : ℕ) (x : Space d) : ℝ := max 1 ((8 - ‖WithLp.ofLp x‖) ^ a)⁻¹

/-- **Definition 7.3** (`def:graphs`): `𝔊`, the set of finite connected unions of closed line segments contained in `V⁺`. A graph is not empty; a segment may be a point. -/
def segGraphs (d : ℕ) : Set (Set (Space d)) :=
  {G | IsConnected G ∧ G ⊆ obox 0 8 ∧ ∃ F : Finset (Space d × Space d), G = ⋃ e ∈ F, segment ℝ e.1 e.2}

/-- The graphs in `𝔊` all of whose segments have rational endpoints, Lemma 7.5(a). -/
def ratSegGraphs (d : ℕ) : Set (Set (Space d)) :=
  {G | IsConnected G ∧ G ⊆ obox 0 8 ∧ ∃ F : Finset (Space d × Space d),
    (∀ e ∈ F, ∀ i, (∃ q : ℚ, e.1 i = q) ∧ ∃ q : ℚ, e.2 i = q) ∧ G = ⋃ e ∈ F, segment ℝ e.1 e.2}

/-- `len_{f,Φ}(G) = ∫_G Φ e^{ξf} dℋ¹`, **Definition 7.3** (`def:graphs`). The one-dimensional Hausdorff measure of Mathlib gives a segment its Euclidean length. The formula is also used for the
parts `G ∩ E` of a graph. -/
def graphLen (ξ : ℝ) (a : ℕ) (f : Space d → ℝ) (G : Set (Space d)) : ℝ≥0∞ :=
  ∫⁻ x in G, ENNReal.ofReal (phiW a x * Real.exp (ξ * f x)) ∂(Measure.hausdorffMeasure 1 : Measure (Space d))

/-! ### Targets and barriers -/

/-- `m_*`, the smallest integer with `2^{-m_*} ≤ 1/(64 d)`, Definition 7.4 (`mStar_le_iff` in `Checks/S07.lean`). -/
def mStar (d : ℕ) : ℕ := Nat.clog 2 (64 * d)

/-- **Definition 7.4** (`def:targets`): a target `𝗐 = (z,i,I)` of depth `m`, `r = 2^{-m}`: `z ∈ (r/8)ℤ^d ∩ C_{5/2}`, a coordinate `i`, and `I = z_i + [r/4, 3r/4]` (`right = true`) or
`I = z_i - [r/4, 3r/4]` (`right = false`). -/
structure Target (d m : ℕ) where
  /-- the integer coordinates of `z` in `(r/8)ℤ^d` -/
  site : Zd d
  /-- `i` -/
  dir : Fin d
  /-- the side of `z_i` on which `I` lies -/
  right : Bool
  site_mem : latPt ((2 : ℝ) ^ (-(m : ℝ)) / 8) site ∈ cbox (0 : Space d) (5 / 2)

namespace Target

variable {m : ℕ} (w : Target d m)

/-- `z` -/
def center : Space d := latPt ((2 : ℝ) ^ (-(m : ℝ)) / 8) w.site

/-- the left end of `I` -/
def lo : ℝ := w.center w.dir + (if w.right then 1 / 4 else -(3 / 4)) * (2 : ℝ) ^ (-(m : ℝ))

/-- the right end of `I` -/
def hi : ℝ := w.center w.dir + (if w.right then 3 / 4 else -(1 / 4)) * (2 : ℝ) ^ (-(m : ℝ))

/-- `𝖶 = C°_{2r}(z)` -/
def win : Set (Space d) := obox w.center (2 * (2 : ℝ) ^ (-(m : ℝ)))

/-- **Definition 7.4** (`def:targets`): `X^𝗐(x) = max_{0 ≤ l ≤ n-m} [H_{m+l}(x) - H_m(z) - α l log 2]_+`, with `f j = H_j`. -/
def barrier (α : ℝ) (f : ℕ → Space d → ℝ) (n : ℕ) (x : Space d) : ℝ :=
  (Finset.range (n - m + 1)).sup' Finset.nonempty_range_add_one fun l =>
    max 0 (f (m + l) x - f m w.center - α * l * Real.log 2)

/-- **Definition 7.4** (`def:targets`): `U^𝗐(G) = |I|^{-1} ∫_I min({K̂} ∪ {X^𝗐(x) : x ∈ G ∩ 𝖶, x_i = τ}) dτ`, `κ = K̂ > 0`. The integrand is an infimum of numbers in `[0,∞)`, one of them `K̂`; for all but finitely
many `τ` it is a minimum over a finite set. It has values in `[0,K̂]`, so the integral is finite and `toReal` has no effect (`mark_le` in `Checks/S07.lean`). -/
def mark (α κ : ℝ) (f : ℕ → Space d → ℝ) (n : ℕ) (G : Set (Space d)) : ℝ :=
  (∫⁻ τ in Icc w.lo w.hi, ENNReal.ofReal (sInf (insert κ (w.barrier α f n '' {x | x ∈ G ∩ w.win ∧ x w.dir = τ})))).toReal /
    (w.hi - w.lo)

end Target

/-- The data `n, m, λ` and the two targets of Definition 7.4. -/
structure MarkData (d : ℕ) where
  n : ℕ
  m : ℕ
  /-- `λ` -/
  lam : ℝ
  w₀ : Target d m
  w₁ : Target d m

/-- `1/4 ≤ |z₀ - z₁| ≤ ℓ₀/2` for two targets, Definition 7.4. -/
def TargetPair {m : ℕ} (w₀ w₁ : Target d m) : Prop :=
  1 / 4 ≤ ‖w₀.center - w₁.center‖ ∧ ‖w₀.center - w₁.center‖ ≤ 1 / 2 * ellZero d

/-- The conditions of **Definition 7.4** (`def:targets`): `m_* ≤ m ≤ n`, `λ ≥ 1`, `1/4 ≤ |z₀ - z₁| ≤ ℓ₀/2`. -/
structure MarkData.Valid (M : MarkData d) : Prop where
  mStar_le : mStar d ≤ M.m
  le : M.m ≤ M.n
  one_le : 1 ≤ M.lam
  pair : TargetPair M.w₀ M.w₁

namespace Setup

variable [NeZero d] {K : NoiseKernel d} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- `K̂ = m + s_n + 10`, Definition 7.4. -/
def kHat (S : Setup K P) (ξ η : ℝ) (M : MarkData d) : ℝ := M.m + S.sN ξ η M.n + 10

/-- `𝒥(G) = len_{H_n,Φ}(G) + 𝒞_n e^{λU^{𝗐₀}(G)} + 𝒞_n e^{λU^{𝗐₁}(G)}`, (7.2), as a number in `[0,∞]`; it is finite for `G ∈ 𝔊`. -/
def markJ (S : Setup K P) (ξ η : ℝ) (a : ℕ) (M : MarkData d) (f : ℕ → Space d → ℝ) (G : Set (Space d)) : ℝ≥0∞ :=
  graphLen ξ a (f M.n) G +
    ENNReal.ofReal (S.envC ξ η M.n * Real.exp (M.lam * M.w₀.mark (alphaPar K ξ) (S.kHat ξ η M) f M.n G)) +
    ENNReal.ofReal (S.envC ξ η M.n * Real.exp (M.lam * M.w₁.mark (alphaPar K ξ) (S.kHat ξ η M) f M.n G))

/-- `F = inf_{G ∈ 𝔊} 𝒥(G)`, (7.2). By Lemma 7.5(a), `2𝒞_n ≤ F < ∞`. -/
def markF (S : Setup K P) (ξ η : ℝ) (a : ℕ) (M : MarkData d) (f : ℕ → Space d → ℝ) : ℝ≥0∞ :=
  ⨅ G ∈ segGraphs d, S.markJ ξ η a M f G

end Setup
end NonposCharge
