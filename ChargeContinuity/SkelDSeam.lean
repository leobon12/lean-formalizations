import ChargeContinuity.SkelD
import ChargeContinuity.SkelD2
import ChargeContinuity.SkelCB
import ChargeContinuity.A6Defs

/-!
# Derivations between the steps of Section 4 (`StD1` to `StD9`)

**In Lean.** Here: `exists_isWork` (`StC11` → the standing hypothesis), `stD7d` (`StD7`(b), (4.11) → `StD7`(d)), `stD7e` (`StD7`(e), deterministic). `SkelDSeam2`: `span_step`, `span_contract`, `spans_of_levels` (`StB9`, `StD5` → `StD6`), `reg_of_span` (`StD4`(a), `StD1` → `StD4`(b)).
`SkelDSeam3`: `isWork_scal`, `stD7c_of` (`StD7`(a),(b) → `StD7`(c)). `SkelDSeam4`: `joins_of_bandGood`, `joins_same` (`StB9` → `StD6`, `StD4`), `exists_bound` (`StB7`(a) → `Λ`), `stD7c_of_A4u`. `SkelDTest`: tests of the statements.

**In words, with the constants.** `T = {t}` everywhere, so one event for each `t`. `ν`: `nf S ν = h - m`, `m` a normal variable with a law which depends on `ν` only; `D^{h-m} = e^{-tm}D^h`, `h_k` changes by `m`: this changes `N` by `|m|/c`, off `Ce^{-cN²}`. `|χ| ≤ Λ` gives `IsPar K χ D b Λ {t}` for `StB1`, `StB2`, `StB5`.

* **`StD1` ← `StA2`, `StB2`, `StB5`.** `b₁ := b₁(B2(b)) = b₁(K,b,Λ)`. `low`: `StB2`(b) with `n = ⌈N⌉`, `θ` into `C`. `avg`: `StA2`(a), sum over `k ≥ N`. `exit`: `StB2`(a) with `ε/3`, for `ε = 1/m`; the bound `C exp(Ck - cε²k²/log(k+2))` summed over `m` and `k ≥ C_*N + m⁸` is `≤ Ce^{-cN}`, so `Φ(x) = C(x+1)⁸ + Φ_B(3x) + C log(1/θ)`; `H_k` against `h_k` by `StA2`(c) with `u = εk/3`.
  `join`: links of `StB5` with `ε' = δ·a log 2/8`, started at the level `k' = k + l`, `l = ⌈C' log(k+2)⌉`, so that all balls `nr Λ' j x`, `j ≥ k'`, are in `B(x,2·2^{-k})`. Link at the level `j` near a regular point: `R e^{ε'j}2^{-jχ}e^{tH_j(x)} ≤ R e^{2ε'j}e^{tH - tδj log 2} ≤ R e^{tH - (3a log 2/4)δj}`; geometric sum.
  The two representatives of level `k'` near `x` and `y`: a polygon with `≤ 2^{l+1}` steps, `join` of `Linked` at each vertex `z`; `H_{k'}(z) ≤ H_{k'}(x) + osc` by `StA2`(c), shifted form `StA2s`: `|h_{k+i}(z) - h_k(x)| ≤ ε'k` for `i ≤ l`. Cost `≤ 2^{l+1}R e^{tH - (a log 2/2)δk}`: the factor `(k+2)^{C'}` is absorbed by half of the exponent for `k ≥ Φ(1/δ)`.
  So `c₁ = min(1, a log 2/4)`: it depends on `a` only. `Φ(1/δ)` contains no `k₀`; `k ≥ k₀` is used to have (4.1) at the levels `≥ k`. `reach`: `join`-argument with `y` = a representative near `x + 2·2^{-k}e`.
  `route`: one depth `j = ⌈C(N+k₀) + Φ(1/δ)⌉`, with `(j+1)²Λ'2^{-j} ≤ w₀`; `≤ 2^jL + 1` steps, each `≤ Re^{ε'j}e^{Λj log 2 + bCj}`; then `join` at both ends. All together `≤ exp(C(N+k₀+|H|) + Φ(1/δ))`, `C` depends on `L`, `w₀`.
* **`StD2` ← `StA2`, `StB2`, `StB5` (inside `StD1`).** `y`, `ϑ` as in the statement. Representatives `v_{k'}(z)`, `k' = k + l` as above, along a segment on which `ϑ` covers `[ϑ(y) - 0.55·2^{-k}, ϑ(y) + 0.55·2^{-k}]` (for `|z|`: the radial one), joined by a path `Q ⊂ B(y,2^{-k})` of `D_t`-length `≤ L₀ := e^{ε₁k}2^{-kχ}e^{th_k(y)}`.
  A level `σ` is bad at `i ≥ k` if `Q` meets `ϑ = σ` first at `v` with `h_i(v) > h_k(y) + εk + (q(t) - 2δ_*)(i-k)log 2`; pick bad levels with distances `≥ 3·2^{-i}`: disjoint exits, each `≥ e^{-ε₂i}2^{-iχ}e^{th_i(v)}`, total `≤ L₀`. So the number is `≤ e^{(ε₁+ε₂)k - tεk}2^{2tδ_*(i-k)}e^{ε₂(i-k)}` and the measure of the bad levels at `i` is `≤ 6·2^{-i}·` this.
  With `bδ_* ≤ 1/8`, `ε₂ ≤ (log 2)/8`, `ε₁ + ε₂ ≤ aε/2` the sum over `i ≥ k` is `≤ 2^{-k}e^{-aεk/3}·C ≤ 2^{-k}/4`. For `s`: `|q(s) - q(t)| ≤ δ_*` if `|s-t| ≤ c₂`, `c₂ = c₂(a,b,Λ,d)` by `StB7`(a). `ε₂` is fixed, so its threshold is `CN + const`; `ε` only in `Φ(1/ε)`.
  Second clause: `ε = min(δ,δ_*)/8` in the first; levels `< k` by `StA2`(c) with `|v-x| ≤ (C₀+1)2^{-k}`; here `C₀` goes into `Φ`.
* **`StD3` ← `StA7`, `StD1`, `StD2`.** `c₁(D3) = min(c₁(D1)/2, δ_*/2)`. (a) `y_j`: `StD2` at `y = x + 2^{-j}e` with a radius `≤ κ2^{-j}/8`, so at the level `j + ⌈log₂(8/κ)⌉`; `C₀ = 8/κ` there, hence `Φ(1/δ+1/κ)`. From `y_{j+1}` to `y_j`: `≤ C/κ` steps of `StD1` `join` with balls of radius `≤ κ2^{-j}/8` between regular points of the same kind on the axis (data `(c₁δ, H+C, depth)`);
  cost `(C/κ)e^{t(H+C) - c₁(D1)c₁δj}`. The pieces for `i ≥ j` add up (geometric sum `≤ C/(c₁δ)`, absorbed by half of the exponent and `Φ(1/δ)`). `x` itself: `A7.toolkit`, concatenation, `|y_i - x| → 0`. (b) `L`, `w₀` are inside the event: one depth `j` with `2^{-j} ≤ w₀/(C(1+L))`, `StD2` at points of the route, `StD1` `join` between them; only `Φ` is claimed.
* **`StD4` ← `StB9`, `StB10`, `span_contract`, `reg_of_span`.** `StB9` with `T = T' = {t}`, round band `6,7`, buffer `5.5,8`, `η = pinA`, `V = {1/200 < |z| < 12}`, `ζ = 1`: `Joins … C_* 0` by `BandGood.same`. For `i₁ < i₂` with `i₂ - i₁ ≥ i₂/9`, `i₂ ≥ CN`: `StB10`(i) on `[i₁+1,i₂]`, finest level `i₂`, `κ = 1/2`, `C₁ = 9(d log A + 2)`, union over the pairs `(i₁,i₂)`: `Σ C(1+A^{i₂})^d e^{-C₁i₂/9} ≤ Ce^{-cN}`.
  At half of the levels the factor is `K'C_*/(1+K'C_*) ≤ e^{-1/(1+K'C_*)} ≤ e^{-c/K'}` (`K' ≥ 1`). With `A^{-i₂-1} < r₁/6 ≤ A^{-i₂}`-type rounding the balls about `x` and about `z_i(x)` are nested (`|z_i(x) - x| ≤ r_i/1000`), loss of a fixed number of levels, absorbed since `log(r₂/r₁) ≥ (1/8)log(1/r₁) ≥ CN/8`.
  `c₁(D4)` depends on `C_*` (so on `θ`, `R`), `A`, not on `ν`, `φ`, `ρ`. (b): `reg_of_span`; its hypothesis on `k₀` is `k₀ ≥ C(N + K'log M + K'log 1/u) + Φ(K')`.
* **`StD6` ← `StB9`, `StB10`, Lemma 1.2, `spans_of_levels`.** `w₀ = min(s₀(B10), 1/(1000d))`, `A₀ = max(A₀(B10), 2)`. Order: `w`, `A` → `C₁ = d log A + 1` → `C₆` from `pin_sum_all_points` (steps of `log s_i`: `t·|pin step| + Λ log A`), `C₅` from the same and `pin_change_tail` at the first level → `θ₅ = θ(C₄,C₅,C₆)` of `StD5` → `ζ = θ₅/(K₁R)` in `StB9` → the probability `p` of `StB10` for `κ = 1/32`, `C₁` → `B` of `StB9` for `p' = p/3`, `ps = p/3`
  → `M_* = M(K₁RB)` of `StD5`. The crossings of the list: `b_*` from `StB1` at the probability `p/3`; `lst` comes after `ps`, `M_*`: right, since the failure probability of the third test is prescribed and only `b_*` moves. (The number of failures of the three tests together: `≤ (1/32)·2n ≤ n/8`.) `G j` = the three tests at the level `j`. `n < n₀(ρ)`: `C ≥ e^{cn₀}`.
  `n = 0`: `I = ∅`. No circle: `p` depends on `K, w, A` only.
* **`StD7`(a) ← `StA6`(a), `StA5`, `StD1`, `StD2`.** Upper bound for `Z`: `StD1` `route` between two regular points near `∓e₁/4` (`StD2` with `k ≍ N`, so `H ≤ CN`) in the plateau: `Z ≤ e^{CN}`. Lower bound: a path from `x` to `y`, `Δ = y₁ - x₁ ≤ |x-y|`, has `(w·D)`-length `≥ D(x,y) ≥ e^{-CN}min(Δ,1)^{b₁}` and `Δ ≤ 2`, so `Z ≥ 2^{-P}e^{-CN}`. Displacement: for `Z`-near-optimal pairs `Δ^{P-b₁} ≥ e^{-2CN}`, `P - b₁ > 1`.
  Attained: near-optimal paths have weighted length `≤ e^{CN}`. The clearance `ζ₀` of their START `x` is `≥ e^{-C'N}`: if the path leaves the layer `{1-|z| < 2ζ₀}`, it costs `≥ (2ζ₀)^{-p}e^{-CN}ζ₀^{b₁}`; if it stays there, `≥ (2ζ₀)^{-p}e^{-CN}Δ^{b₁}`; both are `> e^{CN}` for `ζ₀ < e^{-C'N}`, since `p > b₁` and `Δ ≥ e^{-CN}`.
  Then `StA6`(a) with `m = e^{-CN}`: clearance along the whole path, also at its end. So the pairs are in a compact set; lsc and attained values (`StA6`(b)) give the minimum.
  `between`: a point of `γ` with first coordinate `< p_{-,1}` gives a pair with larger `Δ` and smaller length. Measurable: `{Z < c}` is `∃` path (`StA5`). (b): `(log Z)² ≤ C²N²` off `Ce^{-cN}`.
* **`StD8` ← `StD4`(a), `StD1`, `StD7`.** `N ≥ 1`, `E = CN` of `StD7`, `k ≥ C'N`, `x = γ(s)`, `L(x) := h_k`-cost of the exit from `x` to distance `2^{-k}`, `u = 2^{-k/2} ≤ e^{-2E}`. The weight has oscillation `≤ 2` in `B(x,u)` (clearance `e^{-E}`). (i) Both ends at distance `≥ u`: `ℓ = 2w(x)^{-1}∫w`, `K' = 4`, `StD4`(a) with `r₁ = 2^{-k}`, `r₂ = 2^{-2k/3} ≥ r₁^{7/8}`: `T(r₁) ≤ 2^{-kc₁/12}·2e^{E}·2^P`.
  (ii) `|x - p_-| < u`: by optimality `L(p_-,z) ≤ Z(Δ^P - (Δ-|z-p_-|)^P) ≤ P2^{P-1}e^{E}|z-p_-|` for every `z ∈ γ` with `z₁ < p_{+,1}` ((4.10); `Δ' = p_{+,1} - z₁ > 0`, else the pair `(p_-,z)` has `Δ` and is not longer). The part of `γ` between `x` and `p_-`, or, if it stays in `B(x,2^{-k})`, the part after `x` up to distance `2^{-k}`, is an exit of `x` of cost `≤ Ce^{E}·2·2^{-k/2}`. The other end likewise.
  In both cases exit cost `≤ e^{CE}2^{-c'k}`, `c' = min(c₁/12, 1/2)`; `StD1` `exit` with `ε = c'(log 2)/4`: `reg_of_exit` (`SkelDTest`) gives `δ₁ = c'/(4b)`, `H = 0`, depth `CN`. `δ₁` depends on `c₁(D4)`, `b` only: before `φ`.
* **`StD9` ← `StD7`, `StD8`, `stD7d`, Lemma 1.2, `StA4`(b), `StA5`.** `J₁ := ⌈(2/c)(4/v)²log(4#𝒪/p')⌉` trials with `c` of `stD7d` for `v/4`. Radii `2^{-k}`, distances `≥ C√J·2^{-k}` (`Sep.lemma12_balls`) inside `B(z₀,r₀)`: `2^{-k} ≥ c r₀ J^{-1}`-power, so `J, 2^k ≤ Φ(1/v)`. The field of the trial `(o,r)` in the frame `O` has the law of `nf S (.pin η)` (`A2.isPinnedField_pinO`; `η` need not be radial since the frame is turned too).
  `E_l = {Z_s > (1+v/4)Z_t}` is local in the closed trial ball by `StA4`(b) (`supp η ⊂ B`, `w` radial is not needed for this), `P(E_l) ≤ 1 - c(v/4)²`, so all fail with probability `≤ (1-c(v/4)²)^{J/2} ≤ p'/(4#𝒪)` (`trial_count`). Other data: `StD7`(a), `StD8` for `u ∈ {s,t}` with `N = C log(J#𝒪/p')`: `e^{CN} = (J#𝒪/p')^{C}`, a power of `1/v`: in `𝒯`.
  From the trial to `g = nf S ν`: `smoothAvg φ g (k+j)(O(o+rz)) = smoothAvg (φ∘O) (trial field) j z + m_{o,r}`, `r = 2^{-k}`, so `StD8` is used with the density `φ∘O` for the finitely many `O ∈ 𝒪`; margin `δ₁(D8)`, height `|q - δ₁|k log 2 + |m| ≤ F`; for the other parameter `δ₁(D9) = δ₁(D8)/2` and `|q(s) - q(t)| ≤ δ₁(D9)`. Units: `s_s/s_t = r^{χ(s)-χ(t)}e^{(s-t)m}`: `|log| ≤ |s-t|(√(2d)k + |m|) ≤ v/10`.
  The passage of an "off probability" statement from `nf S (.pin η)` to another field with the same law needs that the set is null-measurable for the law (`StA5`); the events of `StD7`, `StD8` are complements of projections of Borel sets.

**The order of the constants:** (i) the rates `c₁` of `StD1`, `StD4` and the margins come BEFORE `ν, φ, ρ`; (ii) `b₁` before the family, otherwise `StD7`(c) is a circle; (iii) `StD4` with free windows and `K' log M`; (iv) `StD7`(b) needs the measurability of `Z_t` (`StA5`), `stD7c_of` needs uniqueness of the law.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory TopologicalSpace Set Filter Topology
open PositiveQMetric StrongConfluence
open NonposCharge (Setup intDist intSetDist)
open scoped Distributions ENNReal NNReal

namespace ChargeContinuity.Skel.DSeam

variable {d : ℕ}

/-! ### `StC11` → the standing hypothesis -/

/-- **`StC11` gives `IsWork`** with `θ = 1`, in the units of Section 2, for every `β ∈ (0,√(2d))` with `inf_I (q + β) > 0` and all small `p₀`, `p₁`. -/
theorem exists_isWork [NeZero d] (h : StC11 d) (hd : 2 ≤ d) (K : NoiseKernel d) : ∃ ps : ℝ, 0 < ps ∧ ∀ (χ : ℝ → ℝ) (D : ℝ → Distr d → LSCMetric (Space d)) (a b β p₀ p₁ : ℝ), 0 < a → a ≤ b → 0 < p₀ → p₀ ≤ ps → 0 < p₁ → p₁ ≤ ps →
    IsFam K χ D → IsUnit2 K D (Icc a b) p₀ → 0 < β → β < √(2 * d) → (∃ κ : ℝ, 0 < κ ∧ ∀ t ∈ Icc a b, κ ≤ chg χ t + β) → ∃ R : ℝ, IsWork K χ D a b β 1 R p₀ p₁ := by
  obtain ⟨ps, h0, h1⟩ := h hd K
  refine ⟨ps, h0, fun χ D a b β p₀ p₁ ha hab hp₀ hp₀' hp₁ hp₁' hD hI hβ hβ' hq => ?_⟩
  obtain ⟨R, hR, hU⟩ := h1 χ D a b β p₀ p₁ ha hab hp₀ hp₀' hp₁ hp₁' hD hI hβ hβ' hq
  exact ⟨R, ha, hab, hD, hβ.le, hβ', hq, fun t ht => ⟨countable_singleton t, singleton_subset_iff.2 ht, one_pos, le_rfl, hR, hI.low t ht, hU t ht⟩⟩

/-! ### `StD7`(d) -/

/-- one-sided Chebyshev inequality -/
theorem cantelli {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {Y : Ω → ℝ} {σ u : ℝ} (hY : MemLp Y 2 P) (h0 : ∫ ω, Y ω ∂P = 0) (h2 : ∫ ω, Y ω ^ 2 ∂P ≤ σ) (hu : 0 < u) :
    u ^ 2 / (σ + u ^ 2) ≤ P.real {ω | Y ω ≤ u} := by
  have i1 : Integrable Y P := hY.integrable one_le_two
  have i2 : Integrable (fun ω => Y ω ^ 2) P := hY.integrable_sq
  have hσ : 0 ≤ σ := (integral_nonneg fun ω => sq_nonneg (Y ω)).trans h2
  have hs : 0 < σ + u ^ 2 := by positivity
  have hA : NullMeasurableSet {ω | Y ω ≤ u} P := nullMeasurableSet_le hY.1.aemeasurable aemeasurable_const
  set s := σ + u ^ 2 with hsd
  have i3 : Integrable ({ω | Y ω ≤ u}.indicator fun _ => (1 : ℝ)) P := (integrable_const 1).indicator₀ hA
  have hpt : ∀ ω, u - Y ω ≤ u / (2 * s) * (u ^ 2 - 2 * u * Y ω + Y ω ^ 2) + s / (2 * u) * {ω | Y ω ≤ u}.indicator (fun _ => (1 : ℝ)) ω := fun ω => by
    have e : u ^ 2 - 2 * u * Y ω + Y ω ^ 2 = (u - Y ω) ^ 2 := by ring
    rw [e]
    by_cases h : Y ω ≤ u
    · rw [indicator_of_mem (show ω ∈ {ω | Y ω ≤ u} from h), mul_one]
      have e2 : u / (2 * s) * (u - Y ω) ^ 2 + s / (2 * u) - (u - Y ω) = (u * (u - Y ω) - s) ^ 2 / (2 * s * u) := by field_simp; ring
      have : 0 ≤ (u * (u - Y ω) - s) ^ 2 / (2 * s * u) := by positivity
      linarith
    · rw [indicator_of_notMem (show ω ∉ {ω | Y ω ≤ u} from h), mul_zero, add_zero]
      have : 0 ≤ u / (2 * s) * (u - Y ω) ^ 2 := by positivity
      linarith [not_le.1 h]
  have i4 : Integrable (fun ω => u ^ 2 - 2 * u * Y ω + Y ω ^ 2) P := ((integrable_const _).sub (i1.const_mul _)).add i2
  have h3 := integral_mono ((integrable_const u).sub i1) ((i4.const_mul (u / (2 * s))).add (i3.const_mul (s / (2 * u)))) hpt
  have e4 : ∫ ω, (u ^ 2 - 2 * u * Y ω + Y ω ^ 2) ∂P = u ^ 2 + ∫ ω, Y ω ^ 2 ∂P := by
    have j1 : ∫ ω, (u ^ 2 - 2 * u * Y ω) ∂P = u ^ 2 := by rw [integral_sub (integrable_const _) (i1.const_mul _), integral_const_mul, h0]; simp
    rw [integral_add (f := fun ω => u ^ 2 - 2 * u * Y ω) ((integrable_const _).sub (i1.const_mul _)) i2, j1]
  simp only [Pi.sub_apply, Pi.add_apply] at h3
  rw [integral_sub (integrable_const _) i1, h0, integral_add (i4.const_mul _) (i3.const_mul _), integral_const_mul, integral_const_mul, e4, integral_indicator₀ hA] at h3
  simp only [integral_const, smul_eq_mul, mul_one, probReal_univ, one_mul, sub_zero, measureReal_restrict_apply_univ] at h3
  have h5 : u / (2 * s) * (u ^ 2 + ∫ ω, Y ω ^ 2 ∂P) ≤ u / 2 := by
    calc _ ≤ u / (2 * s) * s := by gcongr; linarith
      _ = u / 2 := by field_simp
  have h6 : u / 2 ≤ s / (2 * u) * P.real {ω | Y ω ≤ u} := by linarith
  rw [div_le_iff₀ hs]
  calc u ^ 2 = 2 * u * (u / 2) := by ring
    _ ≤ 2 * u * (s / (2 * u) * P.real {ω | Y ω ≤ u}) := by gcongr
    _ = P.real {ω | Y ω ≤ u} * s := by field_simp

section Scalar
variable [NeZero d]

/-- `0 < Z_t < ∞` almost surely -/
theorem ae_scalar {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {Z : Ω → ℝ≥0∞} {C c : ℝ} (hc : 0 < c) (h : ∀ N : ℝ, 1 ≤ N → Off P (C * Real.exp (-(c * N))) fun ω => ENNReal.ofReal (Real.exp (-(C * N))) ≤ Z ω ∧ Z ω ≤ ENNReal.ofReal (Real.exp (C * N))) : ∀ᵐ ω ∂P, 0 < Z ω ∧ Z ω < ∞ := by
  rw [ae_iff]
  refine le_antisymm (ge_of_tendsto (x := atTop) (f := fun N : ℕ => ENNReal.ofReal (C * Real.exp (-(c * N)))) ?_ (eventually_atTop.2 ⟨1, fun N hN => ?_⟩)) bot_le
  · have h1 : Tendsto (fun N : ℕ => C * Real.exp (-(c * N))) atTop (𝓝 (C * 0)) := (Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_natCast_atTop_atTop.const_mul_atTop hc)).const_mul C
    simpa using ENNReal.tendsto_ofReal h1
  · exact (h N (by exact_mod_cast hN)).mono fun ω hω => ⟨(ENNReal.ofReal_pos.2 (Real.exp_pos _)).trans_le hω.1, hω.2.trans_lt ENNReal.ofReal_lt_top⟩

/-- **`StD7`(d)**, from `StD7`(a), (b) and the units (4.11): `P(Z_s ≤ (1+v) Z_t) ≥ c v²`, `c = 1/(4(4C+1))` with the `C` of the second moment; for ALL `s, t ∈ I`. -/
theorem stD7d (h7 : StD7 d) (K : NoiseKernel d) : ∃ p₀ p₁ : ℝ, 0 < p₀ ∧ 0 < p₁ ∧ ∀ a b Λ : ℝ, ∃ b₁ : ℝ, 0 < b₁ ∧
    ∀ (w : Space d → ℝ) (Pw p : ℝ) (η : PinDensity (Space d)), IsCal b₁ w Pw p η →
    ∀ (χ : ℝ → ℝ) (D : ℝ → Distr d → LSCMetric (Space d)) (β θ R : ℝ), IsWork K χ D a b β θ R p₀ p₁ → (∀ t ∈ Icc a b, |χ t| ≤ Λ) → IsCalib K D w Pw η a b →
    ∃ c : ℝ, 0 < c ∧ ∀ {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} (S : Setup K P), ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, ∀ v : ℝ, 0 < v → v < 1 / 10 →
      ENNReal.ofReal (c * v ^ 2) ≤ P {ω | Zt (D s (nf S (.pin η) ω)).toExtMetric w Pw ≤ ENNReal.ofReal (1 + v) * Zt (D t (nf S (.pin η) ω)).toExtMetric w Pw} := by
  obtain ⟨p₀, p₁, hp₀, hp₁, h⟩ := h7 K
  refine ⟨p₀, p₁, hp₀, hp₁, fun a b Λ => ?_⟩
  obtain ⟨b₁, hb₁, h⟩ := h a b Λ
  refine ⟨b₁, hb₁, fun w Pw p η hw χ D β θ R hW hΛ hcal => ?_⟩
  obtain ⟨C, c, hC, hc, h⟩ := h w Pw p η hw χ D β θ R hW hΛ
  refine ⟨1 / (4 * (4 * C + 1)), by positivity, fun {Ω _ P} S s hs t ht v hv hv' => ?_⟩
  have := S.isProbabilityMeasure
  set Z : ℝ → Ω → ℝ≥0∞ := fun t ω => Zt (D t (nf S (.pin η) ω)).toExtMetric w Pw with hZ
  have hm : ∀ t ∈ Icc a b, MemLp (fun ω => Real.log (Z t ω).toReal) 2 P ∧ ∫ ω, Real.log (Z t ω).toReal ^ 2 ∂P ≤ C := fun t ht => by
    obtain ⟨-, h2, h3⟩ := h S t ht
    have m1 : AEStronglyMeasurable (fun ω => Real.log (Z t ω).toReal) P := (Real.measurable_log.comp_aemeasurable h2.ennreal_toReal).aestronglyMeasurable
    have m2 : Integrable (fun ω => Real.log (Z t ω).toReal ^ 2) P := ⟨m1.pow 2, by rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun ω => sq_nonneg _)]; exact h3.trans_lt ENNReal.ofReal_lt_top⟩
    refine ⟨(memLp_two_iff_integrable_sq m1).2 m2, ?_⟩
    rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun ω => sq_nonneg _) (m1.pow 2)]
    exact ENNReal.toReal_le_of_le_ofReal hC.le h3
  have ha : ∀ t ∈ Icc a b, ∀ᵐ ω ∂P, 0 < Z t ω ∧ Z t ω < ∞ := fun t ht => ae_scalar hc fun N hN => ((h S t ht).1 N hN).mono fun ω hω => ⟨hω.lower, hω.upper⟩
  obtain ⟨m1, m2⟩ := hm s hs
  obtain ⟨m3, m4⟩ := hm t ht
  have h0 : ∫ ω, (Real.log (Z s ω).toReal - Real.log (Z t ω).toReal) ∂P = 0 := by
    rw [integral_sub (m1.integrable one_le_two) (m3.integrable one_le_two), hcal s hs S, hcal t ht S, sub_zero]
  have h2 : ∫ ω, (Real.log (Z s ω).toReal - Real.log (Z t ω).toReal) ^ 2 ∂P ≤ 4 * C := by
    refine (integral_mono (m1.sub m3).integrable_sq ((m1.integrable_sq.const_mul 2).add (m3.integrable_sq.const_mul 2)) fun ω => ?_).trans ?_
    · simp only [Pi.add_apply, Pi.sub_apply]; nlinarith [sq_nonneg (Real.log (Z s ω).toReal + Real.log (Z t ω).toReal)]
    · simp only [Pi.add_apply]
      rw [integral_add (m1.integrable_sq.const_mul 2) (m3.integrable_sq.const_mul 2), integral_const_mul, integral_const_mul]; linarith
  have hu : 0 < Real.log (1 + v) := Real.log_pos (by linarith)
  have h3 := cantelli (m1.sub m3) h0 h2 hu
  have h4 : v / 2 ≤ Real.log (1 + v) := by
    refine le_trans ?_ (Real.one_sub_inv_le_log_of_pos (by linarith))
    rw [show 1 - (1 + v)⁻¹ = v / (1 + v) by field_simp; ring]; gcongr; linarith
  have h5 : Real.log (1 + v) ≤ 1 := (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)
  have h6 : 1 / (4 * (4 * C + 1)) * v ^ 2 ≤ Real.log (1 + v) ^ 2 / (4 * C + Real.log (1 + v) ^ 2) := by
    calc 1 / (4 * (4 * C + 1)) * v ^ 2 = (v / 2) ^ 2 / (4 * C + 1) := by field_simp; ring
      _ ≤ _ := by gcongr; nlinarith
  refine (ENNReal.ofReal_le_ofReal (h6.trans h3)).trans ?_
  rw [ofReal_measureReal]
  refine measure_mono_ae ?_
  filter_upwards [ha s hs, ha t ht] with ω h7 h8 h9
  have h9' : Real.log (Z s ω).toReal - Real.log (Z t ω).toReal ≤ Real.log (1 + v) := h9
  have z1 := ENNReal.toReal_pos h7.1.ne' h7.2.ne
  have z2 := ENNReal.toReal_pos h8.1.ne' h8.2.ne
  have h10 : (Z s ω).toReal ≤ (1 + v) * (Z t ω).toReal := by
    rw [← Real.log_le_log_iff z1 (by positivity), Real.log_mul (by linarith) z2.ne']; linarith
  change Z s ω ≤ ENNReal.ofReal (1 + v) * Z t ω
  rw [← ENNReal.ofReal_toReal h7.2.ne, ← ENNReal.ofReal_toReal h8.2.ne, ← ENNReal.ofReal_mul (by linarith)]
  exact ENNReal.ofReal_le_ofReal h10

/-! ### `StD7`(e) -/

/-- **`StD7`(e), (6.3), second part.** `lm < lp` are the first coordinates of any two points, for any parameter. A path in the ball from the level `lm + h₀` to the level `lp - h₀` with `h₀ ≤ v(lp - lm)/(4P)` has weighted length at least `(1-v) Z (lp - lm)^P`. Only `P ≥ 1` is used. -/
theorem stD7e {M : ExtMetric (Space d)} {w : Space d → ℝ} {Pw v h₀ lm lp : ℝ} (hP : 1 ≤ Pw) (hv0 : 0 ≤ v) (hv1 : v ≤ 1) (hl : lm < lp) (hh : h₀ ≤ v * (lp - lm) / (4 * Pw)) {π : ℝ → Space d} {α β : ℝ}
    (hπ : IsPath M π α β) (hm : MapsTo π (Icc α β) (Metric.ball 0 1)) (h1 : π α 0 = lm + h₀) (h2 : π β 0 = lp - h₀) :
    ENNReal.ofReal (1 - v) * (Zt M w Pw * ENNReal.ofReal ((lp - lm) ^ Pw)) ≤ wlen M w π α β := by
  have hP0 : 0 < Pw := by linarith
  have hΔ : 0 < lp - lm := sub_pos.2 hl
  have hx : v / (2 * Pw) ≤ 1 / 2 := by rw [div_le_div_iff₀ (by positivity) two_pos]; nlinarith
  have e1 : (1 + -(v / (2 * Pw))) * (lp - lm) ≤ π β 0 - π α 0 := by
    have : v * (lp - lm) / (4 * Pw) = v / (2 * Pw) * (lp - lm) / 2 := by field_simp; ring
    rw [h1, h2]; linarith
  have e2 : π α 0 < π β 0 := by have : 0 < (1 + -(v / (2 * Pw))) * (lp - lm) := mul_pos (by linarith) hΔ; linarith
  have e3 : 1 - v ≤ (1 + -(v / (2 * Pw))) ^ Pw := by
    refine le_trans ?_ (one_add_mul_self_le_rpow_one_add (by linarith) hP)
    have : Pw * -(v / (2 * Pw)) = -(v / 2) := by field_simp
    linarith
  have e4 : (1 - v) * (lp - lm) ^ Pw ≤ (π β 0 - π α 0) ^ Pw :=
    calc (1 - v) * (lp - lm) ^ Pw ≤ (1 + -(v / (2 * Pw))) ^ Pw * (lp - lm) ^ Pw := by gcongr
      _ = ((1 + -(v / (2 * Pw))) * (lp - lm)) ^ Pw := (Real.mul_rpow (by linarith) hΔ.le).symm
      _ ≤ _ := by gcongr; exact mul_nonneg (by linarith) hΔ.le
  have hab := hπ.curve.1
  calc ENNReal.ofReal (1 - v) * (Zt M w Pw * ENNReal.ofReal ((lp - lm) ^ Pw)) = Zt M w Pw * ENNReal.ofReal ((1 - v) * (lp - lm) ^ Pw) := by rw [ENNReal.ofReal_mul (by linarith)]; ring
    _ ≤ Zt M w Pw * ENNReal.ofReal ((π β 0 - π α 0) ^ Pw) := by gcongr
    _ ≤ wdist M w (Metric.ball 0 1) (π α) (π β) := Zt_mul_le M w Pw (hm (left_mem_Icc.2 hab)) (hm (right_mem_Icc.2 hab)) e2
    _ ≤ wlen M w π α β := A6.wdist_le hπ hm

end Scalar

end ChargeContinuity.Skel.DSeam
