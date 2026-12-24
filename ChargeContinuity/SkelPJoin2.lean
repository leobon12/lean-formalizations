import ChargeContinuity.SkelPJoin
import ChargeContinuity.SkelD
import ChargeContinuity.SkelD2
import PositiveQMetric.Field.AnnularBounded

/-!
# Derivations between the steps of Section 5 with the statements `StA6`, `StD1`, `StD4`, `StD6`

In Lean: `tests_for_D6` (`StP3` and `P(𝓗(b')) ≥ 1 - p` give the additional tests of `StD6`); `lower_on_domain`, `clearance` (`StD1`(a) and `StA6`(a) give the clearance `e^{-CN}` in `StP4`); `isDom_iff` (the word `IsDom`, written out); `isRun_of_isMin` (a minimizing path for `M_D` is a guarded path in the sense of `StD4` and `StD6`: this is where the weight is divided out).

**The other derivations, with the constants** (`g` is a work field; `IsWorkField.exists_nf` gives the form `nf S ν` of the D steps; the bound `|χ| ≤ Λ` on `I` asked by `StD1` is `StB7`(a)).

* **`StP2` ← `StP1`, `StB7`(a), `StB9`, `StB10`, `StD1`, Lemma 1.2.** `r_i = A^{-i}`, centres `z i p = Sep.site _ A (2n) i p` for `i ≤ 2n`, `z i p = p` for `i > 2n` (`StP1` asks `|z i p - p| ≤ r_i/1000` for all `i`). `StD1` for `D_t` and `D_s` with `N = κn`, `κ` small fixed: exits to `r_{2n}` cost `≥ e^{-CN} r_{2n}^{b₁}`, times the weight `≥ e^{-c₀δn}`, so `C₇ = 2b₁ log A + 2` (H3).
  `StP1` (proved: `P1.p1`) gives `η = η(A,C₇)`. `StB9` with `T = {t}`, `T' = {s}` and the coefficient `η/(8R)`, then `B' < ∞`, `b₀' > 0` for the failure probability `q` which `StB10` asks for the fraction `1/8`; the constants of `StB10` depend on `A` only, so there is no circle.
  `|log s_t/s_s| ≤ C|t-s|n ≤ 1` at the levels `≤ 2n` (`StB7`(a), `pin_sum_all_points`); weights vary by a factor `≤ 2` on `B(p,10r_{⌊n/2⌋})` since `10 r_{⌊n/2⌋} e^{c₀δn} ≤ 1/2`. So (H1) holds with `η` and `B = 8R(η + B'/b₀')`, (H2) with `C = 8R(η + B'/b₀')` (`StB9` for `s = t`, `StB10` on `[n/2,3n/4]`).
  (H4): `StD1` `reach`, `join` at `2^{-k} ≍ 10 r_{⌊n/2⌋}`, cost `≤ C e^{sH - c₁δk} e^{c₀δn} ≤ ζ/3` for `ζ = e^{-c₈δn}`; `k ≥ C(N+k₀) + Φ_{D1}(1/δ)` since `k₀ + Φ(1/δ) ≤ c₀δn` and `N = κn`. `L ≤ e^{c₀δn} ≤ e^{C₇n}`. `V` := the closed tube, compact, contains all these balls since `10r_{⌊n/2⌋} ≤ e^{-c₀δn}`.
  `C₀(L+ζ) ≤ C₀L + e^{-c₀δn}`, because `(c₈-c₀)δn ≥ log C₀` follows from `Φ ≥ (log C₀)/(c₈-c₀)·c₀`. For `n < n₀` the bound on the probability is `≥ 1`.
* **`StP4` ← `StA6`(a), `StB7`(a), `StD1`(a), `StD4`.** Clearance: `clearance` below, `(m/(1+M))^{1/(p-b₁)}` with `m = e^{-CN}`, `M = e^N`. For `x = P(q)` on `P*` take the ball `B(x,u)`, `u = e^{-C'N}`: inside `U`, `w/w(x) ∈ [1/2,2]` there, and both ends of `P` are outside since `|x - P(u)|, |x - P(v)| ≥ e^{-N}`.
  `isRun_of_isMin`: `K' = 8`, total length `≤ 2e^N` (`w ≥ 1`). `StD4`(b): margin `c₁/8`, depth `8C(N + N + log 2 + C'N) + Φ(8) ≤ C₁₀N` for `N ≥ 1`. For `s`: `|q(t) - q(s)| ≤ c₁/16` for `|t-s| ≤ c`, so `δ₀ = c₁/16`.
* **`StP5` ← `StD6`, `StP3`, `StP4` (clearance), `StB7`(a).** `StD6` with `C₄ = 2`, `K₁ = 8`, tests `tests_for_D6`, list `{(1/2,3), (1,2)}` for the arms; `p_* = ps`, `M_* = Ms`: the length `ℓ = 2w(x)⁻¹∫w ds` of `isRun_of_isMin` is at least the `D`-length on the bands, so the cap `Ms` serves the parent itself. `n = m`, `x = P(q)`; the ends of the WHOLE path `P` are at distance
  `≥ e^{-N} ≥ 9 A^{-⌈2m/3⌉}` for `m ≥ C₁₁N`; oscillation of `log w` on the balls `≤ e^{CN}A^{-2m/3} ≤ ε/(100C₀)`; `|log s_t/s_s| ≤ C|t-s|m ≤ ε/(100C₀)`. For one index `i ∈ [m,2m]` of `StD6`: `P(e)` is outside `B(z_i,3r_i)`, let `q₁` be the first exit, take the last visit to radius `r_i/2` before it (the parent) and in it a crossing `[s₁,s₂]` of `1 ≤ |·| ≤ 2`.
  `l ≤ w(x)M_*s_i`, `l' ≥ ½w(x)b_*s_i`, so `c_* = b_*/(2M_*)`, and `l ≥ l' ≥ ½b_*e^{-C₅m}`; `M_E(P(s₁),P(s₂)) ≤ b'e^{κ}e^{ε/(50C₀)} l' ≤ (b'+ε/6) l'` because `b' ≤ C₀`.
* **`StP6` ← `StP2`, `StP4`, `StP5`, `StD1`, `StA6`.** `N = ⌊a'n⌋`, `n_j = ⌊n/L^j⌋`. If `|x-y| ≤ 4e^{-N}`: `x' = y' = x`. Else `x' = P(u')`, `y' = P(v')` for `P*`. (5.8) for `j = 0` on every `[q,e] ⊆ [u',v']`: `StP2` with `δ = δ₀`, `H = 0`, `k₀ = C₁₀N`, allowed since `C₁₀a' + small ≤ c₀δ₀`: error `e^{-κn}`, `κ ≤ c₀δ₀`, coefficient `C₀ ≤ b' + ε/3 + C₀`.
  `j-1 → j`: `improve_of_P5` with `m = n_j`, `l₀ = e^{-C₁₃m}`, `e₀ = e^{-κn_{j-1}}`, `e₁ = e^{-κm}`, `ρ = 4A^{-m}`; `near` is `StD1` `join` between points of `P*` (`StP4`); `herr` is `2e^{-κn_{j-1}} ≤ (c_*ε/6)e^{-C₁₃m}`, true for `κL > 2C₁₃+2` and `m ≥ C(1+log 1/ε)`.
  `J ≤ C(1+log 1/ε)` with `C₀(1-c_*/2)^J ≤ ε/6`; `a' = cL^{-J}` is a power of `ε`, `Λ = 1/a'`; the failure `Σ_j Ce^{-cn_j} + Ce^{-cN} ≤ C e^{-c a'n/2}` for `n ≥ Φ(1/ε)`. At the end `M_E ≤ (b'+ε/2)M_D + e^{-κn_J}`.
* **`StP7`(a) ← `StP6` (with `ε/2`), `StB9`, `StB10`, `StD1`.** If `|x-y| ≤ e^{-λn/8}`: `StD1` `join`. Else the bands with radii between `e^{-λn/2}` and `e^{-λn/4}` about `x` and `y`; at least `cλn` of them join two `E`-arms at cost `C(ℓ+ℓ')`; the cheapest arm of the path from `StP6` costs `≤ C M_E(x',y')/(λn)`; the exit of `x` costs `≤ C e^{sH-cδλn}` (`StD1` `reach`). Total coefficient `(b'+ε/2)(1+C/(λn)) ≤ b'+ε` for `n ≥ Φ(1/ε)`.
* **`StP7`(b) ← `StP2`, `StP4`, `StB9`, `StB10`, `StD1`.** `N = ⌊cn⌋`, `P2` on `P*` as in `StP6` for `j = 0`, then the end points as in (a). `C₀(P7) = 2C₀(P2)`. (`StP2` on the whole path does not work for small `δ`.)
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory TopologicalSpace Set Filter Topology
open PositiveQMetric StrongConfluence
open NonposCharge (Setup intDist intSetDist)
open HigherDimLQGMetric (ann)
open scoped Distributions ENNReal NNReal

namespace ChargeContinuity.Skel.PJoin

variable {d : ℕ}

/-! ### `StP3` → `StD6` → `StP5` -/

/-- **The tests of `StD6`**: `𝓗(b')` at the site `(z, A^{-i})`, for the field pinned there. -/
theorem tests_for_D6 [NeZero d] {K : NoiseKernel d} (h3 : StP3 K) {χ : ℝ → ℝ} {D : ℝ → Distr d → LSCMetric (Space d)} (hD : IsFam K χ D) {t s M b' p A : ℝ} (ht : 0 < t) (hs : 0 < s) (hA : 2 ≤ A) (hH : HProb K D t s M b' p)
    {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} (S : Setup K μ) (z : Space d) (i : ℕ) :
    Sep.Loc μ (restrictionSigma S.h (ann z (1 / 200 * rad A i) (12 * rad A i))) {ω | HTest (D t (pinF (pinA d) (S.h ω) z (rad A i))).toExtMetric (D s (pinF (pinA d) (S.h ω) z (rad A i))).toExtMetric M b'} ∧
      μ {ω | HTest (D t (pinF (pinA d) (S.h ω) z (rad A i))).toExtMetric (D s (pinF (pinA d) (S.h ω) z (rad A i))).toExtMetric M b'}ᶜ ≤ ENNReal.ofReal p := by
  have hr : 0 < rad A i := by unfold rad; positivity
  obtain ⟨h1, h2, -⟩ := h3 χ D hD s t hs ht S S.h (Or.inl rfl) z (rad A i) hr
  refine ⟨?_, (h2 S M b').trans_le (hH S)⟩
  obtain ⟨F, hF, hF'⟩ := h1 M b'
  refine ⟨F, restrictionSigma_mono S.h (fun x hx => ?_) F hF, hF'⟩
  rw [oband_round] at hx
  constructor <;> linarith [hx.1, hx.2]

/-! ### `StA6`, `StD1` → `StP4` -/

/-- `r^{1/k} = e^{-(E+N+1)/k}`-type bound: the clearance of `StA6`(a) for `m = e^{-E}`, `M = e^N` -/
theorem clearance {c₁ ζ E N k : ℝ} (hc₁ : 0 < c₁) (hk : 0 < k) (hE : 0 ≤ E) (hN : 0 ≤ N) (hζ : Real.exp (-((E + N + 1) / k)) ≤ ζ) :
    c₁ * Real.exp (-((E + N + 1) / k)) ≤ c₁ * min ζ (min 1 ((Real.exp (-E) / (1 + Real.exp N)) ^ (1 / k))) := by
  refine mul_le_mul_of_nonneg_left (le_min hζ (le_min (Real.exp_le_one_iff.2 (neg_nonpos.2 (by positivity))) ?_)) hc₁.le
  have h1 : 1 + Real.exp N ≤ Real.exp (N + 1) := by
    rw [Real.exp_add]
    nlinarith [Real.add_one_le_exp (1 : ℝ), Real.one_le_exp hN, Real.exp_pos N]
  have h2 : Real.exp (-(E + N + 1)) ≤ Real.exp (-E) / (1 + Real.exp N) := by
    rw [le_div_iff₀ (by positivity)]
    calc Real.exp (-(E + N + 1)) * (1 + Real.exp N) ≤ Real.exp (-(E + N + 1)) * Real.exp (N + 1) := mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le
      _ = Real.exp (-E) := by rw [← Real.exp_add]; congr 1; ring
  calc Real.exp (-((E + N + 1) / k)) = Real.exp (-(E + N + 1)) ^ (1 / k) := by rw [← Real.exp_mul]; congr 1; ring
    _ ≤ _ := Real.rpow_le_rpow (Real.exp_pos _).le h2 (by positivity)

/-- `StD1`(a) gives the lower bound which `StA6` asks, if the closure of `U` is in the region -/
theorem lower_on_domain {M : LSCMetric (Space d)} {φ : PinDensity (Space d)} {g : Distr d} {χ : ℝ → ℝ} {t b₁ c₁ ρ L w₀ C N : ℝ} {Φ : ℝ → ℝ} (h : LocEv M.toExtMetric φ g χ t b₁ c₁ ρ L w₀ C N Φ) {U : Set (Space d)} (hU : closure U ⊆ Metric.closedBall 0 ρ) :
    ∀ x ∈ closure U, ∀ y ∈ closure U, ENNReal.ofReal (Real.exp (-(C * N)) * min ‖x - y‖ 1 ^ b₁) ≤ M (x, y) := fun x hx y hy => h.low x (hU hx) y (hU hy)

/-- the word `IsDom`, written out -/
theorem isDom_iff {U : Set (Space d)} : IsDom U ↔ (∃ (c : Space d) (R : ℝ), 0 < R ∧ U = Metric.ball c R) ∨ ∃ (c : Space d) (a b : ℝ), 0 < a ∧ a < b ∧ U = ann c a b := by
  refine or_congr Iff.rfl ⟨?_, ?_⟩
  · rintro ⟨z, r, a, b, hr, ha, hab, rfl⟩
    exact ⟨z, r * a, r * b, by positivity, mul_lt_mul_of_pos_left hab hr, oband_round z r a b⟩
  · rintro ⟨c, a, b, ha, hab, rfl⟩
    exact ⟨c, 1, a, b, one_pos, ha, hab, by rw [oband_round, one_mul, one_mul]⟩

/-! ### Minimizing paths are guarded paths: `StD4`, `StD6` → `StP4`, `StP5` -/

/-- **The weight is divided out.** `P` minimizes `M_D = (w·D)(·,·;U)`; `G ⊆ F ⊆ U` and `w ∈ [λ/2, 2λ]` on `F`. With `ℓ(q) = (2/λ) ∫_{P[u,q]} w ds_D`: on arcs in `G` it is at least the `D`-length, and between contacts with `G` it is at most `8` times the cost in `F`. The path may leave `F` between the contacts, and `w` is arbitrary there.
Used with `G = F = B(x,r)` (`StD4`) and `G`, `F` = a band and its buffer (`StD6`), `λ = w(x)`. The two hypotheses about `wlen` are `StA7` and `StA6`(b): additivity, and comparison of the weighted length of an arc in `F` with its length. -/
theorem isRun_of_isMin {D : ExtMetric (Space d)} {w : Space d → ℝ} {U G F : Set (Space d)} {P : ℝ → Space d} {len : ℝ → ℝ} {u v lam : ℝ} (hP : IsMin D w U P u v) (hcont : ContinuousOn P (Icc u v)) (hlam : 0 < lam) (hGF : G ⊆ F)
    (hlen : ∀ q e, u ≤ q → q ≤ e → e ≤ v → len q ≤ len e ∧ wlen D w P q e = ENNReal.ofReal (len e - len q))
    (hsub : ∀ q e, u ≤ q → q ≤ e → e ≤ v → wlen D w P q e = wdist D w U (P q) (P e))
    (hlow : ∀ q e, u ≤ q → q ≤ e → e ≤ v → MapsTo P (Icc q e) F → ENNReal.ofReal (lam / 2) * D.len P q e ≤ wlen D w P q e)
    (hupp : ∀ x y, wdist D w U x y ≤ ENNReal.ofReal (2 * lam) * intDist D F x y) :
    IsRun D G F 8 P (fun q => 2 / lam * len q) u v where
  le := hP.curve.1
  cont := hcont
  mono := fun q hq e he hqe => mul_le_mul_of_nonneg_left (hlen q e hq.1 hqe he.2).1 (by positivity)
  arc := fun q e hq hqe he hm => by
    refine ⟨hP.toIsPath.sub hq hqe he, ?_⟩
    have h1 := hlow q e hq hqe he (hm.mono_right hGF)
    rw [(hlen q e hq hqe he).2] at h1
    have h2 := mul_le_mul_right h1 (ENNReal.ofReal (2 / lam))
    rwa [← mul_assoc, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity), show 2 / lam * (lam / 2) = 1 by field_simp, ENNReal.ofReal_one, one_mul, mul_sub] at h2
  cmp := fun q e hq hqe he _ _ => by
    have h1 := hupp (P q) (P e)
    rw [← hsub q e hq hqe he, (hlen q e hq hqe he).2] at h1
    have h2 := mul_le_mul_right h1 (ENNReal.ofReal (2 / lam))
    rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity), mul_sub, show 2 / lam * (2 * lam) = 4 by field_simp; norm_num] at h2
    exact h2.trans (by gcongr; norm_num)

end ChargeContinuity.Skel.PJoin
