import ChargeContinuity.SkelRDef

/-!
# The statements `StR5` to `StR9` (Section 7): exact statements

`StXX d` is the statement of step XX; the proofs of `StR5`, `StR6` are in `R5.lean`, `R6.lean`, those of `StR7a`, `StR7b` in `SkelRCount.lean`; `StR8` is `Close.prop7_1`, `StR9` is `Close.thm7_2`, both in `Proofs.lean`. `StR1` to `StR4`: `SkelR.lean`.

* `StR5`: `sel` is a function of the OUTPUT field, so all `Z` with the same output `h'` get the same path. It is right almost surely for the law of `h`; the laws of `h + f_Z` are absolutely continuous, so it is right there too.
* `StR6` has any selection `sel`, any class `Rc` and any end points `X`, `Y` which the shifts do not change: everything it needs is in `AZ`.
* `SkelRCount` has two parts without any metric: `StR7a` (Cameron–Martin and Hölder), `StR7b` (finite sets), the latter with `w ≤ 2k`.
* `StR8`, `StR9`: the hypothesis is a statement about probabilities, one for each coefficient; no event is carried from step to step.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory TopologicalSpace Set Filter Topology
open PositiveQMetric StrongConfluence
open NonposCharge (Setup intDist intSetDist)
open HigherDimLQGMetric (IsCMBounded)
open scoped Distributions ENNReal NNReal

namespace ChargeContinuity.Skel

/-- **`StR5` The predicates `A_Z`.** For Borel end points `X`, `Y` with values in the collars there is a map `sel` from fields to paths on `[0,1]` which for almost every field `g`, for the LAW of `h`, is a `D_0^g`-geodesic from `X` to `Y`, if `D_0^g(X,Y) < ∞` (the law, not only almost every `ω`: then it holds also at `h + f_Z`, whose law is absolutely continuous, without measurability of `sel`);
and for all numbers `q` with the parameters `t`, `s`, all data of the class and every labelled set `Z`, the set of fields `g` with `A_Z(g)` is null-measurable for the law of `h`. -/
def StR5 (d : ℕ) [NeZero d] : Prop := RNode d fun K χ D a b φ w₀ => ∀ t ∈ Icc a b, ∀ s ∈ Icc a b, ∀ X Y : Distr d → Space d, Measurable X → Measurable Y → (∀ g, Collars (X g) (Y g)) →
  ∀ {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} (S : Setup K μ), ∃ sel : Distr d → ℝ → Space d,
    (∀ᵐ g ∂μ.map S.h, wdist (dz D t g) w₀ (annA d) (X g) (Y g) ≠ ∞ → IsMin (dz D t g) w₀ (annA d) (sel g) 0 1 ∧ sel g 0 = X g ∧ sel g 1 = Y g) ∧
    ∀ (q : Cnt), q.t = t → q.s = s → ∀ (δ H k₀ : ℝ) (Z : Finset (Space d × C(Space d, ℝ))),
      NullMeasurableSet {g : Distr d | AZ q D w₀ (fun g => clsR φ g (chg χ t) δ H k₀) X Y sel Z g} (μ.map S.h)

open Classical in
/-- **`StR6` Common output, (7.10)**, deterministic on an event of probability one. `cen` are the centres of a bin (distances `> 24r`). At the output field `h' = h(ω)` let `𝒵` be any finite family of labelled sets `Z` with at most `k` elements, centres in `cen` and shifts with support in `1/20 < |x| < 1`, such that `A_Z(h' - f_Z)` holds for each.
Then the centres of all `Z ∈ 𝒵` together are at most `(2 + C₀C₆/(v b_v)) k` points. Hypotheses on the numbers: `1 + 24v ≤ c' ≤ C₀`, `ΓU₀ ≤ v b_v u`, `ε ≤ v b_v u`, `C₆ku ≤ U₀`.
(If `j₀` centres are outside `Z₀`: `10v·b_vu·j₀ ≤ ΓU₀ + C₀C₆ku + (j₀+1)ε`, so `j₀ ≤ 1 + C₀C₆k/(9v b_v)`.) -/
def StR6 (d : ℕ) [NeZero d] : Prop := RNode d fun K _χ D a b _φ w₀ => ∀ (q : Cnt) (C₀ : ℝ), q.t ∈ Icc a b → q.s ∈ Icc a b → 0 < q.v → q.v < 1 / 100 → 0 < q.bv → 0 < q.r → 12 * q.r ≤ 1 / 20 → 0 < q.u → 1 ≤ q.k → 0 ≤ q.U₀ →
    0 ≤ q.g₀ → 0 ≤ q.C₆ → 1 + 24 * q.v ≤ q.c' → q.c' ≤ C₀ → 0 ≤ q.Γ → q.Γ * q.U₀ ≤ q.v * q.bv * q.u → 0 ≤ q.ε → q.ε ≤ q.v * q.bv * q.u → q.C₆ * q.k * q.u ≤ q.U₀ →
  ∀ (Rc : Distr d → Set (Space d)) (X Y : Distr d → Space d) (sel : Distr d → ℝ → Space d) (cen : Finset (Space d)),
    (∀ g (f : C(Space d, ℝ)), (∀ x, f x ≠ 0 → 6 / 5 < ‖x‖ ∧ ‖x‖ < 9 / 5) → X (addF g f) = X g ∧ Y (addF g f) = Y g) →
    (∀ z ∈ cen, 139 / 100 ≤ ‖z‖ ∧ ‖z‖ ≤ 161 / 100) → (∀ z ∈ cen, ∀ z' ∈ cen, z ≠ z' → 24 * q.r < ‖z - z'‖) →
    ∀ {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} (S : Setup K μ), ∀ᵐ ω ∂μ, ∀ 𝒵 : Finset (Finset (Space d × C(Space d, ℝ))),
      (∀ Z ∈ 𝒵, Z.card ≤ q.k ∧ (∀ p ∈ Z, p.1 ∈ cen ∧ ∀ x, p.2 x ≠ 0 → 1 / 20 < ‖x‖ ∧ ‖x‖ < 1) ∧ AZ q D w₀ Rc X Y sel Z (addF (S.h ω) (-(fsum Z q.r)))) →
        ((𝒵.biUnion fun Z => Z.image Prod.fst).card : ℝ) ≤ (2 + C₀ * q.C₆ / (q.v * q.bv)) * q.k

open Classical in
/-- **`StR7a` Counting, the Gaussian part, (7.11), (7.13).** `𝒵` a finite index set, `A_i` null-measurable sets of fields, `F_i` continuous functions which vanish on the unit sphere, with Cameron–Martin norm `≤ M`. If almost surely at most `B` of the indices have `h - F_i ∈ A_i`, then
`Σ P(h ∈ A_i) ≤ exp(ζM²/(2(1-ζ))) |𝒵|^{1-ζ} B^ζ`. (Used with `𝒵` = the sets `Z` with `m` elements, `F_Z = f_Z`, `M = kM_v`.) -/
def StR7a (d : ℕ) [NeZero d] : Prop := ∀ (K : NoiseKernel d) {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} (S : Setup K μ) {ι : Type} (𝒵 : Finset ι) (A : ι → Set (Distr d)) (F : ι → C(Space d, ℝ)) (M B ζ : ℝ),
  (∀ i ∈ 𝒵, NullMeasurableSet (A i) (μ.map S.h)) → (∀ i ∈ 𝒵, ∀ x, ‖x‖ = 1 → F i x = 0) → (∀ i ∈ 𝒵, IsCMBounded (F i) M) → 0 < ζ → ζ < 1 → 0 ≤ B →
    (∀ᵐ ω ∂μ, ((𝒵.filter fun i => addF (S.h ω) (-(F i)) ∈ A i).card : ℝ) ≤ B) →
      ∑ i ∈ 𝒵, μ.real {ω | S.h ω ∈ A i} ≤ Real.exp (ζ * M ^ 2 / (2 * (1 - ζ))) * (𝒵.card : ℝ) ^ (1 - ζ) * B ^ ζ

open Classical in
/-- **`StR7b` Counting, the finite part, (7.12).** `𝒩` a finite set, `𝒜` a predicate on its subsets, `k ≤ |𝒩|`, `0 < w ≤ 2k`, `w ≤ |𝒩| u`. If at least half of the `k`-subsets of `𝒩` contain a set `Z` with `𝒜` and at least `m₀` elements, then `Σ_{m=m₀}^k u^m #{Z ⊆ 𝒩 : |Z| = m, 𝒜 Z} ≥ ½ (w/(2k))^k`. -/
def StR7b : Prop := ∀ {ι : Type} (𝒩 : Finset ι) (𝒜 : Finset ι → Prop) (k m₀ : ℕ) (u w : ℝ), 1 ≤ k → k ≤ 𝒩.card → 0 ≤ u → 0 < w → w ≤ 2 * k → w ≤ 𝒩.card * u →
  𝒩.card.choose k ≤ 2 * ((𝒩.powersetCard k).filter fun 𝒮 => ∃ Z ⊆ 𝒮, m₀ ≤ Z.card ∧ 𝒜 Z).card →
    (w / (2 * k)) ^ k / 2 ≤ ∑ m ∈ Finset.Icc m₀ k, u ^ m * ((𝒩.powersetCard m).filter 𝒜).card

/-- **`StR8` Proposition 7.1.** Given the cap `M`, the confidence `p`, and `C₀ ≥ 1` there is `Φ ∈ 𝒯`: for `0 < v < 1/100`, `Y = Φ(1/v)`, all `t, s ∈ I` with `|t-s| ≤ 1/Y` and all `c'` with `1 + 24v ≤ c' ≤ C₀`:
if `𝓖(c')`, for the class with data `(1/Y,Y,Y)`, the error `1/Y` and the cost cap `2(M+1)`, has probability `≥ 1 - p/4`, then `𝓗(c' - 1/Y)` has probability `≥ 1 - p`. (`g_v = ε_v = 1/Y`; `Y ≥ 1/v`, so `c' - g_v ≥ 1`.) -/
def StR8 (d : ℕ) [NeZero d] : Prop := RNode d fun K χ D a b φ w₀ => ∀ M p C₀ : ℝ, 1 ≤ M → 0 < p → 1 ≤ C₀ → ∃ Φ : ℝ → ℝ, A1.InT Φ ∧ (∀ x, 1 ≤ x → x ≤ Φ x) ∧
  ∀ v : ℝ, 0 < v → v < 1 / 100 → ∀ t ∈ Icc a b, ∀ s ∈ Icc a b, |t - s| ≤ 1 / Φ (1 / v) → ∀ c' : ℝ, 1 + 24 * v ≤ c' → c' ≤ C₀ →
    (∀ {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} (S : Setup K μ), Off μ (p / 4) fun ω =>
      GTest (dz D t (S.h ω)) (dz D s (S.h ω)) w₀ (clsR φ (S.h ω) (chg χ t) (1 / Φ (1 / v)) (Φ (1 / v)) (Φ (1 / v))) c' (1 / Φ (1 / v)) (2 * (M + 1))) →
    HProb K D t s M (c' - 1 / Φ (1 / v)) p

/-- **`StR9` Theorem 7.2.** For every cap `M` and confidence `p > 0` there is `Φ ∈ 𝒯` with: `|t-s| ≤ 1/Φ(1/ε)` implies `P(𝓗(1+ε)) ≥ 1 - p` for the ordered pair `(t,s)`, so also for `(s,t)`. The family is calibrated (`E log Z_t = 0`); no weight `w₀` and no density `φ` occur. The users (`StS1`, `StS2`) take the constants `M_*`, `p_*` of `StP6`, `StP7` for `M`, `p`. -/
def StR9 (d : ℕ) [NeZero d] : Prop := ∀ K : NoiseKernel d, ∃ p₀ p₁ : ℝ, 0 < p₀ ∧ 0 < p₁ ∧ ∀ (χ : ℝ → ℝ) (a b : ℝ), ∃ b₀ : ℝ, ∀ (D : ℝ → Distr d → LSCMetric (Space d)) (β θ R : ℝ), IsWork K χ D a b β θ R p₀ p₁ →
  ∀ (wB : Space d → ℝ) (Pw pw : ℝ) (η : PinDensity (Space d)), IsCal b₀ wB Pw pw η → IsCalib K D wB Pw η a b →
    ∀ M p : ℝ, 0 < p → ∃ Φ : ℝ → ℝ, A1.InT Φ ∧ ∀ ε : ℝ, 0 < ε → ε < 1 / 4 → ∀ t ∈ Icc a b, ∀ s ∈ Icc a b, |t - s| ≤ 1 / Φ (1 / ε) → HProb K D t s M (1 + ε) p

end ChargeContinuity.Skel
