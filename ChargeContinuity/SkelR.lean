import ChargeContinuity.SkelRDef

/-!
# The statements `StR1` to `StR4` (Section 7: improvement of the coefficient): exact statements

`StXX d` is the statement of step XX; its proof is in the file `XX.lean`. `StR5` to `StR9`: `SkelR2.lean`. The derivations between the steps are in `SkelRJoin*.lean`, with the propositions as hypotheses.

`D = D_t`, `E = D_s` for one ordered pair `(t,s)`; every statement holds for all `t, s ∈ I`, so also for the reversed pair. The field is `S.h` with the pin `pinA d` at `(0,1)`: `dz D t (S.h ω)`; after the shift by `f`: `dm D t (S.h ω) f`.

**Remarks on the form of the statements.**
* The cap of the test, `M`, the confidence `p` and the bound `C₀` are free numbers, chosen before the other constants. So `StR8`, `StR9` need no reference to the constants `M_*`, `p_*` of `StD6` and `StP7`.
* A number which depends on `v` and which may be made smaller (`b_v`, `1/lam`, `g_v`, `ε_v`, the class `𝓡_v`) is written as `1/Φ(1/v)` or `Φ(1/v)` with one `Φ ∈ 𝒯`.
* The unit of `E` at a site does not occur: `IsLab` is stated in the original metrics with the factor `1 + 14v`.
* `StR2b`: the class `𝓡_v` contains all contacts of the shifted geodesics (page 36, "Specify now the class").
* `StR3`: the distance in "legal" is `2ρ_n = 2A^{-⌊n/2⌋}`, which is what `StR4` uses; the number `ν` is inside the proof.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory TopologicalSpace Set Filter Topology
open PositiveQMetric StrongConfluence
open NonposCharge (Setup intDist intSetDist)
open scoped Distributions ENNReal NNReal

namespace ChargeContinuity.Skel

/-- **`StR1` Reduction to finitely many pairs, (7.1), (7.2), (7.9).** Given the cap `M` and the allowance `p` there are fixed `d₁ > 0`, data `(δ,H,k₀)` and `τ₁ > 0`; then for every exponent `Bx` fixed `D₂`, `C`, `n₀`; then for `n ≥ n₀` and `|t-s| ≤ τ₁` at most `C 2^{D₂n}` pairs of Borel functions `X_j`, `Y_j` of the field,
with values in the two collars, which do not change if the field is changed by a function with support in `1.2 < |x| < 1.8`. Off probability `p`, for ALL `b' ≥ 0` at once: if `𝓗(b')` fails, then for some `j` the points `x = X_j`, `y = Y_j` are regular at `t` with the data `(δ,H,k₀)`, `d₁ ≤ D_0(x,y) ≤ M+1`, and `b' D_0(x,y) ≤ E_0(x,y) + (1+b')2^{-Bx·n}`.
(A cube without a regular point has some value of `X_j`; then `X_j` is not in the class. The end points of the failing crossing are replaced by the points of their cubes at total cost `≤ 2^{-Bx·n}` in `D_0` and `E_0`; the crossing may run from `|x| = 2` to `|x| = 1`, but `D_0`, `E_0` are symmetric.) -/
def StR1 (d : ℕ) [NeZero d] : Prop := RNode d fun K χ D a b φ w₀ => ∀ M p : ℝ, 1 ≤ M → 0 < p → ∃ d₁ δ H k₀ τ₁ : ℝ, 0 < d₁ ∧ 0 < δ ∧ 0 < τ₁ ∧ ∀ Bx : ℝ, 0 ≤ Bx → ∃ (D₂ C : ℝ) (n₀ : ℕ), 0 ≤ D₂ ∧ 0 < C ∧
  ∀ n : ℕ, n₀ ≤ n → ∀ t ∈ Icc a b, ∀ s ∈ Icc a b, |t - s| ≤ τ₁ → ∀ {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} (S : Setup K μ),
    ∃ (m : ℕ) (X Y : Fin m → Distr d → Space d), (m : ℝ) ≤ C * (2 : ℝ) ^ (D₂ * n) ∧ (∀ j, Measurable (X j) ∧ Measurable (Y j)) ∧ (∀ j g, Collars (X j g) (Y j g)) ∧
      (∀ j g (f : C(Space d, ℝ)), (∀ x, f x ≠ 0 → 6 / 5 < ‖x‖ ∧ ‖x‖ < 9 / 5) → X j (addF g f) = X j g ∧ Y j (addF g f) = Y j g) ∧
      Off μ p fun ω => ∀ b' : ℝ, 0 ≤ b' → ¬ HTest (dz D t (S.h ω)) (dz D s (S.h ω)) M b' →
        ∃ j, X j (S.h ω) ∈ clsR φ (S.h ω) (chg χ t) δ H k₀ ∧ Y j (S.h ω) ∈ clsR φ (S.h ω) (chg χ t) δ H k₀ ∧
          ENNReal.ofReal d₁ ≤ wdist (dz D t (S.h ω)) w₀ (annA d) (X j (S.h ω)) (Y j (S.h ω)) ∧ wdist (dz D t (S.h ω)) w₀ (annA d) (X j (S.h ω)) (Y j (S.h ω)) ≤ ENNReal.ofReal (M + 1) ∧
          ENNReal.ofReal b' * wdist (dz D t (S.h ω)) w₀ (annA d) (X j (S.h ω)) (Y j (S.h ω)) ≤
            wdist (dz D s (S.h ω)) w₀ (annA d) (X j (S.h ω)) (Y j (S.h ω)) + ENNReal.ofReal ((1 + b') * (2 : ℝ) ^ (-(Bx * n)))

/-- **`StR2` Supply of sites, (7.4), (7.5).** Given `U₀`, `p` there are fixed `A`, `B₁`, `θ'`, `D₃`, `c₁`, `C`, `c`, `A₀`, `a₀`, `g₀`, `n₀` and `Φ ∈ 𝒯`; for each `n ≥ n₀` a deterministic list of at most `C(1+n)²` bins. For `0 < v < 1/100`, `Y = Φ(1/v)`, `|t-s| ≤ 1/Y`, `|t-s| n ≤ cv` there is a list `𝓛` of at most `Y` shifts
with weights in `[1/Y,Y]` and Cameron–Martin norms `≤ Y`, and off probability `p + Ce^{-cn}`: for every `D_0`-geodesic `P` of cost `≤ U₀` between the two collars some bin contains a set `𝒩` of supplied sites with `|𝒩| u ≥ c₁(1+n)^{-2}`, each with a label of `𝓛`; here `b_v = 1/Y`.
The list may depend on `t`, `s`, and it does not depend on the path. -/
def StR2 (d : ℕ) [NeZero d] : Prop := RNode d fun K _χ D a b _φ w₀ => ∀ U₀ p : ℝ, 1 ≤ U₀ → 0 < p → ∃ (A B₁ θ' D₃ c₁ C c : ℝ) (F : Fix) (n₀ : ℕ) (Φ : ℝ → ℝ),
  2 ≤ A ∧ 0 ≤ B₁ ∧ 0 < θ' ∧ 0 ≤ D₃ ∧ 0 < c₁ ∧ c₁ ≤ 1 ∧ 0 < C ∧ 0 < c ∧ F.U₀ = U₀ ∧ 1 ≤ F.A₀ ∧ 0 < F.a₀ ∧ 0 < F.g₀ ∧ A1.InT Φ ∧
  ∀ n : ℕ, n₀ ≤ n → ∃ (nb : ℕ) (i : Fin nb → ℕ) (u : Fin nb → ℝ) (cen : Fin nb → Finset (Space d)), (nb : ℝ) ≤ C * (1 + n) ^ 2 ∧ (∀ j, IsBin A B₁ θ' D₃ C n (i j) (u j) (cen j)) ∧
    ∀ v : ℝ, 0 < v → v < 1 / 100 → ∀ t ∈ Icc a b, ∀ s ∈ Icc a b, |t - s| ≤ 1 / Φ (1 / v) → |t - s| * n ≤ c * v →
      ∃ 𝓛 : Finset C(Space d, ℝ), (𝓛.card : ℝ) ≤ Φ (1 / v) ∧ IsList a b (1 / Φ (1 / v)) (Φ (1 / v)) 𝓛 ∧
        ∀ {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} (S : Setup K μ), Off μ (p + C * Real.exp (-(c * n))) fun ω =>
          ∀ (P : ℝ → Space d) (u₁ u₂ : ℝ), IsMin (dz D t (S.h ω)) w₀ (annA d) P u₁ u₂ → Collars (P u₁) (P u₂) → wlen (dz D t (S.h ω)) w₀ P u₁ u₂ ≤ ENNReal.ofReal U₀ →
            ∃ (j : Fin nb) (𝒩 : Finset (Space d)), 𝒩 ⊆ cen j ∧ c₁ / (1 + n) ^ 2 ≤ 𝒩.card * u j ∧
              ∀ z ∈ 𝒩, ∃ f ∈ 𝓛, IsSup (dm D t (S.h ω)) (dm D s (S.h ω)) w₀ F v (1 / Φ (1 / v)) (rho A n) (rad A (i j)) (u j) P u₁ u₂ z f

/-- **`StR2b` The class `𝓡_v` contains all contacts.** Given `U₀`, `p` there is `Φ ∈ 𝒯`: for `Λ ≥ 1`, off probability `p`, for EVERY continuous `f` with `1/Λ ≤ e^{tf} ≤ Λ` and every `D_0^f`-geodesic `Q` of (shifted) cost `≤ U₀` between the two collars: all points of `Q` in `1.2 ≤ |z| ≤ 1.8` are regular at `t` FOR THE FIELD `h` ITSELF with the data `(1/Φ(Λ), Φ(Λ), Φ(Λ))`.
(`StD4`(b): `Q` has `D`-length `≤ ΛU₀` and is `Λ²`-quasigeodesic in the balls of radius `1/10` about these points.) -/
def StR2b (d : ℕ) [NeZero d] : Prop := RNode d fun K χ D a b φ w₀ => ∀ U₀ p : ℝ, 1 ≤ U₀ → 0 < p → ∃ Φ : ℝ → ℝ, A1.InT Φ ∧
  ∀ Λ : ℝ, 1 ≤ Λ → ∀ t ∈ Icc a b, ∀ {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} (S : Setup K μ), Off μ p fun ω =>
    ∀ f : C(Space d, ℝ), (∀ x, Λ⁻¹ ≤ Real.exp (t * f x) ∧ Real.exp (t * f x) ≤ Λ) → ∀ (Q : ℝ → Space d) (u₁ u₂ : ℝ), IsMin (dm D t (S.h ω) f) w₀ (annA d) Q u₁ u₂ → Collars (Q u₁) (Q u₂) →
      wlen (dm D t (S.h ω) f) w₀ Q u₁ u₂ ≤ ENNReal.ofReal U₀ → ∀ τ ∈ Icc u₁ u₂, 6 / 5 ≤ ‖Q τ‖ → ‖Q τ‖ ≤ 9 / 5 → Q τ ∈ clsR φ (S.h ω) (chg χ t) (1 / Φ Λ) (Φ Λ) (Φ Λ)

/-- the hypotheses of `StR3` on a set `𝒩` of sites of one depth: in the shell, disjoint balls of radius `12r`, visited by `P`, crossing cost `≥ a₀u`, span `≤ 2A₀u`. They follow from `IsSup` (`SkelR.isCnd_of_isSup`). -/
structure IsCnd {d : ℕ} (E : ExtMetric (Space d)) (F : Fix) (r u : ℝ) (P : ℝ → Space d) (u₁ u₂ : ℝ) (𝒩 : Finset (Space d)) : Prop where
  shell : ∀ z ∈ 𝒩, 139 / 100 ≤ ‖z‖ ∧ ‖z‖ ≤ 161 / 100
  apart : ∀ z ∈ 𝒩, ∀ z' ∈ 𝒩, z ≠ z' → 24 * r < ‖z - z'‖
  visit : ∀ z ∈ 𝒩, (visits P u₁ u₂ (Metric.closedBall z (r / 1000))).Nonempty
  cross : ∀ z ∈ 𝒩, ENNReal.ofReal (F.a₀ * u) ≤ armCost .round E z r (1 / 2) 1
  span : ∀ z ∈ 𝒩, spn E P u₁ u₂ (Metric.closedBall z (5 * r)) ≤ ENNReal.ofReal (2 * F.A₀ * u)

open Classical in
/-- **`StR3` Separated subsets.** All numbers are fixed before `Φ ∈ 𝒯`. For `k ≥ 1`, `n ≥ Φ(k)`, off probability `p`: for every `D_0`-geodesic `P` as in `StR2` and every set `𝒩` of sites of depth `i ∈ [n,2n]` with `IsCnd`, `0 < u ≤ 2^{-θ'n}` and `|𝒩| u ≥ c₁(1+n)^{-2}`: `|𝒩| ≥ 2k`, and at least half of the `k`-subsets of `𝒩` are legal. No `v`, no shift occurs. -/
def StR3 (d : ℕ) [NeZero d] : Prop := RNode d fun K _χ D a b _φ w₀ => ∀ (F : Fix) (A θ' c₁ p : ℝ), 1 ≤ F.U₀ → 0 < F.A₀ → 0 < F.a₀ → 2 ≤ A → 0 < θ' → 0 < c₁ → 0 < p → ∃ Φ : ℝ → ℝ, A1.InT Φ ∧
  ∀ k n : ℕ, 1 ≤ k → Φ k ≤ n → ∀ t ∈ Icc a b, ∀ {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} (S : Setup K μ), Off μ p fun ω =>
    ∀ (P : ℝ → Space d) (u₁ u₂ : ℝ), IsMin (dz D t (S.h ω)) w₀ (annA d) P u₁ u₂ → Collars (P u₁) (P u₂) → wlen (dz D t (S.h ω)) w₀ P u₁ u₂ ≤ ENNReal.ofReal F.U₀ →
      ∀ (i : ℕ) (u : ℝ) (𝒩 : Finset (Space d)), n ≤ i → i ≤ 2 * n → 0 < u → u ≤ (2 : ℝ) ^ (-(θ' * n)) → IsCnd (dz D t (S.h ω)) F (rad A i) u P u₁ u₂ 𝒩 → c₁ / (1 + n) ^ 2 ≤ 𝒩.card * u →
        2 * k ≤ 𝒩.card ∧ 𝒩.card.choose k ≤ 2 * ((𝒩.powersetCard k).filter fun 𝒮 => Legal (rho A n) (rad A i) P u₁ u₂ 𝒮).card

open Classical in
/-- **`StR4` Deletion, (7.7)**, deterministic on an event of probability one (length metrics, the Weyl rule for all continuous functions). `𝒮` is a legal set of `k` supplied sites, `lab` its labels. Then there is `Z ⊆ 𝒮` with `g₀ k lam ≤ 2A₀ |Z|` such that for `h' = h + f_Z`:
`D_0^{h'}(x,y) + g₀ku ≤ D_0^h(x,y)`; and for EVERY `D_0^{h'}`-geodesic `Q` from `x` to `y`: its `D_0^h`-length is `≤ D_0^{h'}(x,y) + (2A₀/lam)|Z|u`, and `Q` is active at every site of `Z` with `β = b_v u`. No probability, no smallness of `r`, `ρ` except `12r ≤ ρ ≤ 1/20`. -/
def StR4 (d : ℕ) [NeZero d] : Prop := RNode d fun K _χ D a b _φ w₀ => ∀ t ∈ Icc a b, ∀ s ∈ Icc a b, ∀ {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} (S : Setup K μ), ∀ᵐ ω ∂μ,
  ∀ (F : Fix) (v bv lam M ρ r u : ℝ) (𝓛 : Finset C(Space d, ℝ)) (P : ℝ → Space d) (u₁ u₂ : ℝ) (𝒮 : Finset (Space d)) (lab : Space d → C(Space d, ℝ)),
    0 < v → v < 1 / 100 → 0 ≤ bv → 0 < lam → IsList a b lam M 𝓛 → 0 ≤ F.A₀ → 0 < F.g₀ → 0 < r → 12 * r ≤ ρ → ρ ≤ 1 / 20 → 0 < u →
    IsMin (dz D t (S.h ω)) w₀ (annA d) P u₁ u₂ → Collars (P u₁) (P u₂) → wlen (dz D t (S.h ω)) w₀ P u₁ u₂ ≤ ENNReal.ofReal F.U₀ → Legal ρ r P u₁ u₂ 𝒮 →
    (∀ z ∈ 𝒮, lab z ∈ 𝓛 ∧ IsSup (dm D t (S.h ω)) (dm D s (S.h ω)) w₀ F v bv ρ r u P u₁ u₂ z (lab z)) →
      ∃ Z ⊆ 𝒮, F.g₀ * 𝒮.card * lam ≤ 2 * F.A₀ * Z.card ∧
        wdist (dm D t (S.h ω) (fsum (Z.image fun z => (z, lab z)) r)) w₀ (annA d) (P u₁) (P u₂) + ENNReal.ofReal (F.g₀ * 𝒮.card * u) ≤ wdist (dz D t (S.h ω)) w₀ (annA d) (P u₁) (P u₂) ∧
        ∀ (Q : ℝ → Space d) (a' b' : ℝ), IsMin (dm D t (S.h ω) (fsum (Z.image fun z => (z, lab z)) r)) w₀ (annA d) Q a' b' → Q a' = P u₁ → Q b' = P u₂ →
          wlen (dz D t (S.h ω)) w₀ Q a' b' ≤ wdist (dm D t (S.h ω) (fsum (Z.image fun z => (z, lab z)) r)) w₀ (annA d) (P u₁) (P u₂) + ENNReal.ofReal (2 * F.A₀ / lam * Z.card * u) ∧
          ∀ z ∈ Z, Active (dm D t (S.h ω) (fsum (Z.image fun z => (z, lab z)) r)) (dm D s (S.h ω) (fsum (Z.image fun z => (z, lab z)) r)) v (bv * u) z r Q a' b'

end ChargeContinuity.Skel
