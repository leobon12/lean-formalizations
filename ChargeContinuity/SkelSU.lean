import ChargeContinuity.SkelS
import ChargeContinuity.CanNoAssign
import StrongConfluence.PrpDet

/-!
# The statements for Section 9: `StU1` to `StU3a` and `StX2`

`StU1`, `StU2`, `StU3a`, `StX2` are proved in the files with these names. `StU3` (from `StU2`, `StU3a`) is in `SkelSJoin5.lean`, the Main theorem, Corollary 8.3 in `SkelSJoin6.lean`, Corollary 9.2 in `SkelSJoin7.lean`, with the exact types of the main statements.
`StU1` to `StU3` are about ANY family of Definition 1.1, in any units: no calibration, no (N).

**`StU1`**. For every `d ≥ 2` one can use: `StB11` (`IsExponentialMetric`) and `StrongConfluence.Suc.enclosed` (contact at every point: `N` disjoint successful shells, two paths of length `≤ A` which cross them are joined in one at cost `≤ C·2A/N`);
then `NonposCharge.Proofs.countable_bad_levels`, `nullMeasurable_lBad_one`, `ae_section_null`; `similarity` and the law of the repinned field (`StA2`(e)) for "Fubini in the scale": the bad event at the level `r` has the same probability for every `r`.
**`StU2`** (p. 44). `T(D) = D(C_ρ, ∂C_{2ρ})`. `liminf ≥`: (L) and compactness of `C_ρ × ∂C_{2ρ}`. `limsup ≤`: for `ε > 0` a pair `(x,y)` with `D_t(x,y) < T + ε`; by `StU1` at the levels `ρ`, `2ρ` (`x`, `y` are not singular, as the distance is finite) one may take `|x|_∞ < ρ`, `|y|_∞ > 2ρ`; recovery points are then in `C_ρ` and outside `C_{2ρ}`,
and a `D_{t_n}`-path between them (`length`, `curves`) meets `∂C_{2ρ}`. `T ∈ (0,∞)`: `CanNo.ae_crossing_assignment`.
**`StU3a`.** `f ∈ C_c^∞(B_1)`, `f = 1` on `C_{2ρ}`: `T(D_t^{h+uf}) = e^{tu}T(D_t^h)`, and `h + uf` has a law equivalent to that of `h` (`StA3`). If `P(T ∈ J) = 0` for an interval `J = (a,b)`, `0 ≤ a < b`, then `P(T ∈ e^{-tu}J) = 0` for all rational `u`, and these cover `(0,∞)`, against `T ∈ (0,∞)` a.s.
**`StX2`** (for (1): `StB9` with `T = T' = {ξ}`, `σ = cubic`, `θ = 1`, `R = R' = Rb` of `StC11`; its conclusion `R'(ζ(ℓ+ℓ') + B)` with `ζ = τ/Rb` gives `τ(ℓ+ℓ') + Rb·B`). See the comment at `StX2`.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory TopologicalSpace Set Filter Topology
open PositiveQMetric StrongConfluence
open NonposCharge (Setup InnerBad OuterBad)
open scoped Distributions ENNReal NNReal

namespace ChargeContinuity.Skel

/-- **`StU1`, generic levels (Lemma 9.1).** For fixed `t, r > 0`, almost surely the level `r` of `|x|_∞` is neither bad from inside nor from outside for `D_t`: no point `x` with `|x|_∞ = r` which has another point at finite distance is at positive `D_t`-distance from all of `{|y|_∞ < r}`, or from all of `{|y|_∞ > r}`. -/
def StU1 (d : ℕ) [NeZero d] : Prop := ∀ (K : NoiseKernel d) (χ : ℝ → ℝ) (D : ℝ → Distr d → LSCMetric (Space d)), IsFam K χ D → ∀ t r : ℝ, 0 < t → 0 < r →
  ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (h : Ω → Distr d), IsSpherePinnedField h P →
    ∀ᵐ ω ∂P, ¬ InnerBad (D t (h ω)).toExtMetric (supN d) 0 r ∧ ¬ OuterBad (D t (h ω)).toExtMetric (supN d) 0 r

/-- **`StU2`, the crossing cost along a sequence.** If the family has a continuous modification on `[a,b]` and `t_n → t` in `[a,b]` is deterministic, then almost surely `T(D_{t_n}) → T(D_t)`. (The modification is needed only for `D_{t_n} → D_t` almost surely.) -/
def StU2 (d : ℕ) [NeZero d] : Prop := ∀ (K : NoiseKernel d) (χ : ℝ → ℝ) (D : ℝ → Distr d → LSCMetric (Space d)), IsFam K χ D → ∀ a b : ℝ, 0 < a → a < b → ∀ Dhat : Distr d → ℝ → LSCMetric (Space d), IsModOn (Icc a b) D Dhat →
  ∀ (tn : ℕ → ℝ) (t : ℝ), (∀ n, tn n ∈ Icc a b) → t ∈ Icc a b → Tendsto tn atTop (𝓝 t) →
    ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (h : Ω → Distr d), IsSpherePinnedField h P →
      ∀ᵐ ω ∂P, Tendsto (fun n => shellCrossing (D (tn n) (h ω))) atTop (𝓝 (shellCrossing (D t (h ω))))

/-- **`StU3a`, the law of `T(D_t)` charges every interval of `(0,∞)`.** (That it has no atoms is true and is not needed for the median.) -/
def StU3a (d : ℕ) [NeZero d] : Prop := ∀ (K : NoiseKernel d) (χ : ℝ → ℝ) (D : ℝ → Distr d → LSCMetric (Space d)), IsFam K χ D → ∀ t : ℝ, 0 < t → ∀ a b : ℝ, 0 ≤ a → a < b →
  ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (h : Ω → Distr d), IsSpherePinnedField h P →
    0 < P {ω | ENNReal.ofReal a < shellCrossing (D t (h ω)) ∧ shellCrossing (D t (h ω)) < ENNReal.ofReal b}

/-- **`StU3`, the median is continuous.** There is `m : ℝ → (0,∞)`, continuous on `[a,b]`, with `Med T(D_t) = m(t)` for all `t > 0`, if the family has a continuous modification on `[a,b]`. -/
def StU3 (d : ℕ) [NeZero d] : Prop := ∀ (K : NoiseKernel d) (χ : ℝ → ℝ) (D : ℝ → Distr d → LSCMetric (Space d)), IsFam K χ D → ∀ a b : ℝ, 0 < a → a < b → ∀ Dhat : Distr d → ℝ → LSCMetric (Space d), IsModOn (Icc a b) D Dhat →
  ∃ m : ℝ → ℝ, (∀ t, 0 < m t) ∧ ContinuousOn m (Icc a b) ∧ ∀ t : ℝ, 0 < t → ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (h : Ω → Distr d), IsSpherePinnedField h P →
    lowerMedian P (fun ω => shellCrossing (D t (h ω))) = ENNReal.ofReal (m t)

/-! ### `StX2` -/

/-- Any two crossings of the closed shell `ra ≤ |x-z|_∞ ≤ rb` are joined, at points on them, inside the open shell `ra' < |x-z|_∞ < rb'`, at cost at most `τ (ℓ₁ + ℓ₂) + y`. -/
def JoinsIn {d : ℕ} (E : ExtMetric (Space d)) (z : Space d) (r a' a b b' τ : ℝ) (y : ℝ≥0∞) : Prop :=
  ∀ (P₁ : ℝ → Space d) (u₁ v₁ : ℝ) (P₂ : ℝ → Space d) (u₂ v₂ : ℝ), Tkt.ShCrossing E z r a b P₁ u₁ v₁ → Tkt.ShCrossing E z r a b P₂ u₂ v₂ →
    ∃ q₁ ∈ Icc u₁ v₁, ∃ q₂ ∈ Icc u₂ v₂, AllChargeCovariance.intDist E (Nrm.shl z r a' b') (P₁ q₁) (P₂ q₂) ≤ ENNReal.ofReal τ * (E.len P₁ u₁ v₁ + E.len P₂ u₂ v₂) + y

/-- **`StX2`, uniform joining on compact sets of parameters**: `H`, `c` are chosen after `[ξ₁,ξ₂]`, the shells, `τ`, `p`, and before `ξ`, the field, `z`, `r`.

Constants. Put `q = (1-p)/4`. (1) `κ(ξ)` = the units of Section 2 (`StA4u`), `D' = κD`; `StC11` gives one `Rb`; `StB9` for `D'`, `T = T' = {ξ}`, band `a, b`, buffer `a', b'`, `ζ = τ/Rb`, failure `q`: `D'`-joining at cost `≤ τ(ℓ₁+ℓ₂) + Rb·B·s`, crossings `≥ b₀ s`, `s = unitS η χ ξ h z r`; `B, b₀` do not depend on `ξ`.
(2) By (N) the median of `T(D'_ξ)` is `κ(ξ)`; `κ(ξ) ∈ [1/C, C]` on `[ξ₁,ξ₂]`: from below by `StB2`(b) with failure `< 1/2` (`T(D') ≥ e^{-Cn}ρ^{b₁}`), from above by `O(2^k)` links of `StB5` at one depth `k` with failure `< 1/2` (cost `≤ C2^k Rb e^{εk} sup u_k`). Divide by `κ(ξ)`: `H = C·Rb·B·C_G`, `c = b₀/(C·C_G)`.
(3) `s / Nrm.unit ξ (χ ξ/ξ) h r z = e^{ξG}`, `G` the difference of two averages at `(z,r)`, normal with a variance which does not depend on `(z,r)` (`StA2t`, or `A2.isPinnedField_pinO`): in `[1/C_G, C_G]` off `q`, for all `ξ ≤ ξ₂`. No scaling step (4) is needed: `StB9` is stated at every `(z,r)`.
For `ξ₂ < ξ₁` the statement is empty; for `p < 0` too (the bound is `> 1`). -/
def StX2 (d : ℕ) [NeZero d] : Prop := ∀ (K : NoiseKernel d) (χ : ℝ → ℝ) (D : ℝ → Distr d → LSCMetric (Space d)),
  (∀ ψ : ℝ, 0 < ψ → IsMetricAssignment K ψ (χ ψ) (D ψ)) → (∀ ψ : ℝ, 0 < ψ → IsNormalized (D ψ)) →
    ∀ {ξ₁ ξ₂ a' a b b' τ p : ℝ}, 0 < ξ₁ → 0 < a' → a' < a → a < b → b < b' → 0 < τ → p < 1 →
      ∃ H c : ℝ, 0 < H ∧ 0 < c ∧ ∀ ξ ∈ Icc ξ₁ ξ₂, ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (h : Ω → Distr d), IsSpherePinnedField h P →
        ∀ (z : Space d) (r : ℝ), 0 < r →
          P {ω | ¬ (JoinsIn (D ξ (h ω)).toExtMetric z r a' a b b' τ (ENNReal.ofReal (H * Nrm.unit ξ (χ ξ / ξ) (h ω) r z)) ∧
            ENNReal.ofReal (c * Nrm.unit ξ (χ ξ / ξ) (h ω) r z) ≤ Tkt.shCross (D ξ (h ω)).toExtMetric z r a b)} ≤ ENNReal.ofReal (1 - p)

variable {d : ℕ} [NeZero d]

end ChargeContinuity.Skel
