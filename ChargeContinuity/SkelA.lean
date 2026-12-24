import ChargeContinuity.SkelDef2
import ChargeContinuity.SkelPDef
import ChargeContinuity.A2Main
import ChargeContinuity.A5Proj
import ChargeContinuity.A7Main
import ChargeContinuity.StatementCheckTopology
import PositiveQMetric.Lit.CMCompletedBound
import StrongConfluence.LemMain

/-!
# The exact statements `StA2` to `StA7` and `StCH`

`StXX : Prop` is the statement of step XX; the proof is in the file `XX.lean`. What stands before `∃` is what the constant may depend on.

| step | Lean |
|---|---|
| `StA2` | `StA2` (a) to (e): theorems in `A2Main`; `StA2s`: averages at a shifted level; `StA2t`: frames of `X`, tightness |
| `StA3` | `StA3` |
| `StA4` | `StA4`; `StA4u`: units, deterministic factors |
| `StA5` | `StA5`: theorems in `A5Proj`, `A5Code`, `A5Tests`, `A5Met` |
| `StA6` | `StA6` |
| `StA7` | `StA7`: theorems in `A7Main`, `A7Skel` |
| `StCH` | `StCH`: theorems in `CanHiChaos*`; `StCHloc`: the chaos in a set is a function of the noise near the set |
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory TopologicalSpace Set Filter Topology
open PositiveQMetric StrongConfluence
open NonposCharge (Setup intDist IsKernelRadius)
open AllChargeCovariance (IsAdmissible IsWholeSpaceField)
open HigherDimLQGMetric (IsCMBounded ann)
open scoped Distributions ENNReal NNReal

namespace ChargeContinuity.Skel

variable {d : ℕ} [NeZero d]

/-! ### `StA2` -/

/-- **`StA2`, the parts which later steps cite most** (the full list is in `A2Main`): the sup of `H_k`, the oscillation of `H_k` and its distance to the averages of `h`, both with constants which do not depend on `u`; the slope `√(2d)`; the law of a difference of two pins. -/
def StA2 (d : ℕ) [NeZero d] (K : NoiseKernel d) : Prop := 2 ≤ d →
  (∀ F : Set (Space d), Bornology.IsBounded F → ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} (S : Setup K P) (k : ℕ) (u : ℝ), 0 ≤ u →
    P {ω | ∃ x ∈ F, C * (k + 1) + u < |S.H 0 k x ω|} ≤ ENNReal.ofReal (C * Real.exp (-c * u ^ 2 / (k + 1)))) ∧
  (∀ (φ : PinDensity (Space d)) (F : Set (Space d)), Bornology.IsBounded F → ∀ Q : Polynomial ℝ, ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} (S : Setup K P) (k : ℕ) (u : ℝ), 0 ≤ u →
    P {ω | ∃ x ∈ F, ∃ y : Space d, ‖x - y‖ ≤ Q.eval (k : ℝ) * 2⁻¹ ^ k ∧ u < |S.H 0 k x ω - S.H 0 k y ω| + |smoothAvg φ (S.h ω) k x - S.H 0 k x ω|} ≤ ENNReal.ofReal (C * Real.exp (C * k - c * u ^ 2 / Real.log (k + 2)))) ∧
  (∀ F : Set (Space d), Bornology.IsBounded F → ∀ ε : ℝ, 0 < ε → ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} (S : Setup K P) (k : ℕ),
    P {ω | ∃ x ∈ F, (√(2 * d) + ε) * (k * Real.log 2) < |S.H 0 k x ω|} ≤ ENNReal.ofReal (C * Real.exp (-c * k)))

theorem nA2 (K : NoiseKernel d) : StA2 d K := fun hd =>
  ⟨fun _ hF => let ⟨c, C, h1, h2, h⟩ := A2.H_sup_tail K hF; ⟨c, C, h1, h2, fun S => h S⟩,
    fun φ _ hF Q => let ⟨c, C, h1, h2, h⟩ := A2.H_osc_tail K hd φ hF Q; ⟨c, C, h1, h2, fun S => h S⟩,
    fun _ hF _ hε => let ⟨c, C, h1, h2, h⟩ := A2.H_slope_tail K hF hε; ⟨c, C, h1, h2, fun S => h S⟩⟩

/-- **`StA2`(c), averages at a shifted level** (users `StD1`, `StD2`): the averages of `h` at the levels `k + l`, `l ≤ C' log(k+2)`, near `x` differ little from the one at level `k` at `x`. -/
def StA2s (d : ℕ) [NeZero d] (K : NoiseKernel d) : Prop := 2 ≤ d →
  ∀ (φ : PinDensity (Space d)) (F : Set (Space d)), Bornology.IsBounded F → ∀ (Q : Polynomial ℝ) (C' : ℝ), 0 ≤ C' → ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
    ∀ {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} (S : Setup K P) (k : ℕ) (u : ℝ), C * Real.log (k + 2) ≤ u →
      Off P (C * Real.exp (C * k - c * u ^ 2 / Real.log (k + 2))) fun ω => ∀ l : ℕ, (l : ℝ) ≤ C' * Real.log (k + 2) → ∀ x ∈ F, ∀ y : Space d, ‖x - y‖ ≤ Q.eval (k : ℝ) * msh k → |smoothAvg φ (S.h ω) (k + l) y - smoothAvg φ (S.h ω) k x| ≤ u

/-- **`StA2`(e) for `X`, with rotations**: for bounded `z`, scales in `[r₀,r₁]` and every orthogonal `O`, the field `X(z + rO·)` plus a continuous function `f` is the field pinned by `φ`, and `sup |f|` on a compact ball is tight, uniformly in `(z,r,O)`.
The law of the pinned field does not depend on `(z,r,O)` (`A2.isPinnedField_pinO`). With `z = 0`, `r = 1`, `O = 1` it is `X` itself. -/
def StA2t (d : ℕ) [NeZero d] (K : NoiseKernel d) : Prop := 2 ≤ d →
  ∀ (φ : PinDensity (Space d)) (R r₀ r₁ : ℝ), 0 < r₀ → ∀ ε : ℝ, 0 < ε → ∃ M : ℝ, 0 < M ∧ ∀ {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} (S : Setup K P) (z : Space d) (r : ℝ) (hr : 0 < r) (O : Space d ≃ₗᵢ[ℝ] Space d),
    ‖z‖ ≤ R → r₀ ≤ r → r ≤ r₁ → ∃ f : Ω → C(Space d, ℝ), Measurable f ∧ (∀ ω, addF (similarO hr O z (S.Hfine ω)) (f ω) = A2.pinO φ hr O z (S.h ω)) ∧
      IsPinnedField φ (fun ω => addF (similarO hr O z (S.Hfine ω)) (f ω)) P ∧ Off P ε fun ω => ∀ x ∈ Metric.closedBall (0 : Space d) R, |f ω x| ≤ M

/-! ### `StA3` -/

/-- the shift by `f` keeps the pin of `h`: `h` is pinned on the unit sphere and `f = 0` there, or `h` is pinned by a density `η` and `∫ f η = 0` (for instance `f = 0` on the support of `η`) -/
def KeepsPin {Ω : Type} [MeasurableSpace Ω] (h : Ω → Distr d) (P : Measure Ω) (f : Space d → ℝ) : Prop :=
  (IsSpherePinnedField h P ∧ ∀ x, ‖x‖ = 1 → f x = 0) ∨ ∃ η : PinDensity (Space d), IsPinnedField η h P ∧ ∫ x, f x * η.toFun x = 0

/-- **`StA3` (Cameron–Martin shifts).** `IsCMBounded f M` says `‖f‖_CM ≤ M`.
(a) The law of `h + f` is the law of `h` under the density `exp(Y - M²/2)`, `Y ~ N(0,M²)`, `M = ‖f‖_CM`. The density is positive, so the two laws have the same null sets.
(b) `‖f((· - z)/r)‖_CM ≤ C N` if all derivatives of `f` up to the order `d+2` are at most `N`; `C` depends on `d` and the radius of the support.
(c) `P(h ∈ A) ≤ exp(ζM²/(2(1-ζ))) P(h - f ∈ A)^ζ`, for every `M ≥ ‖f‖_CM` and every `A` which is null-measurable for the law of `h`. -/
def StA3 (d : ℕ) [NeZero d] : Prop := 2 ≤ d →
  (∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (h : Ω → Distr d) (f : C(Space d, ℝ)), ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f → HasCompactSupport f → KeepsPin h P f →
    ∃ (M : ℝ≥0) (Y : Ω → ℝ), Measurable Y ∧ P.map Y = gaussianReal 0 (M ^ 2) ∧ (∀ M' : ℝ, 0 ≤ M' → (IsCMBounded (d := d) f M' ↔ (M : ℝ) ≤ M')) ∧
      P.map (fun ω => addF (h ω) f) = (P.withDensity fun ω => ENNReal.ofReal (Real.exp (Y ω - (M : ℝ) ^ 2 / 2))).map h) ∧
  (∀ R : ℝ, 0 < R → ∃ C : ℝ, 0 < C ∧ ∀ f : Space d → ℝ, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f → tsupport f ⊆ Metric.closedBall 0 R → ∀ N : ℝ, (∀ m : ℕ, m ≤ d + 2 → ∀ x, ‖iteratedFDeriv ℝ m f x‖ ≤ N) →
    ∀ (z : Space d) (r : ℝ), 0 < r → IsCMBounded (d := d) (fun x => f (r⁻¹ • (x - z))) (C * N)) ∧
  ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (h : Ω → Distr d) (f : C(Space d, ℝ)), ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f → HasCompactSupport f → KeepsPin h P f →
    ∀ M : ℝ, 0 ≤ M → IsCMBounded (d := d) f M → ∀ ζ : ℝ, 0 < ζ → ζ < 1 → ∀ A : Set (Distr d), NullMeasurableSet A (P.map h) →
      P {ω | h ω ∈ A} ≤ ENNReal.ofReal (Real.exp (ζ * M ^ 2 / (2 * (1 - ζ)))) * P {ω | addF (h ω) (-f) ∈ A} ^ ζ

/-! ### `StA4` -/

/-- the set `U` moved to the place `z` and the scale `r` -/
def mv (z : Space d) (r : ℝ) (U : Set (Space d)) : Set (Space d) := (fun x => z + r • x) '' U

/-- **`StA4` (locality in the form used).** `F` compact, `U` open, `F ⊆ U`. The internal distance in `F` is taken as a random element of `LSCOn F` (`Lem.code F D`); almost surely it has the values `D(x,y;F)` (clause 0).
(a) For `X_k`: a function of the noise of the scales `< 2^{-k}` within `c2^{-k}` of `U`, `c` a kernel radius.
(b) For every admissible field `g` (so for `h`, `X`, `X_k`) and every pin moved to `(z,r)` with support in `U`: `e^{-t m_{z,r}(g)} D_t^g(·,·;F)` is a function of `g|_U` modulo constants.
(c) Almost surely for all continuous `f` and all sets `F` with `f = 0` on `F`: `D_t^{g+f}(·,·;F) = D_t^g(·,·;F)`.
Countably many `(t,F,U)` at once: intersect. Do not use a theorem with the hypothesis `IsExponentialMetric` here (circle with `StB11`). -/
def StA4 (d : ℕ) [NeZero d] (K : NoiseKernel d) : Prop := 2 ≤ d → ∀ (t χ : ℝ) (D : Distr d → LSCMetric (Space d)), 0 < t → IsMetricAssignment K t χ D →
  (∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (g : Ω → Distr d), IsAdmissible g P → ∀ F : Closeds (Space d), IsCompact (F : Set (Space d)) →
    ∀ᵐ ω ∂P, ∀ x y : F, Lem.code F (D (g ω)).toExtMetric (x, y) = intDist (D (g ω)).toExtMetric F x y) ∧
  (∀ {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} (S : Setup K P) (c : ℝ), IsKernelRadius K c → ∀ (k : ℕ) (F : Closeds (Space d)) (U : Opens (Space d)), IsCompact (F : Set (Space d)) → (F : Set (Space d)) ⊆ U →
    LocF P (nearSigma S c U (msh k)) fun ω => Lem.code F (D (Xk S k ω)).toExtMetric) ∧
  (∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (g : Ω → Distr d), IsAdmissible g P → ∀ (F : Closeds (Space d)) (U : Opens (Space d)), IsCompact (F : Set (Space d)) → (F : Set (Space d)) ⊆ U →
    ∀ (η : PinDensity (Space d)) (z : Space d) (r : ℝ), 0 < r → mv z r (tsupport η.toFun) ⊆ U →
      LocF P (restrictionSigma g U) fun ω => NonposCharge.epiOn F fun p => ENNReal.ofReal (Real.exp (-t * pinM η (g ω) z r)) * intDist (D (g ω)).toExtMetric F p.1 p.2) ∧
  ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (g : Ω → Distr d), IsAdmissible g P →
    ∀ᵐ ω ∂P, ∀ (f : C(Space d, ℝ)) (F : Set (Space d)), (∀ x ∈ F, f x = 0) → ∀ x y, intDist (D (addF (g ω) f)).toExtMetric F x y = intDist (D (g ω)).toExtMetric F x y

/-- **Units**. (i) Definition 1.1 is invariant under deterministic factors. (ii) Every family has factors `κ(t) > 0` for which (2.1) holds at every `t > 0`: `0 < T_X(D_t) < ∞` almost surely, and `κ(t)` is the inverse of the lower `p₀`-quantile. The factors need not be measurable in `t`. -/
def StA4u (d : ℕ) [NeZero d] (K : NoiseKernel d) : Prop := 2 ≤ d →
  (∀ (t χ : ℝ) (D : Distr d → LSCMetric (Space d)), IsMetricAssignment K t χ D → ∀ (c : ℝ) (hc : 0 < c), IsMetricAssignment K t χ fun g => ST.smul c hc (D g)) ∧
  ∀ (χ : ℝ → ℝ) (D : ℝ → Distr d → LSCMetric (Space d)), IsFam K χ D → ∀ p₀ : ℝ, 0 < p₀ → p₀ < 1 → ∃ (κ : ℝ → ℝ) (hκ : ∀ t, 0 < κ t),
    IsFam K χ (fun t g => ST.smul (κ t) (hκ t) (D t g)) ∧ IsUnit2 K (fun t g => ST.smul (κ t) (hκ t) (D t g)) (Ioi 0) p₀

/-! ### `StA5` -/

/-- **`StA5`, the form used in this file**: `Y` a random record with values in ANY measurable space, `B` measurable, `T` the standard Borel space of the unknowns (paths, times). The event `∃ t, (Y,t) ∈ B` is null-measurable; if `Y` is almost surely a function measurable for `m`, the event is one of `m`.
Codes of paths, lengths, hits and the closed conditions: `A5Code`, `A5Tests`, `A5Met`, `A5Arc`. -/
def StA5 : Prop := ∀ {Ω S T : Type} [m₀ : MeasurableSpace Ω] [MeasurableSpace S] [MeasurableSpace T] [StandardBorelSpace T] (P : Measure Ω) [IsFiniteMeasure P] (Y : Ω → S) (B : Set (S × T)), MeasurableSet B →
  (AEMeasurable Y P → NullMeasurableSet {ω | ∃ t, (Y ω, t) ∈ B} P) ∧ ∀ m : MeasurableSpace Ω, m ≤ m₀ → @LocF Ω S m₀ _ P m Y → @Sep.Loc Ω m₀ P m {ω | ∃ t, (Y ω, t) ∈ B}
theorem nA5 : StA5 := fun {_ _ _ _ _ _ _} _ _ _ _ hB => ⟨fun hY => A5.nullMeasurableSet_exists hY hB, fun m hm hL => by
  obtain ⟨Y', h1, h2⟩ := hL
  obtain ⟨E, hE, h⟩ := A5.exists_measurableSet_sub hm h1 h2 hB
  exact ⟨E, hE, h.mono fun _ h => propext h⟩⟩

/-! ### `StA6` -/

/-- **`StA6` (weights which blow up at the boundary).** `U` a ball or a round annulus (the cube of `StC1` is replaced by a ball), `w` as in `IsBdyWeight` with the exponent `p > b₁`, `D` locally regular with `D(x,y) ≥ m (|x-y| ∧ 1)^{b₁}` on the closure of `U`.
(a) With the explicit clearance: a path in `U` which starts at clearance `ζ` and has `w`-length `≤ M` keeps clearance `≥ c₁ min{ζ, 1, (m/(1+M))^{1/(p-b₁)}}`, `c₁ = c₁(U,w,p,b₁)`.
(b) `M(x,y) = (w·D)(x,y;U)` is lsc on `U × U`, finite values are attained; it is a length metric on `U`, and its length of a curve is the weighted length.
(c) A modulus for all `D` with the same `m`: `m (|P(s)-P(s')| ∧ 1)^{b₁}` is at most the `w`-length between `s` and `s'`. -/
def StA6 (d : ℕ) [NeZero d] : Prop := ∀ (U Pl : Set (Space d)) (w : Space d → ℝ) (p b₁ : ℝ), IsDom U → IsCompact Pl → Pl ⊆ U → IsBdyWeight U w p Pl → 0 < b₁ → b₁ < p → ∃ c₁ : ℝ, 0 < c₁ ∧
  ∀ (D : LSCMetric (Space d)) (m : ℝ), Tkt.Reg D.toExtMetric → 0 < m → (∀ x ∈ closure U, ∀ y ∈ closure U, ENNReal.ofReal (m * min ‖x - y‖ 1 ^ b₁) ≤ D (x, y)) →
    (∀ (P : ℝ → Space d) (u v M : ℝ), IsPath D.toExtMetric P u v → MapsTo P (Icc u v) U → 0 ≤ M → wlen D.toExtMetric w P u v ≤ ENNReal.ofReal M →
      ∀ s ∈ Icc u v, c₁ * min (Metric.infDist (P u) Uᶜ) (min 1 ((m / (1 + M)) ^ (1 / (p - b₁)))) ≤ Metric.infDist (P s) Uᶜ) ∧
    LowerSemicontinuousOn (fun q : Space d × Space d => wdist D.toExtMetric w U q.1 q.2) (U ×ˢ U) ∧
    (∀ x ∈ U, ∀ y ∈ U, wdist D.toExtMetric w U x y < ∞ → ∃ (P : ℝ → Space d) (u v : ℝ), IsPath D.toExtMetric P u v ∧ MapsTo P (Icc u v) U ∧ P u = x ∧ P v = y ∧ wlen D.toExtMetric w P u v = wdist D.toExtMetric w U x y) ∧
    (∃ E : ExtMetric U, (∀ x y : U, E (x, y) = wdist D.toExtMetric w U x y) ∧ E.IsLength ∧ ∀ (P : ℝ → U) (u v : ℝ), E.IsCurve P u v → E.len P u v ≠ ∞ →
      IsPath D.toExtMetric (fun s => (P s : Space d)) u v ∧ E.len P u v = wlen D.toExtMetric w (fun s => (P s : Space d)) u v) ∧
    ∀ (P : ℝ → Space d) (u v : ℝ), IsPath D.toExtMetric P u v → MapsTo P (Icc u v) U → ∀ s s' : ℝ, u ≤ s → s ≤ s' → s' ≤ v → ENNReal.ofReal (m * min ‖P s - P s'‖ 1 ^ b₁) ≤ wlen D.toExtMetric w P s s'

/-! ### `StA7` -/

/-- **`StA7` (path toolkit)**: the five clauses in one theorem. Single theorems in `A7Main`; in the words of the statements (`IsArm`, `spn`, `wlen`) in `A7Skel`. `A7.ae_reg`: the metrics of Definition 1.1 are locally regular almost surely. -/
def StA7 (d : ℕ) : Prop := type_of% (@A7.toolkit d)
theorem nA7 (d : ℕ) : StA7 d := A7.toolkit

/-! ### `StCH` -/

/-- **`StCH` (the chaos of `-X_k`)**, `0 ≤ β < √(2d)`, starting depth `k`: the vague limit exists; mass in `(0,∞)` for every closed ball of positive radius; thickness `-β`; mean = volume; change of the depth: `μ^{(k)} = e^{-β H_{k,k+m} - β² m log 2/2} μ^{(k+m)}`. Scale rule: `CanHi.exists_zoom`, `CanHi.ae_chaosK_zoom`. -/
def StCH (d : ℕ) [NeZero d] (K : NoiseKernel d) : Prop := ∀ β : ℝ, 0 ≤ β → β < √(2 * d) → ∀ {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} (S : Setup K P) (k : ℕ),
  (∀ᵐ ω ∂P, LBMHigherDim.IsVagueLimitSeq (fun n => CanHi.apxK S β k n ω) (chaosK S β k ω) ∧ (∀ (z : Space d) (r : ℝ), 0 < r → 0 < chaosK S β k ω (Metric.closedBall z r) ∧ chaosK S β k ω (Metric.closedBall z r) < ∞) ∧
    ∀ᵐ x ∂chaosK S β k ω, Tendsto (fun i : ℕ => S.H 0 i x ω / (i * Real.log 2)) atTop (𝓝 (-β))) ∧
  Measurable (chaosK S β k) ∧ (∀ A : Set (Space d), MeasurableSet A → ∫⁻ ω, chaosK S β k ω A ∂P = volume A) ∧
  ∀ m : ℕ, ∀ᵐ ω ∂P, chaosK S β k ω = (chaosK S β (k + m) ω).withDensity fun x => ENNReal.ofReal (CanHi.densR S β k m x ω)
theorem nCH (K : NoiseKernel d) : StCH d K := fun β h0 h1 {Ω _ P} S k => by
  have hs := CanHi.sq_lt_of_lt_sqrt h0 h1
  refine ⟨?_, CanHi.measurable_chaosK S β k, fun A hA => CanHi.lintegral_chaosK S k.cast_nonneg hs hA, fun m => ?_⟩
  · filter_upwards [CanHi.ae_isVagueLimitSeq_apxK S β k, CanHi.ae_chaosK_pos S k.cast_nonneg hs, CanHi.ae_ae_thick_chaosK S β k] with ω h2 h3 h4
    refine ⟨h2, fun z r hr => ⟨(h3 _ Metric.isOpen_ball (Metric.nonempty_ball.2 hr)).trans_le (measure_mono Metric.ball_subset_closedBall), ?_⟩, h4⟩
    have : IsLocallyFiniteMeasure (chaosK S β k ω) := h2.1
    exact (isCompact_closedBall z r).measure_lt_top
  · filter_upwards [CanHi.ae_chaosK_eq_withDensity S β k m] with ω h
    simpa only [chaosK, Nat.cast_add] using h

/-- **`StCH`, locality** (user `StB3`(a)): the chaos of `-X_k` inside a Borel set `A ⊆ U`, `U` open, is a function of the noise of the scales `< 2^{-k}` within `c2^{-k}` of `U`. (`CanHi.measurable_chaosK_Nt` has the scales only; the tool is `CanHi.gen_vagueLim`.) -/
def StCHloc (d : ℕ) [NeZero d] (K : NoiseKernel d) : Prop := ∀ {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} (S : Setup K P) (β c : ℝ), IsKernelRadius K c → ∀ (k : ℕ) (A : Set (Space d)) (U : Opens (Space d)), MeasurableSet A → A ⊆ U →
  LocF P (nearSigma S c U (msh k)) fun ω => (chaosK S β k ω).restrict A

end ChargeContinuity.Skel
