import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Topology.Order.LiminfLimsup
import LQGMetric.Prob.Quantile
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import PositiveQMetric.Field.Stationary
import PositiveQMetric.Field.LFPP
import PositiveQMetric.S06.LogFShift
import PositiveQMetric.Lit.LSIWhiteNoiseLaw

/-!
# Exact outstanding predecessors of SV-06

These are explicitly named predecessor propositions from §§2, 4 and 5, not proofs of the
upstream estimates. Each docstring names the producing step. The scalar arguments in
`PointLimits` (SV-06.17, SV-06.19) and the field-level assembly of Proposition 6.2 in
`ExponentEquality` (SV-06.12–SV-06.16) consume them; those theorems are conditional on exactly
these propositions. Two pieces of vocabulary used by the inputs are defined first
(`s06_coordShift`, `S06CoordinateCovariant`); they are definitions, not assumptions.
-/

set_option autoImplicit false

noncomputable section

open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal
open GaussianLQG GaussianLQG.GaussLp

namespace PositiveQMetric

/-- Producing step SV-04, definition (4.3), together with the elementary
finiteness bound immediately following it (source lines 882–888).
The real limsup is accompanied by its needed eventual upper bound. -/
def S04PointLimsupInput (b : ℕ → ℝ) (ξ Qp : ℝ) : Prop :=
  IsBoundedUnder (· ≤ ·) atTop
      (fun n : ℕ => Real.log (b n) / (Real.log 2 * (n : ℝ))) ∧
    limsup (fun n : ℕ => Real.log (b n) / (Real.log 2 * (n : ℝ))) atTop =
      -(1 - ξ * Qp)

/-- Producing step SV-04.9 and the fixed-annulus/quantile comparison:
the positive crossing reference has the annular exponent, as used in
(5.2) (source lines 1182–1194). Positivity is a separate finite-cutoff fact. -/
def S04CrossingLimitInput (c : ℕ → ℝ) (ξ Qa : ℝ) : Prop :=
  Tendsto (fun n : ℕ => Real.log (c n) / (Real.log 2 * (n : ℝ)))
    atTop (𝓝 (-(1 - ξ * Qa)))

/-- Producing step SV-05, display (5.1), source lines 1185–1189:
a single positive deterministic concatenation constant serves every cutoff. -/
def S05PointCrossingComparisonInput (b c : ℕ → ℝ) : Prop :=
  ∃ J : ℝ, 0 < J ∧ ∀ n : ℕ, c n ≤ J * b n

/-- Producing step SV-04.2, display (4.7), source lines 952–957:
the natural-log error is uniform in the whole closed fractional interval.
Only the source domain `n + u ≥ 0` is evaluated. -/
def S04FractionalCutoffInput (b : ℕ → ℝ) (breal : ℝ → ℝ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ (n : ℕ) (u : ℝ), 0 ≤ u → u ≤ 1 →
    |Real.log (breal ((n : ℝ) + u)) - Real.log (b n)| ≤
      C * Real.sqrt ((n : ℝ) + 1)

/-- Producing step SV-04.15, Lemma 4.5 / (4.10), source lines 1113–1119.
`G` indexes one fixed compact family of separated buffered deterministic
point geometries and `D n g` is its actual finite-cutoff internal distance.
For the fixed allowed `p`, both finite moment and the uniform upper estimate
are retained. No moment exponent limit is part of this predecessor. -/
def S04PointMomentUpperInput {G Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (D : ℕ → G → Ω → ℝ) (p ξ Q : ℝ) : Prop :=
  (∀ (n : ℕ) (g : G), Integrable (fun ω => (D n g ω) ^ p) P) ∧
    ∀ δ : ℝ, 0 < δ → ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ) (g : G),
      (∫ ω, (D n g ω) ^ p ∂P) ^ (1 / p) ≤
        C * (2 : ℝ) ^ ((-(1 - ξ * Q) + δ) * n)

/-- Producing step SV-02.12, Lemma 2.7 / (2.16), specialized to a fixed
quantile level and one fixed compact buffered point family `G`.
The comparison is uniform in that family and in the integer cutoff `n ≥ 1`
(the cutoff `n = 0` is irrelevant to every use, which is asymptotic; the landed sharp
Lemma 2.7, `e22_sharp_buffered_family`, is stated for scales `2⁻ⁿ < 1`).
This is the nonasymptotic logarithmic comparison, with no exponent limit. For the sharp
model it is proved, with no input, in `S06/SharpLemma27.lean`. -/
def S02PointQuantileComparisonInput {G Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (D : ℕ → G → Ω → ℝ) (q : ℝ) (b : ℕ → ℝ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ (n : ℕ) (g : G), 1 ≤ n →
    |Real.log (LQGMetric.lowerQuantile (P.map (D n g)) (ENNReal.ofReal q)) -
      Real.log (b n)| ≤ C * Real.sqrt ((n : ℝ) + 1)

/-! ### Vocabulary for the Cameron–Martin realization -/

/-- The finite white-noise shift `∑_{i<j} xᵢ vᵢ` along the first `j` coordinates. -/
def s06_coordShift {d : ℕ} (v : ℕ → WhiteNoiseIndex d) (j : ℕ) (x : Fin j → ℝ) :
    WhiteNoiseIndex d :=
  ∑ i, x i • v i

/-- A realization of the band fields `H` and of the terminal field `X` as a function of the
white-noise coordinates, covariant under finite Cameron–Martin shifts: changing the first `j`
coordinates by `x` shifts every `Hₖ(z)` by `⟨g_{k,z}, ∑ xᵢvᵢ⟩` and `X(z)` by `⟨q_z, ∑ xᵢvᵢ⟩`.
The identity is required only for almost every tail. -/
def S06CoordinateCovariant {d : ℕ} (K : NoiseKernel d) (q : C(Space d, WhiteNoiseIndex d))
    (v : ℕ → WhiteNoiseIndex d) (R : Coord → (ℕ → C(Space d, ℝ)) × C(Space d, ℝ)) : Prop :=
  ∀ j : ℕ, ∀ᵐ y ∂stdP, ∀ x : Fin j → ℝ,
    R (joinN j x y) =
      (s06_shiftContinuousField K (R (joinN j 0 y)).1 (s06_coordShift v j x),
        s06_shiftTerminalField (R (joinN j 0 y)).2 q (s06_coordShift v j x))

/-! ### Inputs from §2 -/

/-- Producing step SV-02.1 (the white-noise realization (2.1) of `Hₖ`, with the fixed choice
(4.1) of `Xₙ`; vocabulary packet F-0), as used by Lemma 2.4 in Lemma 6.1, paper text lines
1374–1378: the fields are, almost surely, a measurable function of the white-noise coordinates
`(W(vᵢ))ᵢ` of one orthonormal family, covariant under finite Cameron–Martin shifts, with
terminal kernels `qₙ` (`Xₙ(x) = W(qₙ(x))`) obeying `sup_x ‖qₙ(x)‖² ≤ V(n+1)`. -/
def S02CoordinateRealizationInput {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (W : WhiteNoiseIndex d → Ω → ℝ) (K : NoiseKernel d) (q : ℕ → C(Space d, WhiteNoiseIndex d))
    (H : ℕ → Ω → C(Space d, ℝ)) (X : ℕ → Ω → C(Space d, ℝ)) : Prop :=
  (∃ V : ℝ, 0 < V ∧ ∀ (n : ℕ) (x : Space d), ‖q n x‖ ^ 2 ≤ V * ((n : ℝ) + 1)) ∧
  ∃ v : ℕ → WhiteNoiseIndex d, Orthonormal ℝ v ∧ ∀ n : ℕ,
    ∃ R : Coord → (ℕ → C(Space d, ℝ)) × C(Space d, ℝ), Measurable R ∧
      S06CoordinateCovariant K (q n) v R ∧
      ∀ᵐ ω ∂P, ((fun k => H k ω), X n ω) = R (fun i => W (v i) ω)

/-- Producing step SV-02.6 (Lemma 2.5): compact suprema of the fixed finite-cutoff field
`Xₙ` are integrable ("integrable compact suprema", SV-06 standing facts). For the sharp choice
`Xₙ = Hₙ` this is `HigherDimLFPP.IsBandVersion.integrable_iSup_abs_of_isCompact`. -/
def S02CompactSupInput {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (X : ℕ → Ω → C(Space d, ℝ)) : Prop :=
  ∀ (Kc : Set (Space d)), IsCompact Kc → ∀ n : ℕ,
    Integrable (fun ω => ⨆ x : Kc, |X n ω x|) P

/-- Producing step SV-02.12 (Lemma 2.7 / (2.16)) on the compact separated buffered family of
deterministic center pairs of the target menus of Lemma 5.3, as used in the proof of
Proposition 6.2, text lines 1470–1473: the lower median of `Dₙ(z₀,z₁;U)` is positive and its
logarithm differs from `log bₙ` by at most `C√(n+1)`, uniformly over the family and `n ≥ 1`
(measurability of the distance included). For the sharp model it follows, with no input, from
the landed Lemma 2.7 and the separation/clearance of the menu (`S06/SharpLemma27.lean`). -/
def S02CenterPairQuantileInput {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (ξ : ℝ) (X : ℕ → Ω → C(Space d, ℝ)) (U : Set (Space d))
    (Menu : ℕ → Finset (NetworkGeometry d)) (b : ℕ → ℝ) : Prop :=
  ∃ Cq : ℝ, ∀ (n m : ℕ), 1 ≤ n → ∀ T ∈ Menu m,
    Measurable (fun ω => (weightedDistanceIn ξ (X n ω) U (T.center 0) (T.center 1)).toReal) ∧
    0 < LQGMetric.lowerQuantile
      (P.map fun ω => (weightedDistanceIn ξ (X n ω) U (T.center 0) (T.center 1)).toReal)
      (1 / 2) ∧
    |Real.log (LQGMetric.lowerQuantile
      (P.map fun ω => (weightedDistanceIn ξ (X n ω) U (T.center 0) (T.center 1)).toReal)
      (1 / 2)) - Real.log (b n)| ≤ Cq * Real.sqrt ((n : ℝ) + 1)

/-- Producing step SV-04.12 (end of §4.1 / Proposition 4.4: "`Qa ≤ Qp`"), the order of the
annular exponent and the upper point exponent, used to choose `α` in (5.8) and to reduce
Proposition 6.2 to excluding a positive gap. -/
def S04ExponentOrderInput (Qa Qp : ℝ) : Prop := Qa ≤ Qp

/-! ### Inputs from §5 -/

/-- Producing step SV-05.2 ((5.2)–(5.3), first half of Lemma 5.1): the crossing envelope has
the annular exponent, `log₂ Cₙ / n → -(1-ξQa)`. -/
def S05CrossingEnvelopeExponentInput (Cn : ℕ → ℝ) (ξ Qa : ℝ) : Prop :=
  Tendsto (fun n : ℕ => Real.log (Cn n) / (n : ℝ)) atTop (𝓝 (-(1 - ξ * Qa) * Real.log 2))

/-- Producing step SV-05.3 (second half of Lemma 5.1 and (5.4)): one strictly increasing
contact sequence along which both the point quantile `bₙ` and the point envelope `Bₙ` of (4.11)
have exponent `-(1-ξQp)`. -/
def S05ContactSequenceInput (b B : ℕ → ℝ) (ξ Qp : ℝ) (N : ℕ → ℕ) : Prop :=
  StrictMono N ∧
    Tendsto (fun j => Real.log (b (N j)) / (N j : ℝ)) atTop (𝓝 (-(1 - ξ * Qp) * Real.log 2)) ∧
    Tendsto (fun j => Real.log (B (N j)) / (N j : ℝ)) atTop (𝓝 (-(1 - ξ * Qp) * Real.log 2))

/-- Producing steps SV-05.1–SV-05.3 (the low crossing quantile and `Cₙ = cₙ` at contacts), as
used in the proof of Proposition 6.2, text line 1444: "A reference crossing of cost at most
`2Cₙ` exists with a fixed positive probability." `Crosses` is the macroscopic crossing geometry
of Lemma 5.3. The event need not be measurable (outer probability). -/
def S05ContactCrossingInput {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (ξ : ℝ)
    (X : ℕ → Ω → C(Space d, ℝ)) (U : Set (Space d)) (Crosses : (ℝ → Space d) → Prop)
    (Cn : ℕ → ℝ) (N : ℕ → ℕ) : Prop :=
  ∃ p₀ : ℝ, 0 < p₀ ∧ ∀ j : ℕ, ENNReal.ofReal p₀ ≤ P {ω | ∃ (γ : ℝ → Space d) (x y : Space d),
    Crosses γ ∧ HigherDimLQGMetric.IsPiecewiseC1Path γ x y ∧ MapsTo γ (Icc 0 1) U ∧
    weightedLength ξ (X (N j) ω) γ < ENNReal.ofReal (3 / 2 * Cn (N j))}

/-- Producing steps SV-05.8–SV-05.9 (the deterministic target catalogue of Lemma 5.3, text
lines 1269–1283): at depth `m` a finite menu of at most `A·2^{2dm}` deterministic target data
(pairs of mesh centers, coordinates and buffered grid intervals) with ambient region `U`,
centers in the compact working region, targets of radius `≤ C_W 2^{-m}` and intervals of length
`≥ c_I 2^{-m}`. -/
def S05TargetMenuInput {d : ℕ} (U : Set (Space d)) (Kwork : Set (Space d))
    (Menu : ℕ → Finset (NetworkGeometry d)) (A CW cI : ℝ) : Prop :=
  0 < A ∧ ∀ m : ℕ, ((Menu m).card : ℝ) ≤ A * (2 : ℝ) ^ (2 * d * m) ∧ ∀ T ∈ Menu m,
    T.ambient = U ∧ (∀ i, T.center i ∈ Kwork) ∧
    (∀ i, ∀ x ∈ T.target i, ‖x - T.center i‖ ≤ CW * (2 : ℝ) ^ (-(m : ℝ))) ∧
    (∀ i, cI * (2 : ℝ) ^ (-(m : ℝ)) ≤ T.right i - T.left i)

/-- Producing steps SV-05.9 and SV-05.13 (Lemmas 5.3 and 5.4, (5.7) and (5.10), text lines
1269–1330), with the cost bound `L Cₙ`: for every probability tolerance there is `M` such that
for `m ≥ M`, `n ≥ m + C₀` an event of probability at least `1-a` holds on which every crossing
path of cost at most `L Cₙ` has, in each of the two slabs, an arm (parameter interval
`[u,u']`) inside the target of a datum `T` of the deterministic menu, crossing its buffered grid
interval, such that the barrier (5.9) averaged along **every** measurable section of the arm is
at most `εm`. -/
def S05CheapArmsInput {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (ξ α ε L : ℝ)
    (H X : ℕ → Ω → C(Space d, ℝ)) (U : Set (Space d)) (Crosses : (ℝ → Space d) → Prop)
    (Cn : ℕ → ℝ) (Menu : ℕ → Finset (NetworkGeometry d)) (C₀ : ℕ) : Prop :=
  ∀ a : ℝ, 0 < a → ∃ M : ℕ, ∀ m n : ℕ, M ≤ m → m + C₀ ≤ n →
    ∃ G : Set Ω, MeasurableSet G ∧ 1 - a ≤ P.real G ∧ ∀ ω ∈ G,
      ∀ (γ : ℝ → Space d) (x y : Space d), Crosses γ →
        HigherDimLQGMetric.IsPiecewiseC1Path γ x y → MapsTo γ (Icc 0 1) U →
        weightedLength ξ (X n ω) γ ≤ ENNReal.ofReal (L * Cn n) →
        ∃ T ∈ Menu m, ∀ i : Fin 2, ∃ u u' : ℝ, 0 ≤ u ∧ u < u' ∧ u' ≤ 1 ∧
          MapsTo γ (Icc u u') (T.target i) ∧
          Icc (T.left i) (T.right i) ⊆ T.coord i '' (γ '' Icc u u') ∧
          ∀ σ : ℝ → Space d, Measurable σ →
            (∀ t ∈ Icc (T.left i) (T.right i), σ t ∈ γ '' Icc u u' ∧ T.coord i (σ t) = t) →
            (T.right i - T.left i)⁻¹ * ∫ t in Icc (T.left i) (T.right i),
              s06_barrier (fun k => H k ω) m n (T.center i) α (σ t) ≤ ε * m

/-- Producing step SV-05.15 (Lemma 5.5, (5.12), text lines 1334–1351): for every deterministic
center `z` of the compact working region (the event may depend on `z`), with probability
`≥ 1-a` for `m ≥ M`, `n ≥ m`, simultaneously for all `x` within `C_att 2^{-m}` of `z` and all
`u ≥ 0`, `Z_{m,n,z}(x) ≤ u` implies `Dₙ(x,z;U) ≤ Bₙ exp(-(ξQp log 2-ε₁)m + ξu)`. -/
def S05AttachmentInput {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (ξ α Qp ε₁ Catt : ℝ) (H X : ℕ → Ω → C(Space d, ℝ)) (U Kwork : Set (Space d))
    (B : ℕ → ℝ) : Prop :=
  ∀ a : ℝ, 0 < a → ∃ M : ℕ, ∀ m n : ℕ, M ≤ m → m ≤ n → ∀ z ∈ Kwork,
    ∃ E : Set Ω, MeasurableSet E ∧ 1 - a ≤ P.real E ∧ ∀ ω ∈ E,
      ∀ x ∈ Metric.closedBall z (Catt * (2 : ℝ) ^ (-(m : ℝ))), ∀ u : ℝ, 0 ≤ u →
        s06_barrier (fun k => H k ω) m n z α x ≤ u →
          weightedDistanceIn ξ (X n ω) U x z ≤
            ENNReal.ofReal (B n * Real.exp (-(ξ * Qp * Real.log 2 - ε₁) * m + ξ * u))

end PositiveQMetric
