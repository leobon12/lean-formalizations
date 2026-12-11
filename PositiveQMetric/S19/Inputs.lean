import PositiveQMetric.Field.WhiteNoise
import PositiveQMetric.Metric.Internal
import PositiveQMetric.S12.Inputs
import PositiveQMetric.Assembly.Interfaces
import HigherDimLFPP.Exist.Discretize

/-!
# Inputs to §§13.8–13.9 from other paper sections

Each predicate below records a producing result, never a conclusion of an
SV-19 step. Existing shared vocabulary and the already declared intrinsic
rational-access predicate are reused. These predicates are not proved here.
-/

noncomputable section
open Set MeasureTheory
open scoped ENNReal Pointwise

namespace PositiveQMetric

/-- SV-13.3, display (13.2), paper p. 52, text lines 2771–2777:
for every η>0 there is Cη≥1 with the two displayed raw-scale ratio bounds
for every 0<r≤R. Positivity of the raw scales is supplied separately when
they are used, just as in the source's definition of the local unit. -/
def S19RawScaleComparisonInput (c : ℝ → ℝ) (ξ Q : ℝ) : Prop :=
  ∀ η : ℝ, 0 < η → ∃ C : ℝ, 1 ≤ C ∧
    ∀ r R : ℝ, 0 < r → r ≤ R →
      C⁻¹ * (r / R) ^ (ξ * Q + η) ≤ c r / c R ∧
        c r / c R ≤ C * (r / R) ^ (ξ * Q - η)

/-- SV-12.5, Corollary 12.12, paper p. 46, text lines 2448–2450:
for every fixed deterministic connected open U and fixed x,y∈U, the actual
internal distance is finite almost surely. Deterministic parameters precede
the probability quantifier; no simultaneous all-point finiteness is assumed. -/
def S19DeterministicPointFinitenessInput {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (E : Ω → ExtMetric (Space d)) : Prop :=
  ∀ U : Set (Space d), IsOpen U → IsConnected U →
    ∀ (x y : Space d) (hx : x ∈ U) (hy : y ∈ U),
      ∀ᵐ ω ∂P, (E ω).internal U (⟨x, hx⟩, ⟨y, hy⟩) < ∞

/-- SV-11.16, Proposition 12.7: the exact existing predicate for intrinsic
rational access in every open neighborhood of every nonsingular point.
This transparent alias keeps the S19 dependency list in one module. -/
def S19IntrinsicRationalAccessInput {d : ℕ} (D : ExtMetric (Space d)) : Prop :=
  LocalIntrinsicRationalDensityInput D

/-! ## Inputs of SV-19.4 in the assembly vocabulary

`Assembly.Canonical` is the fixed-normalization projection of one joint LFPP
subsequential limit. The paper's *canonical weak class* consists of its
deterministic positive multiples (normalized deterministic renormalizations,
§13 opening and Proposition 13.11). The two predicates below are therefore
stated for positive multiples of `Canonical ∧ PreStrong` rules. -/

/-- The paper's literal radius-`r` fixed-shape crossing of a distance function:
the infimum of `D` between two fixed template sets dilated by `r`
(text line 4545, "a fixed-shape radius-r crossing"). -/
def s19Crossing {d : ℕ} (D : Space d × Space d → ℝ≥0∞) (K₁ K₂ : Set (Space d))
    (r : ℝ) : ℝ≥0∞ :=
  ⨅ x ∈ r • K₁, ⨅ y ∈ r • K₂, D (x, y)

/-- Lower `q`-quantile of an extended random variable (the convention of
`Assembly.crossingQuantile`). -/
def s19LowerQuantile {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (X : α → ℝ≥0∞) (q : ℝ≥0∞) : ℝ≥0∞ :=
  sInf {m : ℝ≥0∞ | q ≤ μ {a | X a ≤ m}}

/-- The radius-`r` crossing normalized by `exp(ξ h_r(0))`, as a function of the
field: `e^{-ξ h_r(0)}` times the fixed-shape radius-`r` crossing (line 4545). -/
def s19NormalizedCrossing (p : Assembly.Parameters) (D : Assembly.Rule p)
    (K₁ K₂ : Set (Space p.d)) (r : ℝ) (h : Distribution p.d) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.exp (-(p.ξ.1 * HigherDimLQGMetric.sphereAvg h r 0))) *
    s19Crossing (D h) K₁ K₂ r

/-- **Producers of the first assertion of SV-19.4** (blueprint inputs U6, U7):
Proposition 13.11 / SV-15.7–SV-15.9 (PR-SV-15), applied to the exact LFPP
coordinate change (2.7) (`D_h^ε(rx,ry)=r D^{ε/r}_{h(r·)}(x,y)`, F-0) and to the
bounded deterministic normalizer ratios `r a_{ε/r}/a_ε` of Theorem 11.1
(U7; XR-F01's pinned-median adapter, PR-SV-10/PR-SV-13).
Source, text lines 4540–4541: "The transformed assignment
`E^[r]_g(x,y)=E_{g(·/r)}(rx,ry)` is in the canonical weak class by the LFPP
coordinate change, uniform normalizer ratios and Proposition 13.11."
Proposition 13.11, lines 3330–3333: "The family of normalized deterministic
recenterings and rescalings of canonical weak assignments is closed under
enhanced subsequential limits whenever its quantitative constants are uniform.
A limiting pair has rational evaluation consistency, buffered finite-path
recovery, simultaneous Weyl scaling, ..."

Membership in the canonical weak class is stated in the assembly vocabulary:
the transformed rule is a deterministic positive multiple `b·E` of a rule `E`
that is `Canonical` and `PreStrong`, as rules on the whole source input class
(field plus possibly dependent continuous function; the transformed rule's
simultaneous Weyl scaling is part of 13.11's conclusion). Nothing is asserted
about the multiplier `b` beyond positivity; in particular no proportionality
to the original rule `D` is assumed (that is SV-19.4's use of 13.31). -/
def S19RescaledWeakClassInput (p : Assembly.Parameters) : Prop :=
  Assembly.UniformEstimates p →
    ∀ D : Assembly.Rule p, Assembly.Canonical p D → Assembly.PreStrong p D →
      ∀ r : Scale, ∃ (b : ℝ) (E : Assembly.Rule p),
        0 < b ∧ Assembly.Canonical p E ∧ Assembly.PreStrong p E ∧
        ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
          (g : Ω → Distribution p.d), HigherDimLQGMetric.IsLGFPlusCont g P →
            ∀ᵐ ω ∂P, ∀ x y : Space p.d,
              D (HigherDimLQGMetric.affineComp r.1⁻¹ 0 (g ω)) (r.1 • x, r.1 • y) =
                ENNReal.ofReal b * E (g ω) (x, y)

/-- **Uniform crossing quantiles** (blueprint input U4; §13 opening item 3 and
(13.1)–(13.2), SV-13.3, PR-SV-13; uniformity of the constants under rescaling,
Proposition 13.11, SV-15.9). Blueprint U4: "normalized crossings are positive
finite with uniform quantiles". Source, line 4546: "Uniform crossing quantiles
make `k(r)` comparable to `c_r`, with constants independent of `r`."

For a canonical `PreStrong` rule with raw profile `raw D` and each fixed
crossing template (two disjoint boundary sets of a centered annulus), each
fixed quantile level `q∈(0,1)` has deterministic `0<m≤M` with
`m c_r ≤ quantile_q(e^{-ξh_r(0)} × radius-r crossing) ≤ M c_r` for every `r>0`.
Measurability of the radius-one crossing variable, which every moment
statement of SV-13.3 presupposes, and positivity of the raw profile at every
radius (SV-15.9: "Its deterministic raw profile is positive and finite"),
are included. -/
def S19UniformCrossingQuantileInput (p : Assembly.Parameters)
    (raw : Assembly.Rule p → ℝ → ℝ) : Prop :=
  Assembly.UniformEstimates p →
    ∀ D : Assembly.Rule p, Assembly.Canonical p D → Assembly.PreStrong p D →
      (∀ r : ℝ, 0 < r → 0 < raw D r) ∧
      ∀ a b : ℝ, 0 < a → a < b →
        Measurable (fun h : Distribution p.d =>
          s19Crossing (D h) (frontier (Assembly.box a 0)) (frontier (Assembly.box b 0)) 1) ∧
        ∀ q : ℝ≥0∞, 0 < q → q < 1 → ∃ m M : ℝ, 0 < m ∧ m ≤ M ∧
          ∀ r : ℝ, 0 < r →
            ENNReal.ofReal (m * raw D r) ≤
              s19LowerQuantile (HigherDimLQGMetric.normLGFLaw p.d)
                (s19NormalizedCrossing p D (frontier (Assembly.box a 0))
                  (frontier (Assembly.box b 0)) r) q ∧
            s19LowerQuantile (HigherDimLQGMetric.normLGFLaw p.d)
                (s19NormalizedCrossing p D (frontier (Assembly.box a 0))
                  (frontier (Assembly.box b 0)) r) q ≤
              ENNReal.ofReal (M * raw D r)

/-- **U7, the exact convolution LFPP coordinate change** (blueprint SV-19
conventions; §2, (2.6)–(2.7); producer F-0 / §2): "the exact convolution LFPP
identity, for fixed `r>0,z`, is
`D_h^ε(rx+z,ry+z; rU+z)=r D_[h(r·+z)]^(ε/r)(x,y;U)`", here at `z = 0`. It is a
deterministic identity of the F-0 objects `lfppDistanceIn` (change of variables
in the mollification and in the piecewise-`C¹` path integral). It is **proved**,
for every parameter set, by `s19_lfpp_coordinate_change`
(`S19/LFPPCoordinate.lean`); it stays here as a named predicate only so that
statements can cite it. The companion constant shift `D^ε_{h+c}=e^{ξc}D^ε_h` is
proved in `S19/RegularVariation.lean`. -/
def S19LFPPCoordinateChangeInput (p : Assembly.Parameters) : Prop :=
  ∀ (r ε : Scale) (h : Distribution p.d) (U : Set (Space p.d)) (x y : Space p.d),
    lfppDistanceIn p.ξ.1 p.ρ ε h (r.1 • U) (r.1 • x) (r.1 • y) =
      ENNReal.ofReal r.1 * lfppDistanceIn p.ξ.1 p.ρ ⟨ε.1 / r.1, div_pos ε.2 r.2⟩
        (HigherDimLQGMetric.affineComp r.1 0 h) U x y

/-- Crossing of a distance function between two arbitrary sets (used for the
translated fixed-shape templates). -/
def s19CrossingSets {d : ℕ} (D : Space d × Space d → ℝ≥0∞) (A B : Set (Space d)) : ℝ≥0∞ :=
  ⨅ x ∈ A, ⨅ y ∈ B, D (x, y)

/-- **Producers of translation covariance** (blueprint SV-19.5 input "translation
covariance"; Proposition 13.11 / SV-15.7–SV-15.9, PR-SV-15, applied to the exact
LFPP translation identity `D_h^ε(x+z,y+z)=D_{h(·+z)}^ε(x,y)` of §2 with the
*same* normalizer). Proposition 13.11, lines 3330–3333: "The family of
normalized deterministic recenterings and rescalings of canonical weak
assignments is closed under enhanced subsequential limits whenever its
quantitative constants are uniform."

The recentered assignment `E^{(z)}_g(x,y)=E_{g(·−z)}(x+z,y+z)` is a positive
multiple of a `Canonical ∧ PreStrong` rule, as rules on the whole source input
class. As for `S19RescaledWeakClassInput`, nothing is assumed about the
multiplier beyond positivity; its identification with one is proved
(`S19/Translation.lean`). -/
def S19TranslatedWeakClassInput (p : Assembly.Parameters) : Prop :=
  ∀ D : Assembly.Rule p, Assembly.Canonical p D → Assembly.PreStrong p D →
    ∀ z : Space p.d, ∃ (b : ℝ) (E : Assembly.Rule p),
      0 < b ∧ Assembly.Canonical p E ∧ Assembly.PreStrong p E ∧
      ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (g : Ω → Distribution p.d), HigherDimLQGMetric.IsLGFPlusCont g P →
          ∀ᵐ ω ∂P, ∀ x y : Space p.d,
            D (HigherDimLQGMetric.affineComp 1 (-z) (g ω)) (x + z, y + z) =
              ENNReal.ofReal b * E (g ω) (x, y)

/-- **Uniform crossing quantiles in the center** (blueprint input U4; §13
opening item 2, (13.1): constants "uniform near faces and corners" and
`sup_{r,z}`; SV-13.3, PR-SV-13; uniform under 13.11). For a canonical `PreStrong`
rule, each fixed unit-radius crossing template translated to an arbitrary center
`z`, normalized by `e^{−ξh_1(z)}`, has `q`-quantiles in `[m c_1, M c_1]` with
`0<m≤M` independent of `z`. Positivity of `c_1` and measurability of the
centered crossing variable are included. -/
def S19CenteredCrossingQuantileInput (p : Assembly.Parameters)
    (raw : Assembly.Rule p → ℝ → ℝ) : Prop :=
  ∀ D : Assembly.Rule p, Assembly.Canonical p D → Assembly.PreStrong p D →
    0 < raw D 1 ∧
    ∀ a b : ℝ, 0 < a → a < b →
      Measurable (fun h : Distribution p.d =>
        s19CrossingSets (D h) (frontier (Assembly.box a 0)) (frontier (Assembly.box b 0))) ∧
      ∀ q : ℝ≥0∞, 0 < q → q < 1 → ∃ m M : ℝ, 0 < m ∧ m ≤ M ∧
        ∀ z : Space p.d,
          ENNReal.ofReal (m * raw D 1) ≤
            s19LowerQuantile (HigherDimLQGMetric.normLGFLaw p.d)
              (fun h => ENNReal.ofReal (Real.exp (-(p.ξ.1 * HigherDimLQGMetric.sphereAvg h 1 z))) *
                s19CrossingSets (D h) ((· + z) '' frontier (Assembly.box a 0))
                  ((· + z) '' frontier (Assembly.box b 0))) q ∧
          s19LowerQuantile (HigherDimLQGMetric.normLGFLaw p.d)
              (fun h => ENNReal.ofReal (Real.exp (-(p.ξ.1 * HigherDimLQGMetric.sphereAvg h 1 z))) *
                s19CrossingSets (D h) ((· + z) '' frontier (Assembly.box a 0))
                  ((· + z) '' frontier (Assembly.box b 0))) q ≤
            ENNReal.ofReal (M * raw D 1)

/-- **Enhanced subsequential compactness with the §12 normalizing-variable facts**
(blueprint SV-19.9/.10 inputs: "For every enhanced coupled subsequence of
`M_ε=a_ε⁻¹D_h^ε` with canonical limit `E`" and "tight enhanced extraction").
Producers: SV-11.2 (Proposition 12.3's enhanced extraction, PR-SV-11 / I08),
with Lemma 12.8 (SV-11.18–SV-11.19, buffered recovery with fixed rational
endpoints, which uses the retained rational array) and Lemma 12.5 (SV-11.12,
compact extraction) holding on the enhanced realization.

Every cutoff sequence has a subsequence and a coupled joint limit (the
assembly's `IsCoupledLimit`) on which, almost surely, the normalized prelimit
reference variables have upper limit at most the limit's open-cube internal
distance `E(0,e₁;B₂)` (12.8) and lower limit at least its closed-cube
constrained distance (12.5). -/
def S19EnhancedCompactnessInput (p : Assembly.Parameters) : Prop :=
  ∀ ε : ℕ → Scale, Filter.Tendsto ε Filter.atTop Assembly.smallScales →
    ∃ (φ : ℕ → ℕ) (C : Assembly.Coupling p), StrictMono φ ∧
      Assembly.IsCoupledLimit p (ε ∘ φ) C ∧
      (∀ᵐ ω ∂C.P, Filter.limsup (fun n => Assembly.normalizedReference p (ε (φ n)) (C.fields n ω))
          Filter.atTop ≤
        Assembly.internal (C.metric ω) (HigherDimLFPP.cube p.d) 0 (HigherDimLFPP.e₁ p.d)) ∧
      (∀ᵐ ω ∂C.P,
        LQGMetric.MetricGeometry.internalEDist
            ((C.metric ω).toExtMetric.pt '' HigherDimLFPP.DGZ.cbox (0 : Space p.d) 2)
            ((C.metric ω).toExtMetric.pt 0) ((C.metric ω).toExtMetric.pt (HigherDimLFPP.e₁ p.d))
          ≤ Filter.liminf (fun n => Assembly.normalizedReference p (ε (φ n)) (C.fields n ω))
              Filter.atTop)

end PositiveQMetric
