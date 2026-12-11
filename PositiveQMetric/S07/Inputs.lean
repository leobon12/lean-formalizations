import PositiveQMetric.S03.Inputs
import PositiveQMetric.S03.Quantile
import PositiveQMetric.Prelim.E22BufferedFamily
import PositiveQMetric.S04.PathStops
import HigherDimLQGMetric.DGZ.FunctionalsMeas
import HigherDimLFPP.Exist.Quantile
import HigherDimLFPP.Field.OscBlock

/-!
# Exact outstanding predecessors of §7

Only results produced in earlier sections belong here. In particular no
large-gap crossing comparison, uniform B-normalized moment, weighted
upper routing, endpoint repair, or short-bridge estimate is an input.
-/

noncomputable section
open MeasureTheory Filter Topology Set
open scoped ENNReal

namespace PositiveQMetric

/-- Producing step SV-02.6, Lemma 2.5(3)/(2.14): polynomial-neighborhood
oscillation tail on each fixed compact cube. `H` is the sharp field. The
continuum pair version follows from the cutoff grid version by fixed enlargement. -/
def E21PolynomialOscillationInput {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (H : ℕ → Space d → Ω → ℝ) : Prop :=
  ∀ R A b : ℝ, 0 < R → 0 < A → 0 ≤ b → ∀ t : ℝ, 0 < t →
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∃ m0 : ℕ, ∀ m : ℕ, m0 ≤ m →
      MeasurableSet {ω | ∃ x ∈ HigherDimLFPP.DGZ.cbox 0 R,
        ∃ y ∈ HigherDimLFPP.DGZ.cbox 0 R,
          ‖x - y‖ ≤ A * (1 + (m : ℝ)) ^ b * rscale m ∧
          t * m < |H m x ω - H m y ω|} ∧
      P {ω | ∃ x ∈ HigherDimLFPP.DGZ.cbox 0 R,
        ∃ y ∈ HigherDimLFPP.DGZ.cbox 0 R,
          ‖x - y‖ ≤ A * (1 + (m : ℝ)) ^ b * rscale m ∧
          t * m < |H m x ω - H m y ω|} ≤
        ENNReal.ofReal (C * Real.exp (-c * (m : ℝ)^2 / Real.log (m + 2)))

/-- Producing step SV-04.6, the ambient-field specialization of Lemma 4.3.
The mesh-shell template is (r,2r); the source's intrinsic-anchor version
implies this specialization for the actual continuous ambient fields. -/
def S04WeightedErasureInput (d : ℕ) : Prop :=
  ∀ (ξ : ℝ), 0 < ξ → ∀ (φ ψ : Space d → ℝ), Continuous φ → Continuous ψ →
    ∀ (U : Set (Space d)), IsCompact U → Convex ℝ U →
    ∀ (r a osc : ℝ) (L : ℕ), 0 < r → 0 < a → 0 ≤ osc →
    ∀ bad : (Fin d → ℤ) → Prop, S04.BadComponentsSmall bad L →
    (∀ z, (∃ x ∈ U, ∀ i, |x i - HigherDimLFPP.DGZ.latPt r z i| ≤ r) →
      ¬ bad z → r * a ≤ HigherDimLQGMetric.DGZ.acrossDist ξ ψ
      (HigherDimLFPP.DGZ.latPt r z) (2*r) r) →
    (∀ x ∈ U, ∀ y ∈ U, ‖x-y‖ ≤ 8 * Real.sqrt d * (L+1) * r →
      |φ x - φ y| ≤ osc) →
    ∀ x ∈ U, ∀ y ∈ U,
      (∃ i, 6 * ((L : ℝ)+1) * r < |x i - y i|) →
      a * Real.exp (-2*ξ*osc) / (12 * Real.sqrt d * (L+1)) *
        HigherDimLFPP.lfppDistOn ξ φ U x y ≤
          HigherDimLFPP.lfppDistOn ξ (φ + ψ) U x y

/-- Producing step SV-04.9, Proposition 4.4: lower fixed annular quantile
has logarithmic exponent -χ. The crossing carrier is R8's actual acrossDist. -/
def S04AnnularQuantileRateInput {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (H : ℕ → Space d → Ω → ℝ) (ξ R χ : ℝ) (p0 : ℝ≥0∞) : Prop :=
  Tendsto (fun n : ℕ => Real.log (LQGMetric.lowerQuantile
    (P.map (fun ω => HigherDimLQGMetric.DGZ.acrossDist ξ (fun z => H n z ω)
      0 (2*R) R)) p0) / (n : ℝ)) atTop (nhds (-χ * Real.log 2))

/-- Producing steps SV-02 and SV-04.2, (2.10)/(4.1): deleting exactly `m`
scales from cutoff `j+m`, in one fixed convention. The fields `G` and `F`
are the actual coarse and fine parts; their independent entire-process
scaling law includes translations about every deterministic center. -/
def S02ExactIndependentSplitInput {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (X : ℕ → Space d → Ω → ℝ)
    (hX : ∀ j ω, Continuous (fun x => X j x ω))
    (G F : ℕ → ℕ → Ω → C(Space d, ℝ)) : Prop :=
  (∀ j m, Measurable (G j m) ∧ Measurable (F j m)) ∧
  (∀ j m, ∀ᵐ ω ∂P, ∀ x, X (j+m) x ω = G j m ω x + F j m ω x) ∧
  (∀ j m, ProbabilityTheory.IndepFun (G j m) (F j m) P) ∧
  (∀ j m z, ProbabilityTheory.IdentDistrib
    (fun ω => (F j m ω).comp
      ⟨fun x => z + ((2 : ℝ)^m)⁻¹ • x, by fun_prop⟩)
    (fun ω => (⟨fun x => X j x ω, hX j ω⟩ : C(Space d, ℝ))) P P)

/-- Producing step SV-02.6, Lemma 2.5(1): the fixed-domain coarse
supremum estimate for a bounded number of deleted scales. Positivity and
unit mass of the mollifier give the same estimate in the convolution model. -/
def S02BoundedCoarseSupInput {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (G : ℕ → ℕ → Ω → C(Space d, ℝ)) : Prop :=
  ∀ u : ℝ, 0 < u → ∀ M : ℕ, ∃ C : ℝ, 0 < C ∧
    ∀ j m : ℕ, m ≤ M →
      Integrable (fun ω => Real.exp (u * (⨆ z : HigherDimLFPP.Osc.box (0 : Space d) 2,
        G j m ω z))) P ∧
      (∫ ω, Real.exp (u * (⨆ z : HigherDimLFPP.Osc.box (0 : Space d) 2,
        G j m ω z)) ∂P) ≤ C

/-- Producing step SV-06.19, Corollary 6.3/(6.6), specialized to the fixed
reference geometry. The finite-cutoff powers are integrable before their
ordinary real integrals and roots are used. The source range is
`0 < p < 2 Q / ξ`, imposed when the predecessor is applied. -/
def S06ReferenceMomentInput {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (X : ℕ → Space d → Ω → ℝ) (ξ p Q : ℝ) : Prop :=
  (∀ n, Integrable (fun ω =>
    (HigherDimLFPP.lfppDistance d ξ (fun x => X n x ω)) ^ p) P) ∧
  Tendsto (fun n : ℕ => Real.log
    ((∫ ω, (HigherDimLFPP.lfppDistance d ξ (fun x => X n x ω)) ^ p ∂P) ^ (1 / p)) / n)
    atTop (nhds (-(1 - ξ * Q) * Real.log 2))

/-- Literal local supremum in the endpoint construction, (4.13). -/
def s07_localSup {d : ℕ} (f : C(Space d, ℝ)) (x : Space d)
    (A a : ℝ) (k : ℕ) : ℝ :=
  ⨆ z : HigherDimLFPP.Osc.box x (A * (1 + (k : ℝ)) ^ a * rscale k), f z

/-- Literal fixed-region supremum in the macroscopic core construction. -/
def s07_globalSup {d : ℕ} (f : C(Space d, ℝ)) (R : ℝ) : ℝ :=
  ⨆ z : HigherDimLFPP.Osc.box (0 : Space d) R, f z

/-- Necessary unnormalized local helper of producing step SV-04.14,
raw edge-cost construction in Lemma 4.5, paper text lines 1164–1171.
This retains the actual edge threshold before division by `s_n`; it is
not a consequence of the normalized statement alone. The entire helper
is an outstanding earlier-section proof obligation. The high-quantile
threshold is chosen by Proposition 3.3 and is uniform over the later
choice of buffered geometry. -/
def S04RawCoreConstructionInput {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (H X : ℕ → Ω → C(Space d, ℝ)) (ξ Qp : ℝ) : Prop :=
  0 < Qp → ∃ q0 : ℝ, 0 < q0 ∧ q0 < 1 ∧ ∀ q : ℝ, q0 < q → q < 1 →
    ∀ {ι : Type} (Γ : E22BufferedFamily d ι),
    ∃ C A a R c : ℝ, 0 < C ∧ 0 < A ∧ 0 ≤ a ∧ 0 < R ∧ 0 < c ∧
    ∃ j0 : ℕ, ∃ T : ℕ → ι → Ω → ℕ,
      (∀ n g, Measurable (T n g)) ∧
      (∀ n g ω, T n g ω ≤ n+1) ∧
      (∀ n g r, j0 ≤ r → P.real {ω | r < T n g ω} ≤
        C * Real.exp (-c * (r : ℝ)^2 / Real.log (r+2))) ∧
      (∀ n g ω, T n g ω ≤ n →
        HigherDimLFPP.lfppDistOn ξ (X n ω) (Γ.domain g) (Γ.x g) (Γ.y g) ≤
          (if T n g ω < n then
            C * Real.exp (C * (T n g ω : ℝ)) * rscale (T n g ω) *
              pointQuantile P X ξ q (n-T n g ω) *
                Real.exp (ξ * s07_globalSup (H (T n g ω) ω) R)
           else C * Real.exp (C * (n : ℝ)) * rscale n *
              Real.exp (ξ * s07_globalSup (X n ω) R)) +
          C * (∑ k ∈ Finset.range n,
            (1 + (k : ℝ)) ^ a * rscale k * pointQuantile P X ξ q (n-k) *
              (Real.exp (ξ * s07_localSup (H k ω) (Γ.x g) A a k) +
               Real.exp (ξ * s07_localSup (H k ω) (Γ.y g) A a k))) +
          C * (1 + (n : ℝ)) ^ a * rscale n *
            (Real.exp (ξ * s07_localSup (X n ω) (Γ.x g) A a n) +
             Real.exp (ξ * s07_localSup (X n ω) (Γ.y g) A a n)))

/-- Producing step SV-02, Lemma 2.5(1), fixed-domain coarse and terminal
Gaussian supremum moments used explicitly in the proof of Lemma 4.5. -/
def S02GlobalSupMomentInput {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (H X : ℕ → Ω → C(Space d, ℝ)) : Prop :=
  ∀ u R : ℝ, 0 < u → 0 < R → ∃ C : ℝ, 0 < C ∧ ∀ k : ℕ,
    (Integrable (fun ω => Real.exp (u * s07_globalSup (H k ω) R)) P ∧
      (∫ ω, Real.exp (u * s07_globalSup (H k ω) R) ∂P) ≤
        Real.exp (C * (k+1))) ∧
    (Integrable (fun ω => Real.exp (u * s07_globalSup (X k ω) R)) P ∧
      (∫ ω, Real.exp (u * s07_globalSup (X k ω) R) ∂P) ≤
        Real.exp (C * (k+1)))

/-- Producing steps SV-02.4–5, Lemma 2.5(2), fixed-enlargement case.
The actual coarse field after deleting `k` scales has the exact Gaussian
variance factor, uniformly in the retained cutoff `j`. Positive unit-mass
convolution bounds its supremum by that of `H_k` on a fixed enlargement.
The terminal field retains its uniformly bounded residual variance in the
constant. This is solely a field moment assertion, before any LFPP path
or normalized-distance moment is estimated. -/
def S02FixedCutoffLocalMomentInput {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (X : ℕ → Space d → Ω → ℝ)
    (G : ℕ → ℕ → Ω → C(Space d, ℝ)) : Prop :=
  ∀ u A : ℝ, 0 < u → 0 < A → ∃ C : ℝ, 0 < C ∧
    (∀ j k : ℕ, ∀ x : Space d,
      Integrable (fun ω => Real.exp (u * (⨆ z : HigherDimLFPP.Osc.box x
        (A * rscale k), G j k ω z))) P ∧
      (∫ ω, Real.exp (u * (⨆ z : HigherDimLFPP.Osc.box x
        (A * rscale k), G j k ω z)) ∂P) ≤
          C * (2 : ℝ) ^ (u ^ 2 * k / 2)) ∧
    (∀ n : ℕ, ∀ x : Space d,
      Integrable (fun ω => Real.exp (u * (⨆ z : HigherDimLFPP.Osc.box x
        (A * rscale n), X n z ω))) P ∧
      (∫ ω, Real.exp (u * (⨆ z : HigherDimLFPP.Osc.box x
        (A * rscale n), X n z ω)) ∂P) ≤
          C * (2 : ℝ) ^ (u ^ 2 * n / 2))

/-- Producing step SV-05.14 (the probability step of Lemma 5.5, paper
text lines 1300–1320): deterministic-center value and drifted barrier
tails. For every `a > 0`, uniformly over deterministic `z` in the compact
region `Kc`, all `m ≥ 1` and `n ≥ m`,
`P[|H_m(z)| > am] ≤ 2 exp(-a²m/(2 log 2))` and
`P[max_{0≤j≤n-m}(H_{m+j}(z) - H_m(z) - αj log 2)_+ > am] ≤ C_α exp(-αam)`;
for `am > 0` the maximum of positive parts exceeds `am` exactly when some
term does. -/
def S05CenterBarrierInput {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (H : ℕ → Ω → C(Space d, ℝ)) (α : ℝ) (Kc : Set (Space d)) : Prop :=
  ∃ Cα : ℝ, 0 < Cα ∧ ∀ a : ℝ, 0 < a → ∀ z ∈ Kc, ∀ m : ℕ, 1 ≤ m → ∀ n : ℕ, m ≤ n →
    P {ω | a * m < |H m ω z|} ≤
      ENNReal.ofReal (2 * Real.exp (-a ^ 2 * m / (2 * Real.log 2))) ∧
    P {ω | ∃ j ≤ n - m, a * m < H (m + j) ω z - H m ω z - α * j * Real.log 2} ≤
      ENNReal.ofReal (Cα * Real.exp (-α * a * m))

/-- Producing step SV-02.6 (Lemma 2.5(1),(3), (2.14) "also for terminal
convolutions"), in the form used by the terminal term of (4.12) at paper
line 1143 and by SV-05.15: on a fixed box, the terminal residual between
the model field `Yₙ` and the sharp field `Hₙ` is `o(n)` in probability,
with measurable events. For the sharp model `Y = H` it holds trivially
(`terminalResidual_sharp`). -/
def S02TerminalResidualInput {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (H Y : ℕ → Ω → C(Space d, ℝ)) : Prop :=
  ∀ R t : ℝ, 0 < R → 0 < t →
    (∀ n : ℕ, MeasurableSet {ω | ∃ y ∈ HigherDimLFPP.DGZ.cbox (0 : Space d) R,
      t * n < |Y n ω y - H n ω y|}) ∧
    Tendsto (fun n : ℕ => P {ω | ∃ y ∈ HigherDimLFPP.DGZ.cbox (0 : Space d) R,
      t * n < |Y n ω y - H n ω y|}) atTop (nhds 0)

/-- Producing steps SV-01.19/(2.10) and SV-02.13/E-23 (finite range after
deleting scales; compact support of `K` and `ρ`): the fine field after
deleting `m` scales has a finite dependence range in mesh units. Events
determined by its values on the mesh edge cubes `cbox (latPt r z) (2r)`,
`r = 2⁻ᵐ`, at sites more than `Rf` apart (maximum norm) satisfy the product
bound. -/
def S02FineFiniteRangeInput {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (F : ℕ → ℕ → Ω → C(Space d, ℝ)) : Prop :=
  ∃ Rf : ℕ, ∀ (j m : ℕ) (E : HigherDimLFPP.Perc.Zd d → Set Ω),
    (∀ z, MeasurableSet[MeasurableSpace.comap
      (fun ω (x : HigherDimLFPP.DGZ.cbox (HigherDimLFPP.DGZ.latPt (rscale m) z)
        (2 * rscale m)) => F j m ω x) MeasurableSpace.pi] (E z)) →
    HigherDimLFPP.Perc.ProductBound P E Rf

/-- Producing step SV-02.6, Lemma 2.5(3)/(2.14), with positivity and unit
mass of the mollifier (the coarse clause 3 of SV-07.2): on the working cube
`B₂`, the coarse part `G_{j,m}` after deleting `m` scales differs from the
sharp field `H_m` by more than `t m` with probability
`≤ C exp(-c m²/log(m+2))`, uniformly in the retained cutoff `j`. In the
sharp model `G_{j,m} = H_m` and the event is empty. -/
def S02CoarseSharpDeviationInput {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (G : ℕ → ℕ → Ω → C(Space d, ℝ)) (H : ℕ → Ω → C(Space d, ℝ)) : Prop :=
  ∀ t : ℝ, 0 < t → ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∃ m0 : ℕ, ∀ j m : ℕ, m0 ≤ m →
    MeasurableSet {ω | ∃ w ∈ HigherDimLFPP.DGZ.cbox (0 : Space d) 2,
      t * m < |G j m ω w - H m ω w|} ∧
    P {ω | ∃ w ∈ HigherDimLFPP.DGZ.cbox (0 : Space d) 2, t * m < |G j m ω w - H m ω w|} ≤
      ENNReal.ofReal (C * Real.exp (-c * (m : ℝ)^2 / Real.log (m + 2)))

/-- Producing step SV-02.6, Lemma 2.5(1): on the fixed region `B₂` the
coarse supremum after deleting `m` scales has exponential moments growing
at most exponentially in `m`, uniformly in the retained cutoff `j`. -/
def S02CoarseSupGrowthInput {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (G : ℕ → ℕ → Ω → C(Space d, ℝ)) : Prop :=
  ∀ u : ℝ, 0 < u → ∃ C : ℝ, 0 < C ∧ ∀ j m : ℕ,
    Integrable (fun ω => Real.exp (u * (⨆ z : HigherDimLFPP.Osc.box (0 : Space d) 2,
      G j m ω z))) P ∧
    (∫ ω, Real.exp (u * (⨆ z : HigherDimLFPP.Osc.box (0 : Space d) 2, G j m ω z)) ∂P) ≤
      Real.exp (C * ((m : ℝ) + 1))

/-- Producing step SV-06.19, Corollary 6.3/(6.6), for one fixed buffered
deterministic geometry `(x,y;V)`: the moment root of order `p` has the
logarithmic exponent `-(1-ξQ)`, with finite moments. The source range is
`0 < p < 2Q/ξ`, imposed when the predecessor is applied. -/
def S06PointMomentRateInput {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (Y : ℕ → Ω → C(Space d, ℝ)) (ξ p Q : ℝ)
    (V : Set (Space d)) (x y : Space d) : Prop :=
  (∀ n, Integrable (fun ω => (HigherDimLFPP.lfppDistOn ξ (Y n ω) V x y) ^ p) P) ∧
  Tendsto (fun n : ℕ => Real.log
    ((∫ ω, (HigherDimLFPP.lfppDistOn ξ (Y n ω) V x y) ^ p ∂P) ^ (1 / p)) / n)
    atTop (nhds (-(1 - ξ * Q) * Real.log 2))

/-- In the sharp model the terminal residual vanishes identically. -/
theorem terminalResidual_sharp {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (H : ℕ → Ω → C(Space d, ℝ)) : S02TerminalResidualInput P H H := by
  intro R t _ ht
  have h : ∀ n : ℕ, {ω | ∃ y ∈ HigherDimLFPP.DGZ.cbox (0 : Space d) R,
      t * n < |H n ω y - H n ω y|} = ∅ := by
    intro n
    ext ω
    simp only [sub_self, abs_zero, Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false,
      not_exists, not_and, not_lt]
    intro _ _
    positivity
  refine ⟨fun n => by rw [h n]; exact MeasurableSet.empty, ?_⟩
  simp only [h, measure_empty]
  exact tendsto_const_nhds

end PositiveQMetric
