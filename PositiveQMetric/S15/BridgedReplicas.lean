import PositiveQMetric.S15.BridgedProducts
import PositiveQMetric.S15.BridgedDetermination
import PositiveQMetric.S14.B_StrongComparison

/-!
# Corollary 13.9 for conditional replicas, and Proposition 13.10 with both landed producers

SV-15.1 (text lines 3253–3262): "By 13.9 there is one deterministic `M ≥ 1` such that for
`ν_w ⊗ ν_w`-a.e. `(D, E)`, simultaneously on all pairs, `M⁻¹D ≤ E ≤ MD`." §13.2 (PR-SV-14)
proves Corollary 13.9 on an arbitrary coupling of two metrics from SV-14.18's conclusion
(`ProfileDenseComparisonInput`). Two conditionally independent replicas given the noise are
such a coupling: the replica space `lawW ⊗ (κ ⊗ κ)`.

* `replica_comparison_of_profileDense`: the conditional-replica comparison (the upper half
  consumed by SV-15.1/15.5, as `hcopy`) from SV-14.18's conclusion on the replica space.
  Both replicas are samples of one canonical metric, so they share one profile `c` and the
  profile ratio is `1` at every radius: S14's `comparison_of_bounded_profile_ratio`
  (the specialization of SV-14.18 used for SV-14.21) applies with `R_* = 1`, and the
  dichotomy and finiteness part of SV-14.19 are not needed.
* `replica_bilipschitz_of_profileDense`: both halves, `M⁻¹D ≤ E ≤ MD`, the literal SV-15.1
  sentence (from the two directions of SV-14.18).
* `replica_rational_comparison_of_profileDense`: the same on rational pairs, literally the
  `hcopy` of SV-15.5 and the `replica` field of I09.
* `noise_fibers_rational_constant_of_stages`: SV-15.5 for generic metric codes (the I09
  route) with `hprod` and `hcopy` replaced by the producers' hypotheses.
* `bridged_noise_fibers_rational_constant_of_stages`: SV-15.5 (Proposition 13.10's
  determination step) for realized limits, with the 12.17 product (`hprod`) and the
  replica comparison (`hcopy`) replaced by their producers' own remaining hypotheses:
  S12's finite-stage products (`StageConditionalProductInput`) and SV-14.18's conclusion on
  the replica space.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace PositiveQMetric.S15

variable {d : ℕ}

/-- The replica space: noise, then two conditionally independent metric codes. -/
abbrev replicaLaw {S M : Type*} [MeasurableSpace S] [MeasurableSpace M] (lawW : Measure S)
    (κ : Kernel S M) [IsSFiniteKernel κ] : Measure (S × (M × M)) :=
  lawW ⊗ₘ (κ ×ₖ κ)

/-- **Corollary 13.9 for conditional replicas (upper half, `hcopy`).** If SV-14.18's
conclusion holds on the replica space for the two replicas with their common profile `c`,
there is one deterministic `M ≥ 1` with `E ≤ M D` for `κ w ⊗ κ w`-a.e. replica pair, for
`lawW`-a.e. `w`, simultaneously on all pairs. -/
theorem replica_comparison_of_profileDense {S M X : Type*} [MeasurableSpace S]
    [MeasurableSpace M] (lawW : Measure S) [SFinite lawW] (κ : Kernel S M) [IsSFiniteKernel κ]
    (code : M → ExtMetric X) (c : ℝ → ℝ) (hc : ∀ r, 0 < r → 0 < c r)
    (hdense : S14.ProfileDenseComparisonInput (replicaLaw lawW κ)
      (fun x => code x.2.1) (fun x => code x.2.2) c c) :
    ∃ C : ℝ≥0, 1 ≤ C ∧ ∀ᵐ w ∂lawW, ∀ᵐ mm ∂(κ w).prod (κ w), ∀ x y : X,
      code mm.2 (x, y) ≤ (C : ℝ≥0∞) * code mm.1 (x, y) := by
  obtain ⟨C, hC, hcomp⟩ := S14.comparison_of_bounded_profile_ratio (replicaLaw lawW κ)
    (fun x => code x.2.1) (fun x => code x.2.2) c c hdense one_pos
    fun r hr => (div_self (hc r hr).ne').le
  refine ⟨(max 1 C).toNNReal, ?_, ?_⟩
  · rw [← Real.toNNReal_one]
    exact Real.toNNReal_le_toNNReal (le_max_left _ _)
  have hle : ENNReal.ofReal C ≤ (((max 1 C).toNNReal : ℝ≥0) : ℝ≥0∞) :=
    ENNReal.ofReal_le_ofReal (le_max_right 1 C)
  have h := Measure.ae_ae_of_ae_compProd hcomp
  filter_upwards [h] with w hw
  rw [Kernel.prod_apply] at hw
  filter_upwards [hw] with mm hmm x y
  exact (hmm x y).trans (mul_le_mul_left hle _)

/-- **Corollary 13.9 for conditional replicas (both halves).** The SV-15.1 sentence
`M⁻¹D ≤ E ≤ MD`, from SV-14.18's conclusion in both directions on the replica space. -/
theorem replica_bilipschitz_of_profileDense {S M X : Type*} [MeasurableSpace S]
    [MeasurableSpace M] (lawW : Measure S) [SFinite lawW] (κ : Kernel S M) [IsSFiniteKernel κ]
    (code : M → ExtMetric X) (c : ℝ → ℝ) (hc : ∀ r, 0 < r → 0 < c r)
    (hDE : S14.ProfileDenseComparisonInput (replicaLaw lawW κ)
      (fun x => code x.2.1) (fun x => code x.2.2) c c)
    (hED : S14.ProfileDenseComparisonInput (replicaLaw lawW κ)
      (fun x => code x.2.2) (fun x => code x.2.1) c c) :
    ∃ C : ℝ≥0, 1 ≤ C ∧ ∀ᵐ w ∂lawW, ∀ᵐ mm ∂(κ w).prod (κ w), ∀ x y : X,
      code mm.2 (x, y) ≤ (C : ℝ≥0∞) * code mm.1 (x, y) ∧
        code mm.1 (x, y) ≤ (C : ℝ≥0∞) * code mm.2 (x, y) := by
  obtain ⟨C₁, hC₁, h₁⟩ := replica_comparison_of_profileDense lawW κ code c hc hDE
  obtain ⟨C₂, hC₂, hcomp₂⟩ := S14.comparison_of_bounded_profile_ratio (replicaLaw lawW κ)
    (fun x => code x.2.2) (fun x => code x.2.1) c c hED one_pos
    fun r hr => (div_self (hc r hr).ne').le
  refine ⟨max C₁ C₂.toNNReal, hC₁.trans (le_max_left _ _), ?_⟩
  have hle₂ : ENNReal.ofReal C₂ ≤ ((max C₁ C₂.toNNReal : ℝ≥0) : ℝ≥0∞) :=
    ENNReal.coe_le_coe.mpr (le_max_right _ _)
  have hle₁ : ((C₁ : ℝ≥0) : ℝ≥0∞) ≤ ((max C₁ C₂.toNNReal : ℝ≥0) : ℝ≥0∞) :=
    ENNReal.coe_le_coe.mpr (le_max_left _ _)
  have h₂ := Measure.ae_ae_of_ae_compProd hcomp₂
  filter_upwards [h₁, h₂] with w hw₁ hw₂
  rw [Kernel.prod_apply] at hw₂
  filter_upwards [hw₁, hw₂] with mm hmm₁ hmm₂ x y
  exact ⟨(hmm₁ x y).trans (mul_le_mul_left hle₁ _),
    (hmm₂ x y).trans (mul_le_mul_left hle₂ _)⟩

/-- The conditional-replica comparison on rational pairs, in the form of SV-15.1/15.5's
`hcopy` (and of I09's `replica` field). -/
theorem replica_rational_comparison_of_profileDense {S M : Type*} [MeasurableSpace S]
    [MeasurableSpace M] (lawW : Measure S) [SFinite lawW] (κ : Kernel S M) [IsSFiniteKernel κ]
    (code : M → ExtMetric (Space d)) (c : ℝ → ℝ) (hc : ∀ r, 0 < r → 0 < c r)
    (hdense : S14.ProfileDenseComparisonInput (replicaLaw lawW κ)
      (fun x => code x.2.1) (fun x => code x.2.2) c c) :
    ∃ C : ℝ≥0, 1 ≤ C ∧ ∀ᵐ w ∂lawW, ∀ᵐ mm ∂(κ w).prod (κ w), ∀ a b : Fin d → ℚ,
      code mm.2 (HigherDimLFPP.ratPt a, HigherDimLFPP.ratPt b) ≤
        (C : ℝ≥0∞) * code mm.1 (HigherDimLFPP.ratPt a, HigherDimLFPP.ratPt b) := by
  obtain ⟨C, hC, h⟩ := replica_comparison_of_profileDense lawW κ code c hc hdense
  exact ⟨C, hC, h.mono fun w hw => hw.mono fun mm hmm a b => hmm _ _⟩

/-- **SV-15.5 with the 12.17 and 13.9 producers, generic metric codes** (the form used by
I09's proof, `S15.noise_fibers_rational_constant`): `hprod` and `hcopy` are replaced by
S12's finite-stage products and SV-14.18's conclusion on the replica space; continuity of
the metric points comes from the bounded-balls clause of `hgeom` (Prop. 12.7). -/
theorem noise_fibers_rational_constant_of_stages {S M : Type*} [MeasurableSpace S]
    [StandardBorelSpace S] [MeasurableSpace M] [StandardBorelSpace M] [Nonempty M]
    (lawW : Measure S) [IsProbabilityMeasure lawW] (κ : Kernel S M) [IsMarkovKernel κ]
    (code : M → LSCMetric (Space d)) (e : ℕ ≃ (Fin d → ℤ))
    (δ : ℕ → ℝ) (hδ : ∀ n, 0 < δ n) (hδlim : Tendsto δ atTop (𝓝 0))
    (hcellMeas : ∀ (δ' : ℝ) (θ : Fin d → ℝ) i,
      Measurable fun m => cellArray (code m).toExtMetric δ' θ i)
    (hpairMeas : ∀ a b : Fin d → ℚ, Measurable fun m =>
      (code m).toExtMetric (HigherDimLFPP.ratPt a, HigherDimLFPP.ratPt b))
    (hmeas : ∀ V : Set (Space d), IsOpen V → Bornology.IsBounded V →
      Measurable fun m => S12.Backward.intrinsicRationalArray (code m).toExtMetric V)
    (hstage : StageConditionalProductInput (lawW ⊗ₘ κ) Prod.fst measurable_fst Prod.snd
      fun m => (code m).toExtMetric)
    (prof : ℝ → ℝ) (hprof : ∀ r, 0 < r → 0 < prof r)
    (hdense : S14.ProfileDenseComparisonInput (replicaLaw lawW κ)
      (fun x => (code x.2.1).toExtMetric) (fun x => (code x.2.2).toExtMetric) prof prof)
    (hgeom : ∀ᵐ w ∂lawW, ∀ᵐ m ∂κ w, MetricBallsBoundedInput (code m).toExtMetric ∧
      BoundedPathGermAccessInput (code m).toExtMetric ∧
      LocalIntrinsicRationalDensityInput (code m).toExtMetric)
    (hrec : ∀ᵐ w ∂lawW, ∀ᵐ m ∂κ w, ∀ x, (code m).toExtMetric x = S12.rationalEnvelope
      (fun pq => (code m).toExtMetric (HigherDimLFPP.ratPt pq.1, HigherDimLFPP.ratPt pq.2)) x)
    (hposfin : ∀ᵐ w ∂lawW, ∀ a b : Fin d → ℚ, a ≠ b → ∀ᵐ m ∂κ w,
      0 < (code m).toExtMetric (HigherDimLFPP.ratPt a, HigherDimLFPP.ratPt b) ∧
        (code m).toExtMetric (HigherDimLFPP.ratPt a, HigherDimLFPP.ratPt b) < ∞)
    (sel : (Fin d → ℚ) → (Fin d → ℚ) → M → C(unitInterval, Space d))
    (len : (Fin d → ℚ) → (Fin d → ℚ) → M → ℝ≥0)
    (hselm : ∀ a b, Measurable fun zt : M × unitInterval => sel a b zt.1 zt.2)
    (hlenm : ∀ a b, Measurable (len a b))
    (hsel : ∀ a b : Fin d → ℚ, a ≠ b → ∀ᵐ w ∂lawW, ∀ᵐ m ∂κ w,
      IsConstantSpeedGeodesic (code m).toExtMetric (HigherDimLFPP.ratPt a)
        (HigherDimLFPP.ratPt b) (sel a b m) (len a b m)) :
    ∀ᵐ w ∂lawW, ∀ᵐ m ∂κ w, ∀ a b : Fin d → ℚ,
      ((code m).toExtMetric (HigherDimLFPP.ratPt a, HigherDimLFPP.ratPt b)).toReal =
        ∫ m', ((code m').toExtMetric (HigherDimLFPP.ratPt a, HigherDimLFPP.ratPt b)).toReal ∂κ w := by
  have hcont : ∀ᵐ w ∂lawW, ∀ᵐ m ∂κ w, Continuous (code m).toExtMetric.val :=
    hgeom.mono fun _ hw => hw.mono fun m hm => sv12_continuous_val (code m) hm.1
  have hinput := disjointOpenConditionalProductInput_of_compProd_stages lawW κ
    (fun m => (code m).toExtMetric) hmeas hcont hstage
  obtain ⟨c, hc, hcopy⟩ := replica_rational_comparison_of_profileDense lawW κ
    (fun m => (code m).toExtMetric) prof hprof hdense
  exact noise_fibers_rational_constant lawW κ code e δ hδ hδlim c hc hcellMeas hpairMeas
    (fun n θ => translated_cells_conditional_product lawW κ code hinput hcont (hδ n) θ)
    hgeom hrec hposfin hcopy sel len hselm hlenm hsel

/-- **SV-15.5 bridged with the 12.17 and 13.9 producers.** For realized limits, a.e. noise
fiber has a.s. constant rational distances, simultaneously for all rational pairs. The
cell products come from S12's finite stages (`disjointOpenConditionalProductInput_of_compProd_stages`
and SV-15.3), the replica comparison from SV-14.18 on the replica space
(`replica_comparison_of_profileDense`). Remaining: those two producers' own hypotheses,
A.2 measurability of the code map, and SV-15.2's measurable geodesic selections. -/
theorem bridged_noise_fibers_rational_constant_of_stages (hd : 3 ≤ d) {S M : Type*}
    [MeasurableSpace S] [StandardBorelSpace S] [MeasurableSpace M] [StandardBorelSpace M]
    [Nonempty M] (lawW : Measure S) [IsProbabilityMeasure lawW] (κ : Kernel S M)
    [IsMarkovKernel κ] (real : M → S11.S11Realization d) (e : ℕ ≃ (Fin d → ℤ))
    (δ : ℕ → ℝ) (hδ : ∀ n, 0 < δ n) (hδlim : Tendsto δ atTop (𝓝 0))
    (hcellMeas : ∀ (δ' : ℝ) (θ : Fin d → ℝ) i,
      Measurable fun m => cellArray ((real m).metric (by omega)).toExtMetric δ' θ i)
    (hpairMeas : ∀ a b : Fin d → ℚ, Measurable fun m =>
      ((real m).metric (by omega)).toExtMetric (HigherDimLFPP.ratPt a, HigherDimLFPP.ratPt b))
    (hmeas : ∀ V : Set (Space d), IsOpen V → Bornology.IsBounded V →
      Measurable fun m => S12.Backward.intrinsicRationalArray
        ((real m).metric (by omega)).toExtMetric V)
    (hstage : StageConditionalProductInput (lawW ⊗ₘ κ) Prod.fst measurable_fst Prod.snd
      fun m => ((real m).metric (by omega)).toExtMetric)
    (prof : ℝ → ℝ) (hprof : ∀ r, 0 < r → 0 < prof r)
    (hdense : S14.ProfileDenseComparisonInput (replicaLaw lawW κ)
      (fun x => ((real x.2.1).metric (by omega)).toExtMetric)
      (fun x => ((real x.2.2).metric (by omega)).toExtMetric) prof prof)
    (sel : (Fin d → ℚ) → (Fin d → ℚ) → M → C(unitInterval, Space d))
    (len : (Fin d → ℚ) → (Fin d → ℚ) → M → ℝ≥0)
    (hselm : ∀ a b, Measurable fun zt : M × unitInterval => sel a b zt.1 zt.2)
    (hlenm : ∀ a b, Measurable (len a b))
    (hsel : ∀ a b : Fin d → ℚ, a ≠ b → ∀ᵐ w ∂lawW, ∀ᵐ m ∂κ w,
      IsConstantSpeedGeodesic ((real m).metric (by omega)).toExtMetric (HigherDimLFPP.ratPt a)
        (HigherDimLFPP.ratPt b) (sel a b m) (len a b m)) :
    ∀ᵐ w ∂lawW, ∀ᵐ m ∂κ w, ∀ a b : Fin d → ℚ,
      (((real m).metric (by omega)).toExtMetric (HigherDimLFPP.ratPt a, HigherDimLFPP.ratPt b)).toReal =
        ∫ m', (((real m').metric (by omega)).toExtMetric
          (HigherDimLFPP.ratPt a, HigherDimLFPP.ratPt b)).toReal ∂κ w := by
  have hd0 : 0 < d := by omega
  have hcont : ∀ᵐ w ∂lawW, ∀ᵐ m ∂κ w, Continuous ((real m).metric hd0).toExtMetric.val :=
    Eventually.of_forall fun _ => Eventually.of_forall fun m =>
      sv12_continuous_val ((real m).metric hd0) ((real m).metricBallsBoundedInput hd0)
  have hinput := disjointOpenConditionalProductInput_of_compProd_stages lawW κ
    (fun m => ((real m).metric hd0).toExtMetric) hmeas hcont hstage
  have hprod : ∀ n (θ : Fin d → ℝ), ∀ᵐ w ∂lawW,
      iIndepFun (fun i m => cellArray ((real m).metric hd0).toExtMetric (δ n) θ i) (κ w) :=
    fun n θ => translated_cells_conditional_product lawW κ (fun m => (real m).metric hd0)
      hinput hcont (hδ n) θ
  obtain ⟨c, hc, hcopy⟩ := replica_comparison_of_profileDense lawW κ
    (fun m => ((real m).metric hd0).toExtMetric) prof hprof hdense
  exact bridged_noise_fibers_rational_constant hd lawW κ real e δ hδ hδlim c hc hcellMeas
    hpairMeas hprod (hcopy.mono fun w hw => hw.mono fun mm hmm a b => hmm _ _) sel len hselm
    hlenm hsel

end PositiveQMetric.S15

#print axioms PositiveQMetric.S15.replica_comparison_of_profileDense
#print axioms PositiveQMetric.S15.replica_bilipschitz_of_profileDense
#print axioms PositiveQMetric.S15.replica_rational_comparison_of_profileDense
#print axioms PositiveQMetric.S15.noise_fibers_rational_constant_of_stages
#print axioms PositiveQMetric.S15.bridged_noise_fibers_rational_constant_of_stages
