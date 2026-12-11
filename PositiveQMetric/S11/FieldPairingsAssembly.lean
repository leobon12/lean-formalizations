import PositiveQMetric.S11.FieldPairings

/-!
# The realization of the actual LFPP limit as a coupled limit of the assembly

`Assembly.IsCoupledLimit` (paper (1.1)–(1.2) and §12.2) asks for one probability space carrying:
* field copies with the field law;
* a limiting field with the field law;
* a random metric whose epigraph is measurable;
* almost surely, convergence of every test pairing of the field copies and epigraph convergence
  (1.1)–(1.2) of the normalized LFPP metrics `a_ε⁻¹ D_h^ε` to the metric.

On the enlarged coupling of `FieldPairings.lean` every clause is available:
* the test-pairing clause is `S11LFPPPairingCoupling.ae_tendsto_pairings`, from Lemma A.1 / IF-08;
* the metric is the §§12.1–12.4 realization's limiting metric (Proposition 12.3). It is chosen on a
  measurable full-measure set of good outcomes; off it, a Euclidean default is used.

Main results:
* `S11LFPPPairingCoupling.isCoupledLimit`;
* `s11_lfpp_isCoupledLimit`: the assembly's coupled limit, whose metric is almost surely the
  realization's metric, together with the realization data of round 3;
* `s11_subsequenceCompactness`: `Assembly.SubsequenceCompactness` from §§12.1–12.4, under the five
  inputs of the other parts.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal NNReal

namespace PositiveQMetric.S11

open Assembly Interfaces

local instance {X : Type*} [TopologicalSpace X] [LocallyCompactSpace X]
    [SecondCountableTopology X] : MeasurableSpace (Appendix.EpigraphFun X) := borel _

/-- The Euclidean metric as an lsc separating extended metric (a default value only). -/
def euclideanLSCMetric (d : ℕ) : LSCMetric (Space d) :=
  ⟨fun z => edist z.1 z.2,
    ⟨fun x => edist_self x, fun _ _ h => edist_eq_zero.mp h, fun x y => edist_comm x y,
      fun x y z => edist_triangle x y z⟩,
    (continuous_fst.edist continuous_snd).lowerSemicontinuous⟩

theorem parameters_dim_pos (p : Parameters) : 0 < p.d := by
  have := p.dimension
  omega

variable {p : Parameters} {ε : ℕ → Scale} {I2 : S11Prop112 p ε} {I8 : S11Prop82 p ε}

namespace S11LFPPCoupling

variable (C : S11LFPPCoupling p ε I2 I8)

/-- (1.1)–(1.2) in the assembly's raw form: the normalized LFPP metrics of the coupled field copies
epi-converge to the realization's metric. -/
theorem epiConverges_realizationAt (k₀ : ℕ) (ω : C.Ω) (hω : C.Good k₀ ω) (hd : 0 < p.d) :
    Assembly.EpiConverges (fun n => normalizedLFPP p (ε (C.φ n)) (C.hk n ω))
      ((C.realizationAt k₀ ω hω).metric hd) := by
  have hρ := (C.realizationAt k₀ ω hω).epi
  have hF : ∀ n z, normalizedLFPP p (ε (C.φ n)) (C.hk n ω) z =
      smoothDistanceEpigraph ((C.realizationAt k₀ ω hω).Dn n) z :=
    fun n z => (ofReal_prelimitMetric p _ _ z).symm
  have hf : ∀ z, (C.realizationAt k₀ ω hω).metric hd z = (C.realizationAt k₀ ω hω).E z :=
    C.realizationAt_metric k₀ ω hω hd
  refine ⟨fun z x hz => ?_, fun x => ?_⟩
  · rw [hf x]
    simp only [hF]
    exact hρ.1 z x hz
  · obtain ⟨z, hz, hlim⟩ := hρ.2 x
    refine ⟨z, hz, ?_⟩
    rw [hf x]
    simp only [hF]
    exact hlim

/-- A measurable set of good outcomes; it has full probability whenever `Good` holds a.s. -/
def goodSet (k₀ : ℕ) : Set C.Ω := (toMeasurable C.P {ω | ¬ C.Good k₀ ω})ᶜ

theorem measurableSet_goodSet (k₀ : ℕ) : MeasurableSet (C.goodSet k₀) :=
  (measurableSet_toMeasurable _ _).compl

theorem good_of_mem_goodSet {k₀ : ℕ} {ω : C.Ω} (h : ω ∈ C.goodSet k₀) : C.Good k₀ ω := by
  by_contra hn
  exact h (subset_toMeasurable _ _ hn)

theorem ae_mem_goodSet {k₀ : ℕ} (h : ∀ᵐ ω ∂C.P, C.Good k₀ ω) :
    ∀ᵐ ω ∂C.P, ω ∈ C.goodSet k₀ := by
  rw [ae_iff] at h ⊢
  have hs : {ω | ¬ ω ∈ C.goodSet k₀} = toMeasurable C.P {ω | ¬ C.Good k₀ ω} := by
    ext ω
    simp [goodSet]
  rw [hs, measure_toMeasurable]
  exact h

open Classical in
/-- The limiting metric, chosen measurably: the realization's metric on the good set. -/
def limitMetric (k₀ : ℕ) (ω : C.Ω) : MetricValue p :=
  if h : ω ∈ C.goodSet k₀ then
    (C.realizationAt k₀ ω (C.good_of_mem_goodSet h)).metric (parameters_dim_pos p)
  else euclideanLSCMetric p.d

theorem limitMetric_of_mem {k₀ : ℕ} {ω : C.Ω} (h : ω ∈ C.goodSet k₀) :
    C.limitMetric k₀ ω =
      (C.realizationAt k₀ ω (C.good_of_mem_goodSet h)).metric (parameters_dim_pos p) := by
  unfold limitMetric
  simp only [h, ↓reduceDIte]

theorem measurable_epi_limitMetric (k₀ : ℕ) : Measurable fun ω => epi (C.limitMetric k₀ ω) := by
  classical
  have heq : (fun ω => epi (C.limitMetric k₀ ω)) =
      (C.goodSet k₀).piecewise C.epiLim (fun _ => epi (euclideanLSCMetric p.d)) := by
    funext ω
    by_cases h : ω ∈ C.goodSet k₀
    · rw [Set.piecewise_eq_of_mem _ _ _ h]
      apply Appendix.EpigraphFun.ext
      intro z
      change (C.limitMetric k₀ ω).1 z = (C.epiLim ω).1 z
      rw [C.limitMetric_of_mem h]
      exact C.realizationAt_metric k₀ ω _ _ z
    · rw [Set.piecewise_eq_of_notMem _ _ _ h]
      unfold limitMetric
      simp only [h, ↓reduceDIte]
  rw [heq]
  exact Measurable.piecewise (C.measurableSet_goodSet k₀) C.measurable_epiLim measurable_const

end S11LFPPCoupling

namespace S11LFPPPairingCoupling

variable (C : S11LFPPPairingCoupling p ε I2 I8)

/-- The assembly's coupling: the coupled field copies, the A.1 limiting field and the realization's
limiting metric. -/
def assemblyCoupling (k₀ : ℕ) : Assembly.Coupling p where
  Ω := C.base.Ω
  measurableSpace := C.base.mΩ
  P := C.base.P
  fields := C.base.hk
  field := C.limitField
  metric := C.base.limitMetric k₀

/-- **The realization is a coupled limit of the assembly**, test-pairing clause included. -/
theorem isCoupledLimit (hε : Tendsto ε atTop smallScales) (k₀ : ℕ)
    (hgood : ∀ᵐ ω ∂C.base.P, C.base.Good k₀ ω) :
    IsCoupledLimit p (ε ∘ C.base.φ) (C.assemblyCoupling k₀) := by
  refine ⟨hε.comp C.base.mono.tendsto_atTop, C.base.prob,
    fun n => ⟨C.base.measurable_hk n, C.base.hk_law n⟩, C.measurable_limitField, C.limitField_law,
    C.base.measurable_epi_limitMetric k₀, ?_⟩
  change ∀ᵐ ω ∂C.base.P, _
  filter_upwards [C.ae_tendsto_pairings, C.base.ae_mem_goodSet hgood] with ω hpair hω
  refine ⟨hpair, ?_⟩
  change EpiConverges (fun n => normalizedLFPP p (ε (C.base.φ n)) (C.base.hk n ω))
    (C.base.limitMetric k₀ ω)
  rw [C.base.limitMetric_of_mem hω]
  exact C.base.epiConverges_realizationAt k₀ ω _ (parameters_dim_pos p)

end S11LFPPPairingCoupling

/-- **§§12.1–12.4 for the actual LFPP as a coupled limit.** For every cutoff sequence, the enlarged
SV-11.2 coupling gives an `Assembly.IsCoupledLimit` along its diagonal subsequence. All clauses are
proved, including the convergence of every test pairing. Almost surely, its metric is the limiting
metric of the §§12.1–12.4 realization, which carries the round-3 data (prelimit identification,
finite cube coordinates, Proposition 8.2's core estimate). -/
theorem s11_lfpp_isCoupledLimit (hQ : 0 < Q p) (hε : Tendsto ε atTop smallScales)
    (I1 : S11NormalizerRatioLFPP p) (I2c : S11InverseCrossingLFPP p)
    (I3 : S11InternalPointMomentLFPP p) (I2 : S11Prop112 p ε) (I8 : S11Prop82 p ε) :
    ∃ (C : S11LFPPPairingCoupling p ε I2 I8) (k₀ : ℕ),
      StrictMono C.base.φ ∧ IsCoupledLimit p (ε ∘ C.base.φ) (C.assemblyCoupling k₀) ∧
      ∀ᵐ ω ∂C.base.P, ∃ hω : C.base.CubeGood k₀ ω,
        (C.assemblyCoupling k₀).metric ω =
          (C.base.realizationAt k₀ ω hω.1).metric (parameters_dim_pos p) ∧
        (∀ k, (C.base.realizationAt k₀ ω hω.1).Dn k =
          prelimitMetric p (ε (C.base.φ k)) (C.base.hk k ω)) ∧
        FiniteRationalCubeCoordinateInput (C.base.realizationAt k₀ ω hω.1).Dext ∧
        ∀ c : I8.Core,
          B_PrelimitCoreNetworkInput (C.base.realizationAt k₀ ω hω.1).Dext (I8.Ipre c)
            (I8.Opre c) (I8.K c) (fun k => I8.α c (C.base.φ k))
            (fun k => C.base.scal k (S11LFPPCoupling.cIdx c) ω) := by
  obtain ⟨C⟩ := exists_lfppPairingCoupling I2 I8
  obtain ⟨k₀, hk₀⟩ := C.base.ae_cubeGood hQ hε I1 I2c I3
  have hgood : ∀ᵐ ω ∂C.base.P, C.base.Good k₀ ω := hk₀.mono fun _ h => h.1
  refine ⟨C, k₀, C.base.mono, C.isCoupledLimit hε k₀ hgood, ?_⟩
  filter_upwards [hk₀, C.base.ae_mem_goodSet hgood] with ω hω hmem
  exact ⟨hω, C.base.limitMetric_of_mem hmem, fun k => rfl, C.base.cubeCoordinates k₀ ω hω,
    fun c => C.base.realizationAt_core k₀ ω hω.1 c⟩

/-- **`Assembly.SubsequenceCompactness` from §§12.1–12.4**, under the inputs owned by other parts
(Theorem 11.1(1)–(2), (12.1), and Proposition 11.2 and Proposition 8.2 for every cutoff sequence). -/
theorem s11_subsequenceCompactness (hQ : 0 < Q p) (I1 : S11NormalizerRatioLFPP p)
    (I2c : S11InverseCrossingLFPP p) (I3 : S11PointMomentLFPP p)
    (I2 : ∀ ε : ℕ → Scale, Tendsto ε atTop smallScales → S11Prop112 p ε)
    (I8 : ∀ ε : ℕ → Scale, Tendsto ε atTop smallScales → S11Prop82 p ε) :
    SubsequenceCompactness p := by
  intro ε hε
  obtain ⟨C⟩ := exists_lfppPairingCoupling (I2 ε hε) (I8 ε hε)
  obtain ⟨k₀, hk₀⟩ := C.base.ae_good hQ hε I1 I2c I3
  exact ⟨C.base.φ, C.assemblyCoupling k₀, C.base.mono, C.isCoupledLimit hε k₀ hk₀⟩

end PositiveQMetric.S11

#print axioms PositiveQMetric.S11.S11LFPPCoupling.epiConverges_realizationAt
#print axioms PositiveQMetric.S11.S11LFPPCoupling.measurable_epi_limitMetric
#print axioms PositiveQMetric.S11.S11LFPPPairingCoupling.isCoupledLimit
#print axioms PositiveQMetric.S11.s11_lfpp_isCoupledLimit
#print axioms PositiveQMetric.S11.s11_subsequenceCompactness
