import PositiveQMetric.S11.FieldPairingsAssembly
import PositiveQMetric.S11.Prop112Allowed
import PositiveQMetric.A112.S11.CubeCoordinates
import PositiveQMetric.A112.S11.FieldPairings
import PositiveQMetric.A112.S11.LFPPAlmostSure
import PositiveQMetric.A112.S11.LFPPArray
import PositiveQMetric.A112.S11.LFPPCoupling
import PositiveQMetric.A112.S11.LFPPFieldFacts
import PositiveQMetric.A112.S11.LFPPRealization

/-! PR-SV-11 round 8 (ruling Q27): the declarations of `PositiveQMetric.S11.FieldPairingsAssembly` that depend on
`S11Prop112`, restated for the allowed-cutoff form `S11Prop112A` (suffix `A`). Generated
copy; proofs unchanged except for the renaming. -/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal NNReal

namespace PositiveQMetric.S11

open Assembly Interfaces

local instance instA112_FieldPairingsAssembly_1 {X : Type*} [TopologicalSpace X] [LocallyCompactSpace X]
    [SecondCountableTopology X] : MeasurableSpace (Appendix.EpigraphFun X) := borel _

variable {p : Parameters} {ε : ℕ → Scale} {I2 : S11Prop112A p ε} {I8 : S11Prop82 p ε}

namespace S11LFPPCouplingA

variable (C : S11LFPPCouplingA p ε I2 I8)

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

end S11LFPPCouplingA

namespace S11LFPPPairingCouplingA

variable (C : S11LFPPPairingCouplingA p ε I2 I8)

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

end S11LFPPPairingCouplingA

/-- **`Assembly.SubsequenceCompactness` from §§12.1–12.4**, under the inputs owned by other parts
(Theorem 11.1(1)–(2), (12.1), and Proposition 11.2 and Proposition 8.2 for every cutoff sequence). -/
theorem s11_subsequenceCompactnessA (hQ : 0 < Q p) (I1 : S11NormalizerRatioLFPP p)
    (I2c : S11InverseCrossingLFPP p) (I3 : S11PointMomentLFPP p)
    (I2 : ∀ ε : ℕ → Scale, Tendsto ε atTop smallScales → S11Prop112A p ε)
    (I8 : ∀ ε : ℕ → Scale, Tendsto ε atTop smallScales → S11Prop82 p ε) :
    SubsequenceCompactness p := by
  intro ε hε
  obtain ⟨C⟩ := exists_lfppPairingCouplingA (I2 ε hε) (I8 ε hε)
  obtain ⟨k₀, hk₀⟩ := C.base.ae_good hQ hε I1 I2c I3
  exact ⟨C.base.φ, C.assemblyCoupling k₀, C.base.mono, C.isCoupledLimit hε k₀ hk₀⟩

end PositiveQMetric.S11

