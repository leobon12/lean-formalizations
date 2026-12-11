import PositiveQMetric.S11.FieldPairings
import PositiveQMetric.S11.Prop112Allowed
import PositiveQMetric.A112.S11.CubeCoordinates
import PositiveQMetric.A112.S11.LFPPAlmostSure
import PositiveQMetric.A112.S11.LFPPArray
import PositiveQMetric.A112.S11.LFPPCoupling
import PositiveQMetric.A112.S11.LFPPFieldFacts
import PositiveQMetric.A112.S11.LFPPRealization

/-! PR-SV-11 round 8 (ruling Q27): the declarations of `PositiveQMetric.S11.FieldPairings` that depend on
`S11Prop112`, restated for the allowed-cutoff form `S11Prop112A` (suffix `A`). Generated
copy; proofs unchanged except for the renaming. -/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory TopologicalSpace
open scoped ENNReal NNReal

namespace PositiveQMetric.S11

open Assembly Interfaces

local instance instA112_FieldPairings_1 {X : Type*} [TopologicalSpace X] [LocallyCompactSpace X]
    [SecondCountableTopology X] : MeasurableSpace (Appendix.EpigraphFun X) := borel _

variable {p : Parameters} {ε : ℕ → Scale}

/-- The enlarged array of the actual LFPP: the round-2/3 array and the field in the A.1 model. -/
def lfppPArrayA (I2 : S11Prop112A p ε) (I8 : S11Prop82 p ε) (θ : ℕ → I2.Θ) (M : ℕ → ℝ) (n : ℕ)
    (h : S11FieldModel p.d) : S11PArray p.d I8.Core
  | none => I08FieldModel.ofDist h
  | some i => lfppArrayA p ε I2 I8 θ M n h i

theorem measurable_lfppPArrayA (I2 : S11Prop112A p ε) (I8 : S11Prop82 p ε) (θ : ℕ → I2.Θ)
    (M : ℕ → ℝ) (n : ℕ) : Measurable (lfppPArrayA I2 I8 θ M n) := by
  refine measurable_pi_iff.mpr fun i => ?_
  rcases i with _ | i
  · exact I08FieldModel.measurable_ofDist p.d
  · exact (measurable_pi_apply i).comp (measurable_lfppArrayA p ε I2 I8 θ M n)

/-- The enhanced coupling with the extra A.1 field coordinate. -/
structure S11LFPPPairingCouplingA (p : Parameters) (ε : ℕ → Scale) (I2 : S11Prop112A p ε)
    (I8 : S11Prop82 p ε) where
  /-- The round-2/3 coupling on the same probability space. -/
  base : S11LFPPCouplingA p ε I2 I8
  /-- The extra field coordinate of the coupled arrays, in the A.1 model. -/
  hI : ℕ → base.Ω → I08FieldModel p.d
  /-- Its almost-sure limit. -/
  hIlim : base.Ω → I08FieldModel p.d
  measurable_hI : ∀ k, Measurable (hI k)
  measurable_hIlim : Measurable hIlim
  /-- The extra coordinate is the field copy. -/
  hI_eq : ∀ᵐ ω ∂base.P, ∀ k, I08FieldModel.toDist (hI k ω) = base.hk k ω
  /-- Convergence in the A.1 model. -/
  hI_conv : ∀ᵐ ω ∂base.P, Tendsto (fun k => hI k ω) atTop (𝓝 (hIlim ω))

/-- SV-11.2 with the A.1 field model: the enlarged extraction exists. -/
theorem exists_lfppPairingCouplingA (I2 : S11Prop112A p ε) (I8 : S11Prop82 p ε) :
    Nonempty (S11LFPPPairingCouplingA p ε I2 I8) := by
  classical
  obtain ⟨L, hL, θ, M, hblock⟩ := prop112A_block I2
  let law : Measure (S11FieldModel p.d) := fieldLaw p
  have : IsProbabilityMeasure law := fieldLaw_probability p
  let μ : ℕ → ProbabilityMeasure (S11PArray p.d I8.Core) := fun n =>
    ⟨law.map (lfppPArrayA I2 I8 θ M n), inferInstance⟩
  have hmarg (n : ℕ) (i : S11PCoordinate p.d I8.Core) :
      (μ n : Measure (S11PArray p.d I8.Core)).map (fun x => x i) =
        law.map (fun h => lfppPArrayA I2 I8 θ M n h i) := by
    change (law.map (lfppPArrayA I2 I8 θ M n)).map _ = _
    rw [Measure.map_map (measurable_pi_apply i) (measurable_lfppPArrayA I2 I8 θ M n)]
    rfl
  have htight : ∀ i, IsTightMeasureSet
      (range fun n => (μ n : Measure (S11PArray p.d I8.Core)).map (fun x => x i)) := by
    rintro (_ | (⟨⟩ | s | A | ⟨⟩))
    · apply (isTightMeasureSet_singleton (μ := law.map (fun h : S11FieldModel p.d =>
        (I08FieldModel.ofDist h : S11PCoordinateValue p.d I8.Core none)))).subset
      rintro _ ⟨n, rfl⟩
      exact Set.mem_singleton_iff.mpr (hmarg n none)
    · apply (isTightMeasureSet_singleton (μ := law.map (fun h : S11FieldModel p.d =>
        (h : S11PCoordinateValue p.d I8.Core (some (.inl ())))))).subset
      rintro _ ⟨n, rfl⟩
      exact Set.mem_singleton_iff.mpr (hmarg n _)
    · have : CompactSpace (S11PCoordinateValue p.d I8.Core (some (.inr (.inl s)))) := by
        change CompactSpace ℝ≥0∞; infer_instance
      exact IsTightMeasureSet.of_compactSpace
    · have : CompactSpace (S11PCoordinateValue p.d I8.Core (some (.inr (.inr (.inl A))))) := by
        change CompactSpace Bool; infer_instance
      exact IsTightMeasureSet.of_compactSpace
    · have : CompactSpace (S11PCoordinateValue p.d I8.Core (some (.inr (.inr (.inr ()))))) := by
        change CompactSpace (Appendix.EpigraphFun (Space p.d × Space p.d)); infer_instance
      exact IsTightMeasureSet.of_compactSpace
  obtain ⟨φ, hφ, Ω, mΩ, P, hP, Zk, Z, hZk, hZ, hlaw, hconv⟩ :=
    Appendix.lemmaA6_coupledSubsequence_pi μ htight
  -- Graph relations under the original laws.
  have hgraphLaw (n : ℕ) : ∀ᵐ x ∂(μ n : Measure (S11PArray p.d I8.Core)),
      S11PArray.base x = lfppArrayA p ε I2 I8 θ M n (x (some (.inl ()))) ∧
        x none = I08FieldModel.ofDist (x (some (.inl ()))) := by
    change ∀ᵐ x ∂law.map (lfppPArrayA I2 I8 θ M n), _
    have hm1 : MeasurableSet {x : S11PArray p.d I8.Core |
        S11PArray.base x = lfppArrayA p ε I2 I8 θ M n (x (some (.inl ())))} :=
      measurableSet_eq_fun (measurable_S11PArray_base _ _)
        ((measurable_lfppArrayA p ε I2 I8 θ M n).comp
          (measurable_pi_apply (some (.inl ()) : S11PCoordinate p.d I8.Core)))
    have hm2 : MeasurableSet {x : S11PArray p.d I8.Core |
        x none = I08FieldModel.ofDist (x (some (.inl ())))} :=
      measurableSet_eq_fun (measurable_pi_apply (none : S11PCoordinate p.d I8.Core))
        ((I08FieldModel.measurable_ofDist p.d).comp
          (measurable_pi_apply (some (.inl ()) : S11PCoordinate p.d I8.Core)))
    apply (ae_map_iff (measurable_lfppPArrayA I2 I8 θ M n).aemeasurable (hm1.inter hm2)).mpr
    exact ae_of_all _ fun h => ⟨rfl, rfl⟩
  have hgraph (k : ℕ) : ∀ᵐ ω ∂P,
      S11PArray.base (Zk k ω) = lfppArrayA p ε I2 I8 θ M (φ k) (Zk k ω (some (.inl ()))) ∧
        Zk k ω none = I08FieldModel.ofDist (Zk k ω (some (.inl ()))) := by
    have h := hgraphLaw (φ k)
    rw [← hlaw k] at h
    exact ae_of_ae_map (hZk k).aemeasurable h
  have hfieldLaw (k : ℕ) : P.map (fun ω => S11PArray.base (Zk k ω) (.inl ())) = fieldLaw p := by
    change P.map ((fun x : S11PArray p.d I8.Core => x (some (.inl ()))) ∘ Zk k) = _
    rw [← Measure.map_map (measurable_pi_apply _) (hZk k), hlaw k, hmarg]
    exact Measure.map_id
  let base : S11LFPPCouplingA p ε I2 I8 :=
    { θ := θ, M := M, L := L, hL := hL, block := hblock, φ := φ, mono := hφ, Ω := Ω, mΩ := mΩ,
      P := P, prob := hP, Zk := fun k ω => S11PArray.base (Zk k ω), Z := fun ω => S11PArray.base (Z ω)
      measurable_Zk := fun k => (measurable_S11PArray_base _ _).comp (hZk k)
      measurable_Z := (measurable_S11PArray_base _ _).comp hZ
      field_law := hfieldLaw
      graph := fun k => (hgraph k).mono fun _ h => h.1
      conv := hconv.mono fun _ h i => (tendsto_pi_nhds.mp h) (some i) }
  refine ⟨⟨base, fun k ω => Zk k ω none, fun ω => Z ω none,
    fun k => (measurable_pi_apply none).comp (hZk k), (measurable_pi_apply none).comp hZ,
    ?_, hconv.mono fun _ h => (tendsto_pi_nhds.mp h) none⟩⟩
  filter_upwards [ae_all_iff.mpr fun k => hgraph k] with ω hω k
  rw [(hω k).2]
  rfl

namespace S11LFPPPairingCouplingA

variable {I2 : S11Prop112A p ε} {I8 : S11Prop82 p ε} (C : S11LFPPPairingCouplingA p ε I2 I8)

/-- The limiting field of the A.1 coordinate. -/
def limitField (ω : C.base.Ω) : Distribution p.d := I08FieldModel.toDist (C.hIlim ω)

theorem measurable_limitField : Measurable C.limitField :=
  (I08FieldModel.measurable_toDist p.d).comp C.measurable_hIlim

/-- The extra coordinates have the (model copy of the) field law. -/
theorem hI_law (k : ℕ) : C.base.P.map (C.hI k) = (fieldLaw p).map I08FieldModel.ofDist := by
  have hae : C.hI k =ᵐ[C.base.P] fun ω => I08FieldModel.ofDist (C.base.hk k ω) :=
    C.hI_eq.mono fun ω h => by
      change C.hI k ω = I08FieldModel.ofDist (C.base.hk k ω)
      rw [← h k]; rfl
  rw [Measure.map_congr hae]
  change C.base.P.map (I08FieldModel.ofDist ∘ C.base.hk k) = _
  rw [← Measure.map_map (I08FieldModel.measurable_ofDist p.d) (C.base.measurable_hk k),
    C.base.hk_law k]

/-- The limiting field has the field law. -/
theorem limitField_law : C.base.P.map C.limitField = fieldLaw p := by
  have hlaw := limit_law_of_ae_tendsto C.base.P C.hI C.hIlim C.measurable_hI C.measurable_hIlim
    C.hI_conv ⟨(fieldLaw p).map I08FieldModel.ofDist, inferInstance⟩ C.hI_law
  change C.base.P.map (I08FieldModel.toDist ∘ C.hIlim) = _
  rw [← Measure.map_map (I08FieldModel.measurable_toDist p.d) C.measurable_hIlim, hlaw]
  exact I08FieldModel.map_ofDist (fieldLaw p)

/-- **Test-pairing clause** (Lemma A.1 through IF-08): almost surely every smooth test pairing of
the coupled field copies converges to that of the limiting field. -/
theorem ae_tendsto_pairings : ∀ᵐ ω ∂C.base.P, ∀ ψ : Test p.d,
    Tendsto (fun k => C.base.hk k ω ψ) atTop (𝓝 (C.limitField ω ψ)) := by
  filter_upwards [I08FieldModel.ae_tendsto_pairings C.base.P C.hI C.hIlim C.hI_conv, C.hI_eq]
    with ω hω heq ψ
  refine (hω ψ).congr fun k => ?_
  rw [heq k]

end S11LFPPPairingCouplingA

end PositiveQMetric.S11

