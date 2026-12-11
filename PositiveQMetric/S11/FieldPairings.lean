import PositiveQMetric.S11.CubeCoordinates
import PositiveQMetric.Interfaces.I08FieldModel

/-!
# SV-11.2 with the Lemma A.1 field model: convergence of every test pairing

SV-11.2, paper §12.2, text lines 2217–2231 ("field copies and the limiting field coordinate"),
with Lemma A.1 (pp. 98–99): every smooth test pairing is continuous on the field model.

The round-2/3 array `lfppArray` has its field coordinate in `S11FieldModel` (A.1's compatible
Polish topology, `upgradeStandardBorel`), in which pairings need not be continuous. To keep every
existing signature, the extraction is redone on an enlarged countable array: the round-2/3 array
plus one extra copy of the field in IF-08's `Interfaces.I08FieldModel`. That model has the same type
`Distribution d` and the same σ-algebra, with a Polish topology in which every pairing is
continuous (`I08FieldModel.continuous_pairing`). One application of A.6
(`lemmaA6_coupledSubsequence_pi`) gives one diagonal subsequence for all coordinates.

* `lfppPairingCoupling`: the projection to the old coordinates is an ordinary `S11LFPPCoupling`, so
  every theorem of rounds 2–3 applies to it unchanged.
* The extra coordinate equals the field copy almost surely and converges in the A.1 model.
  `I08FieldModel.ae_tendsto_pairings` then gives the test-pairing clause: almost surely,
  `⟨h^k, ψ⟩ → ⟨h, ψ⟩` for every test function `ψ`. Here `h` is the limit of the extra coordinate;
  its law is the field law (`limitField_law`).
* `s11_lfpp_construction_pairings`: the round-3 construction (realization, cube coordinates, core
  data) together with the pairing clause.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory TopologicalSpace
open scoped ENNReal NNReal

namespace PositiveQMetric.S11

open Assembly Interfaces

local instance {X : Type*} [TopologicalSpace X] [LocallyCompactSpace X]
    [SecondCountableTopology X] : MeasurableSpace (Appendix.EpigraphFun X) := borel _

/-! ### The enlarged coordinate family -/

/-- The SV-11.2 coordinates plus one extra field coordinate (`none`). -/
abbrev S11PCoordinate (d : ℕ) (Core : Type) := Option (S11Coordinate d Core)

/-- Value carriers: the extra field coordinate lives in the Lemma A.1 model. -/
def S11PCoordinateValue (d : ℕ) (Core : Type) : S11PCoordinate d Core → Type
  | none => I08FieldModel d
  | some i => S11CoordinateValue d Core i

instance s11p_topology (d : ℕ) (Core : Type) (i : S11PCoordinate d Core) :
    TopologicalSpace (S11PCoordinateValue d Core i) := by
  rcases i with _ | i <;> dsimp [S11PCoordinateValue] <;> infer_instance

instance s11p_measurable (d : ℕ) (Core : Type) (i : S11PCoordinate d Core) :
    MeasurableSpace (S11PCoordinateValue d Core i) := by
  rcases i with _ | i
  · exact inferInstanceAs (MeasurableSpace (I08FieldModel d))
  · exact inferInstanceAs (MeasurableSpace (S11CoordinateValue d Core i))

instance s11p_borel (d : ℕ) (Core : Type) (i : S11PCoordinate d Core) :
    BorelSpace (S11PCoordinateValue d Core i) := by
  rcases i with _ | i
  · exact inferInstanceAs (BorelSpace (I08FieldModel d))
  · exact inferInstanceAs (BorelSpace (S11CoordinateValue d Core i))

instance s11p_polish (d : ℕ) (Core : Type) (i : S11PCoordinate d Core) :
    PolishSpace (S11PCoordinateValue d Core i) := by
  rcases i with _ | i <;> dsimp [S11PCoordinateValue] <;> infer_instance

/-- The enlarged enhanced array. -/
abbrev S11PArray (d : ℕ) (Core : Type) := ∀ i : S11PCoordinate d Core, S11PCoordinateValue d Core i

/-- Projection to the round-2/3 array. -/
def S11PArray.base {d : ℕ} {Core : Type} (x : S11PArray d Core) : S11EnhancedArray d Core :=
  fun i => x (some i)

theorem measurable_S11PArray_base (d : ℕ) (Core : Type) :
    Measurable (S11PArray.base : S11PArray d Core → S11EnhancedArray d Core) :=
  measurable_pi_iff.mpr fun i => measurable_pi_apply (some i)

variable {p : Parameters} {ε : ℕ → Scale}

/-- The enlarged array of the actual LFPP: the round-2/3 array and the field in the A.1 model. -/
def lfppPArray (I2 : S11Prop112 p ε) (I8 : S11Prop82 p ε) (θ : ℕ → I2.Θ) (M : ℕ → ℝ) (n : ℕ)
    (h : S11FieldModel p.d) : S11PArray p.d I8.Core
  | none => I08FieldModel.ofDist h
  | some i => lfppArray p ε I2 I8 θ M n h i

theorem measurable_lfppPArray (I2 : S11Prop112 p ε) (I8 : S11Prop82 p ε) (θ : ℕ → I2.Θ)
    (M : ℕ → ℝ) (n : ℕ) : Measurable (lfppPArray I2 I8 θ M n) := by
  refine measurable_pi_iff.mpr fun i => ?_
  rcases i with _ | i
  · exact I08FieldModel.measurable_ofDist p.d
  · exact (measurable_pi_apply i).comp (measurable_lfppArray p ε I2 I8 θ M n)

/-- A constant family of laws passes to an almost-sure limit (Polish carrier). -/
theorem limit_law_of_ae_tendsto {X Ω : Type*} [TopologicalSpace X] [PolishSpace X]
    [MeasurableSpace X] [BorelSpace X] [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (Xn : ℕ → Ω → X) (Y : Ω → X) (hX : ∀ n, Measurable (Xn n)) (hY : Measurable Y)
    (hconv : ∀ᵐ ω ∂P, Tendsto (fun n => Xn n ω) atTop (𝓝 (Y ω)))
    (law : ProbabilityMeasure X) (hlaw : ∀ n, P.map (Xn n) = (law : Measure X)) :
    P.map Y = (law : Measure X) := by
  have ht := (tendstoInDistribution_of_ae_tendsto
    (fun n => (hX n).aemeasurable) hY.aemeasurable hconv).tendsto
  have hconst : (fun n : ℕ => (⟨P.map (Xn n), inferInstance⟩ : ProbabilityMeasure X)) =
      fun _ => law := by
    funext n
    exact Subtype.ext (hlaw n)
  rw [hconst] at ht
  exact congrArg (fun m : ProbabilityMeasure X => (m : Measure X))
    (tendsto_nhds_unique ht tendsto_const_nhds)

/-- The enhanced coupling with the extra A.1 field coordinate. -/
structure S11LFPPPairingCoupling (p : Parameters) (ε : ℕ → Scale) (I2 : S11Prop112 p ε)
    (I8 : S11Prop82 p ε) where
  /-- The round-2/3 coupling on the same probability space. -/
  base : S11LFPPCoupling p ε I2 I8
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
theorem exists_lfppPairingCoupling (I2 : S11Prop112 p ε) (I8 : S11Prop82 p ε) :
    Nonempty (S11LFPPPairingCoupling p ε I2 I8) := by
  classical
  obtain ⟨L, hL, θ, M, hblock⟩ := prop112_block I2
  let law : Measure (S11FieldModel p.d) := fieldLaw p
  have : IsProbabilityMeasure law := fieldLaw_probability p
  let μ : ℕ → ProbabilityMeasure (S11PArray p.d I8.Core) := fun n =>
    ⟨law.map (lfppPArray I2 I8 θ M n), inferInstance⟩
  have hmarg (n : ℕ) (i : S11PCoordinate p.d I8.Core) :
      (μ n : Measure (S11PArray p.d I8.Core)).map (fun x => x i) =
        law.map (fun h => lfppPArray I2 I8 θ M n h i) := by
    change (law.map (lfppPArray I2 I8 θ M n)).map _ = _
    rw [Measure.map_map (measurable_pi_apply i) (measurable_lfppPArray I2 I8 θ M n)]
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
      S11PArray.base x = lfppArray p ε I2 I8 θ M n (x (some (.inl ()))) ∧
        x none = I08FieldModel.ofDist (x (some (.inl ()))) := by
    change ∀ᵐ x ∂law.map (lfppPArray I2 I8 θ M n), _
    have hm1 : MeasurableSet {x : S11PArray p.d I8.Core |
        S11PArray.base x = lfppArray p ε I2 I8 θ M n (x (some (.inl ())))} :=
      measurableSet_eq_fun (measurable_S11PArray_base _ _)
        ((measurable_lfppArray p ε I2 I8 θ M n).comp
          (measurable_pi_apply (some (.inl ()) : S11PCoordinate p.d I8.Core)))
    have hm2 : MeasurableSet {x : S11PArray p.d I8.Core |
        x none = I08FieldModel.ofDist (x (some (.inl ())))} :=
      measurableSet_eq_fun (measurable_pi_apply (none : S11PCoordinate p.d I8.Core))
        ((I08FieldModel.measurable_ofDist p.d).comp
          (measurable_pi_apply (some (.inl ()) : S11PCoordinate p.d I8.Core)))
    apply (ae_map_iff (measurable_lfppPArray I2 I8 θ M n).aemeasurable (hm1.inter hm2)).mpr
    exact ae_of_all _ fun h => ⟨rfl, rfl⟩
  have hgraph (k : ℕ) : ∀ᵐ ω ∂P,
      S11PArray.base (Zk k ω) = lfppArray p ε I2 I8 θ M (φ k) (Zk k ω (some (.inl ()))) ∧
        Zk k ω none = I08FieldModel.ofDist (Zk k ω (some (.inl ()))) := by
    have h := hgraphLaw (φ k)
    rw [← hlaw k] at h
    exact ae_of_ae_map (hZk k).aemeasurable h
  have hfieldLaw (k : ℕ) : P.map (fun ω => S11PArray.base (Zk k ω) (.inl ())) = fieldLaw p := by
    change P.map ((fun x : S11PArray p.d I8.Core => x (some (.inl ()))) ∘ Zk k) = _
    rw [← Measure.map_map (measurable_pi_apply _) (hZk k), hlaw k, hmarg]
    exact Measure.map_id
  let base : S11LFPPCoupling p ε I2 I8 :=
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

namespace S11LFPPPairingCoupling

variable {I2 : S11Prop112 p ε} {I8 : S11Prop82 p ε} (C : S11LFPPPairingCoupling p ε I2 I8)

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

end S11LFPPPairingCoupling

/-- §§12.1–12.4 for the actual LFPP with the test-pairing clause: the round-3 construction (the
realization of the actual coupling, its retained cube coordinates and core data) on the enlarged
coupling, together with almost-sure convergence of every test pairing of the field copies to the
limiting field, whose law is the field law. -/
theorem s11_lfpp_construction_pairings (hQ : 0 < Q p) (hε : Tendsto ε atTop smallScales)
    (I1 : S11NormalizerRatioLFPP p) (I2c : S11InverseCrossingLFPP p)
    (I3 : S11InternalPointMomentLFPP p) (I2 : S11Prop112 p ε) (I8 : S11Prop82 p ε) :
    ∃ (C : S11LFPPPairingCoupling p ε I2 I8) (k₀ : ℕ),
      (∀ k, Measurable (C.base.hk k) ∧ C.base.P.map (C.base.hk k) = fieldLaw p) ∧
      Measurable C.limitField ∧ C.base.P.map C.limitField = fieldLaw p ∧
      Measurable C.base.epiLim ∧
      ∀ᵐ ω ∂C.base.P,
        (∀ ψ : Test p.d, Tendsto (fun k => C.base.hk k ω ψ) atTop (𝓝 (C.limitField ω ψ))) ∧
        ∃ hω : C.base.CubeGood k₀ ω,
          (∀ k, (C.base.realizationAt k₀ ω hω.1).Dn k =
            prelimitMetric p (ε (C.base.φ k)) (C.base.hk k ω)) ∧
          (∀ z, (C.base.realizationAt k₀ ω hω.1).metric (by have := p.dimension; omega) z =
            C.base.epiLim ω z) ∧
          FiniteRationalCubeCoordinateInput (C.base.realizationAt k₀ ω hω.1).Dext ∧
          ∀ c : I8.Core,
            B_PrelimitCoreNetworkInput (C.base.realizationAt k₀ ω hω.1).Dext (I8.Ipre c)
              (I8.Opre c) (I8.K c) (fun k => I8.α c (C.base.φ k))
              (fun k => C.base.scal k (S11LFPPCoupling.cIdx c) ω) := by
  obtain ⟨C⟩ := exists_lfppPairingCoupling I2 I8
  obtain ⟨k₀, hk₀⟩ := C.base.ae_cubeGood hQ hε I1 I2c I3
  refine ⟨C, k₀, fun k => ⟨C.base.measurable_hk k, C.base.hk_law k⟩, C.measurable_limitField,
    C.limitField_law, C.base.measurable_epiLim, ?_⟩
  filter_upwards [hk₀, C.ae_tendsto_pairings] with ω hω hpair
  exact ⟨hpair, hω, fun k => rfl, C.base.realizationAt_metric k₀ ω hω.1 _,
    C.base.cubeCoordinates k₀ ω hω, fun c => C.base.realizationAt_core k₀ ω hω.1 c⟩

end PositiveQMetric.S11

#print axioms PositiveQMetric.S11.exists_lfppPairingCoupling
#print axioms PositiveQMetric.S11.S11LFPPPairingCoupling.limitField_law
#print axioms PositiveQMetric.S11.S11LFPPPairingCoupling.ae_tendsto_pairings
#print axioms PositiveQMetric.S11.s11_lfpp_construction_pairings
