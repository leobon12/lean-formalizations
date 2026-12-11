import PositiveQMetric.S11.LFPPFieldFacts

/-!
# SV-11.2 for the actual LFPP arrays: the enhanced coupling

SV-11.2, paper §12.2, text lines 2217–2231. `S11LFPPCoupling` records the output of the
extraction `s11_enhanced_extraction_from_field` applied to the actual measurable arrays
`lfppArray`: a subsequence `φ`, a probability space, coupled arrays `Zk k` with the original laws
and graph relations, and their almost-sure limit `Z`. It is data plus the extraction's
conclusions only; `exists_lfppCoupling` constructs it. The Lemma 2.9 parameters `(θ k, M k)` and
the separation `L` are fixed first, from E-24 (`prop112_block`).
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace PositiveQMetric.S11

open Assembly

local instance {X : Type*} [TopologicalSpace X] [LocallyCompactSpace X]
    [SecondCountableTopology X] : MeasurableSpace (Appendix.EpigraphFun X) := borel _

/-- The enhanced coupling of SV-11.2 for the actual LFPP arrays. -/
structure S11LFPPCoupling (p : Parameters) (ε : ℕ → Scale) (I2 : S11Prop112 p ε)
    (I8 : S11Prop82 p ε) where
  θ : ℕ → I2.Θ
  M : ℕ → ℝ
  L : ℕ
  hL : 1 ≤ L
  block : S11AnnularBlockInput (fieldLaw p) L (fun k n z m h => I2.bit (θ k) (M k) n z m h)
  φ : ℕ → ℕ
  mono : StrictMono φ
  Ω : Type
  mΩ : MeasurableSpace Ω
  P : Measure Ω
  prob : IsProbabilityMeasure P
  Zk : ℕ → Ω → S11EnhancedArray p.d I8.Core
  Z : Ω → S11EnhancedArray p.d I8.Core
  measurable_Zk : ∀ k, Measurable (Zk k)
  measurable_Z : Measurable Z
  field_law : ∀ k, P.map (fun ω => Zk k ω (.inl ())) = fieldLaw p
  graph : ∀ k, ∀ᵐ ω ∂P, Zk k ω = lfppArray p ε I2 I8 θ M (φ k) (Zk k ω (.inl ()))
  conv : ∀ᵐ ω ∂P, ∀ i, Tendsto (fun k => Zk k ω i) atTop (𝓝 (Z ω i))

attribute [instance] S11LFPPCoupling.mΩ S11LFPPCoupling.prob

variable {p : Parameters} {ε : ℕ → Scale} {I2 : S11Prop112 p ε} {I8 : S11Prop82 p ε}

/-- SV-11.2: the enhanced coupling exists for every cutoff sequence. -/
theorem exists_lfppCoupling (I2 : S11Prop112 p ε) (I8 : S11Prop82 p ε) :
    Nonempty (S11LFPPCoupling p ε I2 I8) := by
  obtain ⟨L, hL, θ, M, hblock⟩ := prop112_block I2
  let law : ProbabilityMeasure (S11FieldModel p.d) :=
    ⟨fieldLaw p, fieldLaw_probability p⟩
  obtain ⟨φ, hφ, Ω, mΩ, P, hP, Zk, Z, hZk, hZ, -, hfield, hgraph, hconv⟩ :=
    s11_enhanced_extraction_from_field law (lfppArray p ε I2 I8 θ M)
      (measurable_lfppArray p ε I2 I8 θ M) (lfppArray_field p ε I2 I8 θ M)
  exact ⟨⟨θ, M, L, hL, hblock, φ, hφ, Ω, mΩ, P, hP, Zk, Z, hZk, hZ, hfield, hgraph, hconv⟩⟩

namespace S11LFPPCoupling

variable (C : S11LFPPCoupling p ε I2 I8)

/-- The coupled field copies. -/
def hk (k : ℕ) (ω : C.Ω) : Distribution p.d := C.Zk k ω (.inl ())

/-- The limiting field coordinate. -/
def hlim (ω : C.Ω) : Distribution p.d := C.Z ω (.inl ())

/-- Scalar coordinates of the coupled arrays and of their limit. -/
def scal (k : ℕ) (s : S11ScalarIndex p.d I8.Core) (ω : C.Ω) : ℝ≥0∞ := C.Zk k ω (.inr (.inl s))
def scalLim (s : S11ScalarIndex p.d I8.Core) (ω : C.Ω) : ℝ≥0∞ := C.Z ω (.inr (.inl s))

/-- Success bits of the coupled arrays and their limit. -/
def bitk (k : ℕ) (A : S11AnnularIndex p.d) (ω : C.Ω) : Bool := C.Zk k ω (.inr (.inr (.inl A)))
def bitLim (A : S11AnnularIndex p.d) (ω : C.Ω) : Bool := C.Z ω (.inr (.inr (.inl A)))

/-- Epigraph coordinates. -/
def epik (k : ℕ) (ω : C.Ω) : Appendix.EpigraphFun (Space p.d × Space p.d) :=
  C.Zk k ω (.inr (.inr (.inr ())))
def epiLim (ω : C.Ω) : Appendix.EpigraphFun (Space p.d × Space p.d) := C.Z ω (.inr (.inr (.inr ())))

theorem measurable_hk (k : ℕ) : Measurable (C.hk k) :=
  (measurable_pi_apply (.inl () : S11Coordinate p.d I8.Core)).comp (C.measurable_Zk k)

theorem measurable_hlim : Measurable C.hlim :=
  (measurable_pi_apply (.inl () : S11Coordinate p.d I8.Core)).comp C.measurable_Z

theorem measurable_scal (k : ℕ) (s : S11ScalarIndex p.d I8.Core) : Measurable (C.scal k s) :=
  (measurable_pi_apply (.inr (.inl s) : S11Coordinate p.d I8.Core)).comp (C.measurable_Zk k)

theorem measurable_scalLim (s : S11ScalarIndex p.d I8.Core) : Measurable (C.scalLim s) :=
  (measurable_pi_apply (.inr (.inl s) : S11Coordinate p.d I8.Core)).comp C.measurable_Z

theorem measurable_bitk (k : ℕ) (A : S11AnnularIndex p.d) : Measurable (C.bitk k A) :=
  (measurable_pi_apply (.inr (.inr (.inl A)) : S11Coordinate p.d I8.Core)).comp (C.measurable_Zk k)

theorem measurable_bitLim (A : S11AnnularIndex p.d) : Measurable (C.bitLim A) :=
  (measurable_pi_apply (.inr (.inr (.inl A)) : S11Coordinate p.d I8.Core)).comp C.measurable_Z

theorem measurable_epiLim : Measurable C.epiLim :=
  (measurable_pi_apply (.inr (.inr (.inr ())) : S11Coordinate p.d I8.Core)).comp C.measurable_Z

theorem hk_law (k : ℕ) : C.P.map (C.hk k) = fieldLaw p := C.field_law k

/-- The limiting field has the field law. -/
theorem hlim_law : C.P.map C.hlim = fieldLaw p := by
  have h := s11_limit_field_law C.P (fun k ω => (C.Zk k ω (.inl ()) : S11FieldModel p.d))
    (fun ω => (C.Z ω (.inl ()) : S11FieldModel p.d)) (fun k => C.measurable_hk k)
    C.measurable_hlim (C.conv.mono fun _ h => h (.inl ())) ⟨fieldLaw p, fieldLaw_probability p⟩
    C.field_law
  exact h

/-- All graph relations hold simultaneously almost surely. -/
theorem ae_graph : ∀ᵐ ω ∂C.P, ∀ k, C.Zk k ω = lfppArray p ε I2 I8 C.θ C.M (C.φ k) (C.hk k ω) :=
  ae_all_iff.mpr C.graph

theorem scal_eq_of_graph {ω : C.Ω}
    (hω : ∀ k, C.Zk k ω = lfppArray p ε I2 I8 C.θ C.M (C.φ k) (C.hk k ω)) (k : ℕ)
    (s : S11ScalarIndex p.d I8.Core) : C.scal k s ω = lfppScalar p ε I8 (C.φ k) (C.hk k ω) s := by
  unfold scal
  rw [hω k]
  rfl

theorem bitk_eq_of_graph {ω : C.Ω}
    (hω : ∀ k, C.Zk k ω = lfppArray p ε I2 I8 C.θ C.M (C.φ k) (C.hk k ω)) (k : ℕ) (j : ℕ)
    (z : Fin p.d → ℚ) (m : ℕ) :
    C.bitk k (z, ⟨1, one_pos⟩, Nat.pair j m) ω = I2.bit (C.θ j) (C.M j) (C.φ k) z m (C.hk k ω) := by
  unfold bitk
  rw [hω k]
  exact lfppArray_bit p ε I2 I8 C.θ C.M (C.φ k) (C.hk k ω) j z m

theorem epik_eq_of_graph {ω : C.Ω}
    (hω : ∀ k, C.Zk k ω = lfppArray p ε I2 I8 C.θ C.M (C.φ k) (C.hk k ω)) (k : ℕ) :
    C.epik k ω = epiVal p (ε (C.φ k)) (C.hk k ω) := by
  unfold epik
  rw [hω k]
  rfl

/-- Lintegrals of scalar coordinates are those of the original array under the field law. -/
theorem lintegral_scal (k : ℕ) (s : S11ScalarIndex p.d I8.Core) {F : ℝ≥0∞ → ℝ≥0∞}
    (hF : Measurable F) :
    ∫⁻ ω, F (C.scal k s ω) ∂C.P = ∫⁻ h, F (lfppScalar p ε I8 (C.φ k) h s) ∂fieldLaw p := by
  have hae : (fun ω => F (C.scal k s ω)) =ᵐ[C.P]
      fun ω => F (lfppScalar p ε I8 (C.φ k) (C.hk k ω) s) := by
    filter_upwards [C.ae_graph] with ω hω
    rw [C.scal_eq_of_graph hω]
  rw [lintegral_congr_ae hae]
  exact lintegral_comp_of_map (C.measurable_hk k) (C.hk_law k)
    (hF.comp (measurable_lfppScalar p ε I8 (C.φ k) s))

/-- The subsequence of cutoffs still tends to zero. -/
theorem tendsto_cutoff (hε : Tendsto ε atTop smallScales) :
    Tendsto (fun k => ε (C.φ k)) atTop smallScales :=
  hε.comp C.mono.tendsto_atTop

/-- Rescaled subsequence cutoffs tend to zero. -/
theorem tendsto_divScale (hε : Tendsto ε atTop smallScales) (r : Scale) :
    Tendsto (fun k => divScale (ε (C.φ k)) r) atTop smallScales := by
  apply tendsto_comap_iff.mpr
  have h : Tendsto (fun k => (ε (C.φ k)).1) atTop (𝓝 0) :=
    tendsto_comap_iff.mp (C.tendsto_cutoff hε)
  simpa [Function.comp_def, divScale] using h.div_const r.1

end S11LFPPCoupling

end PositiveQMetric.S11

#print axioms PositiveQMetric.S11.exists_lfppCoupling
#print axioms PositiveQMetric.S11.S11LFPPCoupling.hlim_law
#print axioms PositiveQMetric.S11.S11LFPPCoupling.lintegral_scal
