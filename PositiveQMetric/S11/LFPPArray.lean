import PositiveQMetric.S11.LFPPInputs

/-!
# The enhanced array of SV-11.2 for the actual LFPP

SV-11.2, paper §12.2, text lines 2217–2231. `lfppArray` is the countable enhanced array at cutoff
`ε n`, as a measurable function of its own field sample: the field itself; the boundary set
distances `D_n(∂V,∂W)` of all rational cube pairs; the doubled-cube crossings of all rational
annular indices; all rational point distances; all rational-point internal distances in finite
rational polycubes; the normalizer ratios at positive rational scales; the core masses of
Proposition 8.2; the success bits of Proposition 11.2 (for the Lemma 2.9 parameters `(θ k, M k)`,
tagged by `Nat.pair k m`); and the A.4 epigraph coordinate of `D_n`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal NNReal

namespace PositiveQMetric.S11

open Assembly

local instance {X : Type*} [TopologicalSpace X] [LocallyCompactSpace X]
    [SecondCountableTopology X] : MeasurableSpace (Appendix.EpigraphFun X) := borel _

section Indices
variable {d : ℕ} {Core : Type}

/-- Field coordinate. -/
def fieldIdx : S11Coordinate d Core := .inl ()
/-- Boundary set distance coordinate of a rational cube pair. -/
def bdryIdx (V W : RationalCube d) : S11Coordinate d Core := .inr (.inl (.inl (V, W)))
/-- Rational point distance coordinate. -/
def pointIdx (x y : Fin d → ℚ) : S11Coordinate d Core := .inr (.inl (.inr (.inr (.inl (x, y)))))
/-- Core mass coordinate. -/
def coreIdx (c : Core) : S11Coordinate d Core :=
  .inr (.inl (.inr (.inr (.inr (.inr (.inr c))))))
/-- Success bit coordinate for Lemma 2.9 parameter `k`, centre `z`, dyadic level `m`. -/
def bitIdx (k : ℕ) (z : Fin d → ℚ) (m : ℕ) : S11Coordinate d Core :=
  .inr (.inr (.inl (z, ⟨1, one_pos⟩, Nat.pair k m)))
/-- Epigraph coordinate. -/
def epiIdx : S11Coordinate d Core := .inr (.inr (.inr ()))

end Indices

variable (p : Parameters) (ε : ℕ → Scale)

/-- The positive rational scale `r` as a `Scale`. -/
def ratScale (r : {r : ℚ // 0 < r}) : Scale := ⟨(r.1 : ℝ), by exact_mod_cast r.2⟩

/-- The scalar coordinates at cutoff `ε n`. -/
def lfppScalar (I8 : S11Prop82 p ε) (n : ℕ) (h : Distribution p.d) :
    S11ScalarIndex p.d I8.Core → ℝ≥0∞
  | .inl (V, W) => boundaryVal p (ε n) V W h
  | .inr (.inl A) => boundaryVal p (ε n) (A.1, A.2.1) (boundaryDoubleCube (A.1, A.2.1)) h
  | .inr (.inr (.inl (x, y))) => pointVal p (ε n) x y h
  | .inr (.inr (.inr (.inl (F, x, y)))) => internalVal p (ε n) F x y h
  | .inr (.inr (.inr (.inr (.inl r)))) =>
      ENNReal.ofReal ((r.1 : ℝ) * a p (divScale (ε n) (ratScale r)) / a p (ε n))
  | .inr (.inr (.inr (.inr (.inr c)))) => I8.mass c n h

theorem measurable_lfppScalar (I8 : S11Prop82 p ε) (n : ℕ) (s : S11ScalarIndex p.d I8.Core) :
    Measurable fun h => lfppScalar p ε I8 n h s := by
  rcases s with ⟨V, W⟩ | A | ⟨x, y⟩ | ⟨F, x, y⟩ | r | c
  · exact measurable_boundaryVal p _ V W
  · exact measurable_boundaryVal p _ _ _
  · exact measurable_pointVal p _ x y
  · exact measurable_internalVal p _ F x y
  · exact measurable_const
  · exact I8.measurable_mass c n

/-- The success bit coordinate. -/
def lfppBit (I2 : S11Prop112 p ε) (θ : ℕ → I2.Θ) (M : ℕ → ℝ) (n : ℕ)
    (A : S11AnnularIndex p.d) (h : Distribution p.d) : Bool :=
  I2.bit (θ (Nat.unpair A.2.2).1) (M (Nat.unpair A.2.2).1) n A.1 (Nat.unpair A.2.2).2 h

/-- The whole enhanced array at cutoff `ε n`, as a function of its own field sample. -/
def lfppArray (I2 : S11Prop112 p ε) (I8 : S11Prop82 p ε) (θ : ℕ → I2.Θ) (M : ℕ → ℝ) (n : ℕ)
    (h : S11FieldModel p.d) : S11EnhancedArray p.d I8.Core
  | .inl () => h
  | .inr (.inl s) => lfppScalar p ε I8 n h s
  | .inr (.inr (.inl A)) => lfppBit p ε I2 θ M n A h
  | .inr (.inr (.inr ())) => epiVal p (ε n) h

theorem measurable_lfppArray (I2 : S11Prop112 p ε) (I8 : S11Prop82 p ε) (θ : ℕ → I2.Θ)
    (M : ℕ → ℝ) (n : ℕ) : Measurable (lfppArray p ε I2 I8 θ M n) := by
  refine measurable_pi_iff.mpr fun i => ?_
  rcases i with ⟨⟩ | s | A | ⟨⟩
  · exact measurable_id
  · exact measurable_lfppScalar p ε I8 n s
  · exact I2.measurable_bit _ _ n _ _
  · exact measurable_epiVal p (ε n)

theorem lfppArray_field (I2 : S11Prop112 p ε) (I8 : S11Prop82 p ε) (θ : ℕ → I2.Θ)
    (M : ℕ → ℝ) (n : ℕ) (h : S11FieldModel p.d) :
    lfppArray p ε I2 I8 θ M n h (.inl ()) = h := rfl

@[simp] theorem lfppArray_bdry (I2 : S11Prop112 p ε) (I8 : S11Prop82 p ε) (θ : ℕ → I2.Θ)
    (M : ℕ → ℝ) (n : ℕ) (h : S11FieldModel p.d) (V W : RationalCube p.d) :
    lfppArray p ε I2 I8 θ M n h (bdryIdx V W) = boundaryVal p (ε n) V W h := rfl

@[simp] theorem lfppArray_point (I2 : S11Prop112 p ε) (I8 : S11Prop82 p ε) (θ : ℕ → I2.Θ)
    (M : ℕ → ℝ) (n : ℕ) (h : S11FieldModel p.d) (x y : Fin p.d → ℚ) :
    lfppArray p ε I2 I8 θ M n h (pointIdx x y) = pointVal p (ε n) x y h := rfl

@[simp] theorem lfppArray_core (I2 : S11Prop112 p ε) (I8 : S11Prop82 p ε) (θ : ℕ → I2.Θ)
    (M : ℕ → ℝ) (n : ℕ) (h : S11FieldModel p.d) (c : I8.Core) :
    lfppArray p ε I2 I8 θ M n h (coreIdx c) = I8.mass c n h := rfl

@[simp] theorem lfppArray_bit (I2 : S11Prop112 p ε) (I8 : S11Prop82 p ε) (θ : ℕ → I2.Θ)
    (M : ℕ → ℝ) (n : ℕ) (h : S11FieldModel p.d) (k : ℕ) (z : Fin p.d → ℚ) (m : ℕ) :
    lfppArray p ε I2 I8 θ M n h (bitIdx k z m) = I2.bit (θ k) (M k) n z m h := by
  simp only [lfppArray, bitIdx, lfppBit, Nat.unpair_pair]
  rfl

@[simp] theorem lfppArray_epi (I2 : S11Prop112 p ε) (I8 : S11Prop82 p ε) (θ : ℕ → I2.Θ)
    (M : ℕ → ℝ) (n : ℕ) (h : S11FieldModel p.d) :
    lfppArray p ε I2 I8 θ M n h epiIdx = epiVal p (ε n) h := rfl

/-- A measurable map with law `μ` transfers lintegrals of compositions. -/
theorem lintegral_comp_of_map {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {P : Measure Ω} {Y : Ω → Ω'} (hY : Measurable Y) {μ : Measure Ω'} (hlaw : P.map Y = μ)
    {f : Ω' → ℝ≥0∞} (hf : Measurable f) : ∫⁻ ω, f (Y ω) ∂P = ∫⁻ x, f x ∂μ := by
  rw [← hlaw, lintegral_map hf hY]

/-- A measurable map with law `μ` transfers measures of preimages. -/
theorem measure_preimage_of_map {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {P : Measure Ω} {Y : Ω → Ω'} (hY : Measurable Y) {μ : Measure Ω'} (hlaw : P.map Y = μ)
    {S : Set Ω'} (hS : MeasurableSet S) : P (Y ⁻¹' S) = μ S := by
  rw [← hlaw, Measure.map_apply hY hS]

/-- A Gaussian law transfers through a measurable map with the right law. -/
theorem hasGaussianLaw_comp_of_map {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {P : Measure Ω} {Y : Ω → Ω'} (hY : Measurable Y) {μ : Measure Ω'} (hlaw : P.map Y = μ)
    {f : Ω' → ℝ} (hf : Measurable f) (h : ProbabilityTheory.HasGaussianLaw f μ) :
    ProbabilityTheory.HasGaussianLaw (f ∘ Y) P :=
  ⟨(hf.comp hY).aemeasurable, by rw [← Measure.map_map hf hY, hlaw]; exact h.isGaussian_map⟩

end PositiveQMetric.S11

#print axioms PositiveQMetric.S11.measurable_lfppArray
#print axioms PositiveQMetric.S11.lfppArray_bit
