import PositiveQMetric.Field.Stationary

/-! # The exact independent convolution decomposition in (2.10) -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped RealInnerProductSpace ENNReal NNReal
namespace PositiveQMetric
open HigherDimLFPP (bandVecM IsPairable)
open HigherDimLQGMetric (posM)
variable {d : ℕ} [NeZero d]

/-- The coarse scale-band integrand convolved with the literal mollifier. -/
def coarseConvolutionVector (K : NoiseKernel d) (b : Scale) (ρ : Mollifier d) (ε : Scale)
    (x : Space d) : WhiteNoiseIndex d :=
  ((KernelBand.wns_isPairable_fine K (by norm_num : (0 : ℝ) < 1)
    (mollifierTest ρ ε x)).mono_set measurableSet_Ico
      (show Ico b.1 1 ⊆ Ioo (0 : ℝ) 1 from
        fun _ hs => ⟨b.2.trans_le hs.1, hs.2⟩)).toLp _

theorem coarseConvolutionVector_eq_bandVecM (K : NoiseKernel d) (b : Scale) (ρ : Mollifier d)
    (ε : Scale) (x : Space d) :
    coarseConvolutionVector K b ρ ε x = bandVecM K.1 (Ico b.1 1)
      (posM (mollifierTest ρ ε x)) (posM (-(mollifierTest ρ ε x : Space d → ℝ))) := by
  unfold coarseConvolutionVector
  exact (HigherDimLFPP.bandVecM_eq_toLp _).symm

/-- Literal convolution of the coarse field, expressed as a scale-band stochastic integral. -/
def coarseConvolutionIntegral {Ω : Type*} (W : WhiteNoiseIndex d → Ω → ℝ)
    (K : NoiseKernel d) (b : Scale) (ρ : Mollifier d) (ε : Scale)
    (x : Space d) : Ω → ℝ := W (coarseConvolutionVector K b ρ ε x)

/-- The exact Hilbert-space identity behind (2.10), including the endpoint `b = 1`. -/
theorem convolutionVector_split (K : NoiseKernel d) (b : Scale) (hb : b.1 ≤ 1)
    (ρ : Mollifier d) (ε : Scale) (x : Space d) :
    convolutionVector K ⟨1, zero_lt_one⟩ ρ ε x =
      coarseConvolutionVector K b ρ ε x + convolutionVector K b ρ ε x := by
  have hset : Ioo (0 : ℝ) 1 = Ioo 0 b.1 ∪ Ico b.1 1 := by
    ext s
    simp only [mem_Ioo, mem_union, mem_Ico]
    constructor
    · intro h
      rcases lt_or_ge s b.1 with hs | hs
      · exact Or.inl ⟨h.1, hs⟩
      · exact Or.inr ⟨hs, h.2⟩
    · rintro (h | h)
      · exact ⟨h.1, h.2.trans_le hb⟩
      · exact ⟨b.2.trans_le h.1, h.2⟩
  have hd : Disjoint (Ioo (0 : ℝ) b.1) (Ico b.1 1) := by
    rw [Set.disjoint_left]
    intro s hs hs'
    exact (not_le.2 hs.2) hs'.1
  rw [convolutionVector_eq_wnsFine, convolutionVector_eq_wnsFine,
    coarseConvolutionVector_eq_bandVecM, KernelBand.wnsFine, KernelBand.wnsFine]
  rw [hset, HigherDimLFPP.bandVecM_union measurableSet_Ioo measurableSet_Ico hd
    (hset ▸ KernelBand.wns_isPairable_fine K zero_lt_one (mollifierTest ρ ε x)), add_comm]

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  {W : WhiteNoiseIndex d → Ω → ℝ}

/-- The convolution split is exact almost surely on the original noise space. -/
theorem convolutionIntegral_split (hW : IsWhiteNoise P W) (K : NoiseKernel d)
    (b : Scale) (hb : b.1 ≤ 1) (ρ : Mollifier d) (ε : Scale) (x : Space d) :
    convolutionIntegral W K ⟨1, zero_lt_one⟩ ρ ε x =ᵐ[P]
      fun ω => coarseConvolutionIntegral W K b ρ ε x ω + convolutionIntegral W K b ρ ε x ω := by
  unfold convolutionIntegral coarseConvolutionIntegral
  rw [convolutionVector_split K b hb]
  exact hW.add_ae _ _

/-- Independence in (2.10) holds for the entire spatial fields. -/
theorem independent_convolution_split (hW : IsWhiteNoise P W) (K : NoiseKernel d)
    (b : Scale) (ρ : Mollifier d) (ε : Scale) :
    IndepFun (fun ω x => coarseConvolutionIntegral W K b ρ ε x ω)
      (fun ω x => convolutionIntegral W K b ρ ε x ω) P := by
  apply hW.indepFun_of_inner_eq_zero
  intro x y
  rw [coarseConvolutionVector_eq_bandVecM, convolutionVector_eq_wnsFine, KernelBand.wnsFine]
  apply HigherDimLFPP.inner_bandVecM_eq_zero_of_disjoint
  rw [Set.disjoint_left]
  intro s hs hs'
  exact (not_lt.2 hs.1) hs'.2

end PositiveQMetric
