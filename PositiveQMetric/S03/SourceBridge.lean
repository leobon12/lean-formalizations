import PositiveQMetric.S03.Inputs
import PositiveQMetric.Field.StationaryRealization
import PositiveQMetric.Field.FineLocal

/-!
# The §2 field inputs of SV-03.1, discharged for the actual F-0 field

SV-03.1, paper (3.1), text lines 662–669 (PDF p. 13), specializing §2 (2.10),
text lines 380–391. The generic §3 theorems take the smooth fields `H`, `X`, `F`
as parameters together with `ConvolutionDecompositionInput`,
`ConvolutionSymmetryInput` and `FineRestrictionInput`. This module instantiates
the parameters with the actual fields constructed by packet F-0 on the given
white-noise space, and proves all three inputs from F-0's checked theorems:

* `X_t = H_{0,∞} * ρ_{2^{-t}}` is `mollifiedField ρ (dyadicScale t) (Fd ω)`, where
  `Fd` is a fine random distribution (`IsFineVersion` at cutoff one);
* `H_k` is a continuous version of the sharp field (`IsSharpVersion`);
* `X^f_{k,t}` is the mollified remainder `fineBelow (Fd ω) H_k(ω)`.

Only the defining properties of these objects are hypotheses (`IsWhiteNoise`,
`IsFineVersion`, `IsSharpVersion`, the support radii of `K` and `ρ`); no
probabilistic conclusion is assumed. The orthogonal covariance of the
convolution integrand (radial `K` and `ρ`) is proved here; F-0 only exports
translations and dilations.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal

namespace PositiveQMetric

/-! ### The actual fields -/

section Fields

variable {d : ℕ} {Ω : Type*}

/-- The continuous sharp coarse field `H_k` of (2.1), from continuous versions. -/
def sourceSharp (Hs : ℝ≥0 → Space d → Ω → ℝ)
    (hc : ∀ k ω, Continuous fun x => Hs k x ω) (k : ℝ≥0) (ω : Ω) : C(Space d, ℝ) :=
  ⟨fun x => Hs k x ω, hc k ω⟩

/-- The stationary convolution field `X_t = H_{0,∞} * ρ_{2^{-t}}` of §2. -/
def sourceStationary (ρ : Mollifier d) (Fd : Ω → Distribution d) (t : ℝ≥0) (ω : Ω) :
    C(Space d, ℝ) :=
  mollifiedField ρ (dyadicScale t) (Fd ω)

/-- The fine convolution field `X^f_{k,t}` of (2.10), on its source domain `k ≤ t`. -/
def sourceFine (ρ : Mollifier d) (Fd : Ω → Distribution d) (Hs : ℝ≥0 → Space d → Ω → ℝ)
    (hc : ∀ k ω, Continuous fun x => Hs k x ω) (p : CutoffPair) (ω : Ω) : C(Space d, ℝ) :=
  mollifiedField ρ (dyadicScale p.1.2) (fineBelow (Fd ω) (sourceSharp Hs hc p.1.1 ω))

end Fields

/-! ### Measurability and independence on the space of continuous fields -/

section Measurable

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]

theorem measurable_sourceStationary (ρ : Mollifier d) {Fd : Ω → Distribution d}
    (hF : Measurable Fd) (t : ℝ≥0) : Measurable (sourceStationary ρ Fd t) :=
  (measurable_mollifiedField ρ _).comp hF

theorem measurable_sourceFine (ρ : Mollifier d) {Fd : Ω → Distribution d}
    (hF : Measurable Fd) {Hs : ℝ≥0 → Space d → Ω → ℝ}
    (hc : ∀ k ω, Continuous fun x => Hs k x ω) (hm : ∀ k x, Measurable (Hs k x))
    (p : CutoffPair) : Measurable (sourceFine ρ Fd Hs hc p) :=
  (measurable_mollifiedField ρ _).comp
    (HigherDimLQGMetric.wns_measurable_sub_ofCont hF (hc p.1.1) (hm p.1.1))

/-- The Borel sigma algebra of continuous fields pulls back to the evaluation sigma algebra. -/
theorem comap_continuousMap_eq {α β : Type*} [TopologicalSpace α] [SecondCountableTopology α]
    [LocallyCompactSpace α] (f : β → C(α, ℝ)) :
    MeasurableSpace.comap f inferInstance =
      MeasurableSpace.comap (fun b x => f b x) MeasurableSpace.pi := by
  rw [ContinuousMap.measurableSpace_eq_iSup_comap_eval, MeasurableSpace.pi,
    MeasurableSpace.comap_iSup, MeasurableSpace.comap_iSup]
  congr 1
  funext x
  rw [MeasurableSpace.comap_comp, MeasurableSpace.comap_comp]
  rfl

/-- Independence of continuous-field valued maps is independence of their evaluations. -/
theorem indepFun_continuousMap_iff {P : Measure Ω} (f g : Ω → C(Space d, ℝ)) :
    IndepFun f g P ↔ IndepFun (fun ω x => f ω x) (fun ω x => g ω x) P := by
  unfold IndepFun Kernel.IndepFun
  rw [comap_continuousMap_eq f, comap_continuousMap_eq g]

end Measurable

/-! ### (2.10): split, independence, and the process scaling law -/

section Decomposition

variable {d : ℕ} [NeZero d] {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  {W : WhiteNoiseIndex d → Ω → ℝ}

/-- `ConvolutionDecompositionInput` holds for the actual F-0 fields. -/
theorem convolutionDecompositionInput_source (hW : IsWhiteNoise P W) (K : NoiseKernel d)
    {Fd : Ω → Distribution d} (hF : IsFineVersion P W K ⟨1, zero_lt_one⟩ Fd)
    (ρ : Mollifier d) {Hs : ℝ≥0 → Space d → Ω → ℝ}
    (hH : ∀ k, IsSharpVersion P W K k (Hs k)) :
    ConvolutionDecompositionInput P ρ (sourceSharp Hs fun k => (hH k).continuous)
      (sourceStationary ρ Fd) (sourceFine ρ Fd Hs fun k => (hH k).continuous) := by
  have := hW.isProbabilityMeasure
  rintro ⟨⟨k, t⟩, hkt⟩
  refine ⟨ae_of_all _ fun ω => ?_, ?_, fun z => ?_⟩
  · ext x
    exact stationaryField_split ρ t (Fd ω) (sourceSharp Hs (fun k => (hH k).continuous) k ω) x
  · rw [indepFun_continuousMap_iff]
    exact independent_stationary_split hW K hF ρ k t (hH k)
  · refine ⟨?_, (measurable_sourceStationary ρ hF.measurable _).aemeasurable, ?_⟩
    · exact ((ContinuousMap.continuous_precomp
        (⟨fun x => z + (dyadicScale k).1 • x, by fun_prop⟩ : C(Space d, Space d))).measurable.comp
        (measurable_sourceFine ρ hF.measurable (fun k => (hH k).continuous)
          (fun k => (hH k).measurable) _)).aemeasurable
    · exact stationaryFine_scaling_contField hW K hF ρ k t hkt z (hH k)

end Decomposition

/-! ### Compact-support locality of the fine field -/

section Locality

variable {d : ℕ} [NeZero d] {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  {W : WhiteNoiseIndex d → Ω → ℝ}

omit [NeZero d] in
/-- The scaled mollifier test has maximum-norm support radius `Rρ ε`. -/
theorem mollifierTest_tsupport_subset_cbox (ρ : Mollifier d) {Rρ : ℝ}
    (hρ : tsupport ρ.1 ⊆ Metric.closedBall 0 Rρ) (ε : Scale) (x : Space d) :
    tsupport (mollifierTest ρ ε x) ⊆ HigherDimLFPP.DGZ.cbox x (Rρ * ε.1) := by
  apply (HigherDimLFPP.DGZ.isClosed_cbox x _).closure_subset_iff.mpr
  intro y hy
  have hn : ρ.1 (ε.1⁻¹ • (x - y)) ≠ 0 := by
    intro hz
    exact hy (by simp only [mollifierTest_apply, hz, mul_zero])
  have hr := hρ (subset_tsupport ρ.1 hn)
  have hnorm : ‖ε.1⁻¹ • (x - y)‖ ≤ Rρ := by
    simpa only [Metric.mem_closedBall, dist_zero_right] using hr
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr ε.2)] at hnorm
  have hnorm' : ‖x - y‖ ≤ Rρ * ε.1 := by
    have hh := mul_le_mul_of_nonneg_left hnorm ε.2.le
    rw [← mul_assoc, mul_inv_cancel₀ ε.2.ne', one_mul] at hh
    simpa only [mul_comm] using hh
  intro i
  have hi := HigherDimLFPP.DGZ.abs_apply_le_norm (x - y) i
  have hi' : |y i - x i| ≤ ‖x - y‖ := by simpa only [PiLp.sub_apply, abs_sub_comm] using hi
  exact hi'.trans hnorm'

omit [NeZero d] in
/-- Noise spaces grow with their spatial region. -/
theorem wnsNoiseSpace_mono {A B : Set (Space d)} (hAB : A ⊆ B) (b : ℝ) :
    HigherDimLQGMetric.wnsNoiseSpace A b ⊆ HigherDimLQGMetric.wnsNoiseSpace B b := by
  intro f hf
  change ∀ᵐ p ∂volume, p ∉ Ioo 0 b ×ˢ B → (f : ℝ × Space d → ℝ) p = 0
  filter_upwards [hf] with p hp hnot
  exact hp fun hmem => hnot ⟨hmem.1, hAB hmem.2⟩

omit [NeZero d] in
/-- The kernel neighbourhood of a mollifier box around a point of `cbox a R` stays in the
enlarged box of radius `R+(R_K+Rρ)b`, whenever the mollifier scale is at most `b`. -/
theorem noiseNeighborhood_cbox_subset {a x : Space d} {R R_K Rρ ε b : ℝ}
    (hx : x ∈ HigherDimLFPP.DGZ.cbox a R) (hRρ : 0 ≤ Rρ) (hεb : ε ≤ b) :
    noiseNeighborhood (HigherDimLFPP.DGZ.cbox x (Rρ * ε)) (R_K * b) ⊆
      HigherDimLFPP.DGZ.cbox a (R + (R_K + Rρ) * b) := by
  rintro y ⟨u, hu, huy⟩ i
  have h1 : |y i - u i| ≤ ‖u - y‖ := by
    have := HigherDimLFPP.DGZ.abs_apply_le_norm (u - y) i
    simpa only [PiLp.sub_apply, abs_sub_comm] using this
  have h2 := hu i
  have h3 := hx i
  have h4 : Rρ * ε ≤ Rρ * b := mul_le_mul_of_nonneg_left hεb hRρ
  calc |y i - a i| ≤ |y i - u i| + |u i - x i| + |x i - a i| := by
        have := abs_sub_le (y i) (u i) (a i)
        have := abs_sub_le (u i) (x i) (a i)
        linarith
    _ ≤ R + (R_K + Rρ) * b := by nlinarith

/-- `FineRestrictionInput` holds for the actual fine convolution field, with the kernel's and
the mollifier's Euclidean support radii. -/
theorem fineRestrictionInput_source (hW : IsWhiteNoise P W) (K : NoiseKernel d)
    {Fd : Ω → Distribution d} (hF : IsFineVersion P W K ⟨1, zero_lt_one⟩ Fd)
    (ρ : Mollifier d) {Hs : ℝ≥0 → Space d → Ω → ℝ}
    (hH : ∀ k, IsSharpVersion P W K k (Hs k)) {R_K Rρ : ℝ}
    (hK : ∀ v, R_K ≤ ‖v‖ → K.1 v = 0) (hRρ : 0 ≤ Rρ)
    (hρ : tsupport ρ.1 ⊆ Metric.closedBall 0 Rρ) :
    FineRestrictionInput P W (sourceFine ρ Fd Hs fun k => (hH k).continuous) R_K Rρ := by
  rintro ⟨⟨k, t⟩, hkt⟩ a R _hR x hx
  have hεb : (dyadicScale t).1 ≤ (dyadicScale k).1 := by
    change (2 : ℝ) ^ (-(t : ℝ)) ≤ 2 ^ (-(k : ℝ))
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (neg_le_neg (by exact_mod_cast hkt))
  have hvec : convolutionVector K (dyadicScale k) ρ (dyadicScale t) x ∈
      HigherDimLQGMetric.wnsNoiseSpace
        (HigherDimLFPP.DGZ.cbox a (R + (R_K + Rρ) * (dyadicScale k).1)) (dyadicScale k).1 := by
    rw [convolutionVector_eq_wnsFine, ← fineVector_eq_wnsFine]
    exact wnsNoiseSpace_mono (noiseNeighborhood_cbox_subset hx hRρ hεb) _
      (fineVector_localized K (dyadicScale k) hK _
        (mollifierTest_tsupport_subset_cbox ρ hρ (dyadicScale t) x))
  exact HigherDimLQGMetric.measurable_wnsSigma_of_ae_eq
    ((ContinuousMap.measurable_eval x).comp (measurable_sourceFine ρ hF.measurable
      (fun k => (hH k).continuous) (fun k => (hH k).measurable) _)) hvec
    (stationaryFine_ae_eq hW K hF ρ k t (hH k) x)

end Locality

/-! ### Translation and orthogonal invariance of the stationary field -/

section Symmetry

variable {d : ℕ} [NeZero d] {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  {W : WhiteNoiseIndex d → Ω → ℝ}

omit [NeZero d] in
/-- Integrals over Euclidean space are invariant under the rigid motion `u ↦ z + O u`. -/
theorem integral_comp_rigid (z : Space d) (O : Space d ≃ₗᵢ[ℝ] Space d) (g : Space d → ℝ) :
    ∫ u, g (z + O u) = ∫ w, g w := by
  rw [O.measurePreserving.integral_comp O.toHomeomorph.measurableEmbedding
    (fun v => g (z + v))]
  exact integral_add_left_eq_self g z

omit [NeZero d] in
/-- The convolved kernel of a rigidly moved mollifier test, by radiality of `K` and `ρ`. -/
theorem wnsConv_mollifier_rigid (K : NoiseKernel d) (ρ : Mollifier d) (ε : Scale)
    (z x y : Space d) (O : Space d ≃ₗᵢ[ℝ] Space d) (s : ℝ) :
    KernelBand.wnsConv K s y (mollifierTest ρ ε (z + O x)) =
      KernelBand.wnsConv K s (O.symm (y - z)) (mollifierTest ρ ε x) := by
  unfold KernelBand.wnsConv
  rw [← integral_comp_rigid z O]
  congr 1
  funext u
  have hK : HigherDimLFPP.scaleKernel K.1 s (z + O u - y) =
      HigherDimLFPP.scaleKernel K.1 s (u - O.symm (y - z)) := by
    unfold HigherDimLFPP.scaleKernel
    congr 1
    apply K.2.radial
    have he : s⁻¹ • (z + O u - y) = O (s⁻¹ • (u - O.symm (y - z))) := by
      rw [map_smul, map_sub, LinearIsometryEquiv.apply_symm_apply]
      congr 1
      abel
    rw [he, LinearIsometryEquiv.norm_map]
  have hρ : mollifierTest ρ ε (z + O x) (z + O u) = mollifierTest ρ ε x u := by
    simp only [mollifierTest_apply]
    congr 1
    apply ρ.2.2.1
    have he : ε.1⁻¹ • (z + O x - (z + O u)) = O (ε.1⁻¹ • (x - u)) := by
      rw [map_smul, map_sub]
      congr 1
      abel
    rw [he, LinearIsometryEquiv.norm_map]
  rw [hK, hρ]

/-- Rigid motions act on convolution integrands by the white-noise isometry `V_T`. -/
theorem convolutionVector_rigid (K : NoiseKernel d) (b : Scale) (ρ : Mollifier d)
    (ε : Scale) (z x : Space d) (O : Space d ≃ₗᵢ[ℝ] Space d) :
    convolutionVector K b ρ ε (z + O x) =
      HigherDimLFPP.simL2 O z one_pos (convolutionVector K b ρ ε x) := by
  apply Lp.ext
  filter_upwards [(KernelBand.memLp_wnsFn_fine K b.2 (mollifierTest ρ ε (z + O x))).coeFn_toLp,
    HigherDimLFPP.coeFn_simL2 O z one_pos (convolutionVector K b ρ ε x),
    HigherDimLFPP.simFun_congr O z one_pos
      (KernelBand.memLp_wnsFn_fine K b.2 (mollifierTest ρ ε x)).coeFn_toLp] with p h1 h2 h3
  rw [show (convolutionVector K b ρ ε (z + O x) : ℝ × Space d → ℝ) p = _ from h1, h2]
  rw [show HigherDimLFPP.simFun O z 1 (convolutionVector K b ρ ε x) p = _ from h3]
  obtain ⟨s, y⟩ := p
  simp only [HigherDimLFPP.simFun, HigherDimLFPP.simST, KernelBand.wnsFn, inv_one, one_mul,
    one_smul, Real.one_rpow]
  by_cases hs : s ∈ Ioo 0 b.1
  · rw [indicator_of_mem hs, indicator_of_mem hs]
    exact wnsConv_mollifier_rigid K ρ ε z x y O s
  · rw [indicator_of_notMem hs, indicator_of_notMem hs]

/-- `ConvolutionSymmetryInput` holds for the actual stationary convolution field:
its entire law on continuous fields is invariant under every rigid motion. -/
theorem convolutionSymmetryInput_source (hW : IsWhiteNoise P W) (K : NoiseKernel d)
    {Fd : Ω → Distribution d} (hF : IsFineVersion P W K ⟨1, zero_lt_one⟩ Fd)
    (ρ : Mollifier d) : ConvolutionSymmetryInput P (sourceStationary ρ Fd) := by
  have := hW.isProbabilityMeasure
  intro t z O
  have hX := measurable_sourceStationary ρ hF.measurable t
  let T : C(Space d, Space d) := ⟨fun x => z + O x, continuous_const.add O.continuous⟩
  refine ⟨((ContinuousMap.continuous_precomp T).measurable.comp hX).aemeasurable,
    hX.aemeasurable, ?_⟩
  have hp : ∀ φ : Test d, (fun ω => Fd ω φ) =ᵐ[P] W (KernelBand.wnsFine K 1 φ) := by
    intro φ
    simpa only [fineVector_eq_wnsFine] using hF.ae_pairing φ
  have hmx : ∀ x, Measurable fun ω => sourceStationary ρ Fd t ω x := fun x =>
    (ContinuousMap.measurable_eval x).comp hX
  let cv : Space d → WhiteNoiseIndex d :=
    fun x => convolutionVector K ⟨1, zero_lt_one⟩ ρ (dyadicScale t) x
  have hpi : P.map (fun ω x => sourceStationary ρ Fd t ω (z + O x)) =
      P.map (fun ω x => sourceStationary ρ Fd t ω x) := by
    have h1 : P.map (fun ω x => sourceStationary ρ Fd t ω (z + O x)) =
        P.map (fun ω x => W (HigherDimLFPP.simL2 O z one_pos (cv x)) ω) := by
      refine map_eq_of_forall_ae_eq (X := fun x ω => sourceStationary ρ Fd t ω (z + O x))
        (Y := fun x ω => W (HigherDimLFPP.simL2 O z one_pos (cv x)) ω)
        (measurable_pi_iff.mpr fun x => hmx (z + O x)).aemeasurable
        (measurable_pi_iff.mpr fun x => hW.measurable _).aemeasurable fun x => ?_
      have h := stationaryField_ae_eq_integral K ρ t hp (z + O x)
      simp only [stationaryIntegral, convolutionIntegral, convolutionVector_rigid] at h
      exact h
    have h2 : P.map (fun ω x => W (HigherDimLFPP.simL2 O z one_pos (cv x)) ω) =
        P.map (fun ω x => W (cv x) ω) :=
      (hW.comp_simL2 O z one_pos).map_eq hW cv
    have h3 : P.map (fun ω x => sourceStationary ρ Fd t ω x) =
        P.map (fun ω x => W (cv x) ω) :=
      map_eq_of_forall_ae_eq (X := fun x ω => sourceStationary ρ Fd t ω x)
        (Y := fun x ω => W (cv x) ω)
        (measurable_pi_iff.mpr hmx).aemeasurable
        (measurable_pi_iff.mpr fun x => hW.measurable _).aemeasurable
        fun x => stationaryField_ae_eq_integral K ρ t hp x
    rw [h1, h2, h3]
  exact HigherDimLFPP.map_contField_eq_of_map_eq
    (H := fun x ω => sourceStationary ρ Fd t ω (z + O x))
    (H' := fun x ω => sourceStationary ρ Fd t ω x)
    (fun ω => (sourceStationary ρ Fd t ω).continuous.comp T.continuous)
    (fun x => hmx (z + O x)) (fun ω => (sourceStationary ρ Fd t ω).continuous) hmx hpi

end Symmetry

end PositiveQMetric

#print axioms PositiveQMetric.convolutionDecompositionInput_source
#print axioms PositiveQMetric.fineRestrictionInput_source
#print axioms PositiveQMetric.convolutionVector_rigid
#print axioms PositiveQMetric.convolutionSymmetryInput_source
