import PositiveQMetric.S09.BridgedCellCrossing

/-!
# The cell inverse-crossing variable as a function of the fine blocks (bridged, SV-09.13/17)

The fine kernel `g_n − g_K` is orthogonal to the coarse subspace at `2^{-K}`, so its realized field
reads only the fine coordinates, for every configuration (`fineKernelField_indep`). Almost surely it is
the fine increment `H_n − H_K` of the realized fields (`coordField_sub_ae`). Hence, for the cell
split, `cellFineOnly Kn K Mb n f` is a function of the fine coordinates alone whose rescaled versions
have the law of the reference sharp field at depth `n − K`, and
`cell_fine_inverse_crossing_moment`: the inverse-crossing variable `Z_S` of the rescaled fine field
around any point, read on the copy space of the cell blocks, has §5's moments with one constant,
uniformly in the point, `K`, `n` and the box parameter. This is the `Z_S` factor of `Fx = Y_S Z_S`.
-/

noncomputable section

open MeasureTheory ProbabilityTheory
open GaussianLQG GaussianLQG.GaussLp
open PositiveQMetric.Bridges
open HigherDimLQGMetric.DGZ (acrossDist measurable_acrossDist)
open scoped RealInnerProductSpace NNReal ENNReal

namespace PositiveQMetric

variable {d : ℕ}

/-- The fine kernel `g_n − g_K`. -/
def fineKernelMap (Kn : NoiseKernel d) (n K : ℕ) : C(Space d, WhiteNoiseIndex d) :=
  sharpKernelMap Kn n - sharpKernelMap Kn K

/-- Almost surely the realized field of the difference kernel is the difference of the realized
sharp fields. -/
theorem coordField_sub_ae {w : ℕ → WhiteNoiseIndex d} (hw : Orthonormal ℝ w)
    (hws : HasCoordExpansion w) (Kn : NoiseKernel d) (n K : ℕ) :
    ∀ᵐ y ∂stdP, coordField w (fineKernelMap Kn n K) y =
      coordField w (sharpKernelMap Kn n) y - coordField w (sharpKernelMap Kn K) y := by
  have hW := isWhiteNoise_coordLim hw hws
  have hsv : ∀ k : ℕ, ∀ z, (fun y => coordField w (sharpKernelMap Kn k) y z) =ᵐ[stdP]
      coordLim w (sharpKernelMap Kn k z) := by
    intro k z
    rw [sharpKernelMap_apply, bandVector_eq_bandVec]
    exact (isSharpVersion_coordField hw hws Kn k).ae_eq z
  have hF : ∀ z, (fun y => (coordField w (sharpKernelMap Kn n) y -
      coordField w (sharpKernelMap Kn K) y) z) =ᵐ[stdP] coordLim w (fineKernelMap Kn n K z) := by
    intro z
    have hsub := hW.sub_ae (sharpKernelMap Kn n z) (sharpKernelMap Kn K z)
    filter_upwards [hsv n z, hsv K z, hsub] with y h1 h2 h3
    rw [ContinuousMap.sub_apply, h1, h2]
    exact h3.symm
  filter_upwards [ae_coordField_eq hW hws (fineKernelMap Kn n K)
    (fun y => coordField w (sharpKernelMap Kn n) y - coordField w (sharpKernelMap Kn K) y) hF]
    with y hy
  have hc := coordLim_coords hw y
  rw [hc] at hy
  exact hy.2

/-- The fine kernel field does not see the coarse coordinates. -/
theorem fineKernelField_indep {K n : ℕ} (hKn : K ≤ n) {bc bf : ℕ → WhiteNoiseIndex d}
    (hs : SplitBasisSpec (cutoffScale K) bc bf) (Kn : NoiseKernel d) (h h' f : Coord) :
    coordField (splitBasis bc bf) (fineKernelMap Kn n K) (splitEquiv.symm (h, f)) =
      coordField (splitBasis bc bf) (fineKernelMap Kn n K) (splitEquiv.symm (h', f)) := by
  unfold coordField
  congr 1
  funext t
  apply coordLim_congr
  intro i
  rw [splitEquiv_symm_apply, splitEquiv_symm_apply]
  have hc : (splitIndex i).1 = 0 →
      coordCoeff (splitBasis bc bf) (fineKernelMap Kn n K t) i = 0 := by
    intro h0
    have hb : splitBasis bc bf i = bc (splitIndex i).2 := by
      simp [splitBasis, h0]
    rw [coordCoeff, hb]
    exact Submodule.inner_left_of_mem_orthogonal (hs.mem_c _)
      (sharpKernelMap_sub_mem_orthogonal Kn hKn _)
  rcases hs' : splitIndex i with ⟨b, l⟩
  rw [hs'] at hc
  fin_cases b
  · rw [hc rfl, mul_zero, mul_zero]
  · rfl

/-- The fine field of the cell split as a function of the fine coordinates. -/
def cellFineOnly (Kn : NoiseKernel d) (K Mb n : ℕ) (f : Coord) : C(Space d, ℝ) :=
  coordField (cellSplitBasis d K Mb) (fineKernelMap Kn n K) (splitEquiv.symm (0, f))

/-- The rescaled fine field around `x₀`, as a function of the fine coordinates. -/
def cellFineOnlyMap (Kn : NoiseKernel d) (K Mb n : ℕ) (x₀ : Space d) (f : Coord) :
    C(Space d, ℝ) :=
  ⟨fun y => cellFineOnly Kn K Mb n f (x₀ + (2 : ℝ) ^ (-(K : ℝ)) • y),
    (cellFineOnly Kn K Mb n f).continuous.comp (continuous_const.add (continuous_const_smul _))⟩

theorem measurable_cellFineOnly_eval (Kn : NoiseKernel d) (K Mb n : ℕ) (z : Space d) :
    Measurable (fun f => cellFineOnly Kn K Mb n f z) :=
  (ContinuousMap.measurable_eval z).comp ((measurable_coordField _ _).comp
    (splitEquiv.symm.measurable.comp (measurable_const.prodMk measurable_id)))

/-- **Lemma 5.2 at cell scale, on the fine blocks.** -/
theorem cell_fine_inverse_crossing_moment [NeZero d] (Kn : NoiseKernel d) {R_K : ℝ}
    (hK : ∀ v, R_K ≤ ‖v‖ → Kn.1 v = 0) {xi : ℝ} (hxi : 0 < xi) {R : ℕ} (hR : 0 < R)
    {p₀ : ℝ} (hp₀ : 0 < p₀) (hp₁ : p₀ < 1) {theta : ℝ≥0∞} (htheta : theta ≤ 1)
    (hcount : (3 : ℝ≥0∞) ^ d * theta ≤ 2⁻¹)
    (hsmall : ENNReal.ofReal p₀ ≤ theta ^ ((⌈2 * (2 * (R : ℝ) + R_K)⌉₊ + 1) ^ d))
    {M : ℕ} (hM : 1 ≤ M) (z : Space d) {ρi ρo : ℝ} (hρi : 0 ≤ ρi) (hρ : ρi < ρo)
    (hA : HigherDimLFPP.DGZ.cbox z ρo ⊆ HigherDimLFPP.DGZ.obox (0 : Space d) M) (chiA eta : ℝ)
    {s : ℝ} (hs : 0 < s) :
    ∃ Mmom : ℝ, 0 < Mmom ∧ ∀ (Mb : ℕ) {n K : ℕ} (_ : K ≤ n) (x₀ : Space d),
      Integrable (fun ω : CopySpace (fun _ : CellIdx d K Mb => Coord) =>
        (crossingEnvelope (refQuantile Kn xi p₀ R) (chiA - eta) (n - K) /
          acrossDist xi (cellFineOnlyMap Kn K Mb n x₀
            (blockMerge (cellEnum d K Mb) (copyFst ω))) z ρo ρi) ^ s)
        (copyLaw (fun _ : CellIdx d K Mb => stdP)) ∧
      (∫ ω, (crossingEnvelope (refQuantile Kn xi p₀ R) (chiA - eta) (n - K) /
          acrossDist xi (cellFineOnlyMap Kn K Mb n x₀
            (blockMerge (cellEnum d K Mb) (copyFst ω))) z ρo ρi) ^ s
        ∂(copyLaw (fun _ : CellIdx d K Mb => stdP))) ≤ Mmom := by
  obtain ⟨Mmom, hMpos, hmom⟩ := cell_inverse_crossing_moment Kn hK hxi hR hp₀ hp₁ htheta hcount
    hsmall hM z hρi hρ hA chiA eta hs
  refine ⟨Mmom, hMpos, fun Mb {n K} hKn x₀ => ?_⟩
  have hs' := cellSplit_spec d K Mb
  obtain ⟨hint, hbd⟩ := hmom hs'.orth hs'.complete hKn x₀
  set c : ℝ := crossingEnvelope (refQuantile Kn xi p₀ R) (chiA - eta) (n - K) with hc
  set Gf : C(Space d, ℝ) → ℝ := fun φ => (c / acrossDist xi φ z ρo ρi) ^ s with hGf
  have hGm : Measurable Gf := by
    have hm : Measurable (fun φ : C(Space d, ℝ) => acrossDist xi φ z ρo ρi) :=
      measurable_acrossDist (fun φ => φ.continuous) (fun y => ContinuousMap.measurable_eval y)
        xi z _ _
    exact (measurable_const.div hm).pow_const s
  -- the product-space variable equals the fine-only variable a.e.
  have hae : ∀ᵐ p ∂(stdP.prod stdP),
      cellFineMap (cellSplitBasis d K Mb) Kn n K x₀ p = cellFineOnlyMap Kn K Mb n x₀ p.2 := by
    have hmp := MeasurePreserving.symm splitEquiv measurePreserving_splitEquiv
    have h1 := coordField_sub_ae hs'.orth hs'.complete Kn n K
    have h2 : ∀ᵐ p ∂(stdP.prod stdP),
        coordField (cellSplitBasis d K Mb) (fineKernelMap Kn n K) (splitEquiv.symm p) =
          coordField (cellSplitBasis d K Mb) (sharpKernelMap Kn n) (splitEquiv.symm p) -
            coordField (cellSplitBasis d K Mb) (sharpKernelMap Kn K) (splitEquiv.symm p) :=
      ae_of_ae_map hmp.measurable.aemeasurable (by rw [hmp.map_eq]; exact h1)
    filter_upwards [h2] with p hp
    ext y
    change splitFineField (cellSplitBasis d K Mb) Kn n K (x₀ + (2 : ℝ) ^ (-(K : ℝ)) • y) p =
      cellFineOnly Kn K Mb n p.2 (x₀ + (2 : ℝ) ^ (-(K : ℝ)) • y)
    have hind := fineKernelField_indep hKn hs' Kn p.1 0 p.2
    unfold splitFineField cellFineOnly
    rw [← ContinuousMap.sub_apply, ← hp]
    exact congrArg (fun F : C(Space d, ℝ) => F (x₀ + (2 : ℝ) ^ (-(K : ℝ)) • y)) hind
  -- transfer to the fine coordinates
  have hcongr : (fun p : Coord × Coord =>
      (c / acrossDist xi (cellFineMap (cellSplitBasis d K Mb) Kn n K x₀ p) z ρo ρi) ^ s) =ᵐ[stdP.prod stdP]
      fun p => Gf (cellFineOnlyMap Kn K Mb n x₀ p.2) := by
    filter_upwards [hae] with p hp
    rw [hp]
  have hF1 : Integrable (fun p : Coord × Coord => Gf (cellFineOnlyMap Kn K Mb n x₀ p.2))
      (stdP.prod stdP) := hint.congr hcongr
  have hF2 : (∫ p, Gf (cellFineOnlyMap Kn K Mb n x₀ p.2) ∂(stdP.prod stdP)) ≤ Mmom := by
    rw [← integral_congr_ae hcongr]
    exact hbd
  have hsnd := measurePreserving_snd (μ := stdP) (ν := stdP)
  have hmeasF : Measurable (fun f : Coord => Gf (cellFineOnlyMap Kn K Mb n x₀ f)) := by
    have hcont : Measurable (fun f : Coord => cellFineOnlyMap Kn K Mb n x₀ f) :=
      HigherDimLFPP.measurable_contField
        (H := fun y f => cellFineOnly Kn K Mb n f (x₀ + (2 : ℝ) ^ (-(K : ℝ)) • y))
        (fun f => (cellFineOnlyMap Kn K Mb n x₀ f).continuous)
        (fun y => measurable_cellFineOnly_eval Kn K Mb n _)
    exact hGm.comp hcont
  have hsndInt : Integrable (fun f => Gf (cellFineOnlyMap Kn K Mb n x₀ f)) stdP :=
    (hsnd.integrable_comp hmeasF.aestronglyMeasurable).1 hF1
  have hsndBd : (∫ f, Gf (cellFineOnlyMap Kn K Mb n x₀ f) ∂stdP) ≤ Mmom := by
    have h := integral_map (μ := stdP.prod stdP) hsnd.measurable.aemeasurable
      (f := fun f => Gf (cellFineOnlyMap Kn K Mb n x₀ f))
      (by rw [hsnd.map_eq]; exact hmeasF.aestronglyMeasurable)
    rw [hsnd.map_eq] at h
    rw [h]
    exact hF2
  have hq : MeasurePreserving (fun ω : CopySpace (fun _ : CellIdx d K Mb => Coord) =>
      blockMerge (cellEnum d K Mb) (copyFst ω)) (copyLaw (fun _ : CellIdx d K Mb => stdP)) stdP :=
    (measurePreserving_blockMerge (cellEnum d K Mb)).comp
      (copySpace_fst_measurePreserving (fun _ : CellIdx d K Mb => stdP))
  refine ⟨(hq.integrable_comp hmeasF.aestronglyMeasurable).2 hsndInt, ?_⟩
  have h := integral_map (μ := copyLaw (fun _ : CellIdx d K Mb => stdP)) hq.measurable.aemeasurable
    (f := fun f => Gf (cellFineOnlyMap Kn K Mb n x₀ f))
    (by rw [hq.map_eq]; exact hmeasF.aestronglyMeasurable)
  rw [hq.map_eq] at h
  refine le_of_eq_of_le ?_ hsndBd
  exact h.symm

end PositiveQMetric

#print axioms PositiveQMetric.coordField_sub_ae
#print axioms PositiveQMetric.fineKernelField_indep
#print axioms PositiveQMetric.cell_fine_inverse_crossing_moment
