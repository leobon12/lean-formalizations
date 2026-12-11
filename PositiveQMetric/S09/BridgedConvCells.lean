import PositiveQMetric.S09.BridgedConvBernstein

/-!
# The cell blocks for the convolution objective: regularization, `L²`, sections (bridged)

The convolution analogue of round 5's `BridgedCellReg`/`BridgedCellMemLp`. All realized fields, sharp
(`inl j`) and convolution (`inr n`), are controlled at once through `allKernels`:
* `convBoxSup`, `integrable_convBoxSup` (E-21 for both kinds of field), `convFineGood` (measurable, of full
  measure);
* the regularized realization `convRcR` (equal to `convRc` off a null set of fine coordinates), with
  covariance `convRcR_covariant`, factorization `convRf_eq_convRcR` and mean
  `integral_logRatio_convRcR`;
* `conv_YsR_measurable`, `conv_YsR_memLp` (`L²` on the copy space), `conv_YsR_sections` (every coarse
  section integrable).
-/

noncomputable section

open MeasureTheory ProbabilityTheory
open GaussianLQG GaussianLQG.GaussLp
open PositiveQMetric.Bridges
open HigherDimLFPP (Osc.box)
open scoped NNReal Classical

namespace PositiveQMetric

variable {d : ℕ} [NeZero d]

/-- Box suprema of every realized field of the cell split (sharp `inl j`, convolution `inr n`). -/
def convBoxSup (Kn : NoiseKernel d) (ρ : Mollifier d) (K Mb : ℕ) (c : ℕ ⊕ ℕ) (R : ℕ)
    (p : Coord × Coord) : ℝ :=
  ⨆ z : Osc.box (0 : Space d) (R : ℝ),
    |coordField (cellSplitBasis d K Mb) (allKernels Kn (convKernelMap Kn ρ) c) (splitEquiv.symm p) z|

theorem measurable_convBoxSup (Kn : NoiseKernel d) (ρ : Mollifier d) (K Mb : ℕ) (c : ℕ ⊕ ℕ)
    (R : ℕ) : Measurable (convBoxSup Kn ρ K Mb c R) :=
  measurable_iSup_abs_of_continuous
    (H := fun z p => coordField (cellSplitBasis d K Mb) (allKernels Kn (convKernelMap Kn ρ) c)
      (splitEquiv.symm p) z)
    (fun z => (ContinuousMap.measurable_eval z).comp
      ((measurable_coordField _ _).comp splitEquiv.symm.measurable))
    (fun _ => (coordField _ _ _).continuous) _

theorem convBoxSup_nonneg (Kn : NoiseKernel d) (ρ : Mollifier d) (K Mb : ℕ) (c : ℕ ⊕ ℕ) (R : ℕ)
    (p : Coord × Coord) : 0 ≤ convBoxSup Kn ρ K Mb c R p :=
  Real.iSup_nonneg fun _ => abs_nonneg _

/-- Box suprema of the realized convolution field in a complete basis are in `L¹` and `L²`. -/
theorem conv_box_sup_integrable {w : ℕ → WhiteNoiseIndex d} (hw : Orthonormal ℝ w)
    (hws : HasCoordExpansion w) (Kn : NoiseKernel d) (ρ : Mollifier d) (n : ℕ) {R : ℝ} :
    Integrable (fun y => ⨆ z : Osc.box (0 : Space d) R,
        |coordField w (convKernelMap Kn ρ n) y z|) stdP ∧
      MemLp (fun y => ⨆ z : Osc.box (0 : Space d) R,
        |coordField w (convKernelMap Kn ρ n) y z|) 2 stdP := by
  obtain ⟨C, _, hmom⟩ := coordField_conv_exp_sup hw hws Kn ρ
    (HigherDimLFPP.Osc.isCompact_box (0 : Space d) R).isBounded one_pos
  have hint := (hmom n).1
  simp only [one_mul] at hint
  have hm : Measurable (fun y => ⨆ z : Osc.box (0 : Space d) R,
      |coordField w (convKernelMap Kn ρ n) y z|) :=
    measurable_iSup_abs_of_continuous (H := fun z y => coordField w (convKernelMap Kn ρ n) y z)
      (fun z => (ContinuousMap.measurable_eval z).comp (measurable_coordField _ _))
      (fun _ => (coordField _ _ _).continuous) _
  have h0 : ∀ y, 0 ≤ ⨆ z : Osc.box (0 : Space d) R, |coordField w (convKernelMap Kn ρ n) y z| :=
    fun y => Real.iSup_nonneg fun _ => abs_nonneg _
  refine ⟨hint.mono' hm.aestronglyMeasurable (ae_of_all _ fun y => ?_),
    memLp_two_of_exp_integrable hm h0 hint⟩
  rw [Real.norm_eq_abs, abs_of_nonneg (h0 y)]
  have := Real.add_one_le_exp (⨆ z : Osc.box (0 : Space d) R,
    |coordField w (convKernelMap Kn ρ n) y z|)
  linarith

theorem integrable_convBoxSup (Kn : NoiseKernel d) (ρ : Mollifier d) (K Mb : ℕ) (c : ℕ ⊕ ℕ)
    (R : ℕ) : Integrable (convBoxSup Kn ρ K Mb c R) (stdP.prod stdP) := by
  have hs := cellSplit_spec d K Mb
  rcases c with j | n
  · exact integrable_sharp_box_sup Kn.2 (isWhiteNoise_splitNoise hs.orth hs.complete)
      (Real.rpow_pos_of_pos two_pos _)
      (Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by simp))
      (splitField_isBandVersion hs.orth hs.complete Kn j) 0 (Nat.cast_nonneg R)
  · have hmp := MeasurePreserving.symm splitEquiv measurePreserving_splitEquiv
    have hi := (conv_box_sup_integrable hs.orth hs.complete Kn ρ n (R := (R : ℝ))).1
    have hm : Measurable (fun y => ⨆ z : Osc.box (0 : Space d) (R : ℝ),
        |coordField (cellSplitBasis d K Mb) (convKernelMap Kn ρ n) y z|) :=
      measurable_iSup_abs_of_continuous
        (H := fun z y => coordField (cellSplitBasis d K Mb) (convKernelMap Kn ρ n) y z)
        (fun z => (ContinuousMap.measurable_eval z).comp (measurable_coordField _ _))
        (fun _ => (coordField _ _ _).continuous) _
    exact (hmp.integrable_comp hm.aestronglyMeasurable).2 hi

/-- The fine coordinates whose coarse sections of all box suprema are integrable. -/
def convFineGood (Kn : NoiseKernel d) (ρ : Mollifier d) (K Mb : ℕ) : Set Coord :=
  {f | ∀ (c : ℕ ⊕ ℕ) (R : ℕ), Integrable (fun h => convBoxSup Kn ρ K Mb c R (h, f)) stdP}

theorem measurableSet_convFineGood (Kn : NoiseKernel d) (ρ : Mollifier d) (K Mb : ℕ) :
    MeasurableSet (convFineGood Kn ρ K Mb) := by
  have heq : convFineGood Kn ρ K Mb = ⋂ c : ℕ ⊕ ℕ, ⋂ R : ℕ,
      {f | ∫⁻ h, ENNReal.ofReal (convBoxSup Kn ρ K Mb c R (h, f)) ∂stdP < ⊤} := by
    ext f
    simp only [convFineGood, Set.mem_setOf_eq, Set.mem_iInter]
    refine forall_congr' fun c => forall_congr' fun R => ?_
    have hm : Measurable (fun h => convBoxSup Kn ρ K Mb c R (h, f)) :=
      (measurable_convBoxSup Kn ρ K Mb c R).comp (measurable_id.prodMk measurable_const)
    have hnn : 0 ≤ᵐ[stdP] (fun h => convBoxSup Kn ρ K Mb c R (h, f)) :=
      ae_of_all _ fun h => convBoxSup_nonneg Kn ρ K Mb c R (h, f)
    exact ⟨fun h => (hasFiniteIntegral_iff_ofReal hnn).1 h.2,
      fun h => ⟨hm.aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal hnn).2 h⟩⟩
  rw [heq]
  refine MeasurableSet.iInter fun c => MeasurableSet.iInter fun R => ?_
  exact measurableSet_lt (Measurable.lintegral_prod_left'
    (ENNReal.measurable_ofReal.comp (measurable_convBoxSup Kn ρ K Mb c R))) measurable_const

theorem ae_convFineGood (Kn : NoiseKernel d) (ρ : Mollifier d) (K Mb : ℕ) :
    ∀ᵐ f ∂stdP, f ∈ convFineGood Kn ρ K Mb := by
  have h : ∀ (c : ℕ ⊕ ℕ) (R : ℕ), ∀ᵐ f ∂stdP,
      Integrable (fun h => convBoxSup Kn ρ K Mb c R (h, f)) stdP :=
    fun c R => (integrable_convBoxSup Kn ρ K Mb c R).prod_left_ae
  filter_upwards [ae_all_iff.2 fun c => ae_all_iff.2 (h c)] with f hf
  exact hf

theorem ae_prod_convFineGood (Kn : NoiseKernel d) (ρ : Mollifier d) (K Mb : ℕ) :
    ∀ᵐ p ∂(stdP.prod stdP), p.2 ∈ convFineGood Kn ρ K Mb := by
  have hsnd := measurePreserving_snd (μ := stdP) (ν := stdP)
  exact ae_of_ae_map hsnd.measurable.aemeasurable
    (by rw [hsnd.map_eq]; exact ae_convFineGood Kn ρ K Mb)

/-- **The regularized realization of the convolution objective.** -/
def convRcR (Kn : NoiseKernel d) (ρ : Mollifier d) (Mb n K : ℕ) (p : Coord × Coord) :
    (ℕ → C(Space d, ℝ)) × C(Space d, ℝ) :=
  if p.2 ∈ convFineGood Kn ρ K Mb then convRc Kn ρ Mb n K p else ((fun _ => 0), 0)

theorem convRcR_of_mem {Kn : NoiseKernel d} {ρ : Mollifier d} {Mb n K : ℕ} (p : Coord × Coord)
    (hp : p.2 ∈ convFineGood Kn ρ K Mb) : convRcR Kn ρ Mb n K p = convRc Kn ρ Mb n K p :=
  if_pos hp

theorem measurable_convRcR (Kn : NoiseKernel d) (ρ : Mollifier d) (Mb n K : ℕ) :
    Measurable (convRcR Kn ρ Mb n K) :=
  Measurable.ite ((measurableSet_convFineGood Kn ρ K Mb).preimage measurable_snd)
    (measurable_splitRcT _ _ Kn _) measurable_const

theorem convRcR_covariant (Kn : NoiseKernel d) (ρ : Mollifier d) {Mb n K : ℕ} :
    ∀ᵐ f ∂stdP, S06CoordinateCovariant Kn (coarseConvKernel Kn ρ n K)
      (coarseBasis d (cutoffScale K)) (fun a => convRcR Kn ρ Mb n K (a, f)) := by
  filter_upwards [splitRcT_covariant (cellSplit_spec d K Mb) Kn (termCanonical_conv Kn ρ) n
    (coarseConvKernel Kn ρ n K) (fun z u hu => inner_coarseConvKernel Kn ρ n K z hu),
    ae_convFineGood Kn ρ K Mb] with f hcov hf
  have : (fun a => convRcR Kn ρ Mb n K (a, f)) = fun a => convRc Kn ρ Mb n K (a, f) :=
    funext fun a => convRcR_of_mem (a, f) hf
  rw [this]
  exact hcov

theorem convRf_eq_convRcR (Kn : NoiseKernel d) (ρ : Mollifier d) (Mb n K : ℕ) :
    convRf Kn ρ n =ᵐ[stdP] fun y => convRcR Kn ρ Mb n K
      (splitMapG (coarseBasis d (cutoffScale K)) (cellFineBasis d K Mb) y) := by
  have hmp := measurePreserving_splitMapG (cellSplit_spec d K Mb)
  have hgood : ∀ᵐ y ∂stdP,
      (splitMapG (coarseBasis d (cutoffScale K)) (cellFineBasis d K Mb) y).2 ∈
        convFineGood Kn ρ K Mb :=
    ae_of_ae_map hmp.measurable.aemeasurable
      (by rw [hmp.map_eq]; exact ae_prod_convFineGood Kn ρ K Mb)
  filter_upwards [coordRfT_eq_splitRcT (cellSplit_spec d K Mb) Kn (termCanonical_conv Kn ρ) n,
    hgood] with y hy hg
  rw [convRf, hy]
  exact (convRcR_of_mem _ hg).symm

theorem integral_logRatio_convRcR (Kn : NoiseKernel d) (ρ : Mollifier d) (Mb n K : ℕ)
    (T : NetworkGeometry d) (ξ α : ℝ) (m : ℕ) (Cs : Scale) (lam : NetworkPenaltyParameter) :
    ∫ p, s06_logRatioF T ξ α m n Cs lam (convRcR Kn ρ Mb n K p) ∂(stdP.prod stdP) =
      ∫ y, s06_logRatioF T ξ α m n Cs lam (convRf Kn ρ n y) ∂stdP := by
  have hmp := measurePreserving_splitMapG (cellSplit_spec d K Mb)
  have hm := measurable_s06_logRatioF_comp T ξ α m n Cs lam (measurable_convRcR Kn ρ Mb n K)
  rw [← hmp.map_eq, integral_map hmp.measurable.aemeasurable hm.aestronglyMeasurable]
  refine integral_congr_ae ?_
  filter_upwards [convRf_eq_convRcR Kn ρ Mb n K] with y hy
  rw [hy]

theorem conv_YsR_measurable (Kn : NoiseKernel d) (ρ : Mollifier d) (Mb n K : ℕ)
    (T : NetworkGeometry d) (ξ α : ℝ) (m : ℕ) (Cs : Scale) (lam : NetworkPenaltyParameter) :
    Measurable (fun p : Coord × (CellIdx d K Mb → Coord) => s06_logRatioF T ξ α m n Cs lam
      (convRcR Kn ρ Mb n K (p.1, blockMerge (cellEnum d K Mb) p.2))) :=
  measurable_s06_logRatioF_comp T ξ α m n Cs lam ((measurable_convRcR Kn ρ Mb n K).comp
    (measurable_fst.prodMk ((measurable_blockMerge _).comp measurable_snd)))

/-- `log(F/Cₙ)` of the convolution objective realized in a complete basis is in `L²`. -/
theorem memLp_logRatio_coordRfT {w : ℕ → WhiteNoiseIndex d} (hw : Orthonormal ℝ w)
    (hws : HasCoordExpansion w) (Kn : NoiseKernel d) (ρ : Mollifier d) (T : NetworkGeometry d)
    (ξ α : ℝ) (m n : ℕ) (Cs : Scale) (lam : NetworkPenaltyParameter) :
    MemLp (fun y => s06_logRatioF T ξ α m n Cs lam (coordRfT w Kn (convKernelMap Kn ρ n) y)) 2
      stdP := by
  obtain ⟨R₀, c₀, hR₀, hc₀, hb⟩ := abs_s06_logRatioF_le_boxX T ξ α m n Cs lam
  have hW := isWhiteNoise_coordLim hw hws
  set S : ℕ → Coord → ℝ := fun j y => ⨆ z : Osc.box (0 : Space d) R₀,
    |coordField w (sharpKernelMap Kn j) y z| with hSdef
  have hS0 : ∀ j y, 0 ≤ S j y := fun j y => Real.iSup_nonneg fun _ => abs_nonneg _
  have hS2 : ∀ j, MemLp (S j) 2 stdP := fun j =>
    memLp_two_sharp_box_sup Kn.2 hW (Real.rpow_pos_of_pos two_pos _)
      (Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by simp))
      (isBandVersion_of_isSharpVersion (isSharpVersion_coordField hw hws Kn j)) 0 hR₀
  set SX : Coord → ℝ := fun y => ⨆ z : Osc.box (0 : Space d) R₀,
    |coordField w (convKernelMap Kn ρ n) y z| with hSXdef
  have hSX0 : ∀ y, 0 ≤ SX y := fun y => Real.iSup_nonneg fun _ => abs_nonneg _
  have hSX2 : MemLp SX 2 stdP := (conv_box_sup_integrable hw hws Kn ρ n (R := R₀)).2
  set V : Coord → ℝ := fun y => |ξ| * SX y +
    (2 * ∑ j ∈ Finset.range (m + n + 1), S j y + |α| * n * Real.log 2) with hVdef
  have hsum : MemLp (fun y => ∑ j ∈ Finset.range (m + n + 1), S j y) 2 stdP :=
    memLp_finsetSum _ fun j _ => hS2 j
  have h2 : MemLp (fun y => 2 * ∑ j ∈ Finset.range (m + n + 1), S j y +
      |α| * n * Real.log 2) 2 stdP := (hsum.const_mul 2).add (memLp_const _)
  have hV2 : MemLp V 2 stdP := (hSX2.const_mul _).add h2
  have hB2 : MemLp (fun y => c₀ + lam.val * V y) 2 stdP := (memLp_const c₀).add (hV2.const_mul _)
  have hl2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hmeas : Measurable (fun y => s06_logRatioF T ξ α m n Cs lam
      (coordRfT w Kn (convKernelMap Kn ρ n) y)) :=
    measurable_s06_logRatioF_comp T ξ α m n Cs lam (measurable_coordRfT _ Kn _)
  refine hB2.of_le hmeas.aestronglyMeasurable (ae_of_all _ fun y => ?_)
  have hV0 : 0 ≤ V y :=
    add_nonneg (mul_nonneg (abs_nonneg _) (hSX0 y))
      (add_nonneg (mul_nonneg (by norm_num) (Finset.sum_nonneg fun j _ => hS0 j y))
        (mul_nonneg (mul_nonneg (abs_nonneg _) (Nat.cast_nonneg _)) hl2))
  have hlam : 0 ≤ lam.val := le_trans zero_le_one lam.property
  have hBnn : 0 ≤ c₀ + lam.val * V y := add_nonneg hc₀ (mul_nonneg hlam hV0)
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hBnn]
  exact hb (fun k y => coordField w (sharpKernelMap Kn k) y)
    (fun y => coordField w (convKernelMap Kn ρ n) y) y

theorem conv_YsR_memLp (Kn : NoiseKernel d) (ρ : Mollifier d) (Mb n K : ℕ)
    (T : NetworkGeometry d) (ξ α : ℝ) (m : ℕ) (Cs : Scale) (lam : NetworkPenaltyParameter) :
    MemLp (fun p : Coord × CopySpace (fun _ : CellIdx d K Mb => Coord) =>
      s06_logRatioF T ξ α m n Cs lam
        (convRcR Kn ρ Mb n K (p.1, blockMerge (cellEnum d K Mb) (fun i => copyZ i p.2)))) 2
      (stdP.prod (copyLaw (fun _ : CellIdx d K Mb => stdP))) := by
  have hs := cellSplit_spec d K Mb
  have hF := memLp_logRatio_coordRfT hs.orth hs.complete Kn ρ T ξ α m n Cs lam
  have hΦ : MeasurePreserving
      (fun p : Coord × CopySpace (fun _ : CellIdx d K Mb => Coord) =>
        splitEquiv.symm (p.1, blockMerge (cellEnum d K Mb) (copyFst p.2)))
      (stdP.prod (copyLaw (fun _ : CellIdx d K Mb => stdP))) stdP :=
    (MeasurePreserving.symm splitEquiv measurePreserving_splitEquiv).comp
      ((MeasurePreserving.id stdP).prod ((measurePreserving_blockMerge (cellEnum d K Mb)).comp
        (copySpace_fst_measurePreserving (fun _ : CellIdx d K Mb => stdP))))
  have hq : MeasurePreserving (fun ω : CopySpace (fun _ : CellIdx d K Mb => Coord) =>
      blockMerge (cellEnum d K Mb) (copyFst ω)) (copyLaw (fun _ : CellIdx d K Mb => stdP)) stdP :=
    (measurePreserving_blockMerge (cellEnum d K Mb)).comp
      (copySpace_fst_measurePreserving (fun _ : CellIdx d K Mb => stdP))
  have hsnd := measurePreserving_snd (μ := stdP) (ν := copyLaw (fun _ : CellIdx d K Mb => stdP))
  have hgood : ∀ᵐ p ∂(stdP.prod (copyLaw (fun _ : CellIdx d K Mb => stdP))),
      blockMerge (cellEnum d K Mb) (copyFst p.2) ∈ convFineGood Kn ρ K Mb := by
    have h1 : ∀ᵐ ω ∂(copyLaw (fun _ : CellIdx d K Mb => stdP)),
        blockMerge (cellEnum d K Mb) (copyFst ω) ∈ convFineGood Kn ρ K Mb :=
      ae_of_ae_map hq.measurable.aemeasurable (by rw [hq.map_eq]; exact ae_convFineGood Kn ρ K Mb)
    exact ae_of_ae_map hsnd.measurable.aemeasurable (by rw [hsnd.map_eq]; exact h1)
  refine (hF.comp_measurePreserving hΦ).ae_eq ?_
  filter_upwards [hgood] with p hp
  rw [Function.comp_apply, convRcR_of_mem (p.1, blockMerge (cellEnum d K Mb) (copyFst p.2)) hp]
  rfl

/-- **Every coarse section of the regularized convolution block functional is integrable.** -/
theorem conv_YsR_sections (Kn : NoiseKernel d) (ρ : Mollifier d) (Mb n K : ℕ)
    (T : NetworkGeometry d) (ξ α : ℝ) (m : ℕ) (Cs : Scale) (lam : NetworkPenaltyParameter)
    (x : CellIdx d K Mb → Coord) :
    Integrable (fun h => s06_logRatioF T ξ α m n Cs lam
      (convRcR Kn ρ Mb n K (h, blockMerge (cellEnum d K Mb) x))) stdP := by
  set f := blockMerge (cellEnum d K Mb) x with hfdef
  by_cases hx : f ∈ convFineGood Kn ρ K Mb
  · obtain ⟨R₀, c₀, hR₀, hc₀, hb⟩ := abs_s06_logRatioF_le_boxX T ξ α m n Cs lam
    set R' : ℕ := ⌈R₀⌉₊ with hR'
    let Hh : ℕ → Coord → C(Space d, ℝ) := fun k h =>
      coordField (cellSplitBasis d K Mb) (sharpKernelMap Kn k) (splitEquiv.symm (h, f))
    let Xh : Coord → C(Space d, ℝ) := fun h =>
      coordField (cellSplitBasis d K Mb) (convKernelMap Kn ρ n) (splitEquiv.symm (h, f))
    have hne : Nonempty (Osc.box (0 : Space d) R₀) := ⟨⟨0, fun i => by simp [hR₀]⟩⟩
    have hmono : ∀ (c : ℕ ⊕ ℕ) h, (⨆ z : Osc.box (0 : Space d) R₀,
        |coordField (cellSplitBasis d K Mb) (allKernels Kn (convKernelMap Kn ρ) c)
          (splitEquiv.symm (h, f)) z|) ≤ convBoxSup Kn ρ K Mb c R' (h, f) := by
      intro c h
      refine ciSup_le fun z => ?_
      have hz : (z : Space d) ∈ Osc.box (0 : Space d) (R' : ℝ) :=
        fun i => (z.2 i).trans (Nat.le_ceil R₀)
      exact abs_le_iSup_box (f := coordField (cellSplitBasis d K Mb)
        (allKernels Kn (convKernelMap Kn ρ) c) (splitEquiv.symm (h, f))) hz
    have hI : ∀ c, Integrable (fun h => convBoxSup Kn ρ K Mb c R' (h, f)) stdP := fun c => hx c R'
    have hlam : 0 ≤ lam.val := le_trans zero_le_one lam.property
    have hB : Integrable (fun h => c₀ + lam.val * (|ξ| * convBoxSup Kn ρ K Mb (Sum.inr n) R' (h, f) +
        (2 * ∑ j ∈ Finset.range (m + n + 1), convBoxSup Kn ρ K Mb (Sum.inl j) R' (h, f) +
          |α| * n * Real.log 2))) stdP := by
      have hs : Integrable (fun h => ∑ j ∈ Finset.range (m + n + 1),
          convBoxSup Kn ρ K Mb (Sum.inl j) R' (h, f)) stdP :=
        integrable_finsetSum _ fun j _ => hI (Sum.inl j)
      have h2 : Integrable (fun h => 2 * ∑ j ∈ Finset.range (m + n + 1),
          convBoxSup Kn ρ K Mb (Sum.inl j) R' (h, f) + |α| * n * Real.log 2) stdP :=
        (hs.const_mul 2).add (integrable_const _)
      have h3 : Integrable (fun h => |ξ| * convBoxSup Kn ρ K Mb (Sum.inr n) R' (h, f)) stdP :=
        (hI (Sum.inr n)).const_mul _
      exact (integrable_const c₀).add ((h3.add h2).const_mul lam.val)
    have hmeas : Measurable (fun h => s06_logRatioF T ξ α m n Cs lam
        (convRcR Kn ρ Mb n K (h, f))) :=
      measurable_s06_logRatioF_comp T ξ α m n Cs lam ((measurable_convRcR Kn ρ Mb n K).comp
        (measurable_id.prodMk measurable_const))
    refine hB.mono' hmeas.aestronglyMeasurable (ae_of_all _ fun h => ?_)
    rw [Real.norm_eq_abs, convRcR_of_mem (h, f) hx]
    refine (hb Hh Xh h).trans ?_
    refine add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ hlam)
    refine add_le_add (mul_le_mul_of_nonneg_left (hmono (Sum.inr n) h) (abs_nonneg _))
      (add_le_add ?_ le_rfl)
    exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ => hmono (Sum.inl j) h)
      (by norm_num)
  · have hc : (fun h => s06_logRatioF T ξ α m n Cs lam (convRcR Kn ρ Mb n K (h, f))) =
        fun _ => s06_logRatioF T ξ α m n Cs lam ((fun _ => 0), 0) := by
      funext h
      rw [convRcR, if_neg hx]
    rw [hc]
    exact integrable_const _

end PositiveQMetric

#print axioms PositiveQMetric.integrable_convBoxSup
#print axioms PositiveQMetric.convRf_eq_convRcR
#print axioms PositiveQMetric.conv_YsR_memLp
#print axioms PositiveQMetric.conv_YsR_sections
