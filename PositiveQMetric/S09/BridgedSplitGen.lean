import PositiveQMetric.S09.BridgedCells
import PositiveQMetric.S09.BridgedSplitBlocks

/-!
# The split of SV-09.1 for any adapted basis, and Proposition 9.3 with the cell blocks (bridged)

Round 4 built the split with one fixed fine sequence. This file runs the same construction for any
coarse/fine pair `(bc, bf)` with `SplitBasisSpec` (`splitRcG`, `splitMapG`, and the lemmas
`measurePreserving_splitMapG`, `coordRf_eq_splitRcG`, `splitRcG_covariant`, `coarse_field_indepG`),
and instantiates it with the cell basis of `BridgedCells.lean`, whose fine coordinates are, through
`blockMerge (cellEnum d K M)`, the concatenation of independent standard Gaussian block coordinates.

`network_bernstein_actual_cells`: Proposition 9.3, (9.8), for the actual sharp fields on the paper's
probability space; the remaining hypothesis is `S09BlockAnalytic` for the **concrete** cell blocks
(`ν = fun _ => stdP` on `CellIdx d K M`, `qf = blockMerge (cellEnum d K M)`).
-/

noncomputable section

open MeasureTheory ProbabilityTheory
open GaussianLQG GaussianLQG.GaussLp
open PositiveQMetric.Bridges
open scoped RealInnerProductSpace NNReal

namespace PositiveQMetric

variable {d : ℕ}

/-- The split map for a coarse/fine pair. -/
def splitMapG (bc bf : ℕ → WhiteNoiseIndex d) (y : Coord) : Coord × Coord :=
  splitEquiv (basisChange (splitBasis bc bf) y)

/-- The coarse realization for a coarse/fine pair. -/
def splitRcG (bc bf : ℕ → WhiteNoiseIndex d) (Kn : NoiseKernel d) (n : ℕ) (p : Coord × Coord) :
    (ℕ → C(Space d, ℝ)) × C(Space d, ℝ) :=
  coordRfB (splitBasis bc bf) Kn n (splitEquiv.symm p)

theorem measurable_splitRcG (bc bf : ℕ → WhiteNoiseIndex d) (Kn : NoiseKernel d) (n : ℕ) :
    Measurable (splitRcG bc bf Kn n) :=
  (measurable_coordRfB _ Kn n).comp splitEquiv.symm.measurable

theorem measurePreserving_splitMapG {c : ℝ} {bc bf : ℕ → WhiteNoiseIndex d}
    (hs : SplitBasisSpec c bc bf) :
    MeasurePreserving (splitMapG bc bf) stdP (stdP.prod stdP) :=
  measurePreserving_splitEquiv.comp (measurePreserving_basisChange hs.orth)

theorem coordRf_eq_splitRcG {c : ℝ} {bc bf : ℕ → WhiteNoiseIndex d}
    (hs : SplitBasisSpec c bc bf) (Kn : NoiseKernel d) (n : ℕ) :
    coordRf Kn n =ᵐ[stdP] fun y => splitRcG bc bf Kn n (splitMapG bc bf y) := by
  filter_upwards [coordRf_eq_basisChange hs.orth hs.complete Kn] with y hy
  rw [hy n, splitRcG, splitMapG, MeasurableEquiv.symm_apply_apply]

theorem ae_split_goodG {c : ℝ} {bc bf : ℕ → WhiteNoiseIndex d}
    (hs : SplitBasisSpec c bc bf) (Kn : NoiseKernel d) :
    ∀ᵐ f ∂stdP, MeasurableSet {a : Coord | ∀ k, CoordGood (splitBasis bc bf)
        (sharpKernelMap Kn k) (splitEquiv.symm (a, f))} ∧
      stdP {a : Coord | ∀ k, CoordGood (splitBasis bc bf)
        (sharpKernelMap Kn k) (splitEquiv.symm (a, f))}ᶜ = 0 := by
  obtain ⟨h𝒢, h𝒢c⟩ := coordGood_sharp_full hs.orth hs.complete Kn
  have hg : ∀ᵐ y ∂stdP, y ∈ {y : Coord | ∀ k, CoordGood (splitBasis bc bf)
      (sharpKernelMap Kn k) y} := mem_ae_iff.2 h𝒢c
  have hmp : MeasurePreserving (fun q : Coord × Coord => splitEquiv.symm q.swap)
      (stdP.prod stdP) stdP :=
    (MeasurePreserving.symm splitEquiv measurePreserving_splitEquiv).comp
      Measure.measurePreserving_swap
  have hpair : ∀ᵐ q ∂(stdP.prod stdP), splitEquiv.symm q.swap ∈
      {y : Coord | ∀ k, CoordGood (splitBasis bc bf) (sharpKernelMap Kn k) y} :=
    ae_of_ae_map hmp.measurable.aemeasurable (by rw [hmp.map_eq]; exact hg)
  filter_upwards [Measure.ae_ae_of_ae_prod hpair] with f hf
  exact ⟨h𝒢.preimage (splitEquiv.symm.measurable.comp measurable_prodMk_right), mem_ae_iff.1 hf⟩

/-- **`hRc` for any adapted pair.** -/
theorem splitRcG_covariant {K n : ℕ} {bc bf : ℕ → WhiteNoiseIndex d}
    (hs : SplitBasisSpec (cutoffScale K) bc bf) (Kn : NoiseKernel d) (hKn : K ≤ n) :
    ∀ᵐ f ∂stdP, S06CoordinateCovariant Kn (sharpKernelMap Kn K) bc
      (fun a => splitRcG bc bf Kn n (a, f)) := by
  filter_upwards [ae_split_goodG hs Kn] with f ⟨h𝒢, h𝒢c⟩ j
  filter_upwards [ae_exists_joinN_mem h𝒢 h𝒢c j] with a ⟨x₀, hx₀⟩ x
  have h0 : ∀ k, CoordGood (splitBasis bc bf) (sharpKernelMap Kn k)
      (splitEquiv.symm (joinN j 0 a, f)) := fun k => (split_joinN_good (hx₀ k) 0).1
  have key : ∀ k, coordField (splitBasis bc bf) (sharpKernelMap Kn k)
      (splitEquiv.symm (joinN j x a, f)) = coordField (splitBasis bc bf) (sharpKernelMap Kn k)
        (splitEquiv.symm (joinN j 0 a, f)) +
        kernelPairing (sharpKernelMap Kn k) (s06_coordShift bc j x) := by
    intro k
    have h := (split_joinN_good (h0 k) x).2
    rw [sub_zero] at h
    exact h
  refine Prod.ext ?_ ?_
  · funext k
    change coordField (splitBasis bc bf) (sharpKernelMap Kn k)
      (splitEquiv.symm (joinN j x a, f)) = _
    rw [key k]
    ext z
    rfl
  · change coordField (splitBasis bc bf) (sharpKernelMap Kn n)
      (splitEquiv.symm (joinN j x a, f)) = _
    rw [key n]
    ext z
    change _ + ⟪sharpKernelMap Kn n z, s06_coordShift bc j x⟫ =
      _ + ⟪sharpKernelMap Kn K z, s06_coordShift bc j x⟫
    congr 1
    have hu : s06_coordShift bc j x ∈ coarseSub d (cutoffScale K) :=
      Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (hs.mem_c i)
    have h := Submodule.inner_left_of_mem_orthogonal hu
      (sharpKernelMap_sub_mem_orthogonal Kn hKn z)
    rw [inner_sub_left, sub_eq_zero] at h
    exact h

/-- **Coarse fields read only coarse coordinates, for any adapted pair.** -/
theorem coarse_field_indepG {K : ℕ} {bc bf : ℕ → WhiteNoiseIndex d}
    (hs : SplitBasisSpec (cutoffScale K) bc bf) (Kn : NoiseKernel d) {k : ℕ} (hkK : k ≤ K)
    (a f f' : Coord) :
    coordField (splitBasis bc bf) (sharpKernelMap Kn k) (splitEquiv.symm (a, f)) =
      coordField (splitBasis bc bf) (sharpKernelMap Kn k) (splitEquiv.symm (a, f')) := by
  unfold coordField
  congr 1
  funext t
  apply coordLim_congr
  intro i
  rw [splitEquiv_symm_apply, splitEquiv_symm_apply]
  have hc : (splitIndex i).1 = 1 →
      coordCoeff (splitBasis bc bf) (sharpKernelMap Kn k t) i = 0 := by
    intro h1
    have hb : splitBasis bc bf i = bf (splitIndex i).2 := by
      simp [splitBasis, h1]
    rw [coordCoeff, hb]
    exact Submodule.inner_right_of_mem_orthogonal (sharpKernelMap_mem_coarseSub Kn hkK _)
      (hs.mem_f _)
  rcases hs' : splitIndex i with ⟨b, l⟩
  rw [hs'] at hc
  fin_cases b
  · rfl
  · rw [hc rfl, mul_zero, mul_zero]

theorem integral_logRatio_splitG {c : ℝ} {bc bf : ℕ → WhiteNoiseIndex d}
    (hs : SplitBasisSpec c bc bf) (Kn : NoiseKernel d) (T : NetworkGeometry d) (ξ α : ℝ)
    (m n : ℕ) (Cs : Scale) (lam : NetworkPenaltyParameter) :
    ∫ p, s06_logRatioF T ξ α m n Cs lam (splitRcG bc bf Kn n p) ∂(stdP.prod stdP) =
      ∫ y, s06_logRatioF T ξ α m n Cs lam (coordRf Kn n y) ∂stdP := by
  have hmp := measurePreserving_splitMapG hs
  have hm := measurable_s06_logRatioF_comp T ξ α m n Cs lam (measurable_splitRcG bc bf Kn n)
  rw [← hmp.map_eq, integral_map hmp.measurable.aemeasurable hm.aestronglyMeasurable]
  refine integral_congr_ae ?_
  filter_upwards [coordRf_eq_splitRcG hs Kn n] with y hy
  rw [hy]

/-! ### The cell split -/

/-- The fine sequence of the cell split at depth `K` (ambient box parameter `M`). -/
def cellRc (Kn : NoiseKernel d) (M n K : ℕ) (p : Coord × Coord) :
    (ℕ → C(Space d, ℝ)) × C(Space d, ℝ) :=
  splitRcG (coarseBasis d (cutoffScale K)) (cellFineBasis d K M) Kn n p

theorem cellSplit_spec (d K M : ℕ) :
    SplitBasisSpec (cutoffScale K) (coarseBasis d (cutoffScale K)) (cellFineBasis d K M) :=
  (cellBasis_spec d K M).2.2.2

/-- **Proposition 9.3, (9.8), for the actual sharp fields, with the cell blocks.** The full-field
realization, the coarse × fine split at `2^{-K}` and the spatial block decomposition of the fine
noise (dyadic cells of side `2^{-K}` in the ambient box plus one remainder block, with independent
standard Gaussian block coordinates) are built. Remaining hypothesis: the analytic block data
`S09BlockAnalytic` for these concrete blocks. -/
theorem network_bernstein_actual_cells [NeZero d] (Kn : NoiseKernel d) (Mb : ℕ) {CW cI ξ α : ℝ}
    (hCW : 0 ≤ CW) (hcI : 0 < cI)
    (R : ℕ → ℝ) (hR : ∀ n, 1 ≤ R n) (Cs : ℕ → Scale)
    (InFamily : ℕ → NetworkGeometry d → Prop)
    (hfam : ∀ m T, InFamily m T →
      (∀ i, ∀ x ∈ T.target i, ‖x - T.center i‖ ≤ CW * (2 : ℝ) ^ (-(m : ℝ))) ∧
      (∀ i, cI * (2 : ℝ) ^ (-(m : ℝ)) ≤ T.right i - T.left i))
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {W : WhiteNoiseIndex d → Ω → ℝ} (hW : IsWhiteNoise P W)
    (H : ℕ → Ω → C(Space d, ℝ))
    (hsharp : ∀ k : ℕ, IsSharpVersion P W Kn (k : ℝ≥0) (fun x ω => H k ω x))
    {C H₀ aT k N gc Eexp Θ carm Dδ Bx Cent Aco : ℝ} {qo : ℕ} (C₀ L₀ : ℕ)
    (haT : 0 < aT) (hξ : 0 < ξ) (hH₀ : 0 ≤ H₀) (hqo : 1 ≤ qo) (hN : 0 ≤ N) (hk : 0 ≤ k)
    (hqrate : gc / (qo : ℝ) ≤ gaussianTruncationRate aT ξ / 4)
    (hcarm : 0 < carm) (hΘ : 0 ≤ Θ) (hDδ : 0 < Dδ) (hBx : 0 ≤ Bx) (hAco : 1 ≤ Aco)
    (hEexp : 0 ≤ Eexp)
    (hblocks : ∀ n m T (lam : NetworkPenaltyParameter) (K L : ℕ), InFamily m T →
      m ≤ n → m + C₀ ≤ K → K ≤ n → L₀ ≤ L →
      S09BlockAnalytic (fun _ : CellIdx d K Mb => stdP)
        (fun p => s06_logRatioF T ξ α m n (Cs n) lam
          (cellRc Kn Mb n K (p.1, blockMerge (cellEnum d K Mb) p.2)))
        (R n) (1 + Real.log (R n)) lam.val m K L (Cs n).val C H₀ aT ξ k N gc Eexp Θ carm
        Dδ Bx Cent Aco qo) :
    ∃ C c κ₀ : ℝ, 0 < C ∧ 0 < c ∧ 0 < κ₀ ∧
      ∀ (n m : ℕ) (T : NetworkGeometry d) (lam : NetworkPenaltyParameter),
        InFamily m T → m ≤ n → (m : ℝ) ≤ κ₀ * (1 + Real.log (R n)) →
        ∀ t : ℝ, 0 ≤ t →
          P {ω | t < |Real.log (s06_fieldF T ξ α (fun k => H k ω) (H n ω) m n (Cs n) lam) -
              ∫ ω', Real.log (s06_fieldF T ξ α (fun k => H k ω') (H n ω') m n (Cs n) lam) ∂P|} ≤
            ENNReal.ofReal (C * Real.exp
              (-c * t ^ 2 / (1 + Real.log (R n) + lam.val ^ 2 + t))) := by
  have hqc : ∀ (n K : ℕ) (x : Space d),
      ‖sharpKernelMap Kn K x‖ ^ 2 ≤ (1 : ℝ) * ((K : ℝ) + 1) := by
    intro n K x
    rw [norm_sharpKernelMap_sq, one_mul]
    have hl : Real.log 2 ≤ 1 := by
      have := Real.log_two_lt_d9
      linarith
    have hK : (0 : ℝ) ≤ K := Nat.cast_nonneg K
    nlinarith [Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2)]
  refine network_bernstein_actual_sharp (C := C) (Cent := Cent) Kn hCW hcI le_rfl stdP R hR Cs
    InFamily hfam (fun _ K => coarseBasis d (cutoffScale K))
    (fun _ K => (cellSplit_spec d K Mb).orth_c)
    (fun _ K => sharpKernelMap Kn K) hqc
    (fun n K => cellRc Kn Mb n K) (fun n K => measurable_splitRcG _ _ Kn n)
    (fun n K hKn => splitRcG_covariant (cellSplit_spec d K Mb) Kn hKn)
    (fun _ K => splitMapG (coarseBasis d (cutoffScale K)) (cellFineBasis d K Mb))
    (fun _ K _ => measurePreserving_splitMapG (cellSplit_spec d K Mb))
    (fun n K _ => coordRf_eq_splitRcG (cellSplit_spec d K Mb) Kn n)
    hW H hsharp C₀ L₀ haT hξ hH₀ hqo hN hk hqrate hcarm hΘ hDδ hBx hAco hEexp ?_
  intro n m T lam K L hT hmn hK hKn hL
  have hYs := measurable_s06_logRatioF_comp T ξ α m n (Cs n) lam
    (measurable_splitRcG (coarseBasis d (cutoffScale K)) (cellFineBasis d K Mb) Kn n)
  exact (blockPresentation_split (fun _ : CellIdx d K Mb => stdP)
    (measurePreserving_blockMerge (cellEnum d K Mb)) hYs
    (hblocks n m T lam K L hT hmn hK hKn hL)).congr_mean
    (integral_logRatio_splitG (cellSplit_spec d K Mb) Kn T ξ α m n (Cs n) lam)

end PositiveQMetric

#print axioms PositiveQMetric.splitRcG_covariant
#print axioms PositiveQMetric.coarse_field_indepG
#print axioms PositiveQMetric.network_bernstein_actual_cells
