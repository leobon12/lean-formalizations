import PositiveQMetric.S09.BridgedCellMemLp

/-!
# The section clause by regularizing the realization on a null set (bridged, SV-09.20)

The block data asks that every coarse section `h ↦ Ys (h, x)` be integrable, for every fine
configuration `x` (it is used pointwise in the Efron–Stein bound). For the cell split this holds
outside a null set of fine coordinates: by Fubini, the box suprema of the realized fields have
integrable coarse sections for a.e. fine `f` (`ae_cellFineGood`). The regularized realization
`cellRcR` equals `cellRc` there and is the zero field on the null complement. Hence:
* the realization, covariance (`cellRcR_covariant`), factorization (`coordRf_eq_cellRcR`) and mean
  (`integral_logRatio_cellRcR`) are unchanged;
* every coarse section is integrable (`cell_YsR_sections`, from the deterministic bound
  `abs_s06_logRatioF_le_box`).

`network_bernstein_actual_cellR`: Proposition 9.3, (9.8), for the actual sharp fields, whose only
non-numerical hypothesis is `S09CellBlockData` (exterior-product and penalty-coefficient clauses and
the per-ε surgery clause) for the cell blocks of `cellRcR`.
-/

noncomputable section

open MeasureTheory ProbabilityTheory
open GaussianLQG GaussianLQG.GaussLp
open PositiveQMetric.Bridges
open scoped NNReal Classical

namespace PositiveQMetric

variable {d : ℕ}

/-- Box suprema of the realized depth-`j` field of the cell split. -/
def cellBoxSup (Kn : NoiseKernel d) (K Mb j R : ℕ) (p : Coord × Coord) : ℝ :=
  ⨆ z : HigherDimLFPP.Osc.box (0 : Space d) (R : ℝ),
    |coordField (cellSplitBasis d K Mb) (sharpKernelMap Kn j) (splitEquiv.symm p) z|

theorem measurable_cellBoxSup (Kn : NoiseKernel d) (K Mb j R : ℕ) :
    Measurable (cellBoxSup Kn K Mb j R) :=
  measurable_iSup_abs_of_continuous
    (H := fun z p => coordField (cellSplitBasis d K Mb) (sharpKernelMap Kn j) (splitEquiv.symm p) z)
    (fun z => (ContinuousMap.measurable_eval z).comp
      ((measurable_coordField _ _).comp splitEquiv.symm.measurable))
    (fun _ => (coordField _ _ _).continuous) _

theorem cellBoxSup_nonneg (Kn : NoiseKernel d) (K Mb j R : ℕ) (p : Coord × Coord) :
    0 ≤ cellBoxSup Kn K Mb j R p :=
  Real.iSup_nonneg fun _ => abs_nonneg _

theorem integrable_cellBoxSup [NeZero d] (Kn : NoiseKernel d) (K Mb j R : ℕ) :
    Integrable (cellBoxSup Kn K Mb j R) (stdP.prod stdP) := by
  have hs := cellSplit_spec d K Mb
  exact integrable_sharp_box_sup Kn.2 (isWhiteNoise_splitNoise hs.orth hs.complete)
    (Real.rpow_pos_of_pos two_pos _)
    (Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by simp))
    (splitField_isBandVersion hs.orth hs.complete Kn j) 0 (Nat.cast_nonneg R)

/-- The fine coordinates whose coarse sections of all box suprema are integrable. -/
def cellFineGood (Kn : NoiseKernel d) (K Mb : ℕ) : Set Coord :=
  {f | ∀ j R : ℕ, Integrable (fun h => cellBoxSup Kn K Mb j R (h, f)) stdP}

theorem measurableSet_cellFineGood (Kn : NoiseKernel d) (K Mb : ℕ) :
    MeasurableSet (cellFineGood Kn K Mb) := by
  have heq : cellFineGood Kn K Mb = ⋂ j : ℕ, ⋂ R : ℕ,
      {f | ∫⁻ h, ENNReal.ofReal (cellBoxSup Kn K Mb j R (h, f)) ∂stdP < ⊤} := by
    ext f
    simp only [cellFineGood, Set.mem_setOf_eq, Set.mem_iInter]
    refine forall_congr' fun j => forall_congr' fun R => ?_
    have hm : Measurable (fun h => cellBoxSup Kn K Mb j R (h, f)) :=
      (measurable_cellBoxSup Kn K Mb j R).comp (measurable_id.prodMk measurable_const)
    have hnn : 0 ≤ᵐ[stdP] (fun h => cellBoxSup Kn K Mb j R (h, f)) :=
      ae_of_all _ fun h => cellBoxSup_nonneg Kn K Mb j R (h, f)
    exact ⟨fun h => (hasFiniteIntegral_iff_ofReal hnn).1 h.2,
      fun h => ⟨hm.aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal hnn).2 h⟩⟩
  rw [heq]
  refine MeasurableSet.iInter fun j => MeasurableSet.iInter fun R => ?_
  exact measurableSet_lt (Measurable.lintegral_prod_left'
    (ENNReal.measurable_ofReal.comp (measurable_cellBoxSup Kn K Mb j R))) measurable_const

theorem ae_cellFineGood [NeZero d] (Kn : NoiseKernel d) (K Mb : ℕ) :
    ∀ᵐ f ∂stdP, f ∈ cellFineGood Kn K Mb := by
  have h : ∀ j R : ℕ, ∀ᵐ f ∂stdP, Integrable (fun h => cellBoxSup Kn K Mb j R (h, f)) stdP :=
    fun j R => (integrable_cellBoxSup Kn K Mb j R).prod_left_ae
  filter_upwards [ae_all_iff.2 fun j => ae_all_iff.2 (h j)] with f hf
  exact hf

theorem ae_prod_cellFineGood [NeZero d] (Kn : NoiseKernel d) (K Mb : ℕ) :
    ∀ᵐ p ∂(stdP.prod stdP), p.2 ∈ cellFineGood Kn K Mb := by
  have hsnd := measurePreserving_snd (μ := stdP) (ν := stdP)
  exact ae_of_ae_map hsnd.measurable.aemeasurable (by rw [hsnd.map_eq]; exact ae_cellFineGood Kn K Mb)

/-- **The regularized cell realization.** -/
def cellRcR (Kn : NoiseKernel d) (Mb n K : ℕ) (p : Coord × Coord) :
    (ℕ → C(Space d, ℝ)) × C(Space d, ℝ) :=
  if p.2 ∈ cellFineGood Kn K Mb then cellRc Kn Mb n K p else ((fun _ => 0), 0)

theorem cellRcR_of_mem {Kn : NoiseKernel d} {Mb n K : ℕ} (p : Coord × Coord)
    (hp : p.2 ∈ cellFineGood Kn K Mb) : cellRcR Kn Mb n K p = cellRc Kn Mb n K p :=
  if_pos hp

theorem measurable_cellRcR (Kn : NoiseKernel d) (Mb n K : ℕ) :
    Measurable (cellRcR Kn Mb n K) :=
  Measurable.ite ((measurableSet_cellFineGood Kn K Mb).preimage measurable_snd)
    (measurable_splitRcG _ _ Kn n) measurable_const

theorem cellRcR_covariant [NeZero d] (Kn : NoiseKernel d) {Mb n K : ℕ} (hKn : K ≤ n) :
    ∀ᵐ f ∂stdP, S06CoordinateCovariant Kn (sharpKernelMap Kn K) (coarseBasis d (cutoffScale K))
      (fun a => cellRcR Kn Mb n K (a, f)) := by
  filter_upwards [splitRcG_covariant (cellSplit_spec d K Mb) Kn hKn, ae_cellFineGood Kn K Mb]
    with f hcov hf
  have : (fun a => cellRcR Kn Mb n K (a, f)) =
      fun a => splitRcG (coarseBasis d (cutoffScale K)) (cellFineBasis d K Mb) Kn n (a, f) :=
    funext fun a => cellRcR_of_mem (a, f) hf
  rw [this]
  exact hcov

theorem coordRf_eq_cellRcR [NeZero d] (Kn : NoiseKernel d) (Mb n K : ℕ) :
    coordRf Kn n =ᵐ[stdP] fun y => cellRcR Kn Mb n K
      (splitMapG (coarseBasis d (cutoffScale K)) (cellFineBasis d K Mb) y) := by
  have hmp := measurePreserving_splitMapG (cellSplit_spec d K Mb)
  have hgood : ∀ᵐ y ∂stdP,
      (splitMapG (coarseBasis d (cutoffScale K)) (cellFineBasis d K Mb) y).2 ∈
        cellFineGood Kn K Mb :=
    ae_of_ae_map hmp.measurable.aemeasurable (by rw [hmp.map_eq]; exact ae_prod_cellFineGood Kn K Mb)
  filter_upwards [coordRf_eq_splitRcG (cellSplit_spec d K Mb) Kn n, hgood] with y hy hg
  rw [hy]
  exact (cellRcR_of_mem _ hg).symm

theorem integral_logRatio_cellRcR [NeZero d] (Kn : NoiseKernel d) (Mb n K : ℕ)
    (T : NetworkGeometry d) (ξ α : ℝ) (m : ℕ) (Cs : Scale) (lam : NetworkPenaltyParameter) :
    ∫ p, s06_logRatioF T ξ α m n Cs lam (cellRcR Kn Mb n K p) ∂(stdP.prod stdP) =
      ∫ y, s06_logRatioF T ξ α m n Cs lam (coordRf Kn n y) ∂stdP := by
  rw [← integral_logRatio_splitG (cellSplit_spec d K Mb) Kn T ξ α m n Cs lam]
  refine integral_congr_ae ?_
  filter_upwards [ae_prod_cellFineGood Kn K Mb] with p hp
  rw [cellRcR_of_mem p hp]
  rfl

theorem cell_YsR_measurable (Kn : NoiseKernel d) (Mb n K : ℕ) (T : NetworkGeometry d)
    (ξ α : ℝ) (m : ℕ) (Cs : Scale) (lam : NetworkPenaltyParameter) :
    Measurable (fun p : Coord × (CellIdx d K Mb → Coord) => s06_logRatioF T ξ α m n Cs lam
      (cellRcR Kn Mb n K (p.1, blockMerge (cellEnum d K Mb) p.2))) :=
  measurable_s06_logRatioF_comp T ξ α m n Cs lam ((measurable_cellRcR Kn Mb n K).comp
    (measurable_fst.prodMk ((measurable_blockMerge _).comp measurable_snd)))

theorem cell_YsR_memLp [NeZero d] (Kn : NoiseKernel d) (Mb n K : ℕ) (T : NetworkGeometry d)
    (ξ α : ℝ) (m : ℕ) (Cs : Scale) (lam : NetworkPenaltyParameter) :
    MemLp (fun p : Coord × CopySpace (fun _ : CellIdx d K Mb => Coord) =>
      s06_logRatioF T ξ α m n Cs lam
        (cellRcR Kn Mb n K (p.1, blockMerge (cellEnum d K Mb) (fun i => copyZ i p.2)))) 2
      (stdP.prod (copyLaw (fun _ : CellIdx d K Mb => stdP))) := by
  have hq : MeasurePreserving (fun ω : CopySpace (fun _ : CellIdx d K Mb => Coord) =>
      blockMerge (cellEnum d K Mb) (copyFst ω)) (copyLaw (fun _ : CellIdx d K Mb => stdP)) stdP :=
    (measurePreserving_blockMerge (cellEnum d K Mb)).comp
      (copySpace_fst_measurePreserving (fun _ : CellIdx d K Mb => stdP))
  have hsnd := measurePreserving_snd (μ := stdP)
    (ν := copyLaw (fun _ : CellIdx d K Mb => stdP))
  have hgood : ∀ᵐ p ∂(stdP.prod (copyLaw (fun _ : CellIdx d K Mb => stdP))),
      blockMerge (cellEnum d K Mb) (copyFst p.2) ∈ cellFineGood Kn K Mb := by
    have h1 : ∀ᵐ ω ∂(copyLaw (fun _ : CellIdx d K Mb => stdP)),
        blockMerge (cellEnum d K Mb) (copyFst ω) ∈ cellFineGood Kn K Mb :=
      ae_of_ae_map hq.measurable.aemeasurable (by rw [hq.map_eq]; exact ae_cellFineGood Kn K Mb)
    exact ae_of_ae_map hsnd.measurable.aemeasurable (by rw [hsnd.map_eq]; exact h1)
  refine (cell_Ys_memLp Kn Mb n K T ξ α m Cs lam).ae_eq ?_
  filter_upwards [hgood] with p hp
  rw [cellRcR_of_mem (p.1, blockMerge (cellEnum d K Mb) (copyFst p.2)) hp]

/-- **Every coarse section is integrable.** -/
theorem cell_YsR_sections [NeZero d] (Kn : NoiseKernel d) (Mb n K : ℕ) (T : NetworkGeometry d)
    (ξ α : ℝ) (m : ℕ) (Cs : Scale) (lam : NetworkPenaltyParameter)
    (x : CellIdx d K Mb → Coord) :
    Integrable (fun h => s06_logRatioF T ξ α m n Cs lam
      (cellRcR Kn Mb n K (h, blockMerge (cellEnum d K Mb) x))) stdP := by
  set f := blockMerge (cellEnum d K Mb) x with hfdef
  by_cases hx : f ∈ cellFineGood Kn K Mb
  · obtain ⟨R₀, c₀, hR₀, hc₀, hb⟩ := abs_s06_logRatioF_le_box T ξ α m n Cs lam
    set R' : ℕ := ⌈R₀⌉₊ with hR'
    let Hh : ℕ → Coord → C(Space d, ℝ) := fun k h =>
      coordField (cellSplitBasis d K Mb) (sharpKernelMap Kn k) (splitEquiv.symm (h, f))
    have hne : Nonempty (HigherDimLFPP.Osc.box (0 : Space d) R₀) := ⟨⟨0, fun i => by simp [hR₀]⟩⟩
    have hmono : ∀ j h, (⨆ z : HigherDimLFPP.Osc.box (0 : Space d) R₀, |Hh j h z|) ≤
        cellBoxSup Kn K Mb j R' (h, f) := by
      intro j h
      refine ciSup_le fun z => ?_
      have hz : (z : Space d) ∈ HigherDimLFPP.Osc.box (0 : Space d) (R' : ℝ) :=
        fun i => (z.2 i).trans (Nat.le_ceil R₀)
      exact abs_le_iSup_box (f := Hh j h) hz
    have hI : ∀ j, Integrable (fun h => cellBoxSup Kn K Mb j R' (h, f)) stdP := fun j => hx j R'
    have hlam : 0 ≤ lam.val := le_trans zero_le_one lam.property
    have hB : Integrable (fun h => c₀ + lam.val * (|ξ| * cellBoxSup Kn K Mb n R' (h, f) +
        (2 * ∑ j ∈ Finset.range (m + n + 1), cellBoxSup Kn K Mb j R' (h, f) +
          |α| * n * Real.log 2))) stdP := by
      have hs : Integrable (fun h => ∑ j ∈ Finset.range (m + n + 1),
          cellBoxSup Kn K Mb j R' (h, f)) stdP := integrable_finsetSum _ fun j _ => hI j
      have h2 : Integrable (fun h => 2 * ∑ j ∈ Finset.range (m + n + 1),
          cellBoxSup Kn K Mb j R' (h, f) + |α| * n * Real.log 2) stdP :=
        (hs.const_mul 2).add (integrable_const _)
      have h3 : Integrable (fun h => |ξ| * cellBoxSup Kn K Mb n R' (h, f)) stdP :=
        (hI n).const_mul _
      exact (integrable_const c₀).add ((h3.add h2).const_mul lam.val)
    have hmeas : Measurable (fun h => s06_logRatioF T ξ α m n Cs lam
        (cellRcR Kn Mb n K (h, f))) :=
      measurable_s06_logRatioF_comp T ξ α m n Cs lam ((measurable_cellRcR Kn Mb n K).comp
        (measurable_id.prodMk measurable_const))
    refine hB.mono' hmeas.aestronglyMeasurable (ae_of_all _ fun h => ?_)
    rw [Real.norm_eq_abs, cellRcR_of_mem (h, f) hx]
    refine (hb Hh h).trans ?_
    refine add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ hlam)
    refine add_le_add (mul_le_mul_of_nonneg_left (hmono n h) (abs_nonneg _)) (add_le_add ?_ le_rfl)
    exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ => hmono j h) (by norm_num)
  · have hc : (fun h => s06_logRatioF T ξ α m n Cs lam (cellRcR Kn Mb n K (h, f))) =
        fun _ => s06_logRatioF T ξ α m n Cs lam ((fun _ => 0), 0) := by
      funext h
      rw [cellRcR, if_neg hx]
    rw [hc]
    exact integrable_const _

/-- The block data without the section clause (which is proved for `cellRcR`). -/
def S09CellBlockData {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι] {E : ι → Type}
    [∀ i, MeasurableSpace (E i)] (ν : ∀ i, Measure (E i))
    (Ys : Coord × (∀ i, E i) → ℝ) (G : Coord → ℝ) (X : ι → Coord → ℝ) (R s lam : ℝ)
    (m K L : ℕ) (Cn C aT ξ k N gc Eexp Θ carm Dδ Bx Cent Aco : ℝ) (q : ℕ) : Prop :=
  ∃ (Fx : ι → CopySpace E → ℝ)
    (Pc : Fin 2 → ι → Coord × CopySpace E → ℝ) (M : Coord × CopySpace E → ℝ),
    (∀ S, Measurable (Fx S)) ∧ (∀ ω S, 0 ≤ Fx S ω) ∧
    (∀ S, Integrable (fun ω => Fx S ω ^ (2 * q)) (copyLaw ν)) ∧
    (Fintype.card ι : ℝ) ≤ N * Real.exp (gc * K) ∧
    (∀ S, (∫ ω, Fx S ω ^ (2 * q) ∂(copyLaw ν)) ≤ Real.exp (Eexp * L)) ∧
    Integrable (fun p => M p ^ 2) (stdP.prod (copyLaw ν)) ∧
    (∫ p, M p ^ 2 ∂(stdP.prod (copyLaw ν))) ≤ (Aco * ((K : ℝ) + s + L + 1)) ^ 2 ∧
    (∀ p i S, 1 ≤ Pc i S p) ∧ (∀ p i S, Pc i S p ≤ M p) ∧
    ∀ ε : ℝ, 0 < ε → ε ≤ 2 * Cn →
      ∃ (u θ : ι → Coord × CopySpace E → ℝ) (xf d : Fin 2 → ι → Coord × CopySpace E → ℝ),
        (∀ S, Measurable (u S)) ∧ (∀ S p, 0 ≤ u S p) ∧
        (∀ S h ω, u S (h, ω) ≤ (k * R * Fx S ω) *
          (Real.exp (C * G h) * min 1 ((2 : ℝ) ^ (-aT * (K : ℝ)) * Real.exp (ξ * X S h)))) ∧
        (∀ h ω, ∑ S, u S (h, ω) ≤
          k * R * (Finset.univ.sup' Finset.univ_nonempty fun T => Fx T ω) *
            Real.exp (C * G h)) ∧
        (∀ S, Measurable (θ S)) ∧ (∀ p S, 0 ≤ θ S p) ∧ (∀ p, ∑ S, θ S p ≤ Θ) ∧
        (∀ i S, Measurable (d i S)) ∧
        (∀ S ω, Integrable (fun h => d 0 S (h, ω) + d 1 S (h, ω)) stdP) ∧
        (∀ p i S, 0 ≤ xf i S p) ∧ (∀ p i S, xf i S p ≤ Dδ * (2 : ℝ) ^ ((m : ℝ) - K)) ∧
        (∀ p i, ∑ S, xf i S p ≤ Bx) ∧ (∀ p i S, 0 ≤ d i S p) ∧
        (∀ p i S, xf i S p = 0 → d i S p = 0) ∧
        (∀ p i S, 0 < xf i S p → d i S p ≤ Cent * xf i S p *
          (Pc i S p + Real.log (Dδ * (2 : ℝ) ^ ((m : ℝ) - K) / xf i S p))) ∧
        (∀ S h ω, max (Ys (h, Function.update (fun j => copyZ j ω) S (copyZ' S ω)) -
          Ys (h, fun j => copyZ j ω)) 0 ≤
            u S (h, ω) + (R * (2 : ℝ) ^ (-carm * L)) * Real.exp (C * G h) * θ S (h, ω) +
              lam * (d 0 S (h, ω) + d 1 S (h, ω)) + Real.log (1 + ε / (2 * Cn)))


theorem core_of_blockData {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {E : ι → Type} [∀ i, MeasurableSpace (E i)] {ν : ∀ i, Measure (E i)}
    {Ys : Coord × (∀ i, E i) → ℝ} {G : Coord → ℝ} {X : ι → Coord → ℝ} {R s lam : ℝ}
    {m K L : ℕ} {Cn C aT ξ k N gc Eexp Θ carm Dδ Bx Cent Aco : ℝ} {q : ℕ}
    (hsec : ∀ x, Integrable (fun h => Ys (h, x)) stdP)
    (h : S09CellBlockData ν Ys G X R s lam m K L Cn C aT ξ k N gc Eexp Θ carm Dδ Bx Cent Aco q) :
    S09CellCore ν Ys G X R s lam m K L Cn C aT ξ k N gc Eexp Θ carm Dδ Bx Cent Aco q := by
  obtain ⟨Fx, Pc, M, hrest⟩ := h
  exact ⟨Fx, Pc, M, hsec, hrest⟩

/-- **Proposition 9.3, (9.8), for the actual sharp fields on the paper's probability space.**
Built: the full-field realization, the coarse × fine split at `2^{-K}`, the spatial cell blocks with
independent Gaussian block coordinates, the regularized realization (`cellRcR`), the coarse-field
clauses, measurability, `L²` and integrable sections. Remaining hypothesis: `S09CellBlockData`
(exterior-product and penalty-coefficient clauses, per-ε surgery clause) for the cell blocks. -/
theorem network_bernstein_actual_cellR [NeZero d] (Kn : NoiseKernel d) (Mb : ℕ)
    {CW cI ξ α : ℝ} (hCW : 0 ≤ CW) (hcI : 0 < cI)
    (R : ℕ → ℝ) (hR : ∀ n, 1 ≤ R n) (Cs : ℕ → Scale)
    (InFamily : ℕ → NetworkGeometry d → Prop)
    (hfam : ∀ m T, InFamily m T →
      (∀ i, ∀ x ∈ T.target i, ‖x - T.center i‖ ≤ CW * (2 : ℝ) ^ (-(m : ℝ))) ∧
      (∀ i, cI * (2 : ℝ) ^ (-(m : ℝ)) ≤ T.right i - T.left i))
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {W : WhiteNoiseIndex d → Ω → ℝ} (hW : IsWhiteNoise P W)
    (H : ℕ → Ω → C(Space d, ℝ))
    (hsharp : ∀ k : ℕ, IsSharpVersion P W Kn (k : ℝ≥0) (fun x ω => H k ω x))
    (x₀ : ℕ → NetworkGeometry d → Space d) {Sbox Rosc : ℝ} (hSbox : 0 ≤ Sbox) (hRosc : 0 ≤ Rosc)
    (pt : (K : ℕ) → CellIdx d K Mb → Space d)
    {C aT k N gc Eexp Θ carm Dδ Bx Cent Aco : ℝ} {qo : ℕ} (C₀ L₀ : ℕ) (hC : 0 < C)
    (haT : 0 < aT) (hξ : 0 < ξ) (hqo : 1 ≤ qo) (hN : 0 ≤ N) (hk : 0 ≤ k)
    (hqrate : gc / (qo : ℝ) ≤ gaussianTruncationRate aT ξ / 4)
    (hcarm : 0 < carm) (hΘ : 0 ≤ Θ) (hDδ : 0 < Dδ) (hBx : 0 ≤ Bx) (hAco : 1 ≤ Aco)
    (hEexp : 0 ≤ Eexp)
    (hdata : ∀ n m T (lam : NetworkPenaltyParameter) (K L : ℕ), InFamily m T →
      m ≤ n → m + C₀ ≤ K → K ≤ n → L₀ ≤ L →
      S09CellBlockData (fun _ : CellIdx d K Mb => stdP)
        (fun p => s06_logRatioF T ξ α m n (Cs n) lam
          (cellRcR Kn Mb n K (p.1, blockMerge (cellEnum d K Mb) p.2)))
        (coarseBufferOsc (cellCoarseField Kn K Mb) (x₀ m T) Sbox Rosc K)
        (fun S => cellCoarseField Kn K Mb (pt K S))
        (R n) (1 + Real.log (R n)) lam.val m K L (Cs n).val C aT ξ k N gc Eexp Θ carm
        Dδ Bx Cent Aco qo) :
    ∃ C c κ₀ : ℝ, 0 < C ∧ 0 < c ∧ 0 < κ₀ ∧
      ∀ (n m : ℕ) (T : NetworkGeometry d) (lam : NetworkPenaltyParameter),
        InFamily m T → m ≤ n → (m : ℝ) ≤ κ₀ * (1 + Real.log (R n)) →
        ∀ t : ℝ, 0 ≤ t →
          P {ω | t < |Real.log (s06_fieldF T ξ α (fun k => H k ω) (H n ω) m n (Cs n) lam) -
              ∫ ω', Real.log (s06_fieldF T ξ α (fun k => H k ω') (H n ω') m n (Cs n) lam) ∂P|} ≤
            ENNReal.ofReal (C * Real.exp
              (-c * t ^ 2 / (1 + Real.log (R n) + lam.val ^ 2 + t))) := by
  obtain ⟨H₀, hH₀, hosc⟩ := cell_oscillation_clauses Kn hRosc hSbox hC
  have hqc : ∀ (n K : ℕ) (x : Space d),
      ‖sharpKernelMap Kn K x‖ ^ 2 ≤ (1 : ℝ) * ((K : ℝ) + 1) := by
    intro n K x
    rw [norm_sharpKernelMap_sq, one_mul]
    have hl : Real.log 2 ≤ 1 := by
      have := Real.log_two_lt_d9
      linarith
    have hK : (0 : ℝ) ≤ K := Nat.cast_nonneg K
    nlinarith [Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2)]
  refine network_bernstein_actual_sharp (C := C) (Cent := Cent) (H₀ := H₀) Kn hCW hcI le_rfl stdP
    R hR Cs InFamily hfam (fun _ K => coarseBasis d (cutoffScale K))
    (fun _ K => (cellSplit_spec d K Mb).orth_c)
    (fun _ K => sharpKernelMap Kn K) hqc
    (fun n K => cellRcR Kn Mb n K) (fun n K => measurable_cellRcR Kn Mb n K)
    (fun n K hKn => cellRcR_covariant Kn hKn)
    (fun _ K => splitMapG (coarseBasis d (cutoffScale K)) (cellFineBasis d K Mb))
    (fun _ K _ => measurePreserving_splitMapG (cellSplit_spec d K Mb))
    (fun n K _ => coordRf_eq_cellRcR Kn Mb n K)
    hW H hsharp C₀ L₀ haT hξ hH₀ hqo hN hk hqrate hcarm hΘ hDδ hBx hAco hEexp ?_
  intro n m T lam K L hT hmn hK hKn hL
  obtain ⟨hGm, hG1, hb1, hG2, hb2⟩ := hosc K Mb (x₀ m T)
  have hYs : Measurable (fun p : Coord × Coord => s06_logRatioF T ξ α m n (Cs n) lam
      (cellRcR Kn Mb n K p)) :=
    measurable_s06_logRatioF_comp T ξ α m n (Cs n) lam (measurable_cellRcR Kn Mb n K)
  have hA := blockAnalytic_of_cellSurgery (H₀ := H₀) hGm
    (fun S => cellCoarseField_hasLaw Kn K Mb (pt K S)) hG1 hb1 hG2 hb2
    (cellSurgery_of_core (cell_YsR_measurable Kn Mb n K T ξ α m (Cs n) lam)
      (cell_YsR_memLp Kn Mb n K T ξ α m (Cs n) lam)
      (core_of_blockData (cell_YsR_sections Kn Mb n K T ξ α m (Cs n) lam)
        (hdata n m T lam K L hT hmn hK hKn hL)))
  exact (blockPresentation_split (fun _ : CellIdx d K Mb => stdP)
    (measurePreserving_blockMerge (cellEnum d K Mb)) hYs hA).congr_mean
    (integral_logRatio_cellRcR Kn Mb n K T ξ α m (Cs n) lam)

end PositiveQMetric

#print axioms PositiveQMetric.cell_YsR_sections
#print axioms PositiveQMetric.network_bernstein_actual_cellR
