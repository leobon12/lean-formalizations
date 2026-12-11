import PositiveQMetric.S09.BridgedCellAE
import PositiveQMetric.S09.BridgedInactive

/-!
# The good set of configurations for the per-ε clause (bridged, SV-09.19/20)

On the copy space `Coord × ∏_{ι⊕ι} Coord` of the cell blocks, a configuration `p = (h, ω)` has an old
configuration `cellOld p` (blocks `copyZ j ω`) and, for each block `S`, a refreshed configuration
`cellNew S p` (block `S` replaced by its copy `copyZ' S ω`). The refreshed configuration is the old one
after swapping the two copies of block `S` (`copySwap`, measure preserving), so every one of these maps
sends `stdP ⊗ copyLaw` to `stdP`.

`cellGoodSet`: the configurations whose old and refreshed configurations are good for every sharp
kernel. It is measurable and of full measure (`cellGoodSet_full`). On it refresh locality holds
(`cellRc_refresh_eqOn`), so it is the natural set `A` of `S09CellBlockDataAE`.
-/

noncomputable section

open MeasureTheory ProbabilityTheory
open GaussianLQG GaussianLQG.GaussLp
open PositiveQMetric.Bridges
open scoped NNReal

namespace PositiveQMetric

variable {d : ℕ}

/-- Swapping the two copies of block `S`. -/
def copySwap {ι : Type} [DecidableEq ι] (S : ι) :
    CopySpace (fun _ : ι => Coord) ≃ᵐ CopySpace (fun _ : ι => Coord) :=
  MeasurableEquiv.piCongrLeft (fun _ : ι ⊕ ι => Coord) (Equiv.swap (Sum.inl S) (Sum.inr S))

theorem copySwap_apply {ι : Type} [DecidableEq ι] (S : ι) (ω : CopySpace (fun _ : ι => Coord))
    (s : ι ⊕ ι) : copySwap S ω s = ω (Equiv.swap (Sum.inl S) (Sum.inr S) s) := by
  conv_lhs => rw [← Equiv.swap_apply_self (Sum.inl S) (Sum.inr S) s]
  rw [copySwap, MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply_apply]

theorem measurePreserving_copySwap {ι : Type} [Fintype ι] [DecidableEq ι] (S : ι) :
    MeasurePreserving (copySwap S) (copyLaw (fun _ : ι => stdP)) (copyLaw (fun _ : ι => stdP)) :=
  measurePreserving_piCongrLeft (fun _ : ι ⊕ ι => stdP) (Equiv.swap (Sum.inl S) (Sum.inr S))

theorem update_eq_copySwap {ι : Type} [DecidableEq ι] (S : ι) (ω : CopySpace (fun _ : ι => Coord)) :
    Function.update (fun j => copyZ j ω) S (copyZ' S ω) = fun j => copyZ j (copySwap S ω) := by
  funext j
  by_cases hj : j = S
  · subst hj
    rw [Function.update_self]
    change ω (Sum.inr j) = copySwap j ω (Sum.inl j)
    rw [copySwap_apply, Equiv.swap_apply_left]
  · rw [Function.update_of_ne hj]
    change ω (Sum.inl j) = copySwap S ω (Sum.inl j)
    rw [copySwap_apply, Equiv.swap_apply_of_ne_of_ne (by simpa using hj) (by simp)]

/-- The old configuration of a copy-space point. -/
def cellOld (d K Mb : ℕ) (p : Coord × CopySpace (fun _ : CellIdx d K Mb => Coord)) : Coord :=
  cellConfig d K Mb p.1 (fun j => copyZ j p.2)

/-- The configuration with block `S` refreshed. -/
def cellNew (d K Mb : ℕ) (S : CellIdx d K Mb)
    (p : Coord × CopySpace (fun _ : CellIdx d K Mb => Coord)) : Coord :=
  cellConfig d K Mb p.1 (Function.update (fun j => copyZ j p.2) S (copyZ' S p.2))

theorem measurePreserving_cellOld (d K Mb : ℕ) :
    MeasurePreserving (cellOld d K Mb) (stdP.prod (copyLaw (fun _ : CellIdx d K Mb => stdP)))
      stdP :=
  (MeasurePreserving.symm splitEquiv measurePreserving_splitEquiv).comp
    ((MeasurePreserving.id stdP).prod ((measurePreserving_blockMerge (cellEnum d K Mb)).comp
      (copySpace_fst_measurePreserving (fun _ : CellIdx d K Mb => stdP))))

theorem cellNew_eq (d K Mb : ℕ) (S : CellIdx d K Mb)
    (p : Coord × CopySpace (fun _ : CellIdx d K Mb => Coord)) :
    cellNew d K Mb S p = cellOld d K Mb (p.1, copySwap S p.2) := by
  rw [cellNew, cellOld, update_eq_copySwap]

theorem measurePreserving_cellNew (d K Mb : ℕ) (S : CellIdx d K Mb) :
    MeasurePreserving (cellNew d K Mb S) (stdP.prod (copyLaw (fun _ : CellIdx d K Mb => stdP)))
      stdP := by
  have h := (measurePreserving_cellOld d K Mb).comp
    ((MeasurePreserving.id stdP).prod (measurePreserving_copySwap S))
  have hfun : (cellOld d K Mb ∘ Prod.map id (copySwap S)) = cellNew d K Mb S := by
    funext p
    rw [cellNew_eq]
    rfl
  rwa [hfun] at h

/-- **The good set.** -/
def cellGoodSet (Kn : NoiseKernel d) (K Mb : ℕ) :
    Set (Coord × CopySpace (fun _ : CellIdx d K Mb => Coord)) :=
  {p | (∀ k, CoordGood (cellSplitBasis d K Mb) (sharpKernelMap Kn k) (cellOld d K Mb p)) ∧
    ∀ S k, CoordGood (cellSplitBasis d K Mb) (sharpKernelMap Kn k) (cellNew d K Mb S p)}

theorem cellGoodSet_full (Kn : NoiseKernel d) (K Mb : ℕ) :
    MeasurableSet (cellGoodSet Kn K Mb) ∧
      (stdP.prod (copyLaw (fun _ : CellIdx d K Mb => stdP))) (cellGoodSet Kn K Mb)ᶜ = 0 := by
  have hs := cellSplit_spec d K Mb
  obtain ⟨h𝒢, h𝒢c⟩ := coordGood_sharp_full hs.orth hs.complete Kn
  have hg : ∀ᵐ y ∂stdP, ∀ k, CoordGood (cellSplitBasis d K Mb) (sharpKernelMap Kn k) y := by
    have : ∀ᵐ y ∂stdP, y ∈ {y : Coord | ∀ k, CoordGood (splitBasis (coarseBasis d (cutoffScale K))
        (cellFineBasis d K Mb)) (sharpKernelMap Kn k) y} := mem_ae_iff.2 h𝒢c
    exact this
  have hold := measurePreserving_cellOld d K Mb
  have hnew := measurePreserving_cellNew d K Mb
  have h1 : ∀ᵐ p ∂(stdP.prod (copyLaw (fun _ : CellIdx d K Mb => stdP))),
      ∀ k, CoordGood (cellSplitBasis d K Mb) (sharpKernelMap Kn k) (cellOld d K Mb p) :=
    ae_of_ae_map hold.measurable.aemeasurable (by rw [hold.map_eq]; exact hg)
  have h2 : ∀ S, ∀ᵐ p ∂(stdP.prod (copyLaw (fun _ : CellIdx d K Mb => stdP))),
      ∀ k, CoordGood (cellSplitBasis d K Mb) (sharpKernelMap Kn k) (cellNew d K Mb S p) :=
    fun S => ae_of_ae_map (hnew S).measurable.aemeasurable (by rw [(hnew S).map_eq]; exact hg)
  have hmeasG : ∀ k, MeasurableSet {y : Coord |
      CoordGood (cellSplitBasis d K Mb) (sharpKernelMap Kn k) y} := fun k =>
    measurableSet_coordGood _ _
  refine ⟨?_, ?_⟩
  · have e : cellGoodSet Kn K Mb = (⋂ k, cellOld d K Mb ⁻¹' {y : Coord |
        CoordGood (cellSplitBasis d K Mb) (sharpKernelMap Kn k) y}) ∩
        ⋂ S, ⋂ k, cellNew d K Mb S ⁻¹' {y : Coord |
          CoordGood (cellSplitBasis d K Mb) (sharpKernelMap Kn k) y} := by
      ext p
      simp [cellGoodSet]
    rw [e]
    exact (MeasurableSet.iInter fun k => hold.measurable (hmeasG k)).inter
      (MeasurableSet.iInter fun S => MeasurableSet.iInter fun k => (hnew S).measurable (hmeasG k))
  · have hall : ∀ᵐ p ∂(stdP.prod (copyLaw (fun _ : CellIdx d K Mb => stdP))),
        p ∈ cellGoodSet Kn K Mb := by
      filter_upwards [h1, ae_all_iff.2 h2] with p hp1 hp2
      exact ⟨hp1, hp2⟩
    exact ae_iff.1 hall

/-- On the good set, the hypotheses of refresh locality hold for every block. -/
theorem cellGoodSet_good {Kn : NoiseKernel d} {K Mb : ℕ}
    {p : Coord × CopySpace (fun _ : CellIdx d K Mb => Coord)} (hp : p ∈ cellGoodSet Kn K Mb)
    (S : CellIdx d K Mb) :
    (∀ k, CoordGood (cellSplitBasis d K Mb) (sharpKernelMap Kn k)
      (cellConfig d K Mb p.1 (fun j => copyZ j p.2))) ∧
    (∀ k, CoordGood (cellSplitBasis d K Mb) (sharpKernelMap Kn k)
      (cellConfig d K Mb p.1 (Function.update (fun j => copyZ j p.2) S (copyZ' S p.2)))) :=
  ⟨hp.1, hp.2 S⟩

end PositiveQMetric

#print axioms PositiveQMetric.measurePreserving_cellNew
#print axioms PositiveQMetric.cellGoodSet_full
