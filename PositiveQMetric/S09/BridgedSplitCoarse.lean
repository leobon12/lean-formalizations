import PositiveQMetric.S09.BridgedSplit

/-!
# The split is the true coarse × fine split: coarse fields read only coarse coordinates (bridged)

`coarseSub d c` was defined as the closed span of the indicators of finite-measure subsets of
`{t ≥ c}`. This file proves the density half that identifies it with `L²({t ≥ c})` on the vectors
that matter:

* `mem_coarseSub_of_ae`: a vector vanishing a.e. on `{t < c}` lies in `coarseSub d c` (a vector
  orthogonal to all coarse indicators vanishes a.e. on `{t ≥ c}`,
  `ae_eq_zero_of_forall_setIntegral_eq_of_sigmaFinite`);
* `sharpKernelMap_mem_coarseSub`: for `k ≤ K` the sharp kernel `g_{k,z}` is coarse at `2^{-K}`, so
  all its fine coefficients vanish;
* `coarse_field_indep`: for `k ≤ K` the coarse realization of `H_k` in `splitRc` does not depend on
  the fine coordinates. So the coarse fields of SV-09.1 are functions of the coarse noise alone, as
  the block presentation (`S09BlockPresentation`, clauses `G`, `X`) requires.
-/

noncomputable section

open MeasureTheory ProbabilityTheory
open GaussianLQG GaussianLQG.GaussLp
open PositiveQMetric.Bridges
open scoped RealInnerProductSpace NNReal ENNReal

namespace PositiveQMetric

variable {d : ℕ}

theorem measurableSet_coarseRegion (c : ℝ) : MeasurableSet (coarseRegion d c) :=
  measurableSet_le measurable_const measurable_fst

/-- **Density on the coarse region.** A vector vanishing a.e. below the cutoff lies in the coarse
subspace. -/
theorem mem_coarseSub_of_ae {c : ℝ} {v : WhiteNoiseIndex d}
    (hv : ∀ᵐ p ∂(volume : Measure (ℝ × Space d)), p.1 < c → v p = 0) :
    v ∈ coarseSub d c := by
  have : CompleteSpace (coarseSub d c) := (isClosed_coarseSub c).completeSpace_coe
  rw [← Submodule.orthogonal_orthogonal (coarseSub d c), Submodule.mem_orthogonal]
  intro y hy
  have hA : MeasurableSet (coarseRegion d c) := measurableSet_coarseRegion c
  have hzero : (y : ℝ × Space d → ℝ) =ᵐ[volume.restrict (coarseRegion d c)] 0 := by
    refine ae_eq_zero_of_forall_setIntegral_eq_of_sigmaFinite (fun s _ hsl => ?_)
      (fun s hs hsl => ?_)
    · have : IsFiniteMeasure ((volume.restrict (coarseRegion d c)).restrict s) :=
        isFiniteMeasure_restrict.2 hsl.ne
      exact ((Lp.memLp y).mono_measure
        (Measure.restrict_le_self.trans Measure.restrict_le_self)).integrable one_le_two
    · rw [Measure.restrict_restrict hs]
      rw [Measure.restrict_apply hs] at hsl
      have hgen : indicatorConstLp 2 (hs.inter hA) hsl.ne (1 : ℝ) ∈ coarseSub d c :=
        Submodule.le_topologicalClosure _
          (Submodule.subset_span ⟨_, hs.inter hA, hsl.ne, Set.inter_subset_right, rfl⟩)
      have h := Submodule.inner_right_of_mem_orthogonal hgen hy
      rwa [L2.inner_indicatorConstLp_one] at h
  have h3 := (ae_restrict_iff' hA).1 hzero
  rw [L2.inner_def]
  refine integral_eq_zero_of_ae ?_
  filter_upwards [h3, hv] with p h1 h2
  by_cases hp : c ≤ p.1
  · have h1' : y p = 0 := h1 hp
    simp [h1']
  · have h2' : v p = 0 := h2 (not_le.1 hp)
    simp [h2']

/-- **The coarse kernels are coarse.** For `k ≤ K`, `g_{k,z} = k_{2^{-k}, 1, z}` lies in
`L²({t ≥ 2^{-K}})`. -/
theorem sharpKernelMap_mem_coarseSub (Kn : NoiseKernel d) {k K : ℕ} (hkK : k ≤ K)
    (z : Space d) : sharpKernelMap Kn k z ∈ coarseSub d (cutoffScale K) := by
  rw [sharpKernelMap_eq_bandVec]
  apply mem_coarseSub_of_ae
  have hpos : (0 : ℝ) < (2 : ℝ) ^ (-(k : ℝ)) := Real.rpow_pos_of_pos two_pos _
  have hle : cutoffScale K ≤ (2 : ℝ) ^ (-(k : ℝ)) :=
    Real.rpow_le_rpow_of_exponent_le one_le_two (neg_le_neg (by exact_mod_cast hkK))
  filter_upwards [HigherDimLFPP.coeFn_bandVec Kn.2 hpos 1 z] with p hp hpc
  rw [hp, HigherDimLFPP.bandKernel, Set.indicator_of_notMem]
  exact fun h => absurd h.1 (not_lt.2 (hpc.le.trans hle))

/-- The fine coefficients of a coarse kernel vanish. -/
theorem inner_fineBasis_eq_zero (Kn : NoiseKernel d) {k K : ℕ} (hkK : k ≤ K) (z : Space d)
    (i : ℕ) : ⟪sharpKernelMap Kn k z, fineBasis d (cutoffScale K) i⟫ = 0 :=
  Submodule.inner_right_of_mem_orthogonal (sharpKernelMap_mem_coarseSub Kn hkK z)
    ((coarseBasis_spec (d := d) (cutoffScale K)).2.2.2.1 i)

theorem coordLim_congr {v : ℕ → WhiteNoiseIndex d} {g : WhiteNoiseIndex d} {y y' : Coord}
    (h : ∀ i, y i * coordCoeff v g i = y' i * coordCoeff v g i) :
    coordLim v g y = coordLim v g y' := by
  simp only [coordLim, coordPartial, h]

/-- **Coarse fields read only coarse coordinates.** For `k ≤ K`, the coarse realization of `H_k`
does not depend on the fine coordinates. -/
theorem coarse_field_indep (Kn : NoiseKernel d) {k K : ℕ} (hkK : k ≤ K) (a f f' : Coord) :
    coordField (splitBasisAt d K) (sharpKernelMap Kn k) (splitEquiv.symm (a, f)) =
      coordField (splitBasisAt d K) (sharpKernelMap Kn k) (splitEquiv.symm (a, f')) := by
  unfold coordField
  congr 1
  funext t
  apply coordLim_congr
  intro i
  rw [splitEquiv_symm_apply, splitEquiv_symm_apply]
  have hc : (splitIndex i).1 = 1 → coordCoeff (splitBasisAt d K) (sharpKernelMap Kn k t) i = 0 := by
    intro h1
    have hb : splitBasisAt d K i = fineBasis d (cutoffScale K) (splitIndex i).2 := by
      simp [splitBasisAt, splitBasis, h1]
    rw [coordCoeff, hb]
    exact inner_fineBasis_eq_zero Kn hkK _ _
  rcases hs : splitIndex i with ⟨b, l⟩
  rw [hs] at hc
  fin_cases b
  · rfl
  · rw [hc rfl, mul_zero, mul_zero]

/-- The coarse fields `(H_k)_{k ≤ K}` of the split realization, as functions of the coarse
coordinates alone. -/
theorem splitRc_coarse_indep (Kn : NoiseKernel d) {n K k : ℕ} (hkK : k ≤ K) (a f f' : Coord) :
    (splitRc Kn n K (a, f)).1 k = (splitRc Kn n K (a, f')).1 k :=
  coarse_field_indep Kn hkK a f f'

end PositiveQMetric

#print axioms PositiveQMetric.mem_coarseSub_of_ae
#print axioms PositiveQMetric.sharpKernelMap_mem_coarseSub
#print axioms PositiveQMetric.coarse_field_indep
#print axioms PositiveQMetric.splitRc_coarse_indep
