import PositiveQMetric.S09.BridgedRegions

/-!
# Split bases adapted to a block partition of the fine noise (bridged, SV-09.1)

Given a finite partition `(R i)` of the fine half-space `{t < c}` into measurable regions, each
carrying an infinite orthonormal family, this file builds an orthonormal sequence `b i` complete in
each `regionSub d (R i)` and proves that the coarse sequence of round 4 together with the
concatenation `k ↦ b (e k).1 (e k).2` (through any enumeration `e : ℕ ≃ ι × ℕ`) is a complete
orthonormal sequence of the white-noise index space (`exists_block_split_basis`). Completeness is
proved by density: a vector orthogonal to all of them vanishes a.e. on the coarse region and on every
block region, hence is zero.

`SplitBasisSpec c bc bf` packages what the split of `BridgedSplit.lean` uses.
-/

noncomputable section

open MeasureTheory Set
open scoped RealInnerProductSpace NNReal ENNReal
open PositiveQMetric.Bridges

namespace PositiveQMetric

variable {d : ℕ}

/-- What a coarse/fine pair of sequences must satisfy for the split at cutoff `c`. -/
structure SplitBasisSpec (c : ℝ) (bc bf : ℕ → WhiteNoiseIndex d) : Prop where
  orth_c : Orthonormal ℝ bc
  mem_c : ∀ i, bc i ∈ coarseSub d c
  mem_f : ∀ i, bf i ∈ (coarseSub d c)ᗮ
  orth : Orthonormal ℝ (splitBasis bc bf)
  complete : HasCoordExpansion (splitBasis bc bf)

theorem splitBasisSpec_round4 (c : ℝ) :
    SplitBasisSpec c (coarseBasis d c) (fineBasis d c) :=
  let h := coarseBasis_spec (d := d) c
  ⟨h.1, h.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2⟩

theorem splitBasis_coarse (bc bf : ℕ → WhiteNoiseIndex d) (k : ℕ) :
    splitBasis bc bf (splitIndex.symm (0, k)) = bc k := by
  simp [splitBasis]

theorem splitBasis_fine (bc bf : ℕ → WhiteNoiseIndex d) (k : ℕ) :
    splitBasis bc bf (splitIndex.symm (1, k)) = bf k := by
  simp [splitBasis]

/-- The coarse part of a complete split sequence is complete in the coarse subspace. -/
theorem coarse_complete_of_split {c : ℝ} {bc bf : ℕ → WhiteNoiseIndex d}
    (hf : ∀ i, bf i ∈ (coarseSub d c)ᗮ) (hcomp : HasCoordExpansion (splitBasis bc bf)) :
    ∀ x ∈ coarseSub d c, HasSum (fun i => ⟪x, bc i⟫ • bc i) x := by
  intro x hx
  have hg : Function.Injective (fun k : ℕ => splitIndex.symm (0, k)) := by
    intro k l h
    have := congrArg Prod.snd (splitIndex.symm.injective h)
    exact this
  have h := (hg.hasSum_iff (f := fun i => ⟪x, splitBasis bc bf i⟫ • splitBasis bc bf i)
    (a := x) (fun i hi => ?_)).2 (hcomp x)
  · simpa only [Function.comp_def, splitBasis_coarse] using h
  · rcases hs : splitIndex i with ⟨b, k⟩
    fin_cases b
    · exact absurd ⟨k, (Equiv.symm_apply_eq _).2 hs.symm⟩ hi
    · have hw : splitBasis bc bf i = bf k := by
        simp [splitBasis, hs]
      simp only [hw]
      rw [Submodule.inner_right_of_mem_orthogonal hx (hf k), zero_smul]

/-- Orthonormality of a split sequence from that of its parts. -/
theorem splitBasis_orthonormal {bc bf : ℕ → WhiteNoiseIndex d} (hbc : Orthonormal ℝ bc)
    (hbf : Orthonormal ℝ bf) (hcf : ∀ i j, ⟪bc i, bf j⟫ = 0) :
    Orthonormal ℝ (splitBasis bc bf) := by
  let w' : ℕ ⊕ ℕ → WhiteNoiseIndex d := Sum.elim bc bf
  have hw'p : ∀ p : Fin 2 × ℕ, ![bc, bf] p.1 p.2 = w' (sumFinTwoEquiv.symm p) := by
    rintro ⟨b, k⟩
    fin_cases b <;> simp [w', sumFinTwoEquiv]
  have hw' : Orthonormal ℝ w' := by
    rw [orthonormal_iff_ite] at hbc hbf ⊢
    rintro (i | i) (j | j)
    · simpa [w'] using hbc i j
    · simp [w', hcf i j]
    · simp [w', real_inner_comm, hcf j i]
    · simpa [w'] using hbf i j
  have hfun : splitBasis bc bf = w' ∘ (splitIndex.trans sumFinTwoEquiv.symm) := by
    funext i
    exact hw'p (splitIndex i)
  rw [hfun]
  exact hw'.comp _ (Equiv.injective _)

/-- **The block split basis.** -/
theorem exists_block_split_basis (c : ℝ) {ι : Type} [Finite ι]
    (R : ι → Set (ℝ × Space d)) (hRm : ∀ i, MeasurableSet (R i))
    (hRf : ∀ i, R i ⊆ {p | p.1 < c}) (hdisj : Pairwise (Function.onFun Disjoint R))
    (hcover : ∀ p : ℝ × Space d, p.1 < c → ∃ i, p ∈ R i)
    (hinf : ∀ i, ∃ u : ℕ → WhiteNoiseIndex d, Orthonormal ℝ u ∧ ∀ l, u l ∈ regionSub d (R i))
    (e : ℕ ≃ ι × ℕ) :
    ∃ b : ι → ℕ → WhiteNoiseIndex d, (∀ i, Orthonormal ℝ (b i)) ∧
      (∀ i l, b i l ∈ regionSub d (R i)) ∧
      (∀ i, ∀ x ∈ regionSub d (R i), HasSum (fun l => ⟪x, b i l⟫ • b i l) x) ∧
      SplitBasisSpec c (coarseBasis d c) (fun k => b (e k).1 (e k).2) := by
  classical
  choose b hbo hbm hbs using fun i => exists_subspace_basis (regionSub d (R i))
    (isClosed_regionSub _) _ (hinf i).choose_spec.1 (hinf i).choose_spec.2
  refine ⟨b, hbo, hbm, hbs, ?_⟩
  set bc := coarseBasis d c with hbcdef
  have hspec := splitBasisSpec_round4 (d := d) c
  have hcd : ∀ i, Disjoint (R i) (coarseRegion d c) := by
    intro i
    refine Set.disjoint_left.2 fun p hp hpc => ?_
    have h1 : p.1 < c := hRf i hp
    have h2 : c ≤ p.1 := hpc
    linarith
  set bf : ℕ → WhiteNoiseIndex d := fun k => b (e k).1 (e k).2 with hbfdef
  have hbfmem : ∀ k, bf k ∈ (coarseSub d c)ᗮ := fun k =>
    regionSub_le_orthogonal (hcd _) (hbm _ _)
  have hfam : Orthonormal ℝ (fun q : ι × ℕ => b q.1 q.2) := by
    rw [orthonormal_iff_ite]
    rintro ⟨i, k⟩ ⟨j, l⟩
    by_cases hij : i = j
    · subst hij
      have := (orthonormal_iff_ite.1 (hbo i)) k l
      simpa [Prod.mk.injEq] using this
    · have h0 := inner_regionSub_eq_zero (hdisj hij) (hbm i k) (hbm j l)
      rw [h0]
      simp [Prod.mk.injEq, hij]
  have hbf : Orthonormal ℝ bf := hfam.comp e e.injective
  have hcf : ∀ i j, ⟪bc i, bf j⟫ = 0 := fun i j =>
    Submodule.inner_right_of_mem_orthogonal (hspec.mem_c i) (hbfmem j)
  have horth := splitBasis_orthonormal hspec.orth_c hbf hcf
  refine ⟨hspec.orth_c, hspec.mem_c, hbfmem, horth, ?_⟩
  -- completeness by density
  have hbcs := coarse_complete_of_split hspec.mem_f hspec.complete
  have hsp : (Submodule.span ℝ (Set.range (splitBasis bc bf)))ᗮ = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro v hv
    have hvw : ∀ i, ⟪splitBasis bc bf i, v⟫ = 0 := fun i =>
      (Submodule.mem_orthogonal _ _).1 hv _ (Submodule.subset_span ⟨i, rfl⟩)
    have hvc : ∀ k, ⟪bc k, v⟫ = 0 := by
      intro k
      have := hvw (splitIndex.symm (0, k))
      rwa [splitBasis_coarse] at this
    have hvf : ∀ i l, ⟪b i l, v⟫ = 0 := by
      intro i l
      have := hvw (splitIndex.symm (1, e.symm (i, l)))
      simp only [splitBasis_fine, hbfdef, Equiv.apply_symm_apply] at this
      exact this
    have hc0 := ae_zero_of_mem_regionSub_orthogonal (measurableSet_coarseRegion c)
      (mem_orthogonal_of_complete hbcs hvc)
    have hi0 : ∀ᵐ p ∂(volume : Measure (ℝ × Space d)), ∀ i, p ∈ R i → v p = 0 :=
      ae_all_iff.2 fun i => ae_zero_of_mem_regionSub_orthogonal (hRm i)
        (mem_orthogonal_of_complete (hbs i) (hvf i))
    refine Lp.eq_zero_iff_ae_eq_zero.2 ?_
    filter_upwards [hc0, hi0] with p hp hpi
    by_cases hpc : c ≤ p.1
    · exact hp hpc
    · obtain ⟨i, hi⟩ := hcover p (not_le.1 hpc)
      exact hpi i hi
  intro x
  have h := (HilbertBasis.mkOfOrthogonalEqBot horth hsp).hasSum_repr x
  rw [HilbertBasis.coe_mkOfOrthogonalEqBot] at h
  simp only [HilbertBasis.repr_apply_apply, HilbertBasis.coe_mkOfOrthogonalEqBot] at h
  simpa only [real_inner_comm] using h

end PositiveQMetric

#print axioms PositiveQMetric.coarse_complete_of_split
#print axioms PositiveQMetric.splitBasis_orthonormal
#print axioms PositiveQMetric.exists_block_split_basis
