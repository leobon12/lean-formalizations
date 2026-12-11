import PositiveQMetric.S09.BridgedActual

/-!
# The coarse × fine split of SV-09.1: an adapted complete orthonormal sequence (bridged)

For a cutoff scale `c` (in SV-09.1, `c = 2^{-K}`) the white-noise index space `L²(ℝ × ℝ^d)` splits
orthogonally into the coarse subspace `coarseSub d c` (the closed span of the indicators of the
finite-measure subsets of `{t ≥ c}`, i.e. `L²({t ≥ c})`) and its orthogonal complement. This file
proves:

* `bandVec_mem_coarseSub_orthogonal`: a band vector on `(a, c)` is orthogonal to the coarse
  subspace; hence (`sharpKernelMap_sub_mem_orthogonal`) for `K ≤ n` the fine increment
  `g_{n,z} - g_{K,z}` of the sharp kernels is orthogonal to the coarse subspace at `c = 2^{-K}`;
* `exists_subspace_basis`: a closed subspace of the white-noise index space containing an infinite
  orthonormal sequence has a complete orthonormal sequence indexed by `ℕ`;
* `exists_split_basis`: an orthonormal sequence `bc` complete in the coarse subspace, an
  orthonormal sequence `bf` complete in its orthogonal complement, and the combined sequence
  `splitBasis bc bf` (indexed through `splitIndex : ℕ ≃ Fin 2 × ℕ`), orthonormal and complete in
  the whole space (`HasCoordExpansion`).
-/

noncomputable section

open MeasureTheory Set
open scoped RealInnerProductSpace NNReal
open PositiveQMetric.Bridges

namespace PositiveQMetric

variable {d : ℕ}

/-! ### The coarse subspace -/

/-- The coarse region `{(t, x) : c ≤ t}` of the white-noise base space. -/
def coarseRegion (d : ℕ) (c : ℝ) : Set (ℝ × Space d) := {p | c ≤ p.1}

/-- The indicators of the finite-measure measurable subsets of the coarse region. -/
def coarseGen (d : ℕ) (c : ℝ) : Set (WhiteNoiseIndex d) :=
  {u | ∃ (S : Set (ℝ × Space d)) (hS : MeasurableSet S) (hSv : volume S ≠ ⊤),
    S ⊆ coarseRegion d c ∧ u = indicatorConstLp 2 hS hSv (1 : ℝ)}

/-- The coarse noise subspace `L²({t ≥ c})`: the closed span of the coarse indicators. -/
def coarseSub (d : ℕ) (c : ℝ) : Submodule ℝ (WhiteNoiseIndex d) :=
  (Submodule.span ℝ (coarseGen d c)).topologicalClosure

theorem isClosed_coarseSub (c : ℝ) : IsClosed (coarseSub d c : Set (WhiteNoiseIndex d)) :=
  Submodule.isClosed_topologicalClosure _

/-- A vector vanishing almost everywhere on the coarse region is orthogonal to the coarse
subspace. -/
theorem mem_coarseSub_orthogonal {c : ℝ} {v : WhiteNoiseIndex d}
    (hv : ∀ᵐ p ∂(volume : Measure (ℝ × Space d)), c ≤ p.1 → v p = 0) :
    v ∈ (coarseSub d c)ᗮ := by
  rw [coarseSub, Submodule.orthogonal_closure, Submodule.mem_orthogonal]
  intro u hu
  induction hu using Submodule.span_induction with
  | mem u hu =>
    obtain ⟨S, hS, hSv, hSc, rfl⟩ := hu
    rw [L2.inner_indicatorConstLp_one]
    refine setIntegral_eq_zero_of_ae_eq_zero ?_
    filter_upwards [hv] with p hp hpS
    exact hp (hSc hpS)
  | zero => simp
  | add x y _ _ hx hy => rw [inner_add_left, hx, hy, add_zero]
  | smul a x _ hx => rw [real_inner_smul_left, hx, mul_zero]

/-- A band vector on `(a, c)` is orthogonal to the coarse subspace at `c`. -/
theorem bandVec_mem_coarseSub_orthogonal (K : NoiseKernel d) {a : ℝ} (ha : 0 < a) (c : ℝ)
    (z : Space d) : HigherDimLFPP.bandVec K.1 a c z ∈ (coarseSub d c)ᗮ := by
  apply mem_coarseSub_orthogonal
  filter_upwards [HigherDimLFPP.coeFn_bandVec K.2 ha c z] with p hp hpc
  rw [hp, HigherDimLFPP.bandKernel, Set.indicator_of_notMem]
  exact fun h => absurd h.2 (not_lt.2 hpc)

theorem sharpKernelMap_eq_bandVec (K : NoiseKernel d) (k : ℕ) (z : Space d) :
    sharpKernelMap K k z = HigherDimLFPP.bandVec K.1 ((2 : ℝ) ^ (-(k : ℝ))) 1 z := by
  rw [sharpKernelMap_apply, bandVector_eq_bandVec]
  have : ((dyadicScale (k : ℝ≥0)).1 : ℝ) = (2 : ℝ) ^ (-(k : ℝ)) := by
    simp [dyadicScale]
  rw [this]

/-- **The fine increments are orthogonal to the coarse subspace.** For `K ≤ n`,
`g_{n,z} - g_{K,z} = k_{2^{-n}, 2^{-K}, z}` is orthogonal to `L²({t ≥ 2^{-K}})`. -/
theorem sharpKernelMap_sub_mem_orthogonal (Kn : NoiseKernel d) {K n : ℕ} (hKn : K ≤ n)
    (z : Space d) :
    sharpKernelMap Kn n z - sharpKernelMap Kn K z ∈ (coarseSub d ((2 : ℝ) ^ (-(K : ℝ))))ᗮ := by
  have hpos : (0 : ℝ) < (2 : ℝ) ^ (-(n : ℝ)) := Real.rpow_pos_of_pos two_pos _
  have hle : (2 : ℝ) ^ (-(n : ℝ)) ≤ (2 : ℝ) ^ (-(K : ℝ)) :=
    Real.rpow_le_rpow_of_exponent_le one_le_two (neg_le_neg (by exact_mod_cast hKn))
  have hle1 : (2 : ℝ) ^ (-(K : ℝ)) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos one_le_two (neg_nonpos.2 (Nat.cast_nonneg K))
  rw [sharpKernelMap_eq_bandVec, sharpKernelMap_eq_bandVec,
    ← HigherDimLFPP.bandVec_add Kn.2 hpos hle hle1 z, add_sub_cancel_right]
  exact bandVec_mem_coarseSub_orthogonal Kn hpos _ z

/-! ### Unit cells: infinite orthonormal families on both sides -/

/-- The unit cell `(l, l+1] × B(0,1)`. -/
def unitCell (d : ℕ) (l : ℝ) : Set (ℝ × Space d) := Ioc l (l + 1) ×ˢ Metric.ball (0 : Space d) 1

theorem measurableSet_unitCell (l : ℝ) : MeasurableSet (unitCell d l) :=
  measurableSet_Ioc.prod Metric.isOpen_ball.measurableSet

theorem volume_unitCell (l : ℝ) :
    volume (unitCell d l) = volume (Metric.ball (0 : Space d) 1) := by
  rw [unitCell, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioc]
  simp

theorem volume_unitCell_ne_top (l : ℝ) : volume (unitCell d l) ≠ ⊤ := by
  rw [volume_unitCell]
  exact measure_ball_lt_top.ne

theorem unitCell_inter_eq_empty {l l' : ℝ} (h : 1 ≤ |l - l'|) :
    unitCell d l ∩ unitCell d l' = ∅ := by
  ext x
  simp only [unitCell, mem_inter_iff, mem_prod, mem_Ioc, mem_empty_iff_false, iff_false]
  rintro ⟨⟨⟨h1, h2⟩, -⟩, ⟨⟨h3, h4⟩, -⟩⟩
  rcases le_abs'.1 h with h | h <;> linarith

/-- The normalized indicator of a unit cell. -/
def unitCellVec (d : ℕ) (l : ℝ) : WhiteNoiseIndex d :=
  (Real.sqrt (coordBallVol d))⁻¹ •
    indicatorConstLp 2 (measurableSet_unitCell l) (volume_unitCell_ne_top l) (1 : ℝ)

theorem orthonormal_unitCellVec (l : ℕ → ℝ) (hl : ∀ i j, i ≠ j → 1 ≤ |l i - l j|) :
    Orthonormal ℝ (fun i => unitCellVec d (l i)) := by
  rw [orthonormal_iff_ite]
  intro i j
  have hc := coordBallVol_pos (d := d)
  simp only [unitCellVec]
  rw [real_inner_smul_left, real_inner_smul_right,
    L2.inner_indicatorConstLp_indicatorConstLp (measurableSet_unitCell (l i))
      (measurableSet_unitCell (l j)) (volume_unitCell_ne_top (l i)) (volume_unitCell_ne_top (l j))]
  have h11 : (inner ℝ (1 : ℝ) (1 : ℝ)) = 1 := by simp
  rw [h11, smul_eq_mul, mul_one]
  by_cases hij : i = j
  · subst hij
    simp only [↓reduceIte]
    rw [inter_self, measureReal_def, volume_unitCell]
    change (Real.sqrt (coordBallVol d))⁻¹ * ((Real.sqrt (coordBallVol d))⁻¹ * coordBallVol d) = 1
    rw [← mul_assoc, ← mul_inv, Real.mul_self_sqrt hc.le, inv_mul_cancel₀ hc.ne']
  · simp only [hij, ↓reduceIte]
    rw [unitCell_inter_eq_empty (hl i j hij), measureReal_empty, mul_zero, mul_zero]

/-- The coarse cells `(c + i, c + i + 1] × B(0,1)`. -/
theorem orthonormal_coarseCells (c : ℝ) :
    Orthonormal ℝ (fun i : ℕ => unitCellVec d (c + i)) := by
  refine orthonormal_unitCellVec (fun i : ℕ => c + i) fun i j hij => ?_
  have : (1 : ℝ) ≤ |(i : ℝ) - j| := by
    rcases lt_or_gt_of_ne hij with h | h
    · have : (i : ℝ) + 1 ≤ j := by exact_mod_cast h
      rw [abs_sub_comm, abs_of_nonneg (by linarith)]
      linarith
    · have : (j : ℝ) + 1 ≤ i := by exact_mod_cast h
      rw [abs_of_nonneg (by linarith)]
      linarith
  simpa [add_sub_add_left_eq_sub] using this

/-- The fine cells `(c - i - 2, c - i - 1] × B(0,1)`. -/
theorem orthonormal_fineCells (c : ℝ) :
    Orthonormal ℝ (fun i : ℕ => unitCellVec d (c - i - 2)) := by
  refine orthonormal_unitCellVec (fun i : ℕ => c - i - 2) fun i j hij => ?_
  have : (1 : ℝ) ≤ |(i : ℝ) - j| := by
    rcases lt_or_gt_of_ne hij with h | h
    · have : (i : ℝ) + 1 ≤ j := by exact_mod_cast h
      rw [abs_sub_comm, abs_of_nonneg (by linarith)]
      linarith
    · have : (j : ℝ) + 1 ≤ i := by exact_mod_cast h
      rw [abs_of_nonneg (by linarith)]
      linarith
  show 1 ≤ |(c - i - 2) - (c - j - 2)|
  rw [show (c - i - 2) - (c - j - 2) = (j : ℝ) - i by ring, abs_sub_comm]
  exact this

theorem coarseCell_mem (c : ℝ) (i : ℕ) : unitCellVec d (c + i) ∈ coarseSub d c := by
  refine Submodule.smul_mem _ _ (Submodule.le_topologicalClosure _ (Submodule.subset_span ?_))
  refine ⟨_, measurableSet_unitCell (c + i), volume_unitCell_ne_top (c + i), fun p hp => ?_, rfl⟩
  have h1 := hp.1.1
  change c ≤ p.1
  have : (0 : ℝ) ≤ i := Nat.cast_nonneg i
  linarith

theorem fineCell_mem (c : ℝ) (i : ℕ) : unitCellVec d (c - i - 2) ∈ (coarseSub d c)ᗮ := by
  refine Submodule.smul_mem _ _ (mem_coarseSub_orthogonal ?_)
  have h : ⇑(indicatorConstLp 2 (measurableSet_unitCell (d := d) (c - i - 2))
      (volume_unitCell_ne_top (c - i - 2)) (1 : ℝ)) =ᵐ[volume]
      (unitCell d (c - i - 2)).indicator (fun _ => (1 : ℝ)) := indicatorConstLp_coeFn
  filter_upwards [h] with p hp hpc
  rw [hp]
  refine Set.indicator_of_notMem (fun hmem => ?_) _
  have h2 := hmem.1.2
  have : (0 : ℝ) ≤ i := Nat.cast_nonneg i
  linarith

/-! ### Complete orthonormal sequences of the two subspaces -/

/-- A closed subspace of the white-noise index space containing an infinite orthonormal sequence
has an orthonormal sequence, indexed by `ℕ`, in which every vector of the subspace expands. -/
theorem exists_subspace_basis (U : Submodule ℝ (WhiteNoiseIndex d))
    (hU : IsClosed (U : Set (WhiteNoiseIndex d)))
    (u : ℕ → WhiteNoiseIndex d) (hu : Orthonormal ℝ u) (huU : ∀ i, u i ∈ U) :
    ∃ b : ℕ → WhiteNoiseIndex d, Orthonormal ℝ b ∧ (∀ i, b i ∈ U) ∧
      ∀ x ∈ U, HasSum (fun i => ⟪x, b i⟫ • b i) x := by
  classical
  have : CompleteSpace U := hU.completeSpace_coe
  let u' : ℕ → U := fun i => ⟨u i, huU i⟩
  have hu' : Orthonormal ℝ u' := by
    rw [orthonormal_iff_ite] at hu ⊢
    intro i j
    rw [Submodule.coe_inner]
    exact hu i j
  have hinj : Function.Injective u' := hu'.linearIndependent.injective
  have hs : Orthonormal ℝ (Subtype.val : range u' → U) := (orthonormal_subtype_range hinj).2 hu'
  obtain ⟨w, B, hsw, hB⟩ := hs.exists_hilbertBasis_extension
  have hBo : Orthonormal ℝ (fun i : w => ((B i : U) : WhiteNoiseIndex d)) := by
    have h := B.orthonormal
    rw [orthonormal_iff_ite] at h ⊢
    intro i j
    rw [← Submodule.coe_inner]
    exact h i j
  have hcount : Countable w := QuantumZipper.GFFExist.gs_countable_of_orthonormal hBo
  have hinf : Infinite w := ((infinite_range_of_injective hinj).mono hsw).to_subtype
  obtain ⟨hden⟩ := nonempty_denumerable w
  let e : w ≃ ℕ := Denumerable.eqv w
  refine ⟨fun i => ((B (e.symm i) : U) : WhiteNoiseIndex d), hBo.comp _ e.symm.injective,
    fun i => (B (e.symm i)).2, fun x hx => ?_⟩
  have h := (e.symm.hasSum_iff (f := fun i => B.repr ⟨x, hx⟩ i • B i)).2
    (B.hasSum_repr ⟨x, hx⟩)
  have h2 := h.mapL U.subtypeL
  simp only [Function.comp_def, HilbertBasis.repr_apply_apply, Submodule.subtypeL_apply,
    Submodule.coe_smul, Submodule.coe_inner] at h2
  simpa only [real_inner_comm] using h2

/-- The index splitting `ℕ ⊕ ℕ ≃ Fin 2 × ℕ` (`inl k ↦ (0, k)`, `inr k ↦ (1, k)`). -/
def sumFinTwoEquiv : ℕ ⊕ ℕ ≃ Fin 2 × ℕ where
  toFun := Sum.elim (fun k => (0, k)) (fun k => (1, k))
  invFun p := if p.1 = 0 then Sum.inl p.2 else Sum.inr p.2
  left_inv := by
    rintro (k | k) <;> simp
  right_inv := by
    rintro ⟨b, k⟩
    fin_cases b <;> simp

/-- The fixed enumeration `ℕ ≃ Fin 2 × ℕ` of coarse (`0`) and fine (`1`) coordinates. -/
def splitIndex : ℕ ≃ Fin 2 × ℕ := Equiv.natSumNatEquivNat.symm.trans sumFinTwoEquiv

/-- The combined sequence: coordinate `i` is the coarse vector `bc k` if `splitIndex i = (0, k)`
and the fine vector `bf k` if `splitIndex i = (1, k)`. -/
def splitBasis (bc bf : ℕ → WhiteNoiseIndex d) (i : ℕ) : WhiteNoiseIndex d :=
  ![bc, bf] (splitIndex i).1 (splitIndex i).2

/-- **The adapted complete orthonormal sequence.** If `bc` is orthonormal and complete in a closed
subspace `U` and `bf` orthonormal and complete in `Uᗮ`, the combined sequence is orthonormal and
complete in the white-noise index space. -/
theorem splitBasis_orthonormal_complete (U : Submodule ℝ (WhiteNoiseIndex d))
    (hU : IsClosed (U : Set (WhiteNoiseIndex d)))
    {bc bf : ℕ → WhiteNoiseIndex d} (hbc : Orthonormal ℝ bc) (hbcU : ∀ i, bc i ∈ U)
    (hbcs : ∀ x ∈ U, HasSum (fun i => ⟪x, bc i⟫ • bc i) x)
    (hbf : Orthonormal ℝ bf) (hbfU : ∀ i, bf i ∈ Uᗮ)
    (hbfs : ∀ x ∈ Uᗮ, HasSum (fun i => ⟪x, bf i⟫ • bf i) x) :
    Orthonormal ℝ (splitBasis bc bf) ∧ HasCoordExpansion (splitBasis bc bf) := by
  have : CompleteSpace U := hU.completeSpace_coe
  let w' : ℕ ⊕ ℕ → WhiteNoiseIndex d := Sum.elim bc bf
  have hw'p : ∀ p : Fin 2 × ℕ, ![bc, bf] p.1 p.2 = w' (sumFinTwoEquiv.symm p) := by
    rintro ⟨b, k⟩
    fin_cases b <;> simp [w', sumFinTwoEquiv]
  have hw'e : ∀ i, splitBasis bc bf i = w' (sumFinTwoEquiv.symm (splitIndex i)) :=
    fun i => hw'p (splitIndex i)
  have hw' : Orthonormal ℝ w' := by
    rw [orthonormal_iff_ite] at hbc hbf ⊢
    rintro (i | i) (j | j)
    · simpa [w'] using hbc i j
    · simp [w', Submodule.inner_right_of_mem_orthogonal (hbcU i) (hbfU j)]
    · simp [w', Submodule.inner_left_of_mem_orthogonal (hbcU j) (hbfU i)]
    · simpa [w'] using hbf i j
  have hfun : splitBasis bc bf = w' ∘ (splitIndex.trans sumFinTwoEquiv.symm) := by
    funext i
    exact hw'e i
  rw [hfun]
  refine ⟨hw'.comp _ (Equiv.injective _), fun x => ?_⟩
  obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.exists_add_mem_mem_orthogonal (K := U) x
  have hsum : HasSum (fun s : ℕ ⊕ ℕ => ⟪y + z, w' s⟫ • w' s) (y + z) := by
    refine HasSum.sum ?_ ?_
    · have h := hbcs y hy
      refine h.congr_fun fun k => ?_
      simp only [Function.comp_apply, w', Sum.elim_inl]
      rw [inner_add_left, Submodule.inner_left_of_mem_orthogonal (hbcU k) hz, add_zero]
    · have h := hbfs z hz
      refine h.congr_fun fun k => ?_
      simp only [Function.comp_apply, w', Sum.elim_inr]
      rw [inner_add_left, Submodule.inner_right_of_mem_orthogonal hy (hbfU k), zero_add]
  exact ((splitIndex.trans sumFinTwoEquiv.symm).hasSum_iff
    (f := fun s : ℕ ⊕ ℕ => ⟪y + z, w' s⟫ • w' s)).2 hsum

/-- **The split basis at a cutoff `c`.** There are orthonormal sequences `bc`, complete in the
coarse subspace `L²({t ≥ c})`, and `bf`, complete in its orthogonal complement. -/
theorem exists_split_basis (c : ℝ) :
    ∃ bc bf : ℕ → WhiteNoiseIndex d,
      Orthonormal ℝ bc ∧ (∀ i, bc i ∈ coarseSub d c) ∧
      Orthonormal ℝ bf ∧ (∀ i, bf i ∈ (coarseSub d c)ᗮ) ∧
      Orthonormal ℝ (splitBasis bc bf) ∧ HasCoordExpansion (splitBasis bc bf) := by
  obtain ⟨bc, hbc, hbcU, hbcs⟩ := exists_subspace_basis (coarseSub d c) (isClosed_coarseSub c)
    _ (orthonormal_coarseCells c) (coarseCell_mem c)
  obtain ⟨bf, hbf, hbfU, hbfs⟩ := exists_subspace_basis (coarseSub d c)ᗮ
    (Submodule.isClosed_orthogonal _) _ (orthonormal_fineCells c) (fineCell_mem c)
  exact ⟨bc, bf, hbc, hbcU, hbf, hbfU, splitBasis_orthonormal_complete (coarseSub d c)
    (isClosed_coarseSub c) hbc hbcU hbcs hbf hbfU hbfs⟩

/-- The fixed coarse sequence at cutoff `c`. -/
def coarseBasis (d : ℕ) (c : ℝ) : ℕ → WhiteNoiseIndex d :=
  Classical.choose (exists_split_basis (d := d) c)

/-- The fixed fine sequence at cutoff `c`. -/
def fineBasis (d : ℕ) (c : ℝ) : ℕ → WhiteNoiseIndex d :=
  Classical.choose (Classical.choose_spec (exists_split_basis (d := d) c))

theorem coarseBasis_spec (c : ℝ) :
    Orthonormal ℝ (coarseBasis d c) ∧ (∀ i, coarseBasis d c i ∈ coarseSub d c) ∧
      Orthonormal ℝ (fineBasis d c) ∧ (∀ i, fineBasis d c i ∈ (coarseSub d c)ᗮ) ∧
      Orthonormal ℝ (splitBasis (coarseBasis d c) (fineBasis d c)) ∧
      HasCoordExpansion (splitBasis (coarseBasis d c) (fineBasis d c)) :=
  Classical.choose_spec (Classical.choose_spec (exists_split_basis (d := d) c))

end PositiveQMetric
