import PositiveQMetric.S09.BridgedBlockBasis
import PositiveQMetric.S09.BlockGeometry

/-!
# The spatial block decomposition of the fine noise at depth `K` (bridged, SV-09.1)

The fine half-space `{t < 2^{-K}}` is partitioned into
* for each dyadic cell `Q_z` of side `2^{-K}` in the ambient box `fineBlockBox d K M`, the block region
  `{0 < t < 2^{-K}} × Q_z`;
* the remainder `{t < 2^{-K}} ∩ ({t ≤ 0} ∪ {x ∉ ⋃_z Q_z})`.

This file proves the partition properties and the infinite orthonormal families, and fixes:
* `cellEnum d K M : ℕ ≃ CellIdx d K M × ℕ`;
* `cellBasis d K M i` (complete in the region subspace of block `i`);
* `cellFineBasis d K M`, the fine sequence of the split, with `SplitBasisSpec`;
* `blockMerge e : (ι → Coord) → Coord`, the fine coordinates from the block coordinates, measure
  preserving from `∏ stdP` to `stdP` (`measurePreserving_blockMerge`).
-/

noncomputable section

open MeasureTheory Set
open scoped RealInnerProductSpace NNReal ENNReal
open GaussianLQG PositiveQMetric.Bridges

namespace PositiveQMetric

variable {d : ℕ}

/-- The block index at depth `K`: the cells of the ambient box (`some z`) and the remainder. -/
abbrev CellIdx (d K M : ℕ) : Type := Option {z : Fin d → ℤ // z ∈ fineBlockBox d K M}

/-- The block regions. -/
def cellRegion (d K M : ℕ) : CellIdx d K M → Set (ℝ × Space d)
  | some z => {p | 0 < p.1} ∩ {p | p.1 < cutoffScale K} ∩ Prod.snd ⁻¹' armDyadicCell K z.1
  | none => {p | p.1 < cutoffScale K} ∩ ({p | p.1 ≤ 0} ∪
      ⋂ z ∈ (fineBlockBox d K M : Set (Fin d → ℤ)), Prod.snd ⁻¹' (armDyadicCell K z)ᶜ)

theorem cutoffScale_pos (K : ℕ) : 0 < cutoffScale K := Real.rpow_pos_of_pos two_pos _

theorem measurableSet_cellRegion (d K M : ℕ) (i : CellIdx d K M) :
    MeasurableSet (cellRegion d K M i) := by
  rcases i with _ | z
  · exact (measurableSet_lt measurable_fst measurable_const).inter
      ((measurableSet_le measurable_fst measurable_const).union
        (MeasurableSet.biInter (Finset.countable_toSet _) fun z _ =>
          measurable_snd (measurableSet_armDyadicCell K z).compl))
  · exact ((measurableSet_lt measurable_const measurable_fst).inter
      (measurableSet_lt measurable_fst measurable_const)).inter
      (measurable_snd (measurableSet_armDyadicCell K z.1))

theorem cellRegion_subset (d K M : ℕ) (i : CellIdx d K M) :
    cellRegion d K M i ⊆ {p | p.1 < cutoffScale K} := by
  rcases i with _ | z
  · exact fun p hp => hp.1
  · exact fun p hp => hp.1.2

theorem armDyadicCell_eq_of_mem {K : ℕ} {z z' : Fin d → ℤ} {x : Space d}
    (h : x ∈ armDyadicCell K z) (h' : x ∈ armDyadicCell K z') : z = z' := by
  rw [mem_armDyadicCell_iff] at h h'
  rw [← h, ← h']

theorem cellRegion_disjoint (d K M : ℕ) :
    Pairwise (Function.onFun Disjoint (cellRegion d K M)) := by
  rintro (_ | ⟨z, hz⟩) (_ | ⟨z', hz'⟩) hne
  · exact absurd rfl hne
  · refine Set.disjoint_left.2 fun p hp hp' => ?_
    rcases hp.2 with h | h
    · exact absurd (show (0 : ℝ) < p.1 from hp'.1.1) (not_lt.2 h)
    · exact (Set.mem_iInter₂.1 h z' hz') hp'.2
  · refine Set.disjoint_left.2 fun p hp hp' => ?_
    rcases hp'.2 with h | h
    · exact absurd (show (0 : ℝ) < p.1 from hp.1.1) (not_lt.2 h)
    · exact (Set.mem_iInter₂.1 h z hz) hp.2
  · refine Set.disjoint_left.2 fun p hp hp' => ?_
    apply hne
    have := armDyadicCell_eq_of_mem hp.2 hp'.2
    subst this
    rfl

theorem cellRegion_cover (d K M : ℕ) (p : ℝ × Space d) (hp : p.1 < cutoffScale K) :
    ∃ i, p ∈ cellRegion d K M i := by
  by_cases h : 0 < p.1 ∧ ∃ z ∈ fineBlockBox d K M, p.2 ∈ armDyadicCell K z
  · obtain ⟨h0, z, hz, hpz⟩ := h
    exact ⟨some ⟨z, hz⟩, ⟨⟨h0, hp⟩, hpz⟩⟩
  · refine ⟨none, hp, ?_⟩
    by_cases h0 : p.1 ≤ 0
    · exact Or.inl h0
    · refine Or.inr (Set.mem_iInter₂.2 fun z hz hpz => h ⟨not_le.1 h0, z, hz, hpz⟩)

/-! ### Infinite orthonormal families in every block -/

theorem remainder_family (d K M : ℕ) :
    ∃ u : ℕ → WhiteNoiseIndex d, Orthonormal ℝ u ∧
      ∀ l, u l ∈ regionSub d (cellRegion d K M none) := by
  refine ⟨fun i : ℕ => unitCellVec d (-(i : ℝ) - 1),
    orthonormal_unitCellVec (fun i : ℕ => -(i : ℝ) - 1) fun i j hij => ?_, fun l => ?_⟩
  · have : (1 : ℝ) ≤ |(i : ℝ) - j| := by
      rcases lt_or_gt_of_ne hij with h | h
      · have : (i : ℝ) + 1 ≤ j := by exact_mod_cast h
        rw [abs_sub_comm, abs_of_nonneg (by linarith)]
        linarith
      · have : (j : ℝ) + 1 ≤ i := by exact_mod_cast h
        rw [abs_of_nonneg (by linarith)]
        linarith
    show 1 ≤ |(-(i : ℝ) - 1) - (-(j : ℝ) - 1)|
    rw [show (-(i : ℝ) - 1) - (-(j : ℝ) - 1) = (j : ℝ) - i by ring, abs_sub_comm]
    exact this
  · refine Submodule.smul_mem _ _ (indicator_mem_regionSub _ _ fun p hp => ?_)
    have h2 := hp.1.2
    have hl : (0 : ℝ) ≤ l := Nat.cast_nonneg l
    have hc := cutoffScale_pos K
    exact ⟨by show p.1 < cutoffScale K; linarith, Or.inl (by show p.1 ≤ 0; linarith)⟩

/-- The center of a dyadic cell. -/
def cellCenter (K : ℕ) (z : Fin d → ℤ) : Space d :=
  WithLp.toLp 2 (fun i => rscale K * ((z i : ℝ) + 1 / 2))

theorem ball_subset_armDyadicCell (K : ℕ) (z : Fin d → ℤ) :
    Metric.ball (cellCenter K z) (rscale K / 2) ⊆ armDyadicCell K z := by
  intro x hx
  rw [Metric.mem_ball, dist_eq_norm] at hx
  intro i
  have h := PiLp.norm_apply_le (x - cellCenter K z) i
  have hi : (x - cellCenter K z) i = x.ofLp i - rscale K * ((z i : ℝ) + 1 / 2) := rfl
  rw [hi, Real.norm_eq_abs] at h
  have h2 := lt_of_le_of_lt h hx
  rw [abs_lt] at h2
  constructor <;> nlinarith [h2.1, h2.2]

theorem cell_family (d K M : ℕ) (z : {z : Fin d → ℤ // z ∈ fineBlockBox d K M}) :
    ∃ u : ℕ → WhiteNoiseIndex d, Orthonormal ℝ u ∧
      ∀ l, u l ∈ regionSub d (cellRegion d K M (some z)) := by
  set c := cutoffScale K with hcdef
  have hc : 0 < c := cutoffScale_pos K
  set B := Metric.ball (cellCenter K z.1) (rscale K / 2) with hB
  have hBpos : 0 < volume B := Metric.measure_ball_pos _ _ (by
    have := rscale_pos K
    linarith)
  have hBfin : volume B ≠ ⊤ := measure_ball_lt_top.ne
  let a : ℕ → ℝ := fun l => c / 2 ^ (l + 2)
  let S : ℕ → Set (ℝ × Space d) := fun l => Ioc (a l) (2 * a l) ×ˢ B
  have hSm : ∀ l, MeasurableSet (S l) := fun l =>
    measurableSet_Ioc.prod Metric.isOpen_ball.measurableSet
  have ha : ∀ l, 0 < a l := fun l => div_pos hc (pow_pos two_pos _)
  have hSvol : ∀ l, volume (S l) = ENNReal.ofReal (a l) * volume B := by
    intro l
    simp only [S]
    rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioc]
    congr 2
    ring
  have hSv : ∀ l, volume (S l) ≠ ⊤ := fun l => by
    rw [hSvol]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top hBfin
  have hSpos : ∀ l, 0 < volume.real (S l) := fun l => by
    rw [measureReal_def, hSvol]
    exact ENNReal.toReal_pos (mul_ne_zero (ENNReal.ofReal_pos.2 (ha l)).ne' hBpos.ne')
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hBfin)
  have ha2 : ∀ l, 2 * a (l + 1) = a l := fun l => by
    simp only [a, pow_succ]
    field_simp
  have hamono : ∀ l l', l < l' → 2 * a l' ≤ a l := by
    intro l l' h
    induction h with
    | refl => exact (ha2 l).le
    | step _ ih =>
      rename_i m _
      have := ha2 m
      have := ha m
      change 2 * a (m + 1) ≤ a l
      linarith
  have hdisj : Pairwise (Function.onFun Disjoint S) := by
    intro l l' hll'
    refine Set.disjoint_left.2 fun p hp hp' => ?_
    have h1 := hp.1
    have h2 := hp'.1
    rcases lt_or_gt_of_ne hll' with h | h
    · have := hamono l l' h
      exact absurd (lt_of_lt_of_le h1.1 (h2.2.trans this)) (lt_irrefl _)
    · have := hamono l' l h
      exact absurd (lt_of_lt_of_le h2.1 (h1.2.trans this)) (lt_irrefl _)
  refine ⟨fun l => normIndicator (hSm l) (hSv l), orthonormal_normIndicator hSm hSv hSpos hdisj,
    fun l => normIndicator_mem_regionSub _ _ fun p hp => ?_⟩
  have h1 := hp.1
  have h2 : p.2 ∈ B := hp.2
  refine ⟨⟨lt_trans (ha l) h1.1, ?_⟩, ball_subset_armDyadicCell K z.1 h2⟩
  show p.1 < c
  have : 2 * a l < c := by
    simp only [a]
    rw [mul_div_assoc', div_lt_iff₀ (pow_pos two_pos _)]
    have : (2 : ℝ) < 2 ^ (l + 2) := by
      calc (2 : ℝ) = 2 ^ 1 := by norm_num
        _ < 2 ^ (l + 2) := pow_lt_pow_right₀ (by norm_num) (by omega)
    nlinarith
  linarith [h1.2]

theorem block_family (d K M : ℕ) (i : CellIdx d K M) :
    ∃ u : ℕ → WhiteNoiseIndex d, Orthonormal ℝ u ∧
      ∀ l, u l ∈ regionSub d (cellRegion d K M i) := by
  rcases i with _ | z
  · exact remainder_family d K M
  · exact cell_family d K M z

/-! ### The cell basis -/

/-- A fixed enumeration of the block coordinates. -/
def cellEnum (d K M : ℕ) : ℕ ≃ CellIdx d K M × ℕ :=
  Classical.choice (nonempty_equiv_of_countable)

theorem exists_cell_basis (d K M : ℕ) :
    ∃ b : CellIdx d K M → ℕ → WhiteNoiseIndex d, (∀ i, Orthonormal ℝ (b i)) ∧
      (∀ i l, b i l ∈ regionSub d (cellRegion d K M i)) ∧
      (∀ i, ∀ x ∈ regionSub d (cellRegion d K M i), HasSum (fun l => ⟪x, b i l⟫ • b i l) x) ∧
      SplitBasisSpec (cutoffScale K) (coarseBasis d (cutoffScale K))
        (fun k => b (cellEnum d K M k).1 (cellEnum d K M k).2) :=
  exists_block_split_basis (cutoffScale K) (cellRegion d K M) (measurableSet_cellRegion d K M)
    (cellRegion_subset d K M) (cellRegion_disjoint d K M) (cellRegion_cover d K M)
    (block_family d K M) (cellEnum d K M)

/-- The fixed complete orthonormal sequence of each block. -/
def cellBasis (d K M : ℕ) : CellIdx d K M → ℕ → WhiteNoiseIndex d :=
  Classical.choose (exists_cell_basis d K M)

theorem cellBasis_spec (d K M : ℕ) :
    (∀ i, Orthonormal ℝ (cellBasis d K M i)) ∧
      (∀ i l, cellBasis d K M i l ∈ regionSub d (cellRegion d K M i)) ∧
      (∀ i, ∀ x ∈ regionSub d (cellRegion d K M i),
        HasSum (fun l => ⟪x, cellBasis d K M i l⟫ • cellBasis d K M i l) x) ∧
      SplitBasisSpec (cutoffScale K) (coarseBasis d (cutoffScale K))
        (fun k => cellBasis d K M (cellEnum d K M k).1 (cellEnum d K M k).2) :=
  Classical.choose_spec (exists_cell_basis d K M)

/-- The fine sequence of the cell split: the concatenation of the block sequences. -/
def cellFineBasis (d K M : ℕ) (k : ℕ) : WhiteNoiseIndex d :=
  cellBasis d K M (cellEnum d K M k).1 (cellEnum d K M k).2

/-! ### Fine coordinates from block coordinates -/

/-- The fine coordinates assembled from the block coordinates along an enumeration. -/
def blockMerge {ι : Type} (e : ℕ ≃ ι × ℕ) (z : ι → Coord) : Coord := fun k => z (e k).1 (e k).2

theorem measurable_blockMerge {ι : Type} (e : ℕ ≃ ι × ℕ) : Measurable (blockMerge e) :=
  measurable_pi_iff.2 fun _ => (measurable_pi_apply _).comp (measurable_pi_apply _)

/-- **The block coordinates are independent standard Gaussian sequences.** -/
theorem measurePreserving_blockMerge {ι : Type} [Fintype ι] (e : ℕ ≃ ι × ℕ) :
    MeasurePreserving (blockMerge e) (Measure.pi fun _ : ι => stdP) stdP := by
  have h1 : MeasurePreserving (MeasurableEquiv.curry ι ℕ ℝ).symm
      (Measure.infinitePi fun _ : ι => stdP)
      (Measure.infinitePi fun _ : ι × ℕ => ProbabilityTheory.gaussianReal 0 1) :=
    ⟨(MeasurableEquiv.curry ι ℕ ℝ).symm.measurable,
      Measure.infinitePi_map_curry_symm (fun (_ : ι) (_ : ℕ) => ProbabilityTheory.gaussianReal 0 1)⟩
  have h2 : MeasurePreserving (MeasurableEquiv.piCongrLeft (fun _ : ℕ => ℝ) e.symm)
      (Measure.infinitePi fun _ : ι × ℕ => ProbabilityTheory.gaussianReal 0 1) stdP :=
    ⟨(MeasurableEquiv.piCongrLeft _ _).measurable,
      Measure.infinitePi_map_piCongrLeft (fun _ : ℕ => ProbabilityTheory.gaussianReal 0 1) e.symm⟩
  have h := h2.comp h1
  have hfun : (⇑(MeasurableEquiv.piCongrLeft (fun _ : ℕ => ℝ) e.symm) ∘
      ⇑(MeasurableEquiv.curry ι ℕ ℝ).symm) = blockMerge e := by
    funext z k
    simp only [Function.comp_apply]
    conv_lhs => rw [← e.symm_apply_apply k]
    rw [MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply_apply]
    rfl
  rw [hfun, Measure.infinitePi_eq_pi] at h
  exact h

end PositiveQMetric

#print axioms PositiveQMetric.cellRegion_disjoint
#print axioms PositiveQMetric.cell_family
#print axioms PositiveQMetric.exists_cell_basis
#print axioms PositiveQMetric.measurePreserving_blockMerge
