import ParameterizedWalk.Revised.HausdorffBalls
import ParameterizedWalk.Frozen.CoversWithZeroPerimeter
import ParameterizedWalk.Frozen.ShapeCondition
import ParameterizedWalk.Frozen.VolumeCondition
import ParameterizedWalk.Glue.VolumeConditionLimit
import ParameterizedWalk.Walk.ReferenceGraph
import Mathlib.Analysis.Convex.Measure

/-!
# The conditions on the tilings in their printed form (Definitions 1.1, 1.6, 1.7)

Support for `ParameterizedWalk/Paper/S1.lean` (packet PW2-M1):

* `ZeroPerimeterPrinted T`: condition 2 of Definition 1.1, (1.10), as printed: a sequence `(x_j, r_j)_{j ≥ 1}` with radii
  `r_j > 0`; `zeroPerimeterPrinted_iff`: equivalent, for `d ≥ 2`, to the frozen `ZeroPerimeterAtInfinity`, whose families
  are padded with radius `0` (so that they may be finite or empty). The direction "frozen ⇒ printed" replaces the padding
  balls by small balls around a point with no vertex nearby (`exists_ball_forall_pos_notMem`), whose tilde regions are
  empty;
* `finite_of_le_volume_cell`: a bounded tiling whose cells have volume at least `c > 0` is finite (the cells have disjoint
  interiors), used for the clause "all but finitely many of the graphs `G_n` are finite" of Definition 1.7;
* `minCellVolume_pos_of_finite`: on a finite tiling the minimal cell volume is positive;
* `isBounded_starCell`: the star cells `Q_v` of a tiling with bounded union of cells are bounded.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory Set Metric Filter
open scoped ENNReal NNReal Topology

open BouRabeeGwynne

namespace ParameterizedWalk.Revised

variable {d : ℕ}

/-! ## Condition 2 of Definition 1.1 -/

/-- **Condition 2 of Definition 1.1, (1.10), as printed**: for every `ε > 0` there are pairs `(x_j, r_j)_{j ≥ 1}`, `r_j > 0`,
with `X ⊆ ⋃_j B_{r_j/2}(x_j)` and `∑_j Vol_d(\widetilde{B_{r_j}(x_j)} ∪ B_{r_j}(x_j))/r_j ≤ ε`, where `X` is the singularity
set (1.9) and `\widetilde{B} = Q_{V ∩ B}` is the tilde region (1.8) (`tildeRegion`). -/
def ZeroPerimeterPrinted (T : OrthogonalTiling d) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ (x : ℕ → Euc d) (r : ℕ → ℝ), (∀ j, 0 < r j) ∧ singularSet T ⊆ ⋃ j, ball (x j) (r j / 2) ∧
    ∑' j, volume (tildeRegion T (ball (x j) (r j)) ∪ ball (x j) (r j)) / ENNReal.ofReal (r j) ≤ ENNReal.ofReal ε

/-- The tilde region of a set containing no vertex is empty. -/
lemma tildeRegion_eq_empty {T : OrthogonalTiling d} {B : Set (Euc d)} (hB : ∀ v, T.pos v ∉ B) :
    tildeRegion T B = ∅ := by
  ext y
  simp only [tildeRegion, starRegion, mem_iUnion, exists_prop, mem_empty_iff_false, iff_false, not_exists, not_and]
  intro v hv
  exact absurd hv (hB v)

/-- There is a ball containing no vertex (`d ≥ 1`): a small ball inside the interior of a cell, away from its vertex. -/
theorem exists_ball_forall_pos_notMem (hd : 1 ≤ d) (T : OrthogonalTiling d) :
    ∃ (x₀ : Euc d) (ρ₀ : ℝ), 0 < ρ₀ ∧ ∀ v, T.pos v ∉ ball x₀ ρ₀ := by
  by_cases hV : Nonempty T.V
  · obtain ⟨v⟩ := hV
    obtain ⟨ρ, hρ, hball⟩ := Metric.isOpen_iff.1 isOpen_interior _ (T.pos_mem_interior v)
    have hnt : Nontrivial (Euc d) :=
      Module.nontrivial_of_finrank_pos (R := ℝ) (by rw [finrank_euclideanSpace_fin]; omega)
    obtain ⟨e, he⟩ := exists_ne (0 : Euc d)
    have hepos : 0 < ‖e‖ := norm_pos_iff.2 he
    set y : Euc d := T.pos v + (ρ / (2 * ‖e‖)) • e with hy
    have hdist : dist y (T.pos v) = ρ / 2 := by
      rw [hy, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
        abs_of_pos (by positivity)]
      field_simp
    refine ⟨y, ρ / 4, by positivity, fun w hw => ?_⟩
    have hwv : T.pos w ∈ interior (T.cell v).carrier := by
      refine hball (mem_ball.2 ?_)
      have := dist_triangle (T.pos w) y (T.pos v)
      have h1 : dist (T.pos w) y < ρ / 4 := hw
      linarith
    by_cases hvw : v = w
    · subst hvw
      have h1 : dist (T.pos v) y < ρ / 4 := hw
      rw [dist_comm, hdist] at h1
      linarith
    · exact Set.disjoint_left.1 (T.interiors_pairwise_disjoint hvw) hwv (T.pos_mem_interior w)
  · exact ⟨0, 1, one_pos, fun v => absurd ⟨v⟩ hV⟩

/-- **Condition 2 of Definition 1.1 as printed is the frozen `ZeroPerimeterAtInfinity`** (for `d ≥ 2`). -/
theorem zeroPerimeterPrinted_iff (hd : 2 ≤ d) (T : OrthogonalTiling d) :
    ZeroPerimeterPrinted T ↔ ZeroPerimeterAtInfinity T := by
  constructor
  · intro h ε hε
    obtain ⟨x, r, hr, hcover, hsum⟩ := h ε hε
    refine ⟨x, fun j => (r j).toNNReal, ?_, ?_⟩
    · intro y hy
      obtain ⟨j, hj⟩ := mem_iUnion.1 (hcover hy)
      exact mem_iUnion.2 ⟨j, by rwa [Real.coe_toNNReal _ (hr j).le]⟩
    · refine le_trans (le_of_eq (tsum_congr fun j => ?_)) hsum
      rw [Real.coe_toNNReal _ (hr j).le]
      rfl
  · intro h ε hε
    obtain ⟨x, r, hcover, hsum⟩ := h (ε / 2) (by positivity)
    obtain ⟨x₀, ρ₀, hρ₀, hfree⟩ := exists_ball_forall_pos_notMem (by omega) T
    -- the padding radii
    have hω : 0 < (omega d).toReal := ENNReal.toReal_pos omega_pos.ne' omega_ne_top
    set c : ℝ := min ρ₀ (min 1 (ε / 2 / (omega d).toReal)) with hc
    have hc0 : 0 < c := lt_min hρ₀ (lt_min one_pos (by positivity))
    have hcρ : c ≤ ρ₀ := min_le_left _ _
    have hc1 : c ≤ 1 := (min_le_right _ _).trans (min_le_left _ _)
    have hcε : (omega d).toReal * c ≤ ε / 2 := by
      have : c ≤ ε / 2 / (omega d).toReal := (min_le_right _ _).trans (min_le_right _ _)
      rw [le_div_iff₀ hω] at this
      linarith
    set ρ : ℕ → ℝ := fun j => c * (1 / 2) ^ (j + 1) with hρ
    have hρpos : ∀ j, 0 < ρ j := fun j => mul_pos hc0 (pow_pos (by norm_num) _)
    have hρle : ∀ j, ρ j ≤ ρ₀ := fun j =>
      (mul_le_of_le_one_right hc0.le (pow_le_one₀ (by norm_num) (by norm_num))).trans hcρ
    have hpad : ∀ j, volume (tildeRegion T (ball x₀ (ρ j)) ∪ ball x₀ (ρ j)) / ENNReal.ofReal (ρ j) ≤
        ENNReal.ofReal ((omega d).toReal * c * (1 / 2) ^ (j + 1)) := by
      intro j
      have hempty : tildeRegion T (ball x₀ (ρ j)) = ∅ :=
        tildeRegion_eq_empty fun v hv => hfree v (ball_subset_ball (hρle j) hv)
      rw [hempty, empty_union, volume_ball_div_ofReal hd x₀ (hρpos j)]
      have hle : ρ j ^ (d - 1) ≤ c * (1 / 2) ^ (j + 1) := by
        have hρ1 : ρ j ≤ 1 :=
          (mul_le_of_le_one_right hc0.le (pow_le_one₀ (by norm_num) (by norm_num))).trans hc1
        exact pow_le_of_le_one (hρpos j).le hρ1 (by omega)
      calc omega d * ENNReal.ofReal (ρ j) ^ (d - 1)
          = ENNReal.ofReal ((omega d).toReal * ρ j ^ (d - 1)) := by
            rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal omega_ne_top,
              ENNReal.ofReal_pow (hρpos j).le]
        _ ≤ ENNReal.ofReal ((omega d).toReal * c * (1 / 2) ^ (j + 1)) := by
            refine ENNReal.ofReal_le_ofReal ?_
            rw [mul_assoc]
            exact mul_le_mul_of_nonneg_left hle ENNReal.toReal_nonneg
    have hpadsum : ∑' j : ℕ, ENNReal.ofReal ((omega d).toReal * c * (1 / 2) ^ (j + 1)) ≤ ENNReal.ofReal (ε / 2) := by
      have hsum' : HasSum (fun j : ℕ => (omega d).toReal * c * (1 / 2) ^ (j + 1)) ((omega d).toReal * c) := by
        have h1 : HasSum (fun j : ℕ => ((1 : ℝ) / 2) ^ (j + 1)) 1 := by
          have := hasSum_geometric_two' (1 : ℝ)
          simpa [pow_succ, div_eq_mul_inv, mul_comm] using this
        simpa using h1.mul_left ((omega d).toReal * c)
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun j => by positivity) hsum'.summable, hsum'.tsum_eq]
      exact ENNReal.ofReal_le_ofReal hcε
    classical
    refine ⟨fun j => if r j = 0 then x₀ else x j, fun j => if r j = 0 then ρ j else (r j : ℝ), fun j => ?_, ?_, ?_⟩
    · by_cases hj : r j = 0
      · simp only [hj, ↓reduceIte]
        exact hρpos j
      · simp only [hj, ↓reduceIte]
        exact NNReal.coe_pos.2 (pos_iff_ne_zero.2 hj)
    · intro y hy
      obtain ⟨j, hj⟩ := mem_iUnion.1 (hcover hy)
      refine mem_iUnion.2 ⟨j, ?_⟩
      have hrj : r j ≠ 0 := by
        rintro h0
        rw [h0, NNReal.coe_zero, zero_div] at hj
        exact absurd (mem_ball.1 hj) (not_lt.2 dist_nonneg)
      simp only [hrj, ↓reduceIte]
      exact hj
    · calc ∑' j, volume (tildeRegion T (ball (if r j = 0 then x₀ else x j) (if r j = 0 then ρ j else (r j : ℝ))) ∪
              ball (if r j = 0 then x₀ else x j) (if r j = 0 then ρ j else (r j : ℝ))) /
              ENNReal.ofReal (if r j = 0 then ρ j else (r j : ℝ))
          ≤ ∑' j, (volume (tildeRegion T (ball (x j) (r j)) ∪ ball (x j) (r j)) / (r j : ℝ≥0∞) +
              ENNReal.ofReal ((omega d).toReal * c * (1 / 2) ^ (j + 1))) := by
            refine ENNReal.tsum_le_tsum fun j => ?_
            by_cases hj : r j = 0
            · simp only [hj, ↓reduceIte]
              exact (hpad j).trans le_add_self
            · simp only [hj, ↓reduceIte, ENNReal.ofReal_coe_nnreal]
              exact le_self_add
        _ = ∑' j, volume (tildeRegion T (ball (x j) (r j)) ∪ ball (x j) (r j)) / (r j : ℝ≥0∞) +
              ∑' j : ℕ, ENNReal.ofReal ((omega d).toReal * c * (1 / 2) ^ (j + 1)) := ENNReal.tsum_add
        _ ≤ ENNReal.ofReal (ε / 2) + ENNReal.ofReal (ε / 2) := add_le_add hsum hpadsum
        _ = ENNReal.ofReal ε := by
            rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
            ring_nf

/-! ## Finiteness under the volume condition -/

/-- **A bounded tiling whose cells have volume at least `c > 0` is finite** (the cells have disjoint interiors). -/
theorem finite_of_le_volume_cell (T : OrthogonalTiling d) (hb : Bornology.IsBounded (⋃ v, (T.cell v).carrier))
    {c : ℝ≥0∞} (hc : c ≠ 0) (h : ∀ v, c ≤ volume (T.cell v).carrier) : Finite T.V := by
  by_contra hfin
  have hinf : Infinite T.V := not_finite_iff_infinite.1 hfin
  have hcount : Countable T.V := countable_vertices T
  set B := ⋃ v, (T.cell v).carrier with hB
  have hBm : MeasurableSet B := MeasurableSet.iUnion fun v => (T.cell v).compact.isClosed.measurableSet
  have hfr : ∀ v, (volume.restrict B) (frontier (T.cell v).carrier) = 0 := fun v =>
    le_antisymm ((Measure.restrict_apply_le _ _).trans (Convex.addHaar_frontier volume (T.cell v).convex).le)
      zero_le
  have hBc : (volume.restrict B) Bᶜ = 0 := by
    rw [Measure.restrict_apply hBm.compl, compl_inter_self, measure_empty]
  have hle := tsum_measure_cell_le T hfr hBc
  have hcell : ∀ v, (volume.restrict B) (T.cell v).carrier = volume (T.cell v).carrier := fun v => by
    rw [Measure.restrict_apply (T.cell v).compact.isClosed.measurableSet,
      inter_eq_left.2 (subset_iUnion (fun w => (T.cell w).carrier) v)]
  have htop : ∑' _ : T.V, c = ⊤ := ENNReal.tsum_const_eq_top_of_ne_zero hc
  have hfinB : (volume.restrict B) B < ⊤ :=
    (Measure.restrict_apply_le _ _).trans_lt hb.measure_lt_top
  have : ∑' _ : T.V, c ≤ (volume.restrict B) B :=
    (ENNReal.tsum_le_tsum fun v => (h v).trans (hcell v).ge).trans hle
  rw [htop] at this
  exact absurd (this.trans_lt hfinB) (lt_irrefl _)


/-- Every cell has positive volume. -/
lemma volume_cell_pos (T : OrthogonalTiling d) (v : T.V) : 0 < volume (T.cell v).carrier :=
  (isOpen_interior.measure_pos volume (T.cell v).interior_nonempty).trans_le (measure_mono interior_subset)

/-- **On a finite tiling the minimal cell volume is positive** (it is a minimum; `⊤` if there is no cell). -/
theorem minCellVolume_pos_of_finite (T : OrthogonalTiling d) [Finite T.V] : 0 < minCellVolume T := by
  rcases isEmpty_or_nonempty T.V with hV | hV
  · simp [minCellVolume]
  · obtain ⟨v, hv⟩ := exists_eq_ciInf_of_finite (f := fun v => volume (T.cell v).carrier)
    rw [minCellVolume, ← hv]
    exact volume_cell_pos T v

/-! ## Star cells -/

/-- The star cells `Q_v` lie in the union of the cells. -/
lemma starCell_subset_iUnion (T : OrthogonalTiling d) (v : T.V) :
    starCell T v ⊆ ⋃ w, (T.cell w).carrier := by
  intro y hy
  rcases starCell_subset T v hy with h | h
  · exact mem_iUnion.2 ⟨v, h⟩
  · obtain ⟨w, -, hw⟩ := mem_iUnion₂.1 h
    exact mem_iUnion.2 ⟨w, hw⟩

/-- The star cells of a tiling with bounded union of cells are bounded. -/
theorem isBounded_starCell {T : OrthogonalTiling d} (hb : Bornology.IsBounded (⋃ v, (T.cell v).carrier)) (v : T.V) :
    Bornology.IsBounded (starCell T v) :=
  hb.subset (starCell_subset_iUnion T v)

/-- **The shape condition for one bounded set**: `ediam Q ≤ C Vol(Q)^α` in `ℝ≥0∞` iff `diam Q ≤ C Vol(Q)^α` in `ℝ`. -/
theorem ediam_le_iff_diam_le {Q : Set (Euc d)} (hQ : Bornology.IsBounded Q) {C α : ℝ} (hC : 0 < C) (hα : 0 < α) :
    Metric.ediam Q ≤ ENNReal.ofReal C * volume Q ^ α ↔ Metric.diam Q ≤ C * (volume Q).toReal ^ α := by
  have hvol : volume Q ≠ ⊤ := hQ.measure_lt_top.ne
  have hdiam : Metric.ediam Q = ENNReal.ofReal (Metric.diam Q) := by
    rw [Metric.diam, ENNReal.ofReal_toReal hQ.ediam_ne_top]
  have hrhs : ENNReal.ofReal C * volume Q ^ α = ENNReal.ofReal (C * (volume Q).toReal ^ α) := by
    rw [ENNReal.ofReal_mul hC.le, ← ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg hα.le,
      ENNReal.ofReal_toReal hvol]
  rw [hdiam, hrhs, ENNReal.ofReal_le_ofReal_iff (by positivity)]

end ParameterizedWalk.Revised
