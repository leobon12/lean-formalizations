import ParameterizedWalk.NonVacuity.SetNetTiling
import ParameterizedWalk.NonVacuity.ShapeBranches

/-!
# Non-vacuity of Theorem 1.10 with a singular set which is not totally disconnected (PW-SHAPE2)

For `d ≥ 3` the singular set can be a segment: `N ≈ 1/r` balls of radius `r` cover it, each costing `r^d / r` in (1.10), so the total
is `≈ r^{d-2} → 0`. This fails for `d = 2`, where condition (1.10) forces `X` to be totally disconnected (Paper Remark 1.2, blueprint
Lemma 1.2.A).

* `axisSegment`: the segment `[-e_i/2, e_i/2]`; `hasThinCovers_axisSegment`: its thin covers, for `d ≥ 3`;
* `not_isTotallyDisconnected_axisSegment`: it is not totally disconnected;
* `exists_isTilingSequenceFor_shapeCondition_singularSet_eq_axisSegment`: for bounded `D`, a tiling sequence of `D` with the shape
  condition and `X_n` this segment;
* `theorem110_nonTD_hypotheses`: **the conjunction of all hypotheses of `Theorem110Statement` is satisfiable with `X_n` a
  nontrivial segment inside `U`**;
* `theorem110_nonTD_applies`: the frozen statement applied to these witnesses. As in `Hypotheses.lean`, this is not a result about
  the walks: it assumes the statement.
-/

open MeasureTheory Set Metric Filter
open scoped ENNReal NNReal Topology

namespace ParameterizedWalk

open BouRabeeGwynne ReflectedWalk

variable {d : ℕ}

/-- The segment `[-e_i/2, e_i/2]`. -/
noncomputable def axisSegment (i : Fin d) : Set (Euc d) :=
  segment ℝ ((-(1 / 2) : ℝ) • EuclideanSpace.single i (1 : ℝ)) ((1 / 2 : ℝ) • EuclideanSpace.single i (1 : ℝ))

lemma mem_axisSegment_iff {i : Fin d} {x : Euc d} :
    x ∈ axisSegment i ↔ ∃ t ∈ Icc (-(1 / 2) : ℝ) (1 / 2), x = t • EuclideanSpace.single i (1 : ℝ) := by
  unfold axisSegment
  rw [segment_eq_image]
  constructor
  · rintro ⟨θ, hθ, rfl⟩
    refine ⟨θ - 1 / 2, ⟨by linarith [hθ.1], by linarith [hθ.2]⟩, ?_⟩
    simp only [smul_smul, ← add_smul]
    congr 1
    ring
  · rintro ⟨t, ht, rfl⟩
    refine ⟨t + 1 / 2, ⟨by linarith [ht.1], by linarith [ht.2]⟩, ?_⟩
    simp only [smul_smul, ← add_smul]
    congr 1
    ring

lemma norm_smul_single (t : ℝ) (i : Fin d) : ‖t • (EuclideanSpace.single i (1 : ℝ) : Euc d)‖ = |t| := by
  rw [norm_smul]
  simp

lemma isCompact_axisSegment (i : Fin d) : IsCompact (axisSegment i) := by
  unfold axisSegment
  rw [segment_eq_image]
  exact isCompact_Icc.image (by fun_prop)

lemma nonempty_axisSegment (i : Fin d) : (axisSegment i).Nonempty := ⟨_, left_mem_segment ℝ _ _⟩

/-- The segment lies on the `i`-th axis, so it has empty interior as soon as there is a second coordinate. -/
lemma interior_axisSegment {i j : Fin d} (hij : i ≠ j) : interior (axisSegment i) = ∅ := by
  have hcoord : ∀ y ∈ axisSegment i, y j = 0 := by
    intro y hy
    obtain ⟨t, -, rfl⟩ := mem_axisSegment_iff.1 hy
    simp [hij.symm]
  rw [eq_empty_iff_forall_notMem]
  intro x hx
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 isOpen_interior _ hx
  set y : Euc d := x + (ε / 2) • EuclideanSpace.single j (1 : ℝ) with hy
  have hyball : y ∈ ball x ε := by
    rw [mem_ball, dist_eq_norm, hy, add_sub_cancel_left, norm_smul_single, abs_of_pos (by positivity)]
    linarith
  have h1 := hcoord y (interior_subset (hball hyball))
  have h2 := hcoord x (interior_subset hx)
  rw [hy] at h1
  simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.single_apply, ite_true, smul_eq_mul, mul_one, h2, zero_add] at h1
  linarith

/-- **Not totally disconnected**: a nontrivial segment is connected. -/
theorem not_isTotallyDisconnected_axisSegment (i : Fin d) : ¬ IsTotallyDisconnected (axisSegment i) := by
  intro h
  have hsub := h (axisSegment i) Subset.rfl (convex_segment _ _).isPreconnected
  have heq := hsub (left_mem_segment ℝ _ _) (right_mem_segment ℝ _ _)
  have := congrArg (fun x : Euc d => x i) heq
  simp only [PiLp.smul_apply, PiLp.single_apply, ite_true, smul_eq_mul, mul_one] at this
  linarith

/-- The segment lies in the unit ball. -/
lemma axisSegment_subset_ball (i : Fin d) : axisSegment i ⊆ ball (0 : Euc d) 1 := by
  intro x hx
  obtain ⟨t, ht, rfl⟩ := mem_axisSegment_iff.1 hx
  rw [mem_ball_zero_iff, norm_smul_single]
  have := abs_le.2 ⟨ht.1, ht.2⟩
  linarith

/-- **The segment has thin covers for `d ≥ 3`.** With `r = 4/M`, the `M + 1` balls of radius `r/2` centred at the points
`(-1/2 + j/M) e_i` cover it, and `(M + 1) r^{d-1} ≤ (M + 1) r^2 ≤ 32/M`. -/
theorem hasThinCovers_axisSegment (hd : 3 ≤ d) (i : Fin d) : HasThinCovers (axisSegment i) := by
  intro ε hε
  obtain ⟨M, hM⟩ := exists_nat_ge (max 4 (32 / ε))
  have hM4 : (4 : ℝ) ≤ M := (le_max_left _ _).trans hM
  have hMε : 32 / ε ≤ M := (le_max_right _ _).trans hM
  have hM0 : (0 : ℝ) < M := by linarith
  set r : ℝ := 4 / M with hr
  have hr0 : 0 < r := by positivity
  have hr1 : r ≤ 1 := (div_le_one hM0).2 hM4
  refine ⟨M + 1, r, fun j => (-(1 / 2) + (j : ℝ) / M) • EuclideanSpace.single i (1 : ℝ), hr0, fun j hj => ?_, fun x hx => ?_, ?_⟩
  · have hj' : (j : ℝ) ≤ M := by exact_mod_cast Nat.lt_succ_iff.1 hj
    have h1 : 0 ≤ (j : ℝ) / M := by positivity
    have h2 : (j : ℝ) / M ≤ 1 := (div_le_one hM0).2 hj'
    exact mem_axisSegment_iff.2 ⟨_, ⟨by linarith, by linarith⟩, rfl⟩
  · obtain ⟨t, ht, rfl⟩ := mem_axisSegment_iff.1 hx
    have ha : 0 ≤ (t + 1 / 2) * M := mul_nonneg (by linarith [ht.1]) hM0.le
    set j : ℕ := ⌊(t + 1 / 2) * M⌋₊ with hj
    have hj1 : (j : ℝ) ≤ (t + 1 / 2) * M := Nat.floor_le ha
    have hj2 : (t + 1 / 2) * M < j + 1 := Nat.lt_floor_add_one _
    have hjM : (j : ℝ) ≤ M := hj1.trans (by nlinarith [ht.2])
    have hjM' : j ∈ Finset.range (M + 1) := Finset.mem_range.2 (Nat.lt_succ_iff.2 (by exact_mod_cast hjM))
    refine mem_iUnion₂.2 ⟨j, hjM', ?_⟩
    rw [mem_ball, dist_eq_norm, ← sub_smul, norm_smul_single]
    have e : t - (-(1 / 2) + (j : ℝ) / M) = ((t + 1 / 2) * M - j) / M := by
      field_simp
      ring
    have hr2 : r / 2 = 2 / M := by
      rw [hr]
      ring
    rw [e, hr2, abs_of_nonneg (div_nonneg (by linarith) hM0.le)]
    exact div_lt_div_of_pos_right (by linarith) hM0
  · have hpow : r ^ d ≤ r ^ 3 := pow_le_pow_of_le_one hr0.le hr1 hd
    have hN : (((M + 1 : ℕ) : ℝ)) = M + 1 := by push_cast; ring
    rw [hN]
    have hkey : ((M : ℝ) + 1) * r ^ 2 ≤ ε := by
      have h1 : ((M : ℝ) + 1) * r ^ 2 ≤ 32 / M := by
        rw [hr, div_pow, ← mul_div_assoc, div_le_div_iff₀ (by positivity) hM0]
        nlinarith [mul_pos hM0 hM0]
      have h2 : 32 / (M : ℝ) ≤ ε := by
        rw [div_le_iff₀ hM0]
        rw [div_le_iff₀ hε] at hMε
        linarith
      linarith
    calc ((M : ℝ) + 1) * r ^ d ≤ ((M : ℝ) + 1) * r ^ 3 := mul_le_mul_of_nonneg_left hpow (by positivity)
      _ = (((M : ℝ) + 1) * r ^ 2) * r := by ring
      _ ≤ ε * r := mul_le_mul_of_nonneg_right hkey hr0.le

/-- **For `d ≥ 3` and bounded `D`, a tiling sequence of `D` with the shape condition whose singular set is a nontrivial segment.** -/
theorem exists_isTilingSequenceFor_shapeCondition_singularSet_eq_axisSegment (hd : 3 ≤ d) (i : Fin d) {D : Set (Euc d)}
    (hD : Bornology.IsBounded D) :
    ∃ G : ℕ → OrthogonalTiling d, IsTilingSequenceFor G D ∧ ShapeCondition G ∧ ∀ n, singularSet (G n) = axisSegment i := by
  obtain ⟨j, hij⟩ : ∃ j : Fin d, i ≠ j := by
    by_cases h0 : (i : ℕ) = 0
    · exact ⟨⟨1, by omega⟩, fun e => by simp [e] at h0⟩
    · exact ⟨⟨0, by omega⟩, fun e => h0 (by simp [e])⟩
  exact exists_isTilingSequenceFor_shapeCondition_singularSet_eq_of_hasThinCovers (by omega) hD
    (isCompact_axisSegment i) (nonempty_axisSegment i) (interior_axisSegment hij) (hasThinCovers_axisSegment hd i)

/-- **The hypotheses of Theorem 1.10 are satisfiable with a singular set which is not totally disconnected**, for every `d ≥ 3`:
`U = B(0,1)`, `D = B(0,2)`, `μ = λ|_D` with its PCAF, and for all `n` the singular set `X_n` is the same nontrivial segment, inside `U`. -/
theorem theorem110_nonTD_hypotheses (hd : 3 ≤ d) :
    ∃ (U D : Set (Euc d)) (G : ℕ → OrthogonalTiling d) (s : (n : ℕ) → Euc d → closedCellsMeeting (G n) U) (A : _),
      StandingDomains d U D ∧ IsTilingSequenceFor G D ∧ ShapeCondition G ∧
      IsStartSelection G U s ∧ IsRevuzPCAF D (volume.restrict D) A ∧ HasFullSupport D A ∧
      ∃ a b : Euc d, a ≠ b ∧ segment ℝ a b ⊆ U ∧ ∀ n, singularSet (G n) = segment ℝ a b ∧
        ¬ IsTotallyDisconnected (singularSet (G n)) ∧ Infinite (G n).V := by
  have hd2 : 2 ≤ d := by omega
  let i : Fin d := ⟨0, by omega⟩
  obtain ⟨G, hG, hshape, hX⟩ := exists_isTilingSequenceFor_shapeCondition_singularSet_eq_axisSegment (d := d) hd i
    (Metric.isBounded_ball (x := (0 : Euc d)) (r := 2))
  obtain ⟨s, hs⟩ := exists_isStartSelection hG hd2 Metric.isOpen_ball
    ⟨0, Metric.mem_ball_self one_pos⟩ (Metric.ball_subset_ball one_le_two)
  refine ⟨_, _, G, s, lebesguePCAF _, standingDomains_ball hd2, hG, hshape, hs,
    isRevuzPCAF_lebesguePCAF Metric.isOpen_ball, hasFullSupport_lebesguePCAF Metric.isOpen_ball,
    (-(1 / 2) : ℝ) • EuclideanSpace.single i (1 : ℝ), (1 / 2 : ℝ) • EuclideanSpace.single i (1 : ℝ), ?_,
    axisSegment_subset_ball i, fun n => ⟨hX n, ?_, ?_⟩⟩
  · intro heq
    have := congrArg (fun x : Euc d => x i) heq
    simp only [PiLp.smul_apply, PiLp.single_apply, ite_true, smul_eq_mul, mul_one] at this
    linarith
  · rw [hX n]
    exact not_isTotallyDisconnected_axisSegment i
  · refine infinite_V_of_singularSet_nonempty ?_
    rw [hX n]
    exact nonempty_axisSegment i

/-- **Theorem 1.10 applies with a singular set which is not totally disconnected**, for every `d ≥ 3`. -/
theorem theorem110_nonTD_applies (hd : 3 ≤ d) (h : Theorem110Statement) :
    ∃ (G : ℕ → OrthogonalTiling d) (hG : IsTilingSequenceFor G (Metric.ball (0 : Euc d) 2))
      (𝓧 : (n : ℕ) → ProcessFamily (closedCellsMeeting (G n) (Metric.ball (0 : Euc d) 1))),
      (∀ n, ¬ IsTotallyDisconnected (singularSet (G n))) ∧
      ∀ᶠ n in atTop, IsParamWalk (G n) (hG.locallyFinite n) (Metric.ball (0 : Euc d) 1)
        (volume.restrict (Metric.ball (0 : Euc d) 2)) (𝓧 n) := by
  have hd2 : 2 ≤ d := by omega
  let i : Fin d := ⟨0, by omega⟩
  obtain ⟨G, hG, hshape, hX⟩ := exists_isTilingSequenceFor_shapeCondition_singularSet_eq_axisSegment (d := d) hd i
    (Metric.isBounded_ball (x := (0 : Euc d)) (r := 2))
  obtain ⟨s, hs⟩ := exists_isStartSelection hG hd2 Metric.isOpen_ball
    ⟨0, Metric.mem_ball_self one_pos⟩ (Metric.ball_subset_ball one_le_two)
  obtain ⟨𝓧, -, hwalk, -⟩ := h d _ _ (standingDomains_ball hd2) G hG hshape s hs _
    (isRevuzPCAF_lebesguePCAF Metric.isOpen_ball) (hasFullSupport_lebesguePCAF Metric.isOpen_ball)
  refine ⟨G, hG, 𝓧, fun n => ?_, hwalk⟩
  rw [hX n]
  exact not_isTotallyDisconnected_axisSegment i

end ParameterizedWalk
