import ParameterizedWalk.Tiling.ZeroPerimeter
import BouRabeeGwynne.HalfspaceBoundary

/-!
# Contact of two cells at a regular point

Blueprint W2 Lemma 3.B: if `a ≠ b` and `y ∈ (P_a ∩ P_b) \ R` then near `y` the two cells are complementary
half-balls bounded by one hyperplane `Π`, so `B_ρ(y) ∩ Π ⊆ P_a ∩ P_b`, and `a ∼ b`.

* `exists_halfBall`: near a boundary point off `R`, a cell is a half-ball;
* `exists_contact_halfBalls`: the local picture for two cells;
* `adj_of_mem_of_notMem_ridgeSet`: Lemma 3.B, adjacency.
-/

open Set
open scoped Topology RealInnerProductSpace

namespace ParameterizedWalk

open BouRabeeGwynne

variable {d : ℕ}

/-- Near a boundary point `y` of a polytope, off the ridge, the polytope is a half-ball: the first part of the
proof of blueprint W2 Lemma 3.B. -/
theorem exists_halfBall_aux {P : ConvexPolytope d} {y : Euc d} (hy : y ∈ P.carrier)
    (hint : y ∉ interior P.carrier) (hR : y ∉ polytopeRidge P) :
    ∃ n : Euc d, n ≠ 0 ∧ (∀ x ∈ P.carrier, ⟪n, x - y⟫ ≤ 0) ∧
      ∃ ρ > (0 : ℝ), ∀ x ∈ Metric.ball y ρ, ⟪n, x - y⟫ ≤ 0 → x ∈ P.carrier := by
  classical
  obtain ⟨-, p, hp, hpn, hpy⟩ := P.mem_frontier_iff.mp (⟨subset_closure hy, hint⟩ : y ∈ frontier P.carrier)
  refine ⟨p.1, hpn, fun x hx => ?_, ?_⟩
  · have := P.mem_carrier_iff.mp hx p hp
    rw [inner_sub_right, hpy]
    linarith
  · let S : Set (Euc d) := ⋂ q ∈ P.halfspaces, {x | ⟪q.1, y⟫ < q.2 → ⟪q.1, x⟫ < q.2}
    have hS : IsOpen S := by
      refine isOpen_biInter_finset fun q _ => ?_
      by_cases hq : ⟪q.1, y⟫ < q.2
      · simpa only [hq, true_imp_iff] using
          (isOpen_lt (continuous_const.inner continuous_id) continuous_const :
            IsOpen {x : Euc d | ⟪q.1, x⟫ < q.2})
      · simp [hq]
    have hyS : y ∈ S := mem_iInter₂.mpr fun q _ h => h
    obtain ⟨ρ, hρ, hball⟩ := Metric.isOpen_iff.mp hS y hyS
    refine ⟨ρ, hρ, fun x hx hxn => P.mem_carrier_iff.mpr fun q hq => ?_⟩
    rcases (P.mem_carrier_iff.mp hy q hq).lt_or_eq with hlt | heq
    · exact (mem_iInter₂.mp (hball hx) q hq hlt).le
    by_cases hq0 : q.1 = 0
    · rw [hq0, inner_zero_left] at heq ⊢
      exact heq.le
    have hnotLI : ¬ LinearIndependent ℝ ![p.1, q.1] := fun hLI => hR ⟨hy, p, hp, q, hq, hLI, hpy, heq⟩
    rw [LinearIndependent.pair_iff' hpn] at hnotLI
    push Not at hnotLI
    obtain ⟨c, hc⟩ := hnotLI
    obtain ⟨z, hz⟩ := P.interior_nonempty
    have hz1 := P.inner_lt_of_mem_interior hp hpn hz
    have hz2 := P.inner_lt_of_mem_interior hq hq0 hz
    have hz3 : ⟪p.1, z - y⟫ < 0 := by rw [inner_sub_right, hpy]; linarith
    have hz4 : ⟪q.1, z - y⟫ < 0 := by rw [inner_sub_right, heq]; linarith
    rw [← hc, real_inner_smul_left] at hz4
    have hc0 : 0 < c := by
      by_contra hc0
      push Not at hc0
      nlinarith
    have hx1 : ⟪q.1, x⟫ - q.2 = c * ⟪p.1, x - y⟫ := by
      rw [← real_inner_smul_left, hc, inner_sub_right, heq]
    nlinarith

/-- Near a boundary point off the ridge, a polytope is a half-ball, with a unit normal. -/
theorem exists_halfBall {P : ConvexPolytope d} {y : Euc d} (hy : y ∈ P.carrier)
    (hint : y ∉ interior P.carrier) (hR : y ∉ polytopeRidge P) :
    ∃ n : Euc d, ‖n‖ = 1 ∧ (∀ x ∈ P.carrier, ⟪n, x - y⟫ ≤ 0) ∧
      ∃ ρ > (0 : ℝ), ∀ x ∈ Metric.ball y ρ, ⟪n, x - y⟫ ≤ 0 → x ∈ P.carrier := by
  obtain ⟨n, hn, h1, ρ, hρ, h2⟩ := exists_halfBall_aux hy hint hR
  have hn0 : 0 < ‖n‖ := norm_pos_iff.mpr hn
  have hinner : ∀ v : Euc d, ⟪‖n‖⁻¹ • n, v⟫ = ‖n‖⁻¹ * ⟪n, v⟫ := fun v => real_inner_smul_left _ _ _
  refine ⟨‖n‖⁻¹ • n, norm_smul_inv_norm hn, fun x hx => ?_, ρ, hρ, fun x hx hxn => h2 x hx ?_⟩
  · rw [hinner]
    exact mul_nonpos_of_nonneg_of_nonpos (inv_pos.mpr hn0).le (h1 x hx)
  · rw [hinner] at hxn
    by_contra hlt
    push Not at hlt
    exact absurd hxn (not_le.mpr (mul_pos (inv_pos.mpr hn0) hlt))

theorem mem_interior_of_halfBall {P : ConvexPolytope d} {y n : Euc d} {ρ : ℝ}
    (h : ∀ x ∈ Metric.ball y ρ, ⟪n, x - y⟫ ≤ 0 → x ∈ P.carrier) {x : Euc d}
    (hx : x ∈ Metric.ball y ρ) (hxn : ⟪n, x - y⟫ < 0) : x ∈ interior P.carrier := by
  have hopen : IsOpen (Metric.ball y ρ ∩ {x : Euc d | ⟪n, x - y⟫ < 0}) :=
    Metric.isOpen_ball.inter
      (isOpen_lt (continuous_const.inner (continuous_id.sub continuous_const)) continuous_const)
  exact interior_maximal (fun z hz => h z hz.1 (le_of_lt hz.2)) hopen ⟨hx, hxn⟩

variable (T : OrthogonalTiling d)

/-- Blueprint W2 Lemma 3.B: the local picture at a regular contact point. `P_a` and `P_b` lie on opposite sides
of the hyperplane through `y` with normal `n`, and near `y` they are the two closed half-balls. -/
theorem exists_contact_halfBalls {a b : T.V} (hab : a ≠ b) {y : Euc d}
    (hya : y ∈ (T.cell a).carrier) (hyb : y ∈ (T.cell b).carrier) (hR : y ∉ ridgeSet T) :
    ∃ n : Euc d, ‖n‖ = 1 ∧ (∀ x ∈ (T.cell a).carrier, ⟪n, x - y⟫ ≤ 0) ∧
      (∀ x ∈ (T.cell b).carrier, 0 ≤ ⟪n, x - y⟫) ∧
      ∃ ρ > (0 : ℝ), (∀ x ∈ Metric.ball y ρ, ⟪n, x - y⟫ ≤ 0 → x ∈ (T.cell a).carrier) ∧
        (∀ x ∈ Metric.ball y ρ, 0 ≤ ⟪n, x - y⟫ → x ∈ (T.cell b).carrier) := by
  have hRa : y ∉ polytopeRidge (T.cell a) := fun h => hR (mem_iUnion.mpr ⟨a, h⟩)
  have hRb : y ∉ polytopeRidge (T.cell b) := fun h => hR (mem_iUnion.mpr ⟨b, h⟩)
  have hinta : y ∉ interior (T.cell a).carrier := Set.disjoint_left.mp (disjoint_cell_interior T hab) hyb
  have hintb : y ∉ interior (T.cell b).carrier :=
    Set.disjoint_left.mp (disjoint_cell_interior T hab.symm) hya
  obtain ⟨A, hA, hA1, ρa, hρa, hA2⟩ := exists_halfBall hya hinta hRa
  obtain ⟨B, hB, hB1, ρb, hρb, hB2⟩ := exists_halfBall hyb hintb hRb
  have hAA : ⟪A, A⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hA]; norm_num
  have hBB : ⟪B, B⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hB]; norm_num
  have hsum : A + B = 0 := by
    by_contra hne
    have hnorm : 0 < ‖A + B‖ := norm_pos_iff.mpr hne
    have hsq : ‖A + B‖ ^ 2 = 2 + 2 * ⟪A, B⟫ := by
      rw [← real_inner_self_eq_norm_sq, inner_add_left, inner_add_right, inner_add_right, hAA, hBB,
        real_inner_comm A B]
      ring
    have hpos : 0 < 1 + ⟪A, B⟫ := by nlinarith [pow_pos hnorm 2]
    set ρ := min ρa ρb with hρ
    have hρ0 : 0 < ρ := lt_min hρa hρb
    set t : ℝ := ρ / (2 * ‖A + B‖) with ht
    have ht0 : 0 < t := by positivity
    set x : Euc d := y + t • (-(A + B)) with hx
    have hxy : x - y = t • (-(A + B)) := by rw [hx]; abel
    have hdist : dist x y < ρ := by
      rw [dist_eq_norm, hxy, norm_smul, norm_neg, Real.norm_of_nonneg ht0.le, ht]
      field_simp
      linarith
    have hxa : x ∈ interior (T.cell a).carrier := by
      refine mem_interior_of_halfBall hA2 (Metric.mem_ball.mpr (hdist.trans_le (min_le_left _ _))) ?_
      rw [hxy, real_inner_smul_right, inner_neg_right, inner_add_right, hAA]
      nlinarith
    have hxb : x ∈ interior (T.cell b).carrier := by
      refine mem_interior_of_halfBall hB2 (Metric.mem_ball.mpr (hdist.trans_le (min_le_right _ _))) ?_
      rw [hxy, real_inner_smul_right, inner_neg_right, inner_add_right, hBB, real_inner_comm A B]
      nlinarith
    exact Set.disjoint_left.mp (T.interiors_pairwise_disjoint hab) hxa hxb
  have hBA : B = -A := eq_neg_of_add_eq_zero_right hsum
  subst hBA
  refine ⟨A, hA, hA1, fun x hx => ?_, min ρa ρb, lt_min hρa hρb, fun x hx hn => ?_, fun x hx hn => ?_⟩
  · have := hB1 x hx
    rw [inner_neg_left] at this
    linarith
  · exact hA2 x (Metric.ball_subset_ball (min_le_left _ _) hx) hn
  · refine hB2 x (Metric.ball_subset_ball (min_le_right _ _) hx) ?_
    rw [inner_neg_left]
    linarith

/-- Blueprint W2 Lemma 3.B: a contact point off `R` has a relative neighbourhood, in the hyperplane, inside
`P_a ∩ P_b`. -/
theorem exists_contact_disk {a b : T.V} (hab : a ≠ b) {y : Euc d}
    (hya : y ∈ (T.cell a).carrier) (hyb : y ∈ (T.cell b).carrier) (hR : y ∉ ridgeSet T) :
    ∃ n : Euc d, ‖n‖ = 1 ∧ (∀ x ∈ (T.cell a).carrier ∩ (T.cell b).carrier, ⟪n, x - y⟫ = 0) ∧
      ∃ ρ > (0 : ℝ), ∀ x ∈ Metric.ball y ρ, ⟪n, x - y⟫ = 0 →
        x ∈ (T.cell a).carrier ∩ (T.cell b).carrier := by
  obtain ⟨n, hn, h1, h2, ρ, hρ, h3, h4⟩ := exists_contact_halfBalls T hab hya hyb hR
  exact ⟨n, hn, fun x hx => le_antisymm (h1 x hx.1) (h2 x hx.2), ρ, hρ,
    fun x hx hxn => ⟨h3 x hx hxn.le, h4 x hx hxn.ge⟩⟩

/-- Blueprint W2 Lemma 3.B: two different cells containing a common point off `R` are adjacent. -/
theorem adj_of_mem_of_notMem_ridgeSet (hd : 1 ≤ d) {a b : T.V} (hab : a ≠ b) {y : Euc d}
    (hya : y ∈ (T.cell a).carrier) (hyb : y ∈ (T.cell b).carrier) (hR : y ∉ ridgeSet T) :
    T.adj a b := by
  obtain ⟨n, hn, h1, ρ, hρ, h2⟩ := exists_contact_disk T hab hya hyb hR
  refine ⟨hab, ⟨y, hya, hyb⟩, ?_⟩
  have hn0 : n ≠ 0 := by
    intro h
    simp [h] at hn
  have hfact : Fact (Module.finrank ℝ (Euc d) = (d - 1) + 1) := ⟨by
    rw [finrank_euclideanSpace_fin]; omega⟩
  have hdir : (affineSpan ℝ ((T.cell a).carrier ∩ (T.cell b).carrier)).direction = (ℝ ∙ n)ᗮ := by
    rw [direction_affineSpan]
    apply le_antisymm
    · rw [vectorSpan_def, Submodule.span_le]
      rintro _ ⟨x, hx, x', hx', rfl⟩
      change x - x' ∈ (ℝ ∙ n)ᗮ
      rw [Submodule.mem_orthogonal_singleton_iff_inner_right]
      have h3 := h1 x hx
      have h4 := h1 x' hx'
      have : x - x' = (x - y) - (x' - y) := by abel
      rw [this, inner_sub_right, h3, h4, sub_zero]
    · intro u hu
      rw [Submodule.mem_orthogonal_singleton_iff_inner_right] at hu
      by_cases hu0 : u = 0
      · rw [hu0]
        exact Submodule.zero_mem _
      have hnu : 0 < ‖u‖ := norm_pos_iff.mpr hu0
      set t : ℝ := ρ / (2 * ‖u‖) with ht
      have ht0 : 0 < t := by positivity
      have hmem : y + t • u ∈ (T.cell a).carrier ∩ (T.cell b).carrier := by
        refine h2 _ ?_ ?_
        · rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht0.le,
            ht]
          field_simp
          linarith
        · rw [add_sub_cancel_left, real_inner_smul_right, hu, mul_zero]
      have hvs : t • u ∈ vectorSpan ℝ ((T.cell a).carrier ∩ (T.cell b).carrier) := by
        have := vsub_mem_vectorSpan ℝ hmem (⟨hya, hyb⟩ : y ∈ (T.cell a).carrier ∩ (T.cell b).carrier)
        simpa using this
      have : u = t⁻¹ • t • u := by rw [smul_smul, inv_mul_cancel₀ ht0.ne', one_smul]
      rw [this]
      exact Submodule.smul_mem _ _ hvs
  rw [hdir]
  exact Submodule.finrank_orthogonal_span_singleton (n := d - 1) hn0

end ParameterizedWalk
