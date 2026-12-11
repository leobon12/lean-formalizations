import ParameterizedWalk.Tiling.SingularSet

/-!
# Glue: Voronoi cells of a radial net (PW-GLUE1, request Q60, PW-SA Details (7))

A compiled example of a genuinely infinite tiling: the clipped Voronoi tessellation of a countable set `S` that accumulates at
the origin only. This file contains the geometry of one cell. The only input is `IsRadialNet K S h`: `0 ∈ int K`, `S ⊆ int K \ {0}`,
only finitely many points of `S` are at distance `≥ r` from the origin, and every `x ∈ K \ {0}` has a point of `S` within
`min(‖x‖/8, h)`.

* `voronoiSet_eq`: the cell is an intersection of finitely many halfspaces (only the points of `S` at distance `≥ ‖p‖/3` from `0`
  matter, because the cell is contained in the ball of radius `‖p‖/3` around `p`);
* `voronoiPolytope`: the cell as a BRG `ConvexPolytope`, with `p` in its interior;
* `dist_le`, `norm_le`, `le_norm`: the location of a cell; `exists_mem_voronoiSet`: covering of `K \ {0}`;
* `disjoint_interior_voronoiSet`, `inner_sub_eq_zero`: disjoint interiors and orthogonality.
-/

open Set Metric Filter Topology
open scoped RealInnerProductSpace

namespace ParameterizedWalk

open BouRabeeGwynne

variable {d : ℕ}

/-- `S` is a radial net of the polytope `K`, with mesh `h`. -/
structure IsRadialNet (K : ConvexPolytope d) (S : Set (Euc d)) (h : ℝ) : Prop where
  zero_mem : (0 : Euc d) ∈ interior K.carrier
  zero_notMem : (0 : Euc d) ∉ S
  subset_interior : S ⊆ interior K.carrier
  finite_far : ∀ r : ℝ, 0 < r → {q | q ∈ S ∧ r ≤ ‖q‖}.Finite
  net : ∀ x ∈ K.carrier, x ≠ 0 → ∃ p ∈ S, ‖x - p‖ ≤ ‖x‖ / 8 ∧ ‖x - p‖ ≤ h

/-- The Voronoi cell of `p`, clipped to `K`. -/
def voronoiSet (K : ConvexPolytope d) (S : Set (Euc d)) (p : Euc d) : Set (Euc d) :=
  {x | x ∈ K.carrier ∧ ∀ q ∈ S, ‖x - p‖ ≤ ‖x - q‖}

/-- The bisector inequality is a halfspace. -/
lemma norm_sub_le_norm_sub_iff (x p q : Euc d) :
    ‖x - p‖ ≤ ‖x - q‖ ↔ ⟪q - p, x⟫ ≤ (‖q‖ ^ 2 - ‖p‖ ^ 2) / 2 := by
  rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), norm_sub_sq_real, norm_sub_sq_real, inner_sub_left,
    real_inner_comm x q, real_inner_comm x p]
  constructor <;> intro h <;> linarith

namespace IsRadialNet

variable {K : ConvexPolytope d} {S : Set (Euc d)} {h : ℝ} (hS : IsRadialNet K S h)
include hS

lemma ne_zero {p : Euc d} (hp : p ∈ S) : p ≠ 0 := fun h0 => hS.zero_notMem (h0 ▸ hp)

lemma mem_carrier {p : Euc d} (hp : p ∈ S) : p ∈ K.carrier := interior_subset (hS.subset_interior hp)

/-- Points of `S` accumulate at the origin: some point of `S` has smaller norm than `p`. -/
lemma exists_norm_lt {p : Euc d} (hp : p ∈ S) : ∃ q ∈ S, ‖q‖ < ‖p‖ := by
  have hp0 : 0 < ‖p‖ := norm_pos_iff.2 (hS.ne_zero hp)
  obtain ⟨g, hg, hball⟩ := Metric.isOpen_iff.1 isOpen_interior _ hS.zero_mem
  set t : ℝ := min (g / (2 * ‖p‖)) (1 / 2) with ht
  have ht0 : 0 < t := lt_min (by positivity) (by norm_num)
  have hnorm : ‖t • p‖ = t * ‖p‖ := by rw [norm_smul, Real.norm_of_nonneg ht0.le]
  have hx : t • p ∈ K.carrier := by
    refine interior_subset (hball ?_)
    rw [mem_ball_zero_iff, hnorm]
    calc t * ‖p‖ ≤ g / (2 * ‖p‖) * ‖p‖ := mul_le_mul_of_nonneg_right (min_le_left _ _) hp0.le
      _ = g / 2 := by field_simp
      _ < g := half_lt_self hg
  obtain ⟨q, hq, hxq, -⟩ := hS.net _ hx (smul_ne_zero ht0.ne' (hS.ne_zero hp))
  refine ⟨q, hq, ?_⟩
  have h1 : ‖q‖ ≤ ‖t • p‖ + ‖t • p - q‖ := by
    simpa using norm_sub_le (t • p) (t • p - q)
  have h2 : t * ‖p‖ ≤ 1 / 2 * ‖p‖ := mul_le_mul_of_nonneg_right (min_le_right _ _) hp0.le
  rw [hnorm] at h1 hxq
  linarith

/-- The origin belongs to no cell. -/
lemma ne_zero_of_mem_voronoiSet {p x : Euc d} (hp : p ∈ S) (hx : x ∈ voronoiSet K S p) : x ≠ 0 := by
  rintro rfl
  obtain ⟨q, hq, hlt⟩ := hS.exists_norm_lt hp
  have := hx.2 q hq
  simp only [zero_sub, norm_neg] at this
  exact absurd this (not_le.2 hlt)

/-- A point of the cell of `p` is within `min(‖x‖/8, h)` of `p`. -/
lemma dist_le {p x : Euc d} (hp : p ∈ S) (hx : x ∈ voronoiSet K S p) : ‖x - p‖ ≤ ‖x‖ / 8 ∧ ‖x - p‖ ≤ h := by
  obtain ⟨q, hq, h1, h2⟩ := hS.net x hx.1 (hS.ne_zero_of_mem_voronoiSet hp hx)
  exact ⟨(hx.2 q hq).trans h1, (hx.2 q hq).trans h2⟩

lemma norm_le {p x : Euc d} (hp : p ∈ S) (hx : x ∈ voronoiSet K S p) : ‖p‖ ≤ 9 / 8 * ‖x‖ := by
  have h1 := (hS.dist_le hp hx).1
  have h2 : ‖p‖ ≤ ‖x‖ + ‖x - p‖ := by simpa using norm_sub_le x (x - p)
  linarith

lemma le_norm {p x : Euc d} (hp : p ∈ S) (hx : x ∈ voronoiSet K S p) : 7 / 8 * ‖x‖ ≤ ‖p‖ := by
  have h1 := (hS.dist_le hp hx).1
  have h2 : ‖x‖ ≤ ‖p‖ + ‖x - p‖ := by simpa using norm_add_le p (x - p)
  linarith

/-- The finite set of points of `S` that matter for the cell of `p`. -/
lemma finite_relevant {p : Euc d} (hp : p ∈ S) : {q | q ∈ S ∧ ‖p‖ / 3 ≤ ‖q‖}.Finite :=
  hS.finite_far _ (by have := norm_pos_iff.2 (hS.ne_zero hp); positivity)

/-- **The cell is cut out by finitely many bisectors.** Suppose `x ∈ K` satisfies the bisector inequalities of the relevant points.
Then `‖x - p‖ ≤ ‖p‖/3`: otherwise the point `y` of the segment `[p, x]` at distance `‖p‖/3` from `p` has a relevant point
of `S` strictly closer than `p`. All the other points of `S` are too close to `0` to be closer to `x` than `p`. -/
lemma mem_voronoiSet_of_relevant {p x : Euc d} (hp : p ∈ S) (hxK : x ∈ K.carrier)
    (hx : ∀ q, q ∈ S ∧ ‖p‖ / 3 ≤ ‖q‖ → ‖x - p‖ ≤ ‖x - q‖) : x ∈ voronoiSet K S p := by
  have hp0 : 0 < ‖p‖ := norm_pos_iff.2 (hS.ne_zero hp)
  have hnear : ‖x - p‖ ≤ ‖p‖ / 3 := by
    by_contra hcon
    rw [not_le] at hcon
    have hxp : 0 < ‖x - p‖ := (by positivity : 0 < ‖p‖ / 3).trans hcon
    set t : ℝ := ‖p‖ / 3 / ‖x - p‖ with ht
    have ht0 : 0 ≤ t := by positivity
    have ht1 : t ≤ 1 := (div_le_one hxp).2 hcon.le
    set y : Euc d := p + t • (x - p) with hy
    have hyp : y - p = t • (x - p) := by rw [hy, add_sub_cancel_left]
    have hyp' : ‖y - p‖ = ‖p‖ / 3 := by
      rw [hyp, norm_smul, Real.norm_of_nonneg ht0, ht]
      field_simp
    have hyK : y ∈ K.carrier := by
      have := K.convex (hS.mem_carrier hp) hxK (sub_nonneg.2 ht1) ht0 (by ring)
      have e : (1 - t) • p + t • x = y := by
        rw [hy, smul_sub, sub_smul, one_smul]
        abel
      rwa [e] at this
    have hyn1 : 2 / 3 * ‖p‖ ≤ ‖y‖ := by
      have : ‖p‖ ≤ ‖y‖ + ‖y - p‖ := by simpa using norm_sub_le y (y - p)
      linarith
    have hyn2 : ‖y‖ ≤ 4 / 3 * ‖p‖ := by
      have : ‖y‖ ≤ ‖p‖ + ‖y - p‖ := by simpa using norm_add_le p (y - p)
      linarith
    have hy0 : y ≠ 0 := by
      rw [← norm_pos_iff]
      linarith
    obtain ⟨q, hq, hyq, -⟩ := hS.net y hyK hy0
    have hqn : ‖p‖ / 3 ≤ ‖q‖ := by
      have : ‖y‖ ≤ ‖q‖ + ‖y - q‖ := by simpa using norm_add_le q (y - q)
      linarith
    have hxq := hx q ⟨hq, hqn⟩
    -- the bisector inequality passes from `x` and `p` to the point `y` of the segment
    have hyb : ‖y - p‖ ≤ ‖y - q‖ := by
      rw [norm_sub_le_norm_sub_iff] at hxq ⊢
      have hpb : ⟪q - p, p⟫ ≤ (‖q‖ ^ 2 - ‖p‖ ^ 2) / 2 := by
        rw [← norm_sub_le_norm_sub_iff]
        simp
      have e : ⟪q - p, y⟫ = (1 - t) * ⟪q - p, p⟫ + t * ⟪q - p, x⟫ := by
        rw [hy, inner_add_right, inner_smul_right, inner_sub_right]
        ring
      rw [e]
      nlinarith [mul_le_mul_of_nonneg_left hpb (sub_nonneg.2 ht1), mul_le_mul_of_nonneg_left hxq ht0]
    linarith
  refine ⟨hxK, fun q hq => ?_⟩
  by_cases hqn : ‖p‖ / 3 ≤ ‖q‖
  · exact hx q ⟨hq, hqn⟩
  · rw [not_le] at hqn
    have h1 : ‖p‖ ≤ ‖x‖ + ‖x - p‖ := by simpa using norm_sub_le x (x - p)
    have h2 : ‖x‖ ≤ ‖x - q‖ + ‖q‖ := by simpa using norm_add_le (x - q) q
    linarith

/-- The finite set of halfspaces of the cell. -/
noncomputable def halfspaces (hS : IsRadialNet K S h) {p : Euc d} (hp : p ∈ S) : Finset (Euc d × ℝ) := by
  classical
  exact K.halfspaces ∪
    (hS.finite_relevant hp).toFinset.image fun q => (q - p, (‖q‖ ^ 2 - ‖p‖ ^ 2) / 2)

/-- **The Voronoi cell is a polytope**: its finite halfspace representation. -/
theorem voronoiSet_eq {p : Euc d} (hp : p ∈ S) :
    voronoiSet K S p = {x | ∀ r ∈ hS.halfspaces hp, ⟪r.1, x⟫ ≤ r.2} := by
  classical
  ext x
  simp only [halfspaces, mem_ofPred_eq, Finset.mem_union, Finset.mem_image, Set.Finite.mem_toFinset]
  constructor
  · rintro hx r (hr | ⟨q, hq, rfl⟩)
    · have := hx.1
      rw [K.halfspace_rep] at this
      exact this r hr
    · exact (norm_sub_le_norm_sub_iff x p q).1 (hx.2 q hq.1)
  · intro hx
    have hxK : x ∈ K.carrier := by
      rw [K.halfspace_rep]
      exact fun r hr => hx r (Or.inl hr)
    exact hS.mem_voronoiSet_of_relevant hp hxK fun q hq =>
      (norm_sub_le_norm_sub_iff x p q).2 (hx _ (Or.inr ⟨q, hq, rfl⟩))

lemma isClosed_voronoiSet {p : Euc d} (hp : p ∈ S) : IsClosed (voronoiSet K S p) := by
  rw [hS.voronoiSet_eq hp]
  simp only [Set.ofPred_forall]
  exact isClosed_biInter fun r _ => isClosed_le (by fun_prop) continuous_const

lemma convex_voronoiSet {p : Euc d} (hp : p ∈ S) : Convex ℝ (voronoiSet K S p) := by
  rw [hS.voronoiSet_eq hp]
  simp only [Set.ofPred_forall]
  exact convex_iInter₂ fun r _ => convex_halfSpace_le (innerₗ _ r.1).isLinear r.2

/-- `p` is in the interior of its cell. -/
lemma mem_interior_voronoiSet {p : Euc d} (hp : p ∈ S) : p ∈ interior (voronoiSet K S p) := by
  set F : Set (Euc d) := {q | q ∈ S ∧ ‖p‖ / 3 ≤ ‖q‖} \ {p} with hF
  have hFfin : F.Finite := (hS.finite_relevant hp).subset sdiff_subset
  have hO : IsOpen (interior K.carrier ∩ ⋂ q ∈ F, {x : Euc d | ‖x - p‖ < ‖x - q‖}) :=
    isOpen_interior.inter (hFfin.isOpen_biInter fun q _ => isOpen_lt (by fun_prop) (by fun_prop))
  refine mem_interior.2 ⟨_, ?_, hO, hS.subset_interior hp, ?_⟩
  · rintro x ⟨hxK, hx⟩
    refine hS.mem_voronoiSet_of_relevant hp (interior_subset hxK) fun q hq => ?_
    by_cases hqp : q = p
    · rw [hqp]
    · exact (mem_iInter₂.1 hx q ⟨hq, hqp⟩).le
  · refine mem_iInter₂.2 fun q hq => ?_
    have : p - q ≠ 0 := sub_ne_zero.2 (Ne.symm hq.2)
    simpa [norm_pos_iff] using this

/-- The Voronoi cell as a BRG convex polytope. -/
noncomputable def voronoiPolytope (hS : IsRadialNet K S h) {p : Euc d} (hp : p ∈ S) : ConvexPolytope d where
  carrier := voronoiSet K S p
  compact := K.compact.of_isClosed_subset (hS.isClosed_voronoiSet hp) fun _ hx => hx.1
  convex := hS.convex_voronoiSet hp
  interior_nonempty := ⟨p, hS.mem_interior_voronoiSet hp⟩
  halfspaces := hS.halfspaces hp
  halfspace_rep := hS.voronoiSet_eq hp

/-- **Covering**: every point of `K \ {0}` lies in a cell. -/
theorem exists_mem_voronoiSet {x : Euc d} (hx : x ∈ K.carrier) (hx0 : x ≠ 0) :
    ∃ p ∈ S, x ∈ voronoiSet K S p := by
  obtain ⟨p₀, hp₀, hxp₀, -⟩ := hS.net x hx hx0
  have hxn : 0 < ‖x‖ := norm_pos_iff.2 hx0
  have hfin : {q | q ∈ S ∧ ‖x - q‖ ≤ ‖x - p₀‖}.Finite := by
    refine (hS.finite_far (7 / 8 * ‖x‖) (by positivity)).subset fun q hq => ⟨hq.1, ?_⟩
    have : ‖x‖ ≤ ‖q‖ + ‖x - q‖ := by simpa using norm_add_le q (x - q)
    linarith [hq.2]
  obtain ⟨p, hp, hmin⟩ := hfin.exists_minimalFor (fun q => ‖x - q‖) _ ⟨p₀, hp₀, le_rfl⟩
  refine ⟨p, hp.1, hx, fun q hq => ?_⟩
  by_contra hlt
  rw [not_le] at hlt
  exact absurd (hmin ⟨hq, hlt.le.trans hp.2⟩ hlt.le) (not_le.2 hlt)

omit hS in
/-- **Orthogonality**: on the common part of two cells, `q - p` is orthogonal to differences of points. -/
lemma inner_sub_eq_zero {p q x y : Euc d} (hp : p ∈ S) (hq : q ∈ S) (hx : x ∈ voronoiSet K S p ∩ voronoiSet K S q)
    (hy : y ∈ voronoiSet K S p ∩ voronoiSet K S q) : ⟪q - p, x - y⟫ = 0 := by
  have hx1 := (norm_sub_le_norm_sub_iff x p q).1 (hx.1.2 q hq)
  have hx2 := (norm_sub_le_norm_sub_iff x q p).1 (hx.2.2 p hp)
  have hy1 := (norm_sub_le_norm_sub_iff y p q).1 (hy.1.2 q hq)
  have hy2 := (norm_sub_le_norm_sub_iff y q p).1 (hy.2.2 p hp)
  have hneg : ∀ z : Euc d, ⟪p - q, z⟫ = -⟪q - p, z⟫ := fun z => by
    rw [← inner_neg_left, neg_sub]
  rw [hneg] at hx2 hy2
  rw [inner_sub_right]
  linarith

omit hS in
/-- **Disjoint interiors**. -/
theorem disjoint_interior_voronoiSet {p q : Euc d} (hp : p ∈ S) (hq : q ∈ S) (hpq : p ≠ q) :
    Disjoint (interior (voronoiSet K S p)) (interior (voronoiSet K S q)) := by
  rw [Set.disjoint_left]
  intro x hxp hxq
  have hx : x ∈ interior (voronoiSet K S p ∩ voronoiSet K S q) := by
    rw [interior_inter]
    exact ⟨hxp, hxq⟩
  have hcont : Tendsto (fun t : ℝ => x + t • (q - p)) (𝓝 0) (𝓝 x) := by
    have : Continuous fun t : ℝ => x + t • (q - p) := by fun_prop
    simpa using this.tendsto 0
  have hev := hcont.eventually (isOpen_interior.mem_nhds hx)
  obtain ⟨t, ht, ht0⟩ := ((hev.filter_mono nhdsWithin_le_nhds).and
    (self_mem_nhdsWithin : Ioi (0 : ℝ) ∈ 𝓝[>] 0)).exists
  have h1 := inner_sub_eq_zero hp hq (interior_subset ht) (interior_subset hx)
  rw [add_sub_cancel_left, inner_smul_right, real_inner_self_eq_norm_sq] at h1
  have hne : ‖q - p‖ ≠ 0 := norm_ne_zero_iff.2 (sub_ne_zero.2 (Ne.symm hpq))
  have ht0' : t ≠ 0 := (show 0 < t from ht0).ne'
  exact (mul_ne_zero ht0' (pow_ne_zero 2 hne)) h1

end IsRadialNet

end ParameterizedWalk
