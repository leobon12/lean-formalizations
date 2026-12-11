import ParameterizedWalk.NonVacuity.QuasiUniformNet

/-!
# Non-vacuity: Voronoi cells of a net refining towards a compact set (PW-SHAPE2)

PW-GLUE1's radial nets refine towards the origin (`IsRadialNet`). Here the origin is replaced by a compact set `X` with empty
interior, and the norm `‖x‖` by the distance `dist(x, X)`, which is all that the analysis of a cell needs: this function is
`1`-Lipschitz, and it scales linearly along the segment from `x` to a closest point of `X`.

The only input is `IsSetNet K X S h`: `X ⊆ int K` is compact, nonempty, with empty interior, `S ⊆ int K \ X`, only finitely many
points of `S` are at distance `≥ r` from `X`, and every `x ∈ K \ X` has a point of `S` within `min(dist(x, X)/8, h)`.

* `IsSetNet.voronoiSet_eq`: the cell is an intersection of finitely many halfspaces;
* `IsSetNet.voronoiPolytope`: the cell as a BRG `ConvexPolytope`, with `p` in its interior;
* `IsSetNet.dist_le`, `.norm_le`, `.le_norm`: the location of a cell; `exists_mem_voronoiSet`: covering of `K \ X`.

Disjoint interiors and orthogonality do not depend on the net: they are `IsRadialNet.disjoint_interior_voronoiSet` and
`IsRadialNet.inner_sub_eq_zero`.
-/

open Set Metric Filter Topology
open scoped RealInnerProductSpace

namespace ParameterizedWalk

open BouRabeeGwynne

variable {d : ℕ}

/-- `dist(·, X)` is `1`-Lipschitz, in the form used below. -/
lemma infDist_le_add_norm_sub (X : Set (Euc d)) (x y : Euc d) : infDist x X ≤ infDist y X + ‖x - y‖ := by
  rw [← dist_eq_norm]
  exact infDist_le_infDist_add_dist

lemma infDist_le_norm_sub {X : Set (Euc d)} {c : Euc d} (hc : c ∈ X) (x : Euc d) : infDist x X ≤ ‖x - c‖ := by
  rw [← dist_eq_norm]
  exact infDist_le_dist_of_mem hc

/-- `S` is a net of the polytope `K` refining towards the compact set `X`, with mesh `h`. -/
structure IsSetNet (K : ConvexPolytope d) (X S : Set (Euc d)) (h : ℝ) : Prop where
  isCompact : IsCompact X
  nonempty : X.Nonempty
  interior_eq : interior X = ∅
  subset_K : X ⊆ interior K.carrier
  notMem : ∀ p ∈ S, p ∉ X
  subset_interior : S ⊆ interior K.carrier
  finite_far : ∀ r : ℝ, 0 < r → {q | q ∈ S ∧ r ≤ infDist q X}.Finite
  net : ∀ x ∈ K.carrier, x ∉ X → ∃ p ∈ S, ‖x - p‖ ≤ infDist x X / 8 ∧ ‖x - p‖ ≤ h

namespace IsSetNet

variable {K : ConvexPolytope d} {X S : Set (Euc d)} {h : ℝ} (hS : IsSetNet K X S h)
include hS

lemma infDist_pos {x : Euc d} (hx : x ∉ X) : 0 < infDist x X :=
  (hS.isCompact.isClosed.notMem_iff_infDist_pos hS.nonempty).1 hx

lemma infDist_pos_of_mem {p : Euc d} (hp : p ∈ S) : 0 < infDist p X := hS.infDist_pos (hS.notMem p hp)

omit hS in
lemma notMem_of_infDist_pos {x : Euc d} (hx : 0 < infDist x X) : x ∉ X := fun hxX => by
  rw [infDist_zero_of_mem hxX] at hx
  exact lt_irrefl _ hx

lemma mem_carrier {p : Euc d} (hp : p ∈ S) : p ∈ K.carrier := interior_subset (hS.subset_interior hp)

/-- Points of `S` accumulate at every point of `X`: this uses `X ⊆ int K` and that `X` has empty interior. -/
lemma exists_norm_sub_lt {x : Euc d} (hx : x ∈ X) {ε : ℝ} (hε : 0 < ε) : ∃ q ∈ S, ‖x - q‖ < ε := by
  obtain ⟨g, hg, hball⟩ := Metric.isOpen_iff.1 isOpen_interior _ (hS.subset_K hx)
  set a : ℝ := min g (ε / 2) with ha
  have ha0 : 0 < a := lt_min hg (by positivity)
  obtain ⟨y, hya, hyX⟩ : ∃ y ∈ ball x a, y ∉ X := by
    by_contra hcon
    push Not at hcon
    have : x ∈ interior X := mem_interior.2 ⟨ball x a, hcon, isOpen_ball, mem_ball_self ha0⟩
    rw [hS.interior_eq] at this
    exact this
  have hyx : ‖y - x‖ < a := by simpa [dist_eq_norm] using mem_ball.1 hya
  have hyK : y ∈ K.carrier := interior_subset (hball (ball_subset_ball (min_le_left _ _) hya))
  obtain ⟨q, hq, hyq, -⟩ := hS.net y hyK hyX
  refine ⟨q, hq, ?_⟩
  have h1 := infDist_le_norm_sub hx y
  have h2 : ‖x - q‖ ≤ ‖x - y‖ + ‖y - q‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
  rw [norm_sub_rev x y] at h2
  have h3 : a ≤ ε / 2 := min_le_right _ _
  linarith

/-- The set `X` meets no cell. -/
lemma notMem_of_mem_voronoiSet {p x : Euc d} (hp : p ∈ S) (hx : x ∈ voronoiSet K S p) : x ∉ X := by
  intro hxX
  have h1 := hS.infDist_pos_of_mem hp
  have h2 : infDist p X ≤ ‖p - x‖ := infDist_le_norm_sub hxX p
  rw [norm_sub_rev] at h2
  obtain ⟨q, hq, hlt⟩ := hS.exists_norm_sub_lt hxX (lt_of_lt_of_le h1 h2)
  exact absurd (hx.2 q hq) (not_le.2 hlt)

/-- A point of the cell of `p` is within `min(dist(x, X)/8, h)` of `p`. -/
lemma dist_le {p x : Euc d} (hp : p ∈ S) (hx : x ∈ voronoiSet K S p) :
    ‖x - p‖ ≤ infDist x X / 8 ∧ ‖x - p‖ ≤ h := by
  obtain ⟨q, hq, h1, h2⟩ := hS.net x hx.1 (hS.notMem_of_mem_voronoiSet hp hx)
  exact ⟨(hx.2 q hq).trans h1, (hx.2 q hq).trans h2⟩

lemma norm_le {p x : Euc d} (hp : p ∈ S) (hx : x ∈ voronoiSet K S p) : infDist p X ≤ 9 / 8 * infDist x X := by
  have h1 := (hS.dist_le hp hx).1
  have h2 := infDist_le_add_norm_sub X p x
  rw [norm_sub_rev] at h2
  linarith

lemma le_norm {p x : Euc d} (hp : p ∈ S) (hx : x ∈ voronoiSet K S p) : 7 / 8 * infDist x X ≤ infDist p X := by
  have h1 := (hS.dist_le hp hx).1
  have h2 := infDist_le_add_norm_sub X x p
  linarith

/-- The finite set of points of `S` that matter for the cell of `p`. -/
lemma finite_relevant {p : Euc d} (hp : p ∈ S) : {q | q ∈ S ∧ infDist p X / 3 ≤ infDist q X}.Finite :=
  hS.finite_far _ (by have := hS.infDist_pos_of_mem hp; positivity)

/-- **The cell is cut out by finitely many bisectors.** Suppose `x ∈ K` satisfies the bisector inequalities of the relevant points.
Then `‖x - p‖ ≤ dist(p, X)/3`: otherwise the point `y` of the segment `[p, x]` at distance `dist(p, X)/3` from `p` has a relevant
point of `S` strictly closer than `p`. All the other points of `S` are too close to `X` to be closer to `x` than `p`. -/
lemma mem_voronoiSet_of_relevant {p x : Euc d} (hp : p ∈ S) (hxK : x ∈ K.carrier)
    (hx : ∀ q, q ∈ S ∧ infDist p X / 3 ≤ infDist q X → ‖x - p‖ ≤ ‖x - q‖) : x ∈ voronoiSet K S p := by
  have hp0 : 0 < infDist p X := hS.infDist_pos_of_mem hp
  have hnear : ‖x - p‖ ≤ infDist p X / 3 := by
    by_contra hcon
    rw [not_le] at hcon
    have hxp : 0 < ‖x - p‖ := (by positivity : 0 < infDist p X / 3).trans hcon
    set t : ℝ := infDist p X / 3 / ‖x - p‖ with ht
    have ht0 : 0 ≤ t := by positivity
    have ht1 : t ≤ 1 := (div_le_one hxp).2 hcon.le
    set y : Euc d := p + t • (x - p) with hy
    have hyp : y - p = t • (x - p) := by rw [hy, add_sub_cancel_left]
    have hyp' : ‖y - p‖ = infDist p X / 3 := by
      rw [hyp, norm_smul, Real.norm_of_nonneg ht0, ht]
      field_simp
    have hyK : y ∈ K.carrier := by
      have := K.convex (hS.mem_carrier hp) hxK (sub_nonneg.2 ht1) ht0 (by ring)
      have e : (1 - t) • p + t • x = y := by
        rw [hy, smul_sub, sub_smul, one_smul]
        abel
      rwa [e] at this
    have hyn1 : 2 / 3 * infDist p X ≤ infDist y X := by
      have := infDist_le_add_norm_sub X p y
      rw [norm_sub_rev] at this
      linarith
    have hyn2 : infDist y X ≤ 4 / 3 * infDist p X := by
      have := infDist_le_add_norm_sub X y p
      linarith
    have hyX : y ∉ X := notMem_of_infDist_pos (by linarith)
    obtain ⟨q, hq, hyq, -⟩ := hS.net y hyK hyX
    have hqn : infDist p X / 3 ≤ infDist q X := by
      have := infDist_le_add_norm_sub X y q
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
  by_cases hqn : infDist p X / 3 ≤ infDist q X
  · exact hx q ⟨hq, hqn⟩
  · rw [not_le] at hqn
    have h1 := infDist_le_add_norm_sub X p x
    rw [norm_sub_rev] at h1
    have h2 := infDist_le_add_norm_sub X x q
    linarith

/-- The finite set of halfspaces of the cell. -/
noncomputable def halfspaces (hS : IsSetNet K X S h) {p : Euc d} (hp : p ∈ S) : Finset (Euc d × ℝ) := by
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
  set F : Set (Euc d) := {q | q ∈ S ∧ infDist p X / 3 ≤ infDist q X} \ {p} with hF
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
noncomputable def voronoiPolytope (hS : IsSetNet K X S h) {p : Euc d} (hp : p ∈ S) : ConvexPolytope d where
  carrier := voronoiSet K S p
  compact := K.compact.of_isClosed_subset (hS.isClosed_voronoiSet hp) fun _ hx => hx.1
  convex := hS.convex_voronoiSet hp
  interior_nonempty := ⟨p, hS.mem_interior_voronoiSet hp⟩
  halfspaces := hS.halfspaces hp
  halfspace_rep := hS.voronoiSet_eq hp

/-- **Covering**: every point of `K \ X` lies in a cell. -/
theorem exists_mem_voronoiSet {x : Euc d} (hx : x ∈ K.carrier) (hxX : x ∉ X) :
    ∃ p ∈ S, x ∈ voronoiSet K S p := by
  obtain ⟨p₀, hp₀, hxp₀, -⟩ := hS.net x hx hxX
  have hxn : 0 < infDist x X := hS.infDist_pos hxX
  have hfin : {q | q ∈ S ∧ ‖x - q‖ ≤ ‖x - p₀‖}.Finite := by
    refine (hS.finite_far (7 / 8 * infDist x X) (by positivity)).subset fun q hq => ⟨hq.1, ?_⟩
    have := infDist_le_add_norm_sub X x q
    linarith [hq.2]
  obtain ⟨p, hp, hmin⟩ := hfin.exists_minimalFor (fun q => ‖x - q‖) _ ⟨p₀, hp₀, le_rfl⟩
  refine ⟨p, hp.1, hx, fun q hq => ?_⟩
  by_contra hlt
  rw [not_le] at hlt
  exact absurd (hmin ⟨hq, hlt.le.trans hp.2⟩ hlt.le) (not_le.2 hlt)

end IsSetNet

end ParameterizedWalk
