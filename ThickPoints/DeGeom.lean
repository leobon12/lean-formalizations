import ThickPoints.DeDefs

/-!
# The two connected open sets of step D4

In the ball `B(c, 4r)`: the strip `N = {|x_1 - c_1| < r}` and the set `W = {x_0 < c_0 - r} ∪ {x_0 > c_0 + r} ∪ {x_1 > c_1 + r}`,
for two coordinates `i ≠ j` (`i` is "`0`", `j` is "`1`").
-/

open Set Topology

namespace ThickPoints.De
variable {d : ℕ}

/-- The point `c + a e_i + b e_j`. -/
noncomputable def pt (c : Sp d) (i j : Fin d) (a b : ℝ) : Sp d := c + (EuclideanSpace.single i a + EuclideanSpace.single j b)

theorem pt_fst (c : Sp d) {i j : Fin d} (h : i ≠ j) (a b : ℝ) : pt c i j a b i = c i + a := by simp [pt, h]
theorem pt_snd (c : Sp d) {i j : Fin d} (h : i ≠ j) (a b : ℝ) : pt c i j a b j = c j + b := by simp [pt, h.symm]

theorem pt_mem (c : Sp d) (i j : Fin d) {a b R : ℝ} (h : |a| + |b| < R) : pt c i j a b ∈ Metric.ball c R := by
  rw [Metric.mem_ball, dist_eq_norm, pt, add_sub_cancel_left]
  refine (norm_add_le _ _).trans_lt ?_
  simpa using h

theorem convex_lt (i : Fin d) (a : ℝ) : Convex ℝ {x : Sp d | x i < a} :=
  convex_halfSpace_lt (f := fun x : Sp d => x i) ⟨fun _ _ => rfl, fun _ _ => rfl⟩ a

theorem convex_gt (i : Fin d) (a : ℝ) : Convex ℝ {x : Sp d | a < x i} :=
  convex_halfSpace_gt (f := fun x : Sp d => x i) ⟨fun _ _ => rfl, fun _ _ => rfl⟩ a

theorem open_lt (i : Fin d) (a : ℝ) : IsOpen {x : Sp d | x i < a} := isOpen_lt (by fun_prop) continuous_const
theorem open_gt (i : Fin d) (a : ℝ) : IsOpen {x : Sp d | a < x i} := isOpen_lt continuous_const (by fun_prop)

/-- The strip in the ball. -/
def stripN (c : Sp d) (j : Fin d) (r : ℝ) : Set (Sp d) := Metric.ball c (4 * r) ∩ ({x | c j - r < x j} ∩ {x | x j < c j + r})

/-- The three pieces around it. -/
def aroundW (c : Sp d) (i j : Fin d) (r : ℝ) : Set (Sp d) :=
  (Metric.ball c (4 * r) ∩ {x | x i < c i - r} ∪ Metric.ball c (4 * r) ∩ {x | c j + r < x j}) ∪ Metric.ball c (4 * r) ∩ {x | c i + r < x i}

theorem isOpen_stripN (c : Sp d) (j : Fin d) (r : ℝ) : IsOpen (stripN c j r) :=
  Metric.isOpen_ball.inter ((open_gt _ _).inter (open_lt _ _))

theorem isOpen_aroundW (c : Sp d) (i j : Fin d) (r : ℝ) : IsOpen (aroundW c i j r) :=
  ((Metric.isOpen_ball.inter (open_lt _ _)).union (Metric.isOpen_ball.inter (open_gt _ _))).union (Metric.isOpen_ball.inter (open_gt _ _))

theorem isConnected_stripN (c : Sp d) (j : Fin d) {r : ℝ} (hr : 0 < r) : IsConnected (stripN c j r) :=
  ⟨⟨c, Metric.mem_ball_self (by linarith), by simp [hr], by simp [hr]⟩,
    ((convex_ball c (4 * r)).inter ((convex_gt _ _).inter (convex_lt _ _))).isPreconnected⟩

theorem isConnected_aroundW (c : Sp d) {i j : Fin d} (h : i ≠ j) {r : ℝ} (hr : 0 < r) : IsConnected (aroundW c i j r) := by
  have hb : |3 / 2 * r| = 3 / 2 * r := abs_of_pos (by linarith)
  have hb' : |-(3 / 2 * r)| = 3 / 2 * r := by rw [abs_neg, hb]
  have m1 : pt c i j (-(3 / 2 * r)) (3 / 2 * r) ∈ Metric.ball c (4 * r) := pt_mem _ _ _ (by rw [hb, hb']; linarith)
  have m2 : pt c i j (3 / 2 * r) (3 / 2 * r) ∈ Metric.ball c (4 * r) := pt_mem _ _ _ (by rw [hb]; linarith)
  have k1 : pt c i j (-(3 / 2 * r)) (3 / 2 * r) ∈ {x : Sp d | x i < c i - r} := by rw [mem_ofPred_eq, pt_fst c h]; linarith
  have k2 : pt c i j (-(3 / 2 * r)) (3 / 2 * r) ∈ {x : Sp d | c j + r < x j} := by rw [mem_ofPred_eq, pt_snd c h]; linarith
  have k3 : pt c i j (3 / 2 * r) (3 / 2 * r) ∈ {x : Sp d | c j + r < x j} := by rw [mem_ofPred_eq, pt_snd c h]; linarith
  have k4 : pt c i j (3 / 2 * r) (3 / 2 * r) ∈ {x : Sp d | c i + r < x i} := by rw [mem_ofPred_eq, pt_fst c h]; linarith
  refine ⟨⟨_, Or.inl (Or.inl ⟨m1, k1⟩)⟩, ?_⟩
  exact IsPreconnected.union _ (Or.inr ⟨m2, k3⟩) ⟨m2, k4⟩
    (IsPreconnected.union _ ⟨m1, k1⟩ ⟨m1, k2⟩ ((convex_ball _ _).inter (convex_lt _ _)).isPreconnected
      ((convex_ball _ _).inter (convex_gt _ _)).isPreconnected) ((convex_ball _ _).inter (convex_gt _ _)).isPreconnected

/-- Where the strip meets the set around it, the coordinate `i` is far from `c_i`. -/
theorem inter_subset (c : Sp d) (i j : Fin d) (r : ℝ) {x : Sp d} (hN : x ∈ stripN c j r) (hW : x ∈ aroundW c i j r) :
    x i ≤ c i - r ∨ c i + r ≤ x i := by
  rcases hW with (⟨-, h⟩ | ⟨-, h⟩) | ⟨-, h⟩
  · exact Or.inl (le_of_lt h)
  · have h1 : x j < c j + r := hN.2.2
    have h2 : c j + r < x j := h
    linarith
  · exact Or.inr (le_of_lt h)

/-- The left end of the strip: open, not empty, inside both sets. -/
theorem left_end (c : Sp d) {i j : Fin d} (h : i ≠ j) {r : ℝ} (hr : 0 < r) :
    IsOpen (stripN c j r ∩ {x | x i < c i - r}) ∧ (stripN c j r ∩ {x | x i < c i - r}).Nonempty := by
  refine ⟨(isOpen_stripN c j r).inter (open_lt _ _), pt c i j (-(2 * r)) 0, ⟨pt_mem _ _ _ ?_, ?_, ?_⟩, ?_⟩
  · rw [abs_neg, abs_of_pos (by linarith : 0 < 2 * r), abs_zero]; linarith
  · rw [mem_ofPred_eq, pt_snd c h]; linarith
  · rw [mem_ofPred_eq, pt_snd c h]; linarith
  · rw [mem_ofPred_eq, pt_fst c h]; linarith

/-- The right end of the strip. -/
theorem right_end (c : Sp d) {i j : Fin d} (h : i ≠ j) {r : ℝ} (hr : 0 < r) :
    IsOpen (stripN c j r ∩ {x | c i + r < x i}) ∧ (stripN c j r ∩ {x | c i + r < x i}).Nonempty := by
  refine ⟨(isOpen_stripN c j r).inter (open_gt _ _), pt c i j (2 * r) 0, ⟨pt_mem _ _ _ ?_, ?_, ?_⟩, ?_⟩
  · rw [abs_of_pos (by linarith : 0 < 2 * r), abs_zero]; linarith
  · rw [mem_ofPred_eq, pt_snd c h]; linarith
  · rw [mem_ofPred_eq, pt_snd c h]; linarith
  · rw [mem_ofPred_eq, pt_fst c h]; linarith

end ThickPoints.De
