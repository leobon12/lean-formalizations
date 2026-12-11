import PositiveQMetric.S18.C7Defs

/-!
# C7-Design, part 2: a Euclidean witness of every C7 label clause, and the profile is used

On the Euclidean metric `t18o11M d` (`d ≥ 2`), label `z = 0`, `r = 1`, connector factor `wm = 8`:
* the path `P τ = (τ − 5) e₀` on `[0, 10]` (unit speed, a geodesic; ends at `ρ = 5 > 4r`; deep visit
  `P 5 = 0`);
* the profile `f = (8/ξ) g(ρ)` with `g` a plateau `= 1` on `[1.2, 1.9375]`, `= 0` off
  `(1.1, 63/32)`: signed support in the open annulus `{1 < ρ < 2}`;
* charges `m = 1/2` (shell `[1/2, 1]`), `mO = 4` (shell `[4, 8]`), `aI = 1/2`.

The only entrance into the contact ball `{ρ ≤ 2}` is `τ = 3` (`P 3 = −2e₀`), the last visit is `τ = 7`
(`P 7 = 2e₀`), and the five-segment connector `−2e₀ → −s e₀ → −s e₀ + s e₁ → s e₀ + s e₁ → s e₀ → 2e₀`
(`s = 31/16`, on the plateau) costs `< 1/4 = aI/2`, while the plain distance is `4`.

* `c7_toy_clauses`: all `C7LabelClauses` hold simultaneously (consistency, deliverable (b));
* `c7_insertion_uses_profile`: the insertion bound holds and the unweighted bound fails at the same
  pair (deliverable (a), the converse of `audj2_c6_insertion_profile_free`);
* `c7_toy_zeroProfile_not`: with the zero profile the clauses fail (O1-Deep's zero-profile caveat).
-/

set_option autoImplicit false

noncomputable section

namespace PositiveQMetric

open Set MeasureTheory
open scoped _root_.ENNReal
open Assembly Interfaces HigherDimLQGMetric
open LQGMetric.MetricGeometry

section Toy

variable {d : ℕ}

/-! ## Plane points -/

/-- The first axis. -/
def c7i0 (hd : 2 ≤ d) : Fin d := ⟨0, by omega⟩

/-- The second axis. -/
def c7i1 (hd : 2 ≤ d) : Fin d := ⟨1, by omega⟩

theorem c7i01_ne (hd : 2 ≤ d) : c7i0 hd ≠ c7i1 hd := by
  simp [c7i0, c7i1, Fin.ext_iff]

/-- The plane point `a e₀ + b e₁`. -/
def c7Pt (hd : 2 ≤ d) (a b : ℝ) : Space d :=
  EuclideanSpace.single (c7i0 hd) a + EuclideanSpace.single (c7i1 hd) b

theorem c7Pt_coord (hd : 2 ≤ d) (a b : ℝ) (j : Fin d) :
    c7Pt hd a b j = (if j = c7i0 hd then a else 0) + (if j = c7i1 hd then b else 0) := by
  simp [c7Pt, PiLp.single_apply]

theorem c7Pt_coord0 (hd : 2 ≤ d) (a b : ℝ) : c7Pt hd a b (c7i0 hd) = a := by
  simp [c7Pt_coord, c7i01_ne hd]

theorem c7Pt_coord1 (hd : 2 ≤ d) (a b : ℝ) : c7Pt hd a b (c7i1 hd) = b := by
  simp [c7Pt_coord, (c7i01_ne hd).symm]

theorem c7Pt_coordo (hd : 2 ≤ d) (a b : ℝ) {j : Fin d} (h0 : j ≠ c7i0 hd) (h1 : j ≠ c7i1 hd) :
    c7Pt hd a b j = 0 := by
  simp [c7Pt_coord, h0, h1]

theorem c7Pt_cr (hd : 2 ≤ d) (a b : ℝ) : cubicalRadius (c7Pt hd a b) = max |a| |b| := by
  apply le_antisymm
  · refine t18o11_cr_le_of _ (le_max_of_le_left (abs_nonneg a)) fun j => ?_
    by_cases h0 : j = c7i0 hd
    · subst h0
      rw [c7Pt_coord0]
      exact le_max_left _ _
    · by_cases h1 : j = c7i1 hd
      · subst h1
        rw [c7Pt_coord1]
        exact le_max_right _ _
      · rw [c7Pt_coordo hd a b h0 h1, abs_zero]
        exact le_max_of_le_left (abs_nonneg a)
  · apply max_le
    · have h := t18o11_abs_le_cr (c7Pt hd a b) (c7i0 hd)
      rwa [c7Pt_coord0] at h
    · have h := t18o11_abs_le_cr (c7Pt hd a b) (c7i1 hd)
      rwa [c7Pt_coord1] at h

theorem c7Pt_ext {x y : Space d} (h : ∀ j, x j = y j) : x = y := by
  ext j
  exact h j

theorem c7Pt_sub (hd : 2 ≤ d) (a b a' b' : ℝ) :
    c7Pt hd a b - c7Pt hd a' b' = c7Pt hd (a - a') (b - b') := by
  refine c7Pt_ext fun j => ?_
  simp only [PiLp.sub_apply, c7Pt_coord]
  split_ifs <;> ring

theorem c7Pt_norm_le (hd : 2 ≤ d) (a b : ℝ) : ‖c7Pt hd a b‖ ≤ |a| + |b| := by
  unfold c7Pt
  refine (norm_add_le _ _).trans ?_
  simp

theorem c7Pt_edist_le (hd : 2 ≤ d) (a b a' b' : ℝ) :
    edist (c7Pt hd a b) (c7Pt hd a' b') ≤ ENNReal.ofReal (|a - a'| + |b - b'|) := by
  rw [edist_dist, dist_eq_norm, c7Pt_sub]
  exact ENNReal.ofReal_le_ofReal (c7Pt_norm_le hd _ _)

theorem c7Pt_edist_ge (hd : 2 ≤ d) (a b a' b' : ℝ) :
    ENNReal.ofReal (max |a - a'| |b - b'|) ≤ edist (c7Pt hd a b) (c7Pt hd a' b') := by
  rw [edist_dist, dist_eq_norm, c7Pt_sub, ← c7Pt_cr hd]
  exact ENNReal.ofReal_le_ofReal (cubicalRadius_le_norm _)

theorem c7_seg_pt (hd : 2 ≤ d) (a b a' b' t : ℝ) :
    t18o11Seg (c7Pt hd a b) (c7Pt hd a' b') t =
      c7Pt hd (a + t * (a' - a)) (b + t * (b' - b)) := by
  refine c7Pt_ext fun j => ?_
  simp only [t18o11Seg, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul, c7Pt_coord]
  split_ifs <;> ring

/-! ## The profile -/

/-- The radial plateau: `1` on `[1.2, 1.9375]`, `0` off `(1.1, 63/32)`. -/
def c7g (x : ℝ) : ℝ := max 0 (min 1 (min (10 * x - 11) (63 - 32 * x)))

theorem c7g_cont : Continuous c7g := by
  unfold c7g
  exact continuous_const.max (continuous_const.min
    (((continuous_const.mul continuous_id).sub continuous_const).min
      (continuous_const.sub (continuous_const.mul continuous_id))))

theorem c7g_nonneg (x : ℝ) : 0 ≤ c7g x := le_max_left _ _

theorem c7g_plateau : c7g (31 / 16) = 1 := by
  unfold c7g
  norm_num

theorem c7g_eq_zero {x : ℝ} (h : x ≤ 11 / 10 ∨ 63 / 32 ≤ x) : c7g x = 0 := by
  unfold c7g
  apply max_eq_left
  apply min_le_of_right_le
  rcases h with h | h
  · exact min_le_of_left_le (by linarith)
  · exact min_le_of_right_le (by linarith)

/-- The toy profile `f = (8/ξ) g(ρ(· − 0))`. -/
def c7f (ξ : ℝ) (w : Space d) : ℝ := 8 / ξ * c7g (cubicalRadius (w - 0))

theorem c7f_weight {ξ : ℝ} (hξ : 0 < ξ) (w : Space d) :
    Real.exp (-ξ * c7f ξ w) = Real.exp (-8 * c7g (cubicalRadius (w - 0))) := by
  unfold c7f
  congr 1
  field_simp

theorem c7_tsupport (ξ : ℝ) :
    tsupport (c7f (d := d) ξ) ⊆
      {w | 11 / 10 ≤ cubicalRadius (w - 0) ∧ cubicalRadius (w - 0) ≤ 63 / 32} := by
  have hc : Continuous fun w : Space d => cubicalRadius (w - 0) :=
    s18_continuous_cubicalRadius_sub 0
  refine closure_minimal ?_ ((isClosed_le continuous_const hc).inter (isClosed_le hc
    continuous_const))
  intro w hw
  by_contra hno
  apply hw
  have : c7g (cubicalRadius (w - 0)) = 0 := by
    apply c7g_eq_zero
    simp only [Set.mem_ofPred_eq, not_and_or, not_le] at hno
    rcases hno with h | h
    · left; linarith
    · right; linarith
  show 8 / ξ * c7g (cubicalRadius (w - 0)) = 0
  rw [this, mul_zero]

theorem c7_exp8 : Real.exp (-8) ≤ 1 / 256 := by
  have h1 : (2 : ℝ) ≤ Real.exp 1 := by
    have := Real.add_one_le_exp (1 : ℝ); linarith
  have h8 : Real.exp 8 = Real.exp 1 ^ 8 := by
    rw [← Real.exp_nat_mul]; norm_num
  have h256 : (256 : ℝ) ≤ Real.exp 8 := by
    rw [h8]
    calc (256 : ℝ) = 2 ^ 8 := by norm_num
      _ ≤ Real.exp 1 ^ 8 := pow_le_pow_left₀ (by norm_num) h1 8
  rw [Real.exp_neg, inv_eq_one_div]
  exact one_div_le_one_div_of_le (by norm_num) h256

/-! ## The path -/

/-- The path `P τ = (τ − 5) e₀`. -/
def c7P (hd : 2 ≤ d) (τ : ℝ) : Space d := c7Pt hd (-5) 0 + τ • c7Pt hd 1 0

theorem c7P_eq (hd : 2 ≤ d) (τ : ℝ) : c7P hd τ = c7Pt hd (τ - 5) 0 := by
  refine c7Pt_ext fun j => ?_
  simp only [c7P, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, c7Pt_coord]
  split_ifs <;> ring

theorem c7P_cont (hd : 2 ≤ d) : Continuous (c7P (d := d) hd) := by
  unfold c7P
  exact continuous_const.add (continuous_id.smul continuous_const)

theorem c7P_cr (hd : 2 ≤ d) (τ : ℝ) : cubicalRadius (c7P hd τ - 0) = |τ - 5| := by
  rw [sub_zero, c7P_eq, c7Pt_cr, abs_zero]
  exact max_eq_left (abs_nonneg _)

theorem c7P_edist (hd : 2 ≤ d) {s t : ℝ} (hst : s ≤ t) :
    edist (c7P hd s) (c7P hd t) = ENNReal.ofReal (t - s) := by
  rw [c7P_eq, c7P_eq]
  have e1 : |s - 5 - (t - 5)| = t - s := by
    rw [show s - 5 - (t - 5) = -(t - s) by ring, abs_neg, abs_of_nonneg (by linarith)]
  apply le_antisymm
  · refine (c7Pt_edist_le hd _ _ _ _).trans (le_of_eq ?_)
    rw [e1, sub_self, abs_zero, add_zero]
  · refine le_trans (le_of_eq ?_) (c7Pt_edist_ge hd _ _ _ _)
    rw [e1, sub_self, abs_zero, max_eq_left (by linarith)]

/-! ## The charged shells -/

theorem c7_cr_sub_ge (a b : Space d) :
    cubicalRadius a - cubicalRadius b ≤ cubicalRadius (a - b) := by
  unfold cubicalRadius
  have : (fun i => (a - b) i) = (fun i => a i) - (fun i => b i) := by
    funext i; simp
  rw [this]
  exact norm_sub_norm_le _ _

/-- In the Euclidean metric every shell `[r, 2r]` costs at least `r` to cross. -/
theorem c7_toy_cross (z : Space d) {r m : ℝ} (hm : m ≤ r) :
    MiddleShellLowerCrossing (t18o11M d) z r m := by
  intro x y hx hy
  rw [t18o11M_apply, edist_dist, dist_eq_norm]
  refine ENNReal.ofReal_le_ofReal (hm.trans ?_)
  have h1 := c7_cr_sub_ge (y - z) (x - z)
  have h2 : y - z - (x - z) = -(x - y) := by abel
  rw [h2, show cubicalRadius (-(x - y)) = cubicalRadius (x - y) by
    unfold cubicalRadius; rw [show (fun i => (-(x - y)) i) = -(fun i => (x - y) i) by
      funext i; simp]; exact norm_neg _] at h1
  have h3 := cubicalRadius_le_norm (x - y)
  linarith

/-! ## The connector -/

/-- The toy weight. -/
def c7w (ξ : ℝ) (w : Space d) : ℝ := Real.exp (-ξ * c7f ξ w)

theorem c7_seg_bound (hd : 2 ≤ d) {ξ : ℝ} (hξ : 0 < ξ) (U : Set (Space d))
    (hU : ∀ a b : ℝ, max |a| |b| ≤ 2 → c7Pt hd a b ∈ U) (a b a' b' B ℓ : ℝ) (hB0 : 0 ≤ B)
    (hℓ : |a - a'| + |b - b'| ≤ ℓ)
    (hmax : ∀ t ∈ Icc (0 : ℝ) 1, max |a + t * (a' - a)| |b + t * (b' - b)| ≤ 2)
    (hB : ∀ t ∈ Icc (0 : ℝ) 1,
      Real.exp (-8 * c7g (max |a + t * (a' - a)| |b + t * (b' - b)|)) ≤ B) :
    (t18o11M d).weightedDistOn (c7w ξ) U (c7Pt hd a b, c7Pt hd a' b') ≤
      ENNReal.ofReal (B * ℓ) := by
  have h := t18o11_weighted_le_seg (c7w ξ) U (c7Pt hd a b) (c7Pt hd a' b') (B := B)
    (fun t ht => by rw [c7_seg_pt]; exact hU _ _ (hmax t ht))
    (fun t ht => by
      rw [c7_seg_pt, c7w, c7f_weight hξ, sub_zero, c7Pt_cr]
      exact hB t ht)
  refine h.trans ?_
  rw [ENNReal.ofReal_mul hB0]
  exact mul_le_mul' le_rfl ((c7Pt_edist_le hd _ _ _ _).trans (ENNReal.ofReal_le_ofReal hℓ))

theorem c7_weight_le_one (x : ℝ) : Real.exp (-8 * c7g x) ≤ 1 := by
  rw [Real.exp_le_one_iff]
  nlinarith [c7g_nonneg x]

theorem c7_abs_le {x c : ℝ} (h1 : -c ≤ x) (h2 : x ≤ c) : |x| ≤ c := abs_le.2 ⟨h1, h2⟩

theorem c7_max_eq_l {x y s : ℝ} (hx : |x| = s) (hy : |y| ≤ s) : max |x| |y| = s := by
  rw [max_eq_left (hx ▸ hy)]; exact hx

theorem c7_max_eq_r {x y s : ℝ} (hx : |x| ≤ s) (hy : |y| = s) : max |x| |y| = s := by
  rw [max_eq_right (hy ▸ hx)]; exact hy

theorem c7_plateau_w {x : ℝ} (hx : x = 31 / 16) : Real.exp (-8 * c7g x) ≤ Real.exp (-8) := by
  rw [hx, c7g_plateau, mul_one]

/-- **The connector through the plateau costs `< 1/4`.** -/
theorem c7_toy_connector (hd : 2 ≤ d) {ξ : ℝ} (hξ : 0 < ξ) (U : Set (Space d))
    (hU : ∀ a b : ℝ, max |a| |b| ≤ 2 → c7Pt hd a b ∈ U) :
    (t18o11M d).weightedDistOn (c7w ξ) U (c7Pt hd (-2) 0, c7Pt hd 2 0) <
      ENNReal.ofReal (1 / 4) := by
  set W := fun x y : Space d => (t18o11M d).weightedDistOn (c7w ξ) U (x, y) with hW
  have tri : ∀ x y z : Space d, W x z ≤ W x y + W y z := fun x y z =>
    HigherDimLQGMetric.weylDistOn_triangle (w := c7w ξ ∘ (t18o11M d).val)
      (S := (t18o11M d).pt '' U) _ _ _
  have he := c7_exp8
  have he0 : 0 ≤ Real.exp (-8) := (Real.exp_pos _).le
  have s1 : W (c7Pt hd (-2) 0) (c7Pt hd (-(31 / 16)) 0) ≤ ENNReal.ofReal (1 * (1 / 16)) := by
    refine c7_seg_bound hd hξ U hU _ _ _ _ 1 (1 / 16) zero_le_one ?_ (fun t ht => ?_)
      (fun t _ => c7_weight_le_one _)
    · rw [sub_self, abs_zero, add_zero]
      exact c7_abs_le (by norm_num) (by norm_num)
    · obtain ⟨h0, h1⟩ := ht
      exact max_le (c7_abs_le (by linarith) (by linarith)) (c7_abs_le (by linarith) (by linarith))
  have s2 : W (c7Pt hd (-(31 / 16)) 0) (c7Pt hd (-(31 / 16)) (31 / 16)) ≤
      ENNReal.ofReal (Real.exp (-8) * (31 / 16)) := by
    refine c7_seg_bound hd hξ U hU _ _ _ _ _ _ he0 ?_ (fun t ht => ?_) (fun t ht => ?_)
    · rw [sub_self, abs_zero, zero_add]
      exact (c7_abs_le (by norm_num) (by norm_num))
    · obtain ⟨h0, h1⟩ := ht
      exact max_le (c7_abs_le (by linarith) (by linarith)) (c7_abs_le (by linarith) (by linarith))
    · obtain ⟨h0, h1⟩ := ht
      refine c7_plateau_w (c7_max_eq_l ?_ (c7_abs_le (by linarith) (by linarith)))
      rw [abs_eq (by norm_num)]; right; ring
  have s3 : W (c7Pt hd (-(31 / 16)) (31 / 16)) (c7Pt hd (31 / 16) (31 / 16)) ≤
      ENNReal.ofReal (Real.exp (-8) * (31 / 8)) := by
    refine c7_seg_bound hd hξ U hU _ _ _ _ _ _ he0 ?_ (fun t ht => ?_) (fun t ht => ?_)
    · rw [sub_self, abs_zero, add_zero]
      exact (c7_abs_le (by norm_num) (by norm_num))
    · obtain ⟨h0, h1⟩ := ht
      exact max_le (c7_abs_le (by linarith) (by linarith)) (c7_abs_le (by linarith) (by linarith))
    · obtain ⟨h0, h1⟩ := ht
      refine c7_plateau_w (c7_max_eq_r (c7_abs_le (by linarith) (by linarith)) ?_)
      rw [abs_eq (by norm_num)]; left; ring
  have s4 : W (c7Pt hd (31 / 16) (31 / 16)) (c7Pt hd (31 / 16) 0) ≤
      ENNReal.ofReal (Real.exp (-8) * (31 / 16)) := by
    refine c7_seg_bound hd hξ U hU _ _ _ _ _ _ he0 ?_ (fun t ht => ?_) (fun t ht => ?_)
    · rw [sub_self, abs_zero, zero_add]
      exact (c7_abs_le (by norm_num) (by norm_num))
    · obtain ⟨h0, h1⟩ := ht
      exact max_le (c7_abs_le (by linarith) (by linarith)) (c7_abs_le (by linarith) (by linarith))
    · obtain ⟨h0, h1⟩ := ht
      refine c7_plateau_w (c7_max_eq_l ?_ (c7_abs_le (by linarith) (by linarith)))
      rw [abs_eq (by norm_num)]; left; ring
  have s5 : W (c7Pt hd (31 / 16) 0) (c7Pt hd 2 0) ≤ ENNReal.ofReal (1 * (1 / 16)) := by
    refine c7_seg_bound hd hξ U hU _ _ _ _ 1 (1 / 16) zero_le_one ?_ (fun t ht => ?_)
      (fun t _ => c7_weight_le_one _)
    · rw [sub_self, abs_zero, add_zero]
      exact c7_abs_le (by norm_num) (by norm_num)
    · obtain ⟨h0, h1⟩ := ht
      exact max_le (c7_abs_le (by linarith) (by linarith)) (c7_abs_le (by linarith) (by linarith))
  have hchain : W (c7Pt hd (-2) 0) (c7Pt hd 2 0) ≤
      ENNReal.ofReal (1 * (1 / 16)) + (ENNReal.ofReal (Real.exp (-8) * (31 / 16)) +
        (ENNReal.ofReal (Real.exp (-8) * (31 / 8)) +
          (ENNReal.ofReal (Real.exp (-8) * (31 / 16)) + ENNReal.ofReal (1 * (1 / 16))))) :=
    (tri _ (c7Pt hd (-(31 / 16)) 0) _).trans (add_le_add s1
      ((tri _ (c7Pt hd (-(31 / 16)) (31 / 16)) _).trans (add_le_add s2
        ((tri _ (c7Pt hd (31 / 16) (31 / 16)) _).trans (add_le_add s3
          ((tri _ (c7Pt hd (31 / 16) 0) _).trans (add_le_add s4 s5)))))))
  refine lt_of_le_of_lt hchain ?_
  rw [← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  rw [ENNReal.ofReal_lt_ofReal_iff (by norm_num)]
  linarith

/-! ## The label clauses -/

theorem c7_ball_iff (hd : 2 ≤ d) (τ : ℝ) :
    c7P hd τ ∈ s18CBall (0 : Space d) (4 * (1 / 2)) ↔ 3 ≤ τ ∧ τ ≤ 7 := by
  show cubicalRadius (c7P hd τ - 0) ≤ 4 * (1 / 2) ↔ _
  rw [c7P_cr, abs_le]
  constructor
  · rintro ⟨h1, h2⟩; constructor <;> linarith
  · rintro ⟨h1, h2⟩; constructor <;> linarith

theorem c7_lastVisit (hd : 2 ≤ d) :
    s18pdLastVisit (c7P (d := d) hd) 10 (s18CBall (0 : Space d) (4 * (1 / 2))) = 7 := by
  unfold s18pdLastVisit
  have hset : {τ : ℝ | τ ∈ Icc 0 10 ∧ c7P (d := d) hd τ ∈ s18CBall (0 : Space d) (4 * (1 / 2))} =
      Icc 3 7 := by
    ext τ
    show (τ ∈ Icc (0 : ℝ) 10 ∧ _) ↔ _
    rw [c7_ball_iff]
    constructor
    · rintro ⟨-, h⟩; exact h
    · rintro ⟨h1, h2⟩; exact ⟨⟨by linarith, by linarith⟩, h1, h2⟩
  rw [hset, csSup_Icc (by norm_num)]

theorem c7_toy_ins (hd : 2 ≤ d) {ξ : ℝ} (hξ : 0 < ξ) :
    ∀ τ ∈ Ioo (0 : ℝ) 10, c7P hd τ ∈ s18CBall (0 : Space d) (4 * (1 / 2)) → ∀ σ : ℝ, 0 ≤ σ →
      σ < τ → 2 * 4 * (1 / 2) ≤ cubicalRadius (c7P hd σ - 0) →
      (∀ s ∈ Ico σ τ, c7P hd s ∉ s18CBall (0 : Space d) (4 * (1 / 2))) →
      (t18o11M d).weightedDistOn (fun w => Real.exp (-ξ * c7f ξ w))
        (s18CBall (0 : Space d) (2 * 8 * (1 / 2)))
        (c7P hd τ, c7P hd (s18pdLastVisit (c7P hd) 10 (s18CBall (0 : Space d) (4 * (1 / 2))))) <
        ENNReal.ofReal (1 / 2 / 2) := by
  intro τ _ hin σ _ hστ _ hgap
  have hτ3 : τ = 3 := by
    obtain ⟨h3, h7⟩ := (c7_ball_iff hd τ).1 hin
    refine le_antisymm ?_ h3
    by_contra hlt
    push Not at hlt
    apply hgap (max σ 3) ⟨le_max_left _ _, max_lt hστ hlt⟩
    exact (c7_ball_iff hd _).2 ⟨le_max_right _ _, (max_lt hστ hlt).le.trans h7⟩
  have e3 : c7P hd 3 = c7Pt hd (-2) 0 := by rw [c7P_eq]; norm_num
  have e7 : c7P hd 7 = c7Pt hd 2 0 := by rw [c7P_eq]; norm_num
  rw [c7_lastVisit, hτ3, e3, e7, show (1 : ℝ) / 2 / 2 = 1 / 4 by norm_num]
  refine c7_toy_connector hd hξ _ fun a b hab => ?_
  show cubicalRadius (c7Pt hd a b - 0) ≤ 2 * 8 * (1 / 2)
  rw [sub_zero, c7Pt_cr]
  linarith

theorem c7_toy_speed (hd : 2 ≤ d) (s t : ℝ) (hst : s ≤ t) :
    (t18o11M d) (c7P hd s, c7P hd t) ≤ ENNReal.ofReal (t - s) := by
  rw [t18o11M_apply, c7P_edist hd hst]

theorem c7_toy_geo (hd : 2 ≤ d) (U : Set (Space d)) (s t : ℝ) (hst : s ≤ t) :
    ENNReal.ofReal (t - s) ≤ (t18o11M d).weightedDistOn (fun _ => 1) U (c7P hd s, c7P hd t) := by
  have h := t18pdc3bR4_le_weightedDistOn (t18o11M d) (fun _ => (1 : ℝ)) U (c := 1)
    (fun _ _ => le_rfl) (c7P hd s) (c7P hd t)
  rw [ENNReal.ofReal_one, one_mul, t18o11M_apply, c7P_edist hd hst] at h
  exact h

theorem c7_toy_suppA (ξ : ℝ) :
    tsupport (c7f (d := d) ξ) ⊆
      {w | 1 < cubicalRadius (w - 0) ∧ cubicalRadius (w - 0) < 2 * 1} := fun w hw => by
  have h := c7_tsupport (d := d) ξ hw
  exact ⟨by linarith [h.1], by linarith [h.2]⟩

/-- **(b) The Euclidean witness satisfies every C7 label clause simultaneously.** -/
theorem c7_toy_clauses (hd : 2 ≤ d) {ξ : ℝ} (hξ : 0 < ξ) :
    C7LabelClauses (t18o11M d) ξ (c7f ξ) 0 1 8 (1 / 2) 4 (1 / 2) (c7P hd) 10 5 where
  hr := one_pos
  hξ := hξ.le
  hwm := le_rfl
  hL := by norm_num
  hsuppA := c7_toy_suppA ξ
  hxfar := by rw [c7P_cr]; norm_num
  hyfar := by rw [c7P_cr]; norm_num
  hτ₀ := ⟨by norm_num, by norm_num⟩
  hvisit := by rw [c7P_cr]; norm_num
  hlow := c7_toy_cross 0 le_rfl
  hlowO := c7_toy_cross 0 (by norm_num)
  hm := by norm_num
  hmO := by norm_num
  haI := by norm_num
  hmcharge := le_rfl
  hins := c7_toy_ins hd hξ
  hPc := c7P_cont hd
  hspeed := c7_toy_speed hd
  hgeo := c7_toy_geo hd _

/-- **(a) The insertion bound uses the profile** (the converse of
`audj2_c6_insertion_profile_free`): at the toy, every C7 clause holds, the designated pair
`(P 3, P 7)` (entrance, last visit) satisfies the weighted insertion bound `< aI/2`, and the same
pair's **unweighted** distance in the connector ball is NOT `< aI/2` (it is `≥ 4`). -/
theorem c7_insertion_uses_profile (hd : 2 ≤ d) {ξ : ℝ} (hξ : 0 < ξ) :
    C7LabelClauses (t18o11M d) ξ (c7f ξ) 0 1 8 (1 / 2) 4 (1 / 2) (c7P hd) 10 5 ∧
    (t18o11M d).weightedDistOn (fun w => Real.exp (-ξ * c7f ξ w))
      (s18CBall 0 (2 * 8 * (1 / 2))) (c7P hd 3, c7P hd 7) < ENNReal.ofReal (1 / 2 / 2) ∧
    ¬ (t18o11M d).weightedDistOn (fun _ => 1)
      (s18CBall 0 (2 * 8 * (1 / 2))) (c7P hd 3, c7P hd 7) < ENNReal.ofReal (1 / 2 / 2) ∧
    ENNReal.ofReal 4 ≤ (t18o11M d).weightedDistOn (fun _ => 1)
      (s18CBall 0 (2 * 8 * (1 / 2))) (c7P hd 3, c7P hd 7) := by
  have hC := c7_toy_clauses hd hξ
  have hplain : ENNReal.ofReal 4 ≤ (t18o11M d).weightedDistOn (fun _ => 1)
      (s18CBall 0 (2 * 8 * (1 / 2))) (c7P hd 3, c7P hd 7) := by
    have h := hC.hgeo 3 7 (by norm_num)
    norm_num at h ⊢
    exact h
  refine ⟨hC, ?_, fun hlt => ?_, hplain⟩
  · have h := hC.hins 3 ⟨by norm_num, by norm_num⟩ ((c7_ball_iff hd 3).2 ⟨le_rfl, by norm_num⟩)
      1 zero_le_one (by norm_num) (by rw [c7P_cr]; norm_num) (fun s hs => by
        rw [c7_ball_iff]; rintro ⟨h3, -⟩; linarith [hs.2])
    rwa [c7_lastVisit] at h
  · have := lt_of_le_of_lt hplain hlt
    rw [ENNReal.ofReal_lt_ofReal_iff (by norm_num)] at this
    norm_num at this

/-- **The zero profile fails the C7 clauses** at the same realization (O1-Deep's zero-profile
caveat is blocked: the insertion clause needs the discount). -/
theorem c7_toy_zeroProfile_not (hd : 2 ≤ d) {ξ : ℝ} :
    ¬ C7LabelClauses (t18o11M d) ξ (fun _ => 0) 0 1 8 (1 / 2) 4 (1 / 2) (c7P hd) 10 5 := by
  intro hC
  have h := hC.hins 3 ⟨by norm_num, by norm_num⟩ ((c7_ball_iff hd 3).2 ⟨le_rfl, by norm_num⟩)
    1 zero_le_one (by norm_num) (by rw [c7P_cr]; norm_num) (fun s hs => by
      rw [c7_ball_iff]; rintro ⟨h3, -⟩; linarith [hs.2])
  rw [c7_lastVisit] at h
  simp only [mul_zero, Real.exp_zero] at h
  have h2 := hC.hgeo 3 7 (by norm_num)
  have := lt_of_le_of_lt h2 h
  rw [ENNReal.ofReal_lt_ofReal_iff (by norm_num)] at this
  norm_num at this

end Toy

end PositiveQMetric

end

#print axioms PositiveQMetric.c7_toy_connector
#print axioms PositiveQMetric.c7_toy_clauses
#print axioms PositiveQMetric.c7_insertion_uses_profile
#print axioms PositiveQMetric.c7_toy_zeroProfile_not
