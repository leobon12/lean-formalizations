import PositiveQMetric.S03.MeshSkeleton
import PositiveQMetric.S03.DistanceLaws
import Mathlib.Topology.EMetricSpace.Basic

/-!
# SV-03.11: scalar assembly of the finite mesh skeleton

This is the deterministic finite concatenation in Proposition 3.3,
text lines 834–845. Each route from levels `m` to `m+1` is paid at `m+1`.
The local edge and terminal budgets are input to this internal lemma;
SV-03.9 and the terminal segment estimate supply them in the source theorem.
-/

noncomputable section

open scoped ENNReal

namespace PositiveQMetric

open Set Relation HigherDimLFPP HigherDimLFPP.Perc
open HigherDimLFPP.DGZ (latPt obox cbox)
open HigherDimLQGMetric.DGZ

/-- Generic finite-list triangle inequality with a uniform edge budget.
The list's actual edge count is `length-1`. -/
theorem distance_le_of_chain {α β : Type*} (D : β → β → ℝ≥0∞)
    (hzero : ∀ x, D x x = 0) (htri : ∀ x y z, D x z ≤ D x y + D y z)
    (f : α → β) (R : α → α → Prop) (E : ℝ≥0∞) :
    ∀ (γ : List α) (u v : α), γ.IsChain R → γ.head? = some u →
      γ.getLast? = some v →
      (∀ a ∈ γ, ∀ b ∈ γ, R a b → D (f a) (f b) ≤ E) →
      D (f u) (f v) ≤ (γ.length - 1 : ℕ) * E := by
  intro γ
  induction γ with
  | nil => intro u v _ h; simp at h
  | cons a t ih =>
    intro u v hch hh hl hcost
    rw [List.head?_cons, Option.some.injEq] at hh
    subst u
    cases t with
    | nil =>
      rw [List.getLast?_singleton, Option.some.injEq] at hl
      subst v
      simp [hzero]
    | cons b t =>
      rw [List.isChain_cons_cons] at hch
      rw [List.getLast?_cons_cons] at hl
      have hcost' : ∀ a' ∈ b :: t, ∀ b' ∈ b :: t, R a' b' → D (f a') (f b') ≤ E :=
        fun a' ha' b' hb' h => hcost a' (List.mem_cons_of_mem _ ha') b'
          (List.mem_cons_of_mem _ hb') h
      have hi := ih b v hch.2 rfl hl hcost'
      have he := hcost a (by simp) b (by simp) hch.1
      calc
        D (f a) (f v) ≤ D (f a) (f b) + D (f b) (f v) := htri _ _ _
        _ ≤ E + ((b :: t).length - 1 : ℕ) * E := add_le_add he hi
        _ = ((a :: b :: t).length - 1 : ℕ) * E := by simp [Nat.cast_add, add_mul, add_comm]

/-- Reuse the library polygon inequality for an arbitrary extended
pseudometric, with no preexisting topology on its carrier. -/
theorem distance_le_Ico_sum {α : Type*} (D : α → α → ℝ≥0∞)
    (hzero : ∀ x, D x x = 0) (hsym : ∀ x y, D x y = D y x)
    (htri : ∀ x y z, D x z ≤ D x y + D y z)
    (p : ℕ → α) {r n : ℕ} (hrn : r ≤ n) (E : ℕ → ℝ≥0∞)
    (hstep : ∀ m, r ≤ m → m < n → D (p m) (p (m + 1)) ≤ E m) :
    D (p r) (p n) ≤ ∑ m ∈ Finset.Ico r n, E m := by
  let : PseudoEMetricSpace α := PseudoEMetricSpace.ofEDist D hzero hsym htri
  exact edist_le_Ico_sum_of_edist_le (f := p) (d := E) hrn (fun hm hn => hstep _ hm hn)

/-- Concatenate two finite endpoint chains, paying the initial level once
and every finer level at most twice. The only infinite-valued operations
are monotone addition and finite sums. -/
theorem finite_two_chain_bound {α : Type*} (D : α → α → ℝ≥0∞)
    (hzero : ∀ x, D x x = 0) (hsym : ∀ x y, D x y = D y x)
    (htri : ∀ x y z, D x z ≤ D x y + D y z)
    (p q : ℕ → α) {r n : ℕ} (hrn : r < n) (A : ℕ → ℝ≥0∞) (T : ℝ≥0∞)
    {x y : α} (hinit : D (p r) (q r) ≤ A r)
    (hp : ∀ m, r ≤ m → m + 1 < n → D (p m) (p (m + 1)) ≤ A (m + 1))
    (hq : ∀ m, r ≤ m → m + 1 < n → D (q m) (q (m + 1)) ≤ A (m + 1))
    (hx : D x (p (n - 1)) ≤ T) (hy : D y (q (n - 1)) ≤ T) :
    D x y ≤ 2 * (∑ j ∈ Finset.Ico r n, A j) + 2 * T := by
  let tail := ∑ j ∈ Finset.Ico (r + 1) n, A j
  have hlast : n - 1 + 1 = n := by omega
  have hshift : (∑ m ∈ Finset.Ico r (n - 1), A (m + 1)) = tail := by
    rw [Finset.sum_Ico_add', hlast]
  have hp' : D (p r) (p (n - 1)) ≤ tail := by
    rw [← hshift]
    exact distance_le_Ico_sum D hzero hsym htri p (by omega) (fun m => A (m + 1))
      (fun m hm hn => hp m hm (by omega))
  have hq' : D (q r) (q (n - 1)) ≤ tail := by
    rw [← hshift]
    exact distance_le_Ico_sum D hzero hsym htri q (by omega) (fun m => A (m + 1))
      (fun m hm hn => hq m hm (by omega))
  have hp'' : D (p (n - 1)) (p r) ≤ tail := by
    rw [hsym]
    exact hp'
  have hy' : D (q (n - 1)) y ≤ T := by
    rw [hsym]
    exact hy
  have hsum : A r + tail = ∑ j ∈ Finset.Ico r n, A j :=
    (Finset.sum_eq_sum_Ico_succ_bot hrn A).symm
  have htail : tail ≤ ∑ j ∈ Finset.Ico r n, A j := by
    rw [← hsum]
    exact le_add_self
  have hpath : D (p (n - 1)) y ≤
      D (p (n - 1)) (p r) + (D (p r) (q r) + (D (q r) (q (n - 1)) + D (q (n - 1)) y)) :=
    (htri _ _ _).trans (add_le_add le_rfl
      ((htri _ _ _).trans (add_le_add le_rfl (htri _ _ _))))
  calc
    D x y ≤ D x (p (n - 1)) + D (p (n - 1)) y := htri _ _ _
    _ ≤ T + (tail + (A r + (tail + T))) :=
      add_le_add hx (hpath.trans (add_le_add hp'' (add_le_add hinit (add_le_add hq' hy'))))
    _ = (A r + tail) + tail + 2 * T := by ring
    _ ≤ (∑ j ∈ Finset.Ico r n, A j) + (∑ j ∈ Finset.Ico r n, A j) + 2 * T := by
      rw [hsum]
      exact add_le_add (add_le_add le_rfl htail) le_rfl
    _ = _ := by ring

variable {d : ℕ}

/-- Convert a simple skeleton route into its polynomial scalar cost from
an actual edge bound. No minimizing paths are selected. -/
theorem skeletonRoute_cost {B : ℕ} {Good : ℕ → Set (Zd d)} {j : ℕ}
    {u v : Zd d} {x : Rd d} {γ : List (Zd d)}
    (hγ : SkeletonRoute B Good j u v x γ) (D : Rd d → Rd d → ℝ≥0∞)
    (hzero : ∀ z, D z z = 0) (htri : ∀ x y z, D x z ≤ D x y + D y z)
    {E : ℝ} (hE : 0 ≤ E)
    (hcost : ∀ a ∈ γ, ∀ b ∈ γ, LAdj a b →
      D (latPt (rscale j) a) (latPt (rscale j) b) ≤ ENNReal.ofReal E) :
    D (latPt (rscale j) u) (latPt (rscale j) v) ≤ ENNReal.ofReal
      (((10 * B + 27 : ℕ) : ℝ) ^ d * (1 + (j : ℝ)) ^ (2 * d) * E) := by
  obtain ⟨-, hch, hhead, hlast, hlen, -⟩ := hγ
  have hlen' : ((γ.length - 1 : ℕ) : ℝ) ≤
      ((10 * B + 27 : ℕ) : ℝ) ^ d * (1 + (j : ℝ)) ^ (2 * d) := by
    exact (show ((γ.length - 1 : ℕ) : ℝ) ≤ (γ.length : ℝ) by exact_mod_cast Nat.sub_le γ.length 1).trans hlen
  calc
    D (latPt (rscale j) u) (latPt (rscale j) v) ≤
        (γ.length - 1 : ℕ) * ENNReal.ofReal E :=
      distance_le_of_chain D hzero htri (latPt (rscale j)) LAdj (ENNReal.ofReal E)
        γ u v hch hhead hlast hcost
    _ = ENNReal.ofReal (((γ.length - 1 : ℕ) : ℝ) * E) := by
      rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
    _ ≤ _ := ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hlen' hE)

/-- SV-03.11's scalar finite assembly from the actual skeleton and local
paid-edge bounds. This internal theorem contains no probabilistic premise.
Its edge hypothesis is local to the two endpoint cubes; SV-03.9 supplies
it after the deterministic buffer inclusion and inspection-cube check. -/
theorem finite_mesh_raw_bound {B : ℕ} {Good : ℕ → Set (Zd d)} {r n : ℕ}
    {x y : Rd d} (h : FiniteMeshSkeleton B Good r n x y) (hrn : r < n)
    (D : Rd d → Rd d → ℝ≥0∞) (hzero : ∀ z, D z z = 0)
    (hsym : ∀ z w, D z w = D w z) (htri : ∀ z w v, D z v ≤ D z w + D w v)
    (E : ℕ → ℝ) (hE : ∀ j ∈ Finset.Ico r n, 0 ≤ E j) {T : ℝ} (hT : 0 ≤ T)
    (hcost : ∀ j ∈ Finset.Ico r n, ∀ z ∈ ({x, y} : Set (Rd d)),
      ∀ a ∈ Good j, latPt (rscale j) a ∈ cbox z
        (((3 * B + 9 : ℕ) : ℝ) * (1 + (j : ℝ)) ^ 2 * rscale j) →
      ∀ b, LAdj a b → D (latPt (rscale j) a) (latPt (rscale j) b) ≤ ENNReal.ofReal (E j))
    (hx : D x (latPt (rscale (n - 1)) (h.sx (n - 1))) ≤ ENNReal.ofReal T)
    (hy : D y (latPt (rscale (n - 1)) (h.sy (n - 1))) ≤ ENNReal.ofReal T) :
    D x y ≤ ENNReal.ofReal
      (2 * ((10 * B + 27 : ℕ) : ℝ) ^ d *
        (∑ j ∈ Finset.Ico r n, (1 + (j : ℝ)) ^ (2 * d) * E j) + 2 * T) := by
  let C : ℝ := ((10 * B + 27 : ℕ) : ℝ) ^ d
  let A : ℕ → ℝ≥0∞ := fun j => ENNReal.ofReal (C * (1 + (j : ℝ)) ^ (2 * d) * E j)
  have hroute : ∀ j ∈ Finset.Ico r n, ∀ z ∈ ({x, y} : Set (Rd d)),
      ∀ (u v : Zd d) (γ : List (Zd d)), SkeletonRoute B Good j u v z γ →
        D (latPt (rscale j) u) (latPt (rscale j) v) ≤ A j := by
    intro j hj z hz u v γ hγ
    apply skeletonRoute_cost hγ D hzero htri (hE j hj)
    intro a ha b _ hadj
    obtain ⟨hagood, hanear, -⟩ := hγ.2.2.2.2.2 a ha
    exact hcost j hj z hz a hagood hanear b hadj
  have hi := hroute r (by simp [hrn]) x (by simp) _ _ _ h.initial_route
  have hsx : ∀ m, r ≤ m → m + 1 < n →
      D (latPt (rscale m) (h.sx m)) (latPt (rscale (m + 1)) (h.sx (m + 1))) ≤ A (m + 1) := by
    intro m hm hn
    have hh := hroute (m + 1) (by simp; omega) x (by simp) _ _ _ (h.successive_x m hm hn)
    rw [show latPt (rscale (m + 1)) (2 • h.sx m) = latPt (rscale m) (h.sx m) from
      latPt_two_smul m (h.sx m)] at hh
    exact hh
  have hsy : ∀ m, r ≤ m → m + 1 < n →
      D (latPt (rscale m) (h.sy m)) (latPt (rscale (m + 1)) (h.sy (m + 1))) ≤ A (m + 1) := by
    intro m hm hn
    have hh := hroute (m + 1) (by simp; omega) y (by simp) _ _ _ (h.successive_y m hm hn)
    rw [show latPt (rscale (m + 1)) (2 • h.sy m) = latPt (rscale m) (h.sy m) from
      latPt_two_smul m (h.sy m)] at hh
    exact hh
  have hbound := finite_two_chain_bound D hzero hsym htri
    (fun m => latPt (rscale m) (h.sx m)) (fun m => latPt (rscale m) (h.sy m))
    hrn A (ENNReal.ofReal T) hi hsx hsy hx hy
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hsum : 0 ≤ ∑ j ∈ Finset.Ico r n, (1 + (j : ℝ)) ^ (2 * d) * E j :=
    Finset.sum_nonneg fun j hj => mul_nonneg (by positivity) (hE j hj)
  have hAeq : (∑ j ∈ Finset.Ico r n, A j) = ENNReal.ofReal
      (C * ∑ j ∈ Finset.Ico r n, (1 + (j : ℝ)) ^ (2 * d) * E j) := by
    dsimp [A]
    rw [← ENNReal.ofReal_sum_of_nonneg (fun j hj =>
      mul_nonneg (mul_nonneg hC (by positivity)) (hE j hj))]
    congr 1
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    ring
  calc
    D x y ≤ 2 * (∑ j ∈ Finset.Ico r n, A j) + 2 * ENNReal.ofReal T := hbound
    _ = ENNReal.ofReal (2 * C *
        (∑ j ∈ Finset.Ico r n, (1 + (j : ℝ)) ^ (2 * d) * E j) + 2 * T) := by
      rw [hAeq, mul_assoc, ENNReal.ofReal_add (by positivity) (by positivity),
        ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2),
        ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2)]
      norm_num [mul_assoc]
    _ = _ := rfl

end PositiveQMetric
