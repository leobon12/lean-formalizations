import ChargeContinuity.SkelB

/-!
# `StB3`, part 1: the deterministic part (c), and the finitely many edges of a site

* `nb k i e`, `e : Dir d`: the other end of the edge `e` of the site `(k,i)`: `Dir d = Option {j // LAdj 0 j}`, `none` is the edge to the child. `isEdge_iff`: these are all edges.
* `exists_common`: two sets of mass at most `1/10` under a probability measure do not cover the space. No measurability is needed: measures are outer measures on all sets.
* `cost_same`, `cost_nbr`, `cost_child`: the three clauses of (c), for every `ω`.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory TopologicalSpace Set Filter Topology
open PositiveQMetric StrongConfluence
open NonposCharge (Setup intDist)
open HigherDimLFPP.DGZ (latPt)
open HigherDimLFPP.Perc (Zd LAdj)
open scoped Distributions ENNReal NNReal

namespace ChargeContinuity.B3
open Skel

variable {d : ℕ}

/-! ### The edges -/

theorem finite_nbrs (d : ℕ) : {j : Zd d | LAdj 0 j}.Finite := by
  refine (Set.finite_Icc (fun _ => (-1 : ℤ)) (fun _ => (1 : ℤ))).subset fun j (hj : ∑ i, |(0 : Zd d) i - j i| = 1) => ?_
  have h : ∀ i, |j i| ≤ 1 := fun i => by
    have h1 := Finset.single_le_sum (f := fun i => |(0 : Zd d) i - j i|) (fun i _ => abs_nonneg _) (Finset.mem_univ i)
    rw [hj] at h1; simpa using h1
  exact ⟨fun i => (abs_le.1 (h i)).1, fun i => (abs_le.1 (h i)).2⟩

/-- the edges of a site: `some j` to the neighbour `i + j`, `none` to the child -/
abbrev Dir (d : ℕ) : Type := Option {j : Zd d // LAdj 0 j}

instance : Finite (Dir d) := by
  have : Finite {j : Zd d // LAdj 0 j} := (finite_nbrs d).to_subtype
  infer_instance

instance : Fintype (Dir d) := Fintype.ofFinite _

variable [NeZero d]

/-- the other end of the edge `e` of `(k,i)` -/
def nb (k : ℕ) (i : Zd d) : Dir d → ℕ × Zd d
  | some j => (k, i + j.1)
  | none => (k + 1, child i)

theorem isEdge_nb (k : ℕ) (i : Zd d) (e : Dir d) : IsEdge k i (nb k i e).1 (nb k i e).2 := by
  rcases e with _ | ⟨j, hj⟩
  · exact Or.inr ⟨rfl, rfl⟩
  · refine Or.inl ⟨rfl, ?_⟩
    change ∑ a, |i a - (i + j) a| = 1
    rw [← show ∑ a, |(0 : Zd d) a - j a| = 1 from hj]
    exact Finset.sum_congr rfl fun a _ => by rw [Pi.add_apply, Pi.zero_apply]; congr 1; ring

theorem forall_edge_iff {k : ℕ} {i : Zd d} {p : ℕ → Zd d → Prop} : (∀ k' i', IsEdge k i k' i' → p k' i') ↔ ∀ e : Dir d, p (nb k i e).1 (nb k i e).2 := by
  refine ⟨fun h e => h _ _ (isEdge_nb k i e), fun h k' i' he => ?_⟩
  rcases he with ⟨rfl, ha⟩ | ⟨rfl, rfl⟩
  · have hj : LAdj (0 : Zd d) (i' - i) := by
      change ∑ a, |(0 : Zd d) a - (i' - i) a| = 1
      rw [← show ∑ a, |i a - i' a| = 1 from ha]
      exact Finset.sum_congr rfl fun a _ => by rw [Pi.sub_apply, Pi.zero_apply]; congr 1; ring
    have h1 := h (some ⟨i' - i, hj⟩)
    simpa [nb] using h1
  · exact h none

/-! ### The distances of the centres -/

omit [NeZero d] in
theorem norm_sctr_sub_le {k : ℕ} {i i' : Zd d} (h : LAdj i i') : ‖sctr k i - sctr k i'‖ ≤ 8 * msh k := by
  have hm := msh_pos k
  have h1 : ∑ a, |((i a : ℝ) - i' a)| = 1 := by
    have h2 : ∑ a, |i a - i' a| = 1 := h
    have := congrArg (Int.cast : ℤ → ℝ) h2
    push_cast at this; exact this
  rw [EuclideanSpace.norm_eq]
  refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
  have h3 : ∀ a, ‖(sctr k i - sctr k i') a‖ ^ 2 ≤ (8 * msh k) ^ 2 * |((i a : ℝ) - i' a)| := fun a => by
    have e : (sctr k i - sctr k i') a = 8 * msh k * ((i a : ℝ) - i' a) := by
      change 8 * msh k * (i a : ℝ) - 8 * msh k * (i' a : ℝ) = _; ring
    have h4 : |((i a : ℝ) - i' a)| ≤ 1 := h1 ▸ Finset.single_le_sum (f := fun a => |((i a : ℝ) - i' a)|) (fun _ _ => abs_nonneg _) (Finset.mem_univ a)
    rw [e, Real.norm_eq_abs, abs_mul, mul_pow, sq_abs]
    exact mul_le_mul_of_nonneg_left (by nlinarith [abs_nonneg ((i a : ℝ) - i' a)]) (by positivity)
  calc _ ≤ ∑ a, (8 * msh k) ^ 2 * |((i a : ℝ) - i' a)| := Finset.sum_le_sum fun a _ => h3 a
    _ = _ := by rw [← Finset.mul_sum, h1, mul_one]

theorem L0_ge (d : ℕ) : 1000 ≤ L0 d := by unfold L0; linarith [(Nat.cast_nonneg d : (0 : ℝ) ≤ d)]

/-! ### Costs -/

variable {K : NoiseKernel d} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {S : Setup K P} {χ : ℝ → ℝ} {D : ℝ → Distr d → LSCMetric (Space d)} {β t L L' R : ℝ} {T : Set ℝ} {k : ℕ} {i i' : Zd d} {ω : Ω} {z z' z'' : Space d}

theorem ecost_comm : ecost S χ D L t k i z z' ω = ecost S χ D L t k i z' z ω := by unfold ecost; rw [Tkt.intDist_comm]

theorem ecost_triangle : ecost S χ D L t k i z z'' ω ≤ ecost S χ D L t k i z z' ω + ecost S χ D L t k i z' z'' ω := by
  unfold ecost; rw [← mul_add]; exact mul_le_mul_right (Tkt.intDist_triangle _ _ _) _

/-- a larger ball, also with another centre on the same level -/
theorem ecost_mono (h : ‖sctr k i - sctr k i'‖ + L * msh k ≤ L' * msh k) : ecost S χ D L' t k i' z z' ω ≤ ecost S χ D L t k i z z' ω := by
  unfold ecost
  refine mul_le_mul_right (Tkt.intDist_anti ?_ _ _) _
  exact Metric.closedBall_subset_closedBall' (by rw [dist_eq_norm, add_comm]; exact h)

theorem ecost_mono' (h : L ≤ L') : ecost S χ D L' t k i z z' ω ≤ ecost S χ D L t k i z z' ω :=
  ecost_mono (by rw [sub_self, norm_zero, zero_add]; exact mul_le_mul_of_nonneg_right h (msh_pos k).le)

theorem L0_le_two (d : ℕ) : L0 d ≤ 2 * L0 d := by linarith [L0_ge d]

/-! ### Good points -/

/-- two sets of small mass do not cover -/
theorem exists_common {X : Type*} [MeasurableSpace X] {μ : Measure X} (hμ : IsProbabilityMeasure μ) {A B : Set X} (hA : μ A ≤ 1 / 10) (hB : μ B ≤ 1 / 10) : ∃ x, x ∉ A ∧ x ∉ B := by
  by_contra h
  push Not at h
  have h1 : (univ : Set X) ⊆ A ∪ B := fun x _ => or_iff_not_imp_left.2 (h x)
  have h2 := (measure_mono (μ := μ) h1).trans ((measure_union_le A B).trans (add_le_add hA hB))
  rw [measure_univ, ← ENNReal.toReal_le_toReal ENNReal.one_ne_top (by finiteness), ENNReal.toReal_add (by finiteness) (by finiteness)] at h2
  norm_num at h2

theorem not_dear : (z, z') ∉ dear S χ D T R k i ω ↔ ∀ t ∈ T, ecost S χ D (L0 d) t k i z z' ω ≤ ENNReal.ofReal R := by simp [dear]

/-- two good points of one open site, in the small ball -/
theorem cost_same (hR : 0 ≤ R) (hO : OpenSite S χ D β T R k i ω) (hz : GoodPt S χ D β T R k i ω z) (hz' : GoodPt S χ D β T R k i ω z') (t : ℝ) (ht : t ∈ T) :
    ecost S χ D (L0 d) t k i z z' ω ≤ ENNReal.ofReal (2 * R) := by
  have he : IsEdge k i (k + 1) (child i) := Or.inr ⟨rfl, rfl⟩
  obtain ⟨w, h1, h2⟩ := exists_common (hO.2.1 _ _ he) (hz.2 _ _ he) (hz'.2 _ _ he)
  refine (ecost_triangle (z' := w)).trans ?_
  rw [two_mul, ENNReal.ofReal_add hR hR]
  exact add_le_add (not_dear.1 h1 t ht) (ecost_comm.trans_le (not_dear.1 h2 t ht))

/-- a good point of `(k,i)` reaches a good point at the other end of each edge, if that end is open -/
theorem exists_good (hz : GoodPt S χ D β T R k i ω z) {k' : ℕ} (he : IsEdge k i k' i') (hO : OpenSite S χ D β T R k' i' ω) :
    ∃ w, GoodPt S χ D β T R k' i' ω w ∧ ∀ t ∈ T, ecost S χ D (L0 d) t k i z w ω ≤ ENNReal.ofReal R := by
  obtain ⟨w, h1, h2⟩ := exists_common hO.1 (hz.2 _ _ he) hO.2.2
  exact ⟨w, not_not.1 h2, not_dear.1 h1⟩

theorem cost_nbr (hR : 0 ≤ R) (hz : GoodPt S χ D β T R k i ω z) (ha : LAdj i i') (hO : OpenSite S χ D β T R k i' ω) (hz' : GoodPt S χ D β T R k i' ω z') (t : ℝ) (ht : t ∈ T) :
    ecost S χ D (2 * L0 d) t k i z z' ω ≤ ENNReal.ofReal (3 * R) := by
  obtain ⟨w, h1, h2⟩ := exists_good hz (Or.inl ⟨rfl, ha⟩) hO
  refine (ecost_triangle (z' := w)).trans ?_
  rw [show 3 * R = R + 2 * R by ring, ENNReal.ofReal_add hR (by linarith)]
  refine add_le_add ((ecost_mono' (L0_le_two d)).trans (h2 t ht)) ((ecost_mono ?_).trans (cost_same hR hO h1 hz' t ht))
  have h3 := norm_sctr_sub_le (k := k) ha
  rw [norm_sub_rev] at h3
  nlinarith [L0_ge d, msh_pos k]

theorem cost_child (hR : 0 ≤ R) (hz : GoodPt S χ D β T R k i ω z) (hO : OpenSite S χ D β T R (k + 1) (child i) ω) (hz' : GoodPt S χ D β T R (k + 1) (child i) ω z') :
    ∃ w, ∀ t ∈ T, ecost S χ D (2 * L0 d) t k i z w ω ≤ ENNReal.ofReal R ∧ ecost S χ D (2 * L0 d) t (k + 1) (child i) w z' ω ≤ ENNReal.ofReal (2 * R) := by
  obtain ⟨w, h1, h2⟩ := exists_good hz (Or.inr ⟨rfl, rfl⟩) hO
  exact ⟨w, fun t ht => ⟨(ecost_mono' (L0_le_two d)).trans (h2 t ht), (ecost_mono' (L0_le_two d)).trans (cost_same hR hO h1 hz' t ht)⟩⟩

end ChargeContinuity.B3
