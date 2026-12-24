import ThickPoints.SkelRT4

/-! P4a (Lemma 7.1), part 1: the orbit of the maps `p_{2^i n}`, its limit `π_n`, one refinement step and the iterated sequence of curves. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory Filter Topology Set
open PositiveQMetric
open scoped unitInterval NNReal

namespace ThickPoints.Pd
open ThickPoints.RT4

variable {d : ℕ}

/-- `x_0 = x`, `x_{i+1} = p_{2^i n}(x_i)`. -/
def orb (p : ℕ → Space d → Space d) (n : ℕ) : ℕ → Space d → Space d
  | 0, x => x
  | i + 1, x => p (2 ^ i * n) (orb p n i x)

/-- `π_n(x) = lim x_i`. It depends on the maps `p` only. -/
def piLim (p : ℕ → Space d → Space d) (n : ℕ) (x : Space d) : Space d := limUnder atTop fun i => orb p n i x

theorem orb_shift (p : ℕ → Space d → Space d) (n : ℕ) (x : Space d) (i : ℕ) : orb p n (i + 1) x = orb p (2 * n) i (p n x) := by
  induction i with
  | zero => simp [orb]
  | succ i ih =>
    have h : 2 ^ (i + 1) * n = 2 ^ i * (2 * n) := by ring
    change p (2 ^ (i + 1) * n) (orb p n (i + 1) x) = p (2 ^ i * (2 * n)) (orb p (2 * n) i (p n x))
    rw [ih, h]

/-- `π_n = π_{2n} ∘ p_n`, at every point (also where the limits do not exist). -/
theorem piLim_shift (p : ℕ → Space d → Space d) (n : ℕ) (x : Space d) : piLim p n x = piLim p (2 * n) (p n x) := by
  have h : (fun i => orb p (2 * n) i (p n x)) = (fun i => orb p n i x) ∘ fun i => i + 1 := by
    funext i; exact (orb_shift p n x i).symm
  unfold piLim limUnder
  rw [h, ← Filter.map_map, Filter.map_add_atTop_eq_nat]

theorem disp_eq (K : ℝ) (q n : ℕ) : disp K q n = K * disp 1 q n := by unfold disp; ring

theorem disp_one_pos (q n : ℕ) : 0 < disp 1 q n := by unfold disp; positivity

theorem pow_le_disp_one (q n : ℕ) : (2 : ℝ)⁻¹ ^ n ≤ disp 1 q n := by
  unfold disp
  have h : (1 : ℝ) ≤ ((n : ℝ) + 2) ^ q := one_le_pow₀ (by have := Nat.cast_nonneg (α := ℝ) n; linarith)
  have h2 : (0 : ℝ) < (2 : ℝ)⁻¹ ^ n := by positivity
  nlinarith

/-- One step: the curve `P'` at level `n` over `P`. -/
def IsStep (H : ℕ → Space d → ℝ) (a K : ℝ) (q : ℕ) (e : ℕ → ℝ) (p : ℕ → Space d → Space d) (n : ℕ) (P P' : Curve d) : Prop :=
  P' 0 = p n (P 0) ∧ P' 1 = p n (P 1) ∧ ∀ u, ‖P' u - P u‖ ≤ (K + 1) * disp 1 q n ∧ ∃ s, ‖P' u - P s‖ ≤ (K + 1) * disp 1 q n ∧
    ∀ j ∈ Icc n (2 * n), H n (P s) + a * ((j - n : ℝ) * Real.log 2) - e n ≤ H j (P' u)

theorem exists_step (h2 : StP2a) {H : ℕ → Space d → ℝ} {a R K : ℝ} {q : ℕ} {e : ℕ → ℝ} {p : ℕ → Space d → Space d} {n₀ : ℕ}
    (hr : RoutesAt H a R K q e p n₀) {n : ℕ} (hn : n₀ ≤ n) (P : Curve d) (hP : ∀ t, ‖P t‖ ≤ R) : ∃ P', IsStep H a K q e p n P P' := by
  obtain ⟨P', h0, h1, h⟩ := h2 P ((2 : ℝ)⁻¹ ^ n) (p n)
    (fun x => {z | ‖z - x‖ ≤ disp K q n ∧ ∀ j ∈ Icc n (2 * n), H n x + a * ((j - n : ℝ) * Real.log 2) - e n ≤ H j z}) (by positivity) (by
      rintro x ⟨s, rfl⟩ y ⟨t, rfl⟩ hxy
      exact (hr.2 n hn (P s) (hP s)).2.1 (P t) (hP t) hxy)
  refine ⟨P', h0, h1, fun u => ?_⟩
  obtain ⟨s, hs, hd, hh⟩ := h u
  have hpow := pow_le_disp_one q n
  rw [disp_eq] at hd
  refine ⟨?_, s, by linarith [disp_one_pos q n], hh⟩
  have h3 : ‖P' u - P u‖ ≤ ‖P' u - P s‖ + ‖P s - P u‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
  rw [norm_sub_rev (P s)] at h3
  linarith

/-- The sequence `P_0 = P`, `P_{i+1}` a step at level `2^i n` over `P_i`. All curves stay in the `(R+1)`-ball. -/
theorem exists_seq (h2 : StP2a) {H : ℕ → Space d → ℝ} {a R K : ℝ} {q : ℕ} {e : ℕ → ℝ} {p : ℕ → Space d → Space d} {n₀ : ℕ}
    (hr : RoutesAt H a (R + 1) K q e p n₀) {n : ℕ} (hn : n₀ ≤ n) (hsum : ∀ i : ℕ, ∑ h ∈ Finset.range i, (K + 1) * disp 1 q (2 ^ h * n) ≤ 1)
    (P : Curve d) (hP : ∀ t, ‖P t‖ ≤ R) :
    ∃ Q : ℕ → Curve d, Q 0 = P ∧ ∀ i, IsStep H a K q e p (2 ^ i * n) (Q i) (Q (i + 1)) := by
  classical
  have hS : ∀ (i : ℕ) (A : Curve d), ∃ B, (∀ t, ‖A t‖ ≤ R + 1) → IsStep H a K q e p (2 ^ i * n) A B := fun i A => by
    by_cases hA : ∀ t, ‖A t‖ ≤ R + 1
    · obtain ⟨B, hB⟩ := exists_step h2 hr (hn.trans (Nat.le_mul_of_pos_left n (by positivity : 0 < 2 ^ i))) A hA
      exact ⟨B, fun _ => hB⟩
    · exact ⟨A, fun h => absurd h hA⟩
  choose S hS using hS
  let Q : ℕ → Curve d := fun i => Nat.rec P (fun i A => S i A) i
  have key : ∀ i, ∀ t, ‖Q i t - P t‖ ≤ ∑ h ∈ Finset.range i, (K + 1) * disp 1 q (2 ^ h * n) := by
    intro i
    induction i with
    | zero => intro t; simp [Q]
    | succ i ih =>
      intro t
      have hb : ∀ t, ‖Q i t‖ ≤ R + 1 := fun t => by
        have := norm_le_norm_add_norm_sub' (Q i t) (P t)
        linarith [ih t, hsum i, hP t]
      have h1 := ((hS i (Q i) hb).2.2 t).1
      have h3 : ‖Q (i + 1) t - P t‖ ≤ ‖Q (i + 1) t - Q i t‖ + ‖Q i t - P t‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
      rw [Finset.sum_range_succ]
      change ‖Q (i + 1) t - Q i t‖ ≤ _ at h1
      linarith [ih t]
  refine ⟨Q, rfl, fun i => hS i (Q i) fun t => ?_⟩
  have := norm_le_norm_add_norm_sub' (Q i t) (P t)
  linarith [key i t, hsum i, hP t]

end ThickPoints.Pd
