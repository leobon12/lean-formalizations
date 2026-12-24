import ThickPoints.SkelRT4

/-! # Step P5 (Proposition 7.2): words, and the tail at an endpoint -/

set_option autoImplicit false
noncomputable section
open Filter Topology Set
open PositiveQMetric
open scoped unitInterval NNReal

namespace ThickPoints.Pf
open ThickPoints.RT4

variable {d : ℕ}

/-- `IsCritical` with the error `e` and the constants `K, q` named. -/
def CriticalWith (H : ℕ → Space d → ℝ) (a : ℝ) (e : ℕ → ℝ) (K : ℝ) (q : ℕ) (Q : Curve d) : Prop :=
  ∃ C : ℝ, (∀ t ∈ Ioo (0 : I) 1, ∃ C', ∀ j : ℕ, a * (j * Real.log 2) - e j - C' ≤ H j (Q t)) ∧
    ∀ t (j : ℕ), a * (j * Real.log 2) - e j - C ≤ H j (Q t) ∨
      ∃ v, (v = Q 0 ∨ v = Q 1) ∧ ∃ k ≤ j, ‖Q t - v‖ ≤ disp K q k ∧ H k v + a * ((j - k : ℝ) * Real.log 2) - e j ≤ H j (Q t)

/-- A point `z` of a tail at `x`: it lies on the connector of the level `m`. -/
def OnTail (H : ℕ → Space d → ℝ) (a K : ℝ) (q : ℕ) (e : ℕ → ℝ) (x z : Space d) : Prop :=
  ∃ m : ℕ, ∀ j : ℕ, ∃ k ≤ 2 * m, ‖z - x‖ ≤ disp K q k ∧
    H (min j k) x + a * ((j - (min j k : ℕ) : ℝ) * Real.log 2) - e j ≤ H j z

lemma disp_eq (K : ℝ) (q n : ℕ) : disp K q n = K * disp 1 q n := by simp only [disp]; ring

lemma disp_one_nonneg (q n : ℕ) : 0 ≤ disp 1 q n := by unfold disp; positivity

lemma small_abs {e : ℕ → ℝ} (h : Small e) : Small (fun n => |e n|) := by
  have := h.abs
  simpa only [RT4.Small, abs_div, Nat.abs_cast, abs_zero] using this

/-- Finitely many numbers have a common upper bound. -/
lemma finite_bound (f : ℕ → ℝ) (n : ℕ) : ∃ C, ∀ j ≤ n, f j ≤ C := by
  obtain ⟨C, hC⟩ := ((finite_Iic n).image f).bddAbove
  exact ⟨C, fun j hj => hC (mem_image_of_mem f hj)⟩

/-- A continuous function on a curve has a lower bound. -/
lemma curve_lower (f : Space d → ℝ) (hf : Continuous f) (P : Curve d) : ∃ c, ∀ t, c ≤ f (P t) := by
  obtain ⟨c, hc⟩ := (isCompact_range (hf.comp P.continuous)).bddBelow
  exact ⟨c, fun t => hc (mem_range_self t)⟩

/-- The tail: the reversed connectors of the levels `n, 2n, 4n, …`, from `x` to `π_n(x)`. -/
theorem tail (h1 : StP1) (h2b : StP2b) (H : ℕ → Space d → ℝ) (a K C : ℝ) (q : ℕ) (e : ℕ → ℝ) (π : ℕ → Space d → Space d)
    (n₁ : ℕ) (x : Space d) (hK : 0 ≤ K) (hC : ∀ j k : ℕ, j ≤ k → disp 1 q k ≤ C * disp 1 q j)
    (hΛ : ∀ n ≥ n₁, ∃ Λ : Path (π (2 * n) x) (π n x), ∀ u (j : ℕ), ∃ k ∈ Icc n (2 * n), ‖Λ u - x‖ ≤ disp K q k ∧
        H (min j k) x + a * ((j - (min j k : ℕ) : ℝ) * Real.log 2) - e j ≤ H j (Λ u))
    (n : ℕ) (hn : n₁ ≤ n) (hn1 : 1 ≤ n) :
    ∃ A : Curve d, A 0 = x ∧ A 1 = π n x ∧ (∀ t, ‖A t - x‖ ≤ disp (K * C) q n) ∧ ∀ t, t ≠ 0 → OnTail H a K q e x (A t) := by
  have le2 : ∀ i : ℕ, n ≤ 2 ^ i * n := fun i => Nat.le_mul_of_pos_left n (by positivity)
  have key : ∀ i : ℕ, ∃ β : Path (π (2 ^ i * n) x) (π (2 ^ (i + 1) * n) x), ∀ u (j : ℕ), ∃ k ∈ Icc (2 ^ i * n) (2 * (2 ^ i * n)),
      ‖β u - x‖ ≤ disp K q k ∧ H (min j k) x + a * ((j - (min j k : ℕ) : ℝ) * Real.log 2) - e j ≤ H j (β u) := by
    intro i
    obtain ⟨Λ, h⟩ := hΛ (2 ^ i * n) (hn.trans (le2 i))
    exact ⟨(Λ.cast (by rw [pow_succ]; ring_nf) rfl).symm, fun u j => h (unitInterval.symm u) j⟩
  choose β hβ using key
  have near : ∀ i u, ∀ m ≤ 2 ^ i * n, ‖β i u - x‖ ≤ disp (K * C) q m := by
    intro i u m hm
    obtain ⟨k, hk, h, -⟩ := hβ i u 0
    rw [disp_eq] at h ⊢
    have := mul_le_mul_of_nonneg_left (hC m k (hm.trans hk.1)) hK
    linarith
  obtain ⟨Γ, h0, h1', hΓ⟩ := (h2b (fun i => π (2 ^ i * n) x) β).2 x (by
    intro δ hδ
    obtain ⟨i₀, hi⟩ := eventually_atTop.1 ((h1.2.2.2.2 (K * C) q).eventually (gt_mem_nhds hδ))
    refine ⟨i₀, fun i hii t => (near i t i ?_).trans_lt (hi i hii)⟩
    exact Nat.lt_two_pow_self.le.trans (Nat.le_mul_of_pos_right _ hn1))
  have C0 : 0 ≤ disp (K * C) q n := (norm_nonneg _).trans (near 0 0 n (le2 0))
  refine ⟨Γ, h0, by simpa using h1', fun t => ?_, fun t ht => ?_⟩
  · by_cases ht : t = 0
    · subst ht; simpa [h0] using C0
    · obtain ⟨i, u, hu⟩ := hΓ t ht
      rw [← hu]; exact near i u n (le2 i)
  · obtain ⟨i, u, hu⟩ := hΓ t ht
    refine ⟨2 ^ i * n, fun j => ?_⟩
    obtain ⟨k, hk, h⟩ := hβ i u j
    rw [← hu]; exact ⟨k, hk.2, h⟩

/-- On a tail the height is `a t_j - e(j) - C'`, with `C'` depending on the point. -/
lemma OnTail.height {H : ℕ → Space d → ℝ} {a K : ℝ} {q : ℕ} {e : ℕ → ℝ} {x z : Space d} (h : OnTail H a K q e x z) :
    ∃ C', ∀ j : ℕ, a * (j * Real.log 2) - e j - C' ≤ H j z := by
  obtain ⟨m, hm⟩ := h
  obtain ⟨C, hC⟩ := finite_bound (fun l => a * (l * Real.log 2) - H l x) (2 * m)
  refine ⟨C, fun j => ?_⟩
  obtain ⟨k, hk, -, h⟩ := hm j
  have := hC (min j k) ((min_le_right _ _).trans hk)
  linarith

/-- On a tail the second alternative holds. -/
lemma OnTail.alt {H : ℕ → Space d → ℝ} {a K C : ℝ} {q : ℕ} {e : ℕ → ℝ} {x z : Space d} (h : OnTail H a K q e x z) (hK : 0 ≤ K)
    (hC : ∀ j k : ℕ, j ≤ k → disp 1 q k ≤ C * disp 1 q j) (j : ℕ) :
    ∃ k ≤ j, ‖z - x‖ ≤ disp (K * C) q k ∧ H k x + a * ((j - k : ℝ) * Real.log 2) - e j ≤ H j z := by
  obtain ⟨m, hm⟩ := h
  obtain ⟨k, -, h1, h2⟩ := hm j
  refine ⟨min j k, min_le_left _ _, ?_, h2⟩
  rw [disp_eq] at h1 ⊢
  have := mul_le_mul_of_nonneg_left (hC (min j k) k (min_le_right _ _)) hK
  linarith

end ThickPoints.Pf
