import ThickPoints.GaRect
import ThickPoints.SkelRT1

/-!
# Two colours on the square, for a continuous function (step F4)

From the two colours on the grid (`Ga.two_colours`): on a fine grid colour a site white if `f ≥ 0` there. Extreme cases: `f` constant `≥ ε` or `≤ -ε`: only one of the two paths exists; `|f| < ε`: both.
-/

set_option autoImplicit false
noncomputable section
open Filter Topology Set
open scoped unitInterval

namespace ThickPoints.Ni

/-- The point of the square which belongs to a site. -/
def pt (M : ℕ) (v : ℤ × ℤ) : ℝ × ℝ := ((v.1 : ℝ) / M, (v.2 : ℝ) / M)

theorem pt_mem {M : ℕ} (hM : 0 < M) {v : ℤ × ℤ} (h : Ga.GridSite M M v) : pt M v ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 := by
  have hM' : (0 : ℝ) < M := by exact_mod_cast hM
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := h
  have h1' : (0 : ℝ) ≤ v.1 := by exact_mod_cast h1
  have h2' : (v.1 : ℝ) ≤ M := by exact_mod_cast h2
  have h3' : (0 : ℝ) ≤ v.2 := by exact_mod_cast h3
  have h4' : (v.2 : ℝ) ≤ M := by exact_mod_cast h4
  exact ⟨⟨div_nonneg h1' hM'.le, (div_le_one hM').2 h2'⟩, div_nonneg h3' hM'.le, (div_le_one hM').2 h4'⟩

theorem dist_pt_le {M : ℕ} (hM : 0 < M) {u v : ℤ × ℤ} (h : Ga.StarAdj u v) : dist (pt M v) (pt M u) ≤ 1 / M := by
  have hM' : (0 : ℝ) < M := by exact_mod_cast hM
  have key : ∀ a b : ℤ, |a - b| ≤ 1 → dist ((b : ℝ) / M) ((a : ℝ) / M) ≤ 1 / M := fun a b hab => by
    rw [dist_comm, Real.dist_eq, ← sub_div, abs_div, abs_of_pos hM']
    have : |(a : ℝ) - b| ≤ 1 := by exact_mod_cast hab
    gcongr
  rw [Prod.dist_eq]
  exact max_le (key _ _ h.1) (key _ _ h.2)

/-- A chain of sites gives a path in the square close to the sites. -/
theorem joined {M : ℕ} (hM : 0 < M) {C : ℤ × ℤ → Prop} {S : Set (ℝ × ℝ)}
    (hS : ∀ v, C v → ∀ q ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1, dist q (pt M v) ≤ 1 / M → q ∈ S) {p : ℕ → ℤ × ℤ} :
    ∀ n : ℕ, Ga.IsChainIn Ga.StarAdj M M C n p → JoinedIn (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 ∩ S) (pt M (p 0)) (pt M (p n)) := by
  have hM' : (0 : ℝ) ≤ 1 / M := by positivity
  intro n
  induction n with
  | zero => intro h; exact JoinedIn.refl ⟨pt_mem hM (h.grid 0 le_rfl), hS _ (h.colour 0 le_rfl) _ (pt_mem hM (h.grid 0 le_rfl)) ((dist_self _).trans_le hM')⟩
  | succ n ih =>
    intro h
    refine (ih ⟨fun k hk => h.grid k (by omega), fun k hk => h.colour k (by omega), fun k hk => h.adj k (by omega)⟩).trans (JoinedIn.of_segment_subset fun q hq => ?_)
    have hq' : q ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 :=
      ((convex_Icc (0 : ℝ) 1).prod (convex_Icc (0 : ℝ) 1)).segment_subset (pt_mem hM (h.grid n (by omega))) (pt_mem hM (h.grid (n + 1) le_rfl)) hq
    refine ⟨hq', hS _ (h.colour n (by omega)) q hq' ?_⟩
    exact (convex_closedBall (pt M (p n)) (1 / M : ℝ)).segment_subset (Metric.mem_closedBall_self hM') (dist_pt_le hM (h.adj n (by omega))) hq

/-- **F4: two colours on the square.** -/
theorem main_F4 : RT1.StF4 := by
  intro f ε hf hε
  have hc : IsCompact (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) := isCompact_Icc.prod isCompact_Icc
  obtain ⟨δ, hδ, hu⟩ := Metric.uniformContinuousOn_iff.1 (hc.uniformContinuousOn_of_continuous hf.continuousOn) ε hε
  obtain ⟨N, hN⟩ := exists_nat_one_div_lt hδ
  have hM : 0 < N + 1 := N.succ_pos
  have hM' : ((N + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  have hN' : 1 / ((N + 1 : ℕ) : ℝ) < δ := by exact_mod_cast hN
  have near : ∀ v, Ga.GridSite (N + 1) (N + 1) v → ∀ q ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1, dist q (pt (N + 1) v) ≤ 1 / ((N + 1 : ℕ) : ℝ) → |f q - f (pt (N + 1) v)| < ε :=
    fun v hv q hq h => hu q hq _ (pt_mem hM hv) (h.trans_lt hN')
  rcases Ga.two_colours (N + 1) (N + 1) (W := fun v => Ga.GridSite (N + 1) (N + 1) v ∧ 0 ≤ f (pt (N + 1) v)) (B := fun v => Ga.GridSite (N + 1) (N + 1) v ∧ f (pt (N + 1) v) ≤ 0)
    (fun v hv => (le_total 0 (f (pt (N + 1) v))).imp (And.intro hv) (And.intro hv)) with ⟨n, p, hp, h0, h1⟩ | ⟨n, p, hp, h0, h1⟩
  · obtain ⟨γ, hγ⟩ := joined hM (S := {q | -ε < f q}) (fun v hv q hq h => by
      have := abs_lt.1 (near v hv.1 q hq h); change -ε < f q; linarith [hv.2, this.1]) n hp
    refine Or.inl ⟨γ.toContinuousMap, fun t => (hγ t).1, ?_, ?_, fun t => (hγ t).2⟩
    · change (γ 0).1 = 0; rw [γ.source]; simp [pt, h0]
    · change (γ 1).1 = 1; rw [γ.target]; simp only [pt, h1]; rw [Int.cast_natCast]; exact div_self hM'
  · obtain ⟨γ, hγ⟩ := joined hM (S := {q | f q < ε}) (fun v hv q hq h => by
      have := abs_lt.1 (near v hv.1 q hq h); change f q < ε; linarith [hv.2, this.2]) n hp
    refine Or.inr ⟨γ.toContinuousMap, fun t => (hγ t).1, ?_, ?_, fun t => (hγ t).2⟩
    · change (γ 0).2 = 0; rw [γ.source]; simp [pt, h0]
    · change (γ 1).2 = 1; rw [γ.target]; simp only [pt, h1]; rw [Int.cast_natCast]; exact div_self hM'

end ThickPoints.Ni
