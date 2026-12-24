import ChargeContinuity.SkelQ
import ChargeContinuity.A7Hit

/-!
# `StQ1`, the two contacts: one path (deterministic)

* `fst_facts`, `lst_facts`: the first and the last visit to `B̄_R` are on the sphere, if the ends of the path are outside `B_R`.
* `time_le`: the path passes from `|z| = 1` to `|z| = 1/2` between the two visits; there time = length `≥` distance.
* `isRun_vis`: between the first and the last visit to `B̄_5` the path is a guarded path in `B(x,1/2)`, `|x| = 1`, with the length `ℓ = time`, `K = 1`.
* `span_le_intDist`: the time between the visits is at most the cost of any connection in `𝓥`.
-/

set_option autoImplicit false
noncomputable section
open Set
open PositiveQMetric StrongConfluence
open NonposCharge (intDist)
open ChargeContinuity.Skel
open scoped ENNReal

namespace ChargeContinuity.Q1
variable {d : ℕ} {M : ExtMetric (Space d)} {P : ℝ → Space d} {p q : ℝ}

theorem mem_insp {x : Space d} : x ∈ insp (0 : Space d) 1 ↔ 1 / 200 < ‖x‖ ∧ ‖x‖ < 12 := by simp [insp, oband, gau]

/-- the ball of radius `1/2` about a point of the unit sphere is in `𝓥` -/
theorem ball_sub {x : Space d} (hx : ‖x‖ = 1) : Metric.ball x (1 / 2) ⊆ insp (0 : Space d) 1 := fun y hy => by
  have h1 : ‖y - x‖ < 1 / 2 := by rw [← dist_eq_norm]; exact hy
  have h2 := abs_lt.1 ((abs_norm_sub_norm_le y x).trans_lt h1)
  exact mem_insp.2 ⟨by linarith [h2.1], by linarith [h2.2]⟩

/-- in `𝓥`: a path of finite length, time = length -/
theorem len_vis (h : IsVis M (fun _ => 1) 0 1 P p q) {s s' : ℝ} (h1 : p ≤ s) (h2 : s ≤ s') (h3 : s' ≤ q) (hm : MapsTo P (Icc s s') (insp 0 1)) : IsPath M P s s' ∧ M.len P s s' = ENNReal.ofReal (s' - s) := by
  have h4 := h.time s s' h1 h2 h3 hm
  have h5 : IsPath M P s s' := by
    by_contra h6
    rw [wlen, dite_eq_right h6] at h4
    exact ENNReal.ofReal_ne_top h4.symm
  exact ⟨h5, by rw [← wlen_one h5, h4]⟩

/-- the first visit to `B̄_R` -/
theorem fst_facts (hP : ContinuousOn P (Icc p q)) {R τ : ℝ} (hτ : τ ∈ Icc p q) (hR : ‖P τ‖ ≤ R) (h0 : R ≤ ‖P p‖) :
    fstV P p q (Metric.closedBall 0 R) ∈ Icc p τ ∧ ‖P (fstV P p q (Metric.closedBall 0 R))‖ = R := by
  have hmem : ∀ {s}, s ∈ visits P p q (Metric.closedBall 0 R) ↔ s ∈ Icc p q ∧ ‖P s‖ ≤ R := by simp [visits]
  have hc : IsCompact (visits P p q (Metric.closedBall 0 R)) := A7.isCompact_hits hP Metric.isClosed_closedBall
  have hl := hc.isLeast_sInf ⟨τ, hmem.2 ⟨hτ, hR⟩⟩
  change IsLeast _ (fstV P p q (Metric.closedBall 0 R)) at hl
  set s := fstV P p q (Metric.closedBall 0 R)
  obtain ⟨h1, h2⟩ := hmem.1 hl.1
  refine ⟨⟨h1.1, hl.2 (hmem.2 ⟨hτ, hR⟩)⟩, ?_⟩
  obtain ⟨r, hr, hr'⟩ := intermediate_value_Icc' h1.1 (hP.norm.mono (Icc_subset_Icc le_rfl h1.2)) ⟨h2, h0⟩
  have h3 := hl.2 (hmem.2 ⟨⟨hr.1, hr.2.trans h1.2⟩, hr'.le⟩)
  rwa [le_antisymm h3 hr.2]

/-- the last visit to `B̄_R` -/
theorem lst_facts (hP : ContinuousOn P (Icc p q)) {R τ : ℝ} (hτ : τ ∈ Icc p q) (hR : ‖P τ‖ ≤ R) (h0 : R ≤ ‖P q‖) :
    lstV P p q (Metric.closedBall 0 R) ∈ Icc τ q ∧ ‖P (lstV P p q (Metric.closedBall 0 R))‖ = R := by
  have hmem : ∀ {s}, s ∈ visits P p q (Metric.closedBall 0 R) ↔ s ∈ Icc p q ∧ ‖P s‖ ≤ R := by simp [visits]
  have hc : IsCompact (visits P p q (Metric.closedBall 0 R)) := A7.isCompact_hits hP Metric.isClosed_closedBall
  have hl := hc.isGreatest_sSup ⟨τ, hmem.2 ⟨hτ, hR⟩⟩
  change IsGreatest _ (lstV P p q (Metric.closedBall 0 R)) at hl
  set s := lstV P p q (Metric.closedBall 0 R)
  obtain ⟨h1, h2⟩ := hmem.1 hl.1
  refine ⟨⟨hl.2 (hmem.2 ⟨hτ, hR⟩), h1.2⟩, ?_⟩
  obtain ⟨r, hr, hr'⟩ := intermediate_value_Icc h1.2 (hP.norm.mono (Icc_subset_Icc h1.1 le_rfl)) ⟨h2, h0⟩
  have h3 := hl.2 (hmem.2 ⟨⟨h1.1.trans hr.1, hr.2⟩, hr'.le⟩)
  rwa [le_antisymm hr.1 h3]

/-- a function which goes from `≥ 1` to `≤ 1/2` crosses `[1/2,1]` -/
theorem crossing {f : ℝ → ℝ} {a b : ℝ} (hf : ContinuousOn f (Icc a b)) (hab : a ≤ b) (h0 : 1 ≤ f a) (h1 : f b ≤ 1 / 2) :
    ∃ σ σ', a ≤ σ ∧ σ ≤ σ' ∧ σ' ≤ b ∧ f σ = 1 ∧ f σ' = 1 / 2 ∧ ∀ τ ∈ Icc σ σ', 1 / 2 ≤ f τ ∧ f τ ≤ 1 := by
  obtain ⟨s', hs'⟩ := A7.exists_firstHit hf (isClosed_Iic (a := (1 / 2 : ℝ))) ⟨b, right_mem_Icc.2 hab, h1⟩
  have hs1 : f s' ≤ 1 / 2 := hs'.hit
  have hf' := hf.mono (Icc_subset_Icc le_rfl hs'.mem.2)
  have hlow : ∀ τ ∈ Ico a s', 1 / 2 < f τ := fun τ hτ => not_le.1 (hs'.before τ hτ)
  have hs2 : f s' = 1 / 2 := by
    obtain ⟨r, hr, hr'⟩ := intermediate_value_Icc' hs'.mem.1 hf' ⟨hs1, by linarith⟩
    rcases hr.2.lt_or_eq with h | rfl
    exacts [absurd hr' (hlow r ⟨hr.1, h⟩).ne', hr']
  obtain ⟨s, hs⟩ := A7.exists_lastHit hf' (isClosed_Ici (a := (1 : ℝ))) ⟨a, left_mem_Icc.2 hs'.mem.1, h0⟩
  have hs3 : 1 ≤ f s := hs.hit
  have hup : ∀ τ ∈ Ioc s s', f τ < 1 := fun τ hτ => not_le.1 (hs.after τ hτ)
  have hs4 : f s = 1 := by
    obtain ⟨r, hr, hr'⟩ := intermediate_value_Icc' hs.mem.2 (hf'.mono (Icc_subset_Icc hs.mem.1 le_rfl)) ⟨by linarith, hs3⟩
    rcases hr.1.lt_or_eq with h | rfl
    exacts [absurd hr' (hup r ⟨h, hr.2⟩).ne, hr']
  refine ⟨s, s', hs.mem.1, hs.mem.2, hs'.mem.2, hs4, hs2, fun τ hτ => ⟨?_, ?_⟩⟩
  · rcases hτ.2.lt_or_eq with h | rfl
    exacts [(hlow τ ⟨hs.mem.1.trans hτ.1, h⟩).le, hs2.ge]
  · rcases hτ.1.lt_or_eq with h | rfl
    exacts [(hup τ ⟨h, hτ.2⟩).le, hs4.le]

/-- **A visiting path which comes to `B̄_{1/2}` spends the time `m` between its first and its last visit to `B̄_1`**, if points of `B̄_1` at distance `≥ 1/2` have `M`-distance `≥ m`. -/
theorem time_le (h : IsVis M (fun _ => 1) 0 1 P p q) {τ m : ℝ} (hτ : τ ∈ Icc p q) (hc : ‖P τ‖ ≤ 1 / 2) (hlow : ∀ x y : Space d, ‖x‖ ≤ 1 → ‖y‖ ≤ 1 → 1 / 2 ≤ ‖x - y‖ → ENNReal.ofReal m ≤ M (x, y)) :
    m ≤ lstV P p q (Metric.closedBall 0 1) - fstV P p q (Metric.closedBall 0 1) := by
  have e0 : 5 ≤ ‖P p‖ := by simpa using h.left
  have e1 : 5 ≤ ‖P q‖ := by simpa using h.right
  obtain ⟨f1, f2⟩ := fst_facts h.cont hτ (R := 1) (by linarith) (by linarith)
  obtain ⟨l1, l2⟩ := lst_facts h.cont hτ (R := 1) (by linarith) (by linarith)
  obtain ⟨σ, σ', h1, h2, h3, h4, h5, h6⟩ := crossing (h.cont.norm.mono (Icc_subset_Icc f1.1 hτ.2)) f1.2 f2.ge hc
  have h7 : M.len P σ σ' = ENNReal.ofReal (σ' - σ) := (len_vis h (f1.1.trans h1) h2 (h3.trans hτ.2) fun r hr => mem_insp.2 ⟨by linarith [(h6 r hr).1], by linarith [(h6 r hr).2]⟩).2
  have h8 : 1 / 2 ≤ ‖P σ - P σ'‖ := by linarith [norm_sub_norm_le (P σ) (P σ')]
  have h9 := (hlow _ _ h4.le (by linarith) h8).trans ((M.le_len P h2).trans_eq h7)
  have h10 := (ENNReal.ofReal_le_ofReal_iff (sub_nonneg.2 h2)).1 h9
  linarith [l1.1]

/-- **Between the first and the last visit to `B̄_5`** the path is a guarded path near every point of the unit sphere, with `ℓ` = time and `K = 1`. -/
theorem isRun_vis (h : IsVis M (fun _ => 1) 0 1 P p q) {x : Space d} (hx : ‖x‖ = 1) {s₀ s₁ : ℝ} (h0 : p ≤ s₀) (h01 : s₀ ≤ s₁) (h1 : s₁ ≤ q) :
    IsRun M (Metric.ball x (1 / 2)) (Metric.ball x (1 / 2)) 1 P (fun s => s) s₀ s₁ where
  le := h01
  cont := h.cont.mono (Icc_subset_Icc h0 h1)
  mono := fun _ _ _ _ h => h
  arc := fun s s' h2 h3 h4 hm => by
    obtain ⟨h5, h6⟩ := len_vis h (h0.trans h2) h3 (h4.trans h1) (hm.mono_right (ball_sub hx))
    exact ⟨h5, h6.le⟩
  cmp := fun s s' h2 h3 h4 hs hs' => by
    rw [ENNReal.ofReal_one, one_mul]
    refine (h.geo s s' (h0.trans h2) h3 (h4.trans h1) (ball_sub hx hs) (ball_sub hx hs')).trans ?_
    rw [wdist_one]
    exact Tkt.intDist_anti (ball_sub hx) _ _

end ChargeContinuity.Q1
