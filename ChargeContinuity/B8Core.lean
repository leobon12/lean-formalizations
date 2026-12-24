import ChargeContinuity.A7Main
import StrongConfluence.AttLevel

/-!
# `StB8`, part 1: attachment for any mesh and any 1-Lipschitz height

`D` is the source (the length of `P` and the exits), `E` the target (the links). `f` is a coordinate, `|· - z|`, or the maximum norm of `· - z`. The mesh `δ k` and the exit costs `low k x ∈ [0,∞]` are arbitrary; no measurability is asked.

* `exists_point`: (2.7) and the choice of the level: one point `p` of `P` with `Σ_k b_k low_k(p) ≤ (2/c₀) len_D(P) Σ_k b_k δ_k`.
* `intDist_le_links`: links which shrink to `x` join the first representative to `x`, at the sum of the costs.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology PositiveQMetric NonposCharge StrongConfluence
open StrongConfluence.Tkt (Reg)
open scoped ENNReal

namespace ChargeContinuity.B8
variable {d : ℕ} {D E : ExtMetric (Space d)}

/-- (2.7), if the height rises along `P` -/
theorem exists_point_up (hD : Reg D) {P : ℝ → Space d} {u v : ℝ} (hP : D.IsCurve P u v) (hfin : D.len P u v ≠ ∞) {f : Space d → ℝ} (hf : LipschitzWith 1 f) {c₀ : ℝ} (hc : 0 < c₀)
    (hrise : f (P u) + c₀ ≤ f (P v)) {δ : ℕ → ℝ} (hδ : ∀ k, 0 < δ k) (hδc : ∀ k, 2 * δ k ≤ c₀) {low : ℕ → Space d → ℝ≥0∞}
    (hexit : ∀ k, ∀ s ∈ Icc u v, ∀ t ∈ Icc s v, MapsTo P (Icc s t) (Metric.closedBall (P s) (δ k)) → dist (P t) (P s) = δ k → low k (P s) ≤ D.len P s t) (b : ℕ → ℝ≥0∞) :
    ∃ s ∈ Icc u v, ∑' k, b k * low k (P s) ≤ ENNReal.ofReal (2 / c₀) * D.len P u v * ∑' k, b k * ENNReal.ofReal (δ k) := by
  have hPc : ContinuousOn P (Icc u v) := NonposCharge.Proofs.isCurve_continuousOn hD hP
  obtain ⟨t, -, s, hs, -, -, h⟩ := Att.exists_level D (ρ := f) hP hfin (hf.continuous.comp_continuousOn hPc) (α := f (P u)) (β := f (P u) + c₀ / 2) (by linarith) (fun k => (hδ k).le) le_rfl
    (fun k => by linarith [hδc k]) (low := low) (fun k s hs _ s' hs' hr => by
      -- the piece raises `f` by `δ k`, so it leaves the ball of radius `δ k`
      have hsub : Icc s s' ⊆ Icc u v := Icc_subset_Icc hs.1 hs'.2
      have hd : δ k ≤ dist (P s') (P s) := by
        have h1 := hf.dist_le_mul (P s') (P s)
        rw [NNReal.coe_one, one_mul, Real.dist_eq] at h1
        linarith [le_abs_self (f (P s') - f (P s))]
      obtain ⟨t, ht, h1, h2⟩ := A7.exists_first_level (f := fun x => dist x (P s)) (continuous_id.dist continuous_const) (hPc.mono hsub) (q := δ k) (by rw [dist_self]; exact (hδ k).le) ⟨s', right_mem_Icc.2 hs'.1, hd⟩
      refine (hexit k s hs t ⟨ht.1, ht.2.trans hs'.2⟩ (fun r hr => ?_) h1).trans (eVariationOn.mono _ (Icc_subset_Icc le_rfl ht.2))
      rw [Metric.mem_closedBall]
      rcases hr.2.eq_or_lt with rfl | h3
      · exact h1.le
      · exact (h2 r ⟨hr.1, h3⟩).le) b
  refine ⟨s, hs, h.trans_eq ?_⟩
  rw [show f (P u) + c₀ / 2 - f (P u) = c₀ / 2 by ring, ENNReal.div_eq_inv_mul, ← ENNReal.ofReal_inv_of_pos (by linarith), inv_div]
  ring

/-- **(2.7) and the choice of the level.** `f` takes on `P` two values at distance `≥ c₀` (in either order), and all meshes are `≤ c₀/2`. A piece of `P` which runs from `P s` to distance `δ k` inside the ball of radius `δ k` costs at least `low k (P s)`. -/
theorem exists_point (hD : Reg D) {P : ℝ → Space d} {u v : ℝ} (hP : D.IsCurve P u v) (hfin : D.len P u v ≠ ∞) {f : Space d → ℝ} (hf : LipschitzWith 1 f) {c₀ : ℝ} (hc : 0 < c₀)
    {s₁ s₂ : ℝ} (h₁ : s₁ ∈ Icc u v) (h₂ : s₂ ∈ Icc u v) (hcov : f (P s₁) + c₀ ≤ f (P s₂)) {δ : ℕ → ℝ} (hδ : ∀ k, 0 < δ k) (hδc : ∀ k, 2 * δ k ≤ c₀) {low : ℕ → Space d → ℝ≥0∞}
    (hexit : ∀ k, ∀ s ∈ Icc u v, ∀ t ∈ Icc s v, MapsTo P (Icc s t) (Metric.closedBall (P s) (δ k)) → dist (P t) (P s) = δ k → low k (P s) ≤ D.len P s t) (b : ℕ → ℝ≥0∞) :
    ∃ s ∈ Icc u v, ∑' k, b k * low k (P s) ≤ ENNReal.ofReal (2 / c₀) * D.len P u v * ∑' k, b k * ENNReal.ofReal (δ k) := by
  -- it is enough to have the rise between two times in order, for `f` or for `-f`
  have key : ∀ {g : Space d → ℝ} {s t : ℝ}, LipschitzWith 1 g → u ≤ s → s ≤ t → t ≤ v → g (P s) + c₀ ≤ g (P t) →
      ∃ s ∈ Icc u v, ∑' k, b k * low k (P s) ≤ ENNReal.ofReal (2 / c₀) * D.len P u v * ∑' k, b k * ENNReal.ofReal (δ k) := fun {g s t} hg hs hst ht hr => by
    have hsub : Icc s t ⊆ Icc u v := Icc_subset_Icc hs ht
    have hle : D.len P s t ≤ D.len P u v := eVariationOn.mono _ hsub
    obtain ⟨p, hp, h⟩ := exists_point_up hD ⟨hst, hP.2.mono hsub⟩ (ne_top_of_le_ne_top hfin hle) hg hc hr hδ hδc
      (fun k s' hs' t' ht' => hexit k s' (hsub hs') t' ⟨ht'.1, ht'.2.trans ht⟩) b
    exact ⟨p, hsub hp, h.trans (by gcongr)⟩
  rcases le_total s₁ s₂ with h | h
  · exact key hf h₁.1 h h₂.2 hcov
  · exact key (g := fun x => -f x) hf.neg h₂.1 h h₁.2 (by linarith)

/-- **Links which shrink to `x`.** `q k` and `q (k+1)` are joined at cost `≤ c k` in the ball of radius `η k` about `x`, `η k → 0`, and all these balls are in `S`: then `q 0` is joined to `x` in `S` at cost `≤ Σ c k`. If the sum is infinite, nothing is said. -/
theorem intDist_le_links (hE : Reg E) {S : Set (Space d)} {x : Space d} (hx : x ∈ S) {q : ℕ → Space d} {c : ℕ → ℝ≥0∞} {η : ℕ → ℝ} (hη : Tendsto η atTop (𝓝 0))
    (hS : ∀ k, Metric.closedBall x (η k) ⊆ S) (hlink : ∀ k, intDist E (Metric.closedBall x (η k)) (q k) (q (k + 1)) ≤ c k) : intDist E S (q 0) x ≤ ∑' k, c k := by
  by_cases hs : ∑' k, c k = ∞
  · rw [hs]; exact le_top
  have hq : Tendsto q atTop (𝓝 x) := tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg)
    (fun k => (Tkt.mem_of_intDist_lt_top ((hlink k).trans_lt (ENNReal.ne_top_of_tsum_ne_top hs k).lt_top)).1) hη)
  exact (A7.intDist_le_tsum hE hx hq).trans (ENNReal.tsum_le_tsum fun k => (Tkt.intDist_anti (hS k) _ _).trans (hlink k))

end ChargeContinuity.B8
