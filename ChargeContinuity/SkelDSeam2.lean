import ChargeContinuity.SkelD
import ChargeContinuity.SkelD2
import ChargeContinuity.A7Main

/-!
# Derivations between the steps of Section 4, spans: `StB9` → `StD4`, `StB9` + `StD5` → `StD6`

* `span_step`: one good level. Joining the first and the last arm of the band by the bound of `StB9` gives `T(5r) ≤ K₁(A(T(B') - T(5r)) + B)`.
* `span_contract`: the case `B = 0`, the factor of one good level in `StD4`(a): `K'A/(1 + K'A)`.
* `spans_of_levels`: from `StD5` and good levels to the last clause of `StD6`.
* `reg_of_span`: `StD4`(a) and the exit bound of `StD1` give `StD4`(b).
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory TopologicalSpace Set Filter Topology
open PositiveQMetric StrongConfluence
open NonposCharge (Setup intDist intSetDist)
open HigherDimLQGMetric (ann)
open scoped Distributions ENNReal NNReal

namespace ChargeContinuity.Skel.DSeam
open Lvl (rad)

variable {d : ℕ} {D : ExtMetric (Space d)} {γ : ℝ → Space d} {ℓ : ℝ → ℝ} {s₀ s₁ K A B r : ℝ} {z : Space d}

/-- **Any two arms are joined at cost `≤ A(ℓ + ℓ') + B`** in the band `6r, 7r` with the buffer `5.5r, 8r`: the form of `StB9` for `s = t` -/
def Joins (D : ExtMetric (Space d)) (z : Space d) (r A B : ℝ) : Prop :=
  ∀ (P : ℝ → Space d) (u v : ℝ) (Q : ℝ → Space d) (u' v' : ℝ), IsArm .round D z r 6 7 P u v → IsArm .round D z r 6 7 Q u' v' →
    Join D (oband .round z r (11 / 2) 8) P u v Q u' v' (ENNReal.ofReal A * (D.len P u v + D.len Q u' v') + ENNReal.ofReal B)

/-- first and last visit to a closed set are attained -/
theorem visit_mem (hP : ContinuousOn γ (Icc s₀ s₁)) {F : Set (Space d)} (hF : IsClosed F) (hn : (visits γ s₀ s₁ F).Nonempty) : sInf (visits γ s₀ s₁ F) ∈ visits γ s₀ s₁ F ∧ sSup (visits γ s₀ s₁ F) ∈ visits γ s₀ s₁ F := by
  have hc : IsCompact (visits γ s₀ s₁ F) := A7.isCompact_hits hP hF
  exact ⟨hc.sInf_mem hn, hc.sSup_mem hn⟩

/-- the span is at least the length between any two visits -/
theorem le_rspan (hℓ : MonotoneOn ℓ (Icc s₀ s₁)) {F : Set (Space d)} {s t : ℝ} (hs : s ∈ visits γ s₀ s₁ F) (ht : t ∈ visits γ s₀ s₁ F) : ℓ t - ℓ s ≤ rspan γ ℓ s₀ s₁ F := by
  have hn : (visits γ s₀ s₁ F).Nonempty := ⟨s, hs⟩
  obtain ⟨h1, h2, h3⟩ := visits_bounds hn
  have e1 : sInf (visits γ s₀ s₁ F) ≤ s := csInf_le ⟨s₀, fun _ h => h.1.1⟩ hs
  have e2 : t ≤ sSup (visits γ s₀ s₁ F) := le_csSup ⟨s₁, fun _ h => h.1.2⟩ ht
  rw [rspan, ite_eq_left hn]
  exact sub_le_sub (hℓ ht.1 ⟨h1.trans h2, h3⟩ e2) (hℓ ⟨h1, h2.trans h3⟩ hs.1 e1)

/-- **One good level.** -/
theorem span_step (h : IsRun D (cband .round z r 6 7) (oband .round z r (11 / 2) 8) K γ ℓ s₀ s₁) (hr : 0 < r) (hK : 0 ≤ K) (hA : 0 ≤ A) (hB : 0 ≤ B) (h0 : 7 * r ≤ ‖γ s₀ - z‖) (h1 : 7 * r ≤ ‖γ s₁ - z‖)
    (hJ : Joins D z r A B) {B' : Set (Space d)} (hB' : Metric.closedBall z (7 * r) ⊆ B') :
    rspan γ ℓ s₀ s₁ (Metric.closedBall z (5 * r)) ≤ K * (A * (rspan γ ℓ s₀ s₁ B' - rspan γ ℓ s₀ s₁ (Metric.closedBall z (5 * r))) + B) := by
  have hmono : rspan γ ℓ s₀ s₁ (Metric.closedBall z (5 * r)) ≤ rspan γ ℓ s₀ s₁ B' := rspan_mono h.mono ((Metric.closedBall_subset_closedBall (by linarith)).trans hB')
  by_cases hn : (visits γ s₀ s₁ (Metric.closedBall z (5 * r))).Nonempty
  swap
  · have h2 : rspan γ ℓ s₀ s₁ (Metric.closedBall z (5 * r)) = 0 := by rw [rspan, ite_eq_right hn]
    rw [h2] at hmono ⊢
    exact mul_nonneg hK (add_nonneg (mul_nonneg hA (by linarith)) hB)
  obtain ⟨⟨hσ, hσ'⟩, ⟨hτ, hτ'⟩⟩ := visit_mem h.cont Metric.isClosed_closedBall hn
  have hστ := (visits_bounds hn).2.1
  have hT : rspan γ ℓ s₀ s₁ (Metric.closedBall z (5 * r)) = ℓ (sSup (visits γ s₀ s₁ (Metric.closedBall z (5 * r)))) - ℓ (sInf (visits γ s₀ s₁ (Metric.closedBall z (5 * r)))) := by rw [rspan, ite_eq_left hn]
  set σ := sInf (visits γ s₀ s₁ (Metric.closedBall z (5 * r)))
  set τ := sSup (visits γ s₀ s₁ (Metric.closedBall z (5 * r)))
  rw [Metric.mem_closedBall, dist_eq_norm] at hσ' hτ'
  have hf : Continuous fun x : Space d => ‖x - z‖ := continuous_norm.comp (continuous_id.sub continuous_const)
  obtain ⟨s, t, a1, a2, a3, a4, a5, a6, -⟩ := A7.exists_arm' hf (h.cont.mono (Icc_subset_Icc le_rfl hσ.2)) hσ.1 (p := 6 * r) (q := 7 * r) (by linarith) h0 (by linarith)
  obtain ⟨s', t', b1, b2, b3, b4, b5, b6, -⟩ := A7.exists_arm hf (h.cont.mono (Icc_subset_Icc hτ.1 le_rfl)) hτ.2 (p := 6 * r) (q := 7 * r) (by linarith) (by linarith) h1
  have hts' : t ≤ s' := a3.trans (hστ.trans b1)
  have hmA : MapsTo γ (Icc s t) (cband .round z r 6 7) := fun x hx => by
    change r * 6 ≤ ‖γ x - z‖ ∧ ‖γ x - z‖ ≤ r * 7
    rcases hx.1.eq_or_lt with rfl | hx1
    · rw [a4]; constructor <;> linarith
    rcases hx.2.eq_or_lt with rfl | hx2
    · rw [a5]; constructor <;> linarith
    have := a6 x ⟨hx1, hx2⟩; constructor <;> linarith [this.1, this.2]
  have hmB : MapsTo γ (Icc s' t') (cband .round z r 6 7) := fun x hx => by
    change r * 6 ≤ ‖γ x - z‖ ∧ ‖γ x - z‖ ≤ r * 7
    rcases hx.1.eq_or_lt with rfl | hx1
    · rw [b4]; constructor <;> linarith
    rcases hx.2.eq_or_lt with rfl | hx2
    · rw [b5]; constructor <;> linarith
    have := b6 x ⟨hx1, hx2⟩; constructor <;> linarith [this.1, this.2]
  have ht1 : t ≤ s₁ := a3.trans hσ.2
  have hs0 : s₀ ≤ s' := hτ.1.trans b1
  obtain ⟨p1, l1⟩ := h.arc s t a1 a2.le ht1 hmA
  obtain ⟨p2, l2⟩ := h.arc s' t' hs0 b2.le b3 hmB
  obtain ⟨q, hq, q', hq', hj⟩ := hJ γ s t γ s' t' ⟨p1, hmA, Or.inr ⟨by change ‖_‖ = _; rw [a4]; ring, by change ‖_‖ = _; rw [a5]; ring⟩⟩ ⟨p2, hmB, Or.inl ⟨by change ‖_‖ = _; rw [b4]; ring, by change ‖_‖ = _; rw [b5]; ring⟩⟩
  have hqq : q ≤ q' := hq.2.trans (hts'.trans hq'.1)
  have m := h.mono
  have i1 : ℓ s ≤ ℓ t := m ⟨a1, a2.le.trans ht1⟩ ⟨a1.trans a2.le, ht1⟩ a2.le
  have i2 : ℓ s' ≤ ℓ t' := m ⟨hs0, b2.le.trans b3⟩ ⟨hs0.trans b2.le, b3⟩ b2.le
  have hc := h.cmp q q' (a1.trans hq.1) hqq (hq'.2.trans b3) (hmA hq) (hmB hq')
  have hc' : ENNReal.ofReal (ℓ q' - ℓ q) ≤ ENNReal.ofReal (K * (A * ((ℓ t - ℓ s) + (ℓ t' - ℓ s')) + B)) := by
    refine hc.trans ?_
    rw [ENNReal.ofReal_mul hK, ENNReal.ofReal_add (mul_nonneg hA (by linarith)) hB, ENNReal.ofReal_mul hA, ENNReal.ofReal_add (by linarith) (by linarith)]
    exact mul_le_mul_right (hj.trans (add_le_add (mul_le_mul_right (add_le_add l1 l2) _) le_rfl)) _
  have hc2 := (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hK (add_nonneg (mul_nonneg hA (by linarith)) hB))).1 hc'
  have j1 : ℓ q ≤ ℓ σ := m ⟨a1.trans hq.1, hq.2.trans ht1⟩ hσ (hq.2.trans a3)
  have j2 : ℓ τ ≤ ℓ q' := m hτ ⟨hs0.trans hq'.1, hq'.2.trans b3⟩ (b1.trans hq'.1)
  have j3 : ℓ t ≤ ℓ σ := m ⟨a1.trans a2.le, ht1⟩ hσ a3
  have j4 : ℓ τ ≤ ℓ s' := m hτ ⟨hs0, b2.le.trans b3⟩ b1
  have j5 : ℓ t' - ℓ s ≤ rspan γ ℓ s₀ s₁ B' := le_rspan m ⟨⟨a1, a2.le.trans ht1⟩, hB' (by rw [Metric.mem_closedBall, dist_eq_norm, a4])⟩ ⟨⟨hs0.trans b2.le, b3⟩, hB' (by rw [Metric.mem_closedBall, dist_eq_norm, b5])⟩
  rw [hT]
  refine (show ℓ τ - ℓ σ ≤ ℓ q' - ℓ q by linarith).trans (hc2.trans ?_)
  gcongr
  linarith

/-- **`StD4`(a), the factor of one good level**: with `C = A` from `StB9`, `T(5r) ≤ (K'C/(1 + K'C)) T(B')`. -/
theorem span_contract (h : IsRun D (cband .round z r 6 7) (oband .round z r (11 / 2) 8) K γ ℓ s₀ s₁) (hr : 0 < r) (hK : 0 ≤ K) (hA : 0 ≤ A) (h0 : 7 * r ≤ ‖γ s₀ - z‖) (h1 : 7 * r ≤ ‖γ s₁ - z‖)
    (hJ : Joins D z r A 0) {B' : Set (Space d)} (hB' : Metric.closedBall z (7 * r) ⊆ B') : rspan γ ℓ s₀ s₁ (Metric.closedBall z (5 * r)) ≤ K * A / (1 + K * A) * rspan γ ℓ s₀ s₁ B' := by
  have h2 := span_step h hr hK hA le_rfl h0 h1 hJ hB'
  have h3 : 0 < 1 + K * A := by positivity
  rw [div_mul_eq_mul_div, le_div_iff₀ h3]
  linarith

/-- the balls of consecutive levels are nested with room: `B̄(z_j, 7r_j) ⊆ B̄(z_{j-1}, 5r_{j-1})` -/
theorem ball_nested {w A : ℝ} (hw : 0 < w) (hw' : d * w ≤ 1 / 1000) (hA : 2 ≤ A) {n j : ℕ} (hj : 1 ≤ j) (hj' : j ≤ 2 * n) (x : Space d) :
    Metric.closedBall (ctr w A n j x) (7 * rad A j) ⊆ Metric.closedBall (ctr w A n (j - 1) x) (5 * rad A (j - 1)) := by
  have hA0 : 0 < A := by linarith
  have h1 : ‖ctr w A n j x - x‖ ≤ d * w * rad A j := Sep.norm_site_sub_le hw (by linarith) (by exact_mod_cast hj') x
  have h2 : ‖ctr w A n (j - 1) x - x‖ ≤ d * w * rad A (j - 1) := Sep.norm_site_sub_le hw (by linarith) (by exact_mod_cast (Nat.sub_le j 1).trans hj') x
  have h3 : rad A (j - 1) = A * rad A j := by
    unfold Lvl.rad
    rw [Nat.cast_sub hj, Nat.cast_one, ← zpow_one_add₀ hA0.ne']; congr 1; ring
  have h4 : 0 < rad A j := zpow_pos hA0 _
  have h5 : 2 * rad A j ≤ rad A (j - 1) := by rw [h3]; gcongr
  refine Metric.closedBall_subset_closedBall' ?_
  rw [dist_eq_norm]
  have h6 : ‖ctr w A n j x - ctr w A n (j - 1) x‖ ≤ ‖ctr w A n j x - x‖ + ‖ctr w A n (j - 1) x - x‖ := by rw [← norm_neg (ctr w A n (j - 1) x - x), neg_sub]; exact norm_sub_le_norm_sub_add_norm_sub _ _ _
  have h7 : d * w * rad A j ≤ 1 / 1000 * rad A j := by gcongr
  have h8 : d * w * rad A (j - 1) ≤ 1 / 1000 * rad A (j - 1) := mul_le_mul_of_nonneg_right hw' (by linarith)
  linarith

open Finset in
open scoped Classical in
/-- **`StD5` → `StD6`, one realization, one point `x`.** `s j` are the units, `G j` a property of the level which contains `Joins … Aη (B₀ s_j)`; `K₁Aη ≤ θ(C₄,C₅,C₆)` of `StD5`. Then the set `I` of `StD5` serves all paths of `IsSpanRun`. -/
theorem spans_of_levels {w A C₄ K₁ C₅ C₆ Aη B₀ θ M : ℝ} {n : ℕ} {x : Space d} (hw : 0 < w) (hw' : d * w ≤ 1 / 1000) (hA : 2 ≤ A) (hK : 1 ≤ K₁) (hAη : 0 ≤ Aη) (hB₀ : 0 ≤ B₀) (hθ : 0 < θ) (hAθ : K₁ * Aη ≤ θ) (hM : 0 < M)
    (h5 : ∀ (n : ℕ) (s : ℕ → ℝ) (G : ℕ → Prop), (∀ j, 0 < s j) → (#{j ∈ Finset.Icc 1 (2 * n) | ¬ G j} : ℝ) ≤ 1 / 8 * n →
      ∑ j ∈ Finset.Icc 2 (2 * n), |Real.log (s j / s (j - 1))| ≤ C₆ * n → (∀ i ∈ Finset.Icc n (2 * n), Real.exp (-(C₅ * n)) ≤ s i) →
      ∃ I : Finset ℕ, I ⊆ Finset.Icc n (2 * n) ∧ (n : ℝ) / 2 ≤ #I ∧ (∀ i ∈ I, G i) ∧ ∀ i ∈ I, ∀ T : ℕ → ℝ≥0∞,
        (∀ j ∈ Finset.Ioc (i - n / 3) i, T j ≤ T (j - 1)) → (∀ j ∈ Finset.Ioc (i - n / 3) i, G j → T j ≤ ENNReal.ofReal θ * T (j - 1) + ENNReal.ofReal (K₁ * B₀ * s j)) →
        T (i - n / 3) ≤ ENNReal.ofReal (Real.exp (C₄ * n)) → T i ≤ ENNReal.ofReal (M * s i))
    {s : ℕ → ℝ} {G : ℕ → Prop} (hs : ∀ j, 0 < s j) (hG : ∀ j, G j → Joins D (ctr w A n j x) (rad A j) Aη (B₀ * s j)) (hbad : (#{j ∈ Finset.Icc 1 (2 * n) | ¬ G j} : ℝ) ≤ 1 / 8 * n)
    (hsum : ∑ j ∈ Finset.Icc 2 (2 * n), |Real.log (s j / s (j - 1))| ≤ C₆ * n) (hlow : ∀ i ∈ Finset.Icc n (2 * n), Real.exp (-(C₅ * n)) ≤ s i) :
    ∃ I : Finset ℕ, I ⊆ Finset.Icc n (2 * n) ∧ (n : ℝ) / 2 ≤ #I ∧ (∀ i ∈ I, G i) ∧ ∀ i ∈ I, ∀ (γ : ℝ → Space d) (ℓ : ℝ → ℝ) (s₀ s₁ : ℝ), IsSpanRun D w A C₄ K₁ n i x γ ℓ s₀ s₁ →
      rspan γ ℓ s₀ s₁ (Metric.closedBall (ctr w A n i x) (5 * rad A i)) ≤ M * s i := by
  obtain ⟨I, h1, h2, h3, h4⟩ := h5 n s G hs hbad hsum hlow
  refine ⟨I, h1, h2, h3, fun i hi γ ℓ s₀ s₁ hR => ?_⟩
  have hA0 : 0 < A := by linarith
  have hin : i ≤ 2 * n := (Finset.mem_Icc.1 (h1 hi)).2
  have key : ∀ j ∈ Finset.Ioc (i - n / 3) i, Metric.closedBall (ctr w A n j x) (7 * rad A j) ⊆ Metric.closedBall (ctr w A n (j - 1) x) (5 * rad A (j - 1)) := fun j hj => by
    have := Finset.mem_Ioc.1 hj
    exact ball_nested hw hw' hA (by omega) (by omega) x
  have hrad : ∀ j, 0 < rad A j := fun j => zpow_pos hA0 _
  have h6 := h4 i hi (fun j => ENNReal.ofReal (rspan γ ℓ s₀ s₁ (Metric.closedBall (ctr w A n j x) (5 * rad A j)))) (fun j hj => ENNReal.ofReal_le_ofReal (rspan_mono hR.mono ((Metric.closedBall_subset_closedBall (by linarith [hrad j])).trans (key j hj)))) (fun j hj hg => ?_)
    (ENNReal.ofReal_le_ofReal hR.start)
  · exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hM.le (hs i).le)).1 h6
  · have h7 := span_step (hR.run j hj) (hrad j) (by linarith) hAη (mul_nonneg hB₀ (hs j).le) ((by linarith [hrad j] : 7 * rad A j ≤ 8 * rad A j).trans (hR.ends j hj).1) ((by linarith [hrad j] : 7 * rad A j ≤ 8 * rad A j).trans (hR.ends j hj).2) (hG j hg) (key j hj)
    have h8 := rspan_nonneg (P := γ) hR.mono (Metric.closedBall (ctr w A n j x) (5 * rad A j))
    have h9 := rspan_nonneg (P := γ) hR.mono (Metric.closedBall (ctr w A n (j - 1) x) (5 * rad A (j - 1)))
    rw [← ENNReal.ofReal_mul hθ.le, ← ENNReal.ofReal_add (mul_nonneg hθ.le h9) (mul_nonneg (mul_nonneg (by linarith) hB₀) (hs j).le)]
    refine ENNReal.ofReal_le_ofReal (h7.trans ?_)
    have h10 := mul_le_mul_of_nonneg_right hAθ h9
    have h11 : 0 ≤ K₁ * Aη * rspan γ ℓ s₀ s₁ (Metric.closedBall (ctr w A n j x) (5 * rad A j)) := by positivity
    linarith

/-- **`StD4`(a) and the exit bound of `StD1` give `StD4`(b)**, with the margin `c₁/(2K'b)`, `t ≤ b`, and the depth of `StD4`: the last hypothesis is `k₀ ≥ C'K'(N + log M + log 1/u) + Φ'(K')`, `ε = c₁ log 2/(4K')`. (For `StD4` take the smaller one of the two constants; both parts allow a smaller `c₁`.) -/
theorem reg_of_span {φ : PinDensity (Space d)} {g : Distr d} {χ : ℝ → ℝ} {t b b₁ c₀ c₁ ρ L w₀ C N K' u M k₀ : ℝ} {Φ : ℝ → ℝ} {x : Space d} (hL : LocEv D φ g χ t b₁ c₀ ρ L w₀ C N Φ) (ht : 0 < t) (htb : t ≤ b) (hx : x ∈ Metric.closedBall 0 ρ)
    (hc : 0 < c₁) (hc' : c₁ ≤ 1) (hK' : 1 ≤ K') (hu : 0 < u) (h : IsRun D (Metric.ball x u) (Metric.ball x u) K' γ ℓ s₀ s₁) (h1 : u ≤ ‖γ s₁ - x‖)
    (ha : ∀ r₁ r₂ : ℝ, 0 < r₁ → r₁ ≤ Real.exp (-(C * N)) → r₁ ^ (7 / 8 : ℝ) ≤ r₂ → r₂ ≤ u → rspan γ ℓ s₀ s₁ (Metric.closedBall x r₁) ≤ (r₁ / r₂) ^ (c₁ / K') * rspan γ ℓ s₀ s₁ (Metric.closedBall x r₂))
    (hM : 1 ≤ M) (hlen : ℓ s₁ - ℓ s₀ ≤ M) (hxγ : x ∈ γ '' Icc s₀ s₁)
    (hk₀ : ∀ k : ℕ, k₀ ≤ k → msh k ≤ Real.exp (-(C * N)) ∧ msh k ^ (7 / 8 : ℝ) ≤ u ∧ msh k < u ∧ C * N + Φ (1 / (c₁ * Real.log 2 / (4 * K'))) ≤ k ∧ Real.log M + c₁ / K' * Real.log (1 / u) ≤ c₁ / (4 * K') * (k * Real.log 2)) :
    RegPt φ g (chg χ t) (c₁ / (2 * K' * b)) 0 k₀ x := by
  intro k hk
  obtain ⟨e1, e2, e3, e4, e5⟩ := hk₀ k hk
  have hl2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hl2' : Real.log 2 ≤ 1 := (Real.log_le_sub_one_of_pos two_pos).trans (by norm_num)
  have hK0 : 0 < K' := by linarith
  have hr := msh_pos k
  set ε := c₁ * Real.log 2 / (4 * K') with hε
  have hε0 : 0 < ε := by positivity
  have hε1 : ε ≤ 1 := by rw [hε, div_le_one (by positivity)]; nlinarith
  obtain ⟨s, hs, rfl⟩ := hxγ
  have hf : Continuous fun y : Space d => ‖y - γ s‖ := continuous_norm.comp (continuous_id.sub continuous_const)
  obtain ⟨e, he, a1, a2⟩ := A7.exists_first_level hf (h.cont.mono (Icc_subset_Icc hs.1 le_rfl)) (a := s) (b := s₁) (q := msh k) (by simpa using hr.le) ⟨s₁, right_mem_Icc.2 hs.2, e3.le.trans h1⟩
  have hm : MapsTo γ (Icc s e) (Metric.ball (γ s) u) := fun y hy => by
    rw [Metric.mem_ball, dist_eq_norm]
    rcases hy.2.eq_or_lt with rfl | hlt
    · rw [a1]; exact e3
    · exact (a2 y ⟨hy.1, hlt⟩).trans e3
  obtain ⟨p1, p2⟩ := h.arc s e hs.1 he.1 he.2 hm
  have b1 := (hL.exit ε hε0 hε1 k e4 (γ s) hx γ s e p1 rfl a1.ge).trans p2
  have b2 : ℓ e - ℓ s ≤ rspan γ ℓ s₀ s₁ (Metric.closedBall (γ s) (msh k)) := le_rspan h.mono ⟨hs, Metric.mem_closedBall_self hr.le⟩ ⟨⟨hs.1.trans he.1, he.2⟩, by rw [Metric.mem_closedBall, dist_eq_norm, a1]⟩
  have hpos : 0 < (msh k / u) ^ (c₁ / K') := Real.rpow_pos_of_pos (by positivity) _
  have b3 : ℓ e - ℓ s ≤ (msh k / u) ^ (c₁ / K') * M := b2.trans ((ha _ u hr e1 e2 le_rfl).trans (mul_le_mul_of_nonneg_left ((rspan_le h.le h.mono _).trans hlen) hpos.le))
  have b4 : Real.exp (-(ε * k)) * msh k ^ χ t * Real.exp (t * smoothAvg φ g k (γ s)) ≤ (msh k / u) ^ (c₁ / K') * M := (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 (b1.trans (ENNReal.ofReal_le_ofReal b3))
  have hlr : Real.log (msh k) = -(k * Real.log 2) := by rw [msh, Real.log_pow, Real.log_inv]; ring
  have b5 := Real.log_le_log (by positivity) b4
  rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity), Real.log_exp, Real.log_exp, Real.log_rpow hr, Real.log_rpow (by positivity), Real.log_div hr.ne' hu.ne', hlr] at b5
  rw [one_div, Real.log_inv] at e5
  set κ : ℝ := k * Real.log 2 with hκ
  have hκ0 : 0 ≤ κ := by positivity
  have hεk : ε * k = c₁ / (4 * K') * κ := by rw [hε, hκ]; ring
  rw [hεk] at b5
  have e6 : c₁ / K' * κ = 4 * (c₁ / (4 * K') * κ) := by field_simp
  have b6 : t * smoothAvg φ g k (γ s) ≤ χ t * κ - 2 * (c₁ / (4 * K') * κ) := by nlinarith [b5, e5, e6]
  have b7 : smoothAvg φ g k (γ s) ≤ (χ t * κ - 2 * (c₁ / (4 * K') * κ)) / t := by rw [le_div_iff₀ ht]; linarith
  refine b7.trans ?_
  have b8 : c₁ / (2 * K' * b) ≤ c₁ / (2 * K') / t := by rw [div_div]; gcongr
  have b9 : (χ t * κ - 2 * (c₁ / (4 * K') * κ)) / t = (chg χ t - c₁ / (2 * K') / t) * κ := by rw [chg]; field_simp; ring
  rw [b9, add_zero]
  gcongr

end ChargeContinuity.Skel.DSeam
