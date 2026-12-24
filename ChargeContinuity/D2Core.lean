import ChargeContinuity.D2Lev
import ChargeContinuity.D2Arith

/-!
# `StD2`, part 3b: Lemma 4.1(c) in one realization

`Ev … η k`: the estimates at the depth `k` with the slack `ηk`: averages against `H_k`, averages at shifted depths, links, exits.
* `few_bad`: (4.3) at all but a quarter of the levels, from `Ev` at all depths `≥ k` with the slack `κε`.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology
open PositiveQMetric StrongConfluence
open NonposCharge (intDist)
open ChargeContinuity.Skel
open scoped ENNReal

namespace ChargeContinuity.D2

variable {d : ℕ}

/-- the estimates at the depth `k`, slack `ηk`, in the ball of radius `ρ + 1` -/
structure Ev (E : ℝ → ExtMetric (Space d)) (H h : ℕ → Space d → ℝ) (Rep : ℕ → Set (Space d)) (χ : ℝ → ℝ) (t θ R A Λ' ρ η : ℝ) (k : ℕ) : Prop where
  osc : ∀ x ∈ Metric.closedBall (0 : Space d) (ρ + 1), |h k x - H k x| ≤ η * k
  shift : ∀ l : ℕ, (l : ℝ) ≤ 20 * Real.log (k + 2) → ∀ x ∈ Metric.closedBall (0 : Space d) (ρ + 1), ∀ y : Space d, ‖x - y‖ ≤ (k + 1) * msh k → |h (k + l) y - h k x| ≤ η * k
  link : ∀ x ∈ Metric.closedBall (0 : Space d) (ρ + 1), Linked E {t} Rep A Λ' (fun s => R * Real.exp (η * k) * (msh k ^ χ s * Real.exp (s * H k x))) k x
  exit : ∀ x ∈ Metric.closedBall (0 : Space d) (ρ + 1), ∀ (γ : ℝ → Space d) (u w : ℝ), IsPath (E t) γ u w → γ u = x → msh k ≤ ‖γ w - x‖ → ENNReal.ofReal (θ * Real.exp (-(η * k)) * (msh k ^ χ t * Real.exp (t * H k x))) ≤ (E t).len γ u w

theorem Ev.mono {E : ℝ → ExtMetric (Space d)} {H h : ℕ → Space d → ℝ} {Rep : ℕ → Set (Space d)} {χ : ℝ → ℝ} {t θ R A Λ' ρ η η' : ℝ} {k : ℕ} (hθ : 0 ≤ θ) (hR : 0 ≤ R) (he : Ev E H h Rep χ t θ R A Λ' ρ η k) (hη : η ≤ η') : Ev E H h Rep χ t θ R A Λ' ρ η' k := by
  have h1 : η * k ≤ η' * k := by gcongr
  have hc : ∀ x s, R * Real.exp (η * k) * (msh k ^ χ s * Real.exp (s * H k x)) ≤ R * Real.exp (η' * k) * (msh k ^ χ s * Real.exp (s * H k x)) := fun x s => by
    have := Real.rpow_nonneg (msh_pos k).le (χ s); gcongr
  refine ⟨fun x hx => (he.osc x hx).trans h1, fun l hl x hx y hy => (he.shift l hl x hx y hy).trans h1, fun x hx => ?_, fun x hx γ u w h2 h3 h4 => le_trans (ENNReal.ofReal_le_ofReal ?_) (he.exit x hx γ u w h2 h3 h4)⟩
  · obtain ⟨a1, a2, a3⟩ := he.link x hx
    exact ⟨a1, fun y hy v hv w hw b1 b2 s hs => (a2 y hy v hv w hw b1 b2 s hs).trans (ENNReal.ofReal_le_ofReal (hc x s)), fun v hv w hw b1 b2 s hs => (a3 v hv w hw b1 b2 s hs).trans (ENNReal.ofReal_le_ofReal (hc x s))⟩
  · have := Real.rpow_nonneg (msh_pos k).le (χ t); gcongr

variable [NeZero d] {E : ℝ → ExtMetric (Space d)} {H h : ℕ → Space d → ℝ} {Rep : ℕ → Set (Space d)} {χ : ℝ → ℝ} {t θ R A Λ' ρ : ℝ}

/-- **The path across the ball**, of length `≤ e^{X/4} 2^{-kχ(t)} e^{t h_k(y)}`, `X = aεk` -/
theorem crossing {a b Λ κ ε : ℝ} (ha : 0 < a) (hat : a ≤ t) (htb : t ≤ b) (hΛ : |χ t| ≤ Λ) (hR : 1 ≤ R) (hA : 1 ≤ A) (hε : 0 < ε) (hκ : 0 < κ) (hκ2 : κ * (2 + 3 * b) ≤ a / 8)
    {k : ℕ} (hE : ∀ j, k ≤ j → Ev E H h Rep χ t θ R A Λ' ρ (κ * ε) j) (n1 : 144 * max A Λ' ≤ k) (n2 : Real.log R + (1 + Λ) * (4 * pp k + 2) ≤ a * ε * k / 8)
    (n6 : 4 * (pp k : ℝ) + 2 ≤ k) {y : Space d} (hy : y ∈ Metric.closedBall (0 : Space d) ρ) {ϑ : Space d → ℝ} (hϑ : LevFn y k ϑ) :
    ∃ (P : ℝ → Space d) (L : ℝ), Tkt.IsArc (E t) (Metric.ball y (msh k)) P L ∧ ϑ (P 0) ≤ ϑ y - msh k / 2 ∧ ϑ y + msh k / 2 + msh k / 16 ≤ ϑ (P L) ∧ L ≤ Real.exp (-(k * Real.log 2) * χ t + t * h k y + a * ε * k / 4) := by
  have hk0 := Nat.cast_nonneg (α := ℝ) k
  have hr := msh_pos k
  have hr1 := msh_le_one k
  have ht : 0 < t := ha.trans_le hat
  have hb : 0 < b := ht.trans_le htb
  have hl0 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hl1 : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
  have hl2 : 1 / 2 ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hεk : 0 ≤ ε * k := by positivity
  rw [mem_closedBall_zero_iff] at hy
  have hF : ∀ z : Space d, ‖z - y‖ ≤ msh k → z ∈ Metric.closedBall (0 : Space d) (ρ + 1) := fun z hz => by
    rw [mem_closedBall_zero_iff, show z = (z - y) + y by abel]; linarith [norm_add_le (z - y) y]
  have hF' : ∀ z : Space d, ‖z - y‖ ≤ msh k → ‖y - z‖ ≤ (k + 1) * msh k := fun z hz => by
    rw [norm_sub_rev]; exact hz.trans (le_mul_of_one_le_left hr.le (by linarith))
  have hyF : y ∈ Metric.closedBall (0 : Space d) (ρ + 1) := hF y (by simpa using hr.le)
  obtain ⟨hLip, e, he, hray⟩ := levFn hϑ
  have hrad : ∀ B' ≤ max A Λ', B' * ((k + (4 * pp k + 2) : ℕ) + 1 : ℝ) ^ 2 * msh (k + (4 * pp k + 2)) ≤ msh k / 16 := fun B' hB' => by
    refine le_trans ?_ (depth_rad (le_max_of_le_left (by linarith)) n1)
    have := msh_pos (k + (4 * pp k + 2)); gcongr
  set Y : ℝ := -(k * Real.log 2) * χ t + t * h k y with hY
  -- the path across the ball
  set m : ℕ := 4 * pp k + 2 with hm
  have hmr : (m : ℝ) = 4 * pp k + 2 := by rw [hm]; push_cast; ring
  have hmk : (m : ℝ) ≤ k := by rw [hmr]; exact n6
  have hcost : ∀ z : Space d, ‖z - y‖ ≤ 5 / 8 * msh k → R * Real.exp (κ * ε * (k + m : ℕ)) * (msh (k + m) ^ χ t * Real.exp (t * H (k + m) z)) ≤ Real.exp (Y + a * ε * k / 8 + Real.log R + Λ * m) := fun z hz => by
    have hz' : ‖z - y‖ ≤ msh k := by linarith
    have h1 := (abs_le.1 ((hE (k + m) (Nat.le_add_right _ _)).osc z (hF z hz'))).1
    have h2 := (abs_le.1 ((hE k le_rfl).shift m (by rw [hmr]; exact pp_log k) y hyF z (hF' z hz'))).2
    rw [B7.msh_rpow]
    rw [Nat.cast_add] at h1 ⊢
    exact num_link ht.le htb hΛ (zero_lt_one.trans_le hR) hκ.le hε.le hκ2 hk0 (Nat.cast_nonneg m) hmk hl0.le hl1 (hz := h (k + m) z) (by linarith) (by linarith)
  obtain ⟨P, L, hP, hP0, hPL, hL⟩ := cross (E := E) (T := {t}) (Rep := Rep) (A := A) (Λ := Λ') (t := t) (c := fun z s => R * Real.exp (κ * ε * (k + m : ℕ)) * (msh (k + m) ^ χ s * Real.exp (s * H (k + m) z))) rfl (k := k) (p := pp k) (y := y) he (Real.exp_pos _) hA
    (fun z hz => ⟨(hE (k + m) (Nat.le_add_right _ _)).link z (hF z (by linarith)), hcost z hz⟩) (hrad A (le_max_left _ _)) (hrad Λ' (le_max_right _ _))
  have hL' : L ≤ Real.exp (Y + a * ε * k / 4) := by
    refine hL.trans ((mul_le_mul_of_nonneg_right (two_pow_le (pp k)) (Real.exp_pos _).le).trans ?_)
    rw [← Real.exp_add, Real.exp_le_exp, ← hmr]
    rw [← hmr] at n2; linarith
  have hlip : ∀ x z : Space d, |ϑ x - ϑ z| ≤ ‖x - z‖ := fun x z => by simpa [Real.dist_eq, dist_eq_norm] using hLip.dist_le_mul x z
  have e0 := (abs_le.1 (hlip (P 0) _)).2.trans hP0
  have e1 := (abs_le.1 ((abs_sub_comm _ _).trans_le (hlip (P L) (y + (5 / 8 * msh k) • e)))).2.trans hPL
  rw [sub_eq_add_neg y, ← neg_smul, hray _ (by rw [abs_neg, abs_of_pos (by positivity)]; linarith)] at e0
  rw [hray _ (by rw [abs_of_pos (by positivity)]; linarith)] at e1
  exact ⟨P, L, hP, by linarith, by linarith, hL'⟩

/-- **Lemma 4.1(c) with many levels**, in one realization. `X = aεk`. -/
theorem few_bad (hreg : Tkt.Reg (E t)) {a b Λ κ ε δs c₂ : ℝ} (ha : 0 < a) (hat : a ≤ t) (htb : t ≤ b) (hΛ : |χ t| ≤ Λ) (hθ : 0 < θ) (hR : 1 ≤ R) (hA : 1 ≤ A) (hε : 0 < ε) (hε1 : ε ≤ 1)
    (hκ : 0 < κ) (hκ1 : κ * (2 + 3 * b) ≤ 1 / 16) (hκ2 : κ * (2 + 3 * b) ≤ a / 8) (hδ : 0 < δs) (hδ1 : δs ≤ 1) (hδb : b * δs ≤ 1 / 8) (hq : ∀ s ∈ Icc a b, |s - t| ≤ c₂ → |chg χ s - chg χ t| ≤ δs)
    {k : ℕ} (hE : ∀ j, k ≤ j → Ev E H h Rep χ t θ R A Λ' ρ (κ * ε) j) (n1 : 144 * max A Λ' ≤ k) (n2 : Real.log R + (1 + Λ) * (4 * pp k + 2) ≤ a * ε * k / 8) (n3 : -Real.log θ ≤ a * ε * k / 8)
    (n4 : 3 * (Λ / a + 2) ≤ ε * k / 2) (n5 : 6 ≤ a * ε * k) (n6 : 4 * (pp k : ℝ) + 2 ≤ k) {y : Space d} (hy : y ∈ Metric.closedBall (0 : Space d) ρ) {ϑ : Space d → ℝ} (hϑ : LevFn y k ϑ) :
    volume (badLev ϑ y k fun v => ∀ l : ℕ, ∀ s ∈ Icc a b, |s - t| ≤ c₂ → h (k + l) v ≤ h k y + ε * k + (chg χ s - δs) * (l * Real.log 2)) ≤ ENNReal.ofReal (msh k / 4) := by
  have hk0 := Nat.cast_nonneg (α := ℝ) k
  have hr := msh_pos k
  have hr1 := msh_le_one k
  have ht : 0 < t := ha.trans_le hat
  have hb : 0 < b := ht.trans_le htb
  have hl0 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hl1 : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
  have hl2 : 1 / 2 ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hεk : 0 ≤ ε * k := by positivity
  rw [mem_closedBall_zero_iff] at hy
  have hF : ∀ z : Space d, ‖z - y‖ ≤ msh k → z ∈ Metric.closedBall (0 : Space d) (ρ + 1) := fun z hz => by
    rw [mem_closedBall_zero_iff, show z = (z - y) + y by abel]; linarith [norm_add_le (z - y) y]
  have hF' : ∀ z : Space d, ‖z - y‖ ≤ msh k → ‖y - z‖ ≤ (k + 1) * msh k := fun z hz => by
    rw [norm_sub_rev]; exact hz.trans (le_mul_of_one_le_left hr.le (by linarith))
  have hyF : y ∈ Metric.closedBall (0 : Space d) (ρ + 1) := hF y (by simpa using hr.le)
  obtain ⟨P, L, hP, h0, h1, hL⟩ := crossing ha hat htb hΛ hR hA hε hκ hκ2 hE n1 n2 n6 (mem_closedBall_zero_iff.2 hy) hϑ
  have hκ16 : κ ≤ 1 / 16 := by have := mul_nonneg hκ.le hb.le; linarith
  refine (badLev_le hreg (levFn hϑ).1 hP h0 h1 (c := fun l => Real.exp (-(k * Real.log 2) * χ t + t * h k y + 3 / 4 * (a * ε * k) - 3 / 8 * ((4 + l : ℕ) * Real.log 2))) (fun _ => Real.exp_pos _) fun v hv hbad => ?_).trans (sum_le n5 hL)
  -- a point which violates (4.3)
  have hv' : ‖v - y‖ ≤ msh k := (mem_ball_iff_norm.1 hv).le
  push Not at hbad
  obtain ⟨i, s, hs, hsc, hi⟩ := hbad
  have hqs := (abs_le.1 (hq s hs hsc)).1
  have hil : (chg χ t - 2 * δs) * (i * Real.log 2) ≤ (chg χ s - δs) * (i * Real.log 2) := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  by_cases hi4 : i < 4
  · -- the first depths: only the oscillation
    exfalso
    have hi3 : (i : ℝ) ≤ 3 := by exact_mod_cast Nat.le_of_lt_succ hi4
    have h1 := (abs_le.1 ((hE k le_rfl).shift i (by linarith [log_nn k]) y hyF v (hF' v hv'))).2
    have h2 := num_first (I := i) (ℓ := Real.log 2) (hv := h (k + i) v) (hy := h k y) ha hat hΛ hδ1 hκ16 hεk (Nat.cast_nonneg i) hi3 hl0.le hl1 n4 (by linarith)
    rw [chg] at hil
    linarith
  · obtain ⟨l, rfl⟩ := Nat.exists_eq_add_of_le (not_lt.1 hi4)
    refine ⟨l, fun γ u w hγ hu hw => ?_⟩
    rw [add_assoc] at hw
    refine le_trans (ENNReal.ofReal_le_ofReal ?_) ((hE (k + (4 + l)) (Nat.le_add_right _ _)).exit v (hF v hv') γ u w hγ hu hw)
    have h1 := (abs_le.1 ((hE (k + (4 + l)) (Nat.le_add_right _ _)).osc v (hF v hv'))).2
    rw [B7.msh_rpow]
    rw [Nat.cast_add k] at h1 ⊢
    exact num_exit (q := chg χ t) ht hat htb (by rw [chg]; field_simp) hθ hκ.le hε.le hε1 hκ1 hκ2 hδ.le hδb hk0 (Nat.cast_nonneg _) hl2 n3 (hv := h (k + (4 + l)) v) (by linarith) (by linarith)

end ChargeContinuity.D2
