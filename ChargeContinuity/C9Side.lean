import ChargeContinuity.C9Path
import ChargeContinuity.B6Chain
import ChargeContinuity.B5Tail

/-!
# `StC9`, part 2: from the target centre to a point of the graph, deterministic

`side`: links at the centre `z` with costs `cz k` and at the point `x` with costs `cx k`, for all `k ≥ m`; a weight which is `≤ Bf k` on the ball of radius `M(k+1)²2^{-k}` about `z`, `M ≥ 4Λ + r`, `|x - z| ≤ r 2^{-m}`.
Then some point of `B̄(z,a')` has weighted distance `≤ Σ_k Bf k·cz k + Bf m·cz m + Bf m·Σ_k cx k` to `x`.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology PositiveQMetric StrongConfluence
open NonposCharge (intDist)
open ChargeContinuity.Skel
open scoped ENNReal

namespace ChargeContinuity.C9
variable {d : ℕ} {E : ℝ → ExtMetric (Space d)} {Rep : ℕ → Set (Space d)} {A Λ t : ℝ} {F : Set (Space d)} {x z : Space d} {w : Space d → ℝ}

/-- the radii: `(k+1)²2^{-k} ≤ 4 (m+1)²2^{-m}` for `k ≥ m` -/
theorem rad_le (m l : ℕ) : (((m + l : ℕ) : ℝ) + 1) ^ 2 * msh (m + l) ≤ 4 * (((m : ℝ) + 1) ^ 2 * msh m) := by
  have h1 := B5.sq_msh_le l
  have h2 : msh (m + l) = msh m * msh l := pow_add _ _ _
  have h3 : ((m + l : ℕ) : ℝ) + 1 ≤ (m + 1) * (l + 1) := by push_cast; nlinarith [Nat.cast_nonneg (α := ℝ) m, Nat.cast_nonneg (α := ℝ) l, mul_nonneg (Nat.cast_nonneg (α := ℝ) m) (Nat.cast_nonneg (α := ℝ) l)]
  have h4 := msh_pos m
  have h5 := msh_pos l
  calc (((m + l : ℕ) : ℝ) + 1) ^ 2 * msh (m + l) ≤ ((m + 1) * (l + 1)) ^ 2 * (msh m * msh l) := by rw [h2]; gcongr
    _ = (((l : ℝ) + 1) ^ 2 * msh l) * (((m : ℝ) + 1) ^ 2 * msh m) := by ring
    _ ≤ _ := by gcongr

theorem side (hE : Tkt.Reg (E t)) (hΛ : 0 < Λ) {M r a' : ℝ} (hr : 0 ≤ r) (hrA : r ≤ A) (hM : 4 * Λ + r ≤ M) {m : ℕ} (hx : ‖x - z‖ ≤ r * msh m) {Bf cz cx : ℕ → ℝ} (hBf : ∀ k, 0 < Bf k)
    (hw : ∀ k, m ≤ k → ∀ p ∈ Metric.closedBall z (M * (((k : ℝ) + 1) ^ 2 * msh k)), w p ≤ Bf k) (hF : ∀ k, m ≤ k → Metric.closedBall z (M * (((k : ℝ) + 1) ^ 2 * msh k)) ⊆ F)
    (hLz : ∀ k, m ≤ k → Linked E {t} Rep A Λ (fun _ => cz k) k z) (hLx : ∀ k, m ≤ k → Linked E {t} Rep A Λ (fun _ => cx k) k x) (ha : 0 < a') :
    ∃ v ∈ Metric.closedBall z a', wdist (E t) w F v x ≤
      ∑' l, ENNReal.ofReal (Bf (m + l)) * ENNReal.ofReal (cz (m + l)) + ENNReal.ofReal (Bf m) * ENNReal.ofReal (cz m) + ENNReal.ofReal (Bf m) * ∑' l, ENNReal.ofReal (cx (m + l)) := by
  choose q hq hq' using fun l : ℕ => (hLz (m + l) (Nat.le_add_right _ _)).rep
  choose q₂ hq₂ hq₂' using fun l : ℕ => (hLx (m + l) (Nat.le_add_right _ _)).rep
  have hs0 : ∀ k : ℕ, 0 ≤ ((k : ℝ) + 1) ^ 2 * msh k := fun k => mul_nonneg (sq_nonneg _) (msh_pos k).le
  have hsm : msh m ≤ ((m : ℝ) + 1) ^ 2 * msh m := le_mul_of_one_le_left (msh_pos m).le (by nlinarith [Nat.cast_nonneg (α := ℝ) m])
  have hnr : ∀ k, nr Λ k z ⊆ Metric.closedBall z (M * (((k : ℝ) + 1) ^ 2 * msh k)) := fun k => Metric.closedBall_subset_closedBall (by
    rw [mul_assoc]; exact mul_le_mul_of_nonneg_right (by linarith) (hs0 k))
  -- one link in a ball about `z`
  have one : ∀ k, m ≤ k → ∀ {S : Set (Space d)} {v v' : Space d} {c : ℝ}, S ⊆ Metric.closedBall z (M * (((k : ℝ) + 1) ^ 2 * msh k)) → intDist (E t) S v v' ≤ ENNReal.ofReal c →
      wdist (E t) w F v v' ≤ ENNReal.ofReal (Bf k) * ENNReal.ofReal c := fun k hk S v v' c hS h =>
    (wdist_anti (hS.trans (hF k hk))).trans ((wdist_le_mul (hBf k) fun p hp => hw k hk p (hS hp)).trans (mul_le_mul' le_rfl h))
  -- the chain of `z`
  have h1 : ∀ n, wdist (E t) w F (q 0) (q n) ≤ ∑' l, ENNReal.ofReal (Bf (m + l)) * ENNReal.ofReal (cz (m + l)) := fun n => by
    have h0 : q 0 ∈ F := hF m le_rfl (by
      have h2 := hq' 0
      rw [nr, Metric.mem_closedBall] at h2
      have h3 := (hLz m le_rfl).link (q 0) (hq 0) (q 1) (hq 1) (hq' 0) (hq' 1) t rfl
      exact hnr m (Tkt.mem_of_intDist_lt_top (h3.trans_lt ENNReal.ofReal_lt_top)).1)
    refine (wdist_chain hE h0 n).trans (le_trans (Finset.sum_le_sum fun l _ => ?_) (ENNReal.sum_le_tsum _))
    exact one (m + l) (Nat.le_add_right _ _) (hnr _) ((hLz (m + l) (Nat.le_add_right _ _)).link _ (hq l) _ (hq (l + 1)) (hq' l) (hq' (l + 1)) t rfl)
  -- across
  have h2 : wdist (E t) w F (q 0) (q₂ 0) ≤ ENNReal.ofReal (Bf m) * ENNReal.ofReal (cz m) := by
    refine one m le_rfl (hnr m) ((hLz m le_rfl).join x ?_ (q 0) (hq 0) (q₂ 0) (hq₂ 0) (hq' 0) (hq₂' 0) t rfl)
    rw [nr, Metric.mem_closedBall, dist_eq_norm, mul_assoc]
    exact hx.trans ((mul_le_mul_of_nonneg_left hsm hr).trans (mul_le_mul_of_nonneg_right hrA (hs0 m)))
  -- the chain of `x`
  have h3 : wdist (E t) w F (q₂ 0) x ≤ ENNReal.ofReal (Bf m) * ∑' l, ENNReal.ofReal (cx (m + l)) := by
    set S := Metric.closedBall z (M * (((m : ℝ) + 1) ^ 2 * msh m)) with hS
    have hSx : ∀ l, nr Λ (m + l) x ⊆ S := fun l p hp => by
      rw [nr, Metric.mem_closedBall, dist_eq_norm, mul_assoc] at hp
      rw [hS, Metric.mem_closedBall, dist_eq_norm]
      calc ‖p - z‖ ≤ ‖p - x‖ + ‖x - z‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
        _ ≤ Λ * (4 * (((m : ℝ) + 1) ^ 2 * msh m)) + r * (((m : ℝ) + 1) ^ 2 * msh m) :=
            add_le_add (hp.trans (mul_le_mul_of_nonneg_left (rad_le m l) hΛ.le)) (hx.trans (mul_le_mul_of_nonneg_left hsm hr))
        _ = (4 * Λ + r) * (((m : ℝ) + 1) ^ 2 * msh m) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right hM (hs0 m)
    have hxS : x ∈ S := hSx 0 (Metric.mem_closedBall_self (by have := msh_pos (m + 0); positivity))
    have hlim : Tendsto q₂ atTop (𝓝 x) := by
      rw [tendsto_iff_dist_tendsto_zero]
      refine squeeze_zero (fun _ => dist_nonneg) (fun l => hq₂' l) ?_
      refine ((B6.tendsto_rad A).comp (tendsto_add_atTop_nat m)).congr fun j => ?_
      rw [Function.comp, add_comm j]
    refine (wdist_anti (hF m le_rfl)).trans ((wdist_le_mul (hBf m) (hw m le_rfl)).trans (mul_le_mul' le_rfl ?_))
    refine (A7.intDist_le_tsum hE hxS hlim).trans (ENNReal.tsum_le_tsum fun l => ?_)
    exact (Tkt.intDist_anti (hSx l) _ _).trans ((hLx (m + l) (Nat.le_add_right _ _)).link _ (hq₂ l) _ (hq₂ (l + 1)) (hq₂' l) (hq₂' (l + 1)) t rfl)
  -- a deep level
  obtain ⟨n, hn⟩ := ((B6.eventually_nr (d := d) (Λ := A) ha).and (eventually_ge_atTop m)).exists
  obtain ⟨l, rfl⟩ := Nat.exists_eq_add_of_le hn.2
  refine ⟨q l, Metric.ball_subset_closedBall (hn.1 z (hq' l)), ?_⟩
  refine (wdist_tri hE (y := q 0)).trans ((add_le_add ((wdist_symm hE).le.trans (h1 l)) ((wdist_tri hE (y := q₂ 0)).trans (add_le_add h2 h3))).trans (le_of_eq ?_))
  rw [add_assoc]

end ChargeContinuity.C9
