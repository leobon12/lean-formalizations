import ChargeContinuity.D1Num

/-!
# `StD1`, part 3: regular points for one realization (deterministic)

`Det`: what `StB2`, `StB5` and `StA2` give at one `ω`, for all accuracies `1/m` and all levels `k ≥ N + Ψ(m)`; `h k x` is the average of the field at the level `k`.
With `κ = a log 2/4`: near a regular point the links of the level `j` cost `≤ R e^{tH - 3κδj}` (`cost_reg`, `cost_near`).
* `reg_near`: a regular `x` is joined in `B(x,5·2^{-k})` to every representative near every `z` with `|z-x| ≤ 2·2^{-k}`.
* `join`, `reach`, `route`: the three clauses of Lemma 4.1(b).
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory TopologicalSpace Set Filter Topology
open PositiveQMetric StrongConfluence
open NonposCharge (intDist)
open ChargeContinuity.Skel
open scoped ENNReal

namespace ChargeContinuity.D1

variable {d : ℕ}

/-- the data at one realization -/
structure Det (E : ExtMetric (Space d)) (Rep : ℕ → Set (Space d)) (h : ℕ → Space d → ℝ) (A Λ' R θ χ t Ca N ρ : ℝ) (Ψ : ℝ → ℝ) : Prop where
  lk : ∀ m k : ℕ, 1 ≤ m → N + Ψ m ≤ k → ∀ z ∈ Metric.closedBall (0 : Space d) (ρ + 2), Lk E Rep A Λ' (R * Real.exp (1 / (m : ℝ) * k) * (msh k ^ χ * Real.exp (t * h k z))) k z
  dp : ∀ m k : ℕ, 1 ≤ m → N + Ψ m ≤ k → ∀ x ∈ Metric.closedBall (0 : Space d) (ρ + 2), ∀ z : Space d, ‖x - z‖ ≤ 2 * msh k → |h (k + sh k) z - h k x| ≤ 1 / (m : ℝ) * k
  ex : ∀ m k : ℕ, 1 ≤ m → N + Ψ m ≤ k → ∀ x ∈ Metric.closedBall (0 : Space d) (ρ + 2), ∀ (γ : ℝ → Space d) (u v : ℝ), IsPath E γ u v → γ u = x → msh k ≤ ‖γ v - x‖ →
    ENNReal.ofReal (θ * Real.exp (-(1 / (m : ℝ) * k)) * (msh k ^ χ * Real.exp (t * h k x))) ≤ E.len γ u v
  av : ∀ k : ℕ, N ≤ k → ∀ x ∈ Metric.closedBall (0 : Space d) (ρ + 2), |h k x| ≤ Ca * k

variable {E : ExtMetric (Space d)} {Rep : ℕ → Set (Space d)} {h : ℕ → Space d → ℝ} {A Λ' R θ χ t Ca N ρ a b κ δ H k₀ : ℝ} {Ψ : ℝ → ℝ} {x y v w z : Space d} {m k : ℕ} {U : Set (Space d)}

/-- the numbers of the accuracy: `κ = a log 2/4`, `(1+2b)/m ≤ κδ` -/
structure Acc (a b t κ δ : ℝ) (m : ℕ) : Prop where
  ha : 0 < a
  hat : a ≤ t
  htb : t ≤ b
  hκ : κ = a * Real.log 2 / 4
  hδ : 0 < δ
  hm : 1 ≤ m
  acc : (1 + 2 * b) * (1 / (m : ℝ)) ≤ κ * δ

theorem Acc.t_pos (q : Acc a b t κ δ m) : 0 < t := q.ha.trans_le q.hat
theorem Acc.κ_pos (q : Acc a b t κ δ m) : 0 < κ := by have := q.ha; have := Real.log_pos one_lt_two; rw [q.hκ]; positivity
theorem Acc.rate (q : Acc a b t κ δ m) : 4 * κ * δ ≤ t * δ * Real.log 2 := by
  have h1 := Real.log_pos one_lt_two
  have h2 := mul_le_mul_of_nonneg_right q.hat (mul_nonneg q.hδ.le h1.le)
  rw [q.hκ]; linarith

/-- the cost of a link at a regular point -/
theorem cost_reg (q : Acc a b t κ δ m) (hR : 0 ≤ R) {j : ℕ} (hr : h j x ≤ (χ / t - δ) * (j * Real.log 2) + H) :
    R * Real.exp (1 / (m : ℝ) * j) * (msh j ^ χ * Real.exp (t * h j x)) ≤ R * Real.exp (t * H) * Real.exp (-(3 * κ * δ * j)) := by
  have h1 := unit_reg (χ := χ) q.t_pos hr
  have h2 : 1 / (m : ℝ) ≤ κ * δ := by
    have := mul_nonneg (q.t_pos.le.trans q.htb) (show (0 : ℝ) ≤ 1 / (m : ℝ) by positivity)
    linarith [q.acc]
  have hj : (0 : ℝ) ≤ j := j.cast_nonneg
  calc _ ≤ R * Real.exp (1 / (m : ℝ) * j) * (Real.exp (t * H) * Real.exp (-(t * δ * Real.log 2 * j))) := by gcongr
    _ = R * Real.exp (t * H) * Real.exp (1 / (m : ℝ) * j + -(t * δ * Real.log 2 * j)) := by rw [Real.exp_add]; ring
    _ ≤ _ := by
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by positivity)
      have h3 := mul_le_mul_of_nonneg_right h2 hj
      have h4 := mul_le_mul_of_nonneg_right q.rate hj
      linarith

/-- the cost of a link at a point near a regular point, at a depth `j ≥ k` -/
theorem cost_near (q : Acc a b t κ δ m) (hR : 0 ≤ R) {j : ℕ} (hkj : k ≤ j) (hr : h j x ≤ (χ / t - δ) * (j * Real.log 2) + H) (hz : h j z ≤ h j x + 2 * (1 / (m : ℝ) * k)) :
    R * Real.exp (1 / (m : ℝ) * j) * (msh j ^ χ * Real.exp (t * h j z)) ≤ R * Real.exp (t * H) * Real.exp (-(3 * κ * δ * j)) := by
  have h1 := unit_reg (χ := χ) (H := H + 2 * (1 / (m : ℝ) * k)) (h := h j z) (δ := δ) (j := j) q.t_pos (by linarith)
  have hj : (k : ℝ) ≤ j := by exact_mod_cast hkj
  have hk : (0 : ℝ) ≤ k := k.cast_nonneg
  have hm0 : (0 : ℝ) ≤ 1 / (m : ℝ) := by positivity
  calc _ ≤ R * Real.exp (1 / (m : ℝ) * j) * (Real.exp (t * (H + 2 * (1 / (m : ℝ) * k))) * Real.exp (-(t * δ * Real.log 2 * j))) := by gcongr
    _ = R * Real.exp (t * H) * Real.exp (1 / (m : ℝ) * j + t * (2 * (1 / (m : ℝ) * k)) + -(t * δ * Real.log 2 * j)) := by rw [Real.exp_add, Real.exp_add, mul_add t H, Real.exp_add]; ring
    _ ≤ _ := by
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by positivity)
      have h3 : t * (2 * (1 / (m : ℝ) * k)) ≤ b * (2 * (1 / (m : ℝ) * j)) := by
        have h7 := q.htb; have h8 := q.t_pos.le; have h9 := h8.trans h7; gcongr
      have h4 := mul_le_mul_of_nonneg_right q.rate (hk.trans hj)
      have h5 := mul_le_mul_of_nonneg_right q.acc (hk.trans hj)
      linarith

/-- from a representative near a regular point to this point -/
theorem reg_tail (hE : Tkt.Reg E) (D : Det E Rep h A Λ' R θ χ t Ca N ρ Ψ) (q : Acc a b t κ δ m) (hR : 0 ≤ R) (hx : x ∈ Metric.closedBall (0 : Space d) ρ)
    (hr : ∀ j : ℕ, k₀ ≤ j → h j x ≤ (χ / t - δ) * (j * Real.log 2) + H) {i : ℕ} (hi : N + Ψ m ≤ i) (hi0 : k₀ ≤ i) (hU : ∀ j, i ≤ j → nr Λ' j x ⊆ U) (hxU : x ∈ U) (hv : v ∈ Rep i) (hv' : v ∈ nr A i x) :
    intDist E U v x ≤ ENNReal.ofReal (R * Real.exp (t * H) * (1 + 1 / (3 * κ * δ)) * Real.exp (-(3 * κ * δ * i))) := by
  have hκ := q.κ_pos
  have hδ := q.hδ
  have hx' : x ∈ Metric.closedBall (0 : Space d) (ρ + 2) := Metric.closedBall_subset_closedBall (by linarith) hx
  have hc : ∀ {j : ℕ}, i ≤ j → (i : ℝ) ≤ j := fun h => by exact_mod_cast h
  exact tail_le hE (fun j hj => D.lk m j q.hm (hi.trans (hc hj)) x hx') hU hxU (by positivity) (by positivity) (fun j hj => cost_reg q hR (hr j (hi0.trans (hc hj)))) hv hv'

/-- what is asked of the level `k` in the clauses `join`, `reach` -/
structure Lev (A Λ' N k₀ δ κ : ℝ) (Ψ : ℝ → ℝ) (m k : ℕ) : Prop where
  lvl : N + Ψ m ≤ k
  dep : k₀ ≤ k
  rA : 16 * A ≤ k + 2
  rΛ : 16 * Λ' ≤ k + 2
  abs : 2 * (1 + 1 / (3 * κ * δ)) + (16 * (k + 2) ^ 3 + 1) ≤ Real.exp (κ * δ * k)

theorem nr_subset (hΛ : 0 ≤ Λ') (hk2 : 2 ≤ k) (hk : 16 * Λ' ≤ k + 2) {j : ℕ} (hj : k + sh k ≤ j) (z : Space d) : nr Λ' j z ⊆ Metric.closedBall z (msh k) :=
  Metric.closedBall_subset_closedBall ((rd_anti hΛ (by omega) hj).trans (rd_shift hΛ hk))

/-- the chain from `x` to a point `z` at distance `≤ 2·2^{-k}` -/
theorem reg_chain (D : Det E Rep h A Λ' R θ χ t Ca N ρ Ψ) (q : Acc a b t κ δ m) (hR : 0 ≤ R) (hA : 1 ≤ A) (hΛ : 0 ≤ Λ') (hx : x ∈ Metric.closedBall (0 : Space d) ρ)
    (hr : ∀ j : ℕ, k₀ ≤ j → h j x ≤ (χ / t - δ) * (j * Real.log 2) + H) (l : Lev A Λ' N k₀ δ κ Ψ m k) (hk2 : 2 ≤ k) (hz : ‖x - z‖ ≤ 2 * msh k)
    (hv : v ∈ Rep (k + sh k)) (hv' : v ∈ nr A (k + sh k) x) (hw : w ∈ Rep (k + sh k)) (hw' : w ∈ nr A (k + sh k) z) :
    intDist E (Metric.ball x (5 * msh k)) v w ≤ ENNReal.ofReal ((16 * (k + 2) ^ 3 + 1) * (R * Real.exp (t * H) * Real.exp (-(3 * κ * δ * (k + sh k : ℕ))))) := by
  set n : ℕ := 2 * 2 ^ sh k with hn
  have hn0 : (0 : ℝ) < n := by positivity
  have hn1 : (n : ℝ) = 2 * 2 ^ sh k := by rw [hn]; push_cast; ring
  let p : ℕ → Space d := fun i => x + ((i : ℝ) / n) • (z - x)
  have hmk := msh_pos k
  have hkk : (k : ℝ) ≤ (k + sh k : ℕ) := by exact_mod_cast Nat.le_add_right _ _
  have hx' : x ∈ Metric.closedBall (0 : Space d) (ρ + 2) := Metric.closedBall_subset_closedBall (by linarith) hx
  have hp : ∀ i ≤ n, ‖x - p i‖ ≤ 2 * msh k := fun i hi => by
    have h1 : (i : ℝ) / n ≤ 1 := by rw [div_le_one hn0]; exact_mod_cast hi
    simp only [p]
    rw [sub_add_cancel_left, norm_neg, norm_smul, Real.norm_of_nonneg (by positivity), norm_sub_rev z x]
    exact (mul_le_of_le_one_left (norm_nonneg _) h1).trans hz
  have hpm : ∀ i ≤ n, p i ∈ Metric.closedBall (0 : Space d) (ρ + 2) := fun i hi => by
    rw [mem_closedBall_zero_iff] at hx ⊢
    have h1 := norm_le_norm_add_norm_sub x (p i)
    have h2 := hp i hi
    have h3 := msh_le_one k
    linarith
  have key := chain_le (E := E) (Rep := Rep) (A := A) (Λ := Λ') (U := Metric.ball x (5 * msh k)) (z := p) (n := n) (k := k + sh k) (c := R * Real.exp (t * H) * Real.exp (-(3 * κ * δ * (k + sh k : ℕ)))) (by linarith) (by positivity)
    (fun i hi => ?_) (fun i hi => ?_) (fun i hi => ?_) hv (by simpa [p] using hv') hw (by simpa [p, div_self hn0.ne'] using hw')
  · refine key.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right ?_ (by positivity)))
    have := pow_sh_le k
    rw [hn1]; linarith
  · have h1 := D.lk m (k + sh k) q.hm (l.lvl.trans hkk) (p i) (hpm i hi)
    have h2 := abs_le.1 (D.dp m k q.hm l.lvl x hx' (p i) (hp i hi))
    have h3 := abs_le.1 (D.dp m k q.hm l.lvl x hx' x (by rw [sub_self, norm_zero]; positivity))
    have h4 := cost_near (z := p i) q hR (Nat.le_add_right k (sh k)) (hr _ (l.dep.trans hkk)) (by linarith [h2.2, h3.1])
    exact ⟨h1.rep, fun y hy v hv w hw e1 e2 => (h1.join y hy v hv w hw e1 e2).trans (ENNReal.ofReal_le_ofReal h4), fun v hv w hw e1 e2 => (h1.link v hv w hw e1 e2).trans (ENNReal.ofReal_le_ofReal h4)⟩
  · refine (nr_subset hΛ hk2 l.rΛ le_rfl _).trans (Metric.closedBall_subset_ball' ?_)
    rw [dist_comm, dist_eq_norm]; linarith [hp i hi]
  · have h1 : p (i + 1) - p i = (1 / (n : ℝ)) • (z - x) := by
      simp only [p]; rw [add_sub_add_left_eq_sub, ← sub_smul]; congr 1; push_cast; ring
    rw [h1, norm_smul, Real.norm_of_nonneg (by positivity), norm_sub_rev]
    calc 1 / (n : ℝ) * ‖x - z‖ ≤ 1 / (n : ℝ) * (2 * msh k) := by gcongr
      _ = msh (k + sh k) := by
        have h2 := msh_mul_pow (sh k)
        rw [msh_add, hn1, div_mul_eq_mul_div, div_eq_iff (by positivity)]
        calc 1 * (2 * msh k) = 2 * msh k * (msh (sh k) * 2 ^ sh k) := by rw [h2]; ring
          _ = _ := by ring
      _ ≤ rd A (k + sh k) := by
        have h3 := msh_pos (k + sh k)
        have h4 : (1 : ℝ) ≤ (((k + sh k : ℕ) : ℝ) + 1) ^ 2 := one_le_pow₀ (by linarith [Nat.cast_nonneg (α := ℝ) (k + sh k)])
        exact le_mul_of_one_le_left h3.le (one_le_mul_of_one_le_of_one_le hA h4)

/-- the final numbers of `join`, `reach`: `B` is the number of units -/
theorem final_num (q : Acc a b t κ δ m) (hR : 0 ≤ R) {B : ℝ} (hB : B ≤ Real.exp (κ * δ * k)) : B * (R * Real.exp (t * H) * Real.exp (-(3 * κ * δ * (k + sh k : ℕ)))) ≤ R * Real.exp (t * H - 2 * κ * δ * k) := by
  have hκ := q.κ_pos
  have hδ := q.hδ
  have hkk : (k : ℝ) ≤ (k + sh k : ℕ) := by exact_mod_cast Nat.le_add_right _ _
  calc _ ≤ Real.exp (κ * δ * k) * (R * Real.exp (t * H) * Real.exp (-(3 * κ * δ * k))) := by gcongr
    _ = R * (Real.exp (κ * δ * k) * Real.exp (t * H) * Real.exp (-(3 * κ * δ * k))) := by ring
    _ = _ := by rw [← Real.exp_add, ← Real.exp_add]; congr 2; ring

/-- **(b), regular points at distance `≤ 2^{-k}`** -/
theorem join (hE : Tkt.Reg E) (D : Det E Rep h A Λ' R θ χ t Ca N ρ Ψ) (q : Acc a b t κ δ m) (hR : 0 ≤ R) (hA : 1 ≤ A) (hΛ : 0 ≤ Λ') (hx : x ∈ Metric.closedBall (0 : Space d) ρ) (hy : y ∈ Metric.closedBall (0 : Space d) ρ)
    (hrx : ∀ j : ℕ, k₀ ≤ j → h j x ≤ (χ / t - δ) * (j * Real.log 2) + H) (hry : ∀ j : ℕ, k₀ ≤ j → h j y ≤ (χ / t - δ) * (j * Real.log 2) + H)
    (l : Lev A Λ' N k₀ δ κ Ψ m k) (hk2 : 2 ≤ k) (hxy : ‖x - y‖ ≤ msh k) : intDist E (Metric.ball x (5 * msh k)) x y ≤ ENNReal.ofReal (R * Real.exp (t * H - 2 * κ * δ * k)) := by
  have hκ := q.κ_pos
  have hδ := q.hδ
  have hmk := msh_pos k
  have hkk : (k : ℝ) ≤ (k + sh k : ℕ) := by exact_mod_cast Nat.le_add_right _ _
  have hs : ∀ z ∈ Metric.closedBall (0 : Space d) ρ, z ∈ Metric.closedBall (0 : Space d) (ρ + 2) := fun z hz => Metric.closedBall_subset_closedBall (by linarith) hz
  obtain ⟨v, hv, hv'⟩ := (D.lk m (k + sh k) q.hm (l.lvl.trans hkk) x (hs x hx)).rep
  obtain ⟨w, hw, hw'⟩ := (D.lk m (k + sh k) q.hm (l.lvl.trans hkk) y (hs y hy)).rep
  have hU : ∀ z, ‖x - z‖ ≤ msh k → ∀ j, k + sh k ≤ j → nr Λ' j z ⊆ Metric.ball x (5 * msh k) := fun z hz j hj =>
    (nr_subset hΛ hk2 l.rΛ hj _).trans (Metric.closedBall_subset_ball' (by rw [dist_comm, dist_eq_norm]; linarith))
  have h1 := reg_tail hE D q hR hx hrx (l.lvl.trans hkk) (l.dep.trans hkk) (hU x (by simpa using hmk.le)) (Metric.mem_ball_self (by positivity)) hv hv'
  have h2 := reg_tail hE D q hR hy hry (l.lvl.trans hkk) (l.dep.trans hkk) (hU y hxy) (by rw [Metric.mem_ball, dist_comm, dist_eq_norm]; linarith) hw hw'
  have h3 := reg_chain D q hR hA hΛ hx hrx l hk2 (hxy.trans (by linarith)) hv hv' hw hw'
  rw [Tkt.intDist_comm] at h1
  refine ((Tkt.intDist_triangle x v y).trans (add_le_add h1 ((Tkt.intDist_triangle v w y).trans (add_le_add h3 h2)))).trans ?_
  rw [← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity)]
  refine ENNReal.ofReal_le_ofReal (le_trans (le_of_eq ?_) (final_num q hR l.abs))
  ring

/-- **(b), a regular point reaches distance `2^{-k}`**; `e` is any unit vector -/
theorem reach (hE : Tkt.Reg E) (D : Det E Rep h A Λ' R θ χ t Ca N ρ Ψ) (q : Acc a b t κ δ m) (hR : 0 ≤ R) (hA : 1 ≤ A) (hΛ : 0 ≤ Λ') (hx : x ∈ Metric.closedBall (0 : Space d) ρ)
    (hrx : ∀ j : ℕ, k₀ ≤ j → h j x ≤ (χ / t - δ) * (j * Real.log 2) + H) (l : Lev A Λ' N k₀ δ κ Ψ m k) (hk2 : 2 ≤ k) {e : Space d} (he : ‖e‖ = 1) :
    ∃ y, msh k ≤ ‖y - x‖ ∧ intDist E (Metric.ball x (5 * msh k)) x y ≤ ENNReal.ofReal (R * Real.exp (t * H - 2 * κ * δ * k)) := by
  have hκ := q.κ_pos
  have hδ := q.hδ
  have hmk := msh_pos k
  have hkk : (k : ℝ) ≤ (k + sh k : ℕ) := by exact_mod_cast Nat.le_add_right _ _
  have hz : ‖x - (x + (2 * msh k) • e)‖ = 2 * msh k := by rw [sub_add_cancel_left, norm_neg, norm_smul, he, mul_one, Real.norm_of_nonneg (by positivity)]
  have hzb : x + (2 * msh k) • e ∈ Metric.closedBall (0 : Space d) (ρ + 2) := by
    rw [mem_closedBall_zero_iff] at hx ⊢
    have h1 := norm_le_norm_add_norm_sub x (x + (2 * msh k) • e)
    have h3 := msh_le_one k
    linarith
  obtain ⟨v, hv, hv'⟩ := (D.lk m (k + sh k) q.hm (l.lvl.trans hkk) x (Metric.closedBall_subset_closedBall (by linarith) hx)).rep
  obtain ⟨w, hw, hw'⟩ := (D.lk m (k + sh k) q.hm (l.lvl.trans hkk) _ hzb).rep
  refine ⟨w, ?_, ?_⟩
  · have h1 : ‖w - (x + (2 * msh k) • e)‖ ≤ msh k := by
      have : dist w (x + (2 * msh k) • e) ≤ rd A (k + sh k) := hw'
      rw [dist_eq_norm] at this
      exact this.trans (rd_shift (by linarith) l.rA)
    have h2 := norm_sub_le_norm_sub_add_norm_sub x w (x + (2 * msh k) • e)
    rw [hz, norm_sub_rev x w] at h2
    linarith
  · have h1 := reg_tail (U := Metric.ball x (5 * msh k)) hE D q hR hx hrx (l.lvl.trans hkk) (l.dep.trans hkk)
      (fun j hj => (nr_subset hΛ hk2 l.rΛ hj _).trans (Metric.closedBall_subset_ball (by linarith))) (Metric.mem_ball_self (by positivity)) hv hv'
    have h3 := reg_chain D q hR hA hΛ hx hrx l hk2 hz.le hv hv' hw hw'
    rw [Tkt.intDist_comm] at h1
    refine ((Tkt.intDist_triangle x v w).trans (add_le_add h1 h3)).trans ?_
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    refine ENNReal.ofReal_le_ofReal (le_trans (le_of_eq ?_) (final_num (B := 1 + 1 / (3 * κ * δ) + (16 * (k + 2) ^ 3 + 1)) q hR (le_trans ?_ l.abs)))
    · ring
    · have : 0 ≤ 1 / (3 * κ * δ) := by positivity
      linarith

end ChargeContinuity.D1
