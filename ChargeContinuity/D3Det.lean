import ChargeContinuity.D1Det
import ChargeContinuity.SkelDDef
import ChargeContinuity.A7Main

/-!
# `StD3`, part 1: chains of good points in a cone (deterministic)

* `chain`: good points along a sequence of places, joined place by place.
* `shell`: the ball in which a link stays lies in the cone and in the shell.
* `piece`: from `y_j` to `y_{j+1}` along the axis of the cone.
* `finite`, `infinite`: the pieces add up; geometric sums.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory TopologicalSpace Set Filter Topology
open PositiveQMetric StrongConfluence
open NonposCharge (intDist)
open ChargeContinuity.Skel
open scoped ENNReal

namespace ChargeContinuity.D3

variable {d : ℕ} {M : ExtMetric (Space d)}

/-- **A chain.** At each place `i ≤ n` there is a point of `R i`; points of one place, and of consecutive places, are joined in `U` at cost `≤ c`. -/
theorem chain {U : Set (Space d)} {R : ℕ → Set (Space d)} {c : ℝ≥0∞} {n : ℕ} (hne : ∀ i ≤ n, (R i).Nonempty) (h0 : ∀ p ∈ R 0, ∀ q ∈ R 0, intDist M U p q ≤ c)
    (hs : ∀ i < n, ∀ p ∈ R i, ∀ q ∈ R (i + 1), intDist M U p q ≤ c) : ∀ p ∈ R 0, ∀ q ∈ R n, intDist M U p q ≤ (n + 1) * c := by
  induction n with
  | zero => intro p hp q hq; simpa using h0 p hp q hq
  | succ n ih =>
    intro p hp q hq
    obtain ⟨v, hv⟩ := hne n n.le_succ
    have h1 := ih (fun i hi => hne i (hi.trans n.le_succ)) (fun i hi => hs i (hi.trans n.lt_succ_self)) p hp v hv
    refine (Tkt.intDist_triangle p v q).trans ((add_le_add h1 (hs n n.lt_succ_self v hv q hq)).trans_eq ?_)
    push_cast; ring

/-- the part of the cone between the radii `2^{-i}/4` and `2·2^{-j}` -/
def Sh (x e : Space d) (κ : ℝ) (j i : ℕ) : Set (Space d) := Cone x e κ ∩ {z | msh i / 4 ≤ ‖z - x‖ ∧ ‖z - x‖ ≤ 2 * msh j}

theorem msh_anti {k m : ℕ} (h : k ≤ m) : msh m ≤ msh k := pow_le_pow_of_le_one (by norm_num) (by norm_num) h

theorem Sh_mono {x e : Space d} {κ : ℝ} {j j' i i' : ℕ} (hj : j ≤ j') (hi : i' ≤ i) : Sh x e κ j' i' ⊆ Sh x e κ j i := fun _ ⟨h1, h2, h3⟩ =>
  ⟨h1, by linarith [msh_anti hi], by linarith [msh_anti hj]⟩

theorem Sh_sub {x e : Space d} {κ : ℝ} {j i : ℕ} : Sh x e κ j i ⊆ Cone x e κ ∩ Metric.closedBall x (2 * msh j) := fun _ ⟨h1, _, h3⟩ => ⟨h1, by rwa [Metric.mem_closedBall, dist_eq_norm]⟩

/-- **The place of a link.** -/
theorem shell {x e p z : Space d} {κ s : ℝ} {j m : ℕ} (he : ‖e‖ = 1) (hκ0 : 0 < κ) (hκ : κ ≤ 1 / 2) (hm : msh m ≤ κ / 16) (hs : msh j / 2 ≤ s) (hs' : s ≤ msh j)
    (hp : ‖p - (x + s • e)‖ ≤ msh (j + m) / 4) (hz : z ∈ Metric.ball p (5 * msh (j + m))) : z ∈ Sh x e κ j j := by
  have hj := msh_pos j
  have hs0 : 0 ≤ s := by linarith
  have h1 : msh (j + m) ≤ msh j * (κ / 16) := by rw [D1.msh_add]; gcongr
  rw [Metric.mem_ball, dist_eq_norm] at hz
  have h2 : ‖z - x - s • e‖ ≤ ‖z - p‖ + ‖p - (x + s • e)‖ := by
    have : z - x - s • e = (z - p) + (p - (x + s • e)) := by abel
    rw [this]; exact norm_add_le _ _
  have hκj : 0 < κ * msh j := by positivity
  have h3 : ‖z - x - s • e‖ ≤ κ * s := by
    have : κ * (msh j / 2) ≤ κ * s := by gcongr
    linarith
  have h4 : ‖s • e‖ = s := by rw [norm_smul, he, mul_one, Real.norm_of_nonneg hs0]
  have h5 := norm_sub_norm_le (s • e) (z - x)
  have h6 := norm_sub_norm_le (z - x) (s • e)
  rw [norm_sub_rev (s • e) (z - x)] at h5
  have h7 : κ * s ≤ 1 / 2 * s := by gcongr
  exact ⟨⟨s, hs0, h3⟩, by linarith, by linarith⟩

/-- the hypotheses about good points near the axis: there are some (`pts`), and near ones are joined in small balls (`join`) -/
structure Axis (M : ExtMetric (Space d)) (x e : Space d) (Good : Space d → Prop) (m J : ℕ) (c : ℕ → ℝ≥0∞) : Prop where
  pts : ∀ j : ℕ, J ≤ j → ∀ s : ℝ, msh j / 2 ≤ s → s ≤ msh j → ∃ v, ‖v - (x + s • e)‖ ≤ msh (j + m) / 4 ∧ Good v
  join : ∀ j : ℕ, J ≤ j → ∀ p q, ‖p - x‖ ≤ 2 → ‖q - x‖ ≤ 2 → Good p → Good q → ‖p - q‖ ≤ msh (j + m) → intDist M (Metric.ball p (5 * msh (j + m))) p q ≤ c j

/-- **One piece** -/
theorem piece {x e p q : Space d} {κ : ℝ} {Good : Space d → Prop} {m J j : ℕ} {c : ℕ → ℝ≥0∞} (h : Axis M x e Good m J c) (he : ‖e‖ = 1) (hκ0 : 0 < κ) (hκ : κ ≤ 1 / 2) (hm : msh m ≤ κ / 16) (hj : J ≤ j)
    (hp : ‖p - (x + msh j • e)‖ ≤ msh (j + m) / 4) (hp' : Good p) (hq : ‖q - (x + msh (j + 1) • e)‖ ≤ msh (j + m) / 4) (hq' : Good q) :
    intDist M (Sh x e κ j j) p q ≤ (2 ^ m + 1 : ℝ≥0∞) * c j := by
  have h0 := msh_pos j
  have h1 := msh_pos (j + m)
  have h1m : msh (j + m) = msh j * msh m := D1.msh_add j m
  have hmm := D1.msh_mul_pow m
  set s : ℕ → ℝ := fun i => msh j - i * (msh (j + m) / 2) with hs
  have hrange : ∀ i ≤ 2 ^ m, msh j / 2 ≤ s i ∧ s i ≤ msh j := fun i hi => by
    have h2 : (i : ℝ) ≤ 2 ^ m := by exact_mod_cast hi
    have h3 : (i : ℝ) * msh (j + m) ≤ msh j := by
      calc (i : ℝ) * msh (j + m) ≤ 2 ^ m * msh (j + m) := by gcongr
        _ = msh j * (msh m * 2 ^ m) := by rw [h1m]; ring
        _ = msh j := by rw [hmm, mul_one]
    have h4 : 0 ≤ (i : ℝ) * msh (j + m) := by positivity
    constructor <;> simp only [hs] <;> linarith
  have hlink : ∀ a b : ℝ, msh j / 2 ≤ a → a ≤ msh j → msh j / 2 ≤ b → b ≤ msh j → |a - b| ≤ msh (j + m) / 2 → ∀ u v, ‖u - (x + a • e)‖ ≤ msh (j + m) / 4 → Good u → ‖v - (x + b • e)‖ ≤ msh (j + m) / 4 → Good v →
      intDist M (Sh x e κ j j) u v ≤ c j := fun a b ha ha' hb hb' hab u v hu hu' hv hv' => by
    have near : ∀ {r : ℝ} {w : Space d}, msh j / 2 ≤ r → r ≤ msh j → ‖w - (x + r • e)‖ ≤ msh (j + m) / 4 → ‖w - x‖ ≤ 2 := fun {r w} hr hr' hw => by
      have := (shell he hκ0 hκ hm hr hr' hw (Metric.mem_ball_self (by positivity))).2.2
      linarith [msh_le_one j]
    refine (Tkt.intDist_anti (fun z hz => shell he hκ0 hκ hm ha ha' hu hz) u v).trans (h.join j hj u v (near ha ha' hu) (near hb hb' hv) hu' hv' ?_)
    have e1 : u - v = (u - (x + a • e)) + ((a - b) • e - (v - (x + b • e))) := by rw [sub_smul]; abel
    have e2 : ‖(a - b) • e‖ ≤ msh (j + m) / 2 := by rw [norm_smul, he, mul_one]; exact hab
    rw [e1]
    linarith [norm_add_le (u - (x + a • e)) ((a - b) • e - (v - (x + b • e))), norm_sub_le ((a - b) • e) (v - (x + b • e))]
  have key := chain (M := M) (U := Sh x e κ j j) (R := fun i => {v | ‖v - (x + s i • e)‖ ≤ msh (j + m) / 4 ∧ Good v}) (c := c j) (n := 2 ^ m)
    (fun i hi => h.pts j hj (s i) (hrange i hi).1 (hrange i hi).2)
    (fun u hu v hv => hlink _ _ (hrange 0 (Nat.zero_le _)).1 (hrange 0 (Nat.zero_le _)).2 (hrange 0 (Nat.zero_le _)).1 (hrange 0 (Nat.zero_le _)).2 (by rw [sub_self, abs_zero]; positivity) u v hu.1 hu.2 hv.1 hv.2)
    (fun i hi u hu v hv => hlink _ _ (hrange i hi.le).1 (hrange i hi.le).2 (hrange (i + 1) hi).1 (hrange (i + 1) hi).2 (by
      have : s i - s (i + 1) = msh (j + m) / 2 := by simp only [hs]; push_cast; ring
      rw [this, abs_of_pos (by positivity)]) u v hu.1 hu.2 hv.1 hv.2)
    p ⟨by simpa [hs] using hp, hp'⟩ q ⟨by
      have : s (2 ^ m) = msh (j + 1) := by
        have h5 : ((2 ^ m : ℕ) : ℝ) * (msh (j + m) / 2) = msh j * (msh m * 2 ^ m) / 2 := by rw [h1m]; push_cast; ring
        simp only [hs]; rw [h5, hmm, D1.msh_succ]; ring
      rw [this]; exact hq, hq'⟩
  exact key.trans_eq (by push_cast; rfl)

/-- geometric sums: `∑_{l<n} A e^{-r(j+l)} ≤ A(1+1/r)e^{-rj}` -/
theorem geom {A r : ℝ} (hA : 0 ≤ A) (hr : 0 < r) (n j : ℕ) : ∑ l ∈ Finset.range n, ENNReal.ofReal (A * Real.exp (-(r * ((j + l : ℕ) : ℝ)))) ≤ ENNReal.ofReal (A * (1 + 1 / r) * Real.exp (-(r * j))) := by
  induction n generalizing j with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ']
    have h1 := ih (j + 1)
    have h2 : ∑ l ∈ Finset.range n, ENNReal.ofReal (A * Real.exp (-(r * ((j + (l + 1) : ℕ) : ℝ)))) = ∑ l ∈ Finset.range n, ENNReal.ofReal (A * Real.exp (-(r * ((j + 1 + l : ℕ) : ℝ)))) :=
      Finset.sum_congr rfl fun l _ => by rw [show j + (l + 1) = j + 1 + l by ring]
    rw [h2]
    refine (add_le_add h1 le_rfl).trans ?_
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have h3 : Real.exp (-(r * ((j + 1 : ℕ) : ℝ))) = Real.exp (-(r * j)) * Real.exp (-r) := by rw [← Real.exp_add]; congr 1; push_cast; ring
    have h4 : (1 + 1 / r) * Real.exp (-r) ≤ 1 / r := by
      rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos r)]
      calc 1 + 1 / r = 1 / r * (r + 1) := by field_simp
        _ ≤ _ := by gcongr; exact Real.add_one_le_exp r
    rw [h3, add_zero]
    calc _ = A * Real.exp (-(r * j)) * ((1 + 1 / r) * Real.exp (-r) + 1) := by ring
      _ ≤ A * Real.exp (-(r * j)) * (1 / r + 1) := by gcongr
      _ = _ := by ring

/-- finite chains `y_j, …, y_{j+n}` -/
theorem finite {x e : Space d} {κ : ℝ} {y : ℕ → Space d} {c : ℕ → ℝ≥0∞} {J : ℕ} (h : ∀ j, J ≤ j → intDist M (Sh x e κ j j) (y j) (y (j + 1)) ≤ c j) (h0 : ∀ j, J ≤ j → y j ∈ Sh x e κ j j) {j : ℕ} (hj : J ≤ j) (n : ℕ) :
    intDist M (Sh x e κ j (j + n)) (y j) (y (j + n)) ≤ ∑ l ∈ Finset.range n, c (j + l) := by
  induction n with
  | zero =>
    have hc : M.IsCurve (fun _ => y j) 0 0 := ⟨le_rfl, continuousOn_const⟩
    refine (Tkt.intDist_le_len' hc (fun _ _ => h0 j hj) le_rfl le_rfl le_rfl).trans ?_
    have : M.len (fun _ => y j) 0 0 = 0 := eVariationOn.subsingleton _ (by simp)
    rw [this]; exact bot_le
  | succ n ih =>
    rw [Finset.sum_range_succ]
    refine (Tkt.intDist_triangle _ (y (j + n)) _).trans (add_le_add ?_ ?_)
    · exact (Tkt.intDist_anti (Sh_mono le_rfl (Nat.le_succ _)) _ _).trans ih
    · exact (Tkt.intDist_anti (Sh_mono (Nat.le_add_right _ _) (Nat.le_succ _)) _ _).trans (h (j + n) (hj.trans (Nat.le_add_right _ _)))

/-- the whole chain, down to `x` -/
theorem infinite (hM : Tkt.Reg M) {x e : Space d} {κ : ℝ} {y : ℕ → Space d} {c : ℕ → ℝ≥0∞} {J : ℕ} (h : ∀ j, J ≤ j → intDist M (Sh x e κ j j) (y j) (y (j + 1)) ≤ c j) (h0 : ∀ j, J ≤ j → y j ∈ Sh x e κ j j) {j : ℕ} (hj : J ≤ j) :
    intDist M (Cone x e κ ∩ Metric.closedBall x (2 * msh j)) x (y j) ≤ ∑' l, c (j + l) := by
  rw [Tkt.intDist_comm]
  have hx : Tendsto (fun l => y (j + l)) atTop (𝓝 x) := by
    have h1 : Tendsto (fun l : ℕ => 2 * msh (j + l)) atTop (𝓝 0) := by
      have h2 : Tendsto msh atTop (𝓝 0) := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
      simpa using ((h2.comp (tendsto_add_atTop_nat j)).congr fun l => by rw [Function.comp, add_comm]).const_mul 2
    refine tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero (fun _ => norm_nonneg _) (fun l => (h0 (j + l) (hj.trans (Nat.le_add_right _ _))).2.2) h1)
  refine (A7.intDist_le_tsum hM (S := Cone x e κ ∩ Metric.closedBall x (2 * msh j)) ⟨vertex_mem_cone x e κ, Metric.mem_closedBall_self (by have := msh_pos j; positivity)⟩ hx).trans (ENNReal.tsum_le_tsum fun l => ?_)
  exact (Tkt.intDist_anti ((Sh_mono (Nat.le_add_right j l) le_rfl).trans (Sh_sub (i := j + l))) _ _).trans (h (j + l) (hj.trans (Nat.le_add_right _ _)))

/-- **Part (a) for one point and one cone**, `c j = A e^{-rj}` -/
theorem cone (hM : Tkt.Reg M) {x e : Space d} {κ A r : ℝ} {Good : Space d → Prop} {m J : ℕ} (hA : 0 ≤ A) (hr : 0 < r) (h : Axis M x e Good m J fun j => ENNReal.ofReal (A * Real.exp (-(r * j)))) (he : ‖e‖ = 1) (hκ0 : 0 < κ) (hκ : κ ≤ 1 / 2) (hm : msh m ≤ κ / 16) :
    ∃ y : ℕ → Space d, ∀ j : ℕ, J ≤ j → ‖y j - (x + msh j • e)‖ ≤ κ * msh j ∧ Good (y j) ∧
      intDist M (Cone x e κ ∩ Metric.closedBall x (2 * msh j)) x (y j) ≤ ENNReal.ofReal ((2 ^ m + 1) * A * (1 + 1 / r) * Real.exp (-(r * j))) ∧
      ∀ i : ℕ, j ≤ i → intDist M (Sh x e κ j i) (y j) (y i) ≤ ENNReal.ofReal ((2 ^ m + 1) * A * (1 + 1 / r) * Real.exp (-(r * j))) := by
  have hex : ∀ j : ℕ, ∃ v, J ≤ j → ‖v - (x + msh j • e)‖ ≤ msh (j + m) / 4 ∧ Good v := fun j => by
    by_cases hj : J ≤ j
    · obtain ⟨v, hv⟩ := h.pts j hj (msh j) (by linarith [msh_pos j]) le_rfl
      exact ⟨v, fun _ => hv⟩
    · exact ⟨x, fun h1 => absurd h1 hj⟩
  choose y hy using hex
  have hA' : 0 ≤ (2 ^ m + 1) * A := by positivity
  have h0 : ∀ j, J ≤ j → y j ∈ Sh x e κ j j := fun j hj => shell he hκ0 hκ hm (by linarith [msh_pos j]) le_rfl (hy j hj).1 (Metric.mem_ball_self (by have := msh_pos (j + m); positivity))
  have h1 : ∀ j, J ≤ j → intDist M (Sh x e κ j j) (y j) (y (j + 1)) ≤ ENNReal.ofReal ((2 ^ m + 1) * A * Real.exp (-(r * j))) := fun j hj => by
    have h2 := hy (j + 1) (hj.trans j.le_succ)
    refine (piece h he hκ0 hκ hm hj (hy j hj).1 (hy j hj).2 (h2.1.trans (by linarith [msh_anti (show j + m ≤ j + 1 + m by omega)])) h2.2).trans_eq ?_
    rw [mul_assoc, ENNReal.ofReal_mul (p := (2 ^ m + 1 : ℝ)) (by positivity)]
    congr 1
    rw [ENNReal.ofReal_add (by positivity) zero_le_one, ENNReal.ofReal_one, ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_ofNat]
  refine ⟨y, fun j hj => ⟨(hy j hj).1.trans ?_, (hy j hj).2, ?_, fun i hi => ?_⟩⟩
  · rw [D1.msh_add]
    have h2 := msh_pos j
    calc msh j * msh m / 4 ≤ msh j * (κ / 16) / 4 := by gcongr
      _ ≤ κ * msh j := by nlinarith [mul_pos h2 hκ0]
  · refine (infinite hM h1 h0 hj).trans (ENNReal.tsum_le_of_sum_range_le fun n => geom hA' hr n j)
  · obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hi
    exact (finite h1 h0 hj n).trans (geom hA' hr n j)

end ChargeContinuity.D3
