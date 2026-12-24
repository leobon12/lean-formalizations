import ChargeContinuity.P6Loc

/-!
# `StP6`, part 3: the weight near a guarded path

* `exists_wbound`: one number `W` with `log w ≤ W(1+T)` and `|log w(x) - log w(y)| ≤ W e^T |x-y|` at clearance `≥ e^{-T}`.
* `wdist_le_intDist`: `(w·E)(x,y;U) ≤ c E(x,y;S)` if `w ≤ c` on `S ⊆ U`.
* `near_of_join`: two regular points of clearance `≥ e^{-T₀}` at distance `≤ 4A^{-m}` are joined for `w·E` at cost `≤ ½e^{-κm}`.
* `tube_ok`: the hypotheses of `StP2` about the tube of radius `e^{-s}` about a path of clearance `≥ e^{-T₀}`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory PositiveQMetric StrongConfluence
open NonposCharge (intDist)
open ChargeContinuity.Skel
open scoped ENNReal NNReal

namespace ChargeContinuity.P6

variable {d : ℕ} {E : ExtMetric (Space d)} {U S : Set (Space d)} {w : Space d → ℝ} {p : ℝ} {Pl : Set (Space d)} {x y : Space d}

theorem exists_wbound (hU : IsOpen U) (hbd : Bornology.IsBounded U) (hw : IsBdyWeight U w p Pl) (hp : 0 < p) : ∃ W : ℝ, 1 ≤ W ∧ ∀ T : ℝ, 0 ≤ T → ∀ x : Space d, Real.exp (-T) ≤ A6.clr U x →
    1 ≤ w x ∧ Real.log (w x) ≤ W * (1 + T) ∧ ∀ y, ‖x - y‖ ≤ A6.clr U x / 2 → |Real.log (w x) - Real.log (w y)| ≤ W * Real.exp T * ‖x - y‖ := by
  obtain ⟨C, hC, h1⟩ := A6.weight_le hU hbd hw hp
  obtain ⟨C', hC', h2⟩ := A6.log_weight_lip hU hbd hw hp
  refine ⟨C + p + C', by linarith, fun T hT x hx => ?_⟩
  have h0 : 0 < A6.clr U x := (Real.exp_pos _).trans_le hx
  have hxU := A6.mem_of_clr_pos h0
  have h3 := hw.one_le x hxU
  refine ⟨h3, ?_, fun y hy => (h2 x hxU y hy).trans ?_⟩
  · have h4 : Real.log (w x) ≤ Real.log C + p * T := by
      refine (Real.log_le_log (by linarith) (h1 x hxU)).trans ?_
      rw [Real.log_mul (by linarith) (Real.rpow_pos_of_pos h0 _).ne', Real.log_rpow h0]
      have h5 : -T ≤ Real.log (A6.clr U x) := (Real.le_log_iff_exp_le h0).2 hx
      nlinarith
    have h6 := Real.log_le_sub_one_of_pos (show 0 < C by linarith)
    nlinarith [mul_nonneg (show 0 ≤ C + C' by linarith) hT]
  · have h7 : (A6.clr U x)⁻¹ ≤ Real.exp T := by rw [← neg_neg T, Real.exp_neg (-T)]; exact inv_anti₀ (Real.exp_pos _) hx
    rw [div_eq_mul_inv]
    calc C' * ‖x - y‖ * (A6.clr U x)⁻¹ ≤ C' * ‖x - y‖ * Real.exp T := by gcongr
      _ = C' * Real.exp T * ‖x - y‖ := by ring
      _ ≤ _ := by gcongr; linarith

theorem wdist_le_intDist (hSU : S ⊆ U) {c : ℝ} (hc : 0 < c) (hw : ∀ z ∈ S, w z ≤ c) (x y : Space d) : wdist E w U x y ≤ ENNReal.ofReal c * intDist E S x y := by
  refine (A6.wdist_anti hSU x y).trans (ENNReal.le_mul_of_forall_lt (Or.inl (ENNReal.ofReal_pos.2 hc).ne') (Or.inl ENNReal.ofReal_ne_top) fun a ha b hb => ?_)
  obtain ⟨P, L, hP, rfl, rfl, hL⟩ := Tkt.exists_arc_lt hb
  have h1 := A7.isPath_of_arc hP
  refine (A6.wdist_le h1 hP.mapsTo).trans ((A6.wlen_le h1 fun t ht => hw _ (hP.mapsTo ht)).trans ?_)
  rw [hP.len]
  exact mul_le_mul' ha.le hL.le

theorem clr_ge {T s : ℝ} (hx : Real.exp (-T) ≤ A6.clr U x) (hs : T + 1 ≤ s) (hxy : ‖y - x‖ ≤ Real.exp (-s)) : Real.exp (-(T + 1)) ≤ A6.clr U y := by
  have h1 := A6.clr_le_add U x y
  rw [norm_sub_rev] at h1
  have h2 : Real.exp (-s) ≤ Real.exp (-(T + 1)) := Real.exp_le_exp.2 (by linarith)
  have h3 : 2 * Real.exp (-(T + 1)) ≤ Real.exp (-T) := by
    rw [show -T = 1 + -(T + 1) by ring, Real.exp_add]
    exact mul_le_mul_of_nonneg_right (by linarith [Real.add_one_le_exp (1 : ℝ)]) (Real.exp_pos _).le
  linarith

theorem two_pow_le (m : ℕ) : ((2 : ℝ)⁻¹) ^ m ≤ Real.exp (-(m / 2)) := by
  have h : (2 : ℝ)⁻¹ ≤ Real.exp (-(1 / 2)) := by
    rw [Real.exp_neg]
    refine inv_anti₀ (Real.exp_pos _) ?_
    have h1 : Real.exp (1 / 2) * Real.exp (1 / 2) = Real.exp 1 := by rw [← Real.exp_add]; norm_num
    nlinarith [Real.exp_one_lt_d9, Real.exp_pos (1 / 2)]
  calc ((2 : ℝ)⁻¹) ^ m ≤ Real.exp (-(1 / 2)) ^ m := pow_le_pow_left₀ (by norm_num) h m
    _ = _ := by rw [← Real.exp_nat_mul]; congr 1; ring

theorem msh_two {m : ℕ} (hm : 2 ≤ m) : msh (m - 2) = 4 * (2 : ℝ)⁻¹ ^ m := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hm
  rw [Nat.add_sub_cancel_left, msh, pow_add]; ring

/-- **`near`**: the join of `StD1`(b) with the weight restored -/
theorem near_of_join {φ : PinDensity (Space d)} {g : Distr d} {q b₁ c₁ ρ C N W δ k₀ T κ A : ℝ} {Φ : ℝ → ℝ} {m : ℕ} (h : LocP E φ g q b₁ c₁ ρ C N Φ) (hUρ : U ⊆ Metric.closedBall 0 ρ)
    (hW : ∀ T : ℝ, 0 ≤ T → ∀ x : Space d, Real.exp (-T) ≤ A6.clr U x → 1 ≤ w x ∧ Real.log (w x) ≤ W * (1 + T) ∧ ∀ y, ‖x - y‖ ≤ A6.clr U x / 2 → |Real.log (w x) - Real.log (w y)| ≤ W * Real.exp T * ‖x - y‖)
    (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hk₀ : 0 ≤ k₀) (hT : 0 ≤ T) (hA : 2 ≤ A) (hc₁1 : c₁ ≤ 1)
    (hm : C * (N + k₀) + Φ (1 / δ) + 2 ≤ m) (hm2 : 2 ≤ m) (hm3 : 2 * (T + 4) ≤ m) (hκ : κ * m + W * (2 + T) + 2 * C + 2 ≤ c₁ * δ * m)
    (hxT : Real.exp (-T) ≤ A6.clr U x) (hyU : y ∈ U) (hx : RegPt φ g q δ 0 k₀ x) (hy : RegPt φ g q δ 0 k₀ y) (hxy : ‖x - y‖ ≤ 4 * A⁻¹ ^ m) :
    wdist E w U x y ≤ ENNReal.ofReal (Real.exp (-(κ * m)) / 2) := by
  have hxU := A6.mem_of_clr_pos ((Real.exp_pos _).trans_le hxT)
  have hmsh := msh_two hm2
  have h1 : ‖x - y‖ ≤ msh (m - 2) := by
    rw [hmsh]; refine hxy.trans ?_
    have : A⁻¹ ≤ 2⁻¹ := inv_anti₀ (by norm_num) hA
    have h0 : 0 ≤ A⁻¹ := by positivity
    gcongr
  have hcast : ((m - 2 : ℕ) : ℝ) = m - 2 := by rw [Nat.cast_sub hm2]; norm_num
  have hball : ∀ z ∈ Metric.ball x (5 * msh (m - 2)), Real.exp (-(T + 1)) ≤ A6.clr U z := fun z hz => by
    refine clr_ge hxT le_rfl ((mem_ball_iff_norm.1 hz).le.trans ?_)
    rw [hmsh]
    have h2 : (20 : ℝ) ≤ Real.exp 3 := by
      have h3 : Real.exp 3 = Real.exp 1 ^ 3 := by rw [← Real.exp_nat_mul]; norm_num
      have h4 : (2.718 : ℝ) ^ 3 ≤ Real.exp 1 ^ 3 := pow_le_pow_left₀ (by norm_num) (by linarith [Real.exp_one_gt_d9]) 3
      rw [h3]; exact le_trans (by norm_num) h4
    calc 5 * (4 * (2 : ℝ)⁻¹ ^ m) = 20 * (2 : ℝ)⁻¹ ^ m := by ring
      _ ≤ Real.exp 3 * Real.exp (-(m / 2)) := mul_le_mul h2 (two_pow_le m) (by positivity) (Real.exp_pos _).le
      _ ≤ _ := by rw [← Real.exp_add]; exact Real.exp_le_exp.2 (by linarith)
  have hwb : ∀ z ∈ Metric.ball x (5 * msh (m - 2)), w z ≤ Real.exp (W * (2 + T)) := fun z hz => by
    obtain ⟨h2, h3, -⟩ := hW (T + 1) (by linarith) z (hball z hz)
    refine (Real.log_le_iff_le_exp (by linarith)).1 (h3.trans (le_of_eq (by ring)))
  have hj := h.join δ k₀ hδ hδ1 hk₀ (m - 2) (by rw [hcast]; linarith) x (hUρ hxU) y (hUρ hyU) hx hy h1
  refine (wdist_le_intDist (fun z hz => A6.mem_of_clr_pos ((Real.exp_pos _).trans_le (hball z hz))) (Real.exp_pos _) hwb x y).trans ((mul_le_mul_right hj _).trans ?_)
  rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, hcast]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [le_div_iff₀ two_pos]
  have h5 : C * 2 ≤ Real.exp (2 * C) := by linarith [Real.add_one_le_exp (2 * C)]
  calc Real.exp (W * (2 + T)) * (C * Real.exp (-(c₁ * δ * (m - 2)))) * 2 = Real.exp (W * (2 + T)) * (C * 2) * Real.exp (-(c₁ * δ * (m - 2))) := by ring
    _ ≤ Real.exp (W * (2 + T)) * Real.exp (2 * C) * Real.exp (-(c₁ * δ * (m - 2))) := by gcongr
    _ ≤ _ := by
      rw [← Real.exp_add, ← Real.exp_add]
      refine Real.exp_le_exp.2 ?_
      nlinarith [mul_le_mul hc₁1 hδ1 hδ.le zero_le_one]

/-- **the tube of `StP2`**: radius `e^{-s}` about a compact set of points of clearance `≥ e^{-T}` -/
theorem tube_ok {W T s : ℝ} {F : Set (Space d)} (hF : IsCompact F) (hW1 : 1 ≤ W)
    (hW : ∀ T : ℝ, 0 ≤ T → ∀ x : Space d, Real.exp (-T) ≤ A6.clr U x → 1 ≤ w x ∧ Real.log (w x) ≤ W * (1 + T) ∧ ∀ y, ‖x - y‖ ≤ A6.clr U x / 2 → |Real.log (w x) - Real.log (w y)| ≤ W * Real.exp T * ‖x - y‖)
    (hT : 0 ≤ T) (hs : W * (3 + T) ≤ s) (hFT : ∀ x ∈ F, Real.exp (-T) ≤ A6.clr U x) :
    Metric.cthickening (Real.exp (-s)) F ⊆ U ∧ (∀ x ∈ Metric.cthickening (Real.exp (-s)) F, 0 < w x ∧ |Real.log (w x)| ≤ s) ∧
      ∀ x ∈ Metric.cthickening (Real.exp (-s)) F, ∀ y ∈ Metric.cthickening (Real.exp (-s)) F, ‖x - y‖ ≤ Real.exp (-s) → |Real.log (w x) - Real.log (w y)| ≤ Real.exp s * ‖x - y‖ := by
  have hs1 : T + 3 ≤ s := by nlinarith
  have key : ∀ x ∈ Metric.cthickening (Real.exp (-s)) F, Real.exp (-(T + 1)) ≤ A6.clr U x := fun x hx => by
    rw [hF.cthickening_eq_biUnion_closedBall (Real.exp_pos _).le] at hx
    obtain ⟨z, hz, hxz⟩ := mem_iUnion₂.1 hx
    exact clr_ge (hFT z hz) (by linarith) (mem_closedBall_iff_norm.1 hxz)
  refine ⟨fun x hx => A6.mem_of_clr_pos ((Real.exp_pos _).trans_le (key x hx)), fun x hx => ?_, fun x hx y _ hxy => ?_⟩
  · obtain ⟨h1, h2, -⟩ := hW (T + 1) (by linarith) x (key x hx)
    refine ⟨by linarith, ?_⟩
    rw [abs_of_nonneg (Real.log_nonneg h1)]; nlinarith
  · obtain ⟨-, -, h3⟩ := hW (T + 1) (by linarith) x (key x hx)
    have h4 : 2 * Real.exp (-s) ≤ Real.exp (-(T + 1)) := by
      calc 2 * Real.exp (-s) ≤ Real.exp 1 * Real.exp (-s) := by gcongr; linarith [Real.add_one_le_exp (1 : ℝ)]
        _ ≤ _ := by rw [← Real.exp_add]; exact Real.exp_le_exp.2 (by linarith)
    refine (h3 y (by linarith [key x hx])).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
    calc W * Real.exp (T + 1) ≤ Real.exp W * Real.exp (T + 1) := by gcongr; linarith [Real.add_one_le_exp W]
      _ ≤ _ := by rw [← Real.exp_add]; exact Real.exp_le_exp.2 (by nlinarith)

end ChargeContinuity.P6
