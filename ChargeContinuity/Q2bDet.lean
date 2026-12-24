import ChargeContinuity.Q2bGeo

/-!
# `StQ2b`, part 2: a successful trial of `StD9` is a `Trial` (deterministic)

`M'`, `N'` are the metrics `D_t`, `D_s` of the pinned field of the trial ball `(o,r)` for the rotated field; `M(O(o+rx), O(o+ry)) = u_M M'(x,y)`, the same for `N`. If `Z(N') ≤ (1+v/4) Z(M')`, `u_N ≤ e^{v/10}u_M`, and all data are bounded by `F`, then the optimizing path of
`Z(N')`, moved to `B(Oo,r)`, is the path of the trial, with `L = u_M Z(M') w^P`, `w` its displacement in the unit ball.
Bernoulli's inequality `(1-s)^P ≥ 1-Ps` gives the lower bound for the shortened slab: it needs `2Ph₀ ≤ v r w`.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory TopologicalSpace Set Filter Topology
open PositiveQMetric StrongConfluence
open ChargeContinuity.Skel
open scoped ENNReal NNReal RealInnerProductSpace

namespace ChargeContinuity.Q2b
variable {d : ℕ}

/-! ### Numbers -/

theorem exp_num {v : ℝ} (hv : 0 < v) (hv1 : v < 1 / 100) : Real.exp (v / 10) * (1 + v / 4) ≤ 1 + v := by
  have h1 := Real.exp_bound_div_one_sub_of_interval (x := v / 10) (by linarith) (by linarith)
  have h2 : 0 < 1 - v / 10 := by linarith
  calc _ ≤ 1 / (1 - v / 10) * (1 + v / 4) := by gcongr
    _ = (1 + v / 4) / (1 - v / 10) := by ring
    _ ≤ 1 + v := by rw [div_le_iff₀ h2]; nlinarith

/-- `(1-v) w^P ≤ (w - x)^P` for `P x ≤ v w` -/
theorem bern {P w x v : ℝ} (hP : 1 ≤ P) (hw : 0 < w) (hx : x ≤ w) (h : P * x ≤ v * w) : (1 - v) * w ^ P ≤ (w - x) ^ P := by
  have h1 : x / w ≤ 1 := (div_le_one hw).2 hx
  have h2 := one_add_mul_self_le_rpow_one_add (s := -(x / w)) (by linarith) hP
  have h3 : P * (x / w) ≤ v := by rw [← mul_div_assoc, div_le_iff₀ hw]; exact h
  have h4 : (w - x) ^ P = (1 + -(x / w)) ^ P * w ^ P := by
    rw [← Real.mul_rpow (by linarith) hw.le]; congr 1; field_simp; ring
  rw [h4]
  exact mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_nonneg hw.le _)

/-! ### The similarity `x ↦ O(o + rx)` -/

theorem smy_iso {M M' : ExtMetric (Space d)} {O : Space d ≃ₗᵢ[ℝ] Space d} {o : Space d} {r c : ℝ} (hr : 0 < r) (hc : 0 < c) (h : ∀ x y, M (O (o + r • x), O (o + r • y)) = ENNReal.ofReal c * M' (x, y)) :
    Smy M M' (fun x => O (o + r • x)) (fun x => r⁻¹ • (O.symm x - o)) c :=
  ⟨hc, fun x => by simp [inv_smul_smul₀ hr.ne'], fun x => by simp [smul_inv_smul₀ hr.ne'], h⟩

theorem norm_back (O : Space d ≃ₗᵢ[ℝ] Space d) (o x : Space d) {r : ℝ} (hr : 0 < r) : ‖r⁻¹ • (O.symm x - o)‖ = r⁻¹ * ‖x - O o‖ := by
  rw [norm_smul, norm_inv, Real.norm_of_nonneg hr.le, ← O.norm_map (O.symm x - o), map_sub, O.apply_symm_apply]

/-- the weight of the trial ball, in the coordinates of the unit ball -/
theorem trW_eq {w : Space d → ℝ} (hrad : ∀ x y : Space d, ‖x‖ = ‖y‖ → w x = w y) (O : Space d ≃ₗᵢ[ℝ] Space d) (o : Space d) {r : ℝ} (hr : 0 < r) : trW w (O o) r = fun x => w (r⁻¹ • (O.symm x - o)) := by
  funext x
  exact hrad _ _ (by rw [norm_back O o x hr, norm_smul, norm_inv, Real.norm_of_nonneg hr.le])

variable [NeZero d]

/-- **The bounds of one trial**, all by `F`; `Λ`, `Wm` large in terms of `F` -/
structure Nums (v P p C F r Λ Wm : ℝ) : Prop where
  v_pos : 0 < v
  v_lt : v < 1 / 100
  P_ge : 1 ≤ P
  p_pos : 0 < p
  F_ge : 1 ≤ F
  r_ge : 1 / F ≤ r
  r_le : r ≤ 1
  slab : 2 * P * F ^ 2 * v⁻¹ ≤ Λ
  up : 2 ^ P * F ^ 2 ≤ Λ
  lo : F ^ 2 * F ^ P ≤ Λ
  wt : C * (10 * Λ) ^ p ≤ Wm

theorem Nums.basic {v P p C F r Λ Wm : ℝ} (n : Nums v P p C F r Λ Wm) : 0 < Λ ∧ 2 * P * Λ⁻¹ ≤ v * (1 / F) ^ 2 ∧ 200 * Λ⁻¹ ≤ (1 / F) ^ 2 ∧ (1 / F) ^ 2 ≤ 1 / F := by
  have hF : 0 < F := one_pos.trans_le n.F_ge
  have hP : 0 < P := one_pos.trans_le n.P_ge
  have hv := n.v_pos
  have h0 : 0 < 2 * P * F ^ 2 * v⁻¹ := by positivity
  have hΛ : 0 < Λ := h0.trans_le n.slab
  have h1 : Λ⁻¹ ≤ (2 * P * F ^ 2 * v⁻¹)⁻¹ := inv_anti₀ h0 n.slab
  have h2 : 2 * P * Λ⁻¹ ≤ v * (1 / F) ^ 2 := by
    calc _ ≤ 2 * P * (2 * P * F ^ 2 * v⁻¹)⁻¹ := by gcongr
      _ = _ := by field_simp
  have hi := inv_pos.2 hΛ
  have hq : 0 < (1 / F) ^ 2 := by positivity
  refine ⟨hΛ, h2, ?_, ?_⟩
  · have h3 : 2 * Λ⁻¹ ≤ 2 * P * Λ⁻¹ := by nlinarith [n.P_ge]
    have h4 : v * (1 / F) ^ 2 ≤ 1 / 100 * (1 / F) ^ 2 := by gcongr; exact n.v_lt.le
    linarith
  · have h5 : 1 / F ≤ 1 := (div_le_one hF).2 n.F_ge
    have h6 : 0 < 1 / F := by positivity
    nlinarith

theorem trial_of {M N M' N' : ExtMetric (Space d)} {reg : Space d → Prop} {w : Space d → ℝ} {v P p C F r Λ Wm uM uN : ℝ} (n : Nums v P p C F r Λ Wm)
    (hw : IsBdyWeight (Metric.ball 0 1) w p (Metric.closedBall 0 (1 / 2))) (hrad : ∀ x y : Space d, ‖x‖ = ‖y‖ → w x = w y) (hC : ∀ (n : ℝ) (y : Space d), 0 < n → ‖y‖ ≤ 1 - n⁻¹ → w y ≤ C * n ^ p)
    {O : Space d ≃ₗᵢ[ℝ] Space d} {i₁ : Fin d} {e₁ e₂ o : Space d} (h1 : O (EuclideanSpace.single 0 1) = e₁) (h2 : O (EuclideanSpace.single i₁ 1) = e₂) (hball : ‖o - (1 / 3 : ℝ) • EuclideanSpace.single i₁ 1‖ + r ≤ 1 / 100)
    (huM : 1 / F ≤ uM ∧ uM ≤ F) (huN : 0 < uN) (huu : uN ≤ Real.exp (v / 10) * uM)
    (hM : ∀ x y, M (O (o + r • x), O (o + r • y)) = ENNReal.ofReal uM * M' (x, y)) (hN : ∀ x y, N (O (o + r • x), O (o + r • y)) = ENNReal.ofReal uN * N' (x, y))
    (hZ : ENNReal.ofReal (1 / F) ≤ Zt M' w P ∧ Zt M' w P ≤ ENNReal.ofReal F) (hZZ : Zt N' w P ≤ ENNReal.ofReal (1 + v / 4) * Zt M' w P)
    {γ : ℝ → Space d} {a b : ℝ} (hγ : IsOpt N' w P γ a b) (hD : 1 / F ≤ γ b 0 - γ a 0) (hreg : ∀ z ∈ Icc a b, 1 / F ≤ 1 - ‖γ z‖ ∧ reg (O (o + r • γ z))) :
    ∃ (L : ℝ) (γ' : ℝ → Space d), Trial M N reg w v Λ Wm e₁ e₂ (O o) (O (o + r • γ a)) (O (o + r • γ b)) r L γ' := by
  obtain ⟨hΛ, s1, s2, s3⟩ := n.basic
  have hi := inv_pos.2 hΛ
  have hv := n.v_pos
  have hF : 0 < F := one_pos.trans_le n.F_ge
  have hF1 : 0 < 1 / F := by positivity
  have hP : 0 < P := one_pos.trans_le n.P_ge
  have hr : 0 < r := hF1.trans_le n.r_ge
  have hu : 0 < uM := hF1.trans_le huM.1
  have HM := smy_iso hr hu hM
  have HN := smy_iso hr huN hN
  have hW := trW_eq hrad O o hr
  set D := γ b 0 - γ a 0 with hDdef
  have hD0 : 0 < D := hF1.trans_le hD
  have hab : a < b := lt_of_le_of_ne hγ.curve.1 fun h => by rw [hDdef, h, sub_self] at hD0; exact hD0.false
  have hrD : (1 / F) ^ 2 ≤ r * D := by rw [sq]; exact mul_le_mul n.r_ge hD hF1.le hr.le
  have hD2 : D ≤ 2 := by
    have c1 : ∀ z ∈ Icc a b, |γ z 0| ≤ 1 := fun z hz => (show ‖γ z 0‖ ≤ 1 from (PiLp.norm_apply_le (γ z) 0).trans (mem_ball_zero_iff.1 (hγ.mapsTo hz)).le)
    have c2 := abs_le.1 (c1 a (left_mem_Icc.2 hab.le))
    have c3 := abs_le.1 (c1 b (right_mem_Icc.2 hab.le))
    rw [hDdef]; linarith [c2.1, c3.2]
  have hDP : 0 < D ^ P := Real.rpow_pos_of_pos hD0 _
  -- the scalar
  obtain ⟨Z, hZ0, hZe⟩ : ∃ Z : ℝ, 0 ≤ Z ∧ Zt M' w P = ENNReal.ofReal Z := ⟨(Zt M' w P).toReal, ENNReal.toReal_nonneg, (ENNReal.ofReal_toReal (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hZ.2)).symm⟩
  rw [hZe] at hZ hZZ
  have hZ1 : 1 / F ≤ Z := (ENNReal.ofReal_le_ofReal_iff hZ0).1 hZ.1
  have hZ2 : Z ≤ F := (ENNReal.ofReal_le_ofReal_iff hF.le).1 hZ.2
  have hZp : 0 < Z := hF1.trans_le hZ1
  set L := uM * Z * D ^ P with hL
  have hL0 : 0 < L := by positivity
  -- levels
  have lev : ∀ y : Space d, ⟪e₁, O (o + r • y)⟫ = o 0 + r * y 0 := fun y => inner_frame h1 o y r
  -- the path
  have hk : 0 < (b - a)⁻¹ := inv_pos.2 (sub_pos.2 hab)
  let γ₀ : ℝ → Space d := fun τ => γ (τ + a)
  have hγ₀ : IsPath N' γ₀ (a - a) (b - a) := C3.isPath_shift hγ.toIsPath a
  have t0 : (b - a)⁻¹ * (a - a) = 0 := by rw [sub_self, mul_zero]
  have t1 : (b - a)⁻¹ * (b - a) = 1 := inv_mul_cancel₀ (sub_pos.2 hab).ne'
  let φ : Space d → Space d := fun x => O (o + r • x)
  let γ' : ℝ → Space d := tp φ (b - a)⁻¹ γ₀
  have hγ' : ∀ τ, γ' τ = O (o + r • γ ((b - a)⁻¹⁻¹ * τ + a)) := fun τ => rfl
  have tim : ∀ τ ∈ Icc (0 : ℝ) 1, (b - a)⁻¹⁻¹ * τ + a ∈ Icc a b := fun τ hτ => by
    rw [inv_inv]; have := sub_pos.2 hab; constructor <;> nlinarith [hτ.1, hτ.2]
  have nrm : ∀ y : Space d, ‖O (o + r • y) - O o‖ = r * ‖y‖ := fun y => by
    rw [← map_sub, O.norm_map, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hr.le]
  refine ⟨L, γ', ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [← h2, ← map_smul, ← map_sub, O.norm_map]; exact hball
  · linarith [n.r_ge]
  · rw [lev, lev]
    have : o 0 + r * γ b 0 - (o 0 + r * γ a 0) = r * D := by rw [hDdef]; ring
    linarith
  · -- lower bound of `L`
    have c1 : (1 / F) ^ 2 * (1 / F) ^ P ≤ L := by rw [hL, sq]; gcongr; exact huM.1
    refine le_trans ?_ c1
    rw [one_div, Real.inv_rpow hF.le, inv_pow, ← mul_inv]
    exact inv_anti₀ (by positivity) n.lo
  · -- upper bound of `L`
    have c1 : L ≤ F * F * 2 ^ P := by rw [hL]; gcongr; exact huM.2
    refine c1.trans (le_trans (le_of_eq ?_) n.up); ring
  · have := HN.isPath hk hγ₀
    rwa [t0, t1] at this
  · rw [hγ', mul_zero, zero_add]
  · rw [hγ', mul_one, inv_inv, sub_add_cancel]
  · intro τ hτ
    have c1 := (hreg _ (tim τ hτ)).1
    rw [mem_closedBall_iff_norm, hγ', nrm]
    have c2 : r * ‖γ ((b - a)⁻¹⁻¹ * τ + a)‖ ≤ r * (1 - 1 / F) := by gcongr; linarith
    have c3 : (1 / F) ^ 2 ≤ r * (1 / F) := by rw [sq]; gcongr; exact n.r_ge
    linarith
  · -- cheap
    have c1 := HN.wlen_eq hk (trW w (O o) r) γ₀ (a - a) (b - a)
    rw [t0, t1, wlen_shift _ hγ.toIsPath, show (fun x => trW w (O o) r (O (o + r • x))) = w by
      rw [hW]; funext x; exact congrArg w (HN.left x), hγ.attained, ← hDdef] at c1
    refine c1.le.trans ?_
    calc ENNReal.ofReal uN * (Zt N' w P * ENNReal.ofReal (D ^ P)) ≤ ENNReal.ofReal (Real.exp (v / 10) * uM) * (ENNReal.ofReal (1 + v / 4) * ENNReal.ofReal Z * ENNReal.ofReal (D ^ P)) := by gcongr
      _ = ENNReal.ofReal (Real.exp (v / 10) * (1 + v / 4) * L) := by
        rw [← ENNReal.ofReal_mul (by linarith), ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]; congr 1; rw [hL]; ring
      _ ≤ _ := ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (exp_num hv n.v_lt) hL0.le)
  · -- dear
    intro π α β hπ hπB hα hβ
    let π₀ : ℝ → Space d := tp (fun x => r⁻¹ • (O.symm x - o)) 1 π
    have e0 : ∀ τ, π₀ τ = r⁻¹ • (O.symm (π τ) - o) := fun τ => by simp [π₀, tp]
    have e1 : ∀ τ, O (o + r • π₀ τ) = π τ := fun τ => by rw [e0]; exact HM.right _
    have q1 : IsPath M' π₀ α β := by simpa using HM.symm.isPath one_pos hπ
    have q2 : MapsTo π₀ (Icc α β) (Metric.ball 0 1) := fun τ hτ => by
      have := mem_ball_iff_norm.1 (hπB hτ)
      rw [mem_ball_zero_iff, e0, norm_back O o _ hr, inv_mul_lt_iff₀ hr, mul_one]; exact this
    have q3 : wlen M' w π₀ α β = ENNReal.ofReal uM⁻¹ * wlen M (trW w (O o) r) π α β := by
      rw [hW]; simpa using HM.symm.wlen_eq one_pos w π α β
    rw [lev, ← e1 α, lev] at hα
    rw [lev, ← e1 β, lev] at hβ
    set x := 2 * Λ⁻¹ / r with hx
    have q4 : π₀ β 0 - π₀ α 0 = D - x := by
      rw [hx, eq_sub_iff_add_eq, ← eq_sub_iff_add_eq', div_eq_iff hr.ne', hDdef]; linarith
    have q5 : P * x ≤ v * D := by
      rw [hx, ← mul_div_assoc, div_le_iff₀ hr]
      have : v * (1 / F) ^ 2 ≤ v * (r * D) := by gcongr
      linarith
    have q6 : x < D := by rw [hx, div_lt_iff₀ hr]; linarith
    have hαβ := hπ.curve.1
    have q7 := Zt_mul_le M' w P (q2 (left_mem_Icc.2 hαβ)) (q2 (right_mem_Icc.2 hαβ)) (by linarith)
    have q8 : wdist M' w (Metric.ball 0 1) (π₀ α) (π₀ β) ≤ wlen M' w π₀ α β :=
      iInf₂_le_of_le π₀ α <| iInf₂_le_of_le β q1 <| iInf₂_le_of_le q2 rfl <| iInf_le_of_le rfl le_rfl
    have q9 := q7.trans q8
    rw [q4, q3, hZe, ← ENNReal.ofReal_mul hZ0] at q9
    have hb := bern n.P_ge hD0 q6.le q5
    calc ENNReal.ofReal ((1 - v) * L) ≤ ENNReal.ofReal (uM * (Z * (D - x) ^ P)) := by
          refine ENNReal.ofReal_le_ofReal ?_
          calc (1 - v) * L = uM * (Z * ((1 - v) * D ^ P)) := by rw [hL]; ring
            _ ≤ _ := by gcongr
      _ = ENNReal.ofReal uM * ENNReal.ofReal (Z * (D - x) ^ P) := ENNReal.ofReal_mul hu.le
      _ ≤ ENNReal.ofReal uM * (ENNReal.ofReal uM⁻¹ * wlen M (trW w (O o) r) π α β) := by gcongr
      _ = _ := ofReal_inv_mul hu _
  · exact fun τ hτ => (hreg _ (tim τ hτ)).2
  · -- the weight
    intro z hz
    rw [mem_closedBall_iff_norm] at hz
    have c1 : ‖r⁻¹ • (O.symm z - o)‖ ≤ 1 - (10 * Λ)⁻¹ := by
      rw [norm_back O o z hr, inv_mul_le_iff₀ hr, mul_inv]
      have : r * (10⁻¹ * Λ⁻¹) ≤ 1 * (10⁻¹ * Λ⁻¹) := by gcongr; exact n.r_le
      linarith
    rw [hW]
    refine ⟨hw.one_le _ (mem_ball_zero_iff.2 (c1.trans_lt ?_)), (hC (10 * Λ) _ (by positivity) c1).trans n.wt⟩
    have : 0 < (10 * Λ)⁻¹ := by positivity
    linarith

end ChargeContinuity.Q2b
