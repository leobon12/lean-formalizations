import ChargeContinuity.Q1Det
import ChargeContinuity.P4
import ChargeContinuity.D4All
import ChargeContinuity.B6Main
import ChargeContinuity.B7
import ChargeContinuity.B3

/-!
# The two contacts

`main_of : StB7 d K → StD1 d → StD4 d → StQ1 K`; `main` is the same without hypotheses.

Order of the constants: `N₁`, `N₄` from `p'`; `a₀ = e^{-C₁N₁} 2^{-b₁}` from `StD1`(a); after `A₀`: the depth `k₀ = C₄(N₄ + log A₀ + log 2) + Φ₄(1)` from `StD4`(b), margin `c₄`, height `0`; `a₁ = 2^{-k}` with `k` so large that `StD1`(b) joins two such points in `B(x,5·2^{-k}) ⊂ 𝓥` at cost `< a₀`;
`Λ₀ ≥ k₀, 2/c₄, 2L/c₄`, `L` the Lipschitz constant of `q(t)` on `[a,b]`.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology
open PositiveQMetric StrongConfluence
open NonposCharge (Setup intDist)
open ChargeContinuity.Skel
open scoped ENNReal

namespace ChargeContinuity.Q1
variable {d : ℕ} [NeZero d] {K : NoiseKernel d}

theorem exists_depth {C c ε : ℝ} (hc : 0 < c) (hε : 0 < ε) : ∃ N : ℝ, 1 ≤ N ∧ C * Real.exp (-(c * N)) ≤ ε := by
  have h1 : Tendsto (fun N : ℝ => C * Real.exp (-(c * N))) atTop (𝓝 (C * 0)) :=
    (Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop hc)).const_mul C
  rw [mul_zero] at h1
  obtain ⟨N, h2, h3⟩ := ((h1.eventually_le_const hε).and (eventually_ge_atTop 1)).exists
  exact ⟨N, h3, h2⟩

theorem exists_level {C κ ε X : ℝ} (hκ : 0 < κ) (hε : 0 < ε) : ∃ k : ℕ, X ≤ k ∧ 5 * msh k ≤ 1 / 2 ∧ C * Real.exp (-(κ * k)) < ε := by
  have h1 : Tendsto (fun k : ℕ => C * Real.exp (-(κ * k))) atTop (𝓝 (C * 0)) :=
    (Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_natCast_atTop_atTop.const_mul_atTop hκ)).const_mul C
  have h2 : Tendsto (fun k : ℕ => 5 * msh k) atTop (𝓝 (5 * 0)) := (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).const_mul 5
  rw [mul_zero] at h1 h2
  obtain ⟨k, h3, h4, h5⟩ := ((tendsto_natCast_atTop_atTop.eventually_ge_atTop X).and ((h2.eventually_le_const (by norm_num : (0 : ℝ) < 1 / 2)).and (h1.eventually_lt_const hε))).exists
  exact ⟨k, h3, h4, h5⟩

omit [NeZero d] in
/-- **`StQ1` for one realization**: from `StD1` (`hloc`: the clauses `low`, `join`) and `StD4`(b) for `K' = 1`, `u = 1/2` (`h4`). -/
theorem core {M : ExtMetric (Space d)} {φ : PinDensity (Space d)} {g : Distr d} {χ : ℝ → ℝ} {t s b₁ c₁ C N a₀ c₄ k₀ A₀ Λ₀ : ℝ} {Φ : ℝ → ℝ} {k : ℕ} (hloc : LocEv M φ g χ t b₁ c₁ 2 0 1 C N Φ) (hb₁ : 0 ≤ b₁)
    (ha₀ : a₀ = Real.exp (-(C * N)) * (1 / 2) ^ b₁) (hc₄ : 0 < c₄) (hc₄1 : c₄ ≤ 1) (hk₀ : 0 ≤ k₀)
    (h4 : ∀ x : Space d, ‖x‖ = 1 → ∀ (γ : ℝ → Space d) (s₀ s₁ : ℝ), IsRun M (Metric.ball x (1 / 2)) (Metric.ball x (1 / 2)) 1 γ (fun s => s) s₀ s₁ → 1 / 2 ≤ ‖γ s₀ - x‖ → 1 / 2 ≤ ‖γ s₁ - x‖ → s₁ - s₀ ≤ A₀ → x ∈ γ '' Icc s₀ s₁ → RegPt φ g (chg χ t) c₄ 0 k₀ x)
    (hk : C * (N + k₀) + Φ (1 / c₄) ≤ k) (hk5 : 5 * msh k ≤ 1 / 2) (hka : C * Real.exp (-(c₁ * c₄ * k)) < a₀)
    (hΛ1 : 1 ≤ Λ₀) (hΛk : k₀ ≤ Λ₀) (hΛc : Λ₀⁻¹ ≤ c₄ / 2) (hq : |chg χ t - chg χ s| ≤ c₄ / 2)
    {P : ℝ → Space d} {p q : ℝ} (h : IsVis M (fun _ => 1) 0 1 P p q) (hsp : SpanLe P p q 0 1 A₀) (hc : ∃ τ ∈ Icc p q, ‖P τ - 0‖ ≤ 1 / 1000) :
    a₀ ≤ lstV P p q (Metric.closedBall 0 1) - fstV P p q (Metric.closedBall 0 1) ∧
      IsCtc (Reg2 φ g χ t s Λ₀) (msh k) (P (fstV P p q (Metric.closedBall 0 1))) (P (lstV P p q (Metric.closedBall 0 1))) := by
  obtain ⟨τ, hτ, hτc⟩ := hc
  rw [sub_zero] at hτc
  have e0 : 5 ≤ ‖P p‖ := by simpa using h.left
  have e1 : 5 ≤ ‖P q‖ := by simpa using h.right
  have ht0 : a₀ ≤ lstV P p q (Metric.closedBall 0 1) - fstV P p q (Metric.closedBall 0 1) := by
    refine time_le h hτ (by linarith) fun x y hx hy hxy => le_trans (ENNReal.ofReal_le_ofReal ?_) (hloc.low x (by simpa using hx.trans one_le_two) y (by simpa using hy.trans one_le_two))
    rw [ha₀]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by norm_num) (le_min hxy (by norm_num)) hb₁) (Real.exp_pos _).le
  obtain ⟨f1, f2⟩ := fst_facts h.cont hτ (R := 1) (by linarith) (by linarith)
  obtain ⟨l1, l2⟩ := lst_facts h.cont hτ (R := 1) (by linarith) (by linarith)
  obtain ⟨F1, F2⟩ := fst_facts h.cont hτ (R := 5) (by linarith) e0
  obtain ⟨L1, L2⟩ := lst_facts h.cont hτ (R := 5) (by linarith) e1
  set x' := fstV P p q (Metric.closedBall 0 1)
  set y' := lstV P p q (Metric.closedBall 0 1)
  set X := fstV P p q (Metric.closedBall 0 5)
  set Y := lstV P p q (Metric.closedBall 0 5)
  have hvis : ∀ {r}, r ∈ Icc p q → ‖P r‖ ≤ 5 → r ∈ visits P p q (Metric.closedBall 0 5) := fun h1 h2 => ⟨h1, by simpa using h2⟩
  have hXI : X ∈ Icc p q := ⟨F1.1, F1.2.trans hτ.2⟩
  have hYI : Y ∈ Icc p q := ⟨hτ.1.trans L1.1, L1.2⟩
  have hXY : Y - X ≤ A₀ := hsp X (by rw [mul_one]; exact hvis hXI F2.le) Y (by rw [mul_one]; exact hvis hYI L2.le)
  have hX : ∀ {r}, r ∈ Icc p q → ‖P r‖ ≤ 5 → r ∈ Icc X Y := fun h1 h2 =>
    ⟨csInf_le ⟨p, fun _ h => h.1.1⟩ (hvis h1 h2), le_csSup ⟨q, fun _ h => h.1.2⟩ (hvis h1 h2)⟩
  have hreg : ∀ {r}, r ∈ Icc p q → ‖P r‖ = 1 → RegPt φ g (chg χ t) c₄ 0 k₀ (P r) := fun {r} h1 h2 =>
    h4 (P r) h2 P X Y (isRun_vis h h2 F1.1 (F1.2.trans L1.1) L1.2) (by linarith [norm_sub_norm_le (P X) (P r)]) (by linarith [norm_sub_norm_le (P Y) (P r)]) hXY (mem_image_of_mem P (hX h1 (by linarith)))
  have hxI : x' ∈ Icc p q := ⟨f1.1, f1.2.trans hτ.2⟩
  have hyI : y' ∈ Icc p q := ⟨hτ.1.trans l1.1, l1.2⟩
  have hrx := hreg hxI f2
  have hry := hreg hyI l2
  have hreg2 : ∀ {z : Space d}, RegPt φ g (chg χ t) c₄ 0 k₀ z → Reg2 φ g χ t s Λ₀ z := fun hz =>
    ⟨hz.mono (by linarith) (by linarith) hΛk, (P4.regPt_move hz (δ' := Λ₀⁻¹) (by linarith [(abs_le.1 hq).2])).mono le_rfl (by linarith) hΛk⟩
  refine ⟨ht0, f2, l2, ?_, hreg2 hrx, hreg2 hry⟩
  by_contra hlt
  have h5 := hloc.join c₄ 0 k₀ hc₄ hc₄1 hk₀ k hk (P x') (by simp [f2]) (P y') (by simp [l2]) hrx hry (not_le.1 hlt).le
  have h6 : Metric.ball (P x') (5 * msh k) ⊆ insp (0 : Space d) 1 := (Metric.ball_subset_ball hk5).trans (ball_sub f2)
  have h7 := h.geo x' y' f1.1 (f1.2.trans l1.1) l1.2 (mem_insp.2 ⟨by linarith, by linarith⟩) (mem_insp.2 ⟨by linarith, by linarith⟩)
  rw [wdist_one] at h7
  have h8 := (h7.trans (Tkt.intDist_anti h6 _ _)).trans h5
  rw [mul_zero, zero_sub] at h8
  have h9 : 0 ≤ C * Real.exp (-(c₁ * c₄ * k)) := by
    by_contra h10
    rw [ENNReal.ofReal_of_nonpos (not_le.1 h10).le, nonpos_iff_eq_zero, ENNReal.ofReal_eq_zero] at h8
    have : 0 < a₀ := by rw [ha₀]; positivity
    linarith
  linarith [(ENNReal.ofReal_le_ofReal_iff h9).1 h8]

/-- **`StQ1` from the statements of** `StB7` (first clause only), `StD1` (clauses `low`, `join`), `StD4` (part (b)) -/
theorem main_of (hd : 2 ≤ d) (h7 : StB7 d K) (h1 : StD1 d) (h4 : StD4 d) : StQ1 K := by
  obtain ⟨p₀, p₁, hp₀, hp₁, h1⟩ := h1 K
  obtain ⟨p₀', p₁', hp₀', hp₁', h4⟩ := h4 K
  refine ⟨min p₀ p₀', min p₁ p₁', lt_min hp₀ hp₀', lt_min hp₁ hp₁', fun χ a b => ⟨0, fun D β θ R hW wB Pw pw η _ _ φ _ p' hp' => ?_⟩⟩
  obtain ⟨b₁, c₁, hb₁, hc₁, -, h1⟩ := h1 a b (|χ a| + √(2 * d) * (b - a))
  obtain ⟨C, c, Φ, hC, hc, -, h1⟩ := h1 χ D β θ R (hW.mono (min_le_left _ _) (min_le_left _ _)) (P4.chi_bound hd h7 hW.fam hW.pos) (.pin (pinA d)) φ 2 0 1 two_pos le_rfl one_pos
  obtain ⟨c₄, hc₄, hc₄1, h4⟩ := h4 χ D a b β θ R (hW.mono (min_le_right _ _) (min_le_right _ _))
  obtain ⟨C', c', Φ', hC', hc', hΦ', h4⟩ := h4 (.pin (pinA d)) φ 2 two_pos
  obtain ⟨L, hL, hlip⟩ := P4.chg_lip hd h7 hW.fam hW.pos hW.le
  obtain ⟨N, hN, hNp⟩ := exists_depth (C := C) hc (half_pos hp')
  obtain ⟨N', hN', hNp'⟩ := exists_depth (C := C') hc' (half_pos hp')
  refine ⟨Real.exp (-(C * N)) * (1 / 2) ^ b₁, by positivity, (mul_le_of_le_one_left (by positivity) (Real.exp_le_one_iff.2 (by nlinarith))).trans (Real.rpow_le_one (by norm_num) (by norm_num) hb₁.le), fun A₀ hA₀ => ?_⟩
  set k₀ : ℝ := C' * 1 * (N' + Real.log A₀ + Real.log (1 / (1 / 2))) + Φ' 1 with hk₀
  have hk₀0 : 0 ≤ k₀ := by
    have e1 := Real.log_nonneg hA₀
    have e2 : 0 ≤ Real.log (1 / (1 / 2)) := Real.log_nonneg (by norm_num)
    have e3 := hΦ'.one_le 1 le_rfl
    positivity
  obtain ⟨k, hk1, hk2, hk3⟩ := exists_level (C := C) (X := C * (N + k₀) + Φ (1 / c₄)) (mul_pos hc₁ hc₄) (show 0 < Real.exp (-(C * N)) * (1 / 2) ^ b₁ by positivity)
  set Λ₀ : ℝ := 1 + k₀ + 2 / c₄ + 2 * L / c₄ with hΛ₀
  have g1 : 0 < 2 / c₄ := by positivity
  have g2 : 0 < 2 * L / c₄ := by positivity
  have hΛ0 : 0 < Λ₀ := by linarith
  refine ⟨msh k, Λ₀, msh_pos k, by linarith, fun t ht s hs hts Ω _ μ S => ?_⟩
  have hq : |chg χ t - chg χ s| ≤ c₄ / 2 := by
    refine (hlip t ht s hs).trans ((mul_le_mul_of_nonneg_left (hts.trans (inv_anti₀ g2 (by linarith : 2 * L / c₄ ≤ Λ₀))) hL.le).trans_eq ?_)
    field_simp
  have hΛc : Λ₀⁻¹ ≤ c₄ / 2 := (inv_anti₀ g1 (by linarith : 2 / c₄ ≤ Λ₀)).trans_eq (by rw [inv_div])
  have h5 := (((h1 S t ht N hN).le hNp).and ((h4 S t ht N' hN').le hNp') (half_pos hp').le (half_pos hp').le).le (add_halves p').le
  refine h5.mono fun ω hω P p q hP hsp hcen => core hω.1 hb₁.le rfl hc₄ hc₄1 hk₀0 (fun x hx γ s₀ s₁ hrun g3 g4 g5 g6 => ?_) hk1 hk2 hk3 (by linarith) (by linarith) hΛc hq hP hsp hcen
  have := (hω.2 1 le_rfl x (by simp [hx]) (1 / 2) (by norm_num) (by norm_num) γ (fun s => s) s₀ s₁ hrun g3 g4).2 A₀ hA₀ g5 g6
  rwa [div_one] at this

/-- **`StQ1`, the two contacts**, no hypotheses but `2 ≤ d` -/
theorem main (hd : 2 ≤ d) (K : NoiseKernel d) : StQ1 K :=
  main_of hd (B7.main (B5.main (B3.main K)) (B6.main (B5.main (B3.main K)))) (D1.closed hd) (D4.closed hd)

end ChargeContinuity.Q1
