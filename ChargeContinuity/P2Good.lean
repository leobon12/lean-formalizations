import ChargeContinuity.A7Skel
import ChargeContinuity.P2Det
import ChargeContinuity.P2Loc
import ChargeContinuity.P2Num

/-!
# `StP2`: the deterministic step on the good event

`good`: from the local estimates of `StD1` (`Loc`) for `D_t` and `D_s` and the good levels (`levels`) to the conclusion of Lemma 5.1. `C₇ = 2b₁ log A + 2`, `η = θ(C₇)/4`, `ε = c₀δn`, `ζ = e^{-2ε}`; the end points are left and joined at the level `2^{-⌊n/4⌋}`.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter
open PositiveQMetric StrongConfluence
open NonposCharge (Setup intDist)
open ChargeContinuity.Skel
open ChargeContinuity.A1 (InT)
open scoped ENNReal

namespace ChargeContinuity.P2
variable {d : ℕ}

/-- the closed tube of width `≤ 1` about a path in `B̄(0,ρ)` is in `B̄(0,ρ+1)` -/
theorem tube_subset {F : Set (Space d)} {ρ τ : ℝ} (hF : F ⊆ Metric.closedBall 0 ρ) (h0 : 0 ≤ τ) (h1 : τ ≤ 1) : Metric.cthickening τ F ⊆ Metric.closedBall 0 (ρ + 1) := by
  refine (Metric.cthickening_subset_of_subset τ hF).trans ?_
  rw [(isCompact_closedBall (0 : Space d) ρ).cthickening_eq_biUnion_closedBall h0]
  refine iUnion₂_subset fun x hx y hy => ?_
  rw [mem_closedBall_iff_norm] at hy
  rw [mem_closedBall_zero_iff] at hx ⊢
  calc ‖y‖ = ‖(y - x) + x‖ := by rw [sub_add_cancel]
    _ ≤ ‖y - x‖ + ‖x‖ := norm_add_le _ _
    _ ≤ ρ + 1 := by linarith

/-- **The deterministic step on the good event.** -/
theorem good [NeZero d] {χ : ℝ → ℝ} {D E : LSCMetric (Space d)} {φ : PinDensity (Space d)} {g : Distr d} {t s b b₁ c₁ ρ C N K c₀ B sm q : ℝ} {Φ : ℝ → ℝ} {J n : ℕ} (hd : 0 < d) (hJ : 1 ≤ J) (hsm : 0 < sm) (hsm' : d * sm ≤ 1 / 1000) (hb₁ : 0 < b₁) (hc₁ : 0 < c₁) (hc₁' : c₁ ≤ 1)
    (hC : 0 < C) (hD : Tkt.Reg D.toExtMetric) (hE : Tkt.Reg E.toExtMetric) (hDl : Loc D.toExtMetric φ g χ t b₁ c₁ (ρ + 1) C N Φ) (hEl : Loc E.toExtMetric φ g χ s b₁ c₁ (ρ + 1) C N Φ)
    (hs : 0 ≤ s) (hsb : s ≤ b) (hχ : |χ t - χ s| ≤ q * |t - s|) (hn : 48 ≤ n) (hNn : N ≤ n) (hCN : C * N ≤ n / 16) (hc₀ : 0 < c₀) (hc₀C : (C + 1) * c₀ ≤ 1 / 16) (hc₀1 : (b + 4) * (4 * c₀) ≤ c₁) (hts : |t - s| * n * (2 * J * (q + C)) ≤ 1) (hqC : 0 ≤ q + C)
    (hK : 1 + Real.log (3 * C) ≤ K) (hB : P1.th (2 * b₁ * Real.log (2 ^ J) + 2) / 4 ≤ B) (hBn : 4 * B / P1.th (2 * b₁ * Real.log (2 ^ J) + 2) + 1 ≤ Real.exp n) (hKB : Real.log ((1 + 4 * B) * (4 * B / P1.th (2 * b₁ * Real.log (2 ^ J) + 2) + 2)) ≤ K)
    (hlev : ∀ x : Space d, ‖x‖ ≤ ρ →
      ((∀ i ∈ Finset.Icc n (2 * n), unitS (pinA d) χ s g (Sep.site sm (2 ^ J) (2 * n) i x) ((2 ^ J : ℝ)⁻¹ ^ i) ≤ Real.exp 1 * unitS (pinA d) χ t g (Sep.site sm (2 ^ J) (2 * n) i x) ((2 ^ J : ℝ)⁻¹ ^ i)) →
        ∃ l ⊆ Finset.Icc n (2 * n), 3 / 4 * (n : ℝ) ≤ l.card ∧ ∀ i ∈ l, LvJoin D.toExtMetric E.toExtMetric (Sep.site sm (2 ^ J) (2 * n) i x) ((2 ^ J : ℝ)⁻¹ ^ i) (P1.th (2 * b₁ * Real.log (2 ^ J) + 2) / 4) B) ∧
      ∃ i ∈ Finset.Icc (n / 2) (3 * n / 4), LvJoin E.toExtMetric E.toExtMetric (Sep.site sm (2 ^ J) (2 * n) i x) ((2 ^ J : ℝ)⁻¹ ^ i) (P1.th (2 * b₁ * Real.log (2 ^ J) + 2) / 4) B)
    {P : ℝ → Space d} {u v δ H k₀ : ℝ} {w : Space d → ℝ} (hP : IsPath D.toExtMetric P u v) (hPρ : MapsTo P (Icc u v) (Metric.closedBall 0 ρ)) (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hH : 0 ≤ H) (hk₀ : 0 ≤ k₀)
    (hdat : H + k₀ + (Φ (1 / δ) + K) ≤ c₀ * δ * n) (hΦ : 0 ≤ Φ (1 / δ)) (hK0 : 0 ≤ K) (hu : RegPt φ g (chg χ s) δ H k₀ (P u)) (hv : RegPt φ g (chg χ s) δ H k₀ (P v))
    (hw : WtOk w (Metric.cthickening (Real.exp (-(c₀ * δ * n))) (P '' Icc u v)) (c₀ * δ * n)) (hL : wlen D.toExtMetric w P u v ≤ ENNReal.ofReal (Real.exp (c₀ * δ * n))) :
    wdist E.toExtMetric w (Metric.cthickening (Real.exp (-(c₀ * δ * n))) (P '' Icc u v)) (P u) (P v) ≤
      ENNReal.ofReal ((1 + 4 * B) * (4 * B / P1.th (2 * b₁ * Real.log (2 ^ J) + 2) + 2)) * wlen D.toExtMetric w P u v + ENNReal.ofReal (Real.exp (-(c₀ * δ * n))) := by
  have hA2 : (2 : ℝ) ≤ 2 ^ J := le_self_pow₀ one_le_two (by omega)
  set A : ℝ := 2 ^ J with hA
  set C₇ : ℝ := 2 * b₁ * Real.log A + 2 with hC₇
  set ε : ℝ := c₀ * δ * n with hε
  have hA0 : 0 < A := by linarith
  have hlA : 0 ≤ Real.log A := Real.log_nonneg (by linarith)
  have hC₇1 : 1 ≤ C₇ := by have : 0 ≤ 2 * b₁ * Real.log A := by positivity
                           linarith
  have hn' : (48 : ℝ) ≤ n := by exact_mod_cast hn
  have hth := P1.th_pos C₇
  have hB0 : 0 < B := lt_of_lt_of_le (by positivity) hB
  have hε0 : 0 ≤ ε := by positivity
  have hδn : δ * n ≤ n := mul_le_of_le_one_left (by positivity) hδ1
  have hε1 : (C + 1) * ε ≤ n / 16 := by
    calc (C + 1) * ε = (C + 1) * c₀ * (δ * n) := by rw [hε]; ring
      _ ≤ 1 / 16 * n := mul_le_mul hc₀C hδn (by positivity) (by norm_num)
      _ = n / 16 := by ring
  have hε2 : ε ≤ n / 16 := by nlinarith
  have hεn : ε ≤ n := by linarith
  have huv := hP.curve.1
  have hrad := num_rad hA2 hn
  have htube := num_tube hn hε2
  have hmsh := msh_pos (n / 4)
  have hAn : 0 < A⁻¹ ^ (n / 2) := by positivity
  have hAmsh : ∀ i : ℕ, A⁻¹ ^ i = msh (J * i) := fun i => by rw [hA, msh, pow_mul, inv_pow 2 J]
  have hρ1 : ∀ x ∈ Metric.closedBall (0 : Space d) ρ, x ∈ Metric.closedBall (0 : Space d) (ρ + 1) := fun x hx => Metric.closedBall_subset_closedBall (by linarith) hx
  have hTρ : Metric.cthickening (Real.exp (-ε)) (P '' Icc u v) ⊆ Metric.closedBall 0 (ρ + 1) := tube_subset hPρ.image_subset (Real.exp_pos _).le (Real.exp_le_one_iff.2 (by linarith))
  have hPu := hPρ (left_mem_Icc.2 huv)
  have hPv := hPρ (right_mem_Icc.2 huv)
  -- the centres
  have hsite : ∀ i : ℕ, i ≤ 2 * n → ∀ x : Space d, ‖Sep.site sm A (2 * n) i x - x‖ ≤ A⁻¹ ^ i / 1000 := fun i hi x => by
    have h1 := Sep.norm_site_sub_le (d := d) hsm (by linarith : 1 ≤ A) (n₂ := 2 * n) (j := i) (by exact_mod_cast hi) x
    rw [zpow_neg, zpow_natCast, ← inv_pow] at h1
    refine h1.trans ?_
    calc d * sm * A⁻¹ ^ i ≤ 1 / 1000 * A⁻¹ ^ i := by gcongr
      _ = _ := by ring
  let z : ℕ → Space d → Space d := fun i x => if i ≤ 2 * n then Sep.site sm A (2 * n) i x else x
  have hz1 : ∀ i, i ≤ 2 * n → ∀ x, z i x = Sep.site sm A (2 * n) i x := fun i hi x => ite_eq_left hi
  -- the level of the end points
  have hk : C * (N + k₀) + Φ (1 / δ) ≤ ((n / 4 : ℕ) : ℝ) := by
    have h1 := num_quarter n
    have h2 : C * k₀ ≤ C * ε := mul_le_mul_of_nonneg_left (by linarith) hC.le
    nlinarith
  have hHε : H ≤ c₀ * δ * n := by linarith
  have hKε : K ≤ c₀ * δ * n := by linarith
  have hcost := num_cost (n := n) hC hK hs hsb hH hHε hc₁ hc₁' hδ hδ1 hc₀1 hKε
  have hball : ∀ x : Space d, Metric.ball x (5 * msh (n / 4)) ⊆ Metric.closedBall x (Real.exp (-ε)) := fun x => Metric.ball_subset_closedBall.trans (Metric.closedBall_subset_closedBall (by linarith))
  have hreach : ∀ x ∈ Metric.closedBall (0 : Space d) ρ, RegPt φ g (chg χ s) δ H k₀ x → ∃ y, 10 * A⁻¹ ^ (n / 2) ≤ ‖y - x‖ ∧
      intDist E.toExtMetric (Metric.closedBall x (Real.exp (-ε))) x y ≤ ENNReal.ofReal (Real.exp (-ε) * (Real.exp (-(2 * ε)) / 3)) := fun x hx hrx => by
    obtain ⟨y, hy, h⟩ := hEl.reach δ H k₀ hδ hδ1 hk₀ (n / 4) hk x (hρ1 x hx) hrx
    exact ⟨y, hrad.trans hy, (Tkt.intDist_anti (hball x) _ _).trans (h.trans (ENNReal.ofReal_le_ofReal hcost))⟩
  -- lower bounds
  have hlow : ∀ {M : LSCMetric (Space d)} {r : ℝ}, Loc M.toExtMetric φ g χ r b₁ c₁ (ρ + 1) C N Φ → ∀ x ∈ Metric.closedBall (0 : Space d) ρ, ∀ y ∈ Metric.cthickening (Real.exp (-ε)) (P '' Icc u v), A⁻¹ ^ (2 * n) ≤ ‖y - x‖ →
      ENNReal.ofReal (Real.exp (ε - C₇ * n)) ≤ M.toExtMetric (x, y) := fun {M r} hM x hx y hy hxy => by
    refine le_trans (ENNReal.ofReal_le_ofReal ?_) (hM.low x (hρ1 x hx) y (hTρ hy))
    rw [norm_sub_rev] at hxy
    exact num_low hA2 hb₁ hxy (by linarith) hεn
  -- the units
  have hunit : ∀ x ∈ Metric.closedBall (0 : Space d) ρ, ∀ i ∈ Finset.Icc n (2 * n), unitS (pinA d) χ s g (Sep.site sm A (2 * n) i x) (A⁻¹ ^ i) ≤ Real.exp 1 * unitS (pinA d) χ t g (Sep.site sm A (2 * n) i x) (A⁻¹ ^ i) := fun x hx i hi => by
    obtain ⟨h1, h2⟩ := Finset.mem_Icc.1 hi
    have hx' : Sep.site sm A (2 * n) i x ∈ Metric.closedBall (0 : Space d) (ρ + 1) := by
      rw [mem_closedBall_zero_iff] at hx ⊢
      have h3 : A⁻¹ ^ i ≤ 1 := pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ (by linarith))
      calc ‖Sep.site sm A (2 * n) i x‖ = ‖(Sep.site sm A (2 * n) i x - x) + x‖ := by rw [sub_add_cancel]
        _ ≤ ‖Sep.site sm A (2 * n) i x - x‖ + ‖x‖ := norm_add_le _ _
        _ ≤ ρ + 1 := by linarith [hsite i h2 x]
    have h4 : n ≤ J * i := h1.trans (Nat.le_mul_of_pos_left i hJ)
    have h5 : ((J * i : ℕ) : ℝ) ≤ 2 * J * n := by
      have h6 : J * i ≤ J * (2 * n) := Nat.mul_le_mul_left J h2
      calc ((J * i : ℕ) : ℝ) ≤ ((J * (2 * n) : ℕ) : ℝ) := by exact_mod_cast h6
        _ = _ := by push_cast; ring
    rw [hAmsh]
    refine unitS_ratio hd hχ (hDl.avg (J * i) (hNn.trans (by exact_mod_cast h4)) _ hx') (le_trans ?_ hts)
    calc |t - s| * (((J * i : ℕ) : ℝ) * (q + C)) ≤ |t - s| * (2 * J * n * (q + C)) := by gcongr
      _ = _ := by ring
  have key := det (z := z) (ζ := Real.exp (-(2 * ε))) hA2 hC₇1 (by positivity) hB (by linarith) (by omega) hBn hD hE hP hεn (Real.exp_pos _) (Real.exp_le_one_iff.2 (by linarith)) hw hL
    (fun i q _ => ?_) (by linarith) (fun q hq => ?_) ?_ (fun q hq y hy hyq => ⟨hlow hDl _ (hPρ hq) y hy hyq, hlow hEl _ (hPρ hq) y hy hyq⟩) (fun q hq => ?_) fun h => ?_
  · set CB := (1 + 4 * B) * (4 * B / P1.th C₇ + 2) with hCB
    have hCB0 : 0 < CB := by positivity
    refine key.trans ?_
    rw [mul_add, ← ENNReal.ofReal_mul hCB0.le]
    gcongr
    calc CB * Real.exp (-(2 * ε)) ≤ Real.exp ε * Real.exp (-(2 * ε)) := by gcongr; exact (Real.log_le_iff_le_exp hCB0).1 (hKB.trans hKε)
      _ = Real.exp (-ε) := by rw [← Real.exp_add]; congr 1; ring
  · by_cases hi : i ≤ 2 * n
    · rw [hz1 i hi]; exact hsite i hi _
    · have h1 : z i (P q) = P q := ite_eq_right hi
      rw [h1, sub_self, norm_zero]; positivity
  · obtain ⟨l, hl, hlc, h⟩ := (hlev (P q) (mem_closedBall_zero_iff.1 (hPρ hq))).1 (hunit _ (hPρ hq))
    exact ⟨l, hl, hlc, fun i hi => by rw [hz1 i (Finset.mem_Icc.1 (hl hi)).2]; exact h i hi⟩
  · obtain ⟨i, hi, h⟩ := (hlev (P v) (mem_closedBall_zero_iff.1 hPv)).2
    exact ⟨i, hi, by rw [hz1 i (by have := (Finset.mem_Icc.1 hi).2; omega)]; exact h⟩
  · rcases hq with h | h
    · rw [h]; exact hreach _ hPu hu
    · rw [mem_singleton_iff.1 h]; exact hreach _ hPv hv
  · exact (Tkt.intDist_anti (hball _) _ _).trans ((hEl.join δ H k₀ hδ hδ1 hk₀ (n / 4) hk _ (hρ1 _ hPu) _ (hρ1 _ hPv) hu hv (h.trans hrad)).trans (ENNReal.ofReal_le_ofReal hcost))

end ChargeContinuity.P2
