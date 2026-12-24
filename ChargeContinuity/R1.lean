import ChargeContinuity.R1Reg
import ChargeContinuity.R1Det
import ChargeContinuity.D1All
import ChargeContinuity.D4All
import ChargeContinuity.D2Cst
import ChargeContinuity.A7Main
import ChargeContinuity.SkelDSeam4
import ChargeContinuity.B7
import ChargeContinuity.B6Main
import ChargeContinuity.SkelR

/-!
# Reduction to finitely many pairs

`main_of`: `Skel.StR1 d` from the statements of `StD1`, `StD4`, `StB7`. `main`: no hypothesis but `2 ≤ d`.
Constants: `δ = c(D4)/2`, `H = 0`, `k₀ = k₁` a natural number (depth of `StD4`(b) with `K' = 2`, `u = 1/4`, and the averages at the collars do not see the shifts); `τ₁` from (2.5): half the margin at `s`; `d₁ = e^{-C₁N} 2^{-b₁}`;
cells of radius `2^{-Bn}/2` about the points of a grid, `B` with `c₁(δ/2)B ≥ (Bx+1) log 2`; `D₂ = 2dB`.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory TopologicalSpace Set Filter Topology
open PositiveQMetric StrongConfluence
open NonposCharge (Setup intDist)
open ChargeContinuity.Skel
open StrongConfluence.Tkt (Reg)
open scoped Distributions ENNReal NNReal

namespace ChargeContinuity.R1

variable {d : ℕ} [NeZero d]

theorem ae_reg_dz (hd : 2 ≤ d) {K : NoiseKernel d} {χ : ℝ → ℝ} {D : ℝ → Distr d → LSCMetric (Space d)} (hD : IsFam K χ D) {t : ℝ} (ht : 0 < t) {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} (S : Setup K μ) :
    ∀ᵐ ω ∂μ, Reg (dz D t (S.h ω)) := by
  have := S.isProbabilityMeasure
  have h : AllChargeCovariance.IsAdmissible (E := Space d) S.h μ := ST.isAdmissible_of_field (A2.isSpherePinnedField_h hd S).field
  exact A7.ae_reg (hD t ht) μ (fun ω => pinF (pinA d) (S.h ω) 0 1) (A4.isAdmissible_pinF (pinA d) 0 one_pos h)

/-- `C e^{-cN} ≤ p` for some `N ≥ 1` -/
theorem exists_level {C c p : ℝ} (hc : 0 < c) (hp : 0 < p) : ∃ N : ℝ, 1 ≤ N ∧ C * Real.exp (-(c * N)) ≤ p := by
  have h1 : Tendsto (fun N : ℝ => C * Real.exp (-(c * N))) atTop (𝓝 (C * 0)) :=
    (Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop hc)).const_mul C
  rw [mul_zero] at h1
  obtain ⟨N, h2, h3⟩ := ((h1.eventually (ge_mem_nhds hp)).and (eventually_ge_atTop 1)).exists
  exact ⟨N, h3, h2⟩

/-- **`StR1`** from the statements of `StD1`, `StD4`, `StB7` -/
theorem main_of (hd : 2 ≤ d) (hD1 : StD1 d) (hD4 : StD4 d) (hB7 : ∀ K : NoiseKernel d, StB7 d K) : StR1 d := by
  intro K
  obtain ⟨p₀, p₁, hp₀, hp₁, h1⟩ := hD1 K
  obtain ⟨q₀, q₁, hq₀, hq₁, h4⟩ := hD4 K
  refine ⟨min p₀ q₀, min p₁ q₁, lt_min hp₀ hq₀, lt_min hp₁ hq₁, fun χ a b => ⟨0, fun D β θ R hW wB Pw pw η _ _ φ => ⟨0, fun w₀ p _ hw M pr hM hpr => ?_⟩⟩⟩
  have hΛ := DSeam.exists_bound (hB7 K) hd hW
  obtain ⟨b₁, c₁, hb₁, hc₁, hc₁1, h1⟩ := h1 a b (|χ a| + √(2 * d) * (b - a))
  obtain ⟨C₁, e₁, Φ₁, hC₁, he₁, hΦ₁, h1⟩ := h1 χ D β θ R (hW.mono (min_le_left _ _) (min_le_left _ _)) hΛ (.pin (pinA d)) φ 3 0 1 (by norm_num) le_rfl one_pos
  obtain ⟨c₄, hc₄, hc₄1, h4⟩ := h4 χ D a b β θ R (hW.mono (min_le_right _ _) (min_le_right _ _))
  obtain ⟨C₄, e₄, Φ₄, hC₄, he₄, hΦ₄, h4⟩ := h4 (.pin (pinA d)) φ 3 (by norm_num)
  obtain ⟨kφ, hpick⟩ := exists_pick φ
  obtain ⟨N₁, hN₁, hN₁'⟩ := exists_level (C := C₁) he₁ (show 0 < pr / 3 by positivity)
  obtain ⟨N₄, hN₄, hN₄'⟩ := exists_level (C := C₄) he₄ (show 0 < pr / 3 by positivity)
  have hdR : (0 : ℝ) < d := Nat.cast_pos.2 (NeZero.pos d)
  set δ := c₄ / 2 with hδ
  have hδ0 : 0 < δ := by positivity
  set k₁ : ℕ := max kφ ⌈C₄ * 2 * (N₄ + Real.log M + Real.log (1 / (1 / 4))) + Φ₄ 2⌉₊ with hk₁
  obtain ⟨τ₁, hτ₁, hτ⟩ := D2.chg_close (χ := χ) (L := √(2 * d)) hW.pos hΛ (hB7 K hd χ D hW.fam).1 (Real.sqrt_nonneg _) ((abs_nonneg _).trans (hΛ a ⟨le_rfl, hW.le⟩)) (half_pos hδ0)
  refine ⟨Real.exp (-(C₁ * N₁)) * (1 / 2) ^ b₁, δ, 0, k₁, τ₁, by positivity, hδ0, hτ₁, fun Bx hBx => ?_⟩
  have hcδ : 0 < c₁ * (δ / 2) := by positivity
  obtain ⟨B, hB⟩ := exists_nat_ge (max 1 ((Bx + 1) * Real.log 2 / (c₁ * (δ / 2))))
  have hB1 : 1 ≤ B := by exact_mod_cast (le_max_left _ _).trans hB
  have hB2 : (Bx + 1) * Real.log 2 ≤ c₁ * (δ / 2) * B := (div_le_iff₀' hcδ).1 ((le_max_right _ _).trans hB)
  obtain ⟨n₀, hn₀⟩ := exists_nat_ge (max (max 6 (2 * C₁)) (C₁ * (N₁ + k₁) + Φ₁ (1 / (δ / 2))))
  refine ⟨2 * d * B, (11 * d) ^ (2 * d), n₀, by positivity, by positivity, fun n hn t ht s hs hts {Ω _ μ} S => ?_⟩
  have hnR : max (max 6 (2 * C₁)) (C₁ * (N₁ + k₁) + Φ₁ (1 / (δ / 2))) ≤ (n : ℝ) := hn₀.trans (Nat.cast_le.2 hn)
  have hn6 : 6 ≤ n := by exact_mod_cast ((le_max_left _ _).trans (le_max_left _ _)).trans hnR
  have hnC : 2 * C₁ ≤ n := ((le_max_right _ _).trans (le_max_left _ _)).trans hnR
  have hnk : n ≤ B * n := Nat.le_mul_of_pos_left n hB1
  set k := B * n with hk
  have hkN : C₁ * (N₁ + k₁) + Φ₁ (1 / (δ / 2)) ≤ k := ((le_max_right _ _).trans hnR).trans (Nat.cast_le.2 hnk)
  have hk6 : 5 * msh k ≤ 1 / 10 := by
    have : msh k ≤ msh 6 := pow_le_pow_of_le_one (by norm_num) (by norm_num) (hn6.trans hnk)
    refine (mul_le_mul_of_nonneg_left this (by norm_num)).trans ?_
    norm_num [msh]
  set ε : ℝ := (2 : ℝ) ^ (-(Bx * n)) with hε
  have hε0 : 0 < ε := by positivity
  have hε1 : ε ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos one_le_two (neg_nonpos.2 (by positivity))
  have hcost : C₁ * Real.exp (-(c₁ * (δ / 2) * k)) ≤ ε / 2 := cost_le hB2 hnC
  obtain ⟨G, hG, hnet⟩ := exists_net (d := d) k
  -- the points of the cells
  have hkφ : kφ ≤ k₁ := le_max_left _ _
  choose X hXm hXc hXi hX using fun c : Space d => hpick k₁ hkφ (chg χ t) δ 0 1 (Or.inl rfl) c (msh k / 2)
  choose Y hYm hYc hYi hY using fun c : Space d => hpick k₁ hkφ (chg χ t) δ 0 2 (Or.inr rfl) c (msh k / 2)
  let e := (G ×ˢ G).equivFin.symm
  refine ⟨(G ×ˢ G).card, fun j => X (e j).1.1, fun j => Y (e j).1.2, ?_, fun j => ⟨hXm _, hYm _⟩, fun j g => ⟨hXc _ g, hYc _ g⟩, fun j g f hf => ⟨hXi _ g f hf, hYi _ g f hf⟩, ?_⟩
  · rw [Finset.card_product, Nat.cast_mul]
    have e1 : (2 : ℝ) ^ (2 * d * B * n : ℝ) = (2 ^ k) ^ (2 * d) := by
      rw [hk, ← pow_mul, ← Real.rpow_natCast]; congr 1; push_cast; ring
    rw [e1, ← mul_pow, two_mul d, pow_add]
    exact mul_le_mul hG hG (Nat.cast_nonneg _) (by positivity)
  have ht0 := hW.pos.trans_le ht.1
  have hs0 := hW.pos.trans_le hs.1
  have hE := (((h1 S t ht N₁ hN₁).le hN₁').and ((h1 S s hs N₁ hN₁).le hN₁') (by positivity) (by positivity)).and ((h4 S t ht N₄ hN₄).le hN₄') (by positivity) (by positivity)
  refine (hE.le (by linarith)).of_ae ?_
  filter_upwards [ae_reg_dz hd hW.fam ht0 S, ae_reg_dz hd hW.fam hs0 S] with ω hRt hRs hω
  obtain ⟨⟨hLt, hLs⟩, hocc⟩ := hω
  intro b' hb' hH
  obtain ⟨P, u, v, x, y, hQ, hends, hlen, hxP, hyP, hx1, hy2, hDM, hbad⟩ := exists_bad hRt hRs hw.one_le hw.plateau hH
  -- the end points are regular
  have hreg : ∀ z ∈ P '' Icc u v, (‖z‖ = 1 ∨ ‖z‖ = 2) → RegPt φ (pinF (pinA d) (S.h ω) 0 1) (chg χ t) δ 0 k₁ z := fun z hz hz' => by
    have hz3 : z ∈ Metric.closedBall (0 : Space d) 3 := mem_closedBall_zero_iff.2 (by rcases hz' with h | h <;> rw [h] <;> norm_num)
    obtain ⟨f1, f2⟩ := ends_far hends hz'
    have hfin : (D t (nf S (.pin (pinA d)) ω)).toExtMetric.len P u v ≠ ∞ := hQ.finite
    refine ((hocc 2 one_le_two z hz3 (1 / 4) (by norm_num) (by norm_num) P _ u v (isRun_ball hRt hQ hz') f1 f2).2 M hM ?_ hz).mono le_rfl le_rfl ?_
    · have h0 : (D t (nf S (.pin (pinA d)) ω)).toExtMetric.len P u u = 0 := eVariationOn.subsingleton _ (by simp)
      change ((D t (nf S (.pin (pinA d)) ω)).toExtMetric.len P u v).toReal - ((D t (nf S (.pin (pinA d)) ω)).toExtMetric.len P u u).toReal ≤ M
      rw [h0, ENNReal.toReal_zero, sub_zero]
      exact ENNReal.toReal_le_of_le_ofReal (by linarith) hlen
    · exact (Nat.le_ceil _).trans (Nat.cast_le.2 (le_max_right _ _))
  have hrx := hreg x hxP (Or.inl hx1)
  have hry := hreg y hyP (Or.inr hy2)
  obtain ⟨cx, hcx, hcx'⟩ := hnet x (by rw [hx1]; norm_num)
  obtain ⟨cy, hcy, hcy'⟩ := hnet y (by rw [hy2]; norm_num)
  obtain ⟨hX1, hX2⟩ := hX cx (S.h ω) x (by rw [hx1]; norm_num) hcx' hrx
  obtain ⟨hY1, hY2⟩ := hY cy (S.h ω) y (by rw [hy2]; norm_num) hcy' hry
  have hXn := abs_le.1 (hXc cx (S.h ω))
  have hYn := abs_le.1 (hYc cy (S.h ω))
  refine ⟨(G ×ˢ G).equivFin ⟨(cx, cy), Finset.mem_product.2 ⟨hcx, hcy⟩⟩, ?_⟩
  simp only [e, Equiv.symm_apply_apply]
  have hdist : ∀ {z c Z : Space d}, ‖z - c‖ ≤ msh k / 2 → ‖Z - c‖ ≤ msh k / 2 → ‖z - Z‖ ≤ msh k := fun {z c Z} h h' => by
    have h3 := norm_sub_le_norm_sub_add_norm_sub z c Z
    rw [norm_sub_rev c Z] at h3; linarith
  have hδ1 : δ / 2 ≤ 1 := by linarith
  have hδ2 : 0 < δ / 2 := half_pos hδ0
  have hk0 : (0 : ℝ) ≤ k₁ := k₁.cast_nonneg
  have mt : ∀ {z : Space d}, RegPt φ (pinF (pinA d) (S.h ω) 0 1) (chg χ t) δ 0 k₁ z → RegPt φ (nf S (.pin (pinA d)) ω) (chg χ t) (δ / 2) 0 k₁ z := fun h => h.mono (by linarith) le_rfl le_rfl
  have ms : ∀ {z : Space d}, RegPt φ (pinF (pinA d) (S.h ω) 0 1) (chg χ t) δ 0 k₁ z → RegPt φ (nf S (.pin (pinA d)) ω) (chg χ s) (δ / 2) 0 k₁ z := fun h => regPt_move h (hτ t ht s hs (by rwa [abs_sub_comm]))
  have hx' : 9 / 10 ≤ ‖x‖ ∧ ‖x‖ ≤ 21 / 10 := by rw [hx1]; norm_num
  have hy' : 9 / 10 ≤ ‖y‖ ∧ ‖y‖ ≤ 21 / 10 := by rw [hy2]; norm_num
  have hXb : ‖X cx (S.h ω)‖ ≤ 21 / 10 := by linarith [hXn.2]
  have hYb : ‖Y cy (S.h ω)‖ ≤ 21 / 10 := by linarith [hYn.2]
  obtain ⟨r1, r2⟩ := replace hRt hRs (by linarith) hb' hε0.le hε1 hDM hbad
    (near hLt le_rfl hw.plateau hδ2 hδ1 hk0 hkN hk6 hcost hx' hXb (mt hrx) (mt hX2) (hdist hcx' hX1))
    (near hLt le_rfl hw.plateau hδ2 hδ1 hk0 hkN hk6 hcost hy' hYb (mt hry) (mt hY2) (hdist hcy' hY1))
    (near hLs le_rfl hw.plateau hδ2 hδ1 hk0 hkN hk6 hcost hx' hXb (ms hrx) (ms hX2) (hdist hcx' hX1))
    (near hLs le_rfl hw.plateau hδ2 hδ1 hk0 hkN hk6 hcost hy' hYb (ms hry) (ms hY2) (hdist hcy' hY1))
  refine ⟨⟨by linarith [hXn.1], hXb, hX2⟩, ⟨by linarith [hYn.1], hYb, hY2⟩, ?_, r1, r2⟩
  -- the lower bound
  refine le_trans (ENNReal.ofReal_le_ofReal ?_) ((hLt.low _ (mem_closedBall_zero_iff.2 (by linarith)) _ (mem_closedBall_zero_iff.2 (by linarith))).trans (A6.le_wdist hw.one_le _ _))
  have hfar : 1 / 2 ≤ min ‖X cx (S.h ω) - Y cy (S.h ω)‖ 1 := by
    refine le_min ?_ (by norm_num)
    have h3 := norm_sub_norm_le (Y cy (S.h ω)) (X cx (S.h ω))
    rw [norm_sub_rev] at h3
    linarith [hXn.2, hYn.1]
  gcongr

/-- **`StR1`**, no hypothesis but `2 ≤ d` -/
theorem main (hd : 2 ≤ d) : Skel.StR1 d :=
  main_of hd (D1.closed hd) (D4.closed hd) fun K => have h5 : StB5 d K := B5.main (B3.main K); B7.main h5 (B6.main h5)

end ChargeContinuity.R1
