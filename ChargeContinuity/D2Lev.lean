import ChargeContinuity.SkelD
import ChargeContinuity.B8Core
import ChargeContinuity.B7Det
import ChargeContinuity.B2Hold

/-!
# `StD2`, part 2: the count of the levels, and the path across the ball (deterministic)

* `vol_hit`: the levels `σ` for which the piece of the path between the first hits of `σ` and `σ + h` is longer than `c` have measure `≤ h·len/c`.
* `badLev_le`: hence the measure of the levels without a good first hit. This is (2.7) with a whole set of levels in place of one level.
* `cross`: a chain of links across the ball.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology
open PositiveQMetric StrongConfluence
open StrongConfluence.Att (hitTime hitTime_mem hitTime_mono le_hitTime apply_hitTime)
open NonposCharge (intDist)
open ChargeContinuity.Skel
open scoped ENNReal

namespace ChargeContinuity.D2

theorem vol_hit {X : Type*} (D : ExtMetric X) {P : ℝ → X} {u v : ℝ} (huv : u ≤ v) (hfin : D.len P u v ≠ ∞) (f : ℝ → ℝ) {α β h c : ℝ} (hαβ : α ≤ β) (hh : 0 ≤ h) (hc : 0 < c) :
    volume {σ | σ ∈ Icc α β ∧ ENNReal.ofReal c ≤ D.len P (hitTime f u v σ) (hitTime f u v (σ + h))} ≤ ENNReal.ofReal (h / c) * D.len P u v := by
  set τ : ℝ → ℝ := hitTime f u v
  have hτ : ∀ t, τ t ∈ Icc u v := hitTime_mem huv
  have hτm : Monotone τ := hitTime_mono huv
  have hle : ∀ t, D.len P u (τ t) ≤ D.len P u v := fun t => eVariationOn.mono _ (Icc_subset_Icc le_rfl (hτ t).2)
  have hne : ∀ t, D.len P u (τ t) ≠ ∞ := fun t => ((hle t).trans_lt hfin.lt_top).ne
  set F : ℝ → ℝ := fun t => (D.len P u (τ t)).toReal
  have hF : Monotone F := fun s t hst => ENNReal.toReal_mono (hne t) (eVariationOn.mono _ (Icc_subset_Icc le_rfl (hτm hst)))
  have hF0 : ∀ t, 0 ≤ F t := fun t => ENNReal.toReal_nonneg
  have hFB : ∀ t, F t ≤ (D.len P u v).toReal := fun t => ENNReal.toReal_mono hfin (hle t)
  have hinc : ∀ s t, s ≤ t → ENNReal.ofReal (F t - F s) = D.len P (τ s) (τ t) := fun s t hst => by
    rw [ENNReal.ofReal_sub _ (hF0 s), ENNReal.ofReal_toReal (hne t), ENNReal.ofReal_toReal (hne s), ← D.len_add P (hτ s).1 (hτm hst), ENNReal.add_sub_cancel_left (hne s)]
  have hmeas : Measurable fun t => ENNReal.ofReal (F (t + h) - F t) := ((hF.measurable.comp (measurable_id.add_const _)).sub hF.measurable).ennreal_ofReal
  have hint : ∫⁻ t in Icc α β, ENNReal.ofReal (F (t + h) - F t) ≤ ENNReal.ofReal h * D.len P u v := by
    have hnn : ∀ t, 0 ≤ F (t + h) - F t := fun t => sub_nonneg.2 (hF (by linarith))
    have hii : IntervalIntegrable (fun t => F (t + h) - F t) volume α β := (show Monotone fun t => F (t + h) from fun s t hst => hF (by linarith)).intervalIntegrable.sub hF.intervalIntegrable
    rw [← setLIntegral_congr Ioc_ae_eq_Icc, ← ofReal_integral_eq_lintegral_ofReal ((intervalIntegrable_iff_integrableOn_Ioc_of_le hαβ).1 hii) (ae_of_all _ hnn), ← intervalIntegral.integral_of_le hαβ]
    calc _ ≤ ENNReal.ofReal (h * (D.len P u v).toReal) := ENNReal.ofReal_le_ofReal (Att.integral_increment_le hF hF0 hFB hh)
      _ = _ := by rw [ENNReal.ofReal_mul hh, ENNReal.ofReal_toReal hfin]
  have hc' : ENNReal.ofReal c ≠ 0 := (ENNReal.ofReal_pos.2 hc).ne'
  have hsub : {σ | σ ∈ Icc α β ∧ ENNReal.ofReal c ≤ D.len P (τ σ) (τ (σ + h))} ⊆ {σ | ENNReal.ofReal c ≤ ENNReal.ofReal (F (σ + h) - F σ)} ∩ Icc α β := fun σ hσ =>
    ⟨by rw [mem_ofPred_eq, hinc σ _ (by linarith)]; exact hσ.2, hσ.1⟩
  refine (measure_mono hsub).trans ?_
  rw [← Measure.restrict_apply (measurableSet_le measurable_const hmeas)]
  refine (meas_ge_le_lintegral_div hmeas.aemeasurable hc' ENNReal.ofReal_ne_top).trans ?_
  rw [ENNReal.ofReal_div_of_pos hc]
  calc _ ≤ ENNReal.ofReal h * D.len P u v / ENNReal.ofReal c := by gcongr
    _ = _ := by rw [div_eq_mul_inv, div_eq_mul_inv]; ring

variable {d : ℕ}

/-- **The levels without a good first hit.** `P` crosses the ball `B(y,2^{-k})` from a level below the middle half to a level above it. If a point `v` is not good, then for some `l` every path from `v` to distance `2^{-(k+4+l)}` costs at least `c l`. -/
theorem badLev_le {M : ExtMetric (Space d)} (hM : Tkt.Reg M) {y : Space d} {k : ℕ} {ϑ : Space d → ℝ} (hϑ : LipschitzWith 1 ϑ) {P : ℝ → Space d} {L : ℝ} (hP : Tkt.IsArc M (Metric.ball y (msh k)) P L)
    (h0 : ϑ (P 0) ≤ ϑ y - msh k / 2) (h1 : ϑ y + msh k / 2 + msh k / 16 ≤ ϑ (P L)) {Q : Space d → Prop} {c : ℕ → ℝ} (hc : ∀ l, 0 < c l)
    (hbad : ∀ v ∈ Metric.ball y (msh k), ¬ Q v → ∃ l : ℕ, ∀ (γ : ℝ → Space d) (u w : ℝ), IsPath M γ u w → γ u = v → msh (k + 4 + l) ≤ ‖γ w - v‖ → ENNReal.ofReal (c l) ≤ M.len γ u w) :
    volume (badLev ϑ y k Q) ≤ ∑' l : ℕ, ENNReal.ofReal (msh (k + 4 + l) / c l) * ENNReal.ofReal L := by
  have hr := msh_pos k
  have hL := hP.nonneg
  have hpath : IsPath M P 0 L := ⟨hP.isCurve, by rw [hP.len]; exact ENNReal.ofReal_ne_top⟩
  have hPc : ContinuousOn (fun s => ϑ (P s)) (Icc 0 L) := hϑ.continuous.comp_continuousOn (hP.continuousOn hM)
  set τ : ℝ → ℝ := hitTime (fun s => ϑ (P s)) 0 L
  refine (measure_mono (t := ⋃ l : ℕ, {σ | σ ∈ Icc (ϑ y - msh k / 2) (ϑ y + msh k / 2) ∧ ENNReal.ofReal (c l) ≤ M.len P (τ σ) (τ (σ + msh (k + 4 + l)))}) fun σ hσ => ?_).trans
    ((measure_iUnion_le _).trans (ENNReal.tsum_le_tsum fun l => ?_))
  · obtain ⟨hσI, hσ⟩ := hσ
    have hm := hitTime_mem (f := fun s => ϑ (P s)) hL
    have e1 : ϑ (P (τ σ)) = σ := apply_hitTime hPc hL (h0.trans hσI.1) (by linarith [hσI.2])
    have hv := hP.mapsTo (hm σ)
    obtain ⟨l, hl⟩ := hbad _ hv fun hQ => hσ ⟨_, hv, e1, hQ⟩
    refine mem_iUnion.2 ⟨l, hσI, ?_⟩
    have hs : msh (k + 4 + l) ≤ msh k / 16 := by
      rw [msh, msh, pow_add, pow_add]
      have h2 : ((2 : ℝ)⁻¹) ^ l ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
      have h3 : (0 : ℝ) < 2⁻¹ ^ k := by positivity
      nlinarith
    have hmn : τ σ ≤ τ (σ + msh (k + 4 + l)) := hitTime_mono hL (by linarith [msh_pos (k + 4 + l)])
    have e2 : σ + msh (k + 4 + l) ≤ ϑ (P (τ (σ + msh (k + 4 + l)))) := le_hitTime hPc hL (by linarith [hσI.2])
    refine hl P _ _ (hpath.sub (hm _).1 hmn (hm _).2) rfl ?_
    have e3 := hϑ.dist_le_mul (P (τ (σ + msh (k + 4 + l)))) (P (τ σ))
    rw [NNReal.coe_one, one_mul, Real.dist_eq, dist_eq_norm] at e3
    linarith [le_abs_self (ϑ (P (τ (σ + msh (k + 4 + l)))) - ϑ (P (τ σ)))]
  · have := vol_hit M (P := P) hL hpath.finite (fun s => ϑ (P s)) (α := ϑ y - msh k / 2) (β := ϑ y + msh k / 2) (by linarith) (msh_pos (k + 4 + l)).le (hc l)
    rwa [hP.len] at this

/-! ### The path across the ball -/

variable {E : ℝ → ExtMetric (Space d)} {T : Set ℝ} {Rep : ℕ → Set (Space d)} {A Λ t : ℝ} {c : Space d → ℝ → ℝ}

/-- a chain of links inside `U` -/
theorem chain_int (ht : t ∈ T) {k : ℕ} {z : ℕ → Space d} {U : Set (Space d)} {B : ℝ} : ∀ {N : ℕ}, (∀ i ≤ N, Linked E T Rep A Λ (c (z i)) k (z i) ∧ c (z i) t ≤ B ∧ nr A k (z i) ⊆ U ∧ nr Λ k (z i) ⊆ U) →
    (∀ i < N, z (i + 1) ∈ nr A k (z i)) → ∃ v ∈ nr A k (z 0), ∃ w ∈ nr A k (z N), w ∈ Rep k ∧ intDist (E t) U v w ≤ N * ENNReal.ofReal B
  | 0, h, _ => by
    obtain ⟨h1, -, h3, -⟩ := h 0 le_rfl
    obtain ⟨v, hv, hv'⟩ := h1.rep
    exact ⟨v, hv', v, hv', hv, by simp [Tkt.intDist_self (h3 hv')]⟩
  | N + 1, h, hs => by
    obtain ⟨v, hv, w, hw, hwR, h1⟩ := chain_int ht (N := N) (fun i hi => h i (by omega)) fun i hi => hs i (by omega)
    obtain ⟨w', hw'R, hw'⟩ := (h (N + 1) le_rfl).1.rep
    obtain ⟨h2, h3, -, h4⟩ := h N (by omega)
    refine ⟨v, hv, w', hw', hw'R, (Tkt.intDist_triangle v w w').trans ?_⟩
    rw [Nat.cast_succ, add_mul, one_mul]
    exact add_le_add h1 (((Tkt.intDist_anti h4 _ _).trans (h2.join _ (hs N (by omega)) w hwR w' hw'R hw hw' t ht)).trans (ENNReal.ofReal_le_ofReal h3))

/-- **The path across the ball**, from near `y - (5/8)2^{-k}e` to near `y + (5/8)2^{-k}e`, by links of the level `k + 4p + 2` -/
theorem cross (ht : t ∈ T) {k p : ℕ} {y e : Space d} (he : ‖e‖ = 1) {B : ℝ} (hB : 0 < B) (hA : 1 ≤ A) (hL : ∀ z : Space d, ‖z - y‖ ≤ 5 / 8 * msh k → Linked E T Rep A Λ (c z) (k + (4 * p + 2)) z ∧ c z t ≤ B)
    (hrA : A * ((k + (4 * p + 2) : ℕ) + 1 : ℝ) ^ 2 * msh (k + (4 * p + 2)) ≤ msh k / 16) (hrΛ : Λ * ((k + (4 * p + 2) : ℕ) + 1 : ℝ) ^ 2 * msh (k + (4 * p + 2)) ≤ msh k / 16) :
    ∃ (P : ℝ → Space d) (L : ℝ), Tkt.IsArc (E t) (Metric.ball y (msh k)) P L ∧ ‖P 0 - (y - (5 / 8 * msh k) • e)‖ ≤ msh k / 16 ∧ ‖P L - (y + (5 / 8 * msh k) • e)‖ ≤ msh k / 16 ∧ L ≤ 6 * 2 ^ (4 * p) * B := by
  have hr := msh_pos k
  set j := k + (4 * p + 2) with hj
  have hs := msh_pos j
  have es : msh j * (5 * 2 ^ (4 * p)) = 5 / 4 * msh k := by
    rw [hj, msh, msh, pow_add, pow_add _ (4 * p) 2]; simp only [inv_pow]; field_simp; norm_num
  set N : ℕ := 5 * 2 ^ (4 * p) with hN
  have hNr : (N : ℝ) = 5 * 2 ^ (4 * p) := by rw [hN]; push_cast; rfl
  let z : ℕ → Space d := fun i => y + (-(5 / 8 * msh k) + i * msh j) • e
  have hz : ∀ i ≤ N, ‖z i - y‖ ≤ 5 / 8 * msh k := fun i hi => by
    have h1 : (i : ℝ) * msh j ≤ N * msh j := by gcongr
    have h2 : 0 ≤ (i : ℝ) * msh j := by positivity
    rw [hNr, mul_comm (5 * 2 ^ (4 * p) : ℝ), es] at h1
    rw [add_sub_cancel_left, norm_smul, he, mul_one, Real.norm_eq_abs, abs_le]
    constructor <;> linarith
  have hball : ∀ i ≤ N, ∀ B', B' * ((j : ℝ) + 1) ^ 2 * msh j ≤ msh k / 16 → nr B' j (z i) ⊆ Metric.ball y (msh k) := fun i hi B' hB' x hx => by
    have h1 : ‖x - z i‖ ≤ msh k / 16 := by rw [← dist_eq_norm]; exact (Metric.mem_closedBall.1 hx).trans hB'
    rw [mem_ball_iff_norm, show x - y = (x - z i) + (z i - y) by abel]
    linarith [norm_add_le (x - z i) (z i - y), hz i hi]
  obtain ⟨v, hv, w, hw, -, h1⟩ := chain_int ht (N := N) (z := z) (U := Metric.ball y (msh k)) (B := B) (fun i hi => ⟨(hL _ (hz i hi)).1, (hL _ (hz i hi)).2, hball i hi A hrA, hball i hi Λ hrΛ⟩) fun i _ => by
    rw [nr, mem_closedBall_iff_norm, show z (i + 1) - z i = msh j • e by simp only [z]; push_cast; module, norm_smul, he, mul_one, Real.norm_of_nonneg hs.le]
    have h2 : 1 ≤ A * ((j : ℝ) + 1) ^ 2 := one_le_mul_of_one_le_of_one_le hA (one_le_pow₀ (by linarith [Nat.cast_nonneg (α := ℝ) j]))
    exact le_mul_of_one_le_left hs.le h2
  have h2 : intDist (E t) (Metric.ball y (msh k)) v w < ENNReal.ofReal (6 * 2 ^ (4 * p) * B) := by
    refine h1.trans_lt ?_
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _), hNr]
    refine (ENNReal.ofReal_lt_ofReal_iff (by positivity)).2 ?_
    gcongr; norm_num
  obtain ⟨P, L, hP, h3, h4, h5⟩ := Tkt.exists_arc_lt h2
  refine ⟨P, L, hP, ?_, ?_, ((ENNReal.ofReal_lt_ofReal_iff (by positivity)).1 h5).le⟩
  · rw [h3, show y - (5 / 8 * msh k) • e = z 0 by simp only [z]; push_cast; module, ← dist_eq_norm]
    exact (Metric.mem_closedBall.1 hv).trans hrA
  · rw [h4, show y + (5 / 8 * msh k) • e = z N by
      simp only [z]; rw [hNr, mul_comm _ (msh j), es]; module, ← dist_eq_norm]
    exact (Metric.mem_closedBall.1 hw).trans hrA

/-! ### The levels functions -/

/-- a coordinate or `|z|`: `1`-Lipschitz, and it grows with speed `1` along a segment through `y` -/
theorem levFn [NeZero d] {y : Space d} {k : ℕ} {ϑ : Space d → ℝ} (h : LevFn y k ϑ) : LipschitzWith 1 ϑ ∧ ∃ e : Space d, ‖e‖ = 1 ∧ ∀ s : ℝ, |s| ≤ msh k → ϑ (y + s • e) = ϑ y + s := by
  rcases h with ⟨i, rfl⟩ | ⟨rfl, hy⟩
  · refine ⟨LipschitzWith.of_dist_le_mul fun x z => ?_, EuclideanSpace.single i 1, by simp, fun s _ => by simp⟩
    rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm]; exact PiLp.norm_apply_le (x - z) i
  · have hr := msh_pos k
    have h0 : 0 < ‖y‖ := by linarith
    refine ⟨lipschitzWith_one_norm, ‖y‖⁻¹ • y, by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ h0.ne'], fun s hs => ?_⟩
    have e : y + s • ‖y‖⁻¹ • y = ((‖y‖ + s) * ‖y‖⁻¹) • y := by
      rw [add_mul, mul_inv_cancel₀ h0.ne', add_smul, one_smul, smul_smul]
    simp only
    rw [e, norm_smul, norm_mul, norm_inv, norm_norm, inv_mul_cancel_right₀ h0.ne', Real.norm_of_nonneg (by linarith [(abs_le.1 hs).1])]

end ChargeContinuity.D2
