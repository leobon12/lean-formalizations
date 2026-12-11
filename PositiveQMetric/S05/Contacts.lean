import PositiveQMetric.S05.Envelope
import PositiveQMetric.S05.Inputs

/-!
# One contact subsequence for both point envelopes

SV-05.3, Lemma 5.1 and equation (5.4), paper text lines 1196–1222
(PDF p. 23). The selected contacts are shared by both limits. Inputs are
exact numerical assertions of Lemmas 4.1–4.2 and 4.5; no point-exponent
limit or equality of point and annular exponents is assumed.
-/

set_option autoImplicit false
noncomputable section
open Filter Topology

namespace PositiveQMetric

/-- Uniform minimizer control applies after any sequence of depths tending
to infinity, with no monotonicity assumption on the selected minimizers. -/
theorem minimizing_depth_gap_tendsto_zero {c : ℕ → ℝ} (hc : ∀ n, 0 < c n)
    {chi eta : ℝ} (heta : 0 < eta)
    (hrate : Tendsto (fun n : ℕ => Real.log (c n) / ((n : ℝ) * Real.log 2))
      atTop (𝓝 (-chi)))
    {N J : ℕ → ℕ} (hN : Tendsto N atTop atTop) (hJN : ∀ a, J a ≤ N a)
    (hmin : ∀ a, crossingEnvelope c (chi - eta) (N a) =
      c (J a) * pow2 (-(chi - eta) * (N a - J a : ℕ))) :
    Tendsto (fun a => ((N a : ℝ) - J a) / N a) atTop (𝓝 0) := by
  have he : Tendsto (fun n : ℕ =>
      (Real.log (c n) / Real.log 2 + chi * n) / n) atTop (𝓝 0) := by
    have h := hrate.add_const chi
    simp only [neg_add_cancel] at h
    apply h.congr'
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
    have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    field_simp
  have hp := ((prefixAbs_div_tendsto_zero he).const_mul (2 / eta)).comp hN
  simp only [mul_zero] at hp
  apply squeeze_zero'
    (Eventually.of_forall fun a => div_nonneg
      (sub_nonneg.mpr (Nat.cast_le.mpr (hJN a))) (Nat.cast_nonneg _)) _ hp
  apply Eventually.of_forall
  intro a
  have h := div_le_div_of_nonneg_right
    (crossingEnvelope_minimizer_gap_le hc chi heta (hJN a) (hmin a))
    (Nat.cast_nonneg (N a) : (0 : ℝ) ≤ N a)
  change ((N a : ℝ) - J a) / N a ≤
    (2 / eta) * (prefixAbs (fun i => Real.log (c i) / Real.log 2 + chi * i) (N a) / N a)
  calc
    _ ≤ 2 * prefixAbs (fun i => Real.log (c i) / Real.log 2 + chi * i) (N a) /
        eta / N a := h
    _ = _ := by ring

theorem minimizing_depth_tendsto_atTop {N J : ℕ → ℕ}
    (hN : Tendsto N atTop atTop) (hJN : ∀ a, J a ≤ N a)
    (hgap : Tendsto (fun a => ((N a : ℝ) - J a) / N a) atTop (𝓝 0)) :
    Tendsto J atTop atTop := by
  apply tendsto_atTop.2
  intro K
  filter_upwards [hgap.eventually_lt_const (by norm_num : (0 : ℝ) < 1 / 2),
    hN.eventually (eventually_ge_atTop (2 * K + 1))] with a hsmall hlarge
  have hn : (0 : ℝ) < N a := Nat.cast_pos.mpr (by omega)
  have hh := (div_lt_iff₀ hn).mp hsmall
  have hKr : (2 : ℝ) * K + 1 ≤ N a := by exact_mod_cast hlarge
  have : (K : ℝ) ≤ J a := by linarith
  exact_mod_cast this

/-- The square-root cutoff-shift error of (4.6) is sublinear along any
nearby pair of depths. -/
theorem point_log_shift_div_tendsto_zero {b : ℕ → ℝ}
    (hslow : PointQuantileSlowChangeInput b) {N J : ℕ → ℕ}
    (hN : Tendsto N atTop atTop) (hJN : ∀ a, J a ≤ N a)
    (hgap : Tendsto (fun a => ((N a : ℝ) - J a) / N a) atTop (𝓝 0)) :
    Tendsto (fun a => (Real.log (b (N a)) - Real.log (b (J a))) / N a)
      atTop (𝓝 0) := by
  obtain ⟨C, hC, hslow⟩ := hslow
  have hi := (tendsto_const_div_atTop_nhds_zero_nat (1 : ℝ)).comp hN
  have ht := (hgap.mul (hi.const_add 1)).sqrt.const_mul C
  simp only [add_zero, zero_mul, Real.sqrt_zero, mul_zero] at ht
  apply squeeze_zero_norm' (a := fun a =>
    C * Real.sqrt ((((N a : ℝ) - J a) / N a) * (1 + 1 / N a)))
  · filter_upwards [hN.eventually (eventually_ge_atTop (1 : ℕ))] with a ha
    have hn : (0 : ℝ) < N a := Nat.cast_pos.mpr (by omega)
    have hbound : |Real.log (b (N a)) - Real.log (b (J a))| ≤
        C * Real.sqrt (((N a : ℝ) - J a) * ((N a : ℝ) + 1)) := by
      rcases (hJN a).eq_or_lt with h | h
      · rw [h]
        simp
      · simpa only [Nat.cast_sub (hJN a)] using hslow (J a) (N a) h
    have hs : Real.sqrt ((((N a : ℝ) - J a) / N a) * (1 + 1 / N a)) =
        Real.sqrt (((N a : ℝ) - J a) * ((N a : ℝ) + 1)) / N a := by
      have he : (((N a : ℝ) - J a) / N a) * (1 + 1 / N a) =
          (((N a : ℝ) - J a) * ((N a : ℝ) + 1)) / (N a : ℝ) ^ 2 := by
        field_simp
      rw [he, Real.sqrt_div' _ (sq_nonneg _), Real.sqrt_sq_eq_abs, abs_of_pos hn]
    rw [Real.norm_eq_abs, abs_div, abs_of_pos hn, hs, ← mul_div_assoc]
    exact div_le_div_of_nonneg_right hbound hn.le
  · exact ht

/-- Transfer the point logarithmic rate from the limsup-realizing depths
to the nearby minimizing depths, with their own denominators. -/
theorem point_rate_at_nearby_depths {b : ℕ → ℝ}
    (hslow : PointQuantileSlowChangeInput b) {N J : ℕ → ℕ}
    (hN : Tendsto N atTop atTop) (hJN : ∀ a, J a ≤ N a)
    (hgap : Tendsto (fun a => ((N a : ℝ) - J a) / N a) atTop (𝓝 0))
    {l : ℝ} (hb : Tendsto (fun a => Real.log (b (N a)) /
      ((N a : ℝ) * Real.log 2)) atTop (𝓝 l)) :
    Tendsto (fun a => Real.log (b (J a)) / ((J a : ℝ) * Real.log 2))
      atTop (𝓝 l) := by
  have hd := (point_log_shift_div_tendsto_zero hslow hN hJN hgap).div_const (Real.log 2)
  simp only [zero_div] at hd
  have hr : Tendsto (fun a => (J a : ℝ) / N a) atTop (𝓝 (1 : ℝ)) := by
    have h := (tendsto_const_nhds (x := (1 : ℝ))).sub hgap
    simp only [sub_zero] at h
    apply h.congr'
    filter_upwards [hN.eventually (eventually_ge_atTop (1 : ℕ))] with a ha
    have hn : (N a : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    field_simp
    ring
  have h := (hb.sub hd).div hr (by norm_num : (1 : ℝ) ≠ 0)
  simp only [sub_zero, div_one] at h
  apply h.congr'
  filter_upwards [hN.eventually (eventually_ge_atTop (1 : ℕ)),
    (minimizing_depth_tendsto_atTop hN hJN hgap).eventually
      (eventually_ge_atTop (1 : ℕ))] with a ha hja
  have hn : (N a : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hj : (J a : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  change (Real.log (b (N a)) / ((N a : ℝ) * Real.log 2) -
    (Real.log (b (N a)) - Real.log (b (J a))) / N a / Real.log 2) /
    ((J a : ℝ) / N a) = Real.log (b (J a)) / ((J a : ℝ) * Real.log 2)
  field_simp [hn, hj, ne_of_gt (Real.log_pos (show (1 : ℝ) < 2 by norm_num))]
  ring

/-- SV-05.3: one strictly increasing contact subsequence realizes both
upper point rates. `pointMomentEnvelope` is the original (4.11) envelope. -/
theorem exists_joint_contact_subsequence {c b A : ℕ → ℝ}
    (hc : ∀ n, 0 < c n) (hb : ∀ n, 0 < b n) (hA : ∀ n, 0 < A n)
    {chiA chiP eta etaP p q : ℝ} (heta : 0 < eta) (hetaP : 0 < etaP)
    (_hp : 0 < p) (hq : q < 1)
    (hcrate : Tendsto (fun n : ℕ => Real.log (c n) / ((n : ℝ) * Real.log 2))
      atTop (𝓝 (-chiA)))
    (hupper : UpperPointRateInput b chiP) (hslow : PointQuantileSlowChangeInput b)
    (hmoment : PointMomentGrowthInput b A chiP p q) :
    ∃ N : ℕ → ℕ, StrictMono N ∧
      (∀ a, crossingEnvelope c (chiA - eta) (N a) = c (N a)) ∧
      Tendsto (fun a => Real.log (b (N a)) / ((N a : ℝ) * Real.log 2))
        atTop (𝓝 (-chiP)) ∧
      Tendsto (fun a => Real.log (pointMomentEnvelope A chiP etaP (N a)) /
        ((N a : ℝ) * Real.log 2)) atTop (𝓝 (-chiP)) := by
  obtain ⟨D, hD⟩ := hupper.1
  let f := fun n : ℕ => Real.log (b n) / ((n : ℝ) * Real.log 2)
  have hbound : IsBoundedUnder (· ≤ ·) atTop f :=
    isBoundedUnder_of_eventually_le (Eventually.of_forall fun n : ℕ => (abs_le.mp (hD n)).2)
  have hcobound : IsCoboundedUnder (· ≤ ·) atTop f :=
    (show IsBoundedUnder (· ≥ ·) atTop f from
      isBoundedUnder_of_eventually_ge
        (Eventually.of_forall fun n : ℕ => (abs_le.mp (hD n)).1)).isCobounded_le
  obtain ⟨N, hbN, hN⟩ := exists_seq_tendsto_limsup hcobound hbound
  rw [show limsup f atTop = -chiP from hupper.2] at hbN
  choose J hJN hmin using fun a => crossingEnvelope_attained c (chiA - eta) (N a)
  have hgap := minimizing_depth_gap_tendsto_zero hc heta hcrate hN hJN hmin
  have hJ := minimizing_depth_tendsto_atTop hN hJN hgap
  have hbJ := point_rate_at_nearby_depths hslow hN hJN hgap hbN
  have hBpos := pointMomentEnvelope_pos A chiP etaP hA
  have hlog2 : 0 < Real.log (2 : ℝ) := Real.log_pos one_lt_two
  have hB : Tendsto (fun a => Real.log (pointMomentEnvelope A chiP etaP (J a)) /
      ((J a : ℝ) * Real.log 2)) atTop (𝓝 (-chiP)) := by
    apply tendsto_order.mpr
    constructor
    · intro x hx
      let v : ℝ := (1 - q) ^ (1 / p)
      have hv : 0 < v := Real.rpow_pos_of_pos (by linarith) _
      have ht := hbJ.add (((tendsto_const_div_atTop_nhds_zero_nat
        (Real.log v / Real.log 2)).comp hJ))
      simp only [add_zero] at ht
      filter_upwards [ht.eventually_const_lt hx,
        hJ.eventually (eventually_ge_atTop (1 : ℕ))] with a ha hja
      have hj0 : (0 : ℝ) < J a := Nat.cast_pos.mpr (by omega)
      have hlow := (hmoment.1 (J a)).trans (le_pointMomentEnvelope A chiP etaP (J a))
      have hlog := Real.log_le_log (mul_pos hv (hb _)) hlow
      rw [Real.log_mul hv.ne' (hb _).ne'] at hlog
      apply ha.trans_le
      have hd := div_le_div_of_nonneg_right hlog (mul_pos hj0 hlog2).le
      convert hd using 1 <;> simp only [Function.comp_apply] <;> ring
    · intro x hx
      obtain ⟨C, hC, hbound⟩ := hmoment.2 ((x + chiP) / 2) (by linarith)
      have hBbound := pointMomentEnvelope_exponentialBound A chiP etaP
        ((x + chiP) / 2) C hC.le (by linarith) hbound
      have ht := ((tendsto_const_div_atTop_nhds_zero_nat
        (Real.log C / Real.log 2)).comp hJ).add_const (-chiP + (x + chiP) / 2)
      simp only [zero_add] at ht
      filter_upwards [ht.eventually_lt_const (by linarith : -chiP + (x + chiP) / 2 < x),
        hJ.eventually (eventually_ge_atTop (1 : ℕ))] with a ha hja
      have hj0 : (0 : ℝ) < J a := Nat.cast_pos.mpr (by omega)
      have hlog := Real.log_le_log (hBpos (J a)) (hBbound (J a))
      rw [Real.log_mul hC.ne' (Real.rpow_pos_of_pos (by norm_num) _).ne',
        Real.log_rpow (by norm_num : (0 : ℝ) < 2)] at hlog
      apply lt_of_le_of_lt _ ha
      have hd := div_le_div_of_nonneg_right hlog (mul_pos hj0 hlog2).le
      convert hd using 1 <;> simp only [Function.comp_apply] <;>
        field_simp [hj0.ne', hlog2.ne'] <;> ring
  obtain ⟨s, hs, hJs⟩ := strictMono_subseq_of_tendsto_atTop hJ
  refine ⟨J ∘ s, hJs, fun a => minimizing_index_is_contact (hJN (s a)) (hmin (s a)),
    hbJ.comp hs.tendsto_atTop, hB.comp hs.tendsto_atTop⟩

end PositiveQMetric

#print axioms PositiveQMetric.point_log_shift_div_tendsto_zero
#print axioms PositiveQMetric.point_rate_at_nearby_depths
#print axioms PositiveQMetric.exists_joint_contact_subsequence
