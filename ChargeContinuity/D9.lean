import ChargeContinuity.D9End
import ChargeContinuity.B3
import ChargeContinuity.B5Main
import ChargeContinuity.B6Main
import ChargeContinuity.B7

/-!
# `StD9` (trials): `main : Skel.StD9 d` from the statements of `StD7`, `StD8`

`J ≍ v⁻²` separated balls `B(o_l, 2^{-k})` in `B(z₀,r₀)`. For each frame `O` the fields of the trials have the law of the field pinned by `η` (`transfer_trial`), so one trial succeeds with probability `≥ c(v/4)²` (`DSeam.stD7d`), and by Lemma 1.2 (`success`) all fail with a small probability only.
The other data hold for all trials at once by a union bound over `StD7`(a), `StD8` with `N ≍ J`; `e^{CN}` is in `𝒯`. The pins `|m| ≤ M(k+1)` give the units and the heights.
`Φ(x) = B x exp(B W(x))`, `W` a polynomial which bounds `J + 1`, `k + 1`, `2^k` and `N`.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory TopologicalSpace Set Filter Topology
open PositiveQMetric StrongConfluence
open NonposCharge (Setup)
open ChargeContinuity.Skel
open scoped Distributions ENNReal NNReal

namespace ChargeContinuity.D9
variable {d : ℕ} [NeZero d]

/-- **`StD9`.** Uses: `StD7` (a), (b), and `StD8`. -/
theorem main (hd : 2 ≤ d) (hD7 : StD7 d) (hD8 : StD8 d) : StD9 d := by
  intro K
  obtain ⟨p0a, p1a, hp0a, hp1a, H7⟩ := hD7 K
  obtain ⟨p0b, p1b, hp0b, hp1b, H8⟩ := hD8 K
  obtain ⟨p0c, p1c, hp0c, hp1c, Hd⟩ := DSeam.stD7d hD7 K
  refine ⟨min p0a (min p0b p0c), min p1a (min p1b p1c), lt_min hp0a (lt_min hp0b hp0c), lt_min hp1a (lt_min hp1b hp1c), fun a b Λ => ?_⟩
  obtain ⟨ba, hba, H7⟩ := H7 a b Λ
  obtain ⟨bb, hbb, H8⟩ := H8 a b Λ
  obtain ⟨bc, hbc, Hd⟩ := Hd a b Λ
  refine ⟨max ba (max bb bc), lt_max_of_lt_left hba, fun w Pw p η hw χ D β θ R hW hΛ hcal => ?_⟩
  obtain ⟨C₇, c₇, hC₇, hc₇, H7⟩ := H7 w Pw p η (isCal_mono hw (le_max_left _ _)) χ D β θ R (hW.mono (min_le_left _ _) (min_le_left _ _)) hΛ
  obtain ⟨δ, hδ, hδ1, H8⟩ := H8 w Pw p η (isCal_mono hw ((le_max_left _ _).trans (le_max_right _ _))) χ D β θ R (hW.mono ((min_le_right _ _).trans (min_le_left _ _)) ((min_le_right _ _).trans (min_le_left _ _))) hΛ
  obtain ⟨c, hc, Hd⟩ := Hd w Pw p η (isCal_mono hw ((le_max_right _ _).trans (le_max_right _ _))) χ D β θ R (hW.mono ((min_le_right _ _).trans (min_le_right _ _)) ((min_le_right _ _).trans (min_le_right _ _))) hΛ hcal
  have hB5 : StB5 d K := B5.main (B3.main K)
  have hB7 : StB7 d K := B7.main hB5 (B6.main hB5)
  have ha := hW.pos
  have hab := hW.le
  have hb : 0 < b := ha.trans_le hab
  have haI : a ∈ Icc a b := left_mem_Icc.2 hab
  have hΛ0 : 0 ≤ Λ := (abs_nonneg _).trans (hΛ a haI)
  obtain ⟨Lq, hLq, hlip⟩ := P4.chg_lip hd hB7 hW.fam ha hab
  have hχL := (hB7 hd χ D hW.fam).1
  refine ⟨δ / 2, half_pos hδ, by linarith, fun ν φ z₀ r₀ hr₀ 𝒪 p' hp' => ?_⟩
  obtain ⟨C₈, hC₈, Hg⟩ := exists_good hC₇ hc₇ (fun S t ht => (H7 S t ht).1) H8 𝒪
  obtain ⟨M, hM, Hm⟩ := pin_tail (K := K) hd ν η 𝒪 (‖z₀‖ + r₀) (show 0 < p' / 4 by positivity)
  obtain ⟨C₀, hC₀, h12⟩ := Sep.lemma12_balls (d := d) (by omega)
  obtain ⟨G, hG, hball⟩ := exists_balls hC₀ hr₀ z₀
  obtain ⟨Ω₀, _, _, P₀, _, S₀, -⟩ := A2.exists_noise hd K
  -- the constants
  have hC₈0 : 0 < C₈ := by linarith
  have hM0 : 0 ≤ M := by linarith
  have hn0 : (0 : ℝ) ≤ 𝒪.card := Nat.cast_nonneg _
  have hp₂ : 0 < p' / (4 * (𝒪.card + 1)) := by positivity
  have t1 : 0 ≤ 2 * Lq / δ := by positivity
  have t2 : 0 ≤ √(2 * (d : ℝ)) := Real.sqrt_nonneg _
  have t3 : 0 ≤ b * M := by positivity
  have t4 : 0 ≤ Λ / a := by positivity
  obtain ⟨B, hB1, hB2, hB3, hB4, hB5⟩ : ∃ B : ℝ, 10 ≤ B ∧ 2 * Lq / δ ≤ B ∧ √(2 * d) + M ≤ B ∧ Λ + b * M ≤ B ∧ Λ / a + 1 + M ≤ B :=
    ⟨10 + 2 * Lq / δ + √(2 * d) + M + Λ + b * M + Λ / a + 1, by linarith, by linarith, by linarith, by linarith, by linarith⟩
  obtain ⟨Φ, hΦ, hnum⟩ := exists_Phi (C := C₈) (n := 𝒪.card) (p := p') (G := G) (L := |Real.log (1 / (p' / (4 * (𝒪.card + 1))))|) (c := c) (B := B) hC₈ hn0 hp' hG (abs_nonneg _) hc (by linarith)
  refine ⟨Φ, hΦ, fun v hv hv1 => ?_⟩
  obtain ⟨J, hJ1, hJ2, hnum⟩ := hnum v hv hv1
  obtain ⟨k, o, hk, ho1, ho2⟩ := hball J
  obtain ⟨hk2, hBig⟩ := hnum k hk
  have hF0 : 0 < Φ (1 / v) := hΦ.pos (by rw [le_div_iff₀ hv]; linarith)
  refine ⟨J, k, o, hJ2, ?_, ho1, fun l l' hl => ?_, fun {Ω _ P} S s hs t ht hst => ?_⟩
  · rw [one_div]; exact inv_le_of_inv_le₀ (msh_pos k) hk2
  · refine Metric.closedBall_disjoint_closedBall ?_
    rw [dist_eq_norm]
    refine lt_of_lt_of_le ?_ (ho2 l l' hl)
    have h1 : 0 ≤ C₀ * √J := by positivity
    nlinarith [msh_pos k]
  have hstF : |s - t| * Φ (1 / v) ≤ 1 := (le_div_iff₀ hF0).1 hst
  have hon : ∀ l, o l ∈ Metric.closedBall (0 : Space d) (‖z₀‖ + r₀) := fun l => by
    have h1 := ho1 l (Metric.mem_closedBall_self (msh_pos k).le)
    rw [Metric.mem_ball, dist_eq_norm] at h1
    rw [mem_closedBall_zero_iff]
    calc ‖o l‖ = ‖z₀ + (o l - z₀)‖ := by congr 1; abel
      _ ≤ ‖z₀‖ + r₀ := (norm_add_le _ _).trans (by linarith)
  have hs0 := ha.trans_le hs.1
  have ht0 := ha.trans_le ht.1
  -- the three events
  have ev1 : Off P (p' / 4) fun ω => ∀ O ∈ 𝒪, ∃ l, Zt (D s (pinF η (rotF O (nf S ν ω)) (o l) (msh k))).toExtMetric w Pw ≤ ENNReal.ofReal (1 + v / 4) * Zt (D t (pinF η (rotF O (nf S ν ω)) (o l) (msh k))).toExtMetric w Pw := by
    refine (off_finset 𝒪 (p := p' / (4 * (𝒪.card + 1))) fun O _ => ?_).le ?_
    · have h1 := Hd S₀ s hs t ht (v / 4) (by positivity) (by linarith)
      have h2 : c * (v / 4) ^ 2 ≤ 1 := by
        have := S₀.isProbabilityMeasure
        have h3 := h1.trans prob_le_one
        rwa [ENNReal.ofReal_le_one] at h3
      exact success hd h12 (hW.fam s hs0) (hW.fam t ht0) hw.weight.smooth.continuousOn Pw _ hw.pin S₀ h2 h1 hp₂ ((le_abs_self _).trans hJ1) S ν O o (msh_pos k) ho2
    · rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith
  have hy1 : 1 ≤ 8 * C₈ * (𝒪.card * J + 1) / p' + 1 := by
    have : 0 ≤ 8 * C₈ * (𝒪.card * J + 1) / p' := by positivity
    linarith
  refine trials hd ha hδ hδ1 (by positivity) hM0 t2 hv hC₈0 hp' hΛ hLq.le hlip hs ht (hχL t s ht0 hs0) hBig hstF hB1 hB2 hB3 hB4 hB5 𝒪 S₀ (fun O hO u hu => ?_) rfl S ν o hon ev1 (Hm S k)
  have h1 := Hg O hO S₀ u hu (C₈ * (8 * C₈ * (𝒪.card * J + 1) / p' + 1)) (one_le_mul_of_one_le_of_one_le hC₈ hy1)
  rwa [mul_div_cancel_left₀ _ hC₈0.ne'] at h1

end ChargeContinuity.D9
