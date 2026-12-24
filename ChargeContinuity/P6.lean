import ChargeContinuity.P6Det
import ChargeContinuity.P6Num

/-!
# Amplification with free end points

`main : StP6 K` from the statements of `StP2`, `StP4`, `StP5`, and of `StD1` and `StB7` (`StD1`(b) gives the join at the end of (5.8), `StD1`(a) the lower bound which `StA6` needs; `StB7`(a) bounds `χ` on `[a,b]`, which `StD1` asks).
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory TopologicalSpace Set Filter Topology
open PositiveQMetric StrongConfluence
open NonposCharge (Setup intDist intSetDist)
open ChargeContinuity.Skel
open scoped Distributions ENNReal NNReal

namespace ChargeContinuity.P6

/-- the fixed numbers exist -/
theorem exists_num {W δ₀ C₁₀ c₂ F2 CL FL c₁ : ℝ} (C₁₃ C₁₁ : ℝ) (hW : 1 ≤ W) (hδ : 0 < δ₀) (hδ1 : δ₀ ≤ 1) (hC : 0 < C₁₀) (hc₂ : 0 < c₂) (hF2 : 0 ≤ F2) (hCL : 0 < CL) (hFL : 0 ≤ FL) (hc₁ : 0 < c₁) (hc₁1 : c₁ ≤ 1) :
    ∃ (κ : ℝ) (Lg Q : ℕ), Num W δ₀ C₁₀ c₂ F2 CL FL c₁ κ C₁₃ Lg Q ∧ C₁₁ ≤ Q := by
  have hκ : 0 < min (c₂ * δ₀) (c₁ * δ₀ / 2) := by positivity
  set κ := min (c₂ * δ₀) (c₁ * δ₀ / 2)
  have ev : ∀ c x : ℝ, 0 < c → ∀ᶠ n : ℕ in atTop, x ≤ c * n := fun c x hc => (tendsto_natCast_atTop_atTop.const_mul_atTop hc).eventually_ge_atTop x
  obtain ⟨Lg, h1, h2⟩ := ((eventually_ge_atTop 1).and (ev κ (C₁₃ + 1) hκ)).exists
  obtain ⟨Q, q1, q2, q3, q4, q5, q6⟩ := ((eventually_ge_atTop 1).and ((ev κ (W * (3 + C₁₀) + C₁₀ + F2 + 1) hκ).and ((ev 1 (CL * (1 + C₁₀) + FL + 2) one_pos).and
    ((ev 1 (2 * C₁₀ + 8) one_pos).and ((ev κ (W * (2 + C₁₀) + 2 * CL + 2) hκ).and (ev 1 C₁₁ one_pos)))))).exists
  rw [one_mul] at q3 q4 q6
  exact ⟨κ, Lg, Q, ⟨hW, hδ, hδ1, hC, hCL, hF2, hFL, hc₁1, hκ, min_le_left _ _, min_le_right _ _, h1, h2, q1, q2, q3, q4, q5⟩, q6⟩

variable {d : ℕ} [NeZero d]

/-- **`StP6`.** -/
theorem main (hd : 2 ≤ d) (K : NoiseKernel d) (hP2 : StP2 K) (hP4 : StP4 K) (hP5 : StP5 K) (hD1 : StD1 d) (hB7 : StB7 d K) : StP6 K := by
  obtain ⟨p0, p1, hp0, hp1, h2⟩ := hP2
  obtain ⟨p0', p1', hp0', hp1', h4⟩ := hP4
  obtain ⟨p0'', p1'', hp0'', hp1'', h5⟩ := hP5
  obtain ⟨q0, q1, hq0, hq1, hL⟩ := loc hd hD1 hB7
  refine ⟨min (min p0 p0') (min p0'' q0), min (min p1 p1') (min p1'' q1), by positivity, by positivity, fun χ D a b β θ R hw => ?_⟩
  have h2 := h2 χ D a b β θ R (hw.mono ((min_le_left _ _).trans (min_le_left _ _)) ((min_le_left _ _).trans (min_le_left _ _)))
  obtain ⟨b4, hb4, h4⟩ := h4 χ D a b β θ R (hw.mono ((min_le_left _ _).trans (min_le_right _ _)) ((min_le_left _ _).trans (min_le_right _ _)))
  obtain ⟨A, pS, MS, b5, hA, hpS, hpS1, hMS, hb5, h5⟩ := h5 χ D a b β θ R (hw.mono ((min_le_right _ _).trans (min_le_left _ _)) ((min_le_right _ _).trans (min_le_left _ _)))
  obtain ⟨bL, c₁, hbL, hc₁, hc₁1, hL⟩ := hL χ D a b β θ R (hw.mono ((min_le_right _ _).trans (min_le_right _ _)) ((min_le_right _ _).trans (min_le_right _ _)))
  refine ⟨pS, MS, max b4 (max b5 bL), hpS, hpS1, hMS, lt_max_of_lt_left hb4, fun C₀ hC₀ U w p Pl Kc hU hp => ?_⟩
  have hp4 : b4 < p := (le_max_left _ _).trans_lt hp
  have hp5 : b5 < p := ((le_max_left _ _).trans (le_max_right _ _)).trans_lt hp
  have hpL : bL < p := ((le_max_right _ _).trans (le_max_right _ _)).trans_lt hp
  obtain ⟨hUo, hUb⟩ := A6.isDom_isOpen hU.dom
  obtain ⟨ρ, hρ, hUρ⟩ : ∃ ρ : ℝ, 0 < ρ ∧ U ⊆ Metric.closedBall 0 ρ := by
    obtain ⟨r, hr⟩ := hUb.subset_closedBall (0 : Space d)
    exact ⟨max r 1, lt_max_of_lt_right one_pos, hr.trans (Metric.closedBall_subset_closedBall (le_max_left _ _))⟩
  obtain ⟨W, hW1, hW⟩ := exists_wbound hUo hUb hU.weight (hbL.trans hpL)
  obtain ⟨C2, c2, Φ2, K2, k2, hC2, hc2, hΦ2, hK2, hk2, h2⟩ := h2 (pinA d) ρ hρ
  obtain ⟨δ₀, C₁₀, K4, k4, hδ, hδ1, hC₁₀, hK4, hk4, h4⟩ := h4 (pinA d) U w p Pl Kc hU hp4
  obtain ⟨cS, C₁₁, C₁₃, K5, k5, hcS, hcS1, hC₁₁, hC₁₃, hK5, hk5, h5⟩ := h5 C₀ hC₀ U w p Pl Kc hU hp5
  obtain ⟨CL, kL, ΦL, hCL, hkL, hΦL, hL⟩ := hL (pinA d) ρ hρ
  have hδ' : 1 ≤ 1 / δ₀ := one_le_one_div hδ hδ1
  obtain ⟨κ, Lg, Q, hnum, hQ11⟩ := exists_num C₁₃ C₁₁ hW1 hδ hδ1 hC₁₀ hc2 (hΦ2.pos hδ').le hCL (hΦL.pos hδ').le hc₁ hc₁1
  have hκ := hnum.κ_pos
  have hcS' : 0 < 12 / cS := by positivity
  obtain ⟨Λ, Φ, hΛ, hΦ, hdep⟩ := exists_depth (Y := 12 * C2 / cS + 1 + 12 / cS + K5 + 6) hnum.Q_one hnum.Lg_one (by linarith : 0 ≤ C2) hcS hcS1 (by linarith)
  -- the rate `k` of the probabilities, the final `c`
  obtain ⟨k, hk, kL', k4', k2', k5'⟩ : ∃ k : ℝ, 0 < k ∧ k ≤ kL ∧ k ≤ k4 ∧ k ≤ k2 ∧ k ≤ k5 / 2 :=
    ⟨min (min kL k4) (min k2 (k5 / 2)), by positivity, (min_le_left _ _).trans (min_le_left _ _), (min_le_left _ _).trans (min_le_right _ _), (min_le_right _ _).trans (min_le_left _ _), (min_le_right _ _).trans (min_le_right _ _)⟩
  obtain ⟨c, hc, cc2, cc4, cc5, cck, ccκ, cch⟩ : ∃ c : ℝ, 0 < c ∧ c ≤ c2 ∧ c ≤ k4 ∧ c ≤ k5 ∧ c ≤ k ∧ c ≤ κ ∧ c ≤ 1 / 2 :=
    ⟨min (min c2 (min k4 k5)) (min k (min κ (1 / 2))), by positivity, (min_le_left _ _).trans (min_le_left _ _), (min_le_left _ _).trans ((min_le_right _ _).trans (min_le_left _ _)),
      (min_le_left _ _).trans ((min_le_right _ _).trans (min_le_right _ _)), (min_le_right _ _).trans (min_le_left _ _), (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)),
      (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))⟩
  refine ⟨Λ, Φ, CL + CL + K4 + K2 + 4 * K5 / k5, c, hΛ, hΦ, by positivity, hc, fun t ht s hs ε b' hε hε4 hb' hb'C hH n hn hts Ω _ μ S g hg => ?_⟩
  have hx1 : 1 ≤ 1 / ε := one_le_one_div hε (by linarith)
  obtain ⟨N, J, hN1, hN2, hJ, hJN, hYN⟩ := hdep (1 / ε) hx1 n hn
  rw [one_div_one_div] at hJ
  obtain ⟨n3, hNε, hlog⟩ := large_N (by linarith : 0 ≤ C2) hcS hK5 hε hε4 hYN
  have hN0 : (0 : ℝ) < N := by linarith
  have hNnat : 1 ≤ N := by exact_mod_cast (by linarith : (1 : ℝ) ≤ N)
  obtain ⟨hdepn, hdepN, hNn⟩ := depths hnum.Q_one hnum.Lg_one hN2
  have htsm : ∀ i ≤ J, |t - s| * ((Q * N * Lg ^ i : ℕ) : ℝ) ≤ c * ε := fun i hi => (mul_le_mul_of_nonneg_left (hdepn i hi) (abs_nonneg _)).trans hts
  have hcε : c * ε ≤ c := mul_le_of_le_one_right hc.le (by linarith)
  have hts1 : |t - s| ≤ k4 := by
    have h1 : |t - s| * 1 ≤ |t - s| * ((Q * N * Lg ^ 0 : ℕ) : ℝ) := mul_le_mul_of_nonneg_left (le_trans (by linarith) (hNn 0)) (abs_nonneg _)
    rw [mul_one] at h1
    exact ((h1.trans (htsm 0 (Nat.zero_le _))).trans hcε).trans cc4
  -- the events
  have eD := hL S g hg t ht N (by linarith)
  have eE := hL S g hg s hs N (by linarith)
  have e4 := h4 S g hg t ht s hs hts1 N
  have e2 := h2 S g hg t ht s hs (Q * N * Lg ^ J) (((htsm J le_rfl).trans hcε).trans cc2)
  have e5 : ∀ i : Fin J, Off μ (K5 * Real.exp (-(k5 * ((Q * N * Lg ^ (i : ℕ) : ℕ) : ℝ))) + K5 * Real.exp (-(k5 * N))) fun ω => Ev5 (D t (g ω)).toExtMetric (D s (g ω)).toExtMetric U Kc w A cS C₁₃ b' ε N (Q * N * Lg ^ (i : ℕ)) := fun i =>
    h5 t ht s hs ε b' hε hε4 hb' hb'C hH N (Q * N * Lg ^ (i : ℕ)) hlog ((mul_le_mul_of_nonneg_right hQ11 hN0.le).trans (hdepN i)) ((htsm i i.2.le).trans (mul_le_mul_of_nonneg_right cc5 hε.le)) S g hg
  have e5 := Off.all e5 (fun i => by positivity) (hasSum_fintype _).summable
  have hall := ((((eD.and eE (by positivity) (by positivity)).and e4 (by positivity) (by positivity)).and e2 (by positivity) (by positivity)).and e5 (by positivity) (tsum_nonneg fun i => by positivity))
  refine (Off.of_ae hall ?_).le ?_
  · filter_upwards [ae_reg_work hd hw.fam (hw.pos_of_mem ht) hg, ae_reg_work hd hw.fam (hw.pos_of_mem hs) hg] with ω rD rE
    rintro ⟨⟨⟨⟨lD, lE⟩, l4⟩, l2⟩, l5⟩ x hx y hy hxy
    have hstd : ∀ {M : ExtMetric (Space d)} {q : ℝ}, Tkt.Reg M → LocP M (pinA d) (g ω) q bL c₁ ρ CL N ΦL → A6.Std M U w p Pl (Real.exp (-(CL * N))) bL := fun r l =>
      A6.Std.of_dom hU.dom hU.weight hbL.le hpL r (Real.exp_pos _) (l.low.mono hUρ)
    obtain ⟨x', hx', y', hy', h1, h2⟩ := det (φ := pinA d) (g := g ω) (qt := chg χ t) (qs := chg χ s) (J := J) hnum (hstd rD lD) (hstd rE lE) hU.subset hUρ hW hA hb' hε (by linarith) hcS hcS1 hNnat hNε hJ lE l2 l4 (fun i hi => l5 ⟨i, hi⟩) x hx y hy
      (hxy.trans (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 hN1)))
    refine ⟨x', hx', y', hy', h1.trans ?_, h2.trans (add_le_add le_rfl (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 (neg_le_neg ?_))))⟩
    · have h3 : c * (n / Λ (1 / ε)) ≤ 1 / 2 * N := mul_le_mul cch hN1 (div_nonneg (Nat.cast_nonneg _) (hΛ.pos hx1).le) (by norm_num)
      calc 4 * Real.exp (-(N : ℝ)) ≤ Real.exp (N / 2) * Real.exp (-(N : ℝ)) := by gcongr; linarith [Real.add_one_le_exp ((N : ℝ) / 2)]
        _ ≤ _ := by rw [← Real.exp_add]; exact Real.exp_le_exp.2 (by linarith)
    · exact mul_le_mul ccκ hN1 (div_nonneg (Nat.cast_nonneg _) (hΛ.pos hx1).le) hκ.le
  · refine (total hCL hK4 hK2 hK5 hk hk5 kL' k4' k2' k5' hN0.le (by exact_mod_cast hJN) (hNn J) fun i => hNn i).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    exact Real.exp_le_exp.2 (neg_le_neg (mul_le_mul cck hN1 (div_nonneg (Nat.cast_nonneg _) (hΛ.pos hx1).le) hk.le))

end ChargeContinuity.P6
