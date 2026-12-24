import ChargeContinuity.S5
import ChargeContinuity.C11Law
import ChargeContinuity.B3Law
import ChargeContinuity.SkelSTpl
import ChargeContinuity.D7Meas
import ChargeContinuity.A4u
import ChargeContinuity.A3Shift
import ChargeContinuity.B9Prob

/-!
# `StS6a`, part 1: from `h` to `X` for one realization; sample points of the chaos are regular

* `le_TX`, `intDist_le`: `D_s^X = e^{-sG}·D_s^h`; so `T_X(D_s^X) ≥ e^{-bM} m` if `M_s ≥ m` at distance `≥ 1`, and `D_s^X(x,y;B̄(0,L)) ≤ e^{bM} M_s(x,y)`, with `M = sup |G|`.
* `ae_X`: this form of `D_s^X`, for all `s` of a countable set at once.
* `ae_avg`: `|h_k(x) - H_k(x)| ≤ ε k log 2` on a bounded set for all large `k`; `exists_reg`: a point of thickness `-β` is regular for `h` with the data `(c-β, c/2, 0, k₀)`.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory TopologicalSpace Set Filter Topology
open PositiveQMetric StrongConfluence
open AllChargeCovariance (IsAdmissible)
open NonposCharge (Setup weylMet intDist)
open HigherDimLFPP.DGZ (cbox obox)
open HigherDimLQGMetric.DGZ (lsph)
open StrongConfluence.Tkt (Reg)
open ChargeContinuity.Skel
open scoped Distributions ENNReal NNReal

namespace ChargeContinuity.S6a

variable {d : ℕ}

theorem norm_le_cbox {x : Space d} {r : ℝ} (hr : 0 ≤ r) (hx : x ∈ cbox (0 : Space d) r) : ‖x‖ ≤ r * √d := by
  rw [EuclideanSpace.norm_eq]
  refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
  have h : ∀ j ∈ Finset.univ, ‖x j‖ ^ 2 ≤ r ^ 2 := fun j _ => by
    have h1 := hx j
    rw [PiLp.zero_apply, sub_zero] at h1
    exact pow_le_pow_left₀ (norm_nonneg _) h1 2
  refine (Finset.sum_le_sum h).trans_eq ?_
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_pow, Real.sq_sqrt (Nat.cast_nonneg d), mul_comm]

/-- points of `∂Q(1)`, `∂Q(2)` are at distance at least `1` -/
theorem one_le_dist {x y : Space d} (hx : x ∈ lsph (0 : Space d) (1 * 1)) (hy : y ∈ lsph (0 : Space d) (1 * 2)) : 1 ≤ ‖x - y‖ := by
  have h1 : ∃ i, (1 : ℝ) * 2 ≤ |y i - (0 : Space d) i| := by
    by_contra h
    push Not at h
    exact hy.2 h
  obtain ⟨i, hi⟩ := h1
  have h2 := hx.1 i
  rw [PiLp.zero_apply, sub_zero] at hi h2
  have h3 : ‖(x - y) i‖ ≤ ‖x - y‖ := PiLp.norm_apply_le (x - y) i
  rw [PiLp.sub_apply, Real.norm_eq_abs, abs_sub_comm] at h3
  have h4 := abs_sub_abs_le_abs_sub (y i) (x i)
  linarith

variable {E : ExtMetric (Space d)} {G : C(Space d, ℝ)} {w : Space d → ℝ} {s b M m ρ L : ℝ}

theorem abs_mul_le (hs : 0 ≤ s) (hsb : s ≤ b) {y : ℝ} (h : |y| ≤ M) : |s * -y| ≤ b * M := by
  rw [abs_mul, abs_neg, abs_of_nonneg hs]
  exact mul_le_mul hsb h (abs_nonneg _) (hs.trans hsb)

/-- **(low) for one realization** -/
theorem le_TX (hE : Reg E) (hs : 0 ≤ s) (hsb : s ≤ b) (hρ : 2 * √d ≤ ρ) (hG : ∀ x ∈ Metric.closedBall (0 : Space d) ρ, |G x| ≤ M) {U : Set (Space d)} (hU : Metric.closedBall (0 : Space d) ρ ⊆ U)
    (hw : ∀ x ∈ Metric.closedBall (0 : Space d) ρ, w x = 1) (hm : ∀ x ∈ Metric.closedBall (0 : Space d) ρ, ∀ y ∈ Metric.closedBall (0 : Space d) ρ, 1 ≤ ‖x - y‖ → ENNReal.ofReal m ≤ wdist E w U x y) :
    ENNReal.ofReal (Real.exp (-(b * M))) * ENNReal.ofReal m ≤ TX (weylMet E fun x => Real.exp (s * (-G) x)) := by
  have hcb : cbox (0 : Space d) (1 * 2) ⊆ Metric.closedBall 0 ρ := fun x hx => by
    rw [mem_closedBall_zero_iff]
    exact (norm_le_cbox (by norm_num) hx).trans (by linarith)
  have hsh : Nrm.cshl (0 : Space d) 1 1 2 ⊆ Metric.closedBall 0 ρ := fun x hx => hcb hx.1
  refine le_iInf₂ fun x hx => le_iInf₂ fun y hy => ?_
  have hx' : x ∈ Metric.closedBall (0 : Space d) ρ := hcb fun i => (hx.1 i).trans (by norm_num)
  have h1 := (hm x hx' y (hcb hy.1) (one_le_dist hx hy)).trans (P7.wdist_le_mul one_pos (hsh.trans hU) (fun p hp => (hw p (hsh hp)).le) x y)
  rw [ENNReal.ofReal_one, one_mul] at h1
  refine (mul_le_mul_right h1 _).trans (Tkt.le_intDist_weylMet hE (Real.continuous_exp.comp ((-G).continuous.const_mul s)) (fun _ => Real.exp_pos _) (Real.exp_pos _) (fun z hz => ?_) x y)
  exact Real.exp_le_exp.2 (abs_le.1 (abs_mul_le hs hsb (hG z (hsh hz)))).1

/-- **(up) for one realization** -/
theorem intDist_le (hE : Reg E) (hs : 0 ≤ s) (hsb : s ≤ b) (hG : ∀ x ∈ Metric.closedBall (0 : Space d) L, |G x| ≤ M) (hw : ∀ x ∈ Metric.ball (0 : Space d) L, 1 ≤ w x) (x y : Space d) :
    intDist (weylMet E fun x => Real.exp (s * (-G) x)) (Metric.closedBall 0 L) x y ≤ ENNReal.ofReal (Real.exp (b * M)) * wdist E w (Metric.ball 0 L) x y := by
  refine (Tkt.intDist_weylMet_le hE (Real.continuous_exp.comp ((-G).continuous.const_mul s)) (fun _ => Real.exp_pos _) (Real.exp_pos _) (fun z hz => ?_) x y).trans
    (mul_le_mul_right ((Tkt.intDist_anti Metric.ball_subset_closedBall x y).trans (A6.intDist_le_wdist hw x y)) _)
  exact Real.exp_le_exp.2 (abs_le.1 (abs_mul_le hs hsb (hG z hz))).2

/-! ### Almost sure facts -/

variable [NeZero d] {K : NoiseKernel d} {χ : ℝ → ℝ} {D : ℝ → Distr d → LSCMetric (Space d)} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}

/-- **`D_s^X = e^{-sG}·D_s^h`** for all `s ∈ T` -/
theorem ae_X (hd : 2 ≤ d) (hD : IsFam K χ D) {T : Set ℝ} (hT : T.Countable) (h0 : ∀ t ∈ T, 0 < t) (S : Setup K P) :
    ∀ᵐ ω ∂P, ∀ s ∈ T, Reg (D s (S.h ω)).toExtMetric ∧ (D s (S.Hfine ω)).toExtMetric = weylMet (D s (S.h ω)).toExtMetric fun x => Real.exp (s * (-S.G ω) x) := by
  have := S.isProbabilityMeasure
  filter_upwards [B9.ae_weylMet hD hT h0 (ST.isAdmissible_of_field (A2.isSpherePinnedField_h hd S).field)] with ω h s hs
  refine ⟨(h s hs).1, ?_⟩
  rw [← (h s hs).2 (-S.G ω), A2.h_eq, A3.addF_neg]

/-- **The averages of `h` and `H_k`** differ by at most `ε k log 2` for all large `k` -/
theorem ae_avg (hd : 2 ≤ d) (S : Setup K P) (φ : PinDensity (Space d)) {F : Set (Space d)} (hF : Bornology.IsBounded F) {ε : ℝ} (hε : 0 < ε) :
    ∀ᵐ ω ∂P, ∀ᶠ k : ℕ in atTop, ∀ x ∈ F, |smoothAvg φ (S.h ω) k x - S.H 0 k x ω| ≤ ε * (k * Real.log 2) := by
  obtain ⟨c, C, hc, hC, h⟩ := A2.avg_sub_tail K hd φ hF
  have hl : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hsum : Summable fun k : ℕ => C * Real.exp (C * k - c * (ε * (k * Real.log 2)) ^ 2) := by
    refine Summable.of_nonneg_of_le (fun k => by positivity) (fun k => ?_) (B9.summable_fail (c := c * Real.log 2) (C := C) (ε := ε * Real.log 2) (by positivity) hC (by positivity))
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (sub_le_sub_left ?_ _)) hC.le
    have h1 : Real.log 2 ≤ Real.log (k + 2) := Real.log_le_log two_pos (by linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)])
    rw [div_le_iff₀ (hl.trans_le h1)]
    calc c * Real.log 2 * (ε * Real.log 2) ^ 2 * k ^ 2 = c * (ε * (k * Real.log 2)) ^ 2 * Real.log 2 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left h1 (by positivity)
  have hbc : ∀ᵐ ω ∂P, ∀ᶠ k : ℕ in atTop, ω ∉ {ω | ∃ x ∈ F, ε * (k * Real.log 2) < |smoothAvg φ (S.h ω) k x - S.H 0 k x ω|} := by
    refine ae_eventually_notMem (ne_top_of_le_ne_top ?_ (ENNReal.tsum_le_tsum fun k => h S k (ε * (k * Real.log 2)) (by positivity)))
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun k => by positivity) hsum]
    exact ENNReal.ofReal_ne_top
  filter_upwards [hbc] with ω h1
  filter_upwards [h1] with k hk x hx
  exact not_lt.1 fun h2 => hk ⟨x, hx, h2⟩

/-- a point of thickness `-β` is regular -/
theorem exists_reg {S : Setup K P} {φ : PinDensity (Space d)} {F : Set (Space d)} {ω : Ω} {β c : ℝ} (hc : 0 < c) (h : ∀ᶠ k : ℕ in atTop, ∀ x ∈ F, |smoothAvg φ (S.h ω) k x - S.H 0 k x ω| ≤ c / 4 * (k * Real.log 2))
    {x : Space d} (hx : x ∈ F) (hβ : Tendsto (fun i : ℕ => S.H 0 i x ω / (i * Real.log 2)) atTop (𝓝 (-β))) : ∃ N : ℕ, RegPt φ (S.h ω) (c - β) (c / 2) 0 N x := by
  obtain ⟨N, hN⟩ := eventually_atTop.1 ((h.and (hβ.eventually_le_const (show -β < -β + c / 4 by linarith))).and (eventually_ge_atTop 1))
  refine ⟨N, fun k hk => ?_⟩
  obtain ⟨⟨h1, h2⟩, h3⟩ := hN k (by exact_mod_cast hk)
  have h4 : (0 : ℝ) < k * Real.log 2 := mul_pos (by exact_mod_cast h3) (Real.log_pos one_lt_two)
  rw [div_le_iff₀ h4] at h2
  have h5 := (abs_le.1 (h1 x hx)).2
  linarith

end ChargeContinuity.S6a
