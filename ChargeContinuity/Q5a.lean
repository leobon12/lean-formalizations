import ChargeContinuity.D1All
import ChargeContinuity.P4
import ChargeContinuity.B6Main
import ChargeContinuity.B7
import ChargeContinuity.SkelQ

/-!
# A displacement has a price (paper, page 31, step 5, requirements (a), (b) on `B`)

`main : StQ5a K`, from `StD1` and `StB7`.

One clause of `StD1`(a) is used: `D_t(x,y) ≥ e^{-CN} (|x-y| ∧ 1)^{b₁}` in `B̄(0,2)`, with `N` fixed by `p'`. So `Φ(X) = e^{CN} X^n`, `n = ⌈b₁⌉`; the event does not depend on `X`.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory TopologicalSpace Set Filter Topology
open PositiveQMetric StrongConfluence
open NonposCharge (Setup)
open ChargeContinuity.Skel
open ChargeContinuity.A1 (InT)
open scoped Distributions ENNReal NNReal

namespace ChargeContinuity.Q5a

/-- a depth `N` with failure probability `≤ p` -/
theorem exists_depth {C c p : ℝ} (hc : 0 < c) (hp : 0 < p) : ∃ N : ℝ, 1 ≤ N ∧ C * Real.exp (-(c * N)) ≤ p := by
  have h : Tendsto (fun N : ℝ => C * Real.exp (-(c * N))) atTop (𝓝 (C * 0)) :=
    (Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop hc)).const_mul C
  rw [mul_zero] at h
  obtain ⟨N, h1, h2⟩ := ((h.eventually (gt_mem_nhds hp)).and (eventually_ge_atTop 1)).exists
  exact ⟨N, h2, h1.le⟩

/-- the lower bound of `StD1`(a) for a displacement `r ≥ 1/X` -/
theorem price {A b₁ X r : ℝ} {n : ℕ} (hb : 0 ≤ b₁) (hn : b₁ ≤ n) (hX : 1 ≤ X) (hr : X⁻¹ ≤ r) : (Real.exp A * X ^ n)⁻¹ ≤ Real.exp (-A) * min r 1 ^ b₁ := by
  have hX0 : 0 < X := by linarith
  have h1 : X⁻¹ ≤ min r 1 := le_min hr (inv_le_one_of_one_le₀ hX)
  have h2 : (X ^ n)⁻¹ ≤ X⁻¹ ^ b₁ := by
    rw [Real.inv_rpow hX0.le, ← Real.rpow_natCast]
    exact inv_anti₀ (Real.rpow_pos_of_pos hX0 _) (Real.rpow_le_rpow_of_exponent_le hX hn)
  rw [mul_inv, ← Real.exp_neg]
  exact mul_le_mul_of_nonneg_left (h2.trans (Real.rpow_le_rpow (inv_nonneg.2 hX0.le) h1 hb)) (Real.exp_pos _).le

variable {d : ℕ} [NeZero d]

omit [NeZero d] in
theorem cband_sub {x : Space d} (h : x ∈ cband .round 0 1 (1 / 20) 2) : x ∈ Metric.closedBall (0 : Space d) 2 := by
  have h2 : ‖x - 0‖ ≤ 1 * 2 := h.2
  rw [mem_closedBall_iff_norm]
  linarith

/-- **`StQ5a`** from `StD1` (the clause `low` only) and `StB7` (the bound of `χ` on `[a,b]` only). -/
theorem main_of (hd : 2 ≤ d) (K : NoiseKernel d) (hD1 : StD1 d) (hB7 : StB7 d K) : StQ5a K := by
  obtain ⟨p₀, p₁, hp₀, hp₁, h1⟩ := hD1 K
  refine ⟨p₀, p₁, hp₀, hp₁, fun χ a b => ⟨0, fun D β θ R hW wB Pw pw η _ _ φ _ p' hp' => ?_⟩⟩
  obtain ⟨b₁, c₁, hb₁, -, -, h1⟩ := h1 a b (|χ a| + √(2 * d) * (b - a))
  obtain ⟨C, κ, Ψ, hC, hκ, -, h1⟩ := h1 χ D β θ R hW (P4.chi_bound hd hB7 hW.fam hW.pos) (.pin (pinA d)) φ 2 0 1 two_pos le_rfl one_pos
  obtain ⟨N, hN, q1⟩ := exists_depth (C := C) hκ hp'
  refine ⟨fun x => Real.exp (C * N) * x ^ ⌈b₁⌉₊, (InT.id.pow _).const_mul (Real.one_le_exp (by positivity)), fun t ht {Ω} _ μ S => ?_⟩
  refine ((h1 S t ht N hN).le q1).mono fun ω hω X hX π α β hπ hm hr => ?_
  have hα := cband_sub (hm (left_mem_Icc.2 hπ.curve.1))
  have hβ := cband_sub (hm (right_mem_Icc.2 hπ.curve.1))
  rw [dist_eq_norm] at hr
  exact (ENNReal.ofReal_le_ofReal (price hb₁.le (Nat.le_ceil b₁) hX hr)).trans ((hω.low _ hα _ hβ).trans (LSCMetric.toExtMetric _ |>.le_len π hπ.curve.1))

/-- **`StQ5a`, a displacement has a price** -/
theorem main (hd : 2 ≤ d) (K : NoiseKernel d) : StQ5a K :=
  have h5 : StB5 d K := B5.main (B3.main K)
  main_of hd K (D1.closed hd) (B7.main h5 (B6.main h5))

end ChargeContinuity.Q5a
