import GMCTilings.Rerooting.Symmetry
import GMCTilings.Clock.TimeChange

/-!
# Good clocks: a pointwise criterion, and a Borel description (block F)

* `tendstoLocallyUniformly_of_monotone`: monotone functions converging pointwise to a continuous function converge locally uniformly (Pólya).
* `GoodQ`: a condition on the rationals that is Borel in `(g, w)` and equivalent to `IsGoodClock`.
* `IsGoodClock.twoSided_eq`: the two-sided LBM is `w ∘ F⁻¹`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal NNReal

namespace GMCTilings
namespace Rerooting

open Cone HigherDimLQGMetric BouRabeeGwynne ParameterizedWalk
open HigherDimLFPP (Rd)

variable {d : ℕ}

/-- **Pólya.** Monotone functions converging pointwise to a continuous function converge locally uniformly. -/
theorem tendstoLocallyUniformly_of_monotone {a : ℕ → ℝ → ℝ} {F : ℝ → ℝ} (ha : ∀ k, Monotone (a k)) (hF : Continuous F)
    (h : ∀ s, Tendsto (fun k => a k s) atTop (𝓝 (F s))) : TendstoLocallyUniformly a F atTop := by
  rw [Metric.tendstoLocallyUniformly_iff]
  intro η hη x
  obtain ⟨δ, hδ, hclose⟩ := Metric.continuous_iff.1 hF x (η / 4) (by positivity)
  have hδ2 : 0 < δ / 2 := by positivity
  refine ⟨Metric.ball x (δ / 2), Metric.ball_mem_nhds _ hδ2, ?_⟩
  have hl := Metric.tendsto_nhds.1 (h (x - δ / 2)) (η / 4) (by positivity)
  have hr := Metric.tendsto_nhds.1 (h (x + δ / 2)) (η / 4) (by positivity)
  filter_upwards [hl, hr] with k hk1 hk2 y hy
  rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hy
  have hy1 : x - δ / 2 ≤ y := by linarith [hy.1]
  have hy2 : y ≤ x + δ / 2 := by linarith [hy.2]
  have c1 := hclose (x - δ / 2) (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith)
  have c2 := hclose (x + δ / 2) (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith)
  have c3 := hclose y (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hy.1, hy.2])
  have m1 := ha k hy1
  have m2 := ha k hy2
  rw [Real.dist_eq, abs_lt] at hk1 hk2 c1 c2 c3 ⊢
  constructor <;> linarith [hk1.1, hk1.2, hk2.1, hk2.2, c1.1, c1.2, c2.1, c2.2, c3.1, c3.2]

section Mono

variable {ν : Measure (Euc d)} [IsLocallyFiniteMeasure ν]

theorem monotone_approxR {ε : ℝ} (hε : 0 < ε) (w : PathR d) : Monotone (approxR ν ε w) := by
  intro a b hab
  have hi : ∀ p q : ℝ, IntervalIntegrable (fun v => mollDens ν ε (w v)) volume p q := fun p q =>
    (continuous_mollDens_path hε w).intervalIntegrable _ _
  have h := intervalIntegral.integral_add_adjacent_intervals (hi 0 a) (hi a b)
  have h0 : 0 ≤ ∫ v in a..b, mollDens ν ε (w v) := intervalIntegral.integral_nonneg hab fun _ _ => mollDens_nonneg hε _ _
  simp only [approxR]
  linarith

/-- The Borel condition on the rationals. -/
structure GoodQ (ν : Measure (Euc d)) (w : PathR d) : Prop where
  limit : ∀ q : ℚ, ∃ L, Tendsto (fun k => approxR ν (dya k) w q) atTop (𝓝 L)
  strict : ∀ q q' : ℚ, q < q' → clkR ν w q < clkR ν w q'
  unif : ∀ m n : ℕ, ∃ l : ℕ, ∀ q q' : ℚ, |(q : ℝ)| ≤ m → |(q' : ℝ)| ≤ m → |(q : ℝ) - q'| ≤ 1 / ((l : ℝ) + 1) → |clkR ν w q - clkR ν w q'| ≤ 1 / ((n : ℝ) + 1)
  top : ∀ n : ℕ, ∃ q : ℚ, (n : ℝ) < clkR ν w q
  bot : ∀ n : ℕ, ∃ q : ℚ, clkR ν w q < -(n : ℝ)

omit [IsLocallyFiniteMeasure ν] in
theorem IsGoodClock.goodQ {w : PathR d} [IsLocallyFiniteMeasure ν] (h : IsGoodClock ν w) : GoodQ ν w := by
  refine ⟨fun q => ⟨_, h.tendsto_at _⟩, fun q q' hq => h.strictMono (by exact_mod_cast hq), fun m n => ?_, fun n => ?_, fun n => ?_⟩
  · have hu : UniformContinuousOn (clkR ν w) (Icc (-(m : ℝ)) m) := isCompact_Icc.uniformContinuousOn_of_continuous h.continuous.continuousOn
    obtain ⟨δ, hδ, hclose⟩ := Metric.uniformContinuousOn_iff.1 hu (1 / ((n : ℝ) + 1)) (by positivity)
    obtain ⟨l, hl⟩ := exists_nat_one_div_lt hδ
    refine ⟨l, fun q q' hq hq' hqq => ?_⟩
    have := hclose q (abs_le.1 hq) q' (abs_le.1 hq') (by rw [Real.dist_eq]; linarith)
    rw [Real.dist_eq] at this
    exact this.le
  · obtain ⟨s, hs⟩ := h.surjective ((n : ℝ) + 1)
    obtain ⟨q, hq⟩ := exists_rat_gt s
    refine ⟨q, ?_⟩
    have := h.strictMono hq
    linarith
  · obtain ⟨s, hs⟩ := h.surjective (-(n : ℝ) - 1)
    obtain ⟨q, hq⟩ := exists_rat_lt s
    refine ⟨q, ?_⟩
    have := h.strictMono hq
    linarith

namespace GoodQ

variable {w : PathR d} (h : GoodQ ν w)
include h

theorem tendsto_rat (q : ℚ) : Tendsto (fun k => approxR ν (dya k) w q) atTop (𝓝 (clkR ν w q)) := by
  obtain ⟨L, hL⟩ := h.limit q
  have : clkR ν w q = L := hL.limsup_eq
  rwa [this]

/-- Rationals `q < x < q'` with `F q' - F q` small. -/
theorem exists_rat_close (x : ℝ) {η : ℝ} (hη : 0 < η) : ∃ q q' : ℚ, (q : ℝ) < x ∧ x < q' ∧ clkR ν w q' - clkR ν w q ≤ η := by
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hη
  obtain ⟨m, hm⟩ := exists_nat_ge (|x| + 1)
  obtain ⟨l, hl⟩ := h.unif m n
  have hl0 : (0 : ℝ) < 1 / ((l : ℝ) + 1) := by positivity
  set ρ := min (1 / ((l : ℝ) + 1) / 2) (1 / 2) with hρ
  have hρ0 : 0 < ρ := by positivity
  have hρ1 : ρ ≤ 1 / ((l : ℝ) + 1) / 2 := min_le_left _ _
  have hρ2 : ρ ≤ 1 / 2 := min_le_right _ _
  obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (show x - ρ < x by linarith)
  obtain ⟨q', hq'1, hq'2⟩ := exists_rat_btwn (show x < x + ρ by linarith)
  refine ⟨q, q', hq2, hq'1, ?_⟩
  have hx := abs_le.1 (le_refl |x|)
  have := hl q q' (by rw [abs_le]; constructor <;> linarith [hx.1, hx.2]) (by rw [abs_le]; constructor <;> linarith [hx.1, hx.2])
    (by rw [abs_le]; constructor <;> linarith)
  have h2 := (abs_le.1 this).1
  linarith

/-- The limit exists at every real time. -/
theorem tendsto_real (s : ℝ) : Tendsto (fun k => approxR ν (dya k) w s) atTop (𝓝 (clkR ν w s)) := by
  have hc : CauchySeq fun k => approxR ν (dya k) w s := by
    refine Metric.cauchySeq_iff.2 fun η hη => ?_
    obtain ⟨q, q', hq, hq', hclose⟩ := h.exists_rat_close s (show 0 < η / 4 by positivity)
    have h1 := Metric.tendsto_nhds.1 (h.tendsto_rat q) (η / 4) (by positivity)
    have h2 := Metric.tendsto_nhds.1 (h.tendsto_rat q') (η / 4) (by positivity)
    obtain ⟨K, hK⟩ := eventually_atTop.1 (h1.and h2)
    refine ⟨K, fun k hk k' hk' => ?_⟩
    have a1 := (hK k hk).1
    have a2 := (hK k hk).2
    have b1 := (hK k' hk').1
    have b2 := (hK k' hk').2
    rw [Real.dist_eq, abs_lt] at a1 a2 b1 b2
    have m1 := monotone_approxR (ν := ν) (dya_pos k) w hq.le
    have m2 := monotone_approxR (ν := ν) (dya_pos k) w hq'.le
    have m3 := monotone_approxR (ν := ν) (dya_pos k') w hq.le
    have m4 := monotone_approxR (ν := ν) (dya_pos k') w hq'.le
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith [a1.1, a1.2, a2.1, a2.2, b1.1, b1.2, b2.1, b2.2]
  obtain ⟨L, hL⟩ := cauchySeq_tendsto_of_complete hc
  have : clkR ν w s = L := hL.limsup_eq
  rwa [this]

theorem monotone_clkR : Monotone (clkR ν w) := fun a b hab =>
  le_of_tendsto_of_tendsto' (h.tendsto_real a) (h.tendsto_real b) fun k => monotone_approxR (dya_pos k) w hab

theorem strictMono_clkR : StrictMono (clkR ν w) := by
  intro a b hab
  obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn hab
  obtain ⟨q', hq'1, hq'2⟩ := exists_rat_btwn hq2
  have h1 := h.monotone_clkR hq1.le
  have h2 := h.strict q q' (by exact_mod_cast hq'1)
  have h3 := h.monotone_clkR hq'2.le
  linarith

theorem continuous_clkR : Continuous (clkR ν w) := by
  refine Metric.continuous_iff.2 fun x η hη => ?_
  obtain ⟨q, q', hq, hq', hclose⟩ := h.exists_rat_close x (show 0 < η / 2 by positivity)
  refine ⟨min (x - q) (q' - x), lt_min (by linarith) (by linarith), fun y hy => ?_⟩
  rw [Real.dist_eq, lt_min_iff] at hy
  have hy' := abs_lt.1 hy.1
  have hy'' := abs_lt.1 hy.2
  have hy1 : (q : ℝ) ≤ y := by linarith [hy'.1]
  have hy2 : y ≤ q' := by linarith [hy''.2]
  have m1 := h.monotone_clkR hy1
  have m2 := h.monotone_clkR hy2
  have m3 := h.monotone_clkR hq.le
  have m4 := h.monotone_clkR hq'.le
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

/-- **`GoodQ` gives a good clock.** -/
theorem isGoodClock : IsGoodClock ν w := by
  refine ⟨tendstoLocallyUniformly_of_monotone (fun k => monotone_approxR (dya_pos k) w) h.continuous_clkR h.tendsto_real, h.strictMono_clkR, fun U => ?_⟩
  obtain ⟨n, hn⟩ := exists_nat_ge |U|
  obtain ⟨q, hq⟩ := h.top n
  obtain ⟨q', hq'⟩ := h.bot n
  have hU := abs_le.1 (le_refl |U|)
  exact mem_range_of_exists_le_of_exists_ge h.continuous_clkR ⟨q', by linarith [hU.1]⟩ ⟨q, by linarith [hU.2]⟩

end GoodQ

end Mono

/-! ### The clocks of the two branches -/

section Branches

variable {ν : Measure (Euc d)} [IsLocallyFiniteMeasure ν] {w : PathR d}

theorem IsGoodClock.clockExists_pos (h : IsGoodClock ν w) : ClockExists ν (posR w) := by
  refine ⟨fun t => clkR ν w t, ?_⟩
  have h1 := h.tendsto.comp (fun t : ℝ≥0 => (t : ℝ)) NNReal.continuous_coe
  have e : (fun (k : ℕ) (t : ℝ≥0) => clockApprox ν ((1 / 2) ^ k) (posR w) t) =
      fun k => (fun (k : ℕ) (s : ℝ) => approxR ν (dya k) w s) k ∘ fun t : ℝ≥0 => (t : ℝ) := by
    funext k t
    exact clockApprox_posR w t
  rw [e]
  exact h1

theorem IsGoodClock.clockExists_neg (h : IsGoodClock ν w) : ClockExists ν (negR w) := by
  refine ⟨fun t => -clkR ν w (-(t : ℝ)), ?_⟩
  have h1 := Metric.tendstoLocallyUniformly_iff.1 (h.tendsto.comp (fun t : ℝ≥0 => -(t : ℝ)) NNReal.continuous_coe.neg)
  rw [Metric.tendstoLocallyUniformly_iff]
  intro η hη x
  obtain ⟨t, ht, hev⟩ := h1 η hη x
  refine ⟨t, ht, ?_⟩
  filter_upwards [hev] with k hk y hy
  have := hk y hy
  simp only [Function.comp_apply] at this
  rw [clockApprox_negR, dist_neg_neg]
  exact this

theorem IsGoodClock.clock_pos (h : IsGoodClock ν w) (t : ℝ≥0) : (clock ν (posR w) t : ℝ) = clkR ν w t := by
  have h1 := h.clockExists_pos.tendsto t
  have h2 := h.tendsto_at (t : ℝ)
  have e : (fun k : ℕ => clockApprox ν ((1 / 2) ^ k) (posR w) t) = fun k => approxR ν (dya k) w t := by
    funext k
    exact clockApprox_posR w t
  rw [e] at h1
  exact tendsto_nhds_unique h1 h2

theorem IsGoodClock.clock_neg (h : IsGoodClock ν w) (t : ℝ≥0) : (clock ν (negR w) t : ℝ) = -clkR ν w (-(t : ℝ)) := by
  have h1 := h.clockExists_neg.tendsto t
  have h2 := (h.tendsto_at (-(t : ℝ))).neg
  have e : (fun k : ℕ => clockApprox ν ((1 / 2) ^ k) (negR w) t) = fun k => -approxR ν (dya k) w (-(t : ℝ)) := by
    funext k
    exact clockApprox_negR w t
  rw [e] at h1
  exact tendsto_nhds_unique h1 h2

theorem IsGoodClock.isFullClock_pos (h : IsGoodClock ν w) : IsFullClock (clock ν (posR w)) := by
  have hc : ∀ t, (clock ν (posR w) t : ℝ) = clkR ν w t := h.clock_pos
  refine ⟨?_, ?_, ?_, ?_⟩
  · apply NNReal.eq
    rw [hc]
    simpa using h.clkR_zero
  · exact continuous_induced_rng.2 h.clockExists_pos.continuous_coe
  · intro a b hab
    have : (clock ν (posR w) a : ℝ) < clock ν (posR w) b := by
      rw [hc, hc]
      exact h.strictMono (by exact_mod_cast hab)
    exact_mod_cast this
  · refine tendsto_atTop.2 fun b => ?_
    obtain ⟨s, hs⟩ := h.surjective (b : ℝ)
    filter_upwards [eventually_ge_atTop s.toNNReal] with t ht
    have h1 : s ≤ t := Real.toNNReal_le_iff_le_coe.1 ht
    have h2 := h.strictMono.monotone h1
    have : (b : ℝ) ≤ clock ν (posR w) t := by
      rw [hc, ← hs]
      exact h2
    exact_mod_cast this

theorem IsGoodClock.isFullClock_neg (h : IsGoodClock ν w) : IsFullClock (clock ν (negR w)) := by
  have hc : ∀ t, (clock ν (negR w) t : ℝ) = -clkR ν w (-(t : ℝ)) := h.clock_neg
  refine ⟨?_, ?_, ?_, ?_⟩
  · apply NNReal.eq
    rw [hc]
    simpa using h.clkR_zero
  · exact continuous_induced_rng.2 h.clockExists_neg.continuous_coe
  · intro a b hab
    have : (clock ν (negR w) a : ℝ) < clock ν (negR w) b := by
      rw [hc, hc]
      have hab' : (a : ℝ) < b := by exact_mod_cast hab
      have := h.strictMono (neg_lt_neg hab')
      linarith
    exact_mod_cast this
  · refine tendsto_atTop.2 fun b => ?_
    obtain ⟨s, hs⟩ := h.surjective (-(b : ℝ))
    filter_upwards [eventually_ge_atTop (-s).toNNReal] with t ht
    have h1 : -s ≤ t := Real.toNNReal_le_iff_le_coe.1 ht
    have h2 := h.strictMono.monotone (show -(t : ℝ) ≤ s by linarith)
    have : (b : ℝ) ≤ clock ν (negR w) t := by
      rw [hc]
      linarith
    exact_mod_cast this

/-- `F⁻¹` is an increasing function. -/
theorem IsGoodClock.invR_nonneg (h : IsGoodClock ν w) {t : ℝ} (ht : 0 ≤ t) : 0 ≤ invR ν w t := by
  have h1 := (h.invR_spec t).1
  by_contra hlt
  rw [not_le] at hlt
  have := h.strictMono hlt
  rw [h1, h.clkR_zero] at this
  linarith

theorem IsGoodClock.invR_nonpos (h : IsGoodClock ν w) {t : ℝ} (ht : t ≤ 0) : invR ν w t ≤ 0 := by
  have h1 := (h.invR_spec t).1
  by_contra hlt
  rw [not_le] at hlt
  have := h.strictMono hlt
  rw [h1, h.clkR_zero] at this
  linarith

/-- **The two-sided LBM is `w ∘ F⁻¹`.** -/
theorem IsGoodClock.twoSided_eq (h : IsGoodClock ν w) (t : ℝ) : twoSidedLBM ν (posR w) (negR w) t = w (invR ν w t) := by
  unfold twoSidedLBM
  by_cases ht : 0 ≤ t
  · rw [if_pos ht, lbmPath_path_apply h.isFullClock_pos]
    have hu := h.invR_nonneg ht
    have hsymm : h.isFullClock_pos.inv.symm t.toNNReal = (invR ν w t).toNNReal := by
      rw [OrderIso.symm_apply_eq]
      apply NNReal.eq
      rw [IsFullClock.inv_apply, h.clock_pos, Real.coe_toNNReal _ hu, (h.invR_spec t).1, Real.coe_toNNReal _ ht]
    rw [hsymm]
    show w ((invR ν w t).toNNReal : ℝ) = _
    rw [Real.coe_toNNReal _ hu]
  · rw [if_neg ht, lbmPath_path_apply h.isFullClock_neg]
    have ht' : t ≤ 0 := (not_le.1 ht).le
    have hu := h.invR_nonpos ht'
    have hu' : 0 ≤ -invR ν w t := by linarith
    have ht'' : 0 ≤ -t := by linarith
    have hsymm : h.isFullClock_neg.inv.symm (-t).toNNReal = (-invR ν w t).toNNReal := by
      rw [OrderIso.symm_apply_eq]
      apply NNReal.eq
      rw [IsFullClock.inv_apply, h.clock_neg, Real.coe_toNNReal _ hu', neg_neg, (h.invR_spec t).1, Real.coe_toNNReal _ ht'']
    rw [hsymm]
    show w (-((-invR ν w t).toNNReal : ℝ)) = _
    rw [Real.coe_toNNReal _ hu', neg_neg]

/-- The inverse clock of the rerooted pair. -/
theorem IsGoodClock.invR_shift (h : IsGoodClock ν w) (s t : ℝ) :
    invR (transR (w s) ν) (shiftR s w) t = invR ν w (clkR ν w s + t) - s := by
  have h' := h.shift s
  have e : clkR (transR (w s) ν) (shiftR s w) (invR ν w (clkR ν w s + t) - s) = t := by
    rw [h.clkR_shift, add_sub_cancel, (h.invR_spec _).1]
    ring
  have h2 := (h'.invR_spec 0).2 (invR ν w (clkR ν w s + t) - s)
  rwa [e] at h2

/-- The path of the LBM along a good clock. -/
theorem IsGoodClock.continuous_invR (h : IsGoodClock ν w) : Continuous (invR ν w) := by
  have e : invR ν w = (h.strictMono.orderIsoOfSurjective _ h.surjective).symm := by
    funext U
    rw [OrderIso.eq_symm_apply]
    exact (h.invR_spec U).1
  rw [e]
  exact (h.strictMono.orderIsoOfSurjective _ h.surjective).symm.continuous

end Branches

end Rerooting
end GMCTilings
