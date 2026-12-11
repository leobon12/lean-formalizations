import GMCTilings.Rerooting.TwoSided
import GMCTilings.Clock.Exists

/-!
# The two-sided clock of a measure along a two-sided path (block F)

`approxR ν ε w s = ∫_0^s (ν * ρ_ε)(w_u) du`, signed. `clkR ν w s` is its dyadic upper limit. `IsGoodClock ν w` says the limit is locally uniform and is an increasing homeomorphism of `ℝ`. The exact additivity
`approxR (ν(z + ·)) ε (w_{s+·} - w_s) u = approxR ν ε w (s + u) - approxR ν ε w s`, with `z = w_s`, for every path, gives `IsGoodClock.shift`: the rerooting at any Brownian time, with no exceptional set.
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

/-- `∫_0^s (ν * ρ_ε)(w_u) du`, signed. -/
noncomputable def approxR (ν : Measure (Euc d)) (ε : ℝ) (w : PathR d) (s : ℝ) : ℝ := ∫ u in (0 : ℝ)..s, mollDens ν ε (w u)

/-- The translated measure `ν(z + ·)`. -/
noncomputable def transR (z : Euc d) (ν : Measure (Euc d)) : Measure (Euc d) := ν.map fun y => y - z

theorem mollTest_sub_sub {ε : ℝ} (hε : 0 < ε) (z x y : Euc d) : mollTest ε (x - z) (y - z) = mollTest ε x y := by
  rw [mollTest_apply_eq hε, mollTest_apply_eq hε]
  congr 3
  abel

theorem mollDens_transR {ε : ℝ} (hε : 0 < ε) (z x : Euc d) (ν : Measure (Euc d)) : mollDens (transR z ν) ε (x - z) = mollDens ν ε x := by
  have hm : Measurable fun y : Euc d => y - z := by fun_prop
  unfold mollDens transR
  rw [integral_map hm.aemeasurable (mollTest ε (x - z)).continuous.aestronglyMeasurable]
  simp_rw [mollTest_sub_sub hε]

instance (z : Euc d) (ν : Measure (Euc d)) [IsLocallyFiniteMeasure ν] : IsLocallyFiniteMeasure (transR z ν) := by
  have hm : Measurable fun y : Euc d => y - z := by fun_prop
  have : IsFiniteMeasureOnCompacts (transR z ν) := ⟨fun K hK => by
    rw [transR, Measure.map_apply hm hK.measurableSet]
    exact ((Homeomorph.subRight z).isCompact_preimage.2 hK).measure_lt_top⟩
  infer_instance

section Path

variable {ν : Measure (Euc d)} [IsLocallyFiniteMeasure ν] {ε : ℝ}

theorem continuous_mollDens_path (hε : 0 < ε) (w : PathR d) : Continuous fun u => mollDens ν ε (w u) :=
  (continuous_mollDens ν hε).comp w.continuous

theorem continuous_approxR (hε : 0 < ε) (w : PathR d) : Continuous (approxR ν ε w) :=
  intervalIntegral.continuous_primitive (fun _ _ => (continuous_mollDens_path hε w).intervalIntegrable _ _) 0

@[simp] theorem approxR_zero (w : PathR d) : approxR ν ε w 0 = 0 := by simp [approxR]

/-- **The exact additivity**, for every path. -/
theorem approxR_shift (hε : 0 < ε) (w : PathR d) (s u : ℝ) :
    approxR (transR (w s) ν) ε (shiftR s w) u = approxR ν ε w (s + u) - approxR ν ε w s := by
  have hi : ∀ a b : ℝ, IntervalIntegrable (fun v => mollDens ν ε (w v)) volume a b := fun a b =>
    (continuous_mollDens_path hε w).intervalIntegrable _ _
  have e : ∀ v, mollDens (transR (w s) ν) ε (shiftR s w v) = mollDens ν ε (w (s + v)) := fun v =>
    mollDens_transR hε (w s) (w (s + v)) ν
  simp only [approxR, e]
  rw [intervalIntegral.integral_comp_add_left (fun v => mollDens ν ε (w v)) s, add_zero,
    ← intervalIntegral.integral_add_adjacent_intervals (hi 0 s) (hi s (s + u)), add_sub_cancel_left]

/-- On the positive branch. -/
theorem clockApprox_posR (w : PathR d) (t : ℝ≥0) : clockApprox ν ε (posR w) t = approxR ν ε w t := by
  simp only [clockApprox, approxR, mollDens]
  refine intervalIntegral.integral_congr fun u hu => ?_
  rw [uIcc_of_le t.coe_nonneg] at hu
  simp [posR, Real.coe_toNNReal _ hu.1]

/-- On the negative branch. -/
theorem clockApprox_negR (w : PathR d) (t : ℝ≥0) : clockApprox ν ε (negR w) t = -approxR ν ε w (-(t : ℝ)) := by
  have h1 : ∫ u in (0 : ℝ)..t, mollDens ν ε (w (-u)) = -∫ v in (0 : ℝ)..(-(t : ℝ)), mollDens ν ε (w v) := by
    rw [intervalIntegral.integral_comp_neg (fun v => mollDens ν ε (w v)), neg_zero, intervalIntegral.integral_symm]
  simp only [clockApprox, approxR]
  rw [← h1]
  refine intervalIntegral.integral_congr fun u hu => ?_
  rw [uIcc_of_le t.coe_nonneg] at hu
  simp [negR, Real.coe_toNNReal _ hu.1, mollDens]

end Path

/-- `clockApprox_posR`, with no finiteness assumption. -/
theorem clockApprox_posR' {ν : Measure (Euc d)} {ε : ℝ} (w : PathR d) (t : ℝ≥0) : clockApprox ν ε (posR w) t = approxR ν ε w t := by
  simp only [clockApprox, approxR, mollDens]
  refine intervalIntegral.integral_congr fun u hu => ?_
  rw [uIcc_of_le t.coe_nonneg] at hu
  simp [posR, Real.coe_toNNReal _ hu.1]

/-- `clockApprox_negR`, with no finiteness assumption. -/
theorem clockApprox_negR' {ν : Measure (Euc d)} {ε : ℝ} (w : PathR d) (t : ℝ≥0) : clockApprox ν ε (negR w) t = -approxR ν ε w (-(t : ℝ)) := by
  have h1 : ∫ u in (0 : ℝ)..t, mollDens ν ε (w (-u)) = -∫ v in (0 : ℝ)..(-(t : ℝ)), mollDens ν ε (w v) := by
    rw [intervalIntegral.integral_comp_neg (fun v => mollDens ν ε (w v)), neg_zero, intervalIntegral.integral_symm]
  simp only [clockApprox, approxR]
  rw [← h1]
  refine intervalIntegral.integral_congr fun u hu => ?_
  rw [uIcc_of_le t.coe_nonneg] at hu
  simp [negR, Real.coe_toNNReal _ hu.1, mollDens]

/-- The dyadic scales. -/
noncomputable def dya (k : ℕ) : ℝ := (1 / 2) ^ k

theorem dya_pos (k : ℕ) : 0 < dya k := by unfold dya; positivity

/-- **The two-sided clock**: the dyadic upper limit, a total function. -/
noncomputable def clkR (ν : Measure (Euc d)) (w : PathR d) (s : ℝ) : ℝ := limsup (fun k => approxR ν (dya k) w s) atTop

/-- The inverse of the clock, as a total Borel function. -/
noncomputable def invR (ν : Measure (Euc d)) (w : PathR d) (U : ℝ) : ℝ :=
  (⨆ q : ℚ, if clkR ν w q ≤ U then (((q : ℝ) : EReal)) else ⊥).toReal

/-- The limit exists locally uniformly on `ℝ` and is an increasing homeomorphism. -/
structure IsGoodClock (ν : Measure (Euc d)) (w : PathR d) : Prop where
  tendsto : TendstoLocallyUniformly (fun k s => approxR ν (dya k) w s) (clkR ν w) atTop
  strictMono : StrictMono (clkR ν w)
  surjective : Function.Surjective (clkR ν w)

namespace IsGoodClock

variable {ν : Measure (Euc d)} [IsLocallyFiniteMeasure ν] {w : PathR d}

theorem tendsto_at (h : IsGoodClock ν w) (s : ℝ) : Tendsto (fun k => approxR ν (dya k) w s) atTop (𝓝 (clkR ν w s)) := by
  have hu := Metric.tendstoLocallyUniformly_iff.1 h.tendsto
  refine Metric.tendsto_nhds.2 fun η hη => ?_
  obtain ⟨t, ht, hev⟩ := hu η hη s
  filter_upwards [hev] with k hk
  rw [dist_comm]
  exact hk s (mem_of_mem_nhds ht)

theorem continuous (h : IsGoodClock ν w) : Continuous (clkR ν w) :=
  h.tendsto.continuous (Frequently.of_forall fun k => continuous_approxR (dya_pos k) w)

theorem clkR_zero (h : IsGoodClock ν w) : clkR ν w 0 = 0 := by
  have := h.tendsto_at 0
  simp only [approxR_zero] at this
  exact tendsto_nhds_unique this tendsto_const_nhds

/-- `F(F⁻¹(U)) = U`. -/
theorem invR_spec (h : IsGoodClock ν w) (U : ℝ) : clkR ν w (invR ν w U) = U ∧ ∀ s, invR ν w (clkR ν w s) = s := by
  have key : ∀ s, invR ν w (clkR ν w s) = s := by
    intro s
    have hsup : (⨆ q : ℚ, if clkR ν w q ≤ clkR ν w s then (((q : ℝ) : EReal)) else ⊥) = ((s : ℝ) : EReal) := by
      apply le_antisymm
      · refine iSup_le fun q => ?_
        split_ifs with hq
        · exact EReal.coe_le_coe_iff.2 (h.strictMono.le_iff_le.1 hq)
        · exact bot_le
      · refine le_of_forall_lt fun c hc => ?_
        obtain ⟨c', hc'1, hc'2⟩ := EReal.lt_iff_exists_real_btwn.1 hc
        obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (show c' < s by exact_mod_cast hc'2)
        refine lt_of_lt_of_le (hc'1.trans (EReal.coe_lt_coe_iff.2 hq1)) ?_
        refine le_iSup_of_le q ?_
        rw [ite_eq_left_iff.2 fun hc => absurd (h.strictMono.monotone hq2.le) hc]
    rw [invR, hsup]
    rfl
  refine ⟨?_, key⟩
  obtain ⟨s, rfl⟩ := h.surjective U
  rw [key]

/-- The clock of the rerooted pair. -/
theorem clkR_shift (h : IsGoodClock ν w) (s u : ℝ) : clkR (transR (w s) ν) (shiftR s w) u = clkR ν w (s + u) - clkR ν w s := by
  have h1 : Tendsto (fun k => approxR (transR (w s) ν) (dya k) (shiftR s w) u) atTop (𝓝 (clkR ν w (s + u) - clkR ν w s)) := by
    have := (h.tendsto_at (s + u)).sub (h.tendsto_at s)
    refine this.congr fun k => ?_
    rw [approxR_shift (dya_pos k)]
  exact h1.limsup_eq

/-- **The rerooted pair is good**, for every Brownian time, with no exceptional set. -/
theorem shift (h : IsGoodClock ν w) (s : ℝ) : IsGoodClock (transR (w s) ν) (shiftR s w) := by
  have hfun : clkR (transR (w s) ν) (shiftR s w) = fun u => clkR ν w (s + u) - clkR ν w s := funext (h.clkR_shift s)
  refine ⟨?_, ?_, ?_⟩
  · rw [hfun]
    have h1 := Metric.tendstoLocallyUniformly_iff.1 h.tendsto
    rw [Metric.tendstoLocallyUniformly_iff]
    have h2 := h.tendsto_at s
    intro η hη x
    obtain ⟨t, ht, hev⟩ := h1 (η / 2) (by positivity) (s + x)
    refine ⟨(fun u => s + u) ⁻¹' t, (continuous_const.add continuous_id).continuousAt.preimage_mem_nhds ht, ?_⟩
    filter_upwards [hev, Metric.tendsto_nhds.1 h2 (η / 2) (by positivity)] with k hk1 hk2 y hy
    have h3 := hk1 (s + y) hy
    rw [approxR_shift (dya_pos k)]
    rw [Real.dist_eq] at h3 hk2 ⊢
    have h4 := abs_lt.1 h3
    have h5 := abs_lt.1 hk2
    rw [abs_lt]
    constructor <;> linarith [h4.1, h4.2, h5.1, h5.2]
  · rw [hfun]
    intro a b hab
    have hlt : s + a < s + b := by linarith
    have := h.strictMono hlt
    show clkR ν w (s + a) - clkR ν w s < clkR ν w (s + b) - clkR ν w s
    linarith
  · rw [hfun]
    intro U
    obtain ⟨v, hv⟩ := h.surjective (U + clkR ν w s)
    refine ⟨v - s, ?_⟩
    simp only [add_sub_cancel, hv, add_sub_cancel_right]

end IsGoodClock

end Rerooting
end GMCTilings
