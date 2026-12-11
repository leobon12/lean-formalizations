import LBMHigherDim.LBM.Kato
import LBMHigherDim.PCAF.Stability

/-!
# Potentials and uniform Kato control (Lemma 5.8, Lemma L2.5 with uniform constants)

* `continuous_greenPot`: for `ν ∈ 𝒦_pb`, `x ↦ g_R[ν](x)` is continuous (Lemma L2.7(ii); Lemma 5.8): `g_R = N_δ + D_δ` with
  `D_δ` continuous and `0 ≤ N_δ ≤ C κ_R(ν, 2δ) → 0` uniformly.
* `hasUniformKato_of_uniformBound`: a uniform local power ball bound with an exponent `a > d − 2` and uniform masses of balls
  give uniform Kato control (Lemma L2.5 with explicit constants).
* `exists_mass_bound_of_vague`: the masses of balls are bounded along a vaguely convergent sequence.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Filter Topology Set Metric
open scoped ENNReal NNReal

namespace LBMHigherDim

open BouRabeeGwynne ParameterizedWalk

variable {d : ℕ}

/-- The far part `D_δ(x) = ∫ k_δ(x,y) ν(dy)` is continuous. -/
theorem continuous_integral_farKernel (hd : 2 ≤ d) {ν : Measure (Euc d)} [IsLocallyFiniteMeasure ν] {R δ : ℝ}
    (hR : 0 < R) (hδ : 0 < δ) : Continuous fun x => ∫ y, PCAF.farKernel R δ x y ∂ν := by
  have hG := greenBallFacts hd
  obtain ⟨K, hK0, hK⟩ := PCAF.exists_farKernel_le hG hR hδ
  have hc := PCAF.continuous_farKernel hG hR hδ
  refine continuous_of_dominated (bound := (closedBall (0 : Euc d) R).indicator fun _ => K) (fun x => ?_)
    (fun x => Eventually.of_forall fun y => ?_) ?_ (Eventually.of_forall fun y => ?_)
  · exact (hc.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
  · rw [Real.norm_eq_abs, abs_of_nonneg (PCAF.farKernel_nonneg _ _ _ _)]
    by_cases hy : y ∈ ball (0 : Euc d) R
    · rw [indicator_of_mem (ball_subset_closedBall hy)]; exact hK x y
    · rw [PCAF.farKernel_eq_zero (fun h => hy h.2)]; exact indicator_nonneg (fun _ _ => hK0) _
  · have hi : IntegrableOn (fun _ : Euc d => K) (closedBall (0 : Euc d) R) ν :=
      integrableOn_const (measure_closedBall_lt_top (μ := ν) (x := (0 : Euc d)) (r := R)).ne
    exact hi.integrable_indicator measurableSet_closedBall
  · show Continuous fun x => PCAF.farKernel R δ x y
    exact Continuous.comp (g := fun p : Euc d × Euc d => PCAF.farKernel R δ p.1 p.2) (f := fun x : Euc d => (x, y)) hc
      (continuous_id.prodMk continuous_const)

theorem tendsto_two_mul_nhdsGT : Tendsto (fun δ : ℝ => 2 * δ) (𝓝[>] 0) (𝓝[>] 0) := by
  refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
  · have h : Tendsto (fun δ : ℝ => 2 * δ) (𝓝 0) (𝓝 (2 * 0)) := (continuous_const.mul continuous_id).tendsto 0
    rw [mul_zero] at h
    exact h.mono_left nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin] with δ hδ
    exact mul_pos two_pos (mem_Ioi.1 hδ)

/-- **Lemma L2.7(ii), Lemma 5.8**: for `ν ∈ 𝒦_pb`, `g_R[ν]` is continuous. -/
theorem continuous_greenPot (hd : 2 ≤ d) {ν : Measure (Euc d)} (hν : IsKatoPB ν) {R : ℝ} (hR : 0 < R) :
    Continuous fun x => (greenPot R ν x).toReal := by
  have hG := greenBallFacts hd
  have := hν.1
  obtain ⟨CG, hCG⟩ := (hG R hR).2.1
  obtain ⟨M, hM, -⟩ := PCAF.exists_greenPot_le hd hG hν hR
  have hatom : ∀ x, ν {x} = 0 := PCAF.IsKatoPB.measure_singleton hd hν
  set c : ℝ≥0∞ := ENNReal.ofReal (max CG 0) with hc
  have hk : Tendsto (fun δ => c * katoMod R ν (2 * δ)) (𝓝[>] 0) (𝓝 0) := by
    have := (PCAF.IsKatoPB.tendsto_katoMod hd hν hR.le).comp tendsto_two_mul_nhdsGT
    simpa using ENNReal.Tendsto.const_mul this (Or.inr ENNReal.ofReal_ne_top)
  have hsplit : ∀ δ : ℝ, 0 < δ → ∀ x, (greenPot R ν x).toReal =
      (∫⁻ y, greenBall d R x y * ENNReal.ofReal (PCAF.cutoff δ (x - y)) ∂ν).toReal +
        ∫ y, PCAF.farKernel R δ x y ∂ν := by
    intro δ hδ x
    have e := PCAF.greenPot_split hG hR hδ ν x
    have hN : ∫⁻ y, greenBall d R x y * ENNReal.ofReal (PCAF.cutoff δ (x - y)) ∂ν ≠ ⊤ := by
      refine ne_top_of_le_ne_top (b := (M : ℝ≥0∞)) ENNReal.coe_ne_top ?_
      calc _ ≤ greenPot R ν x := by rw [e]; exact le_self_add
        _ ≤ M := hM x
    rw [e, ENNReal.toReal_add hN ENNReal.ofReal_ne_top,
      ENNReal.toReal_ofReal (integral_nonneg fun y => PCAF.farKernel_nonneg _ _ _ _)]
  refine TendstoUniformly.continuous (F := fun δ x => ∫ y, PCAF.farKernel R δ x y ∂ν) (p := 𝓝[>] (0 : ℝ)) ?_ ?_
  · rw [Metric.tendstoUniformly_iff]
    intro ε hε
    have hev : ∀ᶠ δ in 𝓝[>] (0 : ℝ), c * katoMod R ν (2 * δ) < ENNReal.ofReal ε :=
      (tendsto_order.1 hk).2 _ (ENNReal.ofReal_pos.2 hε)
    filter_upwards [hev, self_mem_nhdsWithin] with δ hδ hδpos x
    rw [Real.dist_eq, hsplit δ hδpos x, add_sub_cancel_right, abs_of_nonneg ENNReal.toReal_nonneg]
    exact ENNReal.toReal_lt_of_lt_ofReal ((PCAF.lintegral_near_le hδpos hCG hatom x).trans_lt hδ)
  · refine Eventually.frequently ?_
    filter_upwards [self_mem_nhdsWithin] with δ hδ using continuous_integral_farKernel hd hR hδ

/-- The masses of balls are bounded along a vaguely convergent sequence of locally finite measures. -/
theorem exists_mass_bound_of_vague {νs : ℕ → Measure (Euc d)} {ν : Measure (Euc d)}
    (hlf : ∀ k, IsLocallyFiniteMeasure (νs k)) (hv : IsVagueLimitSeq νs ν) (R : ℝ) :
    ∃ M : ℝ, ∀ k, νs k (closedBall (0 : Euc d) R) ≤ ENNReal.ofReal M := by
  have ht := hv.2 _ (PCAF.continuous_ballBumpR R) (PCAF.hasCompactSupport_ballBumpR R)
  obtain ⟨B, hB⟩ := ht.bddAbove_range
  refine ⟨B, fun k => ?_⟩
  have := hlf k
  rw [← ofReal_measureReal (measure_closedBall_lt_top (μ := νs k)).ne]
  exact ENNReal.ofReal_le_ofReal ((PCAF.measureReal_closedBall_le_integral (νs k) R).trans (hB ⟨k, rfl⟩))

end LBMHigherDim
