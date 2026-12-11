import LBMHigherDim.Brownian.StrongMarkov
import LBMHigherDim.Coupling.Concat
import LBMHigherDim.PCAF.Killed

/-!
# Exit times, rescaled path pieces, and the product formula of the strong Markov property (blueprint L1B, Thm L1B.8 Step 0)

* `isStoppingTime_exitBall`: `τ_R` is an `𝓕⁺`-stopping time;
* `norm_le_of_le_exitBall`: a path started inside `B(0,R)` stays in `B̄(0,R)` up to (and at) `τ_R`;
* `exitBall_congr`: `τ_R` only depends on the path up to `τ_R`;
* `norm_sub_le_of_le_scale`: the piece `[0, r² τ_R(S_{z,r} ω)]` of `ω` lies in `B̄(z, rR)` (`S_{z,r}` = GMCTilings' `scalePath`);
* `lintegral_stopped_mul_scale_shift`: **Step 0 of Theorem L1B.8**: for an `𝓕⁺`-stopping time `τ < ∞` a.s. and Borel `F, G ≥ 0`,
  `E_x[F(B_{·∧τ}) G(S_{B_τ,r} θ_τ B)] = E_x[F(B_{·∧τ})] E_0[G]` (strong Markov property `lintegral_bm_strongMarkov` and
  Brownian scaling `bm_map_scalePath`).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped ENNReal NNReal

namespace LBMHigherDim

open BouRabeeGwynne ParameterizedWalk

variable {d : ℕ}

/-! ### Exit times of balls -/

/-- `τ_R` is a stopping time of the natural filtration, hence of `𝓕⁺`. -/
theorem isStoppingTime_exitBall (R : ℝ) : IsStoppingTime (pathFiltPlus d) (exitBall R) := by
  have h := isStoppingTime_continuousExitTime (isOpen_ball (x := (0 : Euc d)) (ε := R)) (0 : Euc d)
  intro t
  exact (Filtration.le_rightCont _ t) _ (h t)

/-- A path started in `B(0,R)` stays in `B̄(0,R)` up to and at `τ_R`. -/
theorem norm_le_of_le_exitBall {R : ℝ} {ω : BrownianPath d} (h0 : ‖ω 0‖ < R) {s : ℝ≥0}
    (hs : (s : ℝ≥0∞) ≤ exitBall R ω) : ‖ω s‖ ≤ R := by
  rcases hs.lt_or_eq with hlt | heq
  · exact (mem_ball_zero_iff.1 (PCAF.mem_ball_of_lt_exitBall hlt)).le
  · -- `s = τ_R`: limit from the left
    rcases eq_or_ne s 0 with rfl | hs0
    · exact h0.le
    have hpos : 0 < s := pos_iff_ne_zero.2 hs0
    have hlim : Tendsto (fun u : ℝ≥0 => ‖ω u‖) (𝓝[<] s) (𝓝 ‖ω s‖) :=
      ((continuous_norm.comp ω.continuous).tendsto s).mono_left nhdsWithin_le_nhds
    have : (𝓝[<] s).NeBot := by
      rw [← mem_closure_iff_nhdsWithin_neBot, closure_Iio' (show (Iio s).Nonempty from ⟨0, hpos⟩)]
      exact Set.mem_Iic.2 le_rfl
    refine le_of_tendsto hlim ?_
    filter_upwards [self_mem_nhdsWithin] with u hu
    have hu' : (u : ℝ≥0∞) < exitBall R ω := by rw [← heq]; exact_mod_cast hu
    exact (mem_ball_zero_iff.1 (PCAF.mem_ball_of_lt_exitBall hu')).le

/-- `τ_R` only depends on the path up to `τ_R`. -/
theorem exitBall_congr {R : ℝ} {ω ω' : BrownianPath d} {t : ℝ≥0} (h : ∀ s ≤ t, ω s = ω' s)
    (hle : exitBall R ω ≤ t) : exitBall R ω' = exitBall R ω := by
  have hfin : exitBall R ω ≠ ⊤ := ne_top_of_le_ne_top ENNReal.coe_ne_top hle
  have hτt : (exitBall R ω).toNNReal ≤ t := by
    rw [← ENNReal.coe_le_coe, ENNReal.coe_toNNReal hfin]; exact hle
  apply le_antisymm
  · have h1 := PCAF.exitBall_not_mem hfin
    rw [h _ hτt] at h1
    have := PCAF.exitBall_le_of_not_mem h1
    rwa [ENNReal.coe_toNNReal hfin] at this
  · by_contra hlt
    rw [not_le] at hlt
    have hfin' : exitBall R ω' ≠ ⊤ := ne_top_of_lt hlt
    have hτ't : (exitBall R ω').toNNReal ≤ t := by
      rw [← ENNReal.coe_le_coe, ENNReal.coe_toNNReal hfin']; exact (hlt.le.trans hle)
    have h1 := PCAF.exitBall_not_mem hfin'
    rw [← h _ hτ't] at h1
    have := PCAF.exitBall_le_of_not_mem h1
    rw [ENNReal.coe_toNNReal hfin'] at this
    exact absurd hlt (not_lt.2 this)

/-- The piece `[0, r² τ_R(S_{z,r} ω)]` of a path started at `z` lies in `B̄(z, rR)`. -/
theorem norm_sub_le_of_le_scale {R : ℝ} (hR : 0 < R) {r : ℝ≥0} (hr : 0 < r) {ω : BrownianPath d} {z : Euc d}
    (hz : ω 0 = z) {s : ℝ≥0} (hs : s ≤ r ^ 2 * (exitBall R (GMCTilings.scalePath z r ω)).toNNReal)
    (hfin : exitBall R (GMCTilings.scalePath z r ω) ≠ ⊤) : ‖ω s - z‖ ≤ r * R := by
  have hr' : (0 : ℝ) < r := by exact_mod_cast hr
  have hr2 : (0 : ℝ≥0) < r ^ 2 := by positivity
  set u : ℝ≥0 := s / r ^ 2 with hu
  have hus : r ^ 2 * u = s := by rw [hu]; field_simp
  have hule : (u : ℝ≥0∞) ≤ exitBall R (GMCTilings.scalePath z r ω) := by
    rw [← ENNReal.coe_toNNReal hfin, ENNReal.coe_le_coe, hu, div_le_iff₀' hr2]; exact hs
  have h0 : ‖GMCTilings.scalePath z r ω 0‖ < R := by simp [GMCTilings.scalePath_apply, hz, hR]
  have h := norm_le_of_le_exitBall h0 hule
  rw [GMCTilings.scalePath_apply, hus, norm_smul, norm_inv, Real.norm_of_nonneg hr'.le] at h
  rwa [inv_mul_le_iff₀ hr'] at h

/-! ### The product formula (Step 0 of Theorem L1B.8) -/

/-- `(z, ω) ↦ S_{z,r} ω` is measurable. -/
theorem measurable_scalePath_uncurry (r : ℝ≥0) :
    Measurable fun p : Euc d × BrownianPath d => GMCTilings.scalePath p.1 r p.2 := by
  refine ContinuousMap.measurable_iff_eval.mpr fun t => ?_
  simp only [GMCTilings.scalePath_apply]
  exact (continuous_const_smul _).measurable.comp
    (((measurable_eval_path _).comp measurable_snd).sub measurable_fst)

theorem shiftPath_apply_zero' (s : ℝ≥0) (ω : BrownianPath d) : shiftPath s ω 0 = ω s := by
  simp [shiftPath]

/-- Under `P_y`, `ω ↦ G(S_{ω_0, r} ω)` has the `P_0`-integral of `G` (Brownian scaling). -/
theorem lintegral_bm_scale_start (y : Euc d) {G : BrownianPath d → ℝ≥0∞} (hG : Measurable G) {r : ℝ≥0}
    (hr : 0 < r) : ∫⁻ ω, G (GMCTilings.scalePath (ω 0) r ω) ∂(bm y) = ∫⁻ ω, G ω ∂(bm 0) := by
  rw [lintegral_congr_ae ((ae_bm_eval_zero y).mono fun ω hω => by rw [hω])]
  rw [← lintegral_map hG (measurable_scalePath y r), bm_map_scalePath y y hr, sub_self, smul_zero]

theorem lintegral_const_mul_scale_start (y : Euc d) (c : ℝ≥0∞) {G : BrownianPath d → ℝ≥0∞} (hG : Measurable G)
    {r : ℝ≥0} (hr : 0 < r) : ∫⁻ ω, c * G (GMCTilings.scalePath (ω 0) r ω) ∂(bm y) = c * ∫⁻ ω, G ω ∂(bm 0) := by
  have h1 : Measurable fun ω' : BrownianPath d => ((ω' 0, ω') : Euc d × BrownianPath d) :=
    (measurable_eval_path 0).prodMk measurable_id
  have hm : Measurable fun ω' : BrownianPath d => G (GMCTilings.scalePath (ω' 0) r ω') :=
    (hG.comp (measurable_scalePath_uncurry r)).comp h1
  rw [lintegral_const_mul _ hm, lintegral_bm_scale_start _ hG hr]

/-- **The strong Markov product formula** (blueprint L1B, Theorem L1B.8 Step 0): for an `𝓕⁺`-stopping time `τ`, finite
`P_x`-a.s., and Borel `F, G ≥ 0`: `E_x[F(B_{·∧τ}) G(S_{B_τ, r} θ_τ B)] = E_x[F(B_{·∧τ})] E_0[G]`. -/
theorem lintegral_stopped_mul_scale_shift (x : Euc d) {τ : BrownianPath d → ℝ≥0∞}
    (hτ : IsStoppingTime (pathFiltPlus d) τ) (hfin : ∀ᵐ b ∂(bm x), τ b ≠ ⊤)
    {F G : BrownianPath d → ℝ≥0∞} (hF : Measurable F) (hG : Measurable G) {r : ℝ≥0} (hr : 0 < r) :
    ∫⁻ b, F (stoppedPath τ b) *
        G (GMCTilings.scalePath (b (τ b).toNNReal) r (shiftPath (τ b).toNNReal b)) ∂(bm x) =
      (∫⁻ b, F (stoppedPath τ b) ∂(bm x)) * ∫⁻ ω, G ω ∂(bm 0) := by
  have hset : ∀ᵐ b ∂(bm x), b ∈ {b | τ b < ⊤} := hfin.mono fun b h => lt_top_iff_ne_top.2 h
  have hrestrict : (bm x).restrict {b | τ b < ⊤} = bm x := Measure.restrict_eq_self_of_ae_mem hset
  set Gf : BrownianPath d × BrownianPath d → ℝ≥0∞ :=
    fun p => F p.1 * G (GMCTilings.scalePath (p.2 0) r p.2) with hGf_def
  have hGf : Measurable Gf := (hF.comp measurable_fst).mul (hG.comp ((measurable_scalePath_uncurry r).comp
    (((measurable_eval_path 0).comp measurable_snd).prodMk measurable_snd)))
  have hSM := lintegral_bm_strongMarkov x hτ (measurable_stoppedPath hτ) hGf
  rw [hrestrict] at hSM
  have e1 : ∀ b : BrownianPath d, Gf (stoppedPath τ b, shiftPath (τ b).toNNReal b) = F (stoppedPath τ b) *
      G (GMCTilings.scalePath (b (τ b).toNNReal) r (shiftPath (τ b).toNNReal b)) := fun b => by
    simp only [hGf_def, shiftPath_apply_zero']
  simp only [e1] at hSM
  rw [hSM]
  have hFm : Measurable fun b => F (stoppedPath τ b) :=
    hF.comp ((measurable_stoppedPath hτ).mono hτ.measurableSpace_le le_rfl)
  rw [← lintegral_mul_const _ hFm]
  refine lintegral_congr fun b => ?_
  simp only [hGf_def]
  exact lintegral_const_mul_scale_start (b (τ b).toNNReal) (F (stoppedPath τ b)) hG hr

end LBMHigherDim
