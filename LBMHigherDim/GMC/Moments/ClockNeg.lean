import LBMHigherDim.GMC.Moments.ClockLaplace
import LBMHigherDim.LBM.Increase
import LBMHigherDim.GMC.L1Phase.IsGMCOf

/-!
# Negative moments of the clock at `τ_{1/2}` (blueprint L1B, Theorem L1B.8)

* `IsGMCLimitOf.smoothingIneq_halfClock`: Step 2 (`δ → 0` along the dyadic levels that DEFINE `pcafClock`, on
  `ClockExists`): the smoothing inequality `L(s) ≤ E[L(s κ e^{G − v/2})²]` for `Y = F_{τ_{1/2}}` under `P ⊗ P_0`;
* `lintegral_halfClock_rpow_neg_lt_top`: for the LBM measure `µ_{h,α}` (`lbmGMC d γ`), on the canonical field,
  `E ⊗ E_0[F_{τ_{1/2}}^{−q}] < ∞` for every `q > 0` (Step 3: positivity from the strict increase (B3),
  `ae_strictMono_pcafClock`; Step 4: Prop L1B.4, `lintegral_rpow_neg_lt_top_of_smoothing`).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped ENNReal NNReal

namespace LBMHigherDim

open BouRabeeGwynne ParameterizedWalk HigherDimLQGMetric
open HigherDimLFPP (Rd)

variable {d : ℕ}

/-- Laplace transforms converge along an a.s. convergent sequence of nonnegative variables. -/
theorem tendsto_laplace_of_ae {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {Yk : ℕ → Ω' → ℝ} {Y : Ω' → ℝ} (hYk : ∀ k, Measurable (Yk k)) (hYk0 : ∀ k ω, 0 ≤ Yk k ω)
    (hlim : ∀ᵐ ω ∂P', Tendsto (fun k => Yk k ω) atTop (𝓝 (Y ω))) {s : ℝ} (hs : 0 ≤ s) :
    Tendsto (fun k => laplace P' (Yk k) s) atTop (𝓝 (laplace P' Y s)) := by
  refine tendsto_integral_of_dominated_convergence (fun _ => (1 : ℝ))
    (fun k => (Real.measurable_exp.comp ((hYk k).const_mul s).neg).aestronglyMeasurable) (integrable_const 1)
    (fun k => Eventually.of_forall fun ω => ?_) ?_
  · rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.exp_le_one_iff, neg_nonpos]
    exact mul_nonneg hs (hYk0 k ω)
  · filter_upwards [hlim] with ω hω
    exact (Real.continuous_exp.tendsto _).comp ((hω.const_mul s).neg)

section Generic

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  {X : ℝ → Ω → EuclideanSpace ℝ (Fin d) → ℝ} {C : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
  {β : ℝ} {μ : Ω → Measure (EuclideanSpace ℝ (Fin d))}

/-- **Theorem L1B.8, Step 2**: the smoothing inequality for `Y = F_{τ_{1/2}}[µ_ω](b)` under `P ⊗ P_0`. -/
theorem IsGMCLimitOf.smoothingIneq_halfClock (hd : 2 ≤ d) (hμ : IsGMCLimitOf P X β μ)
    (hX : IsLogCorrFamily P X C β) (hβ : 0 < β) (hlf : ∀ ω, IsLocallyFiniteMeasure (μ ω)) (hμm : Measurable μ)
    (hex : ∀ᵐ q ∂(P.prod (bm 0)), GMCTilings.ClockExists (μ q.1) q.2) :
    ∃ κ : ℝ, 0 < κ ∧ ∃ v : ℝ≥0, 0 < v ∧ SmoothingIneq (P.prod (bm 0)) (fun q => halfClock (μ q.1) q.2) κ v := by
  obtain ⟨κ, hκ, v, hv, H⟩ := hμ.laplace_halfClockApprox_le hd hX hβ hlf hμm
  refine ⟨κ, hκ, v, hv, fun s hs => ?_⟩
  have hP : IsProbabilityMeasure P := (hX.field 1 one_pos le_rfl).isProbabilityMeasure
  have hYm : ∀ k, Measurable fun q : Ω × BrownianPath d => halfClockApprox (μ q.1) k q.2 :=
    fun k => measurable_halfClockApprox_family hμm hlf k
  have hY0 : ∀ k (q : Ω × BrownianPath d), 0 ≤ halfClockApprox (μ q.1) k q.2 := fun k q => by
    haveI := hlf q.1; exact halfClockApprox_nonneg _ _ _
  have hlim : ∀ᵐ q ∂(P.prod (bm 0)), Tendsto (fun k => halfClockApprox (μ q.1) k q.2) atTop
      (𝓝 (halfClock (μ q.1) q.2)) := hex.mono fun q h => tendsto_halfClockApprox h
  have hT : ∀ x : ℝ, 0 ≤ x → Tendsto (fun k => laplace (P.prod (bm 0))
      (fun q => halfClockApprox (μ q.1) k q.2) x) atTop
      (𝓝 (laplace (P.prod (bm 0)) (fun q => halfClock (μ q.1) q.2) x)) :=
    fun x hx => tendsto_laplace_of_ae hYm hY0 hlim hx
  have hL := (hT s hs).comp (tendsto_add_atTop_nat 4)
  have ha0 : ∀ w : ℝ, 0 ≤ s * (κ * Real.exp (w - v / 2)) := fun w =>
    mul_nonneg hs (mul_nonneg hκ.le (Real.exp_pos _).le)
  have ham : Measurable fun w : ℝ => s * (κ * Real.exp (w - v / 2)) :=
    measurable_const.mul (measurable_const.mul (Real.measurable_exp.comp (measurable_id.sub_const _)))
  have hR : Tendsto (fun j : ℕ => ∫ w, laplace (P.prod (bm 0)) (fun q => halfClockApprox (μ q.1) (j + 1) q.2)
      (s * (κ * Real.exp (w - v / 2))) ^ 2 ∂(gaussianReal 0 v)) atTop
      (𝓝 (∫ w, laplace (P.prod (bm 0)) (fun q => halfClock (μ q.1) q.2) (s * (κ * Real.exp (w - v / 2))) ^ 2
        ∂(gaussianReal 0 v))) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => (1 : ℝ))
      (fun j => (((measurable_laplace (hYm (j + 1))).comp ham).pow_const 2).aestronglyMeasurable)
      (integrable_const 1) (fun j => Eventually.of_forall fun w => ?_) (Eventually.of_forall fun w => ?_)
    · rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      exact pow_le_one₀ (laplace_nonneg _) (laplace_le_one (hY0 (j + 1)) (ha0 w))
    · exact (((hT _ (ha0 w)).comp (tendsto_add_atTop_nat 1)).pow 2)
  exact le_of_tendsto_of_tendsto' hL hR fun j => H j s hs

end Generic

/-! ### The LBM measure -/

section LBM

variable {γ : ℝ}

theorem Subcritical.alpha_sq_lt (hγ : Subcritical d γ) : GMCTilings.alpha d γ ^ 2 < 2 * d := by
  have h := hγ.alpha_lt_sqrt
  have h0 := hγ.alpha_pos
  have h2 : (0 : ℝ) ≤ 2 * (d : ℝ) := by positivity
  have h3 : GMCTilings.alpha d γ ^ 2 < Real.sqrt (2 * (d : ℝ)) ^ 2 := by gcongr
  rwa [Real.sq_sqrt h2] at h3

/-- The `L¹`-phase input, now proved (LBM-GMC1, `canonL1PhaseInput`), in the form the LBM block uses. -/
theorem Subcritical.l1Phase (hγ : Subcritical d γ) :
    (d : ℝ) ≤ GMCTilings.alpha d γ ^ 2 → CanonL1PhaseInput.{0} d (GMCTilings.alpha d γ) :=
  fun _ => canonL1PhaseInput hγ.two_le hγ.alpha_pos hγ.alpha_sq_lt

/-- A.s. on the canonical field and `P_0`-a.s., the clock of the LBM measure exists along the path. -/
theorem ae_clockExists_lbmGMC_prod (hγ : Subcritical d γ) :
    ∀ᵐ z ∂((normLGFLaw d).prod (bm (0 : Euc d))), GMCTilings.ClockExists (lbmGMC d γ z.1) z.2 := by
  have hd := hγ.two_le
  have := isProbabilityMeasure_normLGFLaw hd
  have hlf : ∀ g, IsLocallyFiniteMeasure (lbmGMC d γ g) := fun g => isLocallyFiniteMeasure_canonGMC hd _ g
  refine (Measure.ae_prod_mem_iff_ae_ae_mem (measurableSet_clockExists_family (measurable_lbmGMC d γ) hlf)).2 ?_
  filter_upwards [ae_isKatoPB_lbmGMC hγ (momFieldFacts hd) hγ.l1Phase (isNormalizedLGF_normLGFLaw hd)] with g hK
  have hK' : IsKatoPB (lbmGMC d γ g) := hK
  exact PCAF.ae_clockExists hd (bmMarkovPlus d) (bmOccupation hd) (greenBallFacts hd) hK' 0

/-- A good path exits `B(0, 1/2)` at a positive time. -/
theorem GoodPath.exitBall_toNNReal_pos {b : BrownianPath d} (hb : GoodPath b) : 0 < (exitBall (1 / 2) b).toNNReal := by
  rcases (zero_le : (0 : ℝ≥0) ≤ (exitBall (1 / 2) b).toNNReal).lt_or_eq with h | h
  · exact h
  · have h1 := PCAF.exitBall_not_mem hb.2
    rw [← h, hb.1] at h1
    exact absurd (mem_ball_self (by norm_num : (0 : ℝ) < 1 / 2)) h1

/-- **Step 3 of Theorem L1B.8 (positivity)**: a.s. `F_{τ_{1/2}} > 0` (from the strict increase (B3)). -/
theorem ae_halfClock_pos (hγ : Subcritical d γ) :
    ∀ᵐ z ∂((normLGFLaw d).prod (bm (0 : Euc d))), 0 < halfClock (lbmGMC d γ z.1) z.2 := by
  have hd := hγ.two_le
  have := isProbabilityMeasure_normLGFLaw hd
  have hlf : ∀ g, IsLocallyFiniteMeasure (lbmGMC d γ g) := fun g => isLocallyFiniteMeasure_canonGMC hd _ g
  have hm : MeasurableSet {z : DistRd d × BrownianPath d | 0 < halfClock (lbmGMC d γ z.1) z.2} :=
    measurableSet_lt measurable_const (measurable_halfClock_family (measurable_lbmGMC d γ) hlf)
  refine (Measure.ae_prod_mem_iff_ae_ae_mem hm).2 ?_
  filter_upwards [ae_strictMono_pcafClock hγ (momFieldFacts hd) hγ.l1Phase,
    ae_isKatoPB_lbmGMC hγ (momFieldFacts hd) hγ.l1Phase (isNormalizedLGF_normLGFLaw hd)] with g hg hK
  have hK' : IsKatoPB (lbmGMC d γ g) := hK
  filter_upwards [hg 0, ae_goodPath hd, PCAF.ae_clockExists hd (bmMarkovPlus d) (bmOccupation hd)
    (greenBallFacts hd) hK' 0] with b hz hb hex
  haveI := hlf g
  show 0 < halfClock (lbmGMC d γ g) b
  unfold halfClock
  have h1 : 0 < pcafClock (lbmGMC d γ g) b (exitBall (1 / 2) b).toNNReal :=
    lt_of_le_of_lt (by positivity) (hz hb.exitBall_toNNReal_pos)
  rw [← PCAF.coe_clock_eq_pcafClock hex] at h1 ⊢
  exact_mod_cast h1

/-- **Theorem L1B.8 (negative moments of the clock at the exit time; GMC-14)**, with the exit time of `B(0, 1/2)`:
on the canonical field, `E ⊗ E_0[F_{τ_{1/2}}^{−q}] < ∞` for every `q > 0`, for the LBM measure `µ_{h,α}`,
`α = α(d, γ)`, every subcritical `γ` and every `d ≥ 2`. -/
theorem lintegral_halfClock_rpow_neg_lt_top (hγ : Subcritical d γ) {q : ℝ} (hq : 0 < q) :
    ∫⁻ z, ENNReal.ofReal (halfClock (lbmGMC d γ z.1) z.2) ^ (-q) ∂((normLGFLaw d).prod (bm (0 : Euc d))) < ⊤ := by
  have hd := hγ.two_le
  have := isProbabilityMeasure_normLGFLaw hd
  have hn := isNormalizedLGF_normLGFLaw hd
  have hgmc : IsGMCOf (normLGFLaw d) (GMCTilings.alpha d γ) id Set.univ
      (fun g => canonGMC (GMCTilings.alpha d γ) (id g)) :=
    canonIsGMCOfInput_of_subcritical hd hγ.l1Phase hn
  have hμ := isGMCLimitOf_canonGMC hgmc
  have hX := isLogCorrFamily_sphereAvg (momFieldFacts hd) hn (GMCTilings.alpha d γ)
  have hβ : 0 < GMCTilings.alpha d γ ^ 2 := by have := hγ.alpha_pos; positivity
  have hlf : ∀ g : DistRd d, IsLocallyFiniteMeasure (canonGMC (GMCTilings.alpha d γ) (id g)) :=
    fun g => isLocallyFiniteMeasure_canonGMC hd _ _
  have hμm : Measurable fun g : DistRd d => canonGMC (GMCTilings.alpha d γ) (id g) := measurable_lbmGMC d γ
  obtain ⟨κ, hκ, v, hv, hsm⟩ := hμ.smoothingIneq_halfClock hd hX hβ hlf hμm (ae_clockExists_lbmGMC_prod hγ)
  have hYm : Measurable fun z : DistRd d × BrownianPath d => halfClock (lbmGMC d γ z.1) z.2 :=
    measurable_halfClock_family hμm hlf
  have hpos : 0 < ((normLGFLaw d).prod (bm (0 : Euc d))) {z | 0 < halfClock (lbmGMC d γ z.1) z.2} := by
    have hs : MeasurableSet {z : DistRd d × BrownianPath d | 0 < halfClock (lbmGMC d γ z.1) z.2} :=
      measurableSet_lt measurable_const hYm
    have h1 := ae_iff.1 (ae_halfClock_pos hγ)
    have h2 : ((normLGFLaw d).prod (bm (0 : Euc d))) {z | 0 < halfClock (lbmGMC d γ z.1) z.2} = 1 :=
      (prob_compl_eq_zero_iff hs).1 (by simpa [Set.compl_def] using h1)
    rw [h2]; exact one_pos
  exact lintegral_rpow_neg_lt_top_of_smoothing hYm (fun z => halfClock_nonneg _ _) hpos hκ hv hsm hq

end LBM

end LBMHigherDim
