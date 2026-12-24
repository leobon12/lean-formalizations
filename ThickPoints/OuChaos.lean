import ThickPoints.SkelRT5
import ThickPoints.StatementCheckField
import LBMHigherDim.Field.Similarity
import LBMHigherDim.GMC.L1Phase.IsGMCOf
import LBMHigherDim.ConeLBM.Covariant.SeqSelect

/-!
# D19a: every version of the chaos is the canonical one

`main_D19a : RT5.StD19a`, without hypothesis. `h` is any representative of the field; `hbar = h - h_1(0)` is the normalized one.
* `ae_canonGMC_eq_smul`: a.s. `canonGMC b h = e^{b h_1(0)} canonGMC b hbar`, for every real `b`.
* `ae_integral_eq_canonGMC`: a chaos of `h` has a.s. the integral of `canonGMC b h`, for one test function.
* `eq_of_family`: a measure with the integrals of a locally finite measure which charges the unit ball, over a countable family, is this measure. The integrals of the cutoffs are not `0`, so the cutoffs are integrable: Lean's value `0` for functions which are not integrable leaves no gap.
* `ae_chaos_facts`: so a.s. a chaos is locally finite and charges every nonempty open set.
-/

set_option autoImplicit false
open MeasureTheory Filter Topology Set
open PositiveQMetric
open HigherDimLQGMetric (normLGFLaw addConst sphereAvg IsNormalizedLGF)
open LBMHigherDim (canonGMC)
open GMCTilings (cutoffBall vagueFam)

namespace ThickPoints.Ou

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- The representative with unit-sphere average `0`. -/
noncomputable def bar (g : Distribution d) : Distribution d := addConst g (-sphereAvg g 1 0)

theorem addConst_bar (g : Distribution d) : addConst (bar g) (sphereAvg g 1 0) = g := by
  have h := HigherDimLQGMetric.addConst_neg g (-sphereAvg g 1 0)
  rwa [neg_neg] at h

theorem isNormalizedLGF_bar (hd : 2 ≤ d) {h : Ω → Distribution d} (hh : IsLogField h P) : IsNormalizedLGF (fun ω => bar (h ω)) P :=
  (HigherDimLQGMetric.IsWholeSpaceLGF.wns_normalize hd hh).1

/-- **Constants**: a.s. `canonGMC b h = e^{b h_1(0)} canonGMC b (h - h_1(0))`. -/
theorem ae_canonGMC_eq_smul (hd : 2 ≤ d) (b : ℝ) {h : Ω → Distribution d} (hh : IsLogField h P) :
    ∀ᵐ ω ∂P, canonGMC b (h ω) = ENNReal.ofReal (Real.exp (b * sphereAvg (h ω) 1 0)) • canonGMC b (bar (h ω)) := by
  filter_upwards [(isNormalizedLGF_bar hd hh).1.ae_sphereAvg_addConst hd] with ω hω
  have := LBMHigherDim.canonGMC_addConst' b (bar (h ω)) (hω 1 one_pos 0) (sphereAvg (h ω) 1 0)
  rwa [addConst_bar] at this

/-- One test function: a chaos `M` of `h` has a.s. the integral of `canonGMC b h`. The two approximations differ by the factor `e^{b h_1(0)}`; no measurability of `M` is used. -/
theorem ae_integral_eq_canonGMC [IsProbabilityMeasure P] (hd : 2 ≤ d) {b : ℝ} (hb : 0 < b) (hb' : b < √(2 * d)) {h : Ω → Distribution d} (hh : IsLogField h P) {M : Ω → Measure (Space d)}
    (hM : IsChaos P b h M) {ψ : Space d → ℝ} (hψ : Continuous ψ) (hc : HasCompactSupport ψ) :
    ∀ᵐ ω ∂P, ∫ x, ψ x ∂(M ω) = ∫ x, ψ x ∂(canonGMC b (h ω)) := by
  have hn := isNormalizedLGF_bar hd hh
  obtain ⟨u, hu, h1⟩ := (hM ψ hψ hc (subset_univ _)).exists_seq_tendsto_ae'
  obtain ⟨v, hv, h2⟩ := ((LBMHigherDim.isGMCOf_canonGMC'' hd hb hb' hn ψ hψ hc (subset_univ _)).comp hu).exists_seq_tendsto_ae'
  filter_upwards [h1, h2, hh.ae_sphereAvg_addConst hd, ae_canonGMC_eq_smul hd b hh] with ω h1 h2 h3 h4
  set s := sphereAvg (h ω) 1 0 with hs
  have h5 : ∀ᶠ i in atTop, 0 < u (v i) := (hu.comp hv).eventually self_mem_nhdsWithin
  have h6 := h2.const_mul (Real.exp (b * s))
  have h7 : Tendsto (fun i => ∫ x, ψ x * (u (v i) ^ (b ^ 2 / 2) * Real.exp (b * sphereAvg (h ω) (u (v i)) x))) atTop
      (𝓝 (Real.exp (b * s) * ∫ x, ψ x ∂(canonGMC b (bar (h ω))))) := by
    refine h6.congr' (h5.mono fun i hi => ?_)
    simp only [Function.comp_apply]
    rw [← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only [bar]
    rw [h3 _ hi x, ← hs, show b * sphereAvg (h ω) (u (v i)) x = b * s + b * (sphereAvg (h ω) (u (v i)) x + -s) by ring, Real.exp_add]
    ring
  rw [tendsto_nhds_unique (h1.comp hv) h7, h4, integral_smul_measure, ENNReal.toReal_ofReal (Real.exp_pos _).le, smul_eq_mul]

theorem integrable_of_isLocallyFinite (ν : Measure (Space d)) [IsLocallyFiniteMeasure ν] (n : ℕ) : Integrable (cutoffBall d n) ν :=
  (GMCTilings.continuous_cutoffBall n).integrable_of_hasCompactSupport (GMCTilings.hasCompactSupport_cutoffBall n)

/-- A measure with the same integrals over the countable family as a locally finite measure which charges the balls is equal to it. No finiteness of `μ` is supposed. -/
theorem eq_of_family {μ ν : Measure (Space d)} [IsLocallyFiniteMeasure ν] (hpos : 0 < ν (Metric.ball 0 1))
    (h1 : ∀ n, ∫ x, cutoffBall d n x ∂μ = ∫ x, cutoffBall d n x ∂ν) (h2 : ∀ n k, ∫ x, vagueFam d n k x ∂μ = ∫ x, vagueFam d n k x ∂ν) : μ = ν := by
  have h3 : ∀ n : ℕ, 1 ≤ n → μ (Metric.closedBall 0 n) < ⊤ := fun n hn => by
    have hsub : Metric.ball (0 : Space d) 1 ⊆ Function.support (cutoffBall d n) := fun x hx => by
      have : cutoffBall d n x = 1 := GMCTilings.cutoffBall_eq_one (Metric.ball_subset_closedBall (Metric.ball_subset_ball (by exact_mod_cast hn) hx))
      rw [Function.mem_support, this]; exact one_ne_zero
    have h4 : 0 < ∫ x, cutoffBall d n x ∂ν :=
      (integral_pos_iff_support_of_nonneg (GMCTilings.cutoffBall_nonneg n) (integrable_of_isLocallyFinite ν n)).2 (hpos.trans_le (measure_mono hsub))
    have h5 : Integrable (cutoffBall d n) μ := by
      by_contra hc
      rw [← h1, integral_undef hc] at h4
      exact lt_irrefl _ h4
    refine lt_of_le_of_lt (measure_mono fun x hx => ?_) (h5.measure_norm_ge_lt_top one_pos)
    simp only [mem_ofPred_eq, GMCTilings.cutoffBall_eq_one hx, norm_one, le_refl]
  have : IsLocallyFiniteMeasure μ := ⟨fun x => by
    obtain ⟨n, hn⟩ := exists_nat_gt ‖x‖
    refine ⟨Metric.closedBall 0 ((n + 1 : ℕ) : ℝ), ?_, h3 _ (by omega)⟩
    refine mem_of_superset (Metric.isOpen_ball.mem_nhds ?_) Metric.ball_subset_closedBall
    rw [mem_ball_zero_iff]; push_cast; linarith⟩
  exact LBMHigherDim.eq_of_integral_vagueFam h2

/-- D19a for one field. -/
theorem ae_eq_canonGMC [IsProbabilityMeasure P] (hd : 2 ≤ d) {b : ℝ} (hb : 0 < b) (hb' : b < √(2 * d)) {h : Ω → Distribution d} (hh : IsLogField h P) {M : Ω → Measure (Space d)}
    (hM : IsChaos P b h M) : ∀ᵐ ω ∂P, M ω = canonGMC b (h ω) := by
  have hb2 : b ^ 2 < 2 * d := (Real.lt_sqrt hb.le).1 hb'
  have h1 : ∀ᵐ ω ∂P, ∀ n, ∫ x, cutoffBall d n x ∂(M ω) = ∫ x, cutoffBall d n x ∂(canonGMC b (h ω)) :=
    ae_all_iff.2 fun n => ae_integral_eq_canonGMC hd hb hb' hh hM (GMCTilings.continuous_cutoffBall n) (GMCTilings.hasCompactSupport_cutoffBall n)
  have h2 : ∀ᵐ ω ∂P, ∀ n k, ∫ x, vagueFam d n k x ∂(M ω) = ∫ x, vagueFam d n k x ∂(canonGMC b (h ω)) :=
    ae_all_iff.2 fun n => ae_all_iff.2 fun k => ae_integral_eq_canonGMC hd hb hb' hh hM (GMCTilings.continuous_vagueFam n k) (GMCTilings.hasCompactSupport_vagueFam n k)
  filter_upwards [h1, h2, ae_canonGMC_eq_smul hd b hh, ConformalDimension.Chaos.chaos_fullSupport hd hb hb2 (isNormalizedLGF_bar hd hh)] with ω h1 h2 h3 h4
  have := ConformalDimension.Chaos.chaos_isLocallyFinite hd b (h ω)
  refine eq_of_family ?_ h1 h2
  rw [h3, Measure.smul_apply, smul_eq_mul]
  exact ENNReal.mul_pos (ENNReal.ofReal_pos.2 (Real.exp_pos _)).ne' (h4 _ Metric.isOpen_ball ⟨0, Metric.mem_ball_self one_pos⟩).ne'

/-- A.s. a chaos is locally finite and charges every nonempty open set. -/
theorem ae_chaos_facts [IsProbabilityMeasure P] (hd : 2 ≤ d) {b : ℝ} (hb : 0 < b) (hb' : b < √(2 * d)) {h : Ω → Distribution d} (hh : IsLogField h P) {M : Ω → Measure (Space d)}
    (hM : IsChaos P b h M) : ∀ᵐ ω ∂P, IsLocallyFiniteMeasure (M ω) ∧ ∀ U : Set (Space d), IsOpen U → U.Nonempty → 0 < M ω U := by
  filter_upwards [ae_eq_canonGMC hd hb hb' hh hM, ae_canonGMC_eq_smul hd b hh,
    ConformalDimension.Chaos.chaos_fullSupport hd hb ((Real.lt_sqrt hb.le).1 hb') (isNormalizedLGF_bar hd hh)] with ω h1 h2 h3
  refine ⟨h1 ▸ ConformalDimension.Chaos.chaos_isLocallyFinite hd b (h ω), fun U hU hne => ?_⟩
  rw [h1, h2, Measure.smul_apply, smul_eq_mul]
  exact ENNReal.mul_pos (ENNReal.ofReal_pos.2 (Real.exp_pos _)).ne' (h3 U hU hne).ne'

/-- **D19a**: every version of the chaos is the canonical one, for every representative of the field. -/
theorem main_D19a.{u} : RT5.StD19a.{u} := fun hd _ hb hb' _ _ _ _ _ _ hh hM => ae_eq_canonGMC hd hb hb' hh hM

end ThickPoints.Ou
