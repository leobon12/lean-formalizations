import PositiveQMetric.S10.LimitFineMoment
import PositiveQMetric.S14.BridgedStrongHind
import PositiveQMetric.S14.B_ProfileComparison
import PositiveQMetric.S18.AssemblyActivity
import PositiveQMetric.S19.Rescaling
import HigherDimLQGMetric.Thm13.Coupling

/-!
# PR-SV-10 round 6 (ruling Q28): `PowerFineEdgeMoments p Ecan` for I15's input R1

PR-SV-14's `i15_R1_of_fineEdge` (`S14/BridgedStrongHind.lean`) needs, for every canonical strong
normalized rule `Ecan`, the fine-edge upper moments at the POWER profile `i15PowerProfile p`
(`r ↦ r^{ξQ}`) and the measurability of each label (`PowerFineEdgeMoments p Ecan`).

Route: transfer between the profiles. Round 4 proved the moments at the tight profile
`c = s10lRuleProfile p E` (`s10l_ruleFineMoment`). For a STRONG canonical rule the tight profile is
at most a constant times the power profile (`s10l_ruleProfile_le_power`): this is SV-14.21's
covariance-to-profile bridge `raw_profile_le_power_of_exact_covariance` (exact covariance (1.4)
and the scale invariance of the normalized field), whose crossing-quantile input
`CanonicalCrossingQuantilesInput` holds at the tight profile on the rule's coupled limit:

* lower quantiles at every scale, by Markov from the inverse crossing moments
  (`s10l_raw_cross_momentK`), since the constrained crossing dominates §13's `cross`;
* upper quantiles at every scale, by Markov from Theorem 11.1(3) for coupled limits
  (`s10l_raw_upper_moment`) at two points of the inner and outer cubical spheres.

Since the label is `W / c(ρ)`, `label_power ≤ R · label_tight`, so the moments transfer with the
same exponent (`s10l_powerFineEdgeMoments`). Measurability is round 4's
`s10l_ruleFineEdgeMeas`, which holds for every profile.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace PositiveQMetric.S14

open S11 Bridges Interfaces Assembly LQGMetric.MetricGeometry
open HigherDimLFPP HigherDimLFPP.Perc

attribute [local instance] epigraphBorel

variable {p : Parameters}

/-! ## Two probabilistic helpers -/

/-- **Markov at a uniform level**: a uniform bound on `∫ X^q` gives a uniform level `t` above which
`X` lies with probability at most `1/4`. -/
theorem s10l_markov_quarter {Ω : Type*} [MeasurableSpace Ω] {q : ℝ} (hq : 0 < q) {M : ℝ≥0∞}
    (hM : M ≠ ⊤) :
    ∃ t : ℝ, 0 < t ∧ ∀ (μ : Measure Ω) (X : Ω → ℝ≥0∞), AEMeasurable X μ →
      ∫⁻ ω, X ω ^ q ∂μ ≤ M → μ {ω | ENNReal.ofReal t ≤ X ω} ≤ 1 / 4 := by
  refine ⟨(4 * M.toReal + 1) ^ (1 / q), by positivity, fun μ X hX hXM => ?_⟩
  set t := (4 * M.toReal + 1) ^ (1 / q) with ht
  have ht0 : 0 < t := by positivity
  have htq : ENNReal.ofReal t ^ q = ENNReal.ofReal (4 * M.toReal + 1) := by
    rw [ENNReal.ofReal_rpow_of_nonneg ht0.le hq.le, ht, ← Real.rpow_mul (by positivity),
      one_div_mul_cancel hq.ne', Real.rpow_one]
  have hsub : {ω | ENNReal.ofReal t ≤ X ω} ⊆ {ω | ENNReal.ofReal t ^ q ≤ X ω ^ q} :=
    fun ω hω => ENNReal.rpow_le_rpow hω hq.le
  have hne0 : ENNReal.ofReal t ^ q ≠ 0 := by
    rw [htq]; exact (ENNReal.ofReal_pos.mpr (by positivity)).ne'
  have hnet : ENNReal.ofReal t ^ q ≠ ⊤ := by rw [htq]; exact ENNReal.ofReal_ne_top
  refine (measure_mono hsub).trans
    ((meas_ge_le_lintegral_div (hX.pow_const q) hne0 hnet).trans ?_)
  rw [htq]
  refine ENNReal.div_le_of_le_mul (hXM.trans ?_)
  have e : (1 / 4 : ℝ≥0∞) = ENNReal.ofReal (1 / 4) := by
    rw [ENNReal.ofReal_div_of_pos (by norm_num), ENNReal.ofReal_one, ENNReal.ofReal_ofNat]
  rw [e, ← ENNReal.ofReal_mul (by norm_num)]
  calc M = ENNReal.ofReal M.toReal := (ENNReal.ofReal_toReal hM).symm
    _ ≤ _ := ENNReal.ofReal_le_ofReal (by nlinarith [ENNReal.toReal_nonneg (a := M)])

/-- A set whose complement is covered by an event of probability at most `1/4` has probability at
least `3/4` (no measurability needed). -/
theorem s10l_three_quarter {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {A B : Set Ω} (hAB : Aᶜ ⊆ B) (hB : μ B ≤ 1 / 4) :
    (3 / 4 : ℝ≥0∞) ≤ μ A := by
  have h1 : (1 : ℝ≥0∞) ≤ μ A + μ B := by
    calc (1 : ℝ≥0∞) = μ univ := measure_univ.symm
      _ = μ (A ∪ Aᶜ) := by rw [union_compl_self]
      _ ≤ μ A + μ Aᶜ := measure_union_le _ _
      _ ≤ μ A + μ B := add_le_add le_rfl (measure_mono hAB)
  by_contra hlt
  push Not at hlt
  have hBt : μ B ≠ ⊤ := ne_top_of_le_ne_top (by norm_num) hB
  have h2 : μ A + μ B < 3 / 4 + 1 / 4 := ENNReal.add_lt_add_of_lt_of_le hBt hlt hB
  have h3 : (3 / 4 : ℝ≥0∞) + 1 / 4 = 1 := by
    rw [ENNReal.div_add_div_same, show (3 : ℝ≥0∞) + 1 = 4 by norm_num,
      ENNReal.div_self (by norm_num) (by norm_num)]
  rw [h3] at h2
  exact absurd h1 (not_le.mpr h2)

/-! ## The tight profile is at most the power profile -/

/-- **For a strong canonical rule the tight profile is dominated by the power profile**:
`s10lRuleProfile p E r ≤ R · r^{ξQ}` for all `r > 0` (SV-14.21's covariance bridge, with the
crossing quantiles from Theorem 11.1(1),(3) for coupled limits). -/
theorem s10l_ruleProfile_le_power [NeZero p.d] (H : XferS11Inputs p) (est : UniformEstimates p)
    {E : Rule p} (hE : Canonical p E) (hEs : Strong p E) :
    ∃ R : ℝ, 0 < R ∧ ∀ r : ℝ, 0 < r → s10lRuleProfile p E r ≤ R * r ^ (p.ξ.1 * Q p) := by
  obtain ⟨C, hC, hDC⟩ := s10lRuleSeq_spec hE
  have : IsProbabilityMeasure C.P := hC.2.1
  set ε := s10lRuleSeq p E with hεdef
  set c := s10lRuleProfile p E with hcdef
  have hcpos : ∀ r, 0 < r → 0 < c r := s10l_ruleProfile_pos est hE
  have hh : HigherDimLQGMetric.IsNormalizedLGF C.field C.P :=
    HigherDimLQGMetric.l8_isNormalizedLGF_of_map_eq hC.2.2.2.1 (s19_isNormalizedLGF_id p)
      (by rw [Measure.map_id]; exact hC.2.2.2.2.1)
  have hfm : Measurable C.field := hC.2.2.2.1
  have hepi : Measurable fun ω => epi (C.metric ω) := hC.2.2.2.2.2.1
  have hsymm : Continuous fun x : Space p.d => (coordEquiv p.d).symm x :=
    PiLp.continuous_ofLp 2 _
  -- the reference geometry: a closed cubical box and two cubical spheres
  set U : Set (Space p.d) := coordEquiv p.d '' Metric.closedBall (0 : Fin p.d → ℝ) 3 with hU
  set K₁ : Set (Space p.d) := coordEquiv p.d '' Metric.sphere (0 : Fin p.d → ℝ) 1 with hK₁
  set K₂ : Set (Space p.d) := coordEquiv p.d '' Metric.sphere (0 : Fin p.d → ℝ) 2 with hK₂
  have hUc : IsCompact U := (isCompact_closedBall _ _).image (continuous_coordEquiv p.d)
  have hK₁c : IsCompact K₁ := (isCompact_sphere _ _).image (continuous_coordEquiv p.d)
  have hK₂c : IsCompact K₂ := (isCompact_sphere _ _).image (continuous_coordEquiv p.d)
  have hBorel := closedCrossingBorelInput_of_compact p U K₁ K₂ hUc hK₁c hK₂c E hE.1
  -- the unit geometry of the upper moment
  set Vs : Set (Space p.d) := coordEquiv p.d '' Metric.ball (0 : Fin p.d → ℝ) (5 / 2) with hVs
  have hVo : IsOpen Vs := by
    rw [hVs, Equiv.image_eq_preimage_symm]
    exact Metric.isOpen_ball.preimage hsymm
  let V : TopologicalSpace.Opens (Space p.d) := ⟨Vs, hVo⟩
  have hVc : IsConnected (V : Set (Space p.d)) :=
    ((convex_ball (0 : Fin p.d → ℝ) (5 / 2)).isConnected
      (Metric.nonempty_ball.mpr (by norm_num))).image _ (continuous_coordEquiv p.d).continuousOn
  set Kc : Set (Space p.d) := coordEquiv p.d '' Metric.closedBall (0 : Fin p.d → ℝ) (5 / 2)
    with hKc
  have hKcc : IsCompact Kc := (isCompact_closedBall _ _).image (continuous_coordEquiv p.d)
  have hVK : (V : Set (Space p.d)) ⊆ Kc := image_mono Metric.ball_subset_closedBall
  set u1 : Fin p.d → ℝ := fun _ => 1 with hu1
  set u2 : Fin p.d → ℝ := fun _ => 2 with hu2
  have hnu1 : ‖u1‖ = 1 := by rw [hu1, pi_norm_const]; norm_num
  have hnu2 : ‖u2‖ = 2 := by rw [hu2, pi_norm_const]; norm_num
  have hx1V : coordEquiv p.d u1 ∈ (V : Set (Space p.d)) :=
    ⟨u1, by rw [mem_ball_zero_iff, hnu1]; norm_num, rfl⟩
  have hy1V : coordEquiv p.d u2 ∈ (V : Set (Space p.d)) :=
    ⟨u2, by rw [mem_ball_zero_iff, hnu2]; norm_num, rfl⟩
  have hx1K : coordEquiv p.d u1 ∈ K₁ := ⟨u1, mem_sphere_zero_iff_norm.mpr hnu1, rfl⟩
  have hy1K : coordEquiv p.d u2 ∈ K₂ := ⟨u2, mem_sphere_zero_iff_norm.mpr hnu2, rfl⟩
  -- the moments and their Markov levels
  obtain ⟨Mi, hMi, hinv⟩ := s10l_raw_cross_momentK H est (q := 1) one_pos
  obtain ⟨t1, ht1, hmk1⟩ := s10l_markov_quarter (Ω := C.Ω) one_pos hMi.ne
  obtain ⟨q, hq, hU1⟩ := s10l_raw_upper_moment est
  obtain ⟨Mu, hMu, hup⟩ := hU1 V hVc _ _ hx1V hy1V Kc hKcc hVK
  obtain ⟨t2, ht2, hmk2⟩ := s10l_markov_quarter (Ω := C.Ω) hq hMu
  have hnull : C.P {ω | E (C.field ω) ≠ C.metric ω} = 0 := ae_iff.mp hDC
  have hquant : CanonicalCrossingQuantilesInput p C.P C.field E c U K₁ K₂ := by
    refine ⟨t1⁻¹, t2, inv_pos.mpr ht1, ht2, fun r => ⟨?_, ?_⟩⟩
    · -- lower quantile: the constrained crossing dominates `cross`
      set Xi : C.Ω → ℝ≥0∞ := fun ω => ENNReal.ofReal (s10lPUnit p ε r.1 0 (C.field ω)) /
        S13.cross (C.metric ω).toExtMetric 0 r.1 (2 * r.1) with hXi
      have hXim : AEMeasurable Xi C.P := by
        refine (Measurable.div ?_ (measurable_cross_of_epi hepi 0 r.1 (2 * r.1))).aemeasurable
        exact ENNReal.measurable_ofReal.comp (measurable_const.mul (Real.measurable_exp.comp
          (measurable_const.mul ((HigherDimLQGMetric.measurable_sphereAvg_left _ _).comp hfm))))
      have hb := hmk1 C.P Xi hXim (hinv ε C hC r 0)
      refine s10l_three_quarter C.P (B := {ω | ENNReal.ofReal t1 ≤ Xi ω} ∪
        {ω | E (C.field ω) ≠ C.metric ω}) ?_
        ((measure_union_le _ _).trans (by rw [hnull, add_zero]; exact hb))
      intro ω hω
      by_cases hEq : E (C.field ω) = C.metric ω
      · left
        by_contra hlt
        apply hω
        simp only [mem_ofPred_eq, not_le] at hlt ⊢
        set P := s10lPUnit p ε r.1 0 (C.field ω) with hP
        set X := S13.cross (C.metric ω).toExtMetric 0 r.1 (2 * r.1) with hXdef
        have hP0 : 0 < P := by
          rw [hP, s10lPUnit]; exact mul_pos (hcpos _ r.2) (Real.exp_pos _)
        change ENNReal.ofReal P / X < ENNReal.ofReal t1 at hlt
        have h1 : ENNReal.ofReal P < ENNReal.ofReal t1 * X :=
          (ENNReal.div_lt_iff (a := ENNReal.ofReal t1) (b := X) (c := ENNReal.ofReal P)
            (Or.inr (ENNReal.ofReal_pos.mpr hP0).ne') (Or.inr ENNReal.ofReal_ne_top)).mp hlt
        have h2 : ENNReal.ofReal (t1⁻¹ * c r.1 *
            Real.exp (p.ξ.1 * HigherDimLQGMetric.sphereAvg (C.field ω) r.1 0)) ≤ X := by
          have e : t1⁻¹ * c r.1 * Real.exp (p.ξ.1 *
              HigherDimLQGMetric.sphereAvg (C.field ω) r.1 0) = t1⁻¹ * P := by
            rw [hP, s10lPUnit, mul_assoc]
            rfl
          rw [e, ENNReal.ofReal_mul (inv_pos.mpr ht1).le]
          calc ENNReal.ofReal t1⁻¹ * ENNReal.ofReal P
              ≤ ENNReal.ofReal t1⁻¹ * (ENNReal.ofReal t1 * X) := mul_le_mul' le_rfl h1.le
            _ = X := by
              rw [← mul_assoc, ← ENNReal.ofReal_mul (inv_pos.mpr ht1).le,
                inv_mul_cancel₀ ht1.ne', ENNReal.ofReal_one, one_mul]
        refine h2.trans ?_
        rw [hEq]
        unfold Assembly.internalSetDist
        refine le_iInf₂ fun x hx => le_iInf₂ fun y hy => ?_
        obtain ⟨_, ⟨u, hu, rfl⟩, rfl⟩ := hx
        obtain ⟨_, ⟨v, hv, rfl⟩, rfl⟩ := hy
        have hxs : r.1 • coordEquiv p.d u ∈ HigherDimLQGMetric.DGZ.lsph (0 : Space p.d) r.1 := by
          rw [mem_lsph_iff _ r.2]
          show ‖r.1 • u - 0‖ = r.1
          rw [sub_zero, norm_smul, Real.norm_of_nonneg r.2.le, mem_sphere_zero_iff_norm.mp hu,
            mul_one]
        have hys : r.1 • coordEquiv p.d v ∈
            HigherDimLQGMetric.DGZ.lsph (0 : Space p.d) (2 * r.1) := by
          rw [mem_lsph_iff _ (by linarith [r.2])]
          show ‖r.1 • v - 0‖ = 2 * r.1
          rw [sub_zero, norm_smul, Real.norm_of_nonneg r.2.le, mem_sphere_zero_iff_norm.mp hv,
            mul_comm]
        rw [hXdef]
        unfold S13.cross
        refine (iInf₂_le _ hxs).trans ((iInf₂_le _ hys).trans ?_)
        unfold Assembly.internal
        exact edist_le_internalEDist ((C.metric ω).toExtMetric.pt '' ((fun x => r.1 • x) '' U))
          _ _
      · exact Or.inr hEq
    · -- upper quantile: from Theorem 11.1(3) at two points of the cubical spheres
      set W : Set (Space p.d) := coordEquiv p.d '' Metric.ball (0 : Fin p.d → ℝ) (3 * r.1)
        with hW
      have hWo : IsOpen W := by
        rw [hW, Equiv.image_eq_preimage_symm]
        exact Metric.isOpen_ball.preimage hsymm
      have hWK : IsCompact (coordEquiv p.d '' Metric.closedBall (0 : Fin p.d → ℝ) (3 * r.1)) :=
        (isCompact_closedBall _ _).image (continuous_coordEquiv p.d)
      have hWcl : IsCompact (closure W) :=
        hWK.of_isClosed_subset isClosed_closure
          (closure_minimal (image_mono Metric.ball_subset_closedBall) hWK.isClosed)
      have himg : (fun u => (0 : Space p.d) + r.1 • u) '' Kc ⊆ W := by
        rintro _ ⟨_, ⟨u, hu, rfl⟩, rfl⟩
        refine ⟨r.1 • u, ?_, ?_⟩
        swap
        · show coordEquiv p.d (r.1 • u) = 0 + r.1 • coordEquiv p.d u
          rw [zero_add]
          rfl
        rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg r.2.le]
        have := mem_closedBall_zero_iff.mp hu
        nlinarith [r.2]
      have hWU : W ⊆ (fun x => r.1 • x) '' U := by
        rintro _ ⟨v, hv, rfl⟩
        refine ⟨coordEquiv p.d (r.1⁻¹ • v), ⟨r.1⁻¹ • v, ?_, rfl⟩, ?_⟩
        · rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (inv_pos.mpr r.2).le]
          have := mem_ball_zero_iff.mp hv
          rw [inv_mul_le_iff₀ r.2]
          linarith
        · show coordEquiv p.d (r.1 • (r.1⁻¹ • v)) = coordEquiv p.d v
          rw [smul_smul, mul_inv_cancel₀ r.2.ne', one_smul]
      set Xu : C.Ω → ℝ≥0∞ := fun ω =>
        (C.metric ω).toExtMetric.weightedDistOn (fun _ => 1) W
          ((0 : Space p.d) + r.1 • coordEquiv p.d u1, (0 : Space p.d) + r.1 • coordEquiv p.d u2) /
        ENNReal.ofReal (s10lProfile p ε r.1 * Real.exp (p.ξ.1 *
          HigherDimLQGMetric.sphereAvg (C.field ω) r.1 0)) with hXu
      have hXum : AEMeasurable Xu C.P := by
        refine (Measurable.div (s10l_measurable_weightedOpen hepi continuous_const
          (fun _ => one_pos) hWo hWcl _ _) ?_).aemeasurable
        exact ENNReal.measurable_ofReal.comp (measurable_const.mul (Real.measurable_exp.comp
          (measurable_const.mul ((HigherDimLQGMetric.measurable_sphereAvg_left _ _).comp hfm))))
      have hb := hmk2 C.P Xu hXum (hup ε C hC r 0 W himg)
      refine s10l_three_quarter C.P (B := {ω | ENNReal.ofReal t2 ≤ Xu ω} ∪
        {ω | E (C.field ω) ≠ C.metric ω}) ?_
        ((measure_union_le _ _).trans (by rw [hnull, add_zero]; exact hb))
      intro ω hω
      by_cases hEq : E (C.field ω) = C.metric ω
      · left
        by_contra hlt
        apply hω
        simp only [mem_ofPred_eq, not_le] at hlt ⊢
        set P := s10lProfile p ε r.1 * Real.exp (p.ξ.1 *
          HigherDimLQGMetric.sphereAvg (C.field ω) r.1 0) with hP
        have hP0 : 0 < P := by
          rw [hP]; exact mul_pos (hcpos _ r.2) (Real.exp_pos _)
        have h1 := (ENNReal.div_lt_iff (a := ENNReal.ofReal t2) (b := ENNReal.ofReal P)
            (Or.inl (ENNReal.ofReal_pos.mpr hP0).ne') (Or.inl ENNReal.ofReal_ne_top)).mp hlt
        rw [← ENNReal.ofReal_mul ht2.le] at h1
        have e : t2 * c r.1 * Real.exp (p.ξ.1 *
            HigherDimLQGMetric.sphereAvg (C.field ω) r.1 0) = t2 * P := by
          rw [hP, mul_assoc]
          rfl
        rw [e]
        refine le_trans ?_ h1.le
        rw [hEq, zero_add, zero_add, weightedDistOn_one_eq_internalEDist]
        unfold Assembly.internalSetDist Assembly.internal
        refine (iInf₂_le _ ⟨_, hx1K, rfl⟩).trans ((iInf₂_le _ ⟨_, hy1K, rfl⟩).trans ?_)
        exact internalEDist_anti (image_mono hWU) _ _
      · exact Or.inr hEq
  obtain ⟨R, hR, hRatio⟩ := raw_profile_le_power_of_exact_covariance p E hEs.2.1 hEs.2.2
    C.P C.field hh c hcpos U K₁ K₂ hBorel hquant
  refine ⟨R, hR, fun r hr => ?_⟩
  have := hRatio r hr
  rwa [div_le_iff₀ (Real.rpow_pos_of_pos hr _)] at this

/-! ## The fine-edge moments at the power profile -/

/-- Changing the normalizing profile: if `c ≤ R·P`, then `W/P ≤ R·(W/c)`. -/
theorem s10l_div_profile_le (W : ℝ≥0∞) {c P R : ℝ} (hc : 0 < c) (hP : 0 < P) (hR : 0 < R)
    (h : c ≤ R * P) : W / ENNReal.ofReal P ≤ ENNReal.ofReal R * (W / ENNReal.ofReal c) := by
  rw [div_eq_mul_inv, div_eq_mul_inv, mul_left_comm]
  refine mul_le_mul' le_rfl ?_
  rw [← ENNReal.ofReal_inv_of_pos hP, ← ENNReal.ofReal_inv_of_pos hc,
    ← ENNReal.ofReal_mul hR.le]
  apply ENNReal.ofReal_le_ofReal
  rw [← div_eq_mul_inv, le_div_iff₀ hc, inv_mul_le_iff₀ hP]
  linarith

/-- **`PowerFineEdgeMoments p E` for every canonical strong rule**, from the transfer bundle and
`UniformEstimates` only. -/
theorem s10l_powerFineEdgeMoments [NeZero p.d] (H : XferS11Inputs p) (est : UniformEstimates p)
    {E : Rule p} (hE : Canonical p E) (hEs : Strong p E) :
    Nonempty (PowerFineEdgeMoments p E) := by
  obtain ⟨hτ, hτ5, ha, hdecay⟩ := s10l_constants p.d
  obtain ⟨R, hR, hcR⟩ := s10l_ruleProfile_le_power H est hE hEs
  obtain ⟨pm, hpm, Cm, hCm, hmom⟩ := s10l_ruleFineMoment H est hE
  have hcpos := s10l_ruleProfile_pos est hE
  have hRt : ENNReal.ofReal R ^ pm ≠ ⊤ :=
    ENNReal.rpow_ne_top_of_nonneg hpm.le ENNReal.ofReal_ne_top
  refine ⟨{ τ := 1 / 10, a := 10 * ((p.d : ℝ) + 1), hτ := hτ, hτ5 := hτ5, ha := ha
            hdecay := hdecay, pm := pm, hpm := hpm, Cm := ENNReal.ofReal R ^ pm * Cm
            hCm := ENNReal.mul_ne_top hRt hCm
            hYm := s10l_ruleFineEdgeMeas E hE.1 _
            hmomY := fun z r hr m b i neg => ?_ }⟩
  have hρ : 0 < r * rscale m := mul_pos hr (rscale_pos m)
  have hpt : ∀ ω, fineEdgeNorm (ruleVerPF E) p.ξ.1 (srcPairG p.d) (i15PowerProfile p)
      z r m b i neg ω ≤ ENNReal.ofReal R *
        fineEdgeNorm (ruleVerPF E) p.ξ.1 (srcPairG p.d) (s10lRuleProfile p E) z r m b i neg ω := by
    intro ω
    unfold fineEdgeNorm
    exact s10l_div_profile_le _ (hcpos _ hρ) (i15PowerProfile_pos p hρ) hR (hcR _ hρ)
  calc (∫⁻ ω, fineEdgeNorm (ruleVerPF E) p.ξ.1 (srcPairG p.d) (i15PowerProfile p)
        z r m b i neg ω ^ pm ∂srcP)
      ≤ ∫⁻ ω, ENNReal.ofReal R ^ pm * fineEdgeNorm (ruleVerPF E) p.ξ.1 (srcPairG p.d)
          (s10lRuleProfile p E) z r m b i neg ω ^ pm ∂srcP := by
        refine lintegral_mono fun ω => ?_
        rw [← ENNReal.mul_rpow_of_nonneg _ _ hpm.le]
        exact ENNReal.rpow_le_rpow (hpt ω) hpm.le
    _ = ENNReal.ofReal R ^ pm * ∫⁻ ω, fineEdgeNorm (ruleVerPF E) p.ξ.1 (srcPairG p.d)
          (s10lRuleProfile p E) z r m b i neg ω ^ pm ∂srcP := lintegral_const_mul' _ _ hRt
    _ ≤ ENNReal.ofReal R ^ pm * Cm := mul_le_mul' le_rfl (hmom z r hr m b i neg)

/-- **I15's `hmomE`, in exactly the form `i15_R1_of_fineEdge` consumes**: every canonical, strong,
normalized rule has the fine-edge moments at the power profile. -/
theorem s10l_i15_powerFineEdge (p : Parameters) (H : XferS11Inputs p)
    (est : UniformEstimates p) :
    ∀ Ecan : Rule p, Canonical p Ecan → Strong p Ecan → Normalized Ecan →
      ∀ _ : NeZero p.d, Nonempty (PowerFineEdgeMoments p Ecan) :=
  fun _ hCan hE _ _ => s10l_powerFineEdgeMoments H est hCan hE

/-- **I15's input R1 from the mixed-success sandwich alone** (with the transfer bundle and
`UniformEstimates`): `i15_R1_of_fineEdge` with `s10l_i15_powerFineEdge`. -/
theorem s10l_i15_R1 (p : Parameters) (H : XferS11Inputs p) (est : UniformEstimates p)
    (hloc : ∀ Ecan : Rule p, Canonical p Ecan → Strong p Ecan → Normalized Ecan →
      ∀ D : Rule p, Strong p D →
        ∃ a b : ℝ, 0 < a ∧ a < b ∧ E24MixedSuccessLocalTestInput p D Ecan a b) :
    ∀ Ecan : Rule p, Canonical p Ecan → Strong p Ecan → Normalized Ecan →
      I15StrongProfileDenseInput p Ecan (i15PowerProfile p) :=
  i15_R1_of_fineEdge p (s10l_i15_powerFineEdge p H est) hloc

end PositiveQMetric.S14

#print axioms PositiveQMetric.S14.s10l_markov_quarter
#print axioms PositiveQMetric.S14.s10l_three_quarter
#print axioms PositiveQMetric.S14.s10l_ruleProfile_le_power
#print axioms PositiveQMetric.S14.s10l_div_profile_le
#print axioms PositiveQMetric.S14.s10l_powerFineEdgeMoments
#print axioms PositiveQMetric.S14.s10l_i15_powerFineEdge
#print axioms PositiveQMetric.S14.s10l_i15_R1
