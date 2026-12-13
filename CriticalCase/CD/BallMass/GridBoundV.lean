import CriticalCase.CD.Deficit.Tilt
import CriticalCase.Chaos.DecompPlug
import CriticalCase.Chaos.CDFactsPlug
import CriticalCase.Chaos.GridPlug
import CriticalCase.Chaos.NegMoment
import CriticalCase.CD.Relax.Prop11
import ConformalDimension.BallMass.Tails
import ConformalDimension.BallMass.Grid
import MinkowskiContent.Moments.Hull
import MinkowskiContent.Moments.Chain
import LBMHigherDim.GMC.Mart.GaussLimit

/-!
# Grid bound with deficit weights (packet GB; CD (6.9)–(6.11), CD l. 951–1002; blueprint `CD-C.md` §4.1)

At the dyadic scales `s = 2^{−m} = e^{−t}`, `t = m log 2`, and the grid points `w` of `bmGrid d R m`, almost surely,
eventually in `m`, the two shell costs of `D_{h̄}` around `w` are bounded by `C μ(B(w, s))^ϑ e^{−η V_t(w)}`, where
`V_t(w) = γt − H_t(w)` is the critical deficit (`γ = √(2d)`) and `μ` the critical chaos.

Route (CD-C §4.1):
* **Costs.** The cost ratio `cost/𝔰_s(w)` has uniform outer tails (`MetricTails`, CR-A). We pass to the image space
  `(DistRd d, law of h̄)` and take MinkowskiContent's measurable `tailHull` there, whose moments are uniform. A.s. Weyl
  scaling with `f = γ c_{t,w}` compares `D_{h̄}` with `D_{h̄ − f}` on the shells. The joint tilt T2 at `(t, w)` turns
  `h̄ − f` back into `h̄` and the deficit into `−H_t(w)`. The sphere average differs from `H_t(w)` by a Gaussian of
  bounded variance (`BallMass.var_sphereAvg_sub_band_le`).
* **Masses.** CH-DEC's decomposition at `(t, w)` gives `μ(B(w, s)) ≥ e^{−γ(V + osc)} Y`. Here `Y` is the unit-ball
  mass of a fine critical chaos, independent of `𝓕_t`. Its negative moments are uniform in `(t, w)` by law transfer of
  the band path (CH-NEG supplies finiteness). The one-point tilt T1 and BAR's `cellSup` moments bound the coarse factor.
* **Grid.** A union bound over the `≤ C 2^{dm}` grid points, CH-GRID's lower barrier `V ≥ a₀ log t`, and Borel–Cantelli
  give (6.10). (6.11) is the deterministic combination.

All predecessors have landed, so every theorem here is unconditional; CH-NEG enters through
`CriticalCase.Chaos.lintegral_rpow_neg_lt_top` and `CriticalCase.Chaos.ae_fullSupport`. Node theorems:
`cd_prop_6_2_marks`, `cd_prop_6_2_eq6_9`, `cd_prop_6_2_eq6_10`, `cd_prop_6_2_eq6_11`; headline `ae_gridBoundV`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory Filter Topology Set Metric ProbabilityTheory
open scoped ENNReal NNReal
open HigherDimLFPP (Rd WN IsWhiteNoise)
open ConformalDimension HigherDimLQGMetric
open ConformalDimension.Chaos (bandField bandG gridN)

namespace CriticalCase.CD

open ConformalDimension.BallMass (sc bmGrid)

variable {d : ℕ} [NeZero d] {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {W : WN d → Ω → ℝ}

/-- **The grid bound with deficit weights** (CD (6.11), blueprint `CD-C.md` §4.1): from level `m₁` on, at every grid
point `w` of scale `s = 2^{−m}`, both shell costs of `D` around `w` are at most `C μ(B(w, s))^ϑ e^{−η V_{m log 2}(w)}`. -/
def BallMass.GridBoundV (D : ContMetric d) (μ : Measure (Rd d)) (V : ℝ → Rd d → ℝ) (R ϑ η C : ℝ) (m₁ : ℕ) :
    Prop :=
  ∀ m : ℕ, m₁ ≤ m → ∀ w ∈ bmGrid d R m,
    setDistIn D (ann w (sc m / 16) (2 * sc m)) (Metric.sphere w (sc m / 8)) (Metric.sphere w (sc m)) ≤
        ENNReal.ofReal (C * (μ (ball w (sc m))).toReal ^ ϑ * Real.exp (-η * V (m * Real.log 2) w)) ∧
      aroundDist D w (3 * sc m / 16) (3 * sc m / 8) ≤
        ENNReal.ofReal (C * (μ (ball w (sc m))).toReal ^ ϑ * Real.exp (-η * V (m * Real.log 2) w))

/-! ## 1. The sphere average against the band field -/

/-- The constant of `Deficit.abs_cTY_sub_le` at `C₀`: `|c_{t,w}(y) − t| ≤ gbvCst d C₀` for `‖y − w‖ ≤ C₀ e^{−t}`. -/
def BallMass.gbvCst (d : ℕ) (C₀ : ℝ) : ℝ :=
  ConformalDimension.Chaos.bandL d / 2 * C₀ ^ 2 + (Real.log 2 + 2 ^ d + 4)

/-- **`var_sphereAvg_sub_band_le`** (blueprint `CD-C.md` §4.1): for `t ≥ 0` and `‖w‖ ≤ R`, the difference
`Δ = h̄_{e^{−t}}(w) − H_t(w)` between the sphere average of the normalized field and the band field is a centered
Gaussian with `Var Δ ≤ C_R + 2 c₁`. Route: `h̄(φ_k) → h̄_{e^{−t}}(w)` a.s. along the sphere mollifiers `φ_k`. The joint
field (`isJointField_band`) gives `Cov(h̄(φ_k), H_t(w)) = ∫ φ_k c_{t,w}`. The Gaussian limit lemma
(`hasLaw_gaussianReal_of_tendsto_ae`, twice) passes the variances to the limit. The covariance limit
`∫ c_{t,w}(w + e^{−t}u) dσ(u)` is at least `t − c₁`. -/
theorem BallMass.var_sphereAvg_sub_band_le [IsProbabilityMeasure P] (hd : 2 ≤ d) (hW : IsWhiteNoise P W)
    {R t : ℝ} (ht : 0 ≤ t) {w : Rd d} (hw : ‖w‖ ≤ R) :
    HasGaussianLaw (fun ω => sphereAvg (ConformalDimension.Chaos.hbar P W ω) (Real.exp (-t)) w -
        bandField P W t w ω) P ∧
      ∫ ω, (sphereAvg (ConformalDimension.Chaos.hbar P W ω) (Real.exp (-t)) w - bandField P W t w ω) ∂P = 0 ∧
      Var[fun ω => sphereAvg (ConformalDimension.Chaos.hbar P W ω) (Real.exp (-t)) w - bandField P W t w ω; P] ≤
        ConformalDimension.Chaos.sphVarConst d R + 2 * BallMass.gbvCst d 1 := by
  set s := Real.exp (-t) with hs
  have hs0 : 0 < s := Real.exp_pos _
  have hs1 : s ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
  set h := ConformalDimension.Chaos.hbar P W with hh
  have hJ := ConformalDimension.Rooting.isJointField_band (ConformalDimension.Chaos.isBandField_bandField hW) hd hW
  set X : ℕ → Ω → ℝ := fun k ω => h ω (sphMol ((2 : ℝ) ^ k)⁻¹ w s) with hX
  set Y : Ω → ℝ := bandField P W t w with hY
  set A : Ω → ℝ := fun ω => sphereAvg (h ω) s w with hA
  set c₁ := BallMass.gbvCst d 1 with hc₁
  -- Gaussian laws and means
  have hXG : ∀ k, HasGaussianLaw (X k) P := fun k =>
    hJ.gaussian.hasGaussianLaw_eval (Sum.inl (sphMol ((2 : ℝ) ^ k)⁻¹ w s))
  have hYG : HasGaussianLaw Y P := hJ.gaussian.hasGaussianLaw_eval (Sum.inr ((t, w) : ℝ × Rd d))
  have hUG : ∀ k, HasGaussianLaw (fun ω => X k ω - Y ω) P := fun k =>
    hJ.gaussian.hasGaussianLaw_fun_sub (s := Sum.inl (sphMol ((2 : ℝ) ^ k)⁻¹ w s))
      (t := Sum.inr ((t, w) : ℝ × Rd d))
  have hXm : ∀ k, ∫ ω, X k ω ∂P = 0 := fun k =>
    hJ.integral_jProc hd (Sum.inl (sphMol ((2 : ℝ) ^ k)⁻¹ w s))
  have hYm : ∫ ω, Y ω ∂P = 0 := hJ.integral_jProc hd (Sum.inr ((t, w) : ℝ × Rd d))
  have hint : ∀ {Z : Ω → ℝ}, HasGaussianLaw Z P → Integrable Z P := fun hZ =>
    memLp_one_iff_integrable.1 (hZ.memLp ENNReal.one_ne_top)
  have hUm : ∀ k, ∫ ω, (X k ω - Y ω) ∂P = 0 := fun k => by
    rw [integral_sub (hint (hXG k)) (hint hYG), hXm k, hYm, sub_zero]
  have hlaw : ∀ {Z : Ω → ℝ}, HasGaussianLaw Z P → ∫ ω, Z ω ∂P = 0 →
      HasLaw Z (gaussianReal 0 (Var[Z; P]).toNNReal) P := fun hZ h0 =>
    ⟨hZ.aemeasurable, by rw [hZ.map_eq_gaussianReal, h0]⟩
  -- almost sure convergence of the mollified pairings to the sphere average
  have hconv : ∀ᵐ ω ∂P, Tendsto (fun k => X k ω) atTop (𝓝 (A ω)) := by
    filter_upwards [hJ.normalized.1.ae_exists_tendsto_sphereAvgSeq hd hs0 w] with ω hω
    obtain ⟨a, ha⟩ := hω
    have hA' : A ω = a := sphereAvg_eq_of_tendsto ha
    rw [hA']
    exact ha.congr fun k => sphereAvgSeq_eq_apply_sphMol (h ω) s w k
  have hAm : Measurable A := HigherDimLQGMetric.Measurable.sphereAvg hJ.measurable_h s w
  have hYmeas : Measurable Y := MinkowskiContent.Field.measurable_bandField t w
  -- limit variances
  have hvar_lim : ∀ {U : ℕ → Ω → ℝ} {V : Ω → ℝ}, (∀ k, HasGaussianLaw (U k) P) → (∀ k, ∫ ω, U k ω ∂P = 0) →
      AEMeasurable V P → (∀ᵐ ω ∂P, Tendsto (fun k => U k ω) atTop (𝓝 (V ω))) →
      Tendsto (fun k => Var[U k; P]) atTop (𝓝 (Var[V; P])) ∧ HasLaw V (gaussianReal 0 (Var[V; P]).toNNReal) P := by
    intro U V hUG' hUm' hVm hUV
    obtain ⟨v, hv, hV⟩ := LBMHigherDim.hasLaw_gaussianReal_of_tendsto_ae
      (v := fun k => (Var[U k; P]).toNNReal) (fun k => hlaw (hUG' k) (hUm' k)) hVm hUV
    have hVv : Var[V; P] = v := hV.variance_eq.trans variance_id_gaussianReal
    refine ⟨?_, by rw [hVv, Real.toNNReal_coe]; exact hV⟩
    rw [hVv]
    refine ((NNReal.continuous_coe.tendsto v).comp hv).congr fun k => ?_
    simp only [Function.comp_apply]
    exact Real.coe_toNNReal _ (variance_nonneg _ _)
  obtain ⟨hlimX, hlawA⟩ := hvar_lim hXG hXm hAm.aemeasurable hconv
  obtain ⟨hlimU, hlawD⟩ := hvar_lim (U := fun k ω => X k ω - Y ω) (V := fun ω => A ω - Y ω) hUG hUm
    (hAm.sub hYmeas).aemeasurable (hconv.mono fun ω hω => hω.sub_const _)
  -- the variance of each `U_k`
  have hcovX : ∀ k, cov[X k, Y; P] =
      sphereAvgSeq (ofCont (ConformalDimension.Rooting.cTYC t w)) s w k := by
    intro k
    rw [sphereAvgSeq_eq_apply_sphMol, ofCont_apply]
    exact hJ.cov ((t, w) : ℝ × Rd d) (sphMol ((2 : ℝ) ^ k)⁻¹ w s)
  have hvarY : Var[Y; P] = t := by
    rw [← covariance_self hYmeas.aemeasurable, hY,
      MinkowskiContent.Field.covariance_bandField hW ht ht w w]
    simp [ConformalDimension.Field.kk_zero]
  have hvarU : ∀ k, Var[fun ω => X k ω - Y ω; P] =
      Var[X k; P] - 2 * sphereAvgSeq (ofCont (ConformalDimension.Rooting.cTYC t w)) s w k + t := by
    intro k
    rw [← hcovX k, ← hvarY]
    exact variance_sub (hXG k).memLp_two hYG.memLp_two
  set L := ∫ u, ConformalDimension.Rooting.cTYC t w (w + s • u) ∂unitSphereProb d with hL
  have hlimU' : Tendsto (fun k => Var[fun ω => X k ω - Y ω; P]) atTop (𝓝 (Var[A; P] - 2 * L + t)) := by
    simp_rw [hvarU]
    exact ((hlimX.sub ((tendsto_sphereAvgSeq_ofCont _ s w).const_mul 2)).add_const t)
  have heq : Var[fun ω => A ω - Y ω; P] = Var[A; P] - 2 * L + t := tendsto_nhds_unique hlimU hlimU'
  -- the bounds
  have hvarA : Var[A; P] ≤ t + ConformalDimension.Chaos.sphVarConst d R := by
    have := ConformalDimension.Chaos.variance_sphereAvg_le hd hJ.normalized hs0 hs1 hw
    rwa [hs, Real.log_exp, neg_neg] at this
  have hLge : t - c₁ ≤ L := by
    have := isProbabilityMeasure_unitSphereProb (d := d) (by omega)
    calc t - c₁ = ∫ _u, (t - c₁) ∂unitSphereProb d := (integral_unitSphereProb_const (by omega) _).symm
      _ ≤ L := by
        refine integral_mono_ae (integrable_const _) (integrable_unitSphereProb_of_continuous
          ((ConformalDimension.Rooting.cTYC t w).continuous.comp (continuous_const.add
            (continuous_id.const_smul s)))) ?_
        filter_upwards [ae_unitSphereProb_norm_le d] with u hu
        have hyz : ‖(w + s • u) - w‖ ≤ 1 * Real.exp (-t) := by
          rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos hs0, one_mul]
          calc s * ‖u‖ ≤ s * 1 := mul_le_mul_of_nonneg_left hu hs0.le
            _ = Real.exp (-t) := by rw [mul_one]
        have := Deficit.abs_cTY_sub_le hd ht hyz
        have h2 := (abs_le.1 this).1
        show t - c₁ ≤ ConformalDimension.Chaos.cTY t w (w + s • u)
        rw [hc₁, BallMass.gbvCst]
        linarith
  refine ⟨?_, ?_, ?_⟩
  · exact ⟨hlawD.aemeasurable, by rw [hlawD.map_eq]; infer_instance⟩
  · exact hlawD.integral_eq.trans integral_id_gaussianReal
  · rw [heq]; linarith

/-! ## 2. Costs: the tilted moment bound -/

/-- The two shell costs of `BallMass.GridBoundV` at `(w, s)`, added. -/
def BallMass.gbvCost (D : ContMetric d) (w : Rd d) (s : ℝ) : ℝ≥0∞ :=
  setDistIn D (ann w (s / 16) (2 * s)) (Metric.sphere w (s / 8)) (Metric.sphere w s) +
    aroundDist D w (3 * s / 16) (3 * s / 8)

theorem BallMass.gbv_half_rpow_neg {τ : ℝ} (hτ : 0 < τ) (q : ℝ) : (τ / 2) ^ (-q) = 2 ^ q * τ ^ (-q) := by
  rw [Real.div_rpow hτ.le (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), div_inv_eq_mul,
    mul_comm]

omit [NeZero d] in
/-- Outer tails of the normalized cost `gbvCost / 𝔰_s(w)`, uniform in the field, `s` and `w` (CR-A's metric tails
through CDL's `shell_cross_tail` and `shell_around_tail`). -/
theorem BallMass.gbvCost_tail {ξ Q : ℝ} {D : DistRd d → ContMetric d} (hT : MetricTails d ξ Q D) (hd : 2 ≤ d)
    {p : ℝ} (hp : 0 < p) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {Ω' : Type} [MeasurableSpace Ω'] (P' : Measure Ω') [IsProbabilityMeasure P']
      (h : Ω' → DistRd d), IsWholeSpaceLGF h P' → ∀ s : ℝ, 0 < s → ∀ w : Rd d, ∀ τ : ℝ, 1 ≤ τ →
      P' {ω | ENNReal.ofReal τ < BallMass.gbvCost (D (h ω)) w s / ENNReal.ofReal (sNorm ξ Q (h ω) s w)} ≤
        ENNReal.ofReal (C * τ ^ (-(p + 1))) := by
  obtain ⟨C₁, hC₁⟩ := ConformalDimension.BallMass.MetricTails.shell_cross_tail hT hd (p := p + 1) (by linarith)
  obtain ⟨C₂, hC₂⟩ := ConformalDimension.BallMass.MetricTails.shell_around_tail hT (p := p + 1) (by linarith)
  refine ⟨(|C₁| + |C₂| + 1) * 2 ^ (p + 1), by positivity, fun P' _ h hh s hs w τ hτ => ?_⟩
  have hτ0 : 0 < τ := by linarith
  have hx0 : 0 ≤ 2 ^ (p + 1) * τ ^ (-(p + 1)) := by positivity
  rcases lt_or_ge τ 2 with hτ2 | hτ2
  · refine prob_le_one.trans ?_
    rw [← ENNReal.ofReal_one]
    refine ENNReal.ofReal_le_ofReal ?_
    have h1 : 1 ≤ 2 ^ (p + 1) * τ ^ (-(p + 1)) := by
      rw [Real.rpow_neg hτ0.le, ← div_eq_mul_inv, le_div_iff₀ (Real.rpow_pos_of_pos hτ0 _), one_mul]
      exact Real.rpow_le_rpow hτ0.le hτ2.le (by linarith)
    calc (1 : ℝ) ≤ 2 ^ (p + 1) * τ ^ (-(p + 1)) := h1
      _ ≤ (|C₁| + |C₂| + 1) * (2 ^ (p + 1) * τ ^ (-(p + 1))) :=
        le_mul_of_one_le_left hx0 (by linarith [abs_nonneg C₁, abs_nonneg C₂])
      _ = (|C₁| + |C₂| + 1) * 2 ^ (p + 1) * τ ^ (-(p + 1)) := by ring
  · have hA : 1 ≤ τ / 2 := by linarith
    have hsub : {ω | ENNReal.ofReal τ < BallMass.gbvCost (D (h ω)) w s / ENNReal.ofReal (sNorm ξ Q (h ω) s w)} ⊆
        {ω | ENNReal.ofReal (τ / 2 * sNorm ξ Q (h ω) s w) <
          setDistIn (D (h ω)) (ann w (s / 16) (2 * s)) (Metric.sphere w (s / 8)) (Metric.sphere w s)} ∪
        {ω | ENNReal.ofReal (τ / 2 * sNorm ξ Q (h ω) s w) <
          aroundDist (D (h ω)) w (3 * s / 16) (3 * s / 8)} := by
      intro ω hω
      by_contra hc
      simp only [mem_union, Set.mem_ofPred_eq, not_or, not_lt] at hc
      have hω' : ENNReal.ofReal τ < BallMass.gbvCost (D (h ω)) w s / ENNReal.ofReal (sNorm ξ Q (h ω) s w) := hω
      refine (not_lt.2 ?_) hω'
      refine ENNReal.div_le_of_le_mul ?_
      have hsN := (sNorm_pos ξ Q (h ω) hs w).le
      calc BallMass.gbvCost (D (h ω)) w s ≤ ENNReal.ofReal (τ / 2 * sNorm ξ Q (h ω) s w) +
            ENNReal.ofReal (τ / 2 * sNorm ξ Q (h ω) s w) := add_le_add hc.1 hc.2
        _ = ENNReal.ofReal τ * ENNReal.ofReal (sNorm ξ Q (h ω) s w) := by
          rw [← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_mul hτ0.le]
          congr 1; ring
    calc _ ≤ _ := measure_mono hsub
      _ ≤ _ := measure_union_le _ _
      _ ≤ ENNReal.ofReal (C₁ * (τ / 2) ^ (-(p + 1))) + ENNReal.ofReal (C₂ * (τ / 2) ^ (-(p + 1))) :=
        add_le_add (hC₁ P' h hh s hs w _ hA) (hC₂ P' h hh s hs w _ hA)
      _ ≤ ENNReal.ofReal (|C₁| * (2 ^ (p + 1) * τ ^ (-(p + 1)))) +
            ENNReal.ofReal (|C₂| * (2 ^ (p + 1) * τ ^ (-(p + 1)))) := by
        rw [BallMass.gbv_half_rpow_neg hτ0]
        exact add_le_add (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (le_abs_self _) hx0))
          (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (le_abs_self _) hx0))
      _ ≤ ENNReal.ofReal ((|C₁| + |C₂| + 1) * 2 ^ (p + 1) * τ ^ (-(p + 1))) := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
        refine ENNReal.ofReal_le_ofReal ?_
        nlinarith [hx0]

/-- **Per-point cost estimate** (tilted form of CD (6.9) for the costs, blueprint `CD-C.md` §4.1): there is `K` such
that for all `t ≥ 0`, `‖w‖ ≤ R` and `v₀`,
`P*(V_t(w) ≥ v₀, gbvCost(D_{h̄}, w, e^{−t}) > e^{−(ξ−ε)V_t(w)}) ≤ K e^{−dt} e^{−(qε−γ)v₀}` (outer measure). -/
theorem BallMass.gbv_cost_bound [IsProbabilityMeasure P] (hd : 2 ≤ d) {ξ : ℝ} (hξ : 0 < ξ)
    {D : DistRd d → ContMetric d} (hD : IsStrongExpMetric d ξ (Real.sqrt (2 * d)) D) (hW : IsWhiteNoise P W)
    {ε q : ℝ} (hε : 0 < ε) (hq : Real.sqrt (2 * d) ≤ q * ε) (R : ℝ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ t : ℝ, 0 ≤ t → ∀ w : Rd d, ‖w‖ ≤ R → ∀ v₀ : ℝ,
      P {ω | v₀ ≤ Deficit.defV P W t w ω ∧
        ENNReal.ofReal (Real.exp (-(ξ - ε) * Deficit.defV P W t w ω)) <
          BallMass.gbvCost (D (ConformalDimension.Chaos.hbar P W ω)) w (Real.exp (-t))} ≤
        ENNReal.ofReal (K * Real.exp (-(d * t)) * Real.exp (-((q * ε - Real.sqrt (2 * d)) * v₀))) := by
  set γ := Real.sqrt (2 * d) with hγ
  have hd0 : (0 : ℝ) < d := Nat.cast_pos.2 (NeZero.pos d)
  have hγ0 : 0 < γ := Real.sqrt_pos.2 (by linarith)
  have hq0 : 0 < q := by
    by_contra hneg
    have hneg : q ≤ 0 := le_of_not_gt hneg
    have : q * ε ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hneg hε.le
    linarith
  obtain ⟨C, hC0, hC⟩ := BallMass.gbvCost_tail (metricTails_crit hd hξ hD) hd (p := 2 * q) (by positivity)
  set h := ConformalDimension.Chaos.hbar P W with hh
  have hhb : IsNormalizedLGF h P := ConformalDimension.Chaos.isNormalizedLGF_hbar hd hW
  have hhm : Measurable h := hhb.1.measurable
  set μ := P.map h with hμ
  have : IsProbabilityMeasure μ := inferInstance
  have hμL : IsWholeSpaceLGF id μ := hhb.1.map_id
  set c₁ := BallMass.gbvCst d 2 with hc₁
  set KG := 1 + 2 ^ (2 * q + 1) * C with hKG
  have hKG0 : 0 ≤ KG := by positivity
  set Vb := ConformalDimension.Chaos.sphVarConst d R + 2 * BallMass.gbvCst d 1 with hVb
  set X₀ := Real.exp (2 * q * |ξ| * 0 + Vb * (2 * q * ξ) ^ 2 / 2) with hX₀
  refine ⟨Real.exp (q * (ξ * γ * c₁)) * (KG + X₀), by positivity, fun t ht w hw v₀ => ?_⟩
  set s := Real.exp (-t) with hs
  have hs0 : 0 < s := Real.exp_pos _
  set Y₀ : DistRd d → ℝ≥0∞ := fun g => BallMass.gbvCost (D g) w s / ENNReal.ofReal (sNorm ξ γ g s w) with hY₀
  set G := MinkowskiContent.Moments.tailHull μ Y₀ with hG
  have hGm : Measurable G := MinkowskiContent.Moments.measurable_tailHull μ Y₀
  have hGmom : ∫⁻ g, G g ^ (2 * q) ∂μ ≤ ENNReal.ofReal KG :=
    MinkowskiContent.Moments.lintegral_tailHull_rpow_le μ Y₀ (by positivity) hC0
      (fun τ hτ => hC μ id hμL s hs0 w τ hτ)
  set f : C(Rd d, ℝ) := γ • ConformalDimension.Rooting.cTYC t w with hf
  set H : Ω → ℝ × Rd d → ℝ := fun ω p => bandField P W p.1 p.2 ω with hH
  set S : Set (DistRd d × (ℝ × Rd d → ℝ)) := {x | v₀ ≤ γ * t - x.2 (t, w)} with hS
  set Φ : DistRd d × (ℝ × Rd d → ℝ) → ℝ≥0∞ := S.indicator fun x => G (addFun x.1 (-f)) ^ q *
      ENNReal.ofReal (Real.exp (q * (ξ * γ * c₁ + ξ * sphereAvg (addFun x.1 (-f)) s w +
        (ξ - ε) * (γ * t - x.2 (t, w))))) with hΦ
  have hev : Measurable fun x : DistRd d × (ℝ × Rd d → ℝ) => x.2 (t, w) :=
    (measurable_pi_apply (X := fun _ : ℝ × Rd d => ℝ) ((t, w) : ℝ × Rd d)).comp measurable_snd
  have hsh : Measurable fun x : DistRd d × (ℝ × Rd d → ℝ) => addFun x.1 (-f) :=
    (measurable_addFun_left (-f)).comp measurable_fst
  have hΦm : Measurable Φ := by
    refine Measurable.indicator ?_ (measurableSet_le measurable_const (measurable_const.sub hev))
    exact ((hGm.comp hsh).pow_const q).mul (ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp
      (measurable_const.mul ((measurable_const.add (measurable_const.mul
        (HigherDimLQGMetric.Measurable.sphereAvg hsh s w))).add (measurable_const.mul
          (measurable_const.sub hev))))))
  have hJm : Measurable fun ω => (h ω, H ω) :=
    hhm.prodMk (measurable_pi_iff.2 fun p : ℝ × Rd d => MinkowskiContent.Field.measurable_bandField p.1 p.2)
  -- step 1: the bad event lies a.s. in `{Φ(h̄, H) ≥ 1}` (Weyl scaling on the shells and the hull)
  have hsub : {ω | v₀ ≤ Deficit.defV P W t w ω ∧ ENNReal.ofReal (Real.exp (-(ξ - ε) * Deficit.defV P W t w ω)) <
        BallMass.gbvCost (D (h ω)) w s} ≤ᵐ[P] {ω | 1 ≤ Φ (h ω, H ω)} := by
    filter_upwards [hD.ae_internal_mem_Icc hhb.1.isLGFPlusCont] with ω hω hbad
    obtain ⟨hv, hlt⟩ := hbad
    set h' := addFun (h ω) (-f) with hh'
    have hcb : ∀ z : Rd d, z ∈ ball w (2 * s) →
        t - c₁ ≤ ConformalDimension.Chaos.cTY t w z ∧ ConformalDimension.Chaos.cTY t w z ≤ t + c₁ := by
      intro z hz
      have hz' : ‖z - w‖ ≤ 2 * Real.exp (-t) := by
        rw [mem_ball, dist_eq_norm] at hz; exact hz.le
      have := Deficit.abs_cTY_sub_le hd ht hz'
      rw [hc₁, BallMass.gbvCst]
      constructor <;> linarith [(abs_le.1 this).1, (abs_le.1 this).2]
    have hc : ∀ U : Set (Rd d), IsOpen U → U ⊆ ball w (2 * s) → ∀ x y,
        (D (h ω)).internal U x y ≤ ENNReal.ofReal (Real.exp (ξ * γ * (t + c₁))) * (D h').internal U x y := by
      intro U hU hUb x y
      have hb := hω (-f) U (-(ξ * γ * (t + c₁))) (ξ * γ * (c₁ - t)) hU (fun z hz => ?_) (fun z hz => ?_) x y
      · calc (D (h ω)).internal U x y = ENNReal.ofReal (Real.exp (ξ * γ * (t + c₁))) *
              (ENNReal.ofReal (Real.exp (-(ξ * γ * (t + c₁)))) * (D (h ω)).internal U x y) := by
              rw [← mul_assoc, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add, add_neg_cancel,
                Real.exp_zero, ENNReal.ofReal_one, one_mul]
          _ ≤ _ := mul_le_mul_right hb.1 _
      · have h2 := (hcb z (hUb hz)).2
        have h3 := mul_le_mul_of_nonneg_left h2 (mul_pos hξ hγ0).le
        show -(ξ * γ * (t + c₁)) ≤ ξ * (-(γ * ConformalDimension.Chaos.cTY t w z))
        nlinarith
      · have h2 := (hcb z (hUb hz)).1
        have h3 := mul_le_mul_of_nonneg_left h2 (mul_pos hξ hγ0).le
        show ξ * (-(γ * ConformalDimension.Chaos.cTY t w z)) ≤ ξ * γ * (c₁ - t)
        nlinarith
    have hU1 : ann w (s / 16) (2 * s) ⊆ ball w (2 * s) := fun z hz => by
      rw [mem_ball, dist_eq_norm]; exact hz.2
    have hU2 : ann w (3 * s / 16) (3 * s / 8) ⊆ ball w (2 * s) := fun z hz => by
      rw [mem_ball, dist_eq_norm]; exact hz.2.trans (by linarith)
    set cW := ENNReal.ofReal (Real.exp (ξ * γ * (t + c₁))) with hcW
    have hcW0 : cW ≠ 0 := (ENNReal.ofReal_pos.2 (Real.exp_pos _)).ne'
    have hcost : BallMass.gbvCost (D (h ω)) w s ≤ cW * BallMass.gbvCost (D h') w s := by
      unfold BallMass.gbvCost
      rw [mul_add]
      exact add_le_add (MinkowskiContent.Moments.setDistIn_le_mul hcW0 ENNReal.ofReal_ne_top
          (hc _ (isOpen_ann _ _ _) hU1))
        (MinkowskiContent.Moments.aroundDist_le_mul hcW0 ENNReal.ofReal_ne_top (hc _ (isOpen_ann _ _ _) hU2))
    have hsN : sNorm ξ γ h' s w = Real.exp (-(ξ * γ * t) + ξ * sphereAvg h' s w) := by
      rw [sNorm, hs, ← Real.exp_mul, ← Real.exp_add]; ring_nf
    have hsN0 : ENNReal.ofReal (sNorm ξ γ h' s w) ≠ 0 := (ENNReal.ofReal_pos.2 (sNorm_pos ξ γ h' hs0 w)).ne'
    have hY : BallMass.gbvCost (D h') w s ≤ G h' * ENNReal.ofReal (sNorm ξ γ h' s w) := by
      calc BallMass.gbvCost (D h') w s = Y₀ h' * ENNReal.ofReal (sNorm ξ γ h' s w) :=
            (ENNReal.div_mul_cancel hsN0 ENNReal.ofReal_ne_top).symm
        _ ≤ G h' * _ := mul_le_mul_left (MinkowskiContent.Moments.le_tailHull μ Y₀ h') _
    set V := Deficit.defV P W t w ω with hV
    set E := Real.exp (ξ * γ * c₁ + ξ * sphereAvg h' s w + (ξ - ε) * V) with hE
    have hone : 1 < G h' * ENNReal.ofReal E := by
      have h1 : 1 < BallMass.gbvCost (D (h ω)) w s * ENNReal.ofReal (Real.exp ((ξ - ε) * V)) := by
        have := ENNReal.mul_lt_mul_left (ENNReal.ofReal_pos.2 (Real.exp_pos ((ξ - ε) * V))).ne'
          ENNReal.ofReal_ne_top hlt
        rwa [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add,
          show -(ξ - ε) * V + (ξ - ε) * V = 0 by ring, Real.exp_zero, ENNReal.ofReal_one] at this
      refine h1.trans_le ?_
      calc BallMass.gbvCost (D (h ω)) w s * ENNReal.ofReal (Real.exp ((ξ - ε) * V))
          ≤ cW * (G h' * ENNReal.ofReal (sNorm ξ γ h' s w)) * ENNReal.ofReal (Real.exp ((ξ - ε) * V)) :=
            mul_le_mul_left (hcost.trans (mul_le_mul_right hY _)) _
        _ = G h' * (cW * ENNReal.ofReal (sNorm ξ γ h' s w) * ENNReal.ofReal (Real.exp ((ξ - ε) * V))) := by ring
        _ = G h' * ENNReal.ofReal E := by
            rw [hsN, hcW, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← ENNReal.ofReal_mul (by positivity),
              ← Real.exp_add, ← Real.exp_add, hE]
            congr 3; ring
    have hmem : (h ω, H ω) ∈ S := hv
    show 1 ≤ Φ (h ω, H ω)
    rw [hΦ, indicator_of_mem hmem]
    have he : G h' ^ q * ENNReal.ofReal (Real.exp (q * (ξ * γ * c₁ + ξ * sphereAvg h' s w +
        (ξ - ε) * (γ * t - H ω (t, w))))) = (G h' * ENNReal.ofReal E) ^ q := by
      rw [ENNReal.mul_rpow_of_nonneg _ _ hq0.le, ENNReal.ofReal_rpow_of_nonneg (Real.exp_pos _).le hq0.le,
        ← Real.exp_mul]
      congr 2; simp only [hV, Deficit.defV, hH, hγ]; ring_nf
    rw [he]
    exact ENNReal.one_le_rpow hone.le hq0
  -- step 2: Markov
  have hmk : P {ω | 1 ≤ Φ (h ω, H ω)} ≤ ∫⁻ ω, Φ (h ω, H ω) ∂P := by
    have := mul_meas_ge_le_lintegral₀ (μ := P) (hΦm.comp hJm).aemeasurable 1
    rwa [one_mul] at this
  -- step 3: the joint tilt T2
  have hT2 := Deficit.lintegral_tilt_hbar_band hd hW ht w hΦm
  -- step 4: the tilted integrand
  have hpt : ∀ ω, Φ (addFun (h ω) f, fun p => H ω p + γ * bandG (min p.1 t) (p.2 - w)) *
        ENNReal.ofReal (Real.exp (-(γ * bandField P W t w ω))) ≤
      ENNReal.ofReal (Real.exp (q * (ξ * γ * c₁)) * Real.exp (-((q * ε - γ) * v₀))) *
        (G (h ω) * ENNReal.ofReal (Real.exp (ξ * (sphereAvg (h ω) s w - bandField P W t w ω)))) ^ q := by
    intro ω
    have hback : addFun (addFun (h ω) f) (-f) = h ω := addFun_neg (h ω) f
    have hF : H ω (t, w) + γ * bandG (min t t) (w - w) = bandField P W t w ω + γ * t := by
      rw [min_self, sub_self, ConformalDimension.Chaos.bandG_self ht]
    by_cases hv : v₀ ≤ γ * t - (bandField P W t w ω + γ * t)
    · have hmem : ((addFun (h ω) f, fun p : ℝ × Rd d => H ω p + γ * bandG (min p.1 t) (p.2 - w)) :
          DistRd d × (ℝ × Rd d → ℝ)) ∈ S := by
        show v₀ ≤ γ * t - (H ω (t, w) + γ * bandG (min t t) (w - w))
        rw [hF]; exact hv
      rw [hΦ, indicator_of_mem hmem]
      simp only []
      rw [hback, hF, ENNReal.mul_rpow_of_nonneg _ _ hq0.le,
        ENNReal.ofReal_rpow_of_nonneg (Real.exp_pos _).le hq0.le, ← Real.exp_mul, mul_assoc]
      calc _ = G (h ω) ^ q * ENNReal.ofReal (Real.exp (q * (ξ * γ * c₁ + ξ * sphereAvg (h ω) s w +
            (ξ - ε) * (γ * t - (bandField P W t w ω + γ * t)))) * Real.exp (-(γ * bandField P W t w ω))) := by
            rw [ENNReal.ofReal_mul (Real.exp_pos _).le]
        _ ≤ G (h ω) ^ q * ENNReal.ofReal (Real.exp (q * (ξ * γ * c₁)) * Real.exp (-((q * ε - γ) * v₀)) *
              Real.exp (ξ * (sphereAvg (h ω) s w - bandField P W t w ω) * q)) := by
            refine mul_le_mul_right (ENNReal.ofReal_le_ofReal ?_) _
            rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
            refine Real.exp_le_exp.2 ?_
            have hHv : bandField P W t w ω + v₀ ≤ 0 := by linarith
            nlinarith [mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.2 hq) hHv]
        _ = ENNReal.ofReal (Real.exp (q * (ξ * γ * c₁)) * Real.exp (-((q * ε - γ) * v₀))) *
              (G (h ω) ^ q * ENNReal.ofReal (Real.exp (ξ * (sphereAvg (h ω) s w - bandField P W t w ω) * q))) := by
            rw [ENNReal.ofReal_mul (by positivity)]; ring
    · have hnm : ((addFun (h ω) f, fun p : ℝ × Rd d => H ω p + γ * bandG (min p.1 t) (p.2 - w)) :
          DistRd d × (ℝ × Rd d → ℝ)) ∉ S := by
        show ¬ v₀ ≤ γ * t - (H ω (t, w) + γ * bandG (min t t) (w - w))
        rw [hF]; exact hv
      rw [hΦ, indicator_of_notMem hnm, zero_mul]
      exact bot_le
  -- step 5: the moment bound (hull moments and the Gaussian difference)
  have hΔ := BallMass.var_sphereAvg_sub_band_le hd hW ht hw
  have hGh : ∫⁻ ω, G (h ω) ^ (2 * q) ∂P ≤ ENNReal.ofReal KG := by
    rw [← lintegral_map (hGm.pow_const _) hhm]; exact hGmom
  have hm0 : |∫ ω, (sphereAvg (h ω) s w - bandField P W t w ω) ∂P| ≤ 0 := by rw [hΔ.2.1, abs_zero]
  have hmom := lintegral_mul_exp_rpow_le hΔ.1 hm0 hΔ.2.2 hq0 ξ hGh
  have hX0 : 0 ≤ X₀ := (Real.exp_pos _).le
  set c₂ := Real.exp (q * (ξ * γ * c₁)) * Real.exp (-((q * ε - γ) * v₀)) with hc₂
  have hc₂0 : 0 ≤ c₂ := by positivity
  calc _ ≤ P {ω | 1 ≤ Φ (h ω, H ω)} := measure_mono_ae hsub
    _ ≤ ∫⁻ ω, Φ (h ω, H ω) ∂P := hmk
    _ = ENNReal.ofReal (Real.exp (-(d * t))) * ∫⁻ ω, Φ (addFun (h ω) f,
          fun p => H ω p + γ * bandG (min p.1 t) (p.2 - w)) *
            ENNReal.ofReal (Real.exp (-(γ * bandField P W t w ω))) ∂P := hT2
    _ ≤ ENNReal.ofReal (Real.exp (-(d * t))) * ∫⁻ ω, ENNReal.ofReal c₂ *
          (G (h ω) * ENNReal.ofReal (Real.exp (ξ * (sphereAvg (h ω) s w - bandField P W t w ω)))) ^ q ∂P :=
        mul_le_mul_right (lintegral_mono hpt) _
    _ = ENNReal.ofReal (Real.exp (-(d * t))) * (ENNReal.ofReal c₂ * ∫⁻ ω,
          (G (h ω) * ENNReal.ofReal (Real.exp (ξ * (sphereAvg (h ω) s w - bandField P W t w ω)))) ^ q ∂P) := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    _ ≤ ENNReal.ofReal (Real.exp (-(d * t))) * (ENNReal.ofReal c₂ * (ENNReal.ofReal KG + ENNReal.ofReal X₀)) :=
        mul_le_mul_right (mul_le_mul_right hmom _) _
    _ = ENNReal.ofReal (Real.exp (-(d * t)) * (c₂ * (KG + X₀))) := by
        rw [ENNReal.ofReal_mul (p := Real.exp (-(d * t))) (Real.exp_pos _).le, ENNReal.ofReal_mul (p := c₂) hc₂0,
          ENNReal.ofReal_add hKG0 hX0]
    _ = _ := by congr 1; rw [hc₂]; ring

/-! ## 3. Masses: law transfer, independence and the one-point tilt -/

/-- The band path of a white noise as a random continuous function on `ℝ × ℝ^d`. -/
def BallMass.gbvPath (P : Measure Ω) (V : WN d → Ω → ℝ) (hV : IsWhiteNoise P V) (ω : Ω) : C(ℝ × Rd d, ℝ) :=
  ⟨fun p => bandField P V p.1 p.2 ω, (ConformalDimension.Chaos.isBandField_bandField hV).continuous ω⟩

/-- The critical-limit functional on paths: the vague limit of the positive parts of the critical densities at integer
times (the witness of CH-DEC's `exists_critMeasure_fineSigma`). -/
def BallMass.gbvLim (γ : ℝ) (f : C(ℝ × Rd d, ℝ)) : Measure (Rd d) :=
  LBMHigherDim.vagueLim fun k : ℕ => volume.withDensity fun x =>
    ENNReal.ofReal (max (CriticalCase.Chaos.critDens d γ (fun t x => f (t, x)) k x) 0)

omit [NeZero d] in
theorem BallMass.measurable_gbvLim (γ : ℝ) : Measurable (BallMass.gbvLim (d := d) γ) :=
  LBMHigherDim.measurable_vagueLim (fun _k f => IsLocallyFiniteMeasure.withDensity_ofReal
      (CriticalCase.Chaos.continuous_max_critDens
        (fun _t => f.continuous.comp (continuous_const.prodMk continuous_id)) _))
    (fun k _φ hφ _ => CriticalCase.Chaos.measurable_integral_critPlus_of (fun t x (f : C(ℝ × Rd d, ℝ)) => f (t, x))
      (fun _t f => f.continuous.comp (continuous_const.prodMk continuous_id))
      (fun t x => (continuous_eval_const (t, x)).measurable) γ k hφ.measurable)

omit [NeZero d] in
/-- Measurability of a random continuous function from its evaluations, for an arbitrary σ-algebra. -/
theorem BallMass.gbv_measurable_continuousMap {Ω' : Type} {m : MeasurableSpace Ω'} {g : Ω' → C(ℝ × Rd d, ℝ)}
    (hg : ∀ p, Measurable fun a => g a p) : Measurable g :=
  ContinuousMap.measurable_iff_eval.2 hg

omit [NeZero d] in
theorem BallMass.measurable_gbvPath {V : WN d → Ω → ℝ} (hV : IsWhiteNoise P V) :
    Measurable (BallMass.gbvPath P V hV) :=
  BallMass.gbv_measurable_continuousMap fun p => MinkowskiContent.Field.measurable_bandField p.1 p.2

omit [NeZero d] in
/-- **Law transfer**: the band paths of two white noises on the same space have the same law on `C(ℝ × ℝ^d, ℝ)`.
The Borel σ-algebra of `C(ℝ × ℝ^d, ℝ)` is the trace of the product σ-algebra, on which the laws agree
(`IsWhiteNoise.map_eq_of_ae_eq`). -/
theorem BallMass.map_gbvPath_eq {V V' : WN d → Ω → ℝ} (hV : IsWhiteNoise P V) (hV' : IsWhiteNoise P V') :
    P.map (BallMass.gbvPath P V' hV') = P.map (BallMass.gbvPath P V hV) := by
  have hpi := hV'.map_eq_of_ae_eq hV (fun p : ℝ × Rd d => ConformalDimension.Chaos.bandT p.1 p.2)
    (X := fun p ω => bandField P V' p.1 p.2 ω) (X' := fun p ω => bandField P V p.1 p.2 ω)
    (fun p => MinkowskiContent.Field.measurable_bandField p.1 p.2)
    (fun p => MinkowskiContent.Field.measurable_bandField p.1 p.2)
    (fun p => (ConformalDimension.Chaos.isBandField_bandField hV').ae_eq p.1 p.2)
    (fun p => (ConformalDimension.Chaos.isBandField_bandField hV).ae_eq p.1 p.2)
  have hcoe : Measurable fun f : C(ℝ × Rd d, ℝ) => (f : ℝ × Rd d → ℝ) :=
    measurable_pi_iff.2 fun p => (continuous_eval_const p).measurable
  have hsig : (inferInstance : MeasurableSpace C(ℝ × Rd d, ℝ)) =
      MeasurableSpace.comap (fun f : C(ℝ × Rd d, ℝ) => (f : ℝ × Rd d → ℝ)) MeasurableSpace.pi := by
    rw [ContinuousMap.measurableSpace_eq_iSup_comap_eval, MeasurableSpace.pi, MeasurableSpace.comap_iSup]
    simp_rw [MeasurableSpace.comap_comp]
    rfl
  have hX : ∀ {U : WN d → Ω → ℝ}, Measurable fun ω (p : ℝ × Rd d) => bandField P U p.1 p.2 ω := fun {U} =>
    measurable_pi_iff.2 fun p => MinkowskiContent.Field.measurable_bandField p.1 p.2
  ext B hB
  have hB' : MeasurableSet[MeasurableSpace.comap (fun f : C(ℝ × Rd d, ℝ) => (f : ℝ × Rd d → ℝ))
      MeasurableSpace.pi] B := by rw [← hsig]; exact hB
  obtain ⟨A, hA, rfl⟩ := MeasurableSpace.measurableSet_comap.1 hB'
  rw [Measure.map_apply (BallMass.measurable_gbvPath hV') (hcoe hA),
    Measure.map_apply (BallMass.measurable_gbvPath hV) (hcoe hA)]
  have e := congrArg (fun μ : Measure (ℝ × Rd d → ℝ) => μ A) hpi
  rw [Measure.map_apply hX hA, Measure.map_apply hX hA] at e
  exact e

theorem BallMass.gbv_sqrt_pos : 0 < Real.sqrt (2 * (d : ℝ)) :=
  Real.sqrt_pos.2 (by have : (0 : ℝ) < d := Nat.cast_pos.2 (NeZero.pos d); linarith)

/-- The path functional `gbvLim` applied to the band path is a.s. the critical limit (CH-EX via `exists_critMeasure`,
BAR's compact barrier, CH-DEC's `isCritLimit_vagueLim_of_isCritLimit`). -/
theorem BallMass.ae_isCritLimit_gbvLim (hd : 2 ≤ d) {V : WN d → Ω → ℝ} (hV : IsWhiteNoise P V) :
    ∀ᵐ ω ∂P, CriticalCase.Chaos.IsCritLimit d (Real.sqrt (2 * d)) (CriticalCase.Chaos.bandPathFun P V ω)
      (BallMass.gbvLim (Real.sqrt (2 * d)) (BallMass.gbvPath P V hV ω)) := by
  have hγ0 := BallMass.gbv_sqrt_pos (d := d)
  have hγd : Real.sqrt (2 * d) ^ 2 = 2 * d := Deficit.sqrt_two_mul_sq d
  obtain ⟨M₀, -, -, h₀⟩ := CriticalCase.Chaos.exists_critMeasure d _ hd hγ0 hγd P V hV
  filter_upwards [h₀, CriticalCase.Chaos.ae_forall_compact_barrier hγ0 hγd hV] with ω h hb
  exact CriticalCase.Chaos.isCritLimit_vagueLim_of_isCritLimit (CriticalCase.Chaos.continuous_bandPathFun ω) h.1 h.2
    fun j => by
      obtain ⟨a, ha⟩ := hb _ (isCompact_closedBall (0 : Rd d) j)
      exact ⟨a, CriticalCase.Chaos.mem_barrier_iff.1 ha⟩

/-- **Uniform negative moments of the fine unit-ball mass**: one constant bounds
`E[gbvLim(path_V)(B(0,1))^{−q}]` for every white noise `V` on `(Ω, P)`. It is finite for `V = W` by CH-NEG
(`CriticalCase.Chaos.lintegral_rpow_neg_lt_top`), and the same for all `V` by law transfer. -/
theorem BallMass.gbv_negMoment
    [IsProbabilityMeasure P] (hd : 2 ≤ d) (hW : IsWhiteNoise P W) {q : ℝ} (hq : 0 < q) :
    ∃ N : ℝ, 0 ≤ N ∧ ∀ {V : WN d → Ω → ℝ} (hV : IsWhiteNoise P V),
      ∫⁻ ω, (BallMass.gbvLim (Real.sqrt (2 * d)) (BallMass.gbvPath P V hV ω) (ball 0 1)) ^ (-q) ∂P ≤
        ENNReal.ofReal N := by
  set F : C(ℝ × Rd d, ℝ) → ℝ≥0∞ := fun f => (BallMass.gbvLim (Real.sqrt (2 * d)) f (ball 0 1)) ^ (-q) with hF
  have hFm : Measurable F :=
    ((Measure.measurable_coe measurableSet_ball).comp (BallMass.measurable_gbvLim _)).pow_const _
  have hfin := CriticalCase.Chaos.lintegral_rpow_neg_lt_top hd hW BallMass.gbv_sqrt_pos (Deficit.sqrt_two_mul_sq d)
    (BallMass.ae_isCritLimit_gbvLim hd hW) isOpen_ball ⟨0, mem_ball_self one_pos⟩ hq
  refine ⟨(∫⁻ ω, F (BallMass.gbvPath P W hW ω) ∂P).toReal, ENNReal.toReal_nonneg, fun {V} hV => ?_⟩
  rw [ENNReal.ofReal_toReal hfin.ne]
  refine le_of_eq ?_
  calc ∫⁻ ω, F (BallMass.gbvPath P V hV ω) ∂P = ∫⁻ f, F f ∂(P.map (BallMass.gbvPath P V hV)) :=
        (lintegral_map hFm (BallMass.measurable_gbvPath hV)).symm
    _ = ∫⁻ f, F f ∂(P.map (BallMass.gbvPath P W hW)) := by rw [BallMass.map_gbvPath_eq hW hV]
    _ = _ := lintegral_map hFm (BallMass.measurable_gbvPath hW)

/-- A countable dense subset of `ℝ^d`. -/
def BallMass.gbvDense (d : ℕ) : Set (Rd d) := (TopologicalSpace.exists_countable_dense (Rd d)).choose

omit [NeZero d] in
theorem BallMass.gbvDense_countable : (BallMass.gbvDense d).Countable :=
  (TopologicalSpace.exists_countable_dense (Rd d)).choose_spec.1

omit [NeZero d] in
theorem BallMass.dense_gbvDense : Dense (BallMass.gbvDense d) :=
  (TopologicalSpace.exists_countable_dense (Rd d)).choose_spec.2

instance BallMass.countable_gbvDense_inter (s : ℝ) (w : Rd d) : Countable ↥(BallMass.gbvDense d ∩ ball w s) :=
  (BallMass.gbvDense_countable.mono inter_subset_left).to_subtype

/-- The oscillation `sup_{y ∈ B(w, s)} |F(t, y) − F(t, w)|` of a field at time `t`, through the countable dense set
(a measurable functional of `F`; equal to the true supremum for continuous fields). -/
def BallMass.gbvOsc (t s : ℝ) (w : Rd d) (F : ℝ × Rd d → ℝ) : ℝ≥0∞ :=
  ⨆ y : ↥(BallMass.gbvDense d ∩ ball w s), ENNReal.ofReal |F (t, (y : Rd d)) - F (t, w)|

omit [NeZero d] in
theorem BallMass.measurable_gbvOsc_comp {Ω' : Type} {m : MeasurableSpace Ω'} {F : Ω' → ℝ × Rd d → ℝ}
    {t s : ℝ} {w : Rd d} (hF : ∀ y, Measurable fun a => F a (t, y)) :
    Measurable fun a => BallMass.gbvOsc t s w (F a) :=
  Measurable.iSup fun y => ((hF y).sub (hF w)).abs.ennreal_ofReal

omit [NeZero d] in
/-- For a field continuous in space at time `t` and of finite oscillation, every point of `B(w, s)` obeys the bound. -/
theorem BallMass.abs_sub_le_gbvOsc {F : ℝ × Rd d → ℝ} {t s : ℝ} {w : Rd d} (hF : Continuous fun x => F (t, x))
    (hfin : BallMass.gbvOsc t s w F ≠ ⊤) {y : Rd d} (hy : y ∈ ball w s) :
    |F (t, y) - F (t, w)| ≤ (BallMass.gbvOsc t s w F).toReal := by
  set c := (BallMass.gbvOsc t s w F).toReal
  have hS : IsClosed {x : Rd d | |F (t, x) - F (t, w)| ≤ c} :=
    isClosed_le ((hF.sub continuous_const).abs) continuous_const
  have hsub : ball w s ∩ BallMass.gbvDense d ⊆ {x : Rd d | |F (t, x) - F (t, w)| ≤ c} := by
    intro x hx
    have h1 : ENNReal.ofReal |F (t, x) - F (t, w)| ≤ BallMass.gbvOsc t s w F :=
      le_iSup (fun y : ↥(BallMass.gbvDense d ∩ ball w s) => ENNReal.ofReal |F (t, (y : Rd d)) - F (t, w)|)
        ⟨x, hx.2, hx.1⟩
    exact (ENNReal.ofReal_le_iff_le_toReal hfin).1 h1
  exact closure_minimal hsub hS (BallMass.dense_gbvDense.open_subset_closure_inter isOpen_ball hy)

omit [NeZero d] in
/-- The oscillation of the band field at time `t` on `B(w, e^{−t})` is at most `2 cellSup` of BAR's cell at
`n = ⌊t⌋`. -/
theorem BallMass.gbvOsc_le_cellSup {t : ℝ} (ht : 0 ≤ t) (w : Rd d) (ω : Ω) :
    BallMass.gbvOsc t (Real.exp (-t)) w (fun p => bandField P W p.1 p.2 ω) ≤
      ENNReal.ofReal (2 * CriticalCase.Chaos.cellSup P W ⌊t⌋₊ w ω) := by
  refine iSup_le fun y => ENNReal.ofReal_le_ofReal ?_
  set n := ⌊t⌋₊ with hn
  have htn : (n : ℝ) ≤ t := Nat.floor_le ht
  have htn' : t ≤ n + 1 := (Nat.lt_floor_add_one t).le
  have hcell : ∀ x ∈ closedBall w (Real.exp (-t)),
      ((t, x) : ℝ × Rd d) ∈ ConformalDimension.Chaos.cell n w := fun x hx =>
    ⟨⟨htn, htn'⟩, closedBall_subset_closedBall (Real.exp_le_exp.2 (by linarith)) hx⟩
  have h1 := CriticalCase.Chaos.le_cellSup (P := P) (W := W) (hcell y (ball_subset_closedBall y.2.2)) ω
  have h2 := CriticalCase.Chaos.le_cellSup (P := P) (W := W)
    (hcell w (mem_closedBall_self (Real.exp_pos _).le)) ω
  have h3 := abs_sub_le (bandField P W t (y : Rd d) ω) (bandField P W n w ω) (bandField P W t w ω)
  rw [abs_sub_comm (bandField P W n w ω)] at h3
  simp only at h1 h2
  linarith

omit [NeZero d] in
/-- Under the one-point tilt at `(t, w)`, the oscillation on `B(w, e^{−t})` grows by at most `γ L/2`
(`Deficit.self_sub_bandG_le`). -/
theorem BallMass.gbvOsc_tilt_le {t : ℝ} (ht : 0 ≤ t) (w : Rd d) {γ : ℝ} (hγ : 0 ≤ γ) (F : ℝ × Rd d → ℝ) :
    BallMass.gbvOsc t (Real.exp (-t)) w (fun p => F p + γ * bandG (min p.1 t) (p.2 - w)) ≤
      BallMass.gbvOsc t (Real.exp (-t)) w F + ENNReal.ofReal (γ * (ConformalDimension.Chaos.bandL d / 2)) := by
  refine iSup_le fun y => ?_
  have hy : ‖(y : Rd d) - w‖ < Real.exp (-t) := by
    have := y.2.2; rwa [mem_ball, dist_eq_norm] at this
  have hb := Deficit.self_sub_bandG_le ht ((y : Rd d) - w)
  have hL := ConformalDimension.Chaos.bandL_nonneg (d := d)
  have hb2 : (Real.exp t * ‖(y : Rd d) - w‖) ^ 2 ≤ 1 := by
    have h0 : 0 ≤ Real.exp t * ‖(y : Rd d) - w‖ := by positivity
    have h1 : Real.exp t * ‖(y : Rd d) - w‖ ≤ 1 := by
      calc Real.exp t * ‖(y : Rd d) - w‖ ≤ Real.exp t * Real.exp (-t) :=
            mul_le_mul_of_nonneg_left hy.le (Real.exp_pos _).le
        _ = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    nlinarith
  have hG : |bandG t ((y : Rd d) - w) - t| ≤ ConformalDimension.Chaos.bandL d / 2 := by
    rw [abs_sub_comm, abs_of_nonneg hb.1]
    calc t - bandG t ((y : Rd d) - w) ≤ ConformalDimension.Chaos.bandL d / 2 * (Real.exp t * ‖(y : Rd d) - w‖) ^ 2 :=
          hb.2
      _ ≤ ConformalDimension.Chaos.bandL d / 2 * 1 := mul_le_mul_of_nonneg_left hb2 (by positivity)
      _ = _ := mul_one _
  have hval : (F (t, (y : Rd d)) + γ * bandG (min t t) ((y : Rd d) - w)) -
      (F (t, w) + γ * bandG (min t t) (w - w)) =
      (F (t, (y : Rd d)) - F (t, w)) + γ * (bandG t ((y : Rd d) - w) - t) := by
    rw [min_self, sub_self, ConformalDimension.Chaos.bandG_self ht]; ring
  calc ENNReal.ofReal |(F (t, (y : Rd d)) + γ * bandG (min t t) ((y : Rd d) - w)) -
        (F (t, w) + γ * bandG (min t t) (w - w))|
      ≤ ENNReal.ofReal (|F (t, (y : Rd d)) - F (t, w)| + γ * (ConformalDimension.Chaos.bandL d / 2)) := by
        refine ENNReal.ofReal_le_ofReal ?_
        rw [hval]
        refine (abs_add_le _ _).trans (add_le_add le_rfl ?_)
        rw [abs_mul, abs_of_nonneg hγ]
        exact mul_le_mul_of_nonneg_left hG hγ
    _ = ENNReal.ofReal |F (t, (y : Rd d)) - F (t, w)| +
          ENNReal.ofReal (γ * (ConformalDimension.Chaos.bandL d / 2)) :=
        ENNReal.ofReal_add (abs_nonneg _) (by positivity)
    _ ≤ _ := add_le_add_left (le_iSup (fun y : ↥(BallMass.gbvDense d ∩ ball w (Real.exp (-t))) =>
        ENNReal.ofReal |F (t, (y : Rd d)) - F (t, w)|) y) _

/-- The coarse factor of the mass estimate, as a functional of the field:
`1{V ≥ v₀} e^{q(−εV + γ osc)}` with `V = γt − F(t, w)`. -/
def BallMass.gbvMassΦ (γ ε q v₀ t s : ℝ) (w : Rd d) (F : ℝ × Rd d → ℝ) : ℝ≥0∞ :=
  {F : ℝ × Rd d → ℝ | v₀ ≤ γ * t - F (t, w)}.indicator
    (fun F => ENNReal.ofReal (Real.exp (q * (-(ε * (γ * t - F (t, w))) + γ * (BallMass.gbvOsc t s w F).toReal)))) F

omit [NeZero d] in
theorem BallMass.measurable_gbvMassΦ_comp {Ω' : Type} {m : MeasurableSpace Ω'} {F : Ω' → ℝ × Rd d → ℝ}
    (γ ε q v₀ t s : ℝ) (w : Rd d) (hF : ∀ y, Measurable fun a => F a (t, y)) :
    Measurable fun a => BallMass.gbvMassΦ γ ε q v₀ t s w (F a) := by
  have e : (fun a => BallMass.gbvMassΦ γ ε q v₀ t s w (F a)) = fun a =>
      if v₀ ≤ γ * t - F a (t, w) then ENNReal.ofReal (Real.exp (q * (-(ε * (γ * t - F a (t, w))) +
        γ * (BallMass.gbvOsc t s w (F a)).toReal))) else 0 := by
    funext a
    simp only [BallMass.gbvMassΦ, Set.indicator_apply, Set.mem_ofPred_eq]
  rw [e]
  refine Measurable.ite (measurableSet_le measurable_const (measurable_const.sub (hF w))) ?_ measurable_const
  exact (Real.measurable_exp.comp (measurable_const.mul ((measurable_const.sub (hF w)).const_mul _ |>.neg.add
    ((BallMass.measurable_gbvOsc_comp hF).ennreal_toReal.const_mul _)))).ennreal_ofReal

theorem BallMass.gbv_rpow_neg_le {x y : ℝ≥0∞} (hxy : x ≤ y) {q : ℝ} (hq : 0 ≤ q) : y ^ (-q) ≤ x ^ (-q) := by
  rw [ENNReal.rpow_neg, ENNReal.rpow_neg]
  exact ENNReal.inv_le_inv.2 (ENNReal.rpow_le_rpow hxy hq)

/-- **Per-point mass estimate** (tilted form of CD (6.9) for the masses, blueprint `CD-C.md`
§4.1): if `M` is a.s. the critical chaos of `H`, there is `K` such that for all `t ≥ 0`, `w`, `v₀`,
`P(V_t(w) ≥ v₀, M(B(w, e^{−t})) < e^{−(γ+ε)V_t(w)}) ≤ K e^{−dt} e^{−(qε−γ)v₀}`. Route: CH-DEC's window decomposition
with the fine version `gbvLim(path_{W'})`, the lower bound `M(B) ≥ e^{−γ(V + osc)} Y`, Markov with `Y^{−q}`, independence
of `Y` (fine noise) from the coarse factor (`𝓕_t`), the one-point tilt T1, and `cellSup` moments. -/
theorem BallMass.gbv_mass_bound
    [IsProbabilityMeasure P] (hd : 2 ≤ d) (hW : IsWhiteNoise P W) {M : Ω → Measure (Rd d)}
    (hM : ∀ᵐ ω ∂P, CriticalCase.Chaos.IsCritLimit d (Real.sqrt (2 * d)) (CriticalCase.Chaos.bandPathFun P W ω) (M ω))
    {ε q : ℝ} (hε : 0 < ε) (hq : Real.sqrt (2 * d) ≤ q * ε) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ t : ℝ, 0 ≤ t → ∀ w : Rd d, ∀ v₀ : ℝ,
      P {ω | v₀ ≤ Deficit.defV P W t w ω ∧ M ω (ball w (Real.exp (-t))) <
        ENNReal.ofReal (Real.exp (-(Real.sqrt (2 * d) + ε) * Deficit.defV P W t w ω))} ≤
        ENNReal.ofReal (K * Real.exp (-(d * t)) * Real.exp (-((q * ε - Real.sqrt (2 * d)) * v₀))) := by
  set γ := Real.sqrt (2 * d) with hγ
  have hγ0 : 0 < γ := BallMass.gbv_sqrt_pos
  have hγd : γ ^ 2 = 2 * d := Deficit.sqrt_two_mul_sq d
  have hq0 : 0 < q := by
    by_contra hneg
    have hneg : q ≤ 0 := le_of_not_gt hneg
    have : q * ε ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hneg hε.le
    linarith
  obtain ⟨N, hN0, hN⟩ := BallMass.gbv_negMoment hd hW hq0
  set bL := ConformalDimension.Chaos.bandL d with hbL
  have hbL0 : 0 ≤ bL := ConformalDimension.Chaos.bandL_nonneg
  set cE := CriticalCase.Chaos.cellExpConst d (2 * q * γ) with hcE
  refine ⟨Real.exp (q * γ * (γ * (bL / 2))) * max cE 0 * N, by positivity, fun t ht w v₀ => ?_⟩
  set s := Real.exp (-t) with hs
  have hs0 : 0 < s := Real.exp_pos _
  set W' := MinkowskiContent.Field.wnScale W (Real.exp_pos (-t)) w with hW'def
  have hW' : IsWhiteNoise P W' := MinkowskiContent.Field.isWhiteNoise_wnScale hW (Real.exp_pos (-t)) w
  set Mf : Ω → Measure (Rd d) := fun ω => BallMass.gbvLim γ (BallMass.gbvPath P W' hW' ω) with hMf
  have hMfm : Measurable[MinkowskiContent.Field.fineSigma P W t] Mf :=
    (BallMass.measurable_gbvLim γ).comp (BallMass.gbv_measurable_continuousMap
      (m := MinkowskiContent.Field.fineSigma P W t)
      fun p => CriticalCase.Chaos.measurable_bandField_wnScale_fineSigma hW ht w p.1 p.2)
  have hMfm' : Measurable Mf := hMfm.mono (MinkowskiContent.Field.fineSigma_le t) le_rfl
  have hMfc : ∀ᵐ ω ∂P, CriticalCase.Chaos.IsCritLimit d γ (CriticalCase.Chaos.bandPathFun P W' ω) (Mf ω) :=
    BallMass.ae_isCritLimit_gbvLim hd hW'
  have hdec := CriticalCase.Chaos.ae_decomp hd hW hγ0 hγd hM ht w hMfc
  set Hf : Ω → ℝ × Rd d → ℝ := fun ω p => bandField P W p.1 p.2 ω with hHf
  set Yf : Ω → ℝ≥0∞ := fun ω => Mf ω (ball 0 1) with hYf
  have hoscfin : ∀ ω, BallMass.gbvOsc t s w (Hf ω) ≠ ⊤ := fun ω =>
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top (BallMass.gbvOsc_le_cellSup ht w ω)
  set Z : Ω → ℝ≥0∞ := fun ω => BallMass.gbvMassΦ γ ε q v₀ t s w (Hf ω) * Yf ω ^ (-q) with hZ
  -- step 1: the bad event lies a.s. in `{Z ≥ 1}`
  have hsub : {ω | v₀ ≤ Deficit.defV P W t w ω ∧ M ω (ball w s) <
      ENNReal.ofReal (Real.exp (-(γ + ε) * Deficit.defV P W t w ω))} ≤ᵐ[P] {ω | 1 ≤ Z ω} := by
    filter_upwards [hdec] with ω hω hbad
    obtain ⟨hv, hlt⟩ := hbad
    set V := Deficit.defV P W t w ω with hV
    set osc := (BallMass.gbvOsc t s w (Hf ω)).toReal with hosc
    -- the mass of `B(w, s)` from below
    have hT : Measurable fun u : Rd d => w + s • u := (continuous_const.add (continuous_id.const_smul s)).measurable
    have hpre : (fun u : Rd d => w + s • u) ⁻¹' ball w s = ball 0 1 := by
      ext u
      simp only [mem_preimage, mem_ball, dist_eq_norm, add_sub_cancel_left, sub_zero, norm_smul,
        Real.norm_eq_abs, abs_of_pos hs0]
      constructor
      · intro h; nlinarith [norm_nonneg u]
      · intro h; nlinarith [norm_nonneg u]
    have hmass : ENNReal.ofReal (Real.exp (-(γ * (V + osc)))) * Yf ω ≤ M ω (ball w s) := by
      rw [hω, Measure.map_apply hT measurableSet_ball, hpre,
        withDensity_apply _ measurableSet_ball, ← setLIntegral_const]
      refine setLIntegral_mono ((Real.continuous_exp.comp ((continuous_const.mul
        ((ConformalDimension.Chaos.isBandField_bandField hW).continuous ω |>.comp
          (continuous_const.prodMk (continuous_const.add (continuous_id.const_smul s))))).sub
          continuous_const)).measurable.ennreal_ofReal) fun u hu => ENNReal.ofReal_le_ofReal ?_
      refine Real.exp_le_exp.2 ?_
      have hyb : w + s • u ∈ ball w s := by
        rw [← hpre] at hu; exact hu
      have hosc' := BallMass.abs_sub_le_gbvOsc (F := Hf ω) (t := t)
        (((ConformalDimension.Chaos.isBandField_bandField hW).continuous ω).comp
          (continuous_const.prodMk continuous_id)) (hoscfin ω) hyb
      have h1 := (abs_le.1 hosc').1
      simp only [hHf] at h1
      have hV' : V = γ * t - bandField P W t w ω := rfl
      have h2 : γ * (γ * t - bandField P W t (w + s • u) ω) ≤ γ * (V + osc) :=
        mul_le_mul_of_nonneg_left (by rw [hV']; linarith) hγ0.le
      have h3 : (2 : ℝ) * d * t = γ * (γ * t) := by rw [← mul_assoc, ← sq, hγd]
      linarith
    -- hence `Y < e^{−εV + γ osc}`
    have hY : Yf ω < ENNReal.ofReal (Real.exp (-(ε * V) + γ * osc)) := by
      by_contra hc
      have hc : ENNReal.ofReal (Real.exp (-(ε * V) + γ * osc)) ≤ Yf ω := le_of_not_gt hc
      refine absurd hlt (not_lt.2 ?_)
      calc ENNReal.ofReal (Real.exp (-(γ + ε) * V)) = ENNReal.ofReal (Real.exp (-(γ * (V + osc)))) *
            ENNReal.ofReal (Real.exp (-(ε * V) + γ * osc)) := by
            rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]; congr 2; ring
        _ ≤ ENNReal.ofReal (Real.exp (-(γ * (V + osc)))) * Yf ω := mul_le_mul_right hc _
        _ ≤ M ω (ball w s) := hmass
    -- and `Z ≥ 1`
    have hΦ : BallMass.gbvMassΦ γ ε q v₀ t s w (Hf ω) = ENNReal.ofReal (Real.exp (q * (-(ε * V) + γ * osc))) := by
      rw [BallMass.gbvMassΦ, indicator_of_mem (show Hf ω ∈ {F : ℝ × Rd d → ℝ | v₀ ≤ γ * t - F (t, w)} from hv)]
      rfl
    have hYq : (ENNReal.ofReal (Real.exp (-(ε * V) + γ * osc))) ^ (-q) ≤ Yf ω ^ (-q) :=
      BallMass.gbv_rpow_neg_le hY.le hq0.le
    rw [ENNReal.ofReal_rpow_of_pos (Real.exp_pos _), ← Real.exp_mul] at hYq
    show 1 ≤ BallMass.gbvMassΦ γ ε q v₀ t s w (Hf ω) * Yf ω ^ (-q)
    rw [hΦ]
    calc (1 : ℝ≥0∞) = ENNReal.ofReal (Real.exp (q * (-(ε * V) + γ * osc))) *
          ENNReal.ofReal (Real.exp ((-(ε * V) + γ * osc) * -q)) := by
          rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add,
            show q * (-(ε * V) + γ * osc) + (-(ε * V) + γ * osc) * -q = 0 by ring, Real.exp_zero,
            ENNReal.ofReal_one]
      _ ≤ _ := mul_le_mul_right hYq _
  -- step 2: Markov
  have hΦm : Measurable fun ω => BallMass.gbvMassΦ γ ε q v₀ t s w (Hf ω) :=
    BallMass.measurable_gbvMassΦ_comp γ ε q v₀ t s w fun y => MinkowskiContent.Field.measurable_bandField t y
  have hYm : Measurable fun ω => Yf ω ^ (-q) :=
    ((Measure.measurable_coe measurableSet_ball).comp hMfm').pow_const _
  have hmk : P {ω | 1 ≤ Z ω} ≤ ∫⁻ ω, Z ω ∂P := by
    have := mul_meas_ge_le_lintegral₀ (μ := P) (hΦm.mul hYm).aemeasurable 1
    rwa [one_mul] at this
  -- step 3: independence of the fine mass from the coarse factor
  have hind : ∫⁻ ω, Z ω ∂P = (∫⁻ ω, BallMass.gbvMassΦ γ ε q v₀ t s w (Hf ω) ∂P) * ∫⁻ ω, Yf ω ^ (-q) ∂P :=
    lintegral_mul_eq_lintegral_mul_lintegral_of_independent_measurableSpace
      (MinkowskiContent.Field.filt_le t) (MinkowskiContent.Field.fineSigma_le t)
      (MinkowskiContent.Field.indep_fineSigma_filt hW t).symm
      (BallMass.measurable_gbvMassΦ_comp (m := MinkowskiContent.Field.filt P W t) γ ε q v₀ t s w
        fun y => MinkowskiContent.Field.measurable_bandField_filt hW le_rfl y)
      (((Measure.measurable_coe measurableSet_ball).comp hMfm).pow_const _)
  -- step 4: the one-point tilt T1 on the coarse factor
  have hT1 := Deficit.lintegral_tilt_band_point hd hW ht w
    (BallMass.measurable_gbvMassΦ_comp (F := id) γ ε q v₀ t s w fun y =>
      measurable_pi_apply (X := fun _ : ℝ × Rd d => ℝ) ((t, y) : ℝ × Rd d))
  set n := ⌊t⌋₊ with hn
  set c₃ := Real.exp (q * γ * (γ * (bL / 2))) * Real.exp (-((q * ε - γ) * v₀)) with hc₃
  have hpt : ∀ ω, BallMass.gbvMassΦ γ ε q v₀ t s w (fun p => Hf ω p + γ * bandG (min p.1 t) (p.2 - w)) *
        ENNReal.ofReal (Real.exp (-(γ * bandField P W t w ω))) ≤
      ENNReal.ofReal c₃ * ENNReal.ofReal (Real.exp (2 * q * γ * CriticalCase.Chaos.cellSup P W n w ω)) := by
    intro ω
    have hF : Hf ω (t, w) + γ * bandG (min t t) (w - w) = bandField P W t w ω + γ * t := by
      rw [min_self, sub_self, ConformalDimension.Chaos.bandG_self ht]
    have hcs := CriticalCase.Chaos.cellSup_nonneg (P := P) (W := W) n w ω
    by_cases hv : v₀ ≤ γ * t - (bandField P W t w ω + γ * t)
    · have hmem : (fun p : ℝ × Rd d => Hf ω p + γ * bandG (min p.1 t) (p.2 - w)) ∈
          {F : ℝ × Rd d → ℝ | v₀ ≤ γ * t - F (t, w)} := by
        show v₀ ≤ γ * t - (Hf ω (t, w) + γ * bandG (min t t) (w - w))
        rw [hF]; exact hv
      rw [BallMass.gbvMassΦ, indicator_of_mem hmem]
      simp only []
      rw [hF]
      -- the tilted oscillation
      have hosc1 := BallMass.gbvOsc_tilt_le ht w hγ0.le (Hf ω)
      have hosc2 := BallMass.gbvOsc_le_cellSup (P := P) (W := W) ht w ω
      have hosc3 : (BallMass.gbvOsc t s w (fun p => Hf ω p + γ * bandG (min p.1 t) (p.2 - w))).toReal ≤
          2 * CriticalCase.Chaos.cellSup P W n w ω + γ * (bL / 2) := by
        refine ENNReal.toReal_le_of_le_ofReal (by positivity) (hosc1.trans ?_)
        rw [ENNReal.ofReal_add (by positivity) (by positivity)]
        exact add_le_add hosc2 le_rfl
      rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← ENNReal.ofReal_mul (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [← Real.exp_add, hc₃, ← Real.exp_add, ← Real.exp_add]
      refine Real.exp_le_exp.2 ?_
      have hHv : bandField P W t w ω + v₀ ≤ 0 := by linarith
      have h4 := mul_le_mul_of_nonneg_left hosc3 (mul_pos hq0 hγ0).le
      nlinarith [mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.2 hq) hHv]
    · have hnm : (fun p : ℝ × Rd d => Hf ω p + γ * bandG (min p.1 t) (p.2 - w)) ∉
          {F : ℝ × Rd d → ℝ | v₀ ≤ γ * t - F (t, w)} := by
        show ¬ v₀ ≤ γ * t - (Hf ω (t, w) + γ * bandG (min t t) (w - w))
        rw [hF]; exact hv
      rw [BallMass.gbvMassΦ, indicator_of_notMem hnm, zero_mul]
      exact bot_le
  have hcell := CriticalCase.Chaos.lintegral_exp_cellSup_le hW (l := 2 * q * γ) (by positivity) n w
  have hc₃0 : 0 ≤ c₃ := by positivity
  have hcoarse : ∫⁻ ω, BallMass.gbvMassΦ γ ε q v₀ t s w (Hf ω) ∂P ≤
      ENNReal.ofReal (Real.exp (-(d * t))) * (ENNReal.ofReal c₃ * ENNReal.ofReal (max cE 0)) := by
    calc ∫⁻ ω, BallMass.gbvMassΦ γ ε q v₀ t s w (Hf ω) ∂P
        = ENNReal.ofReal (Real.exp (-(d * t))) * ∫⁻ ω, BallMass.gbvMassΦ γ ε q v₀ t s w
            (fun p => Hf ω p + γ * bandG (min p.1 t) (p.2 - w)) *
              ENNReal.ofReal (Real.exp (-(γ * bandField P W t w ω))) ∂P := hT1
      _ ≤ ENNReal.ofReal (Real.exp (-(d * t))) * ∫⁻ ω, ENNReal.ofReal c₃ *
            ENNReal.ofReal (Real.exp (2 * q * γ * CriticalCase.Chaos.cellSup P W n w ω)) ∂P :=
          mul_le_mul_right (lintegral_mono hpt) _
      _ = ENNReal.ofReal (Real.exp (-(d * t))) * (ENNReal.ofReal c₃ *
            ∫⁻ ω, ENNReal.ofReal (Real.exp (2 * q * γ * CriticalCase.Chaos.cellSup P W n w ω)) ∂P) := by
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      _ ≤ _ := mul_le_mul_right (mul_le_mul_right (hcell.trans (ENNReal.ofReal_le_ofReal (le_max_left _ _))) _) _
  -- step 5: assemble
  calc _ ≤ P {ω | 1 ≤ Z ω} := measure_mono_ae hsub
    _ ≤ ∫⁻ ω, Z ω ∂P := hmk
    _ = (∫⁻ ω, BallMass.gbvMassΦ γ ε q v₀ t s w (Hf ω) ∂P) * ∫⁻ ω, Yf ω ^ (-q) ∂P := hind
    _ ≤ (ENNReal.ofReal (Real.exp (-(d * t))) * (ENNReal.ofReal c₃ * ENNReal.ofReal (max cE 0))) *
          ENNReal.ofReal N := mul_le_mul' hcoarse (hN hW')
    _ = ENNReal.ofReal (Real.exp (-(d * t)) * (c₃ * max cE 0) * N) := by
        rw [ENNReal.ofReal_mul (p := Real.exp (-(d * t)) * (c₃ * max cE 0)) (by positivity),
          ENNReal.ofReal_mul (p := Real.exp (-(d * t))) (Real.exp_pos _).le,
          ENNReal.ofReal_mul (p := c₃) hc₃0]
    _ = _ := by congr 1; rw [hc₃]; ring

/-- **The scale-`m` marks** (node `cd.prop.6.2#marks`, contract `cd.prop.6.2#marks@crit-1`, CD l. 958–960). The
cost mark at `(w, s)` is `gbvCost (D_{h̄}) w s`. It adds the crossing cost `setDistIn` of the shell `s/8 → s` inside
the buffer `ann w (s/16) (2s)` and the separator-connection cost `aroundDist` of the shell `3s/16 → 3s/8`, so it bounds
both shell costs of `GridBoundV`. The mass mark is `μ(B(w, s))`. It is a.s. positive and finite for every `w` and
`s > 0` at once, by CH-NEG's full support and local finiteness of the critical chaos. -/
theorem BallMass.cd_prop_6_2_marks [IsProbabilityMeasure P] (hd : 2 ≤ d) (hW : IsWhiteNoise P W)
    {M : Ω → Measure (Rd d)}
    (hM : ∀ᵐ ω ∂P, CriticalCase.Chaos.IsCritLimit d (Real.sqrt (2 * d)) (CriticalCase.Chaos.bandPathFun P W ω) (M ω)) :
    (∀ (D : ContMetric d) (w : Rd d) (s : ℝ),
      setDistIn D (ann w (s / 16) (2 * s)) (Metric.sphere w (s / 8)) (Metric.sphere w s) ≤ BallMass.gbvCost D w s ∧
      aroundDist D w (3 * s / 16) (3 * s / 8) ≤ BallMass.gbvCost D w s) ∧
    ∀ᵐ ω ∂P, ∀ (w : Rd d) (s : ℝ), 0 < s → 0 < M ω (ball w s) ∧ M ω (ball w s) < ⊤ := by
  refine ⟨fun D w s => ⟨le_self_add, le_add_self⟩, ?_⟩
  filter_upwards [CriticalCase.Chaos.ae_fullSupport hd hW BallMass.gbv_sqrt_pos (Deficit.sqrt_two_mul_sq d) hM, hM]
    with ω hpos hMω w s hs
  have hloc := hMω.1
  exact ⟨hpos _ isOpen_ball ⟨w, mem_ball_self hs⟩, measure_ball_lt_top⟩

/-- **CD (6.9), tilted form** (node `cd.prop.6.2#eq6.9`, contract `cd.prop.6.2#eq6.9@crit-1`, CD l. 960–966). Let
`γ = √(2d)`. For every `ε > 0` and every moment order `q` with `γ ≤ qε` there is `K` such that for all `t ≥ 0`, all
`‖w‖ ≤ R` and all levels `v₀`, two events have (outer) probability at most `K e^{−dt} e^{−(qε−γ)v₀}`: "`V_t(w) ≥ v₀`
and the cost mark exceeds `e^{−(ξ−ε)V}`", and "`V_t(w) ≥ v₀` and the mass mark is below `e^{−(γ+ε)V}`". This is the
conditional moment bound (6.9) of order `b = q`, already combined with the conditional Markov inequality and the
Gaussian density (6.6) of `H_t(w)`; (6.10) consumes (6.9) only in this form. The tilts T1/T2 replace the literal
conditioning "given `H_n(z) = a`" (statement change, see the report). The mass normalization `e^{γH − γQn} = e^{−γV}`
at `Q = γ = √(2d)` is built in. -/
theorem BallMass.cd_prop_6_2_eq6_9 [IsProbabilityMeasure P] (hd : 2 ≤ d) {ξ : ℝ} (hξ : 0 < ξ)
    {D : DistRd d → ContMetric d} (hD : IsStrongExpMetric d ξ (Real.sqrt (2 * d)) D) (hW : IsWhiteNoise P W)
    {M : Ω → Measure (Rd d)}
    (hM : ∀ᵐ ω ∂P, CriticalCase.Chaos.IsCritLimit d (Real.sqrt (2 * d)) (CriticalCase.Chaos.bandPathFun P W ω) (M ω))
    {ε q : ℝ} (hε : 0 < ε) (hq : Real.sqrt (2 * d) ≤ q * ε) (R : ℝ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ t : ℝ, 0 ≤ t → ∀ w : Rd d, ‖w‖ ≤ R → ∀ v₀ : ℝ,
      P {ω | v₀ ≤ Deficit.defV P W t w ω ∧
        ENNReal.ofReal (Real.exp (-(ξ - ε) * Deficit.defV P W t w ω)) <
          BallMass.gbvCost (D (ConformalDimension.Chaos.hbar P W ω)) w (Real.exp (-t))} ≤
        ENNReal.ofReal (K * Real.exp (-(d * t)) * Real.exp (-((q * ε - Real.sqrt (2 * d)) * v₀))) ∧
      P {ω | v₀ ≤ Deficit.defV P W t w ω ∧ M ω (ball w (Real.exp (-t))) <
        ENNReal.ofReal (Real.exp (-(Real.sqrt (2 * d) + ε) * Deficit.defV P W t w ω))} ≤
        ENNReal.ofReal (K * Real.exp (-(d * t)) * Real.exp (-((q * ε - Real.sqrt (2 * d)) * v₀))) := by
  obtain ⟨K₁, hK₁, h₁⟩ := BallMass.gbv_cost_bound hd hξ hD hW hε hq R
  obtain ⟨K₂, hK₂, h₂⟩ := BallMass.gbv_mass_bound hd hW hM hε hq
  refine ⟨max K₁ K₂, le_max_of_le_left hK₁, fun t ht w hw v₀ =>
    ⟨(h₁ t ht w hw v₀).trans ?_, (h₂ t ht w v₀).trans ?_⟩⟩
  all_goals
    refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le) (Real.exp_pos _).le)
  · exact le_max_left _ _
  · exact le_max_right _ _

/-! ## 4. The grid: Borel–Cantelli and the headline -/

/-- **(6.11) from (6.10)**, deterministic: with `V ≥ 0` and `ϑ(γ+ε) + η ≤ ξ − ε`, a cost at most `e^{−(ξ−ε)V}` and a
mass at least `e^{−(γ+ε)V}` give `cost ≤ mass^ϑ e^{−ηV}`. -/
theorem BallMass.gbv_combine {ξ γ ε ϑ η V : ℝ} (hV : 0 ≤ V) (hϑ : 0 < ϑ) (hpar : ϑ * (γ + ε) + η ≤ ξ - ε)
    {x μB : ℝ≥0∞} (hx : x ≤ ENNReal.ofReal (Real.exp (-(ξ - ε) * V)))
    (hμ : ENNReal.ofReal (Real.exp (-(γ + ε) * V)) ≤ μB) (hμt : μB ≠ ⊤) :
    x ≤ ENNReal.ofReal (1 * μB.toReal ^ ϑ * Real.exp (-η * V)) := by
  refine hx.trans (ENNReal.ofReal_le_ofReal ?_)
  have h1 : Real.exp (-(γ + ε) * V) ≤ μB.toReal := (ENNReal.ofReal_le_iff_le_toReal hμt).1 hμ
  have h2 : Real.exp (-(γ + ε) * V) ^ ϑ ≤ μB.toReal ^ ϑ := Real.rpow_le_rpow (Real.exp_pos _).le h1 hϑ.le
  rw [← Real.exp_mul] at h2
  calc Real.exp (-(ξ - ε) * V) ≤ Real.exp (-(γ + ε) * V * ϑ) * Real.exp (-η * V) := by
        rw [← Real.exp_add]
        refine Real.exp_le_exp.2 ?_
        nlinarith [mul_le_mul_of_nonneg_right hpar hV]
    _ ≤ μB.toReal ^ ϑ * Real.exp (-η * V) := mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le
    _ = 1 * μB.toReal ^ ϑ * Real.exp (-η * V) := by ring

/-- Borel–Cantelli over finite families with summable total outer measure (no measurability needed). -/
theorem BallMass.gbv_ae_eventually_forall_notMem {ι : Type*} (G : ℕ → Finset ι) (E : ℕ → ι → Set Ω) {b : ℕ → ℝ}
    (hb0 : ∀ m, 0 ≤ b m) (hb : Summable b) (hE : ∀ m, ∑ w ∈ G m, P (E m w) ≤ ENNReal.ofReal (b m)) :
    ∀ᵐ ω ∂P, ∀ᶠ m in atTop, ∀ w ∈ G m, ω ∉ E m w := by
  set F : ℕ → Set Ω := fun m => ⋃ w ∈ G m, E m w with hF
  have hFb : ∀ m, P (F m) ≤ ENNReal.ofReal (b m) := fun m => (measure_biUnion_finset_le _ _).trans (hE m)
  have hsum : ∑' m, P (F m) ≠ ⊤ := by
    refine ne_top_of_le_ne_top ?_ (ENNReal.tsum_le_tsum hFb)
    rw [← ENNReal.ofReal_tsum_of_nonneg hb0 hb]
    exact ENNReal.ofReal_ne_top
  filter_upwards [ae_eventually_notMem hsum] with ω hω
  filter_upwards [hω] with m hm w hw hmem
  exact hm (mem_biUnion hw hmem)

omit [NeZero d] in
theorem BallMass.gbv_exp_neg_mul_log_two (m : ℕ) : ((2 : ℝ) ^ d) ^ m * Real.exp (-(d * (m * Real.log 2))) = 1 := by
  have h : Real.exp (d * (m * Real.log 2)) = ((2 : ℝ) ^ d) ^ m := by
    rw [← pow_mul, show (d : ℝ) * (m * Real.log 2) = ((d * m : ℕ) : ℝ) * Real.log 2 by push_cast; ring,
      Real.exp_nat_mul, Real.exp_log two_pos]
  rw [← h, ← Real.exp_add, add_neg_cancel, Real.exp_zero]

/-- **CD (6.10) at the dyadic grid** (node `cd.prop.6.2#eq6.10`, contract `cd.prop.6.2#eq6.10@crit-1`, CD
l. 967–978). For every `ε > 0`, almost surely, eventually in `m`, at every grid point `w` of `bmGrid d R m` (`s = 2^{−m}`,
`t = m log 2`): the deficit is nonnegative, both shell costs are at most `e^{−(ξ−ε)V_t(w)}`, and the chaos mass of
`B(w, s)` is at least `e^{−(γ+ε)V_t(w)}`. Route: the per-point bounds `gbv_cost_bound` and `gbv_mass_bound` at
`v₀ = a₀ log t` with `a₀ = 1/(4γ)` and `q = 9γ/ε`, so that `(qε − γ)a₀ = 2`. Then a union bound over `≤ C 2^{dm}` grid
points, Borel–Cantelli (`Σ 1/m² < ∞`), and CH-GRID's lower barrier `V ≥ a₀ log t`. -/
theorem BallMass.cd_prop_6_2_eq6_10
    [IsProbabilityMeasure P] (hd : 2 ≤ d) {ξ : ℝ} (hξ : 0 < ξ)
    {D : DistRd d → ContMetric d} (hD : IsStrongExpMetric d ξ (Real.sqrt (2 * d)) D)
    (hW : IsWhiteNoise P W) {M : Ω → Measure (Rd d)}
    (hM : ∀ᵐ ω ∂P, CriticalCase.Chaos.IsCritLimit d (Real.sqrt (2 * d))
      (CriticalCase.Chaos.bandPathFun P W ω) (M ω))
    {ε : ℝ} (hε0 : 0 < ε) {R : ℝ} (hR : 0 ≤ R) :
    ∀ᵐ ω ∂P, ∀ᶠ m : ℕ in atTop, ∀ w ∈ bmGrid d R m,
      0 ≤ Deficit.defV P W (m * Real.log 2) w ω ∧
      BallMass.gbvCost (D (ConformalDimension.Chaos.hbar P W ω)) w (sc m) ≤
        ENNReal.ofReal (Real.exp (-(ξ - ε) * Deficit.defV P W (m * Real.log 2) w ω)) ∧
      ENNReal.ofReal (Real.exp (-(Real.sqrt (2 * d) + ε) * Deficit.defV P W (m * Real.log 2) w ω)) ≤
        M ω (ball w (sc m)) := by
  set γ := Real.sqrt (2 * d) with hγ
  have hγ0 : 0 < γ := BallMass.gbv_sqrt_pos
  have hγd : γ ^ 2 = 2 * d := Deficit.sqrt_two_mul_sq d
  set a₀ := 1 / (4 * γ) with ha₀
  have ha₀0 : 0 < a₀ := by positivity
  have ha₀lt : a₀ < 1 / (2 * γ) := by
    rw [ha₀]; exact one_div_lt_one_div_of_lt (by positivity) (by linarith)
  set q := 9 * γ / ε with hqdef
  have hqε : q * ε = 9 * γ := by rw [hqdef]; field_simp
  have hq : γ ≤ q * ε := by rw [hqε]; linarith
  have hexp : (q * ε - γ) * a₀ = 2 := by rw [hqε, ha₀]; field_simp; ring
  set R₁ := Real.sqrt d * R with hR₁
  obtain ⟨K₁, hK₁0, hK₁⟩ := BallMass.gbv_cost_bound hd hξ hD hW hε0 hq R₁
  obtain ⟨K₂, hK₂0, hK₂⟩ := BallMass.gbv_mass_bound hd hW hM hε0 hq
  have hwR : ∀ m, ∀ w ∈ bmGrid d R m, ‖w‖ ≤ R₁ := fun m w hw => by
    have h1 := HigherDimLFPP.Osc.grid_subset_box 0 hR (ConformalDimension.BallMass.bmMesh_pos m) hw
    have h2 := HigherDimLFPP.Osc.norm_sub_le_of_mem_box hR h1
    rwa [sub_zero] at h2
  have hlog2 : (1 : ℝ) / 2 < Real.log 2 := by have := Real.log_two_gt_d9; linarith
  have htm1 : ∀ m : ℕ, 2 ≤ m → 1 ≤ (m : ℝ) * Real.log 2 := fun m hm => by
    have : (2 : ℝ) ≤ m := by exact_mod_cast hm
    nlinarith
  -- the bad events
  set E : ℕ → Rd d → Set Ω := fun m w => if 2 ≤ m then
      {ω | a₀ * Real.log (m * Real.log 2) ≤ Deficit.defV P W (m * Real.log 2) w ω ∧
        (ENNReal.ofReal (Real.exp (-(ξ - ε) * Deficit.defV P W (m * Real.log 2) w ω)) <
            BallMass.gbvCost (D (ConformalDimension.Chaos.hbar P W ω)) w (Real.exp (-(m * Real.log 2))) ∨
          M ω (ball w (Real.exp (-(m * Real.log 2)))) <
            ENNReal.ofReal (Real.exp (-(γ + ε) * Deficit.defV P W (m * Real.log 2) w ω)))}
    else ∅ with hE
  set A := (256 * R * √(d : ℝ) + 1) ^ d with hA
  have hA0 : 0 ≤ A := by positivity
  set b : ℕ → ℝ := fun m => A * (K₁ + K₂) / Real.log 2 ^ 2 * (1 / (m : ℝ) ^ 2) with hb
  have hb0 : ∀ m, 0 ≤ b m := fun m => by positivity
  have hbs : Summable b := (Real.summable_one_div_nat_pow.2 one_lt_two).mul_left _
  have hEb : ∀ m, ∑ w ∈ bmGrid d R m, P (E m w) ≤ ENNReal.ofReal (b m) := by
    intro m
    by_cases hm : 2 ≤ m
    · set tm := (m : ℝ) * Real.log 2 with htm
      have htm1' := htm1 m hm
      have htm0 : 0 < tm := by linarith
      set v₀ := a₀ * Real.log tm with hv₀
      set cm := (K₁ + K₂) * Real.exp (-(d * tm)) * Real.exp (-((q * ε - γ) * v₀)) with hcm
      have hpt : ∀ w ∈ bmGrid d R m, P (E m w) ≤ ENNReal.ofReal cm := by
        intro w hw
        have hsplit : E m w ⊆ {ω | v₀ ≤ Deficit.defV P W tm w ω ∧
            ENNReal.ofReal (Real.exp (-(ξ - ε) * Deficit.defV P W tm w ω)) <
              BallMass.gbvCost (D (ConformalDimension.Chaos.hbar P W ω)) w (Real.exp (-tm))} ∪
            {ω | v₀ ≤ Deficit.defV P W tm w ω ∧ M ω (ball w (Real.exp (-tm))) <
              ENNReal.ofReal (Real.exp (-(γ + ε) * Deficit.defV P W tm w ω))} := by
          intro ω hω
          rw [hE] at hω
          simp only [hm, ↓reduceIte, Set.mem_ofPred_eq] at hω
          rcases hω.2 with h | h
          · exact Or.inl ⟨hω.1, h⟩
          · exact Or.inr ⟨hω.1, h⟩
        calc P (E m w) ≤ _ := measure_mono hsplit
          _ ≤ _ := measure_union_le _ _
          _ ≤ ENNReal.ofReal (K₁ * Real.exp (-(d * tm)) * Real.exp (-((q * ε - γ) * v₀))) +
              ENNReal.ofReal (K₂ * Real.exp (-(d * tm)) * Real.exp (-((q * ε - γ) * v₀))) :=
            add_le_add (hK₁ tm htm0.le w (hwR m w hw) v₀) (hK₂ tm htm0.le w v₀)
          _ = ENNReal.ofReal cm := by
            rw [← ENNReal.ofReal_add (by positivity) (by positivity), hcm]; congr 1; ring
      calc ∑ w ∈ bmGrid d R m, P (E m w) ≤ ∑ w ∈ bmGrid d R m, ENNReal.ofReal cm := Finset.sum_le_sum hpt
        _ = ENNReal.ofReal ((bmGrid d R m).card * cm) := by
          rw [Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
            ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
        _ ≤ ENNReal.ofReal (b m) := by
          refine ENNReal.ofReal_le_ofReal ?_
          have hcard := ConformalDimension.BallMass.card_bmGrid_le (d := d) hR m
          have hcm0 : 0 ≤ cm := by positivity
          have hlogexp : Real.exp (-((q * ε - γ) * v₀)) = 1 / tm ^ 2 := by
            rw [hv₀, show (q * ε - γ) * (a₀ * Real.log tm) = ((2 : ℕ) : ℝ) * Real.log tm by
                rw [← mul_assoc, hexp]; norm_num,
              Real.exp_neg, Real.exp_nat_mul, Real.exp_log htm0, one_div]
          calc ((bmGrid d R m).card : ℝ) * cm ≤ A * ((2 : ℝ) ^ d) ^ m * cm :=
                mul_le_mul_of_nonneg_right hcard hcm0
            _ = A * (K₁ + K₂) * (((2 : ℝ) ^ d) ^ m * Real.exp (-(d * tm))) * (1 / tm ^ 2) := by
                rw [hcm, hlogexp]; ring
            _ = b m := by
                rw [htm, BallMass.gbv_exp_neg_mul_log_two, hb]
                have hl : Real.log 2 ≠ 0 := (Real.log_pos one_lt_two).ne'
                have hm0 : (m : ℝ) ≠ 0 := by positivity
                field_simp
    · have : ∀ w, E m w = ∅ := fun w => by rw [hE]; simp only [hm, ↓reduceIte]
      simp only [this, measure_empty, Finset.sum_const_zero]
      exact bot_le
  have hBC := BallMass.gbv_ae_eventually_forall_notMem (P := P) (fun m => bmGrid d R m) E hb0 hbs hEb
  have hbar := CriticalCase.Chaos.ae_eventually_deficit_ge hW hγ0 hγd
  have htend : Tendsto (fun m : ℕ => (m : ℝ) * Real.log 2) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_mul_const (Real.log_pos one_lt_two)
  filter_upwards [hBC, hbar] with ω hω hb'
  have hev := htend.eventually (hb' (closedBall (0 : Rd d) R₁) (isCompact_closedBall _ _) a₀ ha₀lt)
  filter_upwards [hω, hev, eventually_ge_atTop 2] with m hnot hdef hm2 w hw
  have hwK : w ∈ closedBall (0 : Rd d) R₁ := by rw [mem_closedBall, dist_zero_right]; exact hwR m w hw
  have hdefw : a₀ * Real.log (m * Real.log 2) ≤ Deficit.defV P W (m * Real.log 2) w ω := hdef w hwK
  have hnw := hnot w hw
  rw [hE] at hnw
  simp only [hm2, ↓reduceIte, Set.mem_ofPred_eq, not_and, not_or, not_lt] at hnw
  obtain ⟨hc, hmass⟩ := hnw hdefw
  have hV0 : 0 ≤ Deficit.defV P W (m * Real.log 2) w ω :=
    le_trans (mul_nonneg ha₀0.le (Real.log_nonneg (htm1 m hm2))) hdefw
  rw [ConformalDimension.BallMass.sc_eq_exp]
  exact ⟨hV0, hc, hmass⟩

/-- **CD (6.11)** (node `cd.prop.6.2#eq6.11`, contract `cd.prop.6.2#eq6.11@crit-1`, CD l. 979–982). Fix `0 < ϑ`
with `ϑ√(2d) < ξ`, then choose `ε = (ξ − ϑγ)/(2(1+ϑ))` and `η = (ξ − ϑγ)/2`, so that `ϑ(γ+ε) + η = ξ − ε`
(PARAMETER ORDER). Almost surely, from some level `m₁` on, at every grid point `w` of scale `s = 2^{−m}`, both shell
costs are at most `μ(B(w, s))^ϑ e^{−ηV}` (`GridBoundV` with `C = 1`). For every `U ⊇ B(w, s)` of finite mass,
`μ(B(w, s))^ϑ e^{−ηV} ≤ μ(U)^ϑ e^{−ηV}`. Route: (6.10) (`cd_prop_6_2_eq6_10`), then the deterministic combination
`gbv_combine`. CD silently uses `V ≥ 0`; it comes from the lower barrier, which (6.10) carries. -/
theorem BallMass.cd_prop_6_2_eq6_11 [IsProbabilityMeasure P] (hd : 2 ≤ d) {ξ : ℝ} (hξ : 0 < ξ)
    {D : DistRd d → ContMetric d} (hD : IsStrongExpMetric d ξ (Real.sqrt (2 * d)) D)
    (hW : IsWhiteNoise P W) {M : Ω → Measure (Rd d)}
    (hM : ∀ᵐ ω ∂P, CriticalCase.Chaos.IsCritLimit d (Real.sqrt (2 * d))
      (CriticalCase.Chaos.bandPathFun P W ω) (M ω))
    {ϑ : ℝ} (hϑ : 0 < ϑ) (hϑξ : ϑ * Real.sqrt (2 * d) < ξ) {R : ℝ} (hR : 0 ≤ R) :
    ∃ η : ℝ, 0 < η ∧ ∀ᵐ ω ∂P, ∃ m₁ : ℕ,
      BallMass.GridBoundV (D (ConformalDimension.Chaos.hbar P W ω)) (M ω) (fun t x => Deficit.defV P W t x ω)
        R ϑ η 1 m₁ ∧
      ∀ m : ℕ, m₁ ≤ m → ∀ w ∈ bmGrid d R m, ∀ U : Set (Rd d), ball w (sc m) ⊆ U → M ω U ≠ ⊤ →
        (M ω (ball w (sc m))).toReal ^ ϑ * Real.exp (-η * Deficit.defV P W (m * Real.log 2) w ω) ≤
          (M ω U).toReal ^ ϑ * Real.exp (-η * Deficit.defV P W (m * Real.log 2) w ω) := by
  set γ := Real.sqrt (2 * d) with hγ
  set α := ξ - ϑ * γ with hα
  have hα0 : 0 < α := by rw [hα]; linarith
  set η := α / 2 with hη
  set ε := α / (2 * (1 + ϑ)) with hε
  have hε0 : 0 < ε := by positivity
  have hεϑ : ε * (1 + ϑ) = α / 2 := by rw [hε]; field_simp
  have hpar : ϑ * (γ + ε) + η ≤ ξ - ε := by nlinarith
  have h610 := BallMass.cd_prop_6_2_eq6_10 hd hξ hD hW hM hε0 hR
  refine ⟨η, by positivity, ?_⟩
  filter_upwards [h610, hM] with ω hω hMω
  obtain ⟨m₁, hm₁⟩ := eventually_atTop.1 hω
  refine ⟨m₁, fun m hm w hw => ?_, fun m _ w _ U hU hUt => ?_⟩
  · obtain ⟨hV0, hc, hmass⟩ := hm₁ m hm w hw
    have hloc := hMω.1
    have hfin : M ω (ball w (sc m)) ≠ ⊤ := measure_ball_lt_top.ne
    exact ⟨BallMass.gbv_combine hV0 hϑ hpar (le_trans le_self_add hc) hmass hfin,
      BallMass.gbv_combine hV0 hϑ hpar (le_trans le_add_self hc) hmass hfin⟩
  · exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow ENNReal.toReal_nonneg
      (ENNReal.toReal_mono hUt (measure_mono hU)) hϑ.le) (Real.exp_pos _).le

set_option linter.unusedVariables false in
/-- **GB headline** (`BallMass.ae_gridBoundV`, blueprint `CD-C.md` §4.1; CD (6.9)–(6.11), CD l. 951–1002). Assume
`d ≥ 2`, a strong metric at `(ξ, √(2d))`, `M` the critical chaos of the band field, `0 < ϑ` with `ϑ√(2d) < ξ`, and
`R ≥ 0`. Then there is `η > 0` such that a.s., for some `C ≥ 0` and `m₁`, the grid bound with deficit weights
`GridBoundV (D_{h̄}) M V R ϑ η C m₁` holds (`V = Deficit.defV`). One may take `C = 1` (`cd_prop_6_2_eq6_11`). The
statement is the plan headline (ProbeA) verbatim, at `Ω : Type`. `hMm` is part of the plan statement; the proof does
not use it. -/
theorem BallMass.ae_gridBoundV [IsProbabilityMeasure P] (hd : 2 ≤ d) {ξ : ℝ} (hξ : 0 < ξ)
    {D : DistRd d → ContMetric d} (hD : IsStrongExpMetric d ξ (Real.sqrt (2 * d)) D)
    (hW : IsWhiteNoise P W) {M : Ω → Measure (Rd d)} (hMm : Measurable M)
    (hM : ∀ᵐ ω ∂P, CriticalCase.Chaos.IsCritLimit d (Real.sqrt (2 * d)) (CriticalCase.Chaos.bandPathFun P W ω) (M ω))
    {ϑ : ℝ} (hϑ : 0 < ϑ) (hϑξ : ϑ * Real.sqrt (2 * d) < ξ) {R : ℝ} (hR : 0 ≤ R) :
    ∃ η : ℝ, 0 < η ∧ ∀ᵐ ω ∂P, ∃ C : ℝ, 0 ≤ C ∧ ∃ m₁ : ℕ,
      BallMass.GridBoundV (D (ConformalDimension.Chaos.hbar P W ω)) (M ω) (fun t x => Deficit.defV P W t x ω)
        R ϑ η C m₁ := by
  obtain ⟨η, hη, h⟩ := BallMass.cd_prop_6_2_eq6_11 hd hξ hD hW hM hϑ hϑξ hR
  exact ⟨η, hη, h.mono fun ω ⟨m₁, hGB, _⟩ => ⟨1, zero_le_one, m₁, hGB⟩⟩

end CriticalCase.CD
