import SmallParameterAllDim.G.Unif.Main
import SmallParameterAllDim.G.Unif.Concentration
import SmallParameterAllDim.G.Remainder.BesselSub
import SmallParameterAllDim.G.Remainder.FourKernel
import SmallParameterAllDim.G.Geodesic.Unique
import SmallParameterAllDim.F.Lp.MaxDevRate
import SmallParameterAllDim.F.SegPairing.Kolm
import SmallParameterAllDim.F.Law
import SmallParameterAllDim.F.FaceMedian
import SmallParameterAllDim.F.ParamRate
import HigherDimLQGMetric.Select.GeodSelector

/-!
# G Lemma 4.3: the first-order remainder (packet PG-L43 of `planning/PLAN-G.md`)

G = `source/transverse-geodesics-every-dimension-2026-10-26.pdf`, §4, Lemma 4.3 (p. 13), with the explicit
`q`-dependence of (7.12): for `Z = log ρ(0, e₁) − ξ ⟨h, μ₀⟩` (`μ₀` the uniform measure on `[0, e₁]`),

  `‖Z‖_q ≤ C₀ √q ξ √(m_{q/2}) + C_q ξ √ω`,   `ω = ξ L² + ℓ log(e/ℓ)`, `L = log(e/ξ)`, `ℓ = |1 − ξ Q_ξ|`,

with `C₀` independent of `q` (see `remainder_Lq`). The companion energy bound (4.4) is proved for the frame energy
`W = ∑_j (∫ e_j dν − ∫ e_j dμ₀)²` (`frameEnergy_Lq`), which is what enters the Gaussian `L^q` inequality; on G's good
event `W ≤ ‖ν − μ₀‖²_{H*}` (PG-BS).

Route (every `d ≥ 2`, one proof):
* the Gaussian `L^q` inequality on the frame coordinates (PG-CC's `gaussian_Lp_inequality_of_integrable`), applied to
  `Z ∘ T`; its square function is `ξ² W` by HDC's derivative formula (3.16) `ae_hasDerivAt_logRhoFrame` and the exact
  shift rule `H(h + f) = H(h) + ∫ f dμ₀` (re-proved below at the one pair `(0, e₁)` from PG-SP's a.s. convergence);
* `E Z = 0` from `E log ρ(0, e₁) = 0` (HDC `integral_log_rho`) and F's centred Gaussian law of `H` (PF-LAW);
* on G's good event `{Δ ≤ b}`, `b = C ξ L`: PG-BS (`W ≤ ‖ν − μ₀‖²`) and PG-FK (`‖ν − μ₀‖² ≤ 66 M + (66 + 2/σ) b (1 +
  log A + |log b|)`), with the ball-growth constant `A = 2B` of PG-MJ's majorant (`log B ≤ σ U`);
* off it: the frame's Bessel bound `W ≤ 2 C_b (U + K₀)` and Hölder against `P(Δ > b) ≤ C ξ^q` (PG-L42);
* Minkowski in `L^{q/2}` (so the `M`-term keeps the order `q/2` and the constant 66).

The geodesic `η` need not be measurable: it agrees a.s. with the measurable selection (Lemma 4.1, PG-L41).

## Inputs taken as named hypotheses (PG-L42, not landed)
`F.EuclidGoodEventStmt d` and `F.MaxDevMomentUniformStmt d` (`F/Lp/MaxDevRate.lean`): PLAN-G §3 PG-L42's
`euclid_good_event` and `maxDev_moment_uniform`, verbatim after `(hd : 2 ≤ d)`; discharged by
`G.euclid_good_event hd` and `G.maxDev_moment_uniform hd` once PG-L42 lands. PG-SPX's `segPairing_addFun` is NOT
needed as a hypothesis: the one instance used is proved here (`segPairing_addFun_zero_e₁`).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal

namespace SmallParameterAllDim.G

open HigherDimLQGMetric HigherDimLQGContinuity
open HigherDimLFPP (Rd e₁)
open HigherDimLFPP.Upper (segMeasure)
open GaussianLQG (Coord stdP shiftBy coordDeriv)

variable {d : ℕ}

/-! ## Definitions -/

/-- `ω = ξ L² + ℓ log(e/ℓ)` with `L = log(e/ξ)`, `ℓ = |1 − ξ Q_ξ|` (G (4.1)); the `ℓ`-term is `0` at `ℓ = 0`
(automatically: `Real.log 0 = 0`). -/
def omegaG (d : ℕ) (ξ : ℝ) : ℝ :=
  ξ * Real.log (Real.exp 1 / ξ) ^ 2 +
    |1 - ξ * distExp d ξ| * Real.log (Real.exp 1 / |1 - ξ * distExp d ξ|)

/-- `m_p = ‖M‖_{L^p}` for a family of paths `η` (G p. 11, `m_p = ‖M‖_{L^p}`), `M = STG.maxDev`. -/
def mpNorm (p : ℝ) (η : DistRd d → C(unitInterval, Rd d)) : ℝ :=
  (∫⁻ g, ENNReal.ofReal (STG.maxDev d (η g)) ^ p ∂normLGFLaw d).toReal ^ (1 / p)

/-- The frame coefficients of `ν − μ₀`, `ν` the occupation measure of `η`. -/
def frameGap (F : PairingFrame d) (η : C(unitInterval, Rd d)) (j : ℕ) : ℝ :=
  ∫ x, F.e j x ∂(pathMeasure η) - ∫ x, F.e j x ∂(segMeasure (0 : Rd d) (e₁ d))

/-- The frame energy `W = ∑_j (∫ e_j dν − ∫ e_j dμ₀)²` (in `ℝ≥0∞`). -/
def frameEnergy (F : PairingFrame d) (η : C(unitInterval, Rd d)) : ℝ≥0∞ :=
  ∑' j, ENNReal.ofReal (frameGap F η j ^ 2)

/-! ## The maximal deviation is 1-Lipschitz -/

theorem bddAbove_infDist_seg (η : C(unitInterval, Rd d)) :
    BddAbove (range fun t : unitInterval => Metric.infDist (η t) (segment ℝ (0 : Rd d) (e₁ d))) :=
  (isCompact_range ((Metric.continuous_infDist_pt _).comp η.continuous)).bddAbove

theorem infDist_le_maxDev (η : C(unitInterval, Rd d)) (t : unitInterval) :
    Metric.infDist (η t) (segment ℝ (0 : Rd d) (e₁ d)) ≤ STG.maxDev d η :=
  le_ciSup (bddAbove_infDist_seg η) t

theorem maxDev_le_add (η η' : C(unitInterval, Rd d)) :
    STG.maxDev d η ≤ STG.maxDev d η' + dist η η' := by
  unfold STG.maxDev
  refine ciSup_le fun t => ?_
  calc Metric.infDist (η t) (segment ℝ (0 : Rd d) (e₁ d))
      ≤ Metric.infDist (η' t) (segment ℝ (0 : Rd d) (e₁ d)) + dist (η t) (η' t) :=
        Metric.infDist_le_infDist_add_dist
    _ ≤ (⨆ s : unitInterval, Metric.infDist (η' s) (segment ℝ (0 : Rd d) (e₁ d))) + dist η η' :=
        add_le_add (le_ciSup (bddAbove_infDist_seg η') t) (ContinuousMap.dist_apply_le_dist t)

theorem continuous_maxDev : Continuous (STG.maxDev d) :=
  (LipschitzWith.of_le_add (maxDev_le_add (d := d))).continuous

/-! ## The segment measure `μ₀` -/

theorem integrable_segMeasure_of_continuous {f : Rd d → ℝ} (hf : Continuous f) (x y : Rd d) :
    Integrable f (segMeasure x y) := by
  rw [F.SegPair.segMeasure_eq_map_I]
  exact (integrable_map_measure hf.aestronglyMeasurable
    (F.SegPair.continuous_segPt x y).measurable.aemeasurable).2
    (F.SegPair.integrable_I_of_continuous (hf.comp (F.SegPair.continuous_segPt x y)))

theorem segMeasure_closedBall_compl (hd : 1 ≤ d) :
    segMeasure (0 : Rd d) (e₁ d) (Metric.closedBall 0 1)ᶜ = 0 := by
  rw [F.SegPair.segMeasure_eq_map_I, Measure.map_apply
    (F.SegPair.continuous_segPt _ _).measurable Metric.isClosed_closedBall.isOpen_compl.measurableSet]
  convert measure_empty (μ := (volume : Measure unitInterval))
  ext t
  simp only [mem_preimage, mem_compl_iff, Metric.mem_closedBall, dist_zero_right, mem_empty_iff_false,
    iff_false, not_not, zero_add, sub_zero]
  rw [norm_smul, HigherDimLFPP.norm_e₁ (by omega), mul_one, Real.norm_eq_abs, abs_of_nonneg t.2.1]
  exact t.2.2

theorem segMeasure_closedBall_le (hd : 1 ≤ d) {σ : ℝ} (hσ1 : σ < 1) (z : Rd d) {r : ℝ}
    (hr : 0 < r) (hr1 : r ≤ 1) :
    (segMeasure (0 : Rd d) (e₁ d) (Metric.closedBall z r)).toReal ≤ 2 * r ^ σ := by
  have hne : (0 : Rd d) ≠ e₁ d := by
    intro h
    have := HigherDimLFPP.norm_e₁ (d := d) (by omega)
    rw [← h, norm_zero] at this
    exact zero_ne_one this
  have h := HigherDimLFPP.Upper.segMeasure_growthBound hne z r hr
  rw [sub_zero, HigherDimLFPP.norm_e₁ (by omega), div_one] at h
  have hrs : r ≤ r ^ σ := by
    conv_lhs => rw [← Real.rpow_one r]
    exact Real.rpow_le_rpow_of_exponent_ge hr hr1 hσ1.le
  calc (segMeasure (0 : Rd d) (e₁ d) (Metric.closedBall z r)).toReal
      = (segMeasure (0 : Rd d) (e₁ d)).real (Metric.closedBall z r) := rfl
    _ ≤ 2 * min 1 r := h
    _ ≤ 2 * r ^ σ := by gcongr; exact (min_le_right _ _).trans hrs

/-! ## Adding a continuous function to the field (at the pair `(0, e₁)`) -/

theorem tendsto_integral_ofCont_bumpTest_seg (f : C(Rd d, ℝ)) (x y : Rd d) :
    Tendsto (fun n : ℕ => ∫ w, ofCont f (bumpTest n w) ∂(segMeasure x y)) atTop
      (𝓝 (∫ w, f w ∂(segMeasure x y))) := by
  simp_rw [F.SegPair.integral_segMeasure_eq_I (continuous_apply_bumpTest (ofCont f) _),
    F.SegPair.integral_segMeasure_eq_I f.continuous]
  obtain ⟨M, hM⟩ := (isCompact_closedBall x (‖y - x‖ + 1)).exists_bound_of_continuousOn
    f.continuous.continuousOn
  have hM' : ∀ t : unitInterval, ∀ w ∈ Metric.closedBall (x + (t : ℝ) • (y - x)) 1, |f w| ≤ M := by
    intro t w hw
    have := hM w ?_
    · simpa [Real.norm_eq_abs] using this
    rw [Metric.mem_closedBall] at hw ⊢
    have h2 : dist (x + (t : ℝ) • (y - x)) x ≤ ‖y - x‖ := by
      rw [dist_eq_norm, add_sub_cancel_left]
      exact F.SegPair.norm_smul_I_le t (y - x)
    linarith [dist_triangle w (x + (t : ℝ) • (y - x)) x]
  refine tendsto_integral_of_dominated_convergence (fun _ => M)
    (fun n => ((continuous_apply_bumpTest (ofCont f) n).comp
      (F.SegPair.continuous_segPt x y)).aestronglyMeasurable)
    (integrable_const M) (fun n => Eventually.of_forall fun t => ?_) ?_
  · rw [Real.norm_eq_abs]
    exact abs_ofCont_bumpTest_le f n (hM' t)
  · exact Eventually.of_forall fun t => tendsto_ofCont_bumpTest f _

/-- **`H(h + f) = H(h) + ∫ f dμ_[x,y]` wherever the defining limit of `h` exists** (deterministic). -/
theorem segPairing_addFun_of_tendsto' {h : DistRd d} {x y : Rd d}
    (ha : Tendsto (fun n : ℕ => ∫ w, h (bumpTest n w) ∂(segMeasure x y)) atTop
      (𝓝 (segPairing h x y))) (f : C(Rd d, ℝ)) :
    segPairing (addFun h f) x y = segPairing h x y + ∫ w, f w ∂(segMeasure x y) := by
  have hT : Tendsto (fun n : ℕ => ∫ w, addFun h f (bumpTest n w) ∂(segMeasure x y)) atTop
      (𝓝 (segPairing h x y + ∫ w, f w ∂(segMeasure x y))) := by
    have e : (fun n : ℕ => ∫ w, addFun h f (bumpTest n w) ∂(segMeasure x y)) =
        fun n => (∫ w, h (bumpTest n w) ∂(segMeasure x y)) +
          ∫ w, ofCont f (bumpTest n w) ∂(segMeasure x y) := by
      funext n
      rw [← integral_add (integrable_segMeasure_of_continuous (continuous_apply_bumpTest h n) x y)
        (integrable_segMeasure_of_continuous (continuous_apply_bumpTest (ofCont f) n) x y)]
      rfl
    rw [e]
    exact ha.add (tendsto_integral_ofCont_bumpTest_seg f x y)
  exact hT.limUnder_eq

/-! ## The frame energy: two deterministic bounds -/

/-- The frame property delivered by PG-BS (`exists_pairingFrame_bessel_sub`). -/
def BesselSubProp (F : PairingFrame d) : Prop :=
  ∀ (ν μ : Measure (Rd d)) [IsProbabilityMeasure ν] [IsProbabilityMeasure μ] {S B σ : ℝ}, 0 < σ → 0 ≤ B →
    ν (Metric.closedBall 0 S)ᶜ = 0 → μ (Metric.closedBall 0 S)ᶜ = 0 →
    (∀ z r, 0 < r → r ≤ 1 / 2 → (ν (Metric.closedBall z r)).toReal ≤ B * r ^ σ) →
    (∀ z r, 0 < r → r ≤ 1 / 2 → (μ (Metric.closedBall z r)).toReal ≤ B * r ^ σ) → ∀ n : ℕ,
    ∑ j ∈ Finset.range n, (∫ x, F.e j x ∂ν - ∫ x, F.e j x ∂μ) ^ 2 ≤ HigherDimLFPP.logCov ν μ ν μ

theorem tsum_ofReal_sq_le {a : ℕ → ℝ} {c : ℝ} (h : ∀ n, ∑ j ∈ Finset.range n, a j ^ 2 ≤ c) :
    ∑' j, ENNReal.ofReal (a j ^ 2) ≤ ENNReal.ofReal c := by
  refine ENNReal.tsum_le_of_sum_range_le fun n => ?_
  rw [← ENNReal.ofReal_sum_of_nonneg fun j _ => sq_nonneg (a j)]
  exact ENNReal.ofReal_le_ofReal (h n)

/-- **On the good event**: `W ≤ ‖ν − μ₀‖²_{H*}` (PG-BS), for a path confined to `B̄_S` with ball growth `B r^σ`. -/
theorem frameEnergy_le_logCov (hd : 2 ≤ d) {F : PairingFrame d} (hF : BesselSubProp F)
    {η : C(unitInterval, Rd d)} {S B σ : ℝ} (hS : 1 ≤ S) (hB : 1 ≤ B) (hσ : 0 < σ) (hσ1 : σ < 1)
    (hrange : range η ⊆ Metric.closedBall (0 : Rd d) S)
    (hball : ∀ z : Rd d, ∀ r : ℝ, 0 < r → r ≤ 1 / 2 → (pathMeasure η (Metric.closedBall z r)).toReal ≤ B * r ^ σ) :
    frameEnergy F η ≤ ENNReal.ofReal (HigherDimLFPP.logCov (pathMeasure η) (segMeasure (0 : Rd d) (e₁ d))
      (pathMeasure η) (segMeasure (0 : Rd d) (e₁ d))) := by
  have hd1 : 1 ≤ d := by omega
  refine tsum_ofReal_sq_le fun n => ?_
  refine hF (pathMeasure η) (segMeasure (0 : Rd d) (e₁ d)) (S := S) (B := max B 2) hσ
    (by positivity) (pathMeasure_compl_eq_zero η hrange) ?_ ?_ ?_ n
  · exact measure_mono_null (compl_subset_compl.2 (Metric.closedBall_subset_closedBall hS))
      (segMeasure_closedBall_compl hd1)
  · intro z r hr hr2
    exact (hball z r hr hr2).trans (by gcongr; exact le_max_left _ _)
  · intro z r hr hr2
    exact (segMeasure_closedBall_le hd1 hσ1 z hr (by linarith)).trans
      (by gcongr; exact le_max_right _ _)

/-- The Bessel constant of `μ₀`: `K₀ = 1 + (log 2 + 1)/σ + log 3`. -/
def besselSeg (σ : ℝ) : ℝ := 1 + (Real.log 2 + 1) / σ + Real.log (2 + 1)

theorem besselSeg_nonneg {σ : ℝ} (hσ : 0 < σ) : 0 ≤ besselSeg σ := by
  unfold besselSeg
  have h2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have h3 : 0 ≤ Real.log (2 + 1) := Real.log_nonneg (by norm_num)
  positivity

/-- **Everywhere**: `W ≤ 2 C_b (1 + (log B + 1)/σ + log(2 + S)) + 2 C_b K₀` (the frame's Bessel bound for `ν` and
`μ₀`, and `(a − b)² ≤ 2a² + 2b²`). -/
theorem frameEnergy_le_bessel (hd : 2 ≤ d) (F : PairingFrame d)
    {η : C(unitInterval, Rd d)} {S B σ : ℝ} (hS : 1 ≤ S) (hB : 1 ≤ B) (hσ : 0 < σ) (hσ1 : σ < 1)
    (hrange : range η ⊆ Metric.closedBall (0 : Rd d) S)
    (hball : ∀ z : Rd d, ∀ r : ℝ, 0 < r → r ≤ 1 / 2 → (pathMeasure η (Metric.closedBall z r)).toReal ≤ B * r ^ σ) :
    frameEnergy F η ≤ ENNReal.ofReal (2 * F.Cb * (1 + (Real.log B + 1) / σ + Real.log (2 + S)) +
      2 * F.Cb * besselSeg σ) := by
  have hd1 : 1 ≤ d := by omega
  refine tsum_ofReal_sq_le fun n => ?_
  have h1 := F.bessel (pathMeasure η) inferInstance S B σ hS hB hσ hσ1
    (pathMeasure_compl_eq_zero η hrange) hball n
  have h2 := F.bessel (segMeasure (0 : Rd d) (e₁ d)) inferInstance 1 2 σ le_rfl one_le_two hσ hσ1
    (segMeasure_closedBall_compl hd1)
    (fun z r hr hr2 => segMeasure_closedBall_le hd1 hσ1 z hr (by linarith)) n
  have h3 : ∑ j ∈ Finset.range n, frameGap F η j ^ 2 ≤
      2 * ∑ j ∈ Finset.range n, (∫ x, F.e j x ∂(pathMeasure η)) ^ 2 +
        2 * ∑ j ∈ Finset.range n, (∫ x, F.e j x ∂(segMeasure (0 : Rd d) (e₁ d))) ^ 2 := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun j _ => ?_
    unfold frameGap
    nlinarith [sq_nonneg (∫ x, F.e j x ∂(pathMeasure η) + ∫ x, F.e j x ∂(segMeasure (0 : Rd d) (e₁ d)))]
  unfold besselSeg
  nlinarith

/-- **The deterministic energy bound (4.8) on the good event**, with the majorant's ball-growth constant: if
`sup_{B̄₃²} |ρ − |·−·|| ≤ b ≤ 1/100` and `η` is a constant-speed `ρ`-geodesic `0 → e₁` confined to `B̄_S` with
`ν(B̄_r(z)) ≤ B r^σ` (`r ≤ 1/2`) and `U = 1 + (log B + 1)/σ + log(2 + S)`, then
`W ≤ 66 M + (66 + 2/σ) b (1 + U + |log b|)`. -/
theorem frameEnergy_le_good (hd : 2 ≤ d) {F : PairingFrame d} (hF : BesselSubProp F)
    (ρ : ContMetric d) {η : C(unitInterval, Rd d)} (hη : IsConstSpeedGeod ρ 0 (e₁ d) η)
    {b S B σ U : ℝ} (hb0 : 0 ≤ b) (hb1 : b ≤ 1 / 100)
    (hsup : supDistLU d 3 ρ.1 (euclidDistC d) ≤ ENNReal.ofReal b)
    (hS : 1 ≤ S) (hB : 1 ≤ B) (hσ : 0 < σ) (hσ1 : σ < 1) (hU : U = 1 + (Real.log B + 1) / σ + Real.log (2 + S))
    (hrange : range η ⊆ Metric.closedBall (0 : Rd d) S)
    (hball : ∀ z : Rd d, ∀ r : ℝ, 0 < r → r ≤ 1 / 2 → (pathMeasure η (Metric.closedBall z r)).toReal ≤ B * r ^ σ) :
    frameEnergy F η ≤ ENNReal.ofReal (66 * STG.maxDev d η + (66 + 2 / σ) * b * (1 + U + |Real.log b|)) := by
  refine (frameEnergy_le_logCov hd hF hS hB hσ hσ1 hrange hball).trans (ENNReal.ofReal_le_ofReal ?_)
  obtain ⟨h0, h1, hgeo⟩ := hη
  have herr : ∀ z w : Rd d, ‖z‖ ≤ 3 → ‖w‖ ≤ 3 → |ρ.1 (z, w) - ‖z - w‖| ≤ b := fun z w hz hw => by
    have hmem : (z, w) ∈ Metric.closedBall (0 : Rd d) 3 ×ˢ Metric.closedBall (0 : Rd d) 3 :=
      ⟨mem_closedBall_zero_iff.2 hz, mem_closedBall_zero_iff.2 hw⟩
    have hle : edist (ρ.1 (z, w)) (euclidDistC d (z, w)) ≤ ENNReal.ofReal b :=
      le_trans (le_iSup₂ (f := fun p _ => edist (ρ.1 p) (euclidDistC d p)) (z, w) hmem) hsup
    rw [edist_le_ofReal hb0, Real.dist_eq] at hle
    simpa [euclidDistC, dist_eq_norm] using hle
  have hgeo' : ∀ s t : unitInterval, ρ.1 (η s, η t) = |(t : ℝ) - s| * ρ.1 (0, e₁ d) := fun s t => by
    rw [hgeo s t, abs_sub_comm]
  have hA : 0 < 2 * B := by linarith
  have hball' : ∀ u : Rd d, ∀ r : ℝ, 0 < r → r ≤ 1 →
      (pathMeasure η (Metric.ball u r)).toReal ≤ 2 * B * r ^ σ := by
    intro u r hr hr1
    have hmono : (pathMeasure η (Metric.ball u r)).toReal ≤ (pathMeasure η (Metric.closedBall u r)).toReal :=
      ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono Metric.ball_subset_closedBall)
    have hrs : r ≤ r ^ σ := by
      conv_lhs => rw [← Real.rpow_one r]
      exact Real.rpow_le_rpow_of_exponent_ge hr hr1 hσ1.le
    rcases le_or_gt r (1 / 2) with hr2 | hr2
    · refine hmono.trans ((hball u r hr hr2).trans ?_)
      have : 0 ≤ B * r ^ σ := by positivity
      nlinarith
    · have h1' : (pathMeasure η (Metric.ball u r)).toReal ≤ 1 := by
        have := prob_le_one (μ := pathMeasure η) (s := Metric.ball u r)
        exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using this)
      refine h1'.trans ?_
      nlinarith
  have hL := lemma31_rd_of_pos (by omega : 0 < d) ρ.1 η b (STG.maxDev d η) (2 * B) σ hb0 hb1 hσ hσ1.le hA
    herr h0 h1 hgeo' (infDist_le_maxDev η) hball'
  refine hL.trans ?_
  -- `log (max 1 (2B)) ≤ U`
  have hlogB : Real.log B + 1 ≤ U := by
    have hS2 : 0 ≤ Real.log (2 + S) := Real.log_nonneg (by linarith)
    have hlB : 0 ≤ Real.log B + 1 := by linarith [Real.log_nonneg hB]
    have : Real.log B + 1 ≤ (Real.log B + 1) / σ := le_div_self hlB hσ hσ1.le
    linarith
  have hmax : Real.log (max 1 (2 * B)) ≤ U := by
    rw [max_eq_right (by linarith), Real.log_mul (by norm_num) (by linarith)]
    have : Real.log 2 < 1 := by
      have := Real.log_two_lt_d9; linarith
    linarith
  have hc : 0 ≤ (66 + 2 / σ) * b := by positivity
  nlinarith

/-! ## The remainder on the frame coordinates -/

/-- `Z ∘ T` on the frame coordinates: `log ρ_{T ω}(0, e₁) − ξ H(T ω)`. -/
def zFrame (F : PairingFrame d) (D : DistRd d → ContMetric d) (ξ : ℝ) (ω : Coord) : ℝ :=
  logRhoFrame F D ω - ξ * segPairing (F.T ω) 0 (e₁ d)

theorem measurable_zFrame (F : PairingFrame d) {D : DistRd d → ContMetric d} (hD : Measurable D) (ξ : ℝ) :
    Measurable (zFrame F D ξ) :=
  (measurable_logRhoFrame F hD).sub
    (measurable_const.mul ((FaceMedian.measurable_segPairing 0 (e₁ d)).comp F.measurable_T))

theorem integral_frameFunRd_seg (F : PairingFrame d) (v v' : ℕ →₀ ℝ) :
    |(∫ x, frameFunRd F.e v x ∂(segMeasure (0 : Rd d) (e₁ d))) -
        ∫ x, frameFunRd F.e v' x ∂(segMeasure (0 : Rd d) (e₁ d))| ≤
      ∑ j ∈ v.support ∪ v'.support, frameBound F j * |v j - v' j| := by
  rw [← integral_sub (integrable_segMeasure_of_continuous (frameFunRd F.e v).continuous _ _)
    (integrable_segMeasure_of_continuous (frameFunRd F.e v').continuous _ _)]
  have h := norm_integral_le_of_norm_le_const (μ := segMeasure (0 : Rd d) (e₁ d))
    (f := fun x => frameFunRd F.e v x - frameFunRd F.e v' x)
    (C := ∑ j ∈ v.support ∪ v'.support, frameBound F j * |v j - v' j|)
    (Eventually.of_forall fun x => by
      rw [Real.norm_eq_abs]; exact abs_frameFunRd_sub_le F v v' x)
  rw [Real.norm_eq_abs, probReal_univ, mul_one] at h
  exact h

/-- **Hypothesis (H) and the square function of `Z ∘ T`.** There is a measurable full-measure set of frame
coordinates on which `Z ∘ T` is shift-Lipschitz with constants `2 ξ ‖e_j‖_∞`; and almost surely, for every
constant-speed `ρ_{T ω}`-geodesic `η` from `0` to `e₁`, `∑_j (∂_j (Z ∘ T))² = ξ² W(η)` (G (3.16) and the shift rule
for `H`). -/
theorem zFrame_good (hd : 2 ≤ d) (F : PairingFrame d) {ξ : ℝ} (hξ : 0 ≤ ξ) {D : DistRd d → ContMetric d}
    (hD : IsStrongExpMetric d ξ (distExp d ξ) D) :
    ∃ 𝒢 : Set Coord, MeasurableSet 𝒢 ∧ stdP 𝒢ᶜ = 0 ∧
      (∀ ω ∈ 𝒢, ∀ v v' : ℕ →₀ ℝ,
        |zFrame F D ξ (shiftBy ω v) - zFrame F D ξ (shiftBy ω v')| ≤
          ∑ j ∈ v.support ∪ v'.support, 2 * ξ * frameBound F j * |v j - v' j|) ∧
      ∀ᵐ ω ∂stdP, ∀ η : C(unitInterval, Rd d), IsConstSpeedGeod (rho D (F.T ω)) 0 (e₁ d) η →
        ∑' j, ENNReal.ofReal (coordDeriv (zFrame F D ξ) j ω ^ 2) = ENNReal.ofReal (ξ ^ 2) * frameEnergy F η := by
  have hd1 : 1 ≤ d := by omega
  have hne : (0 : Rd d) ≠ e₁ d := by
    intro h
    have := HigherDimLFPP.norm_e₁ (d := d) hd1
    rw [← h, norm_zero] at this
    exact zero_ne_one this
  obtain ⟨𝒢₁, h𝒢₁m, h𝒢₁c, h𝒢₁good, -, hH₁⟩ := exists_good_shiftLipschitz hd1 F hξ hD
  have hconv := SmallParameterAllDim.F.SegPair.ae_tendsto_segPairing (P := stdP) hd F.normalized.1 hne
  set N := toMeasurable stdP {ω | ¬ Tendsto (fun n : ℕ => ∫ z, F.T ω (bumpTest n z)
    ∂(segMeasure (0 : Rd d) (e₁ d))) atTop (𝓝 (segPairing (F.T ω) 0 (e₁ d)))} with hN
  have hN0 : stdP N = 0 := by rw [hN, measure_toMeasurable]; exact ae_iff.1 hconv
  have hNc : ∀ ω ∉ N, Tendsto (fun n : ℕ => ∫ z, F.T ω (bumpTest n z)
      ∂(segMeasure (0 : Rd d) (e₁ d))) atTop (𝓝 (segPairing (F.T ω) 0 (e₁ d))) := fun ω hω => by
    by_contra h
    exact hω (subset_toMeasurable _ _ h)
  -- the shift rule for `H` on `𝒢₁ ∩ Nᶜ`
  have hshift : ∀ ω ∈ 𝒢₁ ∩ Nᶜ, ∀ v : ℕ →₀ ℝ, segPairing (F.T (shiftBy ω v)) 0 (e₁ d) =
      segPairing (F.T ω) 0 (e₁ d) + ∫ x, frameFunRd F.e v x ∂(segMeasure (0 : Rd d) (e₁ d)) := by
    intro ω hω v
    rw [F.shift ω (h𝒢₁good hω.1) v]
    exact segPairing_addFun_of_tendsto' (hNc ω hω.2) _
  refine ⟨𝒢₁ ∩ Nᶜ, h𝒢₁m.inter (measurableSet_toMeasurable _ _).compl, ?_, ?_, ?_⟩
  · rw [compl_inter, compl_compl]
    exact measure_union_null h𝒢₁c hN0
  · intro ω hω v v'
    have h1 := hH₁ ω hω.1 v v'
    have h2 := integral_frameFunRd_seg F v v'
    unfold zFrame
    rw [hshift ω hω v, hshift ω hω v']
    have e : ∑ j ∈ v.support ∪ v'.support, 2 * ξ * frameBound F j * |v j - v' j| =
        (∑ j ∈ v.support ∪ v'.support, ξ * frameBound F j * |v j - v' j|) +
          ξ * ∑ j ∈ v.support ∪ v'.support, frameBound F j * |v j - v' j| := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ => by ring
    rw [e]
    set a := logRhoFrame F D (shiftBy ω v)
    set a' := logRhoFrame F D (shiftBy ω v')
    set c := segPairing (F.T ω) 0 (e₁ d)
    set I := ∫ x, frameFunRd F.e v x ∂(segMeasure (0 : Rd d) (e₁ d))
    set I' := ∫ x, frameFunRd F.e v' x ∂(segMeasure (0 : Rd d) (e₁ d))
    have e2 : a - ξ * (c + I) - (a' - ξ * (c + I')) = (a - a') - ξ * (I - I') := by ring
    rw [e2]
    calc |(a - a') - ξ * (I - I')| ≤ |a - a'| + |ξ * (I - I')| := abs_sub _ _
      _ = |a - a'| + ξ * |I - I'| := by rw [abs_mul, abs_of_nonneg hξ]
      _ ≤ _ := add_le_add h1 (mul_le_mul_of_nonneg_left h2 hξ)
  · have hN' : ∀ᵐ ω ∂stdP, ω ∈ 𝒢₁ ∩ Nᶜ := by
      rw [ae_iff]
      have : {ω | ¬ ω ∈ 𝒢₁ ∩ Nᶜ} = (𝒢₁ ∩ Nᶜ)ᶜ := rfl
      rw [this, compl_inter, compl_compl]
      exact measure_union_null h𝒢₁c hN0
    filter_upwards [hN', ae_hasDerivAt_logRhoFrame hd1 F hξ hD] with ω hω hder η hη
    have hcd : ∀ j, coordDeriv (zFrame F D ξ) j ω = ξ * frameGap F η j := by
      intro j
      have hfun : (fun t => zFrame F D ξ (shiftBy ω (Finsupp.single j t))) =
          fun t => logRhoFrame F D (shiftBy ω (Finsupp.single j t)) -
            ξ * (segPairing (F.T ω) 0 (e₁ d) + t * ∫ x, F.e j x ∂(segMeasure (0 : Rd d) (e₁ d))) := by
        funext t
        unfold zFrame
        rw [hshift ω hω (Finsupp.single j t)]
        congr 3
        simp_rw [n4_frameFunRd_single]
        exact integral_const_mul t _
      have hd' : HasDerivAt (fun t => zFrame F D ξ (shiftBy ω (Finsupp.single j t)))
          (ξ * ∫ x, F.e j x ∂(pathMeasure η) - ξ * (0 + 1 * ∫ x, F.e j x ∂(segMeasure (0 : Rd d) (e₁ d)))) 0 := by
        rw [hfun]
        exact ((hder j).2 η hη).sub (((hasDerivAt_const (0 : ℝ) _).add
          ((hasDerivAt_id (0 : ℝ)).mul_const _)).const_mul ξ)
      show deriv (fun t => zFrame F D ξ (shiftBy ω (Finsupp.single j t))) 0 = _
      rw [hd'.deriv, frameGap]
      ring
    unfold frameEnergy
    rw [← ENNReal.tsum_mul_left]
    refine tsum_congr fun j => ?_
    rw [hcd j, ← ENNReal.ofReal_mul (sq_nonneg ξ)]
    ring_nf


/-! ## `L^p` tools -/

/-- From `E e^U ≤ M` (`U ≥ 0`): `‖U‖_r ≤ (r^r M)^{1/r}` for `r ≥ 1`. -/
theorem eLpNorm_le_of_expMoment {α : Type*} [MeasurableSpace α] {μ : Measure α} {U : α → ℝ}
    (hU : ∀ g, 0 ≤ U g) {M : ℝ} (hM0 : 0 ≤ M)
    (hM : ∫⁻ g, ENNReal.ofReal (Real.exp (U g)) ∂μ ≤ ENNReal.ofReal M)
    {r : ℝ} (hr : 1 ≤ r) :
    eLpNorm U (ENNReal.ofReal r) μ ≤ ENNReal.ofReal ((r ^ r * M) ^ (1 / r)) := by
  have hr0 : 0 < r := by linarith
  have hM' : ∫⁻ g, ENNReal.ofReal (Real.exp (1 * U g)) ∂μ ≤ ENNReal.ofReal M := by
    simpa only [one_mul] using hM
  have h := n4_lintegral_rpow_le hU one_pos hM' hr0
  rw [div_one] at h
  have hne : ENNReal.ofReal r ≠ 0 := (ENNReal.ofReal_pos.2 hr0).ne'
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hne ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hr0.le]
  have hpt : ∀ g, ‖U g‖ₑ ^ r = ENNReal.ofReal (U g ^ r) := fun g => by
    rw [Real.enorm_eq_ofReal_abs, abs_of_nonneg (hU g), ENNReal.ofReal_rpow_of_nonneg (hU g) hr0.le]
  simp_rw [hpt]
  have hM0' : 0 ≤ r ^ r * M := by positivity
  rw [← ENNReal.ofReal_rpow_of_nonneg hM0' (by positivity)]
  exact ENNReal.rpow_le_rpow h (by positivity)


/-- Hölder against an indicator: `‖1_s f‖_p ≤ ‖f‖_q μ(s)^{1/p − 1/q}` for `p ≤ q`. -/
theorem eLpNorm_indicator_le_mul {α : Type*} [MeasurableSpace α] {μ : Measure α} {f : α → ℝ}
    (hf : AEStronglyMeasurable f μ) {s : Set α} (hs : MeasurableSet s) {p q : ℝ≥0∞} (hpq : p ≤ q) :
    eLpNorm (s.indicator f) p μ ≤ eLpNorm f q μ * μ s ^ (1 / p.toReal - 1 / q.toReal) := by
  rw [eLpNorm_indicator_eq_eLpNorm_restrict hs]
  refine (eLpNorm_le_eLpNorm_mul_rpow_measure_univ hpq hf.restrict).trans ?_
  rw [Measure.restrict_apply_univ]
  exact mul_le_mul_left (eLpNorm_mono_measure f Measure.restrict_le_self) _


/-- `‖w‖_p ≤ a` (`a ≥ 0`, `0 < p`) gives `∫ ‖w‖^p ≤ a^p`. -/
theorem lintegral_enorm_rpow_le_of_eLpNorm_le {α : Type*} [MeasurableSpace α] {μ : Measure α} {w : α → ℝ}
    {p : ℝ} (hp : 0 < p) {a : ℝ} (ha : 0 ≤ a) (h : eLpNorm w (ENNReal.ofReal p) μ ≤ ENNReal.ofReal a) :
    ∫⁻ x, ‖w x‖ₑ ^ p ∂μ ≤ ENNReal.ofReal (a ^ p) := by
  have hne : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.2 hp).ne'
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hne ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hp.le] at h
  have h2 := ENNReal.rpow_le_rpow h hp.le
  rwa [← ENNReal.rpow_mul, one_div, inv_mul_cancel₀ hp.ne', ENNReal.rpow_one,
    ENNReal.ofReal_rpow_of_nonneg ha hp.le] at h2

/-! ## The measurable version of the geodesic -/

/-- **An a.s. geodesic agrees a.s. with a measurable one** (Lemma 4.1, PG-L41 `ae_existsUnique_constSpeedGeod`, and
HDM's measurable geodesic selector). -/
theorem exists_measurable_ae_eq_geod (hd : 2 ≤ d) {ξ : ℝ} (hξ : ξ ∈ subcritSet d)
    {D : DistRd d → ContMetric d} (hD : IsStrongExpMetric d ξ (distExp d ξ) D)
    {η : DistRd d → C(unitInterval, Rd d)}
    (hη : ∀ᵐ g ∂(normLGFLaw d), IsConstSpeedGeod (D g) 0 (e₁ d) (η g)) :
    ∃ η' : DistRd d → C(unitInterval, Rd d), Measurable η' ∧ (∀ᵐ g ∂(normLGFLaw d), η g = η' g) ∧
      ∀ᵐ g ∂(normLGFLaw d), IsConstSpeedGeod (D g) 0 (e₁ d) (η' g) := by
  have hspec := normLGFLaw_spec_holds d hd
  have := hspec.1
  have huniq := ae_existsUnique_constSpeedGeod hd hξ hD (normLGFLaw d) hspec.2.1
  obtain ⟨sel, hselm, hsel⟩ := exists_measurable_geodSelector (d := d) 0 (e₁ d)
  have hgeo' : ∀ᵐ g ∂(normLGFLaw d), IsConstSpeedGeod (D g) 0 (e₁ d) (sel (D g).1) := by
    filter_upwards [huniq] with g hg
    exact (hsel (D g) hg.exists).1
  refine ⟨fun g => sel (D g).1, hselm.comp (measurable_subtype_coe.comp hD.measurable), ?_, hgeo'⟩
  filter_upwards [huniq, hη, hgeo'] with g hu h1 h2
  exact hu.unique h1 h2

/-! ## The Gaussian `L^q` step -/

/-- **From a frame-energy bound to the `L^q` bound of `Z`** (G (2.6) + (3.16)): if `η'` is an a.s. geodesic (of
`ρ`) with `W(η') ≤ w` a.s., `w ≥ 0` measurable and `‖w‖_{q/2} ≤ Y`, then `‖Z‖_q ≤ 2π √q ξ √Y`. -/
theorem eLpNorm_remainder_le (hd : 2 ≤ d) {F : PairingFrame d} {ξ : ℝ} (hξ : 0 < ξ)
    {D : DistRd d → ContMetric d} (hD : IsStrongExpMetric d ξ (distExp d ξ) D)
    (hint : Integrable (fun g => Real.log ((D g).1 (0, e₁ d))) (normLGFLaw d)) {q : ℝ} (hq : 2 ≤ q)
    {w : DistRd d → ℝ} (hwm : Measurable w) (hw0 : ∀ g, 0 ≤ w g) (η' : DistRd d → C(unitInterval, Rd d))
    (hη' : ∀ᵐ g ∂(normLGFLaw d), IsConstSpeedGeod (rho D g) 0 (e₁ d) (η' g) ∧
      frameEnergy F (η' g) ≤ ENNReal.ofReal (w g))
    {Y : ℝ} (hY0 : 0 ≤ Y) (hY : eLpNorm w (ENNReal.ofReal (q / 2)) (normLGFLaw d) ≤ ENNReal.ofReal Y) :
    eLpNorm (fun g => Real.log ((rho D g).1 (0, e₁ d)) - ξ * segPairing g 0 (e₁ d)) (ENNReal.ofReal q)
        (normLGFLaw d) ≤ ENNReal.ofReal (2 * Real.pi * Real.sqrt q * (ξ * Real.sqrt Y)) := by
  have hq1 : 1 ≤ q := by linarith
  have hq0 : 0 < q := by linarith
  have hp0 : 0 < q / 2 := by linarith
  have : IsProbabilityMeasure (normLGFLaw d) := (normLGFLaw_spec_holds d hd).1
  have hT := measurePreserving_frameT hd F
  obtain ⟨𝒢, h𝒢m, h𝒢c, hH, hsqf⟩ := zFrame_good hd F hξ.le hD
  -- integrability and mean zero
  have hFm : Measurable fun g => Real.log ((rho D g).1 (0, e₁ d)) :=
    measurable_log_rho_apply hD.measurable _
  have hSm : Measurable fun g : DistRd d => segPairing g 0 (e₁ d) := FaceMedian.measurable_segPairing 0 (e₁ d)
  have hGL := SmallParameterAllDim.FLaw.hasGaussianLaw_segPairing hd (P := stdP) F.normalized
  have hLi : Integrable (logRhoFrame F D) stdP :=
    (hT.integrable_comp hFm.aestronglyMeasurable).2 (integrable_log_rho hd hint)
  have hSi : Integrable (fun ω => segPairing (F.T ω) 0 (e₁ d)) stdP := hGL.1.integrable
  have hZi : Integrable (zFrame F D ξ) stdP := hLi.sub (hSi.const_mul ξ)
  have hEL : ∫ ω, logRhoFrame F D ω ∂stdP = 0 := by
    have hint0 := integral_log_rho hd hint
    rw [show logRhoFrame F D = (fun g => Real.log ((rho D g).1 (0, e₁ d))) ∘ F.T from rfl, ← hint0,
      ← hT.map_eq]
    exact (integral_map hT.measurable.aemeasurable hFm.aestronglyMeasurable).symm
  have hEZ : ∫ ω, zFrame F D ξ ω ∂stdP = 0 := by
    unfold zFrame
    rw [integral_sub hLi (hSi.const_mul ξ), integral_const_mul, hEL]
    have h2 : ∫ ω, segPairing (F.T ω) 0 (e₁ d) ∂stdP = 0 := hGL.2.1
    rw [h2]; ring
  have hLp := gaussian_Lp_inequality_of_integrable (measurable_zFrame F hD.measurable ξ) h𝒢m h𝒢c
    (L := fun j => 2 * ξ * frameBound F j) hH hq1 hZi
  rw [hEZ] at hLp
  simp only [sub_zero] at hLp
  -- transfer of the left side
  have heL : eLpNorm (fun g => Real.log ((rho D g).1 (0, e₁ d)) - ξ * segPairing g 0 (e₁ d))
      (ENNReal.ofReal q) (normLGFLaw d) = eLpNorm (zFrame F D ξ) (ENNReal.ofReal q) stdP := by
    rw [show zFrame F D ξ = (fun g => Real.log ((rho D g).1 (0, e₁ d)) - ξ * segPairing g 0 (e₁ d)) ∘ F.T
      from rfl]
    exact (eLpNorm_comp_measurePreserving (p := ENNReal.ofReal q)
      (g := fun g => Real.log ((rho D g).1 (0, e₁ d)) - ξ * segPairing g 0 (e₁ d))
      (hFm.sub (hSm.const_mul ξ)).aestronglyMeasurable hT).symm
  rw [heL]
  -- the square function
  have hsq : ∀ᵐ ω ∂stdP, ∑' j, ENNReal.ofReal (coordDeriv (zFrame F D ξ) j ω ^ 2) ≤
      ENNReal.ofReal (ξ ^ 2 * w (F.T ω)) := by
    filter_upwards [hT.quasiMeasurePreserving.ae hη', hsqf] with ω hω1 hω2
    rw [hω2 _ hω1.1, ENNReal.ofReal_mul (sq_nonneg ξ)]
    exact mul_le_mul' le_rfl hω1.2
  have hWp : ∫⁻ g, ‖w g‖ₑ ^ (q / 2) ∂(normLGFLaw d) ≤ ENNReal.ofReal (Y ^ (q / 2)) :=
    lintegral_enorm_rpow_le_of_eLpNorm_le hp0 hY0 hY
  have hpt : ∀ g, ENNReal.ofReal ((ξ ^ 2 * w g) ^ (q / 2)) =
      ENNReal.ofReal ((ξ ^ 2) ^ (q / 2)) * ‖w g‖ₑ ^ (q / 2) := fun g => by
    rw [Real.mul_rpow (sq_nonneg ξ) (hw0 g), ENNReal.ofReal_mul (by positivity), Real.enorm_eq_ofReal_abs,
      abs_of_nonneg (hw0 g), ENNReal.ofReal_rpow_of_nonneg (hw0 g) hp0.le]
  have hmf : Measurable fun g : DistRd d => ENNReal.ofReal ((ξ ^ 2 * w g) ^ (q / 2)) :=
    ((hwm.const_mul (ξ ^ 2)).pow_const (q / 2)).ennreal_ofReal
  have hint_le : ∫⁻ ω, (∑' j, ENNReal.ofReal (coordDeriv (zFrame F D ξ) j ω ^ 2)) ^ (q / 2) ∂stdP ≤
      ENNReal.ofReal ((ξ ^ 2 * Y) ^ (q / 2)) := by
    calc ∫⁻ ω, (∑' j, ENNReal.ofReal (coordDeriv (zFrame F D ξ) j ω ^ 2)) ^ (q / 2) ∂stdP
        ≤ ∫⁻ ω, ENNReal.ofReal ((ξ ^ 2 * w (F.T ω)) ^ (q / 2)) ∂stdP := by
          refine lintegral_mono_ae ?_
          filter_upwards [hsq] with ω hω
          rw [← ENNReal.ofReal_rpow_of_nonneg (mul_nonneg (sq_nonneg ξ) (hw0 _)) hp0.le]
          exact ENNReal.rpow_le_rpow hω hp0.le
      _ = ∫⁻ g, ENNReal.ofReal ((ξ ^ 2 * w g) ^ (q / 2)) ∂(normLGFLaw d) :=
          hT.lintegral_comp hmf
      _ = ENNReal.ofReal ((ξ ^ 2) ^ (q / 2)) * ∫⁻ g, ‖w g‖ₑ ^ (q / 2) ∂(normLGFLaw d) := by
          simp_rw [hpt]
          exact lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _ ≤ ENNReal.ofReal ((ξ ^ 2) ^ (q / 2)) * ENNReal.ofReal (Y ^ (q / 2)) := by gcongr
      _ = ENNReal.ofReal ((ξ ^ 2 * Y) ^ (q / 2)) := by
          rw [← ENNReal.ofReal_mul (by positivity), Real.mul_rpow (sq_nonneg ξ) hY0]
  have hroot : (∫⁻ ω, (∑' j, ENNReal.ofReal (coordDeriv (zFrame F D ξ) j ω ^ 2)) ^ (q / 2) ∂stdP) ^ (1 / q) ≤
      ENNReal.ofReal (ξ * Real.sqrt Y) := by
    refine (ENNReal.rpow_le_rpow hint_le (by positivity)).trans (le_of_eq ?_)
    rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity), ← Real.rpow_mul (by positivity)]
    have : q / 2 * (1 / q) = 1 / 2 := by field_simp
    rw [this, ← Real.sqrt_eq_rpow, Real.sqrt_mul (sq_nonneg ξ), Real.sqrt_sq hξ.le]
  have hcp := n4_gaussLpConst_le hq1
  have hcp0 : 0 ≤ Real.pi / 2 * (∫ x, |x| ^ q ∂(gaussianReal 0 1)) ^ (1 / q) := by
    have : 0 ≤ ∫ x, |x| ^ q ∂(gaussianReal 0 1) :=
      integral_nonneg fun x => Real.rpow_nonneg (abs_nonneg x) _
    positivity
  calc eLpNorm (zFrame F D ξ) (ENNReal.ofReal q) stdP
      ≤ ENNReal.ofReal (Real.pi / 2 * (∫ x, |x| ^ q ∂(gaussianReal 0 1)) ^ (1 / q)) *
          (∫⁻ ω, (∑' j, ENNReal.ofReal (coordDeriv (zFrame F D ξ) j ω ^ 2)) ^ (q / 2) ∂stdP) ^ (1 / q) := hLp
    _ ≤ ENNReal.ofReal (2 * Real.pi * Real.sqrt q) * ENNReal.ofReal (ξ * Real.sqrt Y) :=
        mul_le_mul' (ENNReal.ofReal_le_ofReal hcp) hroot
    _ = ENNReal.ofReal (2 * Real.pi * Real.sqrt q * (ξ * Real.sqrt Y)) :=
        (ENNReal.ofReal_mul (by positivity)).symm



/-- The final arithmetic of (4.4). -/
theorem energy_arith {m c₂ Cσ b KUp A B ξ K L Cg lb : ℝ} (hc : c₂ = Cσ * b * (1 + lb)) (hb : b = Cg * ξ * L)
    (hK : K = Cσ * Cg * (2 + KUp) + A * B) (hξ : 0 ≤ ξ) (hL : 1 ≤ L) (hlb : lb ≤ L) (hCσ : 0 ≤ Cσ)
    (hCg : 0 ≤ Cg) (hKU : 0 ≤ KUp) (hA : 0 ≤ A) (hB : 0 ≤ B) :
    66 * m + c₂ + Cσ * b * KUp + A * (B * ξ) ≤ 66 * m + K * (ξ * L ^ 2) := by
  subst hc hb hK
  have hP : 0 ≤ Cσ * Cg * ξ := by positivity
  have hLL : L ≤ L ^ 2 := by nlinarith
  have h1 : Cσ * (Cg * ξ * L) * (1 + lb) + Cσ * (Cg * ξ * L) * KUp =
      Cσ * Cg * ξ * (L * (1 + lb + KUp)) := by ring
  have h2 : L * (1 + lb + KUp) ≤ L ^ 2 * (2 + KUp) := by
    have a1 : L * (1 + lb + KUp) ≤ L * (1 + L + KUp) := by
      have : 0 ≤ L := by linarith
      exact mul_le_mul_of_nonneg_left (by linarith) this
    have a2 : L * (1 + L + KUp) = L + L ^ 2 + KUp * L := by ring
    have a3 : KUp * L ≤ KUp * L ^ 2 := mul_le_mul_of_nonneg_left hLL hKU
    nlinarith
  have h3 : Cσ * Cg * ξ * (L * (1 + lb + KUp)) ≤ Cσ * Cg * ξ * (L ^ 2 * (2 + KUp)) :=
    mul_le_mul_of_nonneg_left h2 hP
  have h4 : A * (B * ξ) ≤ A * B * (ξ * L ^ 2) := by
    have : ξ ≤ ξ * L ^ 2 := by nlinarith
    rw [← mul_assoc]; exact mul_le_mul_of_nonneg_left this (mul_nonneg hA hB)
  nlinarith

/-! ## G (4.4): the energy of the geodesic measure in `L^{q/2}` -/

/-- **G Lemma 4.3, (4.4), for the frame energy, given PG-L42.** For every `q ≥ 2`, on a window `(0, ξ₃]`, for every
strong `D` and every a.s. geodesic `η`, there is a measurable majorant `w ≥ 0` of `W(η)` with
`‖w‖_{q/2} ≤ 66 m_{q/2} + K ξ L²`, `L = log(e/ξ)`; the constant `66` (in front of `m_{q/2}`) does not depend on `q`. -/
theorem frameEnergy_Lp_of (hd : 2 ≤ d) {Fr : PairingFrame d} (hFr : BesselSubProp Fr)
    (hGood : F.EuclidGoodEventStmt d) (hMom : F.MaxDevMomentUniformStmt d) :
    ∀ q : ℝ, 2 ≤ q → ∃ ξ₃ K : ℝ, 0 < ξ₃ ∧ 0 ≤ K ∧ ∀ ξ ∈ Ioc (0 : ℝ) ξ₃,
      ∀ D : DistRd d → ContMetric d, IsStrongExpMetric d ξ (distExp d ξ) D →
      ∀ η : DistRd d → C(unitInterval, Rd d), (∀ᵐ g ∂(normLGFLaw d), IsConstSpeedGeod (D g) 0 (e₁ d) (η g)) →
        ∃ w : DistRd d → ℝ, Measurable w ∧ (∀ g, 0 ≤ w g) ∧
          (∀ᵐ g ∂(normLGFLaw d), frameEnergy Fr (η g) ≤ ENNReal.ofReal (w g)) ∧
          eLpNorm w (ENNReal.ofReal (q / 2)) (normLGFLaw d) ≤
            ENNReal.ofReal (66 * mpNorm (q / 2) η + K * (ξ * Real.log (Real.exp 1 / ξ) ^ 2)) := by
  intro q hq
  have hq0 : 0 < q := by linarith
  have hq1 : 1 ≤ q := by linarith
  have hp1 : 1 ≤ q / 2 := by linarith
  have hp0 : 0 < q / 2 := by linarith
  have : IsProbabilityMeasure (normLGFLaw d) := (normLGFLaw_spec_holds d hd).1
  have hid : IsNormalizedLGF id (normLGFLaw d) := (normLGFLaw_spec_holds d hd).2.1
  obtain ⟨ξm, σ, Mj, hξm, hσ, hσ1, hMj, hmaj⟩ := geodMajorant_all hd
  obtain ⟨ξl, hξl, hsubc⟩ := logInt_all hd
  obtain ⟨ξg, Cg', hξg, hCg', hG⟩ := hGood q hq0
  obtain ⟨ξmm, Cmm, hξmm, hM⟩ := hMom (q / 2) hp1
  set Cg : ℝ := max Cg' 1 with hCgdef
  have hCg1 : 1 ≤ Cg := le_max_right _ _
  have hCg0 : 0 < Cg := by linarith
  set KUp : ℝ := ((q / 2) ^ (q / 2) * Mj) ^ (1 / (q / 2)) with hKUp
  set KUq : ℝ := (q ^ q * Mj) ^ (1 / q) with hKUq
  have hKUp0 : 0 ≤ KUp := by positivity
  have hKUq0 : 0 ≤ KUq := by positivity
  set Cσ : ℝ := 66 + 2 / σ with hCσ
  have hCσ0 : 0 ≤ Cσ := by positivity
  have hCb0 : 0 ≤ Fr.Cb := zero_le_one.trans Fr.one_le_Cb
  have hK0s := besselSeg_nonneg hσ
  set K : ℝ := Cσ * Cg * (2 + KUp) + (2 * Fr.Cb * KUq + 2 * Fr.Cb * besselSeg σ) * Cg ^ (1 / q) with hKdef
  have hK0 : 0 ≤ K := by positivity
  set δ : ℝ := (1 / (400 * Cg)) ^ (3 / 2 : ℝ) with hδdef
  have hδ : 0 < δ := by positivity
  refine ⟨min (min (min ξm ξl) (min ξg ξmm)) (min 1 δ), K,
    lt_min (lt_min (lt_min hξm hξl) (lt_min hξg hξmm)) (lt_min one_pos hδ), hK0, ?_⟩
  intro ξ hξ D hD η hη
  obtain ⟨hξ0, hξ3⟩ := hξ
  have hξm' : ξ ≤ ξm := hξ3.trans ((min_le_left _ _).trans ((min_le_left _ _).trans (min_le_left _ _)))
  have hξl' : ξ ≤ ξl := hξ3.trans ((min_le_left _ _).trans ((min_le_left _ _).trans (min_le_right _ _)))
  have hξg' : ξ ≤ ξg := hξ3.trans ((min_le_left _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hξmm' : ξ ≤ ξmm := hξ3.trans ((min_le_left _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  have hξ1 : ξ ≤ 1 := hξ3.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hξδ : ξ ≤ δ := hξ3.trans ((min_le_right _ _).trans (min_le_right _ _))
  obtain ⟨U, S, hUm, -, hU1, hS1, hUexp, hUspec⟩ := hmaj ξ ⟨hξ0, hξm'⟩ D hD
  have hU0 : ∀ g, 0 ≤ U g := fun g => zero_le_one.trans (hU1 g)
  obtain ⟨η', hη'm, hηη', hη'geo⟩ := exists_measurable_ae_eq_geod hd (hsubc ξ ⟨hξ0, hξl'⟩).1 hD hη
  -- the threshold `b = C ξ L`
  set L : ℝ := Real.log (Real.exp 1 / ξ) with hLdef
  have hL1 : 1 ≤ L := by
    rw [hLdef, Real.log_div (Real.exp_pos 1).ne' hξ0.ne', Real.log_exp]
    have : Real.log ξ ≤ 0 := Real.log_nonpos hξ0.le hξ1
    linarith
  set b : ℝ := Cg * ξ * L with hbdef
  have hb0 : 0 < b := by positivity
  have hξb : ξ ≤ b := by
    have : 1 ≤ Cg * L := one_le_mul_of_one_le_of_one_le hCg1 hL1
    calc ξ = ξ * 1 := (mul_one ξ).symm
      _ ≤ ξ * (Cg * L) := mul_le_mul_of_nonneg_left this hξ0.le
      _ = b := by rw [hbdef]; ring
  have hb1 : b ≤ 1 / 100 := by
    have hle : b ≤ 4 * Cg * ξ ^ (2 / 3 : ℝ) := by
      have := F.mul_log_e_div_le ξ hξ0 hξ1
      calc b = Cg * (ξ * L) := by rw [hbdef]; ring
        _ ≤ Cg * (4 * ξ ^ (2 / 3 : ℝ)) := mul_le_mul_of_nonneg_left this hCg0.le
        _ = 4 * Cg * ξ ^ (2 / 3 : ℝ) := by ring
    have hξ23 : ξ ^ (2 / 3 : ℝ) ≤ 1 / (400 * Cg) := by
      have := Real.rpow_le_rpow hξ0.le hξδ (by norm_num : (0 : ℝ) ≤ 2 / 3)
      rw [hδdef, ← Real.rpow_mul (by positivity)] at this
      norm_num at this ⊢
      exact this
    have h4 : 4 * Cg * ξ ^ (2 / 3 : ℝ) ≤ 4 * Cg * (1 / (400 * Cg)) :=
      mul_le_mul_of_nonneg_left hξ23 (by positivity)
    have h5 : 4 * Cg * (1 / (400 * Cg)) = 1 / 100 := by field_simp; norm_num
    linarith
  have hlogb : |Real.log b| ≤ L := by
    rw [abs_of_nonpos (Real.log_nonpos hb0.le (by linarith)), hLdef,
      Real.log_div (Real.exp_pos 1).ne' hξ0.ne', Real.log_exp]
    have := Real.log_le_log hξ0 hξb
    linarith
  -- the bad event
  set Bad0 : Set (DistRd d) := {g | ENNReal.ofReal b < supDistLU d 3 (rho D g).1 (euclidDistC d)} with hBad0
  set Bad := toMeasurable (normLGFLaw d) Bad0 with hBaddef
  have hBadm : MeasurableSet Bad := measurableSet_toMeasurable _ _
  have hBadμ : normLGFLaw d Bad ≤ ENNReal.ofReal (Cg * ξ ^ q) := by
    rw [hBaddef, measure_toMeasurable]
    refine (measure_mono ?_).trans ((hG ξ ⟨hξ0, hξg'⟩ D hD).trans
      (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))))
    intro g hg
    refine lt_of_le_of_lt (ENNReal.ofReal_le_ofReal ?_) hg
    have : 0 ≤ ξ * L := by positivity
    calc Cg' * ξ * Real.log (Real.exp 1 / ξ) = Cg' * (ξ * L) := by rw [hLdef]; ring
      _ ≤ Cg * (ξ * L) := mul_le_mul_of_nonneg_right (le_max_left _ _) this
      _ = b := by rw [hbdef]; ring
  -- the majorant
  set V : DistRd d → ℝ := fun g => 2 * Fr.Cb * U g + 2 * Fr.Cb * besselSeg σ with hVdef
  have hV0 : ∀ g, 0 ≤ V g := fun g => by have := hU0 g; positivity
  have hVm : Measurable V := (hUm.const_mul _).add_const _
  set c₂ : ℝ := Cσ * b * (1 + |Real.log b|) with hc₂
  have hc₂0 : 0 ≤ c₂ := by positivity
  set f1 : DistRd d → ℝ := fun g => 66 * STG.maxDev d (η' g) with hf1
  set f2 : DistRd d → ℝ := fun _ => c₂ with hf2
  set f3 : DistRd d → ℝ := fun g => Cσ * b * U g with hf3
  set f4 : DistRd d → ℝ := Bad.indicator V with hf4
  have hM'm : Measurable fun g => STG.maxDev d (η' g) := continuous_maxDev.measurable.comp hη'm
  have hf1m : Measurable f1 := hM'm.const_mul _
  have hf3m : Measurable f3 := hUm.const_mul _
  have hf4m : Measurable f4 := hVm.indicator hBadm
  have hf40 : ∀ g, 0 ≤ f4 g := fun g => indicator_nonneg (fun g _ => hV0 g) g
  refine ⟨fun g => f1 g + f2 g + f3 g + f4 g, ((hf1m.add measurable_const).add hf3m).add hf4m,
    fun g => ?_, ?_, ?_⟩
  · have := F.maxDev_nonneg (η' g)
    have := hU0 g
    have := hf40 g
    simp only [hf1, hf2, hf3]
    positivity
  · -- the pointwise bound
    filter_upwards [hUspec, hηη', hη'geo] with g hUg hgη hgeo
    obtain ⟨B, hB, hUeq, hgeoB⟩ := hUg
    rw [hgη]
    have hρ : IsConstSpeedGeod (rho D g) 0 (e₁ d) (η' g) := (isConstSpeedGeod_rho_iff D g 0 (e₁ d) _).2 hgeo
    obtain ⟨hrange, hball⟩ := hgeoB _ hρ
    have hMg := F.maxDev_nonneg (η' g)
    have hUg0 := hU0 g
    by_cases hgB : g ∈ Bad
    · have h := frameEnergy_le_bessel hd Fr (hS1 g) hB hσ hσ1 hrange hball
      rw [← hUeq] at h
      refine h.trans (ENNReal.ofReal_le_ofReal ?_)
      simp only [hf1, hf2, hf3, hf4, indicator_of_mem hgB, hVdef]
      have : 0 ≤ Cσ * b * U g := by positivity
      linarith
    · have hgB0 : g ∉ Bad0 := fun h => hgB (subset_toMeasurable _ _ h)
      have hsup : supDistLU d 3 (rho D g).1 (euclidDistC d) ≤ ENNReal.ofReal b := not_lt.1 hgB0
      have h := frameEnergy_le_good hd hFr (rho D g) hρ hb0.le hb1 hsup (hS1 g) hB hσ hσ1 hUeq hrange hball
      refine h.trans (ENNReal.ofReal_le_ofReal ?_)
      simp only [hf1, hf2, hf3, hf4, indicator_of_notMem hgB, hc₂]
      linarith
  · -- Minkowski in `L^{q/2}`
    have hne : ENNReal.ofReal (q / 2) ≠ 0 := (ENNReal.ofReal_pos.2 hp0).ne'
    have hpp1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal (q / 2) := by
      rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hp1
    have hμ0 : normLGFLaw d ≠ 0 := IsProbabilityMeasure.ne_zero _
    have henorm : ∀ x : ℝ, 0 ≤ x → ‖x‖ₑ = ENNReal.ofReal x := fun x hx => by
      rw [Real.enorm_eq_ofReal_abs, abs_of_nonneg hx]
    have hconst : ∀ (c : ℝ) (r : ℝ≥0∞), r ≠ 0 → 0 ≤ c →
        eLpNorm (fun _ : DistRd d => c) r (normLGFLaw d) = ENNReal.ofReal c := fun c r hr hc => by
      rw [eLpNorm_const c hr hμ0, measure_univ, ENNReal.one_rpow, mul_one, henorm c hc]
    -- term 1: the deviation
    have hmom : ∫⁻ g, ENNReal.ofReal (STG.maxDev d (η g)) ^ (q / 2) ∂normLGFLaw d ≤ ENNReal.ofReal Cmm :=
      hM ξ ⟨hξ0, hξmm'⟩ D hD (normLGFLaw d) id hid η hη
    have hfin : ∫⁻ g, ENNReal.ofReal (STG.maxDev d (η g)) ^ (q / 2) ∂normLGFLaw d ≠ ⊤ :=
      ne_top_of_le_ne_top ENNReal.ofReal_ne_top hmom
    have hT1 : eLpNorm f1 (ENNReal.ofReal (q / 2)) (normLGFLaw d) = ENNReal.ofReal (66 * mpNorm (q / 2) η) := by
      have hf1s : f1 = (66 : ℝ) • (fun g => STG.maxDev d (η' g)) := by
        funext g; simp only [hf1, Pi.smul_apply, smul_eq_mul]
      rw [hf1s, eLpNorm_const_smul, henorm 66 (by norm_num),
        eLpNorm_eq_lintegral_rpow_enorm_toReal hne ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hp0.le]
      have hI : ∫⁻ g, ‖STG.maxDev d (η' g)‖ₑ ^ (q / 2) ∂normLGFLaw d =
          ∫⁻ g, ENNReal.ofReal (STG.maxDev d (η g)) ^ (q / 2) ∂normLGFLaw d := by
        refine lintegral_congr_ae ?_
        filter_upwards [hηη'] with g hg
        rw [hg, henorm _ (F.maxDev_nonneg _)]
      rw [hI, ENNReal.ofReal_mul (by norm_num)]
      congr 1
      unfold mpNorm
      calc (∫⁻ g, ENNReal.ofReal (STG.maxDev d (η g)) ^ (q / 2) ∂normLGFLaw d) ^ (1 / (q / 2))
          = ENNReal.ofReal ((∫⁻ g, ENNReal.ofReal (STG.maxDev d (η g)) ^ (q / 2) ∂normLGFLaw d).toReal) ^
              (1 / (q / 2)) := by rw [ENNReal.ofReal_toReal hfin]
        _ = _ := ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg (by positivity)
    -- term 2: the constant
    have hT2 : eLpNorm f2 (ENNReal.ofReal (q / 2)) (normLGFLaw d) = ENNReal.ofReal c₂ :=
      hconst c₂ _ hne hc₂0
    -- term 3: the majorant on the good event
    have hT3 : eLpNorm f3 (ENNReal.ofReal (q / 2)) (normLGFLaw d) ≤ ENNReal.ofReal (Cσ * b * KUp) := by
      have hf3s : f3 = (Cσ * b) • U := by funext g; simp only [hf3, Pi.smul_apply, smul_eq_mul]
      rw [hf3s, eLpNorm_const_smul, henorm _ (by positivity)]
      calc ENNReal.ofReal (Cσ * b) * eLpNorm U (ENNReal.ofReal (q / 2)) (normLGFLaw d)
          ≤ ENNReal.ofReal (Cσ * b) * ENNReal.ofReal KUp :=
            mul_le_mul' le_rfl (eLpNorm_le_of_expMoment hU0 hMj hUexp hp1)
        _ = ENNReal.ofReal (Cσ * b * KUp) := (ENNReal.ofReal_mul (by positivity)).symm
    -- term 4: the bad event
    have hT4 : eLpNorm f4 (ENNReal.ofReal (q / 2)) (normLGFLaw d) ≤
        ENNReal.ofReal ((2 * Fr.Cb * KUq + 2 * Fr.Cb * besselSeg σ) * (Cg ^ (1 / q) * ξ)) := by
      have h := eLpNorm_indicator_le_mul (μ := normLGFLaw d) hVm.aestronglyMeasurable hBadm
        (ENNReal.ofReal_le_ofReal (by linarith : q / 2 ≤ q))
      rw [ENNReal.toReal_ofReal hp0.le, ENNReal.toReal_ofReal hq0.le,
        show 1 / (q / 2) - 1 / q = 1 / q by field_simp; ring] at h
      refine h.trans ?_
      have hVq : eLpNorm V (ENNReal.ofReal q) (normLGFLaw d) ≤
          ENNReal.ofReal (2 * Fr.Cb * KUq + 2 * Fr.Cb * besselSeg σ) := by
        have hVs : V = (2 * Fr.Cb) • U + fun _ => 2 * Fr.Cb * besselSeg σ := by
          funext g; simp only [hVdef, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        rw [hVs]
        refine (eLpNorm_add_le (hUm.const_smul _).aestronglyMeasurable aestronglyMeasurable_const
          (by rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hq1)).trans ?_
        rw [eLpNorm_const_smul, henorm _ (by positivity),
          hconst _ _ (ENNReal.ofReal_pos.2 hq0).ne' (by positivity),
          ENNReal.ofReal_add (by positivity) (by positivity)]
        refine add_le_add ?_ le_rfl
        calc ENNReal.ofReal (2 * Fr.Cb) * eLpNorm U (ENNReal.ofReal q) (normLGFLaw d)
            ≤ ENNReal.ofReal (2 * Fr.Cb) * ENNReal.ofReal KUq :=
              mul_le_mul' le_rfl (eLpNorm_le_of_expMoment hU0 hMj hUexp hq1)
          _ = ENNReal.ofReal (2 * Fr.Cb * KUq) := (ENNReal.ofReal_mul (by positivity)).symm
      have hB' : normLGFLaw d Bad ^ (1 / q) ≤ ENNReal.ofReal (Cg ^ (1 / q) * ξ) := by
        refine (ENNReal.rpow_le_rpow hBadμ (by positivity)).trans (le_of_eq ?_)
        rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity),
          Real.mul_rpow hCg0.le (by positivity), ← Real.rpow_mul hξ0.le, mul_one_div_cancel hq0.ne',
          Real.rpow_one]
      rw [ENNReal.ofReal_mul (by positivity)]
      exact mul_le_mul' hVq hB'
    -- assemble
    have hsum : (fun g => f1 g + f2 g + f3 g + f4 g) = f1 + f2 + f3 + f4 := rfl
    rw [hsum]
    have hm0 : 0 ≤ mpNorm (q / 2) η := Real.rpow_nonneg ENNReal.toReal_nonneg _
    calc eLpNorm (f1 + f2 + f3 + f4) (ENNReal.ofReal (q / 2)) (normLGFLaw d)
        ≤ eLpNorm f1 (ENNReal.ofReal (q / 2)) (normLGFLaw d) + eLpNorm f2 (ENNReal.ofReal (q / 2)) (normLGFLaw d)
          + eLpNorm f3 (ENNReal.ofReal (q / 2)) (normLGFLaw d) +
            eLpNorm f4 (ENNReal.ofReal (q / 2)) (normLGFLaw d) := by
          refine (eLpNorm_add_le (((hf1m.add measurable_const).add hf3m).aestronglyMeasurable)
            hf4m.aestronglyMeasurable hpp1).trans (add_le_add ?_ le_rfl)
          refine (eLpNorm_add_le ((hf1m.add measurable_const).aestronglyMeasurable)
            hf3m.aestronglyMeasurable hpp1).trans (add_le_add ?_ le_rfl)
          exact eLpNorm_add_le hf1m.aestronglyMeasurable aestronglyMeasurable_const hpp1
      _ ≤ ENNReal.ofReal (66 * mpNorm (q / 2) η) + ENNReal.ofReal c₂ + ENNReal.ofReal (Cσ * b * KUp) +
            ENNReal.ofReal ((2 * Fr.Cb * KUq + 2 * Fr.Cb * besselSeg σ) * (Cg ^ (1 / q) * ξ)) := by
          rw [hT1, hT2]; exact add_le_add (add_le_add le_rfl hT3) hT4
      _ = ENNReal.ofReal (66 * mpNorm (q / 2) η + c₂ + Cσ * b * KUp +
            (2 * Fr.Cb * KUq + 2 * Fr.Cb * besselSeg σ) * (Cg ^ (1 / q) * ξ)) := by
          rw [ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_add (by positivity) (by positivity),
            ENNReal.ofReal_add (by positivity) (by positivity)]
      _ ≤ ENNReal.ofReal (66 * mpNorm (q / 2) η + K * (ξ * L ^ 2)) := by
          refine ENNReal.ofReal_le_ofReal ?_
          exact energy_arith hc₂ hbdef hKdef hξ0.le hL1 hlogb hCσ0 hCg0.le hKUp0 (by positivity) (by positivity)


/-! ## G Lemma 4.3, (4.5) with the `q`-dependence of (7.12) -/

/-- `ω ≥ ξ L²` once `ℓ = |1 − ξ Q_ξ| ≤ √(2d) ξ ≤ 1`. -/
theorem mul_log_sq_le_omegaG (hd : 2 ≤ d) {ξ : ℝ} (hξ : 0 < ξ) (hξd : Real.sqrt (2 * d) * ξ ≤ 1) :
    ξ * Real.log (Real.exp 1 / ξ) ^ 2 ≤ omegaG d ξ := by
  unfold omegaG
  have hl : |1 - ξ * distExp d ξ| ≤ 1 := by
    rw [abs_sub_comm]; exact (F.abs_xi_mul_distExp_sub_one_le hd hξ).trans hξd
  have : 0 ≤ |1 - ξ * distExp d ξ| * Real.log (Real.exp 1 / |1 - ξ * distExp d ξ|) := by
    rcases (abs_nonneg (1 - ξ * distExp d ξ)).eq_or_lt with h0 | h0
    · rw [← h0]; simp
    · refine mul_nonneg h0.le (Real.log_nonneg ?_)
      rw [le_div_iff₀ h0, one_mul]
      exact hl.trans (by linarith [Real.add_one_le_exp (1 : ℝ)])
  linarith

/-- **G Lemma 4.3, (4.5), with the explicit `q`-dependence of (7.12)** (PLAN-G §3, PG-L43 `remainder_Lq`, every
`d ≥ 2`), given PG-L42's two planned statements: there is `C₀ > 0` such that for every `q ≥ 2`, on a window
`(0, ξ₃]`, for every strong `D` and every a.s. constant-speed geodesic `η` from `0` to `e₁`,
`‖log ρ(0, e₁) − ξ H‖_q ≤ C₀ √q ξ √(m_{q/2}) + C_q ξ √ω`. Here `C₀ = 2π√66`. -/
theorem remainder_Lq (hd : 2 ≤ d) (hGood : F.EuclidGoodEventStmt d) (hMom : F.MaxDevMomentUniformStmt d) :
    ∃ C₀ : ℝ, 0 < C₀ ∧ ∀ q : ℝ, 2 ≤ q → ∃ ξ₃ Cq : ℝ, 0 < ξ₃ ∧
    ∀ ξ ∈ Ioc (0 : ℝ) ξ₃, ∀ D : DistRd d → ContMetric d, IsStrongExpMetric d ξ (distExp d ξ) D →
    ∀ η : DistRd d → C(unitInterval, Rd d), (∀ᵐ g ∂(normLGFLaw d), IsConstSpeedGeod (D g) 0 (e₁ d) (η g)) →
      eLpNorm (fun g => Real.log ((rho D g).1 (0, e₁ d)) - ξ * segPairing g 0 (e₁ d)) (ENNReal.ofReal q) (normLGFLaw d) ≤
        ENNReal.ofReal (C₀ * Real.sqrt q * ξ * Real.sqrt (mpNorm (q / 2) η) + Cq * ξ * Real.sqrt (omegaG d ξ)) := by
  obtain ⟨Fr, hFr⟩ := exists_pairingFrame_bessel_sub hd
  refine ⟨2 * Real.pi * Real.sqrt 66, by positivity, fun q hq => ?_⟩
  have hq0 : 0 < q := by linarith
  obtain ⟨ξ₃, K, hξ₃, hK0, hE⟩ := frameEnergy_Lp_of hd (Fr := Fr) hFr hGood hMom q hq
  obtain ⟨ξl, hξl, hlog⟩ := logInt_all hd
  have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hs : 0 < Real.sqrt (2 * d) := Real.sqrt_pos.2 (by linarith)
  refine ⟨min (min ξ₃ ξl) (Real.sqrt (2 * d))⁻¹, 2 * Real.pi * Real.sqrt q * Real.sqrt K,
    lt_min (lt_min hξ₃ hξl) (inv_pos.2 hs), ?_⟩
  intro ξ hξ D hD η hη
  obtain ⟨hξ0, hξ4⟩ := hξ
  have hξ3' : ξ ≤ ξ₃ := hξ4.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hξl' : ξ ≤ ξl := hξ4.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hξd : Real.sqrt (2 * d) * ξ ≤ 1 := by
    have := hξ4.trans (min_le_right _ _)
    calc Real.sqrt (2 * d) * ξ ≤ Real.sqrt (2 * d) * (Real.sqrt (2 * d))⁻¹ :=
          mul_le_mul_of_nonneg_left this hs.le
      _ = 1 := mul_inv_cancel₀ hs.ne'
  obtain ⟨hsub, hint⟩ := hlog ξ ⟨hξ0, hξl'⟩
  obtain ⟨η', -, hηη', hη'geo⟩ := exists_measurable_ae_eq_geod hd hsub hD hη
  obtain ⟨w, hwm, hw0, hwη, hwL⟩ := hE ξ ⟨hξ0, hξ3'⟩ D hD η hη
  set m := mpNorm (q / 2) η with hmdef
  have hm0 : 0 ≤ m := Real.rpow_nonneg ENNReal.toReal_nonneg _
  set L := Real.log (Real.exp 1 / ξ) with hLdef
  have hY0 : 0 ≤ 66 * m + K * (ξ * L ^ 2) := by positivity
  have hη'w : ∀ᵐ g ∂(normLGFLaw d), IsConstSpeedGeod (rho D g) 0 (e₁ d) (η' g) ∧
      frameEnergy Fr (η' g) ≤ ENNReal.ofReal (w g) := by
    filter_upwards [hηη', hη'geo, hwη] with g h1 h2 h3
    exact ⟨(isConstSpeedGeod_rho_iff D g 0 (e₁ d) _).2 h2, h1 ▸ h3⟩
  refine (eLpNorm_remainder_le hd hξ0 hD (hint D hD) hq hwm hw0 η' hη'w hY0 hwL).trans
    (ENNReal.ofReal_le_ofReal ?_)
  -- arithmetic: `√(66 m + K ξ L²) ≤ √66 √m + √K √ω`
  have hω := mul_log_sq_le_omegaG hd hξ0 hξd
  have hsqrt : Real.sqrt (66 * m + K * (ξ * L ^ 2)) ≤
      Real.sqrt 66 * Real.sqrt m + Real.sqrt K * Real.sqrt (omegaG d ξ) := by
    have hξL : 0 ≤ ξ * L ^ 2 := by positivity
    have h1 : Real.sqrt (66 * m + K * (ξ * L ^ 2)) ≤ Real.sqrt (66 * m) + Real.sqrt (K * (ξ * L ^ 2)) := by
      rw [Real.sqrt_le_left (by positivity)]
      nlinarith [Real.sq_sqrt (show 0 ≤ 66 * m by positivity), Real.sq_sqrt (mul_nonneg hK0 hξL),
        Real.sqrt_nonneg (66 * m), Real.sqrt_nonneg (K * (ξ * L ^ 2)),
        mul_nonneg (Real.sqrt_nonneg (66 * m)) (Real.sqrt_nonneg (K * (ξ * L ^ 2)))]
    rw [Real.sqrt_mul (by norm_num), Real.sqrt_mul hK0] at h1
    refine h1.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hω) (Real.sqrt_nonneg K)))
  have hc : 0 ≤ 2 * Real.pi * Real.sqrt q * ξ := by positivity
  calc 2 * Real.pi * Real.sqrt q * (ξ * Real.sqrt (66 * m + K * (ξ * L ^ 2)))
      = 2 * Real.pi * Real.sqrt q * ξ * Real.sqrt (66 * m + K * (ξ * L ^ 2)) := by ring
    _ ≤ 2 * Real.pi * Real.sqrt q * ξ * (Real.sqrt 66 * Real.sqrt m + Real.sqrt K * Real.sqrt (omegaG d ξ)) :=
        mul_le_mul_of_nonneg_left hsqrt hc
    _ = 2 * Real.pi * Real.sqrt 66 * Real.sqrt q * ξ * Real.sqrt m +
          2 * Real.pi * Real.sqrt q * Real.sqrt K * ξ * Real.sqrt (omegaG d ξ) := by ring


/-- **G Lemma 4.3, (4.4), for the frame energy** (companion of `remainder_Lq`, given PG-L42): for the frame `Fr` of
PG-BS (on G's good event `W ≤ ‖ν − μ₀‖²_{H*}`), `‖W(η)‖_{L^{q/2}} ≤ 66 m_{q/2} + K_q ω` on a window, for every strong
`D` and every a.s. geodesic `η`; `66` does not depend on `q`. -/
theorem frameEnergy_Lq (hd : 2 ≤ d) (hGood : F.EuclidGoodEventStmt d) (hMom : F.MaxDevMomentUniformStmt d) :
    ∃ Fr : PairingFrame d, BesselSubProp Fr ∧ ∀ q : ℝ, 2 ≤ q → ∃ ξ₃ K : ℝ, 0 < ξ₃ ∧ 0 ≤ K ∧
    ∀ ξ ∈ Ioc (0 : ℝ) ξ₃, ∀ D : DistRd d → ContMetric d, IsStrongExpMetric d ξ (distExp d ξ) D →
    ∀ η : DistRd d → C(unitInterval, Rd d), (∀ᵐ g ∂(normLGFLaw d), IsConstSpeedGeod (D g) 0 (e₁ d) (η g)) →
      (∫⁻ g, frameEnergy Fr (η g) ^ (q / 2) ∂normLGFLaw d) ^ (1 / (q / 2)) ≤
        ENNReal.ofReal (66 * mpNorm (q / 2) η + K * omegaG d ξ) := by
  obtain ⟨Fr, hFr⟩ := exists_pairingFrame_bessel_sub hd
  refine ⟨Fr, hFr, fun q hq => ?_⟩
  have hp0 : 0 < q / 2 := by linarith
  obtain ⟨ξ₃, K, hξ₃, hK0, hE⟩ := frameEnergy_Lp_of hd (Fr := Fr) hFr hGood hMom q hq
  have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hs : 0 < Real.sqrt (2 * d) := Real.sqrt_pos.2 (by linarith)
  refine ⟨min ξ₃ (Real.sqrt (2 * d))⁻¹, K, lt_min hξ₃ (inv_pos.2 hs), hK0, ?_⟩
  intro ξ hξ D hD η hη
  obtain ⟨hξ0, hξ4⟩ := hξ
  have hξd : Real.sqrt (2 * d) * ξ ≤ 1 := by
    have := hξ4.trans (min_le_right _ _)
    calc Real.sqrt (2 * d) * ξ ≤ Real.sqrt (2 * d) * (Real.sqrt (2 * d))⁻¹ :=
          mul_le_mul_of_nonneg_left this hs.le
      _ = 1 := mul_inv_cancel₀ hs.ne'
  obtain ⟨w, -, hw0, hwη, hwL⟩ := hE ξ ⟨hξ0, hξ4.trans (min_le_left _ _)⟩ D hD η hη
  have hm0 : 0 ≤ mpNorm (q / 2) η := Real.rpow_nonneg ENNReal.toReal_nonneg _
  have hω := mul_log_sq_le_omegaG hd hξ0 hξd
  have hY0 : 0 ≤ 66 * mpNorm (q / 2) η + K * (ξ * Real.log (Real.exp 1 / ξ) ^ 2) := by positivity
  have hYY : 66 * mpNorm (q / 2) η + K * (ξ * Real.log (Real.exp 1 / ξ) ^ 2) ≤
      66 * mpNorm (q / 2) η + K * omegaG d ξ := by gcongr
  have h1 := lintegral_enorm_rpow_le_of_eLpNorm_le hp0 hY0 hwL
  have h2 : ∫⁻ g, frameEnergy Fr (η g) ^ (q / 2) ∂normLGFLaw d ≤ ∫⁻ g, ‖w g‖ₑ ^ (q / 2) ∂normLGFLaw d := by
    refine lintegral_mono_ae ?_
    filter_upwards [hwη] with g hg
    rw [Real.enorm_eq_ofReal_abs, abs_of_nonneg (hw0 g)]
    exact ENNReal.rpow_le_rpow hg hp0.le
  refine (ENNReal.rpow_le_rpow (h2.trans h1) (by positivity)).trans ?_
  rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity), ← Real.rpow_mul hY0,
    mul_one_div_cancel hp0.ne', Real.rpow_one]
  exact ENNReal.ofReal_le_ofReal hYY

end SmallParameterAllDim.G
