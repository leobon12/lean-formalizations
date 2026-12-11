import MinkowskiContent.Filtration.Defs

/-!
# Band increments are Brownian (blueprint C, node F1)

Source: [MC] §6.1, §10 ("`t ↦ X_t(x)` is a standard Brownian motion"); blueprint `blueprint/C.md` §C.F, **F1**.

* `map_eq_realWienerLaw`: a measurable random element of `C([0,∞), ℝ)` whose coordinate process is pre-Brownian has the
  Wiener law `BouRabeeGwynne.realWienerLaw` (finite-dimensional marginals determine laws on `C([0,∞), ℝ)`).
* **F1** `map_incrPath`: for `s ≥ 0` and every `x`, the band increment path `D^{s,x}_u = X_{s+u}(x) − X_s(x)` has the
  Wiener law; `map_neg_incrPath`: so has `−D^{s,x}`.

Proof of F1: `u ↦ D^{s,x}_u` is a centred Gaussian process (ConformalDimension `IsBandField.isGaussianProcess_sub`) with
`Cov(D_u, D_v) = ⟪bandT (s+u) x − bandT s x, bandT (s+v) x − bandT s x⟫ = u` for `u ≤ v` (`norm_bandT_sub_sq`, and the later
increment is orthogonal to the earlier band vectors, `inner_bandT_sub_bandT_eq_zero`); Mathlib's
`IsGaussianProcess.isPreBrownianReal_of_covariance` and `map_eq_realWienerLaw`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal RealInnerProductSpace
open HigherDimLFPP (Rd WN IsWhiteNoise)
open ConformalDimension.Chaos (bandField bandT)

namespace MinkowskiContent.Filtration

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {W : WN d → Ω → ℝ}

/-- **Laws on `C([0,∞), ℝ)` from finite-dimensional marginals**: a measurable continuous random path whose coordinate
process is pre-Brownian has the Wiener law. -/
theorem map_eq_realWienerLaw {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} {B : Ω' → C(ℝ≥0, ℝ)}
    (hBm : Measurable B) (hB : IsPreBrownianReal (fun u ω => B ω u) P') :
    P'.map B = BouRabeeGwynne.realWienerLaw := by
  let c : C(ℝ≥0, ℝ) → (ℝ≥0 → ℝ) := fun f => f
  have hc : Measurable c := measurable_pi_iff.2 fun t => (continuous_eval_const t).measurable
  have hmeas : (ContinuousMap.measurableSpace : MeasurableSpace C(ℝ≥0, ℝ)) ≤
      MeasurableSpace.comap c MeasurableSpace.pi := by
    show borel C(ℝ≥0, ℝ) ≤ _
    rw [ContinuousMap.borel_eq_iSup_comap_eval]
    refine iSup_le fun t => ?_
    rw [← BorelSpace.measurable_eq (α := ℝ), ← measurable_iff_comap_le]
    exact (measurable_pi_apply t).comp (comap_measurable c)
  have : ∀ I, IsFiniteMeasure (BrownianReal.projectiveFamily I) := fun I => by
    rw [← (hB.hasLaw I).map_eq]
    have := hB.isGaussianProcess.isProbabilityMeasure
    infer_instance
  have h1 : IsProjectiveLimit ((P'.map B).map c) BrownianReal.projectiveFamily := fun I => by
    rw [Measure.map_map (Finset.measurable_restrict I) hc, Measure.map_map
      ((Finset.measurable_restrict I).comp hc) hBm]
    exact (hB.hasLaw I).map_eq
  have h2 : IsProjectiveLimit (BouRabeeGwynne.realWienerLaw.map c) BrownianReal.projectiveFamily :=
    fun I => by
      rw [Measure.map_map (Finset.measurable_restrict I) hc]
      exact (BouRabeeGwynne.isBrownianReal_realWienerLaw.hasLaw I).map_eq
  have hmap := h1.unique h2
  ext s hs
  obtain ⟨t, ht, rfl⟩ := hmeas s hs
  rw [← Measure.map_apply hc ht, ← Measure.map_apply hc ht, hmap]

/-- The increment band vector `bandT (s+u) x − bandT s x`. -/
theorem inner_incr_incr {s u v : ℝ} (hs : 0 ≤ s) (hu : 0 ≤ u) (huv : u ≤ v) (x : Rd d) :
    ⟪bandT (s + u) x - bandT s x, bandT (s + v) x - bandT s x⟫ = u := by
  have e : bandT (s + v) x - bandT s x =
      (bandT (s + u) x - bandT s x) + (bandT (s + v) x - bandT (s + u) x) := by abel
  have h0 : ⟪bandT (s + v) x - bandT (s + u) x, bandT (s + u) x - bandT s x⟫ = 0 := by
    rw [inner_sub_right, ConformalDimension.Chaos.inner_bandT_sub_bandT_eq_zero (by linarith)
      (by linarith) le_rfl x x, ConformalDimension.Chaos.inner_bandT_sub_bandT_eq_zero (by linarith)
      (by linarith) (by linarith) x x, sub_zero]
  rw [e, inner_add_right, real_inner_comm (bandT (s + v) x - bandT (s + u) x), h0, add_zero,
    real_inner_self_eq_norm_sq, ConformalDimension.Chaos.norm_bandT_sub_sq hs (by linarith) x]
  ring

/-- The increment path is a.s. equal, coordinatewise, to the white noise at the increment band vector. -/
theorem incrPath_ae (hW : IsWhiteNoise P W) (s : ℝ) (x : Rd d) (u : ℝ≥0) :
    (fun ω => incrPath P W s x ω u) =ᵐ[P] W (bandT (s + u) x - bandT s x) := by
  have hH := ConformalDimension.Chaos.isBandField_bandField hW
  filter_upwards [hW.sub_ae (bandT (s + u) x) (bandT s x), hH.ae_eq (s + u) x, hH.ae_eq s x]
    with ω h1 h2 h3
  rw [incrPath_apply, h1, h2, h3]

/-- **F1 (finite-dimensional form)**: `u ↦ D^{s,x}_u` is a pre-Brownian motion (`s ≥ 0`). -/
theorem isPreBrownianReal_incrPath (hW : IsWhiteNoise P W) {s : ℝ} (hs : 0 ≤ s) (x : Rd d) :
    IsPreBrownianReal (fun u ω => incrPath P W s x ω u) P := by
  have hH := ConformalDimension.Chaos.isBandField_bandField hW
  refine IsGaussianProcess.isPreBrownianReal_of_covariance ?_ (fun u => ?_) (fun u v huv => ?_)
  · exact hH.isGaussianProcess_sub hW (fun u : ℝ≥0 => (s + (u : ℝ), x)) s x
  · simp only [incrPath_apply]
    rw [integral_sub (hH.integrable hW _ x) (hH.integrable hW s x), hH.integral_eq_zero hW,
      hH.integral_eq_zero hW, sub_zero]
  · rw [HigherDimLFPP.covariance_congr_ae (incrPath_ae hW s x u) (incrPath_ae hW s x v), hW.cov_eq]
    exact inner_incr_incr hs u.2 (by exact_mod_cast huv) x

/-- **F1**: for `s ≥ 0` and every `x`, the band increment path `D^{s,x}` has the Wiener law. -/
theorem map_incrPath (hW : IsWhiteNoise P W) {s : ℝ} (hs : 0 ≤ s) (x : Rd d) :
    P.map (incrPath P W s x) = BouRabeeGwynne.realWienerLaw :=
  map_eq_realWienerLaw (measurable_incrPath s x) (isPreBrownianReal_incrPath hW hs x)

theorem measurable_neg_path : Measurable fun w : C(ℝ≥0, ℝ) => -w :=
  ContinuousMap.measurable_iff_eval.2 fun u => (continuous_eval_const u).measurable.neg

theorem measurable_neg_incrPath (s : ℝ) (x : Rd d) : Measurable fun ω => -incrPath P W s x ω :=
  measurable_neg_path.comp (measurable_incrPath s x)

/-- **F1**: `−D^{s,x}` has the Wiener law as well (`s ≥ 0`). -/
theorem map_neg_incrPath (hW : IsWhiteNoise P W) {s : ℝ} (hs : 0 ≤ s) (x : Rd d) :
    P.map (fun ω => -incrPath P W s x ω) = BouRabeeGwynne.realWienerLaw :=
  map_eq_realWienerLaw (measurable_neg_incrPath s x) (isPreBrownianReal_incrPath hW hs x).neg

end MinkowskiContent.Filtration
