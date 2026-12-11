import ConformalDimension.Field.Vectors
import GMCTilings.Field.Moments
import GMCTilings.Field.TwoSidedBMGrowth

/-!
# The radial Brownian motion on the white-noise space (blueprint B §B4.2(a), ruling C11)

For a white noise `W` on `(Ω, P)`, `B_t = W(bmVec t)` (`bmVec t = −b_{0,t}` for `t ≥ 0`, `b_{t,0}` for `t < 0`) has the
finite-dimensional laws of a two-sided Brownian motion (`inner_bmVec`). Since `E|B_t − B_s|⁴ = 3|t − s|²`, the
Gaussian Kolmogorov criterion (`LQGMetric.WhiteNoise.exists_meas_continuous_modification_N` in one parameter) gives
a continuous version (`exists_bm_version`). Taming it off the full-measure measurable set of sublinear paths
vanishing at `0` gives

* `radialBM P W : Ω → C(ℝ, ℝ)` with `radialBM P W ω 0 = 0`, `Sublinear (radialBM P W ω)` and `LinGrowth` for **every** `ω`;
* `radialBM_ae`: `radialBM P W ω t = W(bmVec t)(ω)` a.s. for every `t`;
* `isBMPath_radialBM`: it is a standard two-sided Brownian motion (`GMCTilings.IsBMPath`), hence
  `map_radialBM`: its law is `GMCTilings.twoSidedWienerLaw`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped RealInnerProductSpace
open HigherDimLFPP (Rd WN IsWhiteNoise)

namespace ConformalDimension.Field

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {W : WN d → Ω → ℝ}

theorem wn_ae_zero (hW : IsWhiteNoise P W) : W 0 =ᵐ[P] 0 := by
  have h := hW.ae_eq_zero_of_norm_eq_zero ![(0 : WN d)] ![1] (by simp)
  filter_upwards [h] with ω hω
  simpa using hω

/-- **Continuous version of the radial Brownian motion** (Gaussian Kolmogorov criterion, fourth moments). -/
theorem exists_bm_version (hW : IsWhiteNoise P W) :
    ∃ Y : ℝ → Ω → ℝ, (∀ ω, Continuous fun t => Y t ω) ∧ (∀ t, Measurable (Y t)) ∧
      ∀ t, (fun ω => Y t ω) =ᵐ[P] W (bmVec t) := by
  set Z : (Fin 1 → ℝ) → Ω → ℝ := fun q => W (bmVec (q 0)) with hZ
  have hZm : ∀ q, Measurable (Z q) := fun q => hW.measurable _
  set M : ℝ := QuantumZipper.gaussianAbsMoment (2 * 2) with hM
  have hM0 : 0 ≤ M := QuantumZipper.gaussianAbsMoment_nonneg _
  have hmom : ∀ R : ℕ, ∃ K, 0 ≤ K ∧ QuantumZipper.KolmG.MomentBoundG Z P (2 * 2) 2 K R := by
    intro R
    refine ⟨M, hM0, fun q _ q' _ => ?_⟩
    have hlaw := hW.hasLaw_sub (bmVec (q 0)) (bmVec (q' 0))
    have hE := QuantumZipper.KolmG.lintegral_pow_two_mul_of_map_eq (P := P)
      ((hW.measurable _).sub (hW.measurable _)) 2 hlaw.map_eq
    simp only [Pi.sub_apply] at hE
    simp only [hZ]
    rw [hE]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [norm_bmVec_sub_sq, Real.coe_toNNReal _ (abs_nonneg _)]
    have h1 : |q 0 - q' 0| ≤ ‖q - q'‖ := by
      rw [← Real.norm_eq_abs]; exact norm_le_pi_norm (q - q') 0
    have h2 : |q 0 - q' 0| ^ 2 ≤ ‖q - q'‖ ^ (2 : ℝ) := by
      rw [Real.rpow_two]; exact pow_le_pow_left₀ (abs_nonneg _) h1 2
    calc |q 0 - q' 0| ^ 2 * M ≤ ‖q - q'‖ ^ (2 : ℝ) * M := by gcongr
      _ = M * ‖q - q'‖ ^ (2 : ℝ) := by ring
  obtain ⟨Y₀, hYc, hYm, hYZ⟩ := LQGMetric.WhiteNoise.exists_meas_continuous_modification_N
    (P := P) (Z := Z) hZm (p := 2 * 2) (by norm_num) (by norm_num) hmom
  refine ⟨fun t ω => Y₀ (fun _ => t) ω, fun ω => (hYc ω).comp (continuous_pi fun _ => continuous_id),
    fun t => hYm _, fun t => ?_⟩
  exact hYZ (fun _ => t)

/-- The continuous radial path (not yet tamed). -/
def bmPath0 (hW : IsWhiteNoise P W) (ω : Ω) : C(ℝ, ℝ) :=
  ⟨fun t => (exists_bm_version hW).choose t ω, (exists_bm_version hW).choose_spec.1 ω⟩

theorem measurable_bmPath0 (hW : IsWhiteNoise P W) : Measurable (bmPath0 hW) :=
  ContinuousMap.measurable_iff_eval.2 fun t => (exists_bm_version hW).choose_spec.2.1 t

theorem bmPath0_ae (hW : IsWhiteNoise P W) (t : ℝ) :
    (fun ω => bmPath0 hW ω t) =ᵐ[P] W (bmVec t) :=
  (exists_bm_version hW).choose_spec.2.2 t

/-- **Two-sided Brownian motion from white noise**: a measurable continuous path whose values are versions of
`W(bmVec t)` is a standard two-sided Brownian motion. -/
theorem isBMPath_of_ae (hW : IsWhiteNoise P W) {B : Ω → C(ℝ, ℝ)} (hBm : Measurable B)
    (hB : ∀ t, (fun ω => B ω t) =ᵐ[P] W (bmVec t)) : GMCTilings.IsBMPath B P := by
  have := hW.isProbabilityMeasure
  refine ⟨hBm, ?_, fun t => ?_, ?_, fun s t => ?_⟩
  · exact (hW.isGaussianProcess_comp fun t : ℝ => bmVec (d := d) t).congr fun t => (hB t).symm
  · rw [integral_congr_ae (hB t), hW.integral_eq_zero]
  · filter_upwards [hB 0, wn_ae_zero hW] with ω h1 h2
    rw [h1, bmVec_zero, h2, Pi.zero_apply]
  · rw [HigherDimLFPP.covariance_congr_ae (hB s) (hB t), hW.cov_eq, inner_bmVec]

theorem isBMPath_bmPath0 (hW : IsWhiteNoise P W) : GMCTilings.IsBMPath (bmPath0 hW) P :=
  isBMPath_of_ae hW (measurable_bmPath0 hW) (bmPath0_ae hW)

/-- The good set: sublinear paths vanishing at `0`. -/
def bmGood (hW : IsWhiteNoise P W) : Set Ω :=
  {ω | GMCTilings.Sublinear (bmPath0 hW ω) ∧ bmPath0 hW ω 0 = 0}

theorem measurableSet_bmGood (hW : IsWhiteNoise P W) : MeasurableSet (bmGood hW) :=
  (GMCTilings.measurableSet_sublinear.preimage (measurable_bmPath0 hW)).inter
    (measurableSet_eq_fun ((continuous_eval_const 0).measurable.comp (measurable_bmPath0 hW))
      measurable_const)

theorem ae_mem_bmGood (hW : IsWhiteNoise P W) : ∀ᵐ ω ∂P, ω ∈ bmGood hW := by
  filter_upwards [(isBMPath_bmPath0 hW).ae_sublinear, (isBMPath_bmPath0 hW).zero] with ω h1 h2
  exact ⟨h1, h2⟩

/-- **The radial Brownian motion** `B` of (3.2) (a continuous path for every `ω`; the zero path off a null set). -/
def radialBM (P : Measure Ω) (W : WN d → Ω → ℝ) (ω : Ω) : C(ℝ, ℝ) := by
  classical
  exact if hW : IsWhiteNoise P W then (bmGood hW).indicator (bmPath0 hW) ω else 0

theorem radialBM_eq (hW : IsWhiteNoise P W) (ω : Ω) :
    radialBM P W ω = (bmGood hW).indicator (bmPath0 hW) ω := by
  simp only [radialBM, hW, dite_true]

theorem radialBM_of_not (hW : ¬ IsWhiteNoise P W) (ω : Ω) : radialBM P W ω = 0 := by
  simp only [radialBM, hW, dite_false]

theorem measurable_radialBM (hW : IsWhiteNoise P W) : Measurable (radialBM P W) := by
  have e : radialBM P W = (bmGood hW).indicator (bmPath0 hW) := funext fun ω => radialBM_eq hW ω
  rw [e]
  exact (measurable_bmPath0 hW).indicator (measurableSet_bmGood hW)

theorem radialBM_ae_eq (hW : IsWhiteNoise P W) : ∀ᵐ ω ∂P, radialBM P W ω = bmPath0 hW ω := by
  filter_upwards [ae_mem_bmGood hW] with ω hω
  rw [radialBM_eq, indicator_of_mem hω]

/-- `B_t = W(bmVec t)` almost surely, for every `t`. -/
theorem radialBM_ae (hW : IsWhiteNoise P W) (t : ℝ) :
    (fun ω => radialBM P W ω t) =ᵐ[P] W (bmVec t) := by
  filter_upwards [radialBM_ae_eq hW, bmPath0_ae hW t] with ω h1 h2
  rw [h1, h2]

/-- **`B_{-t} = H_t(0)`** for `t ≥ 0` (blueprint C, requirement B-i): `B_{-t} = W(k_{e^{-t},1,0})` a.s., the band field
`H_{e^{-t},1}` of HigherDimLFPP at `0`. -/
theorem radialBM_neg_ae (hW : IsWhiteNoise P W) {t : ℝ} (ht : 0 ≤ t) :
    (fun ω => radialBM P W ω (-t)) =ᵐ[P]
      W (HigherDimLFPP.bandVec (HigherDimLQGMetric.kappa0 d) (Real.exp (-t)) 1 0) := by
  rw [← bmVec_neg ht]
  exact radialBM_ae hW (-t)

/-- **The radial Brownian motion is a standard two-sided Brownian motion.** -/
theorem isBMPath_radialBM (hW : IsWhiteNoise P W) : GMCTilings.IsBMPath (radialBM P W) P :=
  isBMPath_of_ae hW (measurable_radialBM hW) (radialBM_ae hW)

/-- **The law of the radial Brownian motion is the two-sided Wiener law.** -/
theorem map_radialBM (hW : IsWhiteNoise P W) : P.map (radialBM P W) = GMCTilings.twoSidedWienerLaw := by
  have h := (isBMPath_radialBM hW).map_eq GMCTilings.isBMPath_id
  simpa using h

theorem sublinear_zero_path : GMCTilings.Sublinear ((0 : C(ℝ, ℝ)) : ℝ → ℝ) := by
  simp only [GMCTilings.Sublinear, ContinuousMap.coe_zero, Pi.zero_apply, zero_div]
  exact ⟨tendsto_const_nhds, tendsto_const_nhds⟩

theorem radialBM_sublinear (P : Measure Ω) (W : WN d → Ω → ℝ) (ω : Ω) :
    GMCTilings.Sublinear (radialBM P W ω) := by
  by_cases hW : IsWhiteNoise P W
  · rw [radialBM_eq hW]
    by_cases hω : ω ∈ bmGood hW
    · rw [indicator_of_mem hω]; exact hω.1
    · rw [indicator_of_notMem hω]; exact sublinear_zero_path
  · rw [radialBM_of_not hW]; exact sublinear_zero_path

theorem radialBM_zero (P : Measure Ω) (W : WN d → Ω → ℝ) (ω : Ω) : radialBM P W ω 0 = 0 := by
  by_cases hW : IsWhiteNoise P W
  · rw [radialBM_eq hW]
    by_cases hω : ω ∈ bmGood hW
    · rw [indicator_of_mem hω]; exact hω.2
    · rw [indicator_of_notMem hω]; rfl
  · rw [radialBM_of_not hW]; rfl

/-- A continuous sublinear path has linear growth. -/
theorem linGrowth_of_sublinear {f : C(ℝ, ℝ)} (hf : GMCTilings.Sublinear f) : LinGrowth f := by
  obtain ⟨K, hK⟩ := (GMCTilings.sublinear_iff f).1 hf 0
  set R : ℝ := max (K : ℝ) 1 with hR
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := -R) (b := R)).exists_bound_of_continuousOn
    f.continuous.continuousOn
  refine ⟨max M 1, fun t => ?_⟩
  by_cases ht : |t| ≤ R
  · have h1 := hM t (abs_le.1 ht |> fun h => ⟨h.1, h.2⟩)
    rw [Real.norm_eq_abs] at h1
    nlinarith [le_max_left M 1, le_max_right M 1, abs_nonneg t, abs_nonneg (f t)]
  · push Not at ht
    have h1 := hK t ((le_max_left _ _).trans ht.le) ((le_max_right _ _).trans ht.le)
    simp only [Nat.cast_zero, zero_add, div_one] at h1
    nlinarith [le_max_left M 1, le_max_right M 1, abs_nonneg t]

theorem linGrowth_radialBM (P : Measure Ω) (W : WN d → Ω → ℝ) (ω : Ω) :
    LinGrowth (radialBM P W ω) :=
  linGrowth_of_sublinear (radialBM_sublinear P W ω)

end ConformalDimension.Field
