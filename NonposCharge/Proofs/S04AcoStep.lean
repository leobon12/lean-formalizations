import NonposCharge.Proofs.S04AcoBase
import NonposCharge.Proofs.S03Rat

/-!
# Lemma 4.2 (`lem:Acomp`), second part: adding and removing scales

* `momNorm_insDist_le`: `‖D_{(r,t)}‖_p ≤ 2^{ξ²(t-s)/2} ‖D_{(r,s)}‖_p` for `r ≤ s ≤ t` (Jensen for each fixed `H_{r,s}`; no choice of a path).
* `le_momNorm_insDist`: `‖D_{(r,t)}‖_p ≥ c ‖D_{(s,t)}‖_p`, if `|H_{r,s}| ≤ M` on `U` with probability at least `1/2`.
* `exists_sup_bound`: such an `M` for the fields `H_{0,s}`, `s ≤ T`, and a cube of radius `R`, uniformly in the center.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology Set
open PositiveQMetric HigherDimLQGMetric
open HigherDimLFPP.DGZ (cbox obox)
open scoped NNReal ENNReal

namespace NonposCharge.Proofs

variable {d : ℕ}

/-- Jensen's inequality for `x ↦ x^p`, `0 < p < 1`. -/
theorem lintegral_rpow_le_rpow_lintegral {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → ℝ≥0∞}
    (hX : Measurable X) {p : ℝ} (h0 : 0 < p) (h1 : p < 1) : ∫⁻ ω, X ω ^ p ∂P ≤ (∫⁻ ω, X ω ∂P) ^ p := by
  have hc : (1 / p).HolderConjugate (1 / p).conjExponent := Real.HolderConjugate.conjExponent (by rw [lt_div_iff₀ h0]; linarith)
  have h := ENNReal.lintegral_mul_le_Lp_mul_Lq P hc (hX.pow_const p).aemeasurable (aemeasurable_const (b := (1 : ℝ≥0∞)))
  simpa [← ENNReal.rpow_mul, mul_inv_cancel₀ h0.ne'] using h

/-- Lower bound for a norm by a constant on an event of probability at least `1/2`. -/
theorem le_momNorm_of_event {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → ℝ≥0∞} {p : ℝ} (hp : 0 < p) {E : Set Ω}
    (hE : MeasurableSet E) (hPE : ENNReal.ofReal (1 / 2) ≤ P E) {c : ℝ≥0∞} (h : ∀ ω ∈ E, c ≤ X ω) :
    ENNReal.ofReal (1 / 2) ^ (1 / p) * c ≤ momNorm P p X := by
  have h1 : ENNReal.ofReal (1 / 2) * c ^ p ≤ ∫⁻ ω, X ω ^ p ∂P := calc
    _ ≤ P E * c ^ p := by gcongr
    _ = ∫⁻ _ in E, c ^ p ∂P := by rw [setLIntegral_const, mul_comm]
    _ ≤ ∫⁻ ω in E, X ω ^ p ∂P := setLIntegral_mono' hE fun ω hω => ENNReal.rpow_le_rpow (h ω hω) hp.le
    _ ≤ _ := setLIntegral_le_lintegral _ _
  have h2 := ENNReal.rpow_le_rpow h1 (by positivity : 0 ≤ 1 / p)
  rwa [ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul, mul_one_div_cancel hp.ne', ENNReal.rpow_one] at h2

theorem momNorm_mono {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X Y : Ω → ℝ≥0∞} {p : ℝ} (hp : 0 < p)
    (h : ∀ ω, X ω ≤ Y ω) : momNorm P p X ≤ momNorm P p Y :=
  ENNReal.rpow_le_rpow (lintegral_mono fun ω => ENNReal.rpow_le_rpow (h ω) hp.le) (by positivity)

/-- The distance is increasing in the field. -/
theorem weightedDistanceIn_mono {ξ : ℝ} (hξ : 0 ≤ ξ) {f g : Space d → ℝ} (h : ∀ z, f z ≤ g z) (U : Set (Space d)) (x y : Space d) :
    weightedDistanceIn ξ f U x y ≤ weightedDistanceIn ξ g U x y := by
  refine iInf_mono fun γ => ?_
  refine lintegral_mono fun s => ENNReal.ofReal_le_ofReal ?_
  exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (h _) hξ)) (norm_nonneg _)

section
variable [NeZero d] {K : NoiseKernel d} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- **Adding scales.** -/
theorem momNorm_insDist_le (hd : 3 ≤ d) (S : Setup K P) {ξ : ℝ} (hξ : 0 < ξ) (hβ : 0 ≤ betaPar d ξ) {r s t : ℝ} (hrs : r ≤ s)
    (hst : s ≤ t) {U : Set (Space d)} (hU : OpenOrConvex U) {x y : Space d} (hx : x ∈ U) (hy : y ∈ U) :
    momNorm P (pPar ξ) (insDist S ξ r t U x y) ≤
      ENNReal.ofReal ((2 : ℝ) ^ (ξ ^ 2 * (t - s) / 2)) * momNorm P (pPar ξ) (insDist S ξ r s U x y) := by
  have := S.isProbabilityMeasure
  have hp := pPar_pos hξ
  have hp1 : pPar ξ < 1 := (pPar_le ξ).trans_lt (by norm_num)
  set c := ENNReal.ofReal ((2 : ℝ) ^ (ξ ^ 2 * (t - s) / 2)) with hc
  have hrt := hrs.trans hst
  let G : C(Space d, ℝ) → ℝ≥0∞ := fun f => weightedDistanceIn ξ (fun z => f z - insertion S ξ r t x y z) U x y
  have hG : Measurable G := measurable_dist_sub hd hξ hU (continuous_insertion S ξ hrt x y) hx hy
  let F : C(Space d, ℝ) × C(Space d, ℝ) → ℝ≥0∞ := fun q => G (q.1 + q.2) ^ pPar ξ
  have hF : Measurable F := (hG.comp (continuous_fst.add continuous_snd).measurable).pow_const _
  have hX := S.measurable_bandC r s
  have hY := S.measurable_bandC s t
  have h1 : ∫⁻ ω, insDist S ξ r t U x y ω ^ pPar ξ ∂P = ∫⁻ ω, F (S.bandC r s ω, S.bandC s t ω) ∂P := by
    refine lintegral_congr_ae ?_
    filter_upwards [ae_band_add S hrs hst] with ω h
    have e : (fun z => S.H r t z ω) = ((S.bandC r s ω + S.bandC s t ω : C(Space d, ℝ)) : Space d → ℝ) := funext fun z => by
      rw [ContinuousMap.add_apply, S.bandC_apply hrs, S.bandC_apply hst, ← h z]
    have e' : ∀ z, S.H r t z ω = (S.bandC r s ω + S.bandC s t ω : C(Space d, ℝ)) z := fun z => congrFun e z
    simp only [F, G, insDist, e']
  have h2 : ∫⁻ ω, F (S.bandC r s ω, S.bandC s t ω) ∂P = ∫⁻ ω, ∫⁻ ω', F (S.bandC r s ω, S.bandC s t ω') ∂P ∂P := by
    have hpr := (indepFun_iff_map_prod_eq_prod_map_map hX.aemeasurable hY.aemeasurable).1 (indepFun_bandC S hrs hst)
    rw [← lintegral_map (f := F) hF (hX.prodMk hY), hpr, lintegral_prod _ hF.aemeasurable, lintegral_map hF.lintegral_prod_right' hX]
    exact lintegral_congr fun ω => lintegral_map (hF.comp measurable_prodMk_left) hY
  have h3 : ∫⁻ ω, insDist S ξ r t U x y ω ^ pPar ξ ∂P ≤ c ^ pPar ξ * ∫⁻ ω, insDist S ξ r s U x y ω ^ pPar ξ ∂P := by
    rw [h1, h2, ← lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg hp.le ENNReal.ofReal_ne_top)]
    refine lintegral_mono fun ω => ?_
    have hm : Measurable fun ω' => G (S.bandC r s ω + S.bandC s t ω') :=
      hG.comp ((continuous_const.add continuous_id).measurable.comp hY)
    refine (lintegral_rpow_le_rpow_lintegral hm hp hp1).trans ?_
    rw [← ENNReal.mul_rpow_of_nonneg _ _ hp.le]
    refine ENNReal.rpow_le_rpow ?_ hp.le
    have hf : Continuous fun z => S.H r s z ω - insertion S ξ r s x y z :=
      (S.continuous_H hrs ω).sub (continuous_insertion S ξ hrs x y)
    have h := lintegral_setDistance_add_le S ξ hst hf U {x} {y}
    simp only [weightedSetDistanceIn_singleton] at h
    refine le_trans (lintegral_mono fun ω' => weightedDistanceIn_mono hξ.le (fun z => ?_) U x y) h
    have h4 := insertion_add S ξ hrs hst x y z
    have h5 := insertion_nonneg S hβ hst x y z
    rw [ContinuousMap.add_apply, S.bandC_apply hrs, S.bandC_apply hst]
    linarith
  have h4 := ENNReal.rpow_le_rpow h3 (by positivity : 0 ≤ 1 / pPar ξ)
  rwa [ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul, mul_one_div_cancel hp.ne', ENNReal.rpow_one] at h4

/-- **Removing scales.** -/
theorem le_momNorm_insDist (hd : 3 ≤ d) (S : Setup K P) {ξ : ℝ} (hξ : 0 < ξ) (hβ : 0 ≤ betaPar d ξ) {r s t : ℝ} (hrs : r ≤ s)
    (hst : s ≤ t) {U : Set (Space d)} (hU : OpenOrConvex U) {x y : Space d} (hx : x ∈ U) (hy : y ∈ U) {M : ℝ}
    (hM : ENNReal.ofReal (1 / 2) ≤ P {ω | ∀ z ∈ U, |S.H r s z ω| ≤ M}) :
    ENNReal.ofReal (1 / 2) ^ (1 / pPar ξ) * momNorm P (pPar ξ) (insDist S ξ s t U x y) ≤
      ENNReal.ofReal (Real.exp (ξ * (M + 2 * betaPar d ξ * ((s - r) * Real.log 2)))) *
        momNorm P (pPar ξ) (insDist S ξ r t U x y) := by
  have hp := pPar_pos hξ
  have hrt := hrs.trans hst
  set M' := M + 2 * betaPar d ξ * ((s - r) * Real.log 2) with hM'
  set c := ENNReal.ofReal (Real.exp (ξ * M')) with hc
  let G : C(Space d, ℝ) → ℝ≥0∞ := fun f => weightedDistanceIn ξ (fun z => f z - insertion S ξ s t x y z) U x y ^ pPar ξ
  have hG : Measurable G := (measurable_dist_sub hd hξ hU (continuous_insertion S ξ hst x y) hx hy).pow_const _
  let E : Set C(Space d, ℝ) := {f | ∀ z ∈ U, |f z| ≤ M}
  have hE : MeasurableSet E := by
    have : E = ⋂ z ∈ U, {f : C(Space d, ℝ) | |f z| ≤ M} := by ext f; simp [E]
    rw [this]
    exact (isClosed_biInter fun z _ => isClosed_le (continuous_eval_const z).abs continuous_const).measurableSet
  have hX := S.measurable_bandC r s
  have hY := S.measurable_bandC s t
  have hind := ((indepFun_bandC S hrs hst).comp (measurable_one.indicator hE : Measurable (E.indicator (1 : C(Space d, ℝ) → ℝ≥0∞))) hG)
  have h1 := lintegral_mul_eq_lintegral_mul_lintegral_of_indepFun'' ((measurable_one.indicator hE).comp hX).aemeasurable
    (hG.comp hY).aemeasurable hind
  have h2 : ∫⁻ ω, (E.indicator (1 : C(Space d, ℝ) → ℝ≥0∞) ∘ S.bandC r s) ω ∂P = P {ω | ∀ z ∈ U, |S.H r s z ω| ≤ M} := by
    have : (E.indicator (1 : C(Space d, ℝ) → ℝ≥0∞) ∘ S.bandC r s) = (S.bandC r s ⁻¹' E).indicator 1 := rfl
    rw [this, lintegral_indicator_one (hX hE)]
    congr 1; ext ω
    simp only [E, mem_preimage, mem_ofPred_eq, S.bandC_apply hrs]
  have h3 : ∫⁻ ω, (G ∘ S.bandC s t) ω ∂P = ∫⁻ ω, insDist S ξ s t U x y ω ^ pPar ξ ∂P :=
    lintegral_congr fun ω => by simp only [Function.comp_apply, G, insDist, S.bandC_apply hst]
  rw [h2, h3] at h1
  have h4 : ENNReal.ofReal (1 / 2) * ∫⁻ ω, insDist S ξ s t U x y ω ^ pPar ξ ∂P ≤
      c ^ pPar ξ * ∫⁻ ω, insDist S ξ r t U x y ω ^ pPar ξ ∂P := by
    refine (mul_le_mul_left hM _).trans ?_
    rw [← h1, ← lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg hp.le ENNReal.ofReal_ne_top)]
    refine lintegral_mono_ae ?_
    filter_upwards [ae_band_add S hrs hst] with ω h
    by_cases hω : S.bandC r s ω ∈ E
    · rw [Function.comp_apply, indicator_of_mem hω, Pi.one_apply, one_mul, ← ENNReal.mul_rpow_of_nonneg _ _ hp.le]
      refine ENNReal.rpow_le_rpow ?_ hp.le
      have h5 := weightedSetDistanceIn_le_of_abs_le hξ.le (U := U) (M := M') (f := fun z => S.bandC s t ω z - insertion S ξ s t x y z)
        (g := fun z => S.H r t z ω - insertion S ξ r t x y z) (fun z hz => ?_) {x} {y}
      · simp only [weightedSetDistanceIn_singleton] at h5
        exact h5
      · have h6 := insertion_add S ξ hrs hst x y z
        have h7 := insertion_nonneg S hβ hrs x y z
        have h8 := insertion_le S hβ hrs x y z
        have h9 := abs_le.1 (hω z hz)
        rw [S.bandC_apply hrs] at h9
        rw [S.bandC_apply hst, h z, abs_le]
        constructor <;> linarith
    · rw [Function.comp_apply, indicator_of_notMem hω, zero_mul]; exact zero_le
  have h5 := ENNReal.rpow_le_rpow h4 (by positivity : 0 ≤ 1 / pPar ξ)
  rwa [ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul,
    mul_one_div_cancel hp.ne', ENNReal.rpow_one] at h5

/-- A bound for `|H_{0,s}|` on a cube which holds with probability at least `1/2`, uniformly in `s ≤ T`, in the center and in the setup. -/
theorem exists_sup_bound (K : NoiseKernel d) {T R : ℝ} (hR : 0 ≤ R) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} (S : Setup K P) (s : ℝ), 0 ≤ s → s ≤ T → ∀ x₀ : Space d,
      ENNReal.ofReal (1 / 2) ≤ P {ω | ∀ z ∈ cbox x₀ R, |S.H 0 s z ω| ≤ M} := by
  obtain ⟨C, hC, h⟩ := sharp_field_exp_sup_abs K.2 hR one_pos
  set B := Real.exp (C * (T * Real.log 2 + 1)) with hB
  have hl2 := Real.log_pos one_lt_two
  refine ⟨max 0 (Real.log (2 * B)), le_max_left _ _, fun {Ω _ P} S s hs hsT x₀ => ?_⟩
  have := S.isProbabilityMeasure
  have hb := S.band_le hs
  rw [neg_zero, Real.rpow_zero] at hb
  obtain ⟨hint, hle⟩ := h S.whiteNoise (scale_pos (-s)) (Real.rpow_le_one_of_one_le_of_nonpos one_le_two (by linarith)) hb x₀
  have hlog : Real.log (1 / (2 : ℝ) ^ (-s)) = s * Real.log 2 := by
    rw [one_div, Real.log_inv, Real.log_rpow two_pos]; ring
  rw [hlog] at hle
  have hle' : ∫ ω, Real.exp (1 * (⨆ z : HigherDimLFPP.Osc.box x₀ R, |S.H 0 s z ω|)) ∂P ≤ B :=
    hle.trans (Real.exp_le_exp.2 (by nlinarith [mul_le_mul_of_nonneg_right hsT hl2.le]))
  have hBp : 0 < B := Real.exp_pos _
  have hmk := mul_meas_ge_le_integral_of_nonneg (μ := P) (ae_of_all _ fun ω => (Real.exp_pos _).le) hint (2 * B)
  have hbad : P.real {ω | 2 * B ≤ Real.exp (1 * (⨆ z : HigherDimLFPP.Osc.box x₀ R, |S.H 0 s z ω|))} ≤ 1 / 2 := by
    nlinarith
  set Z := {ω | 2 * B ≤ Real.exp (1 * (⨆ z : HigherDimLFPP.Osc.box x₀ R, |S.H 0 s z ω|))} with hZ
  have hcompl : 1 / 2 ≤ P.real Zᶜ := by
    have h1 : 1 ≤ P.real Z + P.real Zᶜ := by
      have h2 := measureReal_union_le (μ := P) Z Zᶜ
      rwa [union_compl_self, probReal_univ] at h2
    linarith
  refine (ENNReal.ofReal_le_ofReal hcompl).trans ?_
  rw [Measure.real, ENNReal.ofReal_toReal (measure_ne_top _ _)]
  refine measure_mono fun ω hω z hz => ?_
  have hsup := HigherDimLFPP.Conc.abs_le_iSup_abs_of_isCompact (HigherDimLFPP.Osc.isCompact_box x₀ R) (S.continuous_H hs ω) hz
  have h3 : Real.exp (1 * (⨆ z : HigherDimLFPP.Osc.box x₀ R, |S.H 0 s z ω|)) < 2 * B := not_le.1 hω
  rw [one_mul] at h3
  exact (hsup.trans ((Real.le_log_iff_exp_le (by positivity)).2 h3.le)).trans (le_max_right _ _)

end

end NonposCharge.Proofs
