import GMCTilings.GMC.Exist

/-!
# Logarithmic insertions: `H - a log|· - z|`

For `f = -a log|· - z|` with `θ = βa ≥ 0` and `θ + β² < 1`, the weights `w_δ = β f^{(δ)}` satisfy `IsWeight`, so the limit of `μ^δ_{H+f,β}` exists almost surely on all of `ℝ^d`, for **every**
`z` (T1 Proposition 1.I(c) and the shift rule of T3 Lemma 4.D ask for almost every `z`, then transfer by the recentring law).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Filter Topology Set Metric
open scoped ENNReal

namespace GMCTilings

open HigherDimLQGMetric
open HigherDimLFPP (Rd)

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {h : Ω → DistRd d}

theorem locallyIntegrable_comp_sub {f : Rd d → ℝ} (hf : LocallyIntegrable f) (z : Rd d) :
    LocallyIntegrable fun x => f (x - z) := by
  rw [locallyIntegrable_iff]
  intro K hK
  obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall (0 : Rd d)
  have hI := (hf.integrableOn_isCompact (isCompact_closedBall (0 : Rd d) (R + ‖z‖))).integrable_indicator
    measurableSet_closedBall
  have h2 := hI.comp_sub_right z
  refine (h2.integrableOn (s := K)).congr_fun (fun x hx => ?_) hK.measurableSet
  have hmem : x - z ∈ closedBall (0 : Rd d) (R + ‖z‖) := by
    rw [mem_closedBall_zero_iff]
    have h3 := hR hx
    rw [mem_closedBall_zero_iff] at h3
    have := norm_sub_le x z
    linarith
  simp only [indicator_of_mem hmem]

/-- `f(x) = -a log|x - z|`. -/
noncomputable def logIns (a : ℝ) (z x : Rd d) : ℝ := -(a * Real.log ‖x - z‖)

theorem measurable_logIns (a : ℝ) (z : Rd d) : Measurable (logIns a z) := by
  unfold logIns
  fun_prop

theorem locallyIntegrable_logIns (hd : 1 ≤ d) (a : ℝ) (z : Rd d) : LocallyIntegrable (logIns a z) := by
  have h1 := locallyIntegrable_comp_sub (markov_locallyIntegrable_log_norm hd) z
  have e : logIns a z = -(a • fun x => Real.log ‖x - z‖) := by
    funext x
    simp [logIns, smul_eq_mul]
  rw [e]
  exact (h1.smul a).neg

theorem continuousOn_logIns (a : ℝ) (z : Rd d) : ContinuousOn (logIns a z) {z}ᶜ := by
  unfold logIns
  refine ((continuousOn_const.mul ?_).neg)
  refine ContinuousOn.log (by fun_prop) fun x hx => ?_
  exact norm_ne_zero_iff.2 (sub_ne_zero.2 hx)

theorem mollFun_logIns (a : ℝ) (z : Rd d) (δ : ℝ) (x : Rd d) :
    mollFun (logIns a z) δ x = a * markovLogPot (mollTest δ x) z := by
  unfold mollFun logIns markovLogPot
  rw [← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  simp only [norm_sub_rev z y]
  ring

theorem markovLogPot_mollDiff (hd : 1 ≤ d) (s t : ℝ) (x u : Rd d) :
    markovLogPot (mollDiff s t x) u = markovLogPot (mollTest s x) u - markovLogPot (mollTest t x) u := by
  unfold markovLogPot
  rw [← integral_sub (integrable_mul_log hd _ u) (integrable_mul_log hd _ u)]
  refine integral_congr_ae (ae_of_all _ fun v => ?_)
  simp only [mollDiff_apply]
  ring

/-- The weights of a logarithmic insertion. -/
noncomputable def insW (β a : ℝ) (z : Rd d) (δ : ℝ) (x : Rd d) : ℝ := β * mollFun (logIns a z) δ x

theorem isWeight_insW (hd : 1 ≤ d) {β a R₀ δ₀ : ℝ} (hθ : 0 ≤ β * a) (z : Rd d) :
    IsWeight (insW β a z) R₀ δ₀ (β * a * cPotDiff d) (fun t x => β * a * cPotDiff d / (‖x - z‖ + t))
      (fun x => β * a * cPotDiff d / ‖x - z‖) (fun x => Real.exp (β * a * cPotUp d) * rz (β * a) (x - z)) {z} where
  diff := by
    intro t s x ht hts hst _ _
    have hst0 : 0 ≤ s - t := by linarith
    unfold insW
    rw [mollFun_logIns, mollFun_logIns]
    have e : β * (a * markovLogPot (mollTest s x) z) - β * (a * markovLogPot (mollTest t x) z) =
        β * a * markovLogPot (mollDiff s t x) z := by
      rw [markovLogPot_mollDiff hd]
      ring
    rw [e, abs_mul, abs_of_nonneg hθ]
    have h1 := abs_pot_mollDiff_le hd ht hts hst x z
    rw [norm_sub_rev z x] at h1
    calc β * a * |markovLogPot (mollDiff s t x) z| ≤ β * a * (cPotDiff d * (s - t) / (‖x - z‖ + t)) :=
          mul_le_mul_of_nonneg_left h1 hθ
      _ = _ := by ring
  g_nonneg := by
    intro t x ht _ _
    have := cPotDiff_nonneg d
    positivity
  g_mul := by
    intro t x ht _ _
    have hc : 0 ≤ β * a * cPotDiff d := mul_nonneg hθ (cPotDiff_nonneg d)
    have hden : 0 < ‖x - z‖ + t := by positivity
    rw [mul_div_assoc', div_le_iff₀ hden]
    have : t ≤ ‖x - z‖ + t := by linarith [norm_nonneg (x - z)]
    nlinarith
  g_le := by
    intro t x ht _ _ hx
    have hc : 0 ≤ β * a * cPotDiff d := mul_nonneg hθ (cPotDiff_nonneg d)
    have hr : 0 < ‖x - z‖ := norm_pos_iff.2 (sub_ne_zero.2 hx)
    exact div_le_div_of_nonneg_left hc hr (by linarith)
  exp_le := by
    intro t x ht _ _ hx
    have hr : 0 < ‖x - z‖ := norm_pos_iff.2 (sub_ne_zero.2 hx)
    unfold insW
    rw [mollFun_logIns]
    have h1 := markovLogPot_mollTest_le hd ht x z
    rw [norm_sub_rev z x] at h1
    have hm : 0 < max ‖x - z‖ t := lt_max_of_lt_right ht
    have h2 : -Real.log (max ‖x - z‖ t) ≤ -Real.log ‖x - z‖ := by
      have := Real.log_le_log hr (le_max_left ‖x - z‖ t)
      linarith
    have h3 : β * (a * markovLogPot (mollTest t x) z) ≤ β * a * cPotUp d + (Real.log ‖x - z‖) * (-(β * a)) := by
      have h4 := mul_le_mul_of_nonneg_left (h1.trans (add_le_add_left h2 _)) hθ
      nlinarith
    calc Real.exp (β * (a * markovLogPot (mollTest t x) z))
        ≤ Real.exp (β * a * cPotUp d + (Real.log ‖x - z‖) * (-(β * a))) := Real.exp_le_exp.2 h3
      _ = _ := by
          rw [Real.exp_add]
          unfold rz
          rw [Real.rpow_def_of_pos hr]

theorem ae_ne_of_singleton (hd : 1 ≤ d) (z : Rd d) : volume ({z} : Set (Rd d)) = 0 := by
  have : Nontrivial (Rd d) := by
    have : NeZero d := ⟨by omega⟩
    infer_instance
  exact measure_singleton z

/-- The integrability of the dominating function of an insertion. -/
theorem integrable_phiDom_insW (hd : 3 ≤ d) {β a R : ℝ} (hθ : 0 ≤ β * a) (hβ : β ^ 2 + β * a < 1) {z : Rd d} (hz : ‖z‖ ≤ R) :
    Integrable ((closedBall (0 : Rd d) R ×ˢ closedBall (0 : Rd d) R).indicator
      (phiDom β (fun x => β * a * cPotDiff d / ‖x - z‖) (fun x => Real.exp (β * a * cPotUp d) * rz (β * a) (x - z)))) := by
  have hd1 : 1 ≤ d := by omega
  have hdR : (3 : ℝ) ≤ d := by exact_mod_cast hd
  have hβ0 : 0 ≤ β ^ 2 := sq_nonneg β
  set θ := β * a with hθdef
  set c := θ * cPotDiff d with hc
  set C := Real.exp (θ * cPotUp d) with hC
  have i1 := integrable_triKer (d := d) (α₁ := θ) (α₂ := θ) (α₃ := β ^ 2 + 2) (R := R) hd1 hθ (by positivity)
    (by linarith) (by linarith) hz
  have i2 := integrable_triKer' (d := d) (α₁ := θ + 2) (α₂ := θ) (α₃ := β ^ 2) (R := R) hd1 hθ hβ0
    (by linarith) (by linarith) hz
  have i3 := integrable_triKer (d := d) (α₁ := θ) (α₂ := θ + 2) (α₃ := β ^ 2) (R := R) hd1 hθ hβ0
    (by linarith) (by linarith) hz
  have hsum := ((i1.add (i2.const_mul (c ^ 2))).add (i3.const_mul (c ^ 2))).const_mul (C ^ 2)
  refine hsum.congr ?_
  filter_upwards [ae_fst_ne_snd hd1, ae_fst_notMem (ae_ne_of_singleton hd1 z), ae_snd_notMem (ae_ne_of_singleton hd1 z)]
    with p hp h1 h2
  have hr : 0 < ‖p.1 - p.2‖ := norm_pos_iff.2 (sub_ne_zero.2 hp)
  have hrx : 0 < ‖p.1 - z‖ := norm_pos_iff.2 (sub_ne_zero.2 h1)
  have hry : 0 < ‖p.2 - z‖ := norm_pos_iff.2 (sub_ne_zero.2 h2)
  simp only [Pi.add_apply, triKer]
  by_cases hm : p ∈ closedBall (0 : Rd d) R ×ˢ closedBall (0 : Rd d) R
  · simp only [indicator_of_mem hm]
    unfold phiDom rz
    rw [neg_add θ 2, Real.rpow_add hrx, Real.rpow_add hry, neg_add (β ^ 2) 2, Real.rpow_add hr,
      Real.rpow_neg hr.le 2, Real.rpow_neg hrx.le 2, Real.rpow_neg hry.le 2]
    simp only [Real.rpow_two]
    field_simp
  · simp only [indicator_of_notMem hm]
    simp

/-- `μ^δ_{h+f}(φ) = μ^δ_h(φ e^{βf^{(δ)}})`. -/
theorem gmcInt_add_distOfFun (β : ℝ) (h : DistRd d) {f : Rd d → ℝ} (hf : LocallyIntegrable f) (δ : ℝ) (φ : Rd d → ℝ) :
    gmcInt β (h + distOfFun f) δ φ = gmcInt β h δ (fun x => φ x * Real.exp (β * mollFun f δ x)) := by
  unfold gmcInt
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  simp only
  rw [gmcDens_add_distOfFun β h hf]
  ring

theorem continuousOn_insW (hd : 1 ≤ d) (β a : ℝ) (z : Rd d) :
    ContinuousOn (fun p : ℝ × Rd d => insW β a z p.1 p.2) (Ioi 0 ×ˢ univ) := by
  have hf := locallyIntegrable_logIns hd a z
  have h1 := continuousOn_mollField (distOfFun (logIns a z))
  have e : (fun p : ℝ × Rd d => insW β a z p.1 p.2) = fun p => β * mollField (distOfFun (logIns a z)) p.1 p.2 := by
    funext p
    unfold insW mollField mollFun
    rw [distOfFun_apply hf]
  rw [e]
  exact continuousOn_const.mul h1

/-- **The insertion:** `μ^δ_{H - a log|·-z|, β}` converges a.s. through all `δ`, with an `L²` rate. -/
theorem IsCovField.exists_tendsto_gmcInt_insW (hd : 3 ≤ d) (hh : IsCovField h P) {β a : ℝ} (hθ : 0 ≤ β * a)
    (hβ : β ^ 2 + β * a < 1) (z : Rd d) {φ : Rd d → ℝ} (hφ : Continuous φ) (hφc : HasCompactSupport φ) :
    ∃ A : ℝ, 0 < A ∧
      (∀ᵐ ω ∂P, ∃ L, Tendsto (fun δ => gmcInt β (h ω + distOfFun (logIns a z)) δ φ) (𝓝[>] 0) (𝓝 L)) ∧
      ∀ L : Ω → ℝ, (∀ᵐ ω ∂P, Tendsto (fun δ => gmcInt β (h ω + distOfFun (logIns a z)) δ φ) (𝓝[>] 0) (𝓝 (L ω))) →
        ∀ δ, 0 < δ → δ ≤ 1 →
          eLpNorm (fun ω => gmcInt β (h ω + distOfFun (logIns a z)) δ φ - L ω) 2 P ≤ ENNReal.ofReal (A * δ) := by
  have hd1 : 1 ≤ d := by omega
  obtain ⟨R₀, hR₀⟩ := hφc.isCompact.isBounded.subset_closedBall (0 : Rd d)
  set R := max (max R₀ ‖z‖) 0 with hR
  have hsub : tsupport φ ⊆ closedBall 0 R :=
    hR₀.trans (closedBall_subset_closedBall ((le_max_left _ _).trans (le_max_left _ _)))
  have hz : ‖z‖ ≤ R := (le_max_right _ _).trans (le_max_left _ _)
  have hf := locallyIntegrable_logIns hd1 a z
  have := hh.ae_exists_tendsto_weight hd β (isWeight_insW (δ₀ := 1) (R₀ := R) hd1 hθ z) one_pos le_rfl
    (ae_ne_of_singleton hd1 z) (continuousOn_insW hd1 β a z) hφ hφc hsub (integrable_phiDom_insW hd hθ hβ hz)
  simpa only [gmcInt_add_distOfFun β _ hf, insW] using this

/-- **Proposition 1.I(c), existence**, for every `z`. -/
theorem IsCovField.ae_exists_isGMCLimit_insW (hd : 3 ≤ d) (hh : IsCovField h P) {β a : ℝ} (hθ : 0 ≤ β * a)
    (hβ : β ^ 2 + β * a < 1) (z : Rd d) : ∀ᵐ ω ∂P, ∃ μ, IsGMCLimit β (h ω + distOfFun (logIns a z)) μ :=
  GMCTilings.ae_exists_isGMCLimit fun _ hf hfc => (hh.exists_tendsto_gmcInt_insW hd hθ hβ z hf hfc).choose_spec.2.1

end GMCTilings
