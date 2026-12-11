import LBMHigherDim.Spectral.Estimates2.Scale

/-!
# Lemma 5.18 (packet LBM-SPEC3; blueprint L3, Lemma 5.18 (corrected), `d ≥ 3`)

For the canonical field `g ∼ normLGFLaw d`, `µ̄ = specGMC d γ β g`, `ϰ = 2 + α²/2 − αβ`, `χ̄ = (d−2)/ϰ`: a.s., for every
`χ ∈ [0, χ̄)`, `m_χ(0) = ∞` (`specLowerBoundStatement`). The proof follows the blueprint:
* `lowInt t g = E_{0,0,t}[ψ_χ(F̄_t)1{F̄_t ≤ 1}] p_t(0,0)` is jointly measurable in `(t, g)` (`measurable_lowInt`);
* Step 2: `P(Φ_n(h) < 1/(n+1)) → 0`, `Φ_n(g) = E_{0,0,1}[ψ_χ(F̄^g_1)1{F̄^g_1 ≤ n}]` (`exists_cutMoment_lt`);
  Chebyshev for `h_{√t}(0)` (F6; `measure_lt_abs_sphereAvg_le`);
* per `t`: on `{Φ_n(h^{[t]}) ≥ s, |h_{√t}(0)| ≤ η log(1/t)}`, `lowInt t ≥ s (2π)^{−d/2} t^{−e}` (`measure_lowInt_lt_le`);
* the good-set argument (`SpecEst2.ae_setLIntegral_Ioc_eq_top`) and Step 0 (monotonicity in `χ`).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal

namespace LBMHigherDim

open BouRabeeGwynne ParameterizedWalk HigherDimLQGMetric
open HigherDimLFPP (Rd)

variable {d : ℕ} {γ : ℝ}

namespace SpecEst2

/-- `(t, g, ω) ↦ F̄^g_t(ω)` for the cut-off family `(µ̄^g)_cut` (`= µ̄^g` a.s.). -/
noncomputable def clockFam (d : ℕ) (γ β : ℝ) (q : ℝ≥0 × (DistRd d × BrownianPath d)) : ℝ≥0∞ :=
  pcafClock (locFinCut (specGMC d γ β) q.2.1) q.2.2 q.1

theorem measurable_clockFam (d : ℕ) (γ β : ℝ) : Measurable (clockFam d γ β) :=
  measurable_pcafClock_locFinCut_uncurry (measurable_specGMC d γ β)

/-- `E_{0,0,t}[ψ_χ(F̄_t) 1{F̄_t ≤ 1}] p_t(0,0)` for the cut-off family `(µ̄^g)_cut` (`= µ̄^g` a.s.). -/
noncomputable def lowInt (d : ℕ) (γ β χ : ℝ) (t : ℝ) (g : DistRd d) : ℝ≥0∞ :=
  (∫⁻ ω, psiCut χ 1 (clockFam d γ β (t.toNNReal, (g, ω))) ∂(bridge 0 0 t.toNNReal)) *
    ENNReal.ofReal (heat t (0 : Euc d) 0)

/-- `Φ_M(g) = E_{0,0,1}[ψ_χ(F̄^g_1) 1{F̄^g_1 ≤ M}]` (blueprint's `Φ_M`, Lemma 5.18 Step 1). -/
noncomputable def cutMoment (d : ℕ) (γ β χ M : ℝ) (g : DistRd d) : ℝ≥0∞ :=
  ∫⁻ ω, psiCut χ M (pcafClock (locFinCut (specGMC d γ β) g) ω 1) ∂(bridge 0 0 1)

theorem measurable_lowInt (d : ℕ) (γ β χ : ℝ) : Measurable (Function.uncurry (lowInt d γ β χ)) := by
  have h2 : Measurable fun q : (ℝ≥0 × DistRd d) × BrownianPath d =>
      ((q.1.1, (q.1.2, q.2)) : ℝ≥0 × (DistRd d × BrownianPath d)) :=
    (measurable_fst.comp measurable_fst).prodMk ((measurable_snd.comp measurable_fst).prodMk measurable_snd)
  have hF0 := (measurable_psiCut χ 1).comp ((measurable_clockFam d γ β).comp h2)
  have hF : Measurable fun q : (ℝ≥0 × DistRd d) × BrownianPath d =>
      psiCut χ 1 (clockFam d γ β (q.1.1, (q.1.2, q.2))) := hF0
  have hB : Measurable fun p : ℝ≥0 × DistRd d =>
      ∫⁻ ω, psiCut χ 1 (clockFam d γ β (p.1, (p.2, ω))) ∂(bridge 0 0 p.1) :=
    measurable_lintegral_bridge_param (F := fun p ω => psiCut χ 1 (clockFam d γ β (p.1, (p.2, ω)))) (0 : Euc d) 0 hF
  have h3 : Measurable fun p : ℝ × DistRd d => ((p.1.toNNReal, p.2) : ℝ≥0 × DistRd d) :=
    measurable_fst.real_toNNReal.prodMk measurable_snd
  have hz : Measurable fun p : ℝ × DistRd d => ((p.1, (0 : Euc d), (0 : Euc d)) : ℝ × Euc d × Euc d) :=
    measurable_fst.prodMk measurable_const
  have hheat0 := Measurable.comp (g := fun p : ℝ × Euc d × Euc d => heat p.1 p.2.1 p.2.2)
    (f := fun p : ℝ × DistRd d => ((p.1, (0 : Euc d), (0 : Euc d)) : ℝ × Euc d × Euc d)) measurable_heat_uncurry₃ hz
  have hheat : Measurable fun p : ℝ × DistRd d => ENNReal.ofReal (heat p.1 (0 : Euc d) 0) :=
    hheat0.ennreal_ofReal
  have hB3 := hB.comp h3
  exact hB3.mul hheat

theorem measurable_cutMoment (d : ℕ) (γ β χ M : ℝ) : Measurable (cutMoment d γ β χ M) :=
  ((measurable_psiCut χ M).comp (measurable_pcafClock_locFinCut (measurable_specGMC d γ β) 1)).lintegral_prod_right'

theorem psiCut_mono_right (χ : ℝ) {M M' : ℝ} (h : M ≤ M') (u : ℝ≥0∞) : psiCut χ M u ≤ psiCut χ M' u := by
  unfold psiCut
  exact indicator_le_indicator_of_subset (fun v (hv : v ≤ ENNReal.ofReal M) =>
    (show v ≤ ENNReal.ofReal M' from hv.trans (ENNReal.ofReal_le_ofReal h))) (fun _ => zero_le) u

theorem cutMoment_mono (d : ℕ) (γ β χ : ℝ) {M M' : ℝ} (h : M ≤ M') (g : DistRd d) :
    cutMoment d γ β χ M g ≤ cutMoment d γ β χ M' g :=
  lintegral_mono fun _ => psiCut_mono_right χ h _

/-- **Step 2 of Lemma 5.18** (blueprint L3): for every `ε > 0` there is `n` with `P(Φ_n(h) < 1/(n+1)) ≤ ε`
(`Φ_n ↑` in `n`, and `Φ_n(h) > 0` for some `n` whenever `µ̄^h` is admissible). -/
theorem exists_cutMoment_lt (hγ : Subcritical d γ)
    (hL1 : (d : ℝ) ≤ GMCTilings.alpha d γ ^ 2 → CanonL1PhaseInput.{0} d (GMCTilings.alpha d γ)) {β : ℝ}
    (hβ : β < GMCTilings.coupling d γ) (χ : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ n : ℕ, normLGFLaw d {g | cutMoment d γ β χ n g < ENNReal.ofReal (1 / (n + 1))} ≤ ENNReal.ofReal ε := by
  have hd := hγ.two_le
  have hP := (normLGFLaw_spec d hd).1
  have hA4 := originBallBoundInput hd hL1 hγ.alpha_pos hγ.alpha_lt_sqrt
  have hB3 := gmcStrictMonoInput hγ hL1
  have hadm := ae_isAdmissible_specGMC hγ hL1 hA4 hB3 hβ
  set A : ℕ → Set (DistRd d) := fun n => {g | cutMoment d γ β χ n g < ENNReal.ofReal (1 / (n + 1))} with hA
  have hAm : ∀ n, MeasurableSet (A n) := fun n => measurableSet_lt (measurable_cutMoment d γ β χ n) measurable_const
  have hanti : Antitone A := by
    intro n m hnm g hg
    simp only [hA, mem_ofPred_eq] at hg ⊢
    refine lt_of_le_of_lt (cutMoment_mono d γ β χ (by exact_mod_cast hnm) g) (hg.trans_le ?_)
    refine ENNReal.ofReal_le_ofReal (one_div_le_one_div_of_le (by positivity) ?_)
    have : (n : ℝ) ≤ m := by exact_mod_cast hnm
    linarith
  have hnull : normLGFLaw d (⋂ n, A n) = 0 := by
    refine measure_mono_null (fun g hg => ?_) (ae_iff.1 hadm)
    simp only [mem_iInter, hA, mem_ofPred_eq] at hg
    simp only [mem_ofPred_eq]
    intro hg'
    have := hg'.1.1
    obtain ⟨n, hn⟩ := exists_lintegral_psiCut_ne_zero hd hg' χ
    apply hn
    have h0 : cutMoment d γ β χ n g = 0 := by
      refine le_antisymm ?_ zero_le
      have ht : Tendsto (fun m : ℕ => ENNReal.ofReal (1 / ((m : ℝ) + 1))) atTop (𝓝 0) := by
        have := ENNReal.tendsto_ofReal (tendsto_one_div_add_atTop_nhds_zero_nat)
        rwa [ENNReal.ofReal_zero] at this
      refine ge_of_tendsto ht (eventually_atTop.2 ⟨n, fun m hm => ?_⟩)
      exact (cutMoment_mono d γ β χ (by exact_mod_cast hm) g).trans (hg m).le
    rw [cutMoment, locFinCut_of_isLocallyFinite this] at h0
    exact h0
  have ht := tendsto_measure_iInter_atTop (μ := normLGFLaw d) (fun n => (hAm n).nullMeasurableSet) hanti
    ⟨0, measure_ne_top _ _⟩
  rw [hnull] at ht
  obtain ⟨n, hn⟩ := ((tendsto_order.1 ht).2 _ (ENNReal.ofReal_pos.2 hε)).exists
  exact ⟨n, hn.le⟩

/-- **F6 and Chebyshev** at scales `c ≤ 1`: `P(a < |h_c(0)|) ≤ (log(1/c) + V_d)/a²`. -/
theorem measure_lt_abs_sphereAvg_le (hd : 2 ≤ d) {c : ℝ} (hc : 0 < c) (hc1 : c ≤ 1) {a : ℝ} (ha : 0 < a) :
    normLGFLaw d {g | a < |sphereAvg g c 0|} ≤
      ENNReal.ofReal ((-Real.log c + (2 ^ d + 2 * (2 ^ d + Real.log 2) + |sphEnergy d|)) / a ^ 2) := by
  have hP := (normLGFLaw_spec d hd).1
  have hh := isNormalizedLGF_normLGFLaw hd
  have hG := (hh.isGaussianProcess_sphereAvg hd hc).hasGaussianLaw_eval (0 : Rd d)
  have hX : MemLp (fun g : DistRd d => sphereAvg g c 0) 2 (normLGFLaw d) := hG.memLp_two
  have hmean : ∫ g, sphereAvg g c 0 ∂(normLGFLaw d) = 0 := hh.integral_sphereAvg hd hc 0
  have hcheb := meas_ge_le_variance_div_sq hX ha
  rw [hmean] at hcheb
  simp only [sub_zero] at hcheb
  refine (measure_mono fun g (hg : a < |sphereAvg g c 0|) => (show a ≤ |sphereAvg g c 0| from hg.le)).trans
    (hcheb.trans (ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right ?_ (sq_nonneg a))))
  have := variance_sphereAvg_le hd hh hc hc1 (0 : Rd d)
  simpa using this

/-- **Lemma 5.18 at a fixed time** (blueprint L3, Steps 1–3): with `L = log(1/t)` and `log(n+1) ≤ (ϰ/2 − αη)L`,
`P(lowInt t < s (2π)^{−d/2} e^{eL}) ≤ P(Φ_n(h) < s) + P(ηL < |h_{√t}(0)|)`, `e = d/2 − χ(ϰ/2 + αη)`. -/
theorem measure_lowInt_lt_le (hγ : Subcritical d γ)
    (hL1 : (d : ℝ) ≤ GMCTilings.alpha d γ ^ 2 → CanonL1PhaseInput.{0} d (GMCTilings.alpha d γ)) {β : ℝ}
    (hβ : β < GMCTilings.coupling d γ) {χ η : ℝ} (hχ : 0 ≤ χ) (n : ℕ) {s : ℝ} (hs : 0 < s)
    {t : ℝ} (ht : 0 < t) (ht1 : t < 1)
    (hL : Real.log (n + 1) ≤ (specKappa (GMCTilings.alpha d γ) β / 2 - GMCTilings.alpha d γ * η) * (-Real.log t)) :
    normLGFLaw d {g | lowInt d γ β χ t g < ENNReal.ofReal (s * (2 * Real.pi) ^ (-(d : ℝ) / 2) *
        Real.exp ((d / 2 - χ * (specKappa (GMCTilings.alpha d γ) β / 2 + GMCTilings.alpha d γ * η)) *
          (-Real.log t)))} ≤
      normLGFLaw d {g | cutMoment d γ β χ n g < ENNReal.ofReal s} +
        normLGFLaw d {g | η * (-Real.log t) < |sphereAvg g (Real.sqrt t) 0|} := by
  have hd := hγ.two_le
  have hP := (normLGFLaw_spec d hd).1
  set α := GMCTilings.alpha d γ with hα
  set κ := specKappa α β with hκ
  have hαpos : 0 < α := hγ.alpha_pos
  set L : ℝ := -Real.log t with hLdef
  have hLpos : 0 < L := by rw [hLdef, neg_pos]; exact Real.log_neg ht ht1
  set c : ℝ≥0 := (Real.sqrt t).toNNReal with hcdef
  have hcR : (c : ℝ) = Real.sqrt t := Real.coe_toNNReal _ (Real.sqrt_nonneg t)
  have hcpos : 0 < c := by rw [← NNReal.coe_pos, hcR]; exact Real.sqrt_pos.2 ht
  have hc2 : c ^ 2 * 1 = t.toNNReal := by
    ext; push_cast; rw [hcR, Real.sq_sqrt ht.le, Real.coe_toNNReal t ht.le, mul_one]
  have hA4 := originBallBoundInput hd hL1 hγ.alpha_pos hγ.alpha_lt_sqrt
  have hB3 := gmcStrictMonoInput hγ hL1
  have hadm := ae_isAdmissible_specGMC hγ hL1 hA4 hB3 hβ
  have hadmZ := ae_originZoom hd (show (0 : ℝ) < c from hcpos) hadm
  have hsc := ae_scaleMeasure_specGMC hγ hL1 β hcpos
  set R : ℝ := s * (2 * Real.pi) ^ (-(d : ℝ) / 2) * Real.exp ((d / 2 - χ * (κ / 2 + α * η)) * L) with hR
  set A : Set (DistRd d) := {g | cutMoment d γ β χ n g < ENNReal.ofReal s} with hAdef
  set B : Set (DistRd d) := {g | η * L < |sphereAvg g (Real.sqrt t) 0|} with hBdef
  have hAm : MeasurableSet A := measurableSet_lt (measurable_cutMoment d γ β χ n) measurable_const
  have hsub : {g | lowInt d γ β χ t g < ENNReal.ofReal R} ≤ᵐ[normLGFLaw d] (originZoom c ⁻¹' A) ∪ B := by
    filter_upwards [hadm, hadmZ, hsc] with g hg hgZ hgs hlt
    change lowInt d γ β χ t g < ENNReal.ofReal R at hlt
    by_contra hcon
    simp only [mem_union, mem_preimage, hAdef, hBdef, mem_ofPred_eq, not_or, not_lt] at hcon
    obtain ⟨h1, h2⟩ := hcon
    refine absurd hlt (not_lt.2 ?_)
    have := hg.1.1
    have := hgZ.1.1
    set lam := zoomFactor α β c g with hlam
    have hlampos : 0 < lam := zoomFactor_pos α β (show (0 : ℝ) < c from hcpos) g
    set h0 := sphereAvg g (Real.sqrt t) 0 with hh0
    have hlog : Real.log lam = -(κ / 2) * L + α * h0 := by
      rw [hlam, zoomFactor, hcR, Real.log_mul (Real.rpow_pos_of_pos (Real.sqrt_pos.2 ht) _).ne' (Real.exp_pos _).ne',
        Real.log_exp, Real.log_rpow (Real.sqrt_pos.2 ht), Real.log_sqrt ht.le, hLdef]
      ring
    have hh0 := abs_le.1 h2
    have hlam_up : lam * (n + 1) ≤ 1 := by
      have hαh := mul_le_mul_of_nonneg_left hh0.2 hαpos.le
      have hl : Real.log lam ≤ -Real.log (n + 1) := by rw [hlog]; nlinarith
      have := Real.exp_le_exp.2 hl
      rw [Real.exp_log hlampos, Real.exp_neg, Real.exp_log (by positivity)] at this
      calc lam * (n + 1) ≤ (n + 1 : ℝ)⁻¹ * (n + 1) := mul_le_mul_of_nonneg_right this (by positivity)
        _ = 1 := inv_mul_cancel₀ (by positivity)
    have hlam1 : lam ≤ 1 := by nlinarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
    have hlamn : lam * n ≤ 1 := by nlinarith
    have hlam_low : Real.exp (-(χ * (κ / 2 + α * η)) * L) ≤ lam ^ χ := by
      rw [Real.rpow_def_of_pos hlampos, hlog]
      have := mul_nonneg hχ (mul_nonneg hαpos.le (by linarith [hh0.1] : 0 ≤ h0 + η * L))
      exact Real.exp_le_exp.2 (by nlinarith)
    -- the bridge expectation
    have hE : ENNReal.ofReal (lam ^ χ) * cutMoment d γ β χ n (originZoom c g) ≤
        ∫⁻ ω, psiCut χ 1 (clockFam d γ β (t.toNNReal, (g, ω))) ∂(bridge 0 0 t.toNNReal) := by
      have e1 : ∀ ω, clockFam d γ β (t.toNNReal, (g, ω)) = pcafClock (specGMC d γ β g) ω (c ^ 2 * 1) := fun ω => by
        rw [clockFam, hc2, locFinCut_of_isLocallyFinite hg.1.1]
      simp_rw [e1]
      rw [← hc2, lintegral_bridge_scale hd hg hgZ hcpos hlampos hgs (measurable_psiCut χ 1), cutMoment,
        locFinCut_of_isLocallyFinite hgZ.1.1, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      exact lintegral_mono fun ω => psiCut_smul_ge (Nat.cast_nonneg n) hlampos hlam1 hlamn _
    have hheat : ENNReal.ofReal ((2 * Real.pi) ^ (-(d : ℝ) / 2) * Real.exp (d / 2 * L)) ≤
        ENNReal.ofReal (heat t (0 : Euc d) 0) := by
      refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
      rw [heat_self, Real.mul_rpow (by positivity) ht.le, Real.rpow_def_of_pos ht, hLdef]
      congr 2; ring
    have hR' : ENNReal.ofReal R = ENNReal.ofReal (Real.exp (-(χ * (κ / 2 + α * η)) * L)) * ENNReal.ofReal s *
        ENNReal.ofReal ((2 * Real.pi) ^ (-(d : ℝ) / 2) * Real.exp (d / 2 * L)) := by
      rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← ENNReal.ofReal_mul (by positivity), hR]
      congr 1
      have : Real.exp ((d / 2 - χ * (κ / 2 + α * η)) * L) = Real.exp (-(χ * (κ / 2 + α * η)) * L) *
          Real.exp (d / 2 * L) := by rw [← Real.exp_add]; congr 1; ring
      rw [this]; ring
    rw [hR', lowInt]
    refine mul_le_mul' (le_trans (mul_le_mul' (ENNReal.ofReal_le_ofReal hlam_low) h1) hE) hheat
  have hzA : normLGFLaw d (originZoom c ⁻¹' A) = normLGFLaw d A := by
    rw [← Measure.map_apply (measurable_originZoom c) hAm, map_originZoom hd (show (0 : ℝ) < c from hcpos)]
  calc normLGFLaw d {g | lowInt d γ β χ t g < ENNReal.ofReal R} ≤ normLGFLaw d ((originZoom c ⁻¹' A) ∪ B) :=
        measure_mono_ae hsub
    _ ≤ normLGFLaw d (originZoom c ⁻¹' A) + normLGFLaw d B := measure_union_le _ _
    _ = normLGFLaw d A + normLGFLaw d B := by rw [hzA]

/-- **Lemma 5.18 for one `χ`** (blueprint L3, Steps 1–3; `d ≥ 3`, `0 ≤ χ`, `χϰ < d − 2`): a.s.
`∫_0^1 E_{0,0,t}[ψ_χ(F̄_t)1{F̄_t ≤ 1}] p_t(0,0) dt = ∞`. -/
theorem ae_lintegral_lowInt_eq_top (hγ : Subcritical d γ)
    (hL1 : (d : ℝ) ≤ GMCTilings.alpha d γ ^ 2 → CanonL1PhaseInput.{0} d (GMCTilings.alpha d γ)) {β : ℝ}
    (hβ : β < GMCTilings.coupling d γ) {χ : ℝ} (hχ0 : 0 ≤ χ)
    (hχ : χ * specKappa (GMCTilings.alpha d γ) β < d - 2) :
    ∀ᵐ g ∂(normLGFLaw d), ∫⁻ t in Ioc (0 : ℝ) 1, lowInt d γ β χ t g = ⊤ := by
  have hd := hγ.two_le
  have hP := (normLGFLaw_spec d hd).1
  set α := GMCTilings.alpha d γ with hα
  set κ := specKappa α β with hκdef
  have hκ : 0 < κ := specKappa_pos hγ hβ
  have hαpos : 0 < α := hγ.alpha_pos
  set g₀ : ℝ := d / 2 - 1 - χ * κ / 2 with hg₀
  have hg₀pos : 0 < g₀ := by rw [hg₀]; linarith
  set η : ℝ := min (κ / (4 * α)) (g₀ / (2 * (χ * α + 1))) with hηdef
  have hηpos : 0 < η := lt_min (by positivity) (by positivity)
  have hη1 : η ≤ κ / (4 * α) := min_le_left _ _
  have hη2 : η ≤ g₀ / (2 * (χ * α + 1)) := min_le_right _ _
  have hκη : κ / 4 ≤ κ / 2 - α * η := by
    have : α * η ≤ κ / 4 := by
      calc α * η ≤ α * (κ / (4 * α)) := mul_le_mul_of_nonneg_left hη1 hαpos.le
        _ = κ / 4 := by field_simp
    linarith
  set e : ℝ := d / 2 - χ * (κ / 2 + α * η) with he
  have he1 : 1 < e := by
    have hχα : 0 ≤ χ * α := mul_nonneg hχ0 hαpos.le
    have h2 : χ * α * (g₀ / (2 * (χ * α + 1))) ≤ g₀ / 2 := by
      rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith
    have h1 : χ * α * η ≤ g₀ / 2 := (mul_le_mul_of_nonneg_left hη2 hχα).trans h2
    rw [he]; nlinarith
  refine ae_setLIntegral_Ioc_eq_top (measurable_lowInt d γ β χ) he1 fun ε hε => ?_
  obtain ⟨n, hn⟩ := exists_cutMoment_lt hγ hL1 hβ χ (half_pos hε)
  set V : ℝ := 2 ^ d + 2 * (2 ^ d + Real.log 2) + |sphEnergy d| with hV
  set L₀ : ℝ := max 1 (max (Real.log (n + 1) / (κ / 4)) ((1 / 2 + |V|) / (η ^ 2 * (ε / 2)))) with hL₀
  refine ⟨1 / (n + 1) * (2 * Real.pi) ^ (-(d : ℝ) / 2), by positivity, Real.exp (-L₀), Real.exp_pos _,
    fun t ht => ?_⟩
  have ht0 : 0 < t := ht.1
  have hL₀1 : 1 ≤ L₀ := le_max_left _ _
  have hLt : L₀ < -Real.log t := by
    have := Real.log_lt_log ht0 ht.2; rw [Real.log_exp] at this; linarith
  have ht1 : t < 1 := ht.2.trans_le (by rw [← Real.exp_zero]; exact Real.exp_le_exp.2 (by linarith))
  set L : ℝ := -Real.log t with hLdef
  have hL1' : 1 < L := by linarith
  have hLn : Real.log (n + 1) ≤ (κ / 2 - α * η) * L := by
    have h1 : Real.log (n + 1) / (κ / 4) ≤ L₀ := (le_max_left _ _).trans (le_max_right _ _)
    have h2 : Real.log (n + 1) ≤ κ / 4 * L₀ := by
      rwa [div_le_iff₀ (by positivity), mul_comm] at h1
    have h3 : κ / 4 * L₀ ≤ (κ / 2 - α * η) * L :=
      mul_le_mul hκη hLt.le (by linarith) (by linarith)
    linarith
  have hmain := measure_lowInt_lt_le hγ hL1 hβ hχ0 n (s := 1 / (n + 1)) (by positivity) ht0 ht1 hLn
  have hpow : t ^ (-e) = Real.exp ((d / 2 - χ * (κ / 2 + α * η)) * (-Real.log t)) := by
    rw [Real.rpow_def_of_pos ht0, he]; congr 1; ring
  rw [mul_assoc (1 / ((n : ℝ) + 1)), ← mul_assoc, hpow]
  refine hmain.trans ?_
  have hcheb := measure_lt_abs_sphereAvg_le hd (Real.sqrt_pos.2 ht0)
    ((Real.sqrt_le_sqrt ht1.le).trans_eq Real.sqrt_one) (mul_pos hηpos (by linarith : (0 : ℝ) < L))
  have hcb : (-Real.log (Real.sqrt t) + V) / (η * L) ^ 2 ≤ ε / 2 := by
    rw [Real.log_sqrt ht0.le, div_le_iff₀ (by positivity)]
    have h1 : (1 / 2 + |V|) / (η ^ 2 * (ε / 2)) ≤ L₀ := (le_max_right _ _).trans (le_max_right _ _)
    have h2 : 1 / 2 + |V| ≤ L₀ * (η ^ 2 * (ε / 2)) := by rwa [div_le_iff₀ (by positivity)] at h1
    have h3 : L₀ * (η ^ 2 * (ε / 2)) ≤ L * (η ^ 2 * (ε / 2)) :=
      mul_le_mul_of_nonneg_right hLt.le (by positivity)
    have h4 : V ≤ |V| * L := (le_abs_self V).trans (le_mul_of_one_le_right (abs_nonneg V) hL1'.le)
    have h5 : -(Real.log t / 2) = L / 2 := by rw [hLdef]; ring
    rw [h5]
    nlinarith
  calc normLGFLaw d {g | cutMoment d γ β χ n g < ENNReal.ofReal (1 / (n + 1))} +
        normLGFLaw d {g | η * L < |sphereAvg g (Real.sqrt t) 0|}
      ≤ ENNReal.ofReal (ε / 2) + ENNReal.ofReal (ε / 2) :=
        add_le_add hn (hcheb.trans (ENNReal.ofReal_le_ofReal hcb))
    _ = ENNReal.ofReal ε := by rw [← ENNReal.ofReal_add (by positivity) (by positivity)]; congr 1; ring

/-- `ψ_χ'(u)1{u ≤ 1} ≤ ψ_χ(u)` for `0 ≤ χ ≤ χ'` (Step 0: monotonicity in `χ`). -/
theorem psiCut_le_psiChi {χ χ' : ℝ} (hχ : 0 ≤ χ) (hχχ' : χ ≤ χ') (u : ℝ≥0∞) :
    psiCut χ' 1 u ≤ psiChi χ u.toReal := by
  unfold psiCut
  by_cases hu : u ≤ ENNReal.ofReal 1
  · rw [indicator_of_mem (show u ∈ {v : ℝ≥0∞ | v ≤ ENNReal.ofReal 1} from hu)]
    have hy1 : u.toReal ≤ 1 := ENNReal.toReal_le_of_le_ofReal zero_le_one hu
    refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le)
    exact Real.rpow_le_rpow_of_exponent_ge' ENNReal.toReal_nonneg hy1 hχ hχχ'
  · rw [indicator_of_notMem (show u ∉ {v : ℝ≥0∞ | v ≤ ENNReal.ofReal 1} from hu)]
    exact zero_le

/-- `∫_0^1 lowInt_χ' ≤ m_χ(0)` for `0 ≤ χ ≤ χ'` and `µ̄^g` locally finite. -/
theorem lintegral_lowInt_le_specMoment {β χ χ' : ℝ} (hχ : 0 ≤ χ) (hχχ' : χ ≤ χ') {g : DistRd d}
    (hg : IsLocallyFiniteMeasure (specGMC d γ β g)) :
    ∫⁻ t in Ioc (0 : ℝ) 1, lowInt d γ β χ' t g ≤ specMoment (specGMC d γ β g) χ 0 0 := by
  unfold specMoment psiKernel
  refine le_trans ?_ (lintegral_mono_set (Ioc_subset_Ioi_self (a := (1 : ℝ)) (b := 0)))
  refine lintegral_mono fun t => ?_
  unfold lowInt
  refine mul_le_mul' (lintegral_mono fun ω => ?_) le_rfl
  rw [clockFam, locFinCut_of_isLocallyFinite hg]
  exact psiCut_le_psiChi hχ hχχ' _

end SpecEst2

/-- **Lemma 5.18** (blueprint L3, corrected; `d ≥ 3`): SPEC2's `SpecLowerBoundStatement` holds: a.s., for every
`χ ∈ [0, χ̄)`, `m_χ(0) = ∞` (one null set for all `χ`, by Step 0). -/
theorem specLowerBoundStatement_holds (hγ : Subcritical d γ)
    (hL1 : (d : ℝ) ≤ GMCTilings.alpha d γ ^ 2 → CanonL1PhaseInput.{0} d (GMCTilings.alpha d γ)) :
    SpecLowerBoundStatement d γ := by
  intro hd3 β hβ
  have hd := hγ.two_le
  set α := GMCTilings.alpha d γ with hα
  set κ := specKappa α β with hκdef
  have hκ : 0 < κ := specKappa_pos hγ hβ
  have hκeq : (2 + α ^ 2 / 2 - α * β) = κ := rfl
  have hd3' : (3 : ℝ) ≤ d := by exact_mod_cast hd3
  set χb : ℝ := ((d : ℝ) - 2) / κ with hχb
  have hχbpos : 0 < χb := div_pos (by linarith) hκ
  set χs : ℕ → ℝ := fun k => χb - χb / (k + 2) with hχs
  have hχs0 : ∀ k : ℕ, 0 ≤ χs k := fun k => by
    have : χb / (k + 2) ≤ χb := div_le_self hχbpos.le (by linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)])
    simp only [hχs]; linarith
  have hχsκ : ∀ k : ℕ, χs k * κ < d - 2 := fun k => by
    have h1 : 0 < χb / (k + 2) := by positivity
    have h2 : χs k < χb := by simp only [hχs]; linarith
    calc χs k * κ < χb * κ := mul_lt_mul_of_pos_right h2 hκ
      _ = d - 2 := by rw [hχb]; field_simp
  have hA4 := originBallBoundInput hd hL1 hγ.alpha_pos hγ.alpha_lt_sqrt
  filter_upwards [ae_all_iff.2 fun k => SpecEst2.ae_lintegral_lowInt_eq_top hγ hL1 hβ (hχs0 k) (hχsκ k),
    ae_isKatoPB_specGMC hγ hL1 hA4 hβ] with g hlow hg
  intro χ hχ
  rw [hκeq] at hχ
  obtain ⟨hχ0, hχlt⟩ := hχ
  have hδ : 0 < χb - χ := by linarith
  obtain ⟨k, hk⟩ := exists_nat_gt (χb / (χb - χ))
  have hkχ : χ ≤ χs k := by
    have h1 : χb < k * (χb - χ) := by rwa [div_lt_iff₀ hδ] at hk
    have h2 : χb / (k + 2) < χb - χ := by
      rw [div_lt_iff₀ (by positivity)]
      nlinarith
    simp only [hχs]; linarith
  have := hg.1.1
  exact top_unique ((hlow k).symm.le.trans (SpecEst2.lintegral_lowInt_le_specMoment hχ0 hkχ this))

end LBMHigherDim
