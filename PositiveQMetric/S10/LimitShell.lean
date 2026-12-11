import PositiveQMetric.S10.LimitPairSrc
import PositiveQMetric.S10.LimitInverseK

/-!
# PR-SV-10 round 4: shell crossings and inverse moments of every order for the pin-free metrics

Inputs of the inverse shell moments `hmom` of `SrcMeshPinFree` and `PairSrcInputs`:

* `s10l_shellCrossOpt_ge`: the weighted shell crossing (`shellCrossOpt`, weight `e^{-ξ g}`) is at
  least `e^{-ξ S} · annulusCross` whenever `ξ g ≤ ξ S` on the shell (deterministic);
* `s10l_srcInvMoment`: for a source coupling, every inverse moment `q > 0` of the pin-free
  crossing in the unit `c_r e^{ξ H_r(z)}` (tight profile), uniformly in `z` and `r > 0`;
* `s10l_pairInvMoment`: the same for a canonical rule's pin-free metric on `srcP`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace PositiveQMetric.S14

open S11 Bridges Interfaces Assembly

attribute [local instance] epigraphBorel

/-! ## The weighted shell crossing dominates the plain crossing -/

/-- **Shell crossing lower bound**: if `ξ g ≤ ξ S` on the shell, the `e^{-ξ g}`-weighted internal
crossing of the shell is at least `e^{-ξ S}` times the annulus crossing. -/
theorem s10l_shellCrossOpt_ge {d : ℕ} (E : ExtMetric (Fin d → ℝ))
    (ξ : ℝ) (g : Space d → ℝ) (r : ℝ) (ℓ : ℕ) (v : Space d) {S : ℝ}
    (hS : ∀ x ∈ shellSet (r * rscale ℓ) ((coordEquiv d).symm v), ξ * g x ≤ ξ * S) :
    ENNReal.ofReal (Real.exp (-(ξ * S))) *
        annulusCross E ((coordEquiv d).symm v) (r * rscale ℓ) ≤
      shellCrossOpt (toSpace E) ξ g r ℓ v := by
  unfold shellCrossOpt
  split_ifs with h
  · refine le_iInf₂ fun x hx => le_iInf₂ fun y hy => ?_
    rw [ExtMetric.internal_weighted]
    have hm : 0 < Real.exp (-(ξ * S)) := Real.exp_pos _
    have hlo : ∀ u ∈ shellSet (r * rscale ℓ) ((coordEquiv d).symm v),
        (fun _ : Space d => Real.exp (-(ξ * S))) u ≤ Real.exp (-(ξ * g u)) := fun u hu =>
      Real.exp_le_exp.mpr (neg_le_neg (hS u hu))
    refine le_trans ?_ ((toSpace E).weightedDistOn_mono_weight _ hlo (x.1, y.1))
    rw [show ((x.1, y.1) : Space d × Space d) = ((x : Space d), (y : Space d)) from rfl,
      (toSpace E).weightedDistOn_const _ hm x y]
    refine mul_le_mul' le_rfl (le_trans ?_ ((toSpace E).le_internal _ (x, y)))
    change annulusCross E ((coordEquiv d).symm v) (r * rscale ℓ) ≤
      E ((coordEquiv d).symm x.1, (coordEquiv d).symm y.1)
    exact (iInf₂_le ((coordEquiv d).symm x.1) hx).trans (iInf₂_le ((coordEquiv d).symm y.1) hy)
  · exact le_top

/-! ## Inverse moments of every order for the pin-free metrics -/

variable {p : Parameters} {ε : ℕ → Scale} {I2 : S11Prop112 p ε} {I8 : S11Prop82 p ε}

/-- **Every inverse moment of the pin-free crossing of a source coupling**, tight profile. -/
theorem s10l_srcInvMoment (hd : 2 ≤ p.d) [NeZero p.d] (H : XferS11Inputs p)
    (est : UniformEstimates p) (hε : Tendsto ε atTop smallScales) (C : SrcCoupling p ε I2 I8)
    {q : ℝ} (hq : 0 < q) :
    ∃ M : ℝ≥0∞, M < ⊤ ∧ ∀ (z : Fin p.d → ℝ) (r : ℝ), 0 < r →
      AEMeasurable (fun ws => ENNReal.ofReal (s10lProfile p (ε ∘ C.φ) r *
        Real.exp (p.ξ.1 * HigherDimLQGMetric.sphereAvg (i09H1 C ws) r (coordEquiv p.d z))) /
        annulusCross (i09E1pf C ws).toExtMetric z r) (i09P1 C) ∧
      ∫⁻ ws, (ENNReal.ofReal (s10lProfile p (ε ∘ C.φ) r *
        Real.exp (p.ξ.1 * HigherDimLQGMetric.sphereAvg (i09H1 C ws) r (coordEquiv p.d z))) /
        annulusCross (i09E1pf C ws).toExtMetric z r) ^ q ∂i09P1 C ≤ M := by
  obtain ⟨M, hM, hmom⟩ := s10l_raw_cross_momentK H est hq
  obtain ⟨k₀, hCraw, heq⟩ := src_assembly_metric_ae H hε C
  have hμW : C.P.map C.noiseLim = srcNoiseLaw p.d := C.noiseLim_law
  have hpin : ∀ᵐ s ∂C.P, C.toPairing.base.hlim s = S13.srcField (srcHc p.d) (C.noiseLim s) :=
    ae_of_ae_map (C.measurable_noiseLim.prodMk measurable_id).aemeasurable
      (i09h1_eq_srcField_ae C)
  refine ⟨M, hM, fun z r hr => ?_⟩
  set x : Space p.d := coordEquiv p.d z with hx
  set c : ℝ → ℝ := s10lProfile p (ε ∘ C.φ) with hc
  let g : (ℕ → ℝ) × S11NSpace p.d I8.Core (srcModel p ε).J → ℝ≥0∞ := fun ws =>
    ENNReal.ofReal (c r * Real.exp (p.ξ.1 * HigherDimLQGMetric.sphereAvg (srcHc p.d ws.1) r x)) /
      (ENNReal.ofReal (pinScale p ws.1) *
        S13.cross (i09CloseCode C ws.2).toExtMetric x r (2 * r))
  have hpt : ∀ ws, ENNReal.ofReal (c r * Real.exp (p.ξ.1 *
      HigherDimLQGMetric.sphereAvg (i09H1 C ws) r x)) /
      annulusCross (i09E1pf C ws).toExtMetric z r = g ws := by
    intro ws
    simp only [g, i09E1pf, s10l_annulusCross_scaleR, i09E1, annulusCross_toFin _ _ hr, i09H1]
    rfl
  have hgm : Measurable g := by
    refine Measurable.div ?_ ?_
    · exact ENNReal.measurable_ofReal.comp (measurable_const.mul (Real.measurable_exp.comp
        (measurable_const.mul ((HigherDimLQGMetric.measurable_sphereAvg_left r x).comp
          ((measurable_srcHc p.d).comp measurable_fst)))))
    · exact (ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp (measurable_const.mul
        ((measurable_srcPinN p.d).comp measurable_fst)))).mul
        ((measurable_cross_of_epi (i09_close_measurable_epi C) x r (2 * r)).comp measurable_snd)
  simp only [hpt]
  refine ⟨hgm.aemeasurable, ?_⟩
  change ∫⁻ ws, g ws ^ q ∂(C.P.map fun s => (C.noiseLim s, s)) ≤ M
  rw [lintegral_map (hgm.pow_const q) (C.measurable_noiseLim.prodMk measurable_id :
    Measurable fun s => (C.noiseLim s, s))]
  have hconv0 := (s10l_srcHc_isWholeSpaceLGF p.d).ae_exists_tendsto_sphereAvgSeq hd hr x
  rw [← hμW] at hconv0
  have hconv := ae_of_ae_map C.measurable_noiseLim.aemeasurable hconv0
  refine le_trans (le_of_eq (lintegral_congr_ae ?_)) (hmom (ε ∘ C.φ) _ hCraw ⟨r, hr⟩ x)
  filter_upwards [hconv, hpin, s10l_hlim_eq_limitField_ae C, heq] with s hs1 hs2 hs3 hs4
  obtain ⟨a, ha⟩ := hs1
  change _ = (ENNReal.ofReal (s10lPUnit p (ε ∘ C.φ) r x (C.toPairing.limitField s)) /
    S13.cross ((C.toPairing.assemblyCoupling k₀).metric s).toExtMetric x r (2 * r)) ^ q
  rw [hs4, ← hs3, hs2]
  congr 1
  simp only [g, s10lPUnit, S13.srcField,
    HigherDimLQGMetric.sphereAvg_addConst_of_tendsto (by omega : 1 ≤ p.d) ha]
  set sA := HigherDimLQGMetric.sphereAvg (srcHc p.d (C.noiseLim s)) r x
  have hB : 0 < pinScale p (C.noiseLim s) := pinScale_pos p _
  have h0 : ENNReal.ofReal (pinScale p (C.noiseLim s)) ≠ 0 := (ENNReal.ofReal_pos.mpr hB).ne'
  have ht : ENNReal.ofReal (pinScale p (C.noiseLim s)) ≠ ⊤ := ENNReal.ofReal_ne_top
  have e1 : c r * Real.exp (p.ξ.1 * (sA + -S13.srcPin (srcHc p.d) (C.noiseLim s))) =
      c r * Real.exp (p.ξ.1 * sA) / pinScale p (C.noiseLim s) := by
    rw [mul_add, Real.exp_add, mul_neg, Real.exp_neg, pinScale, srcPinN, S13.srcPin]
    field_simp
  rw [e1, ENNReal.ofReal_div_of_pos hB, div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv,
    ENNReal.mul_inv (Or.inl h0) (Or.inl ht), mul_assoc]

/-- **Every inverse moment of the pin-free crossing of a canonical rule on `srcP`**, with the
rule's tight profile. -/
theorem s10l_pairInvMoment (hd : 2 ≤ p.d) [NeZero p.d] (H : XferS11Inputs p)
    (est : UniformEstimates p) {D : Rule p} (hD : Canonical p D) {q : ℝ} (hq : 0 < q) :
    ∃ M : ℝ≥0∞, M < ⊤ ∧ ∀ (z : Fin p.d → ℝ) (r : ℝ), 0 < r →
      AEMeasurable (fun ω => ENNReal.ofReal (s10lRuleProfile p D r * Real.exp (p.ξ.1 *
        HigherDimLQGMetric.sphereAvg (S11.srcH p.d ω) r (coordEquiv p.d z))) /
        annulusCross (ruleVerPF D ω).toExtMetric z r) srcP ∧
      ∫⁻ ω, (ENNReal.ofReal (s10lRuleProfile p D r * Real.exp (p.ξ.1 *
        HigherDimLQGMetric.sphereAvg (S11.srcH p.d ω) r (coordEquiv p.d z))) /
        annulusCross (ruleVerPF D ω).toExtMetric z r) ^ q ∂srcP ≤ M := by
  obtain ⟨M, hM, hmom⟩ := s10l_raw_cross_momentK H est hq
  obtain ⟨C, hC, hDC⟩ := s10lRuleSeq_spec hD
  have hBorel : Measurable fun h => epi (D h) := hD.1
  refine ⟨M, hM, fun z r hr => ?_⟩
  set x : Space p.d := coordEquiv p.d z with hx
  set c : ℝ → ℝ := s10lRuleProfile p D with hc
  set ε := s10lRuleSeq p D with hεdef
  let g : SrcΩ → ℝ≥0∞ := fun ω =>
    ENNReal.ofReal (c r * Real.exp (p.ξ.1 * HigherDimLQGMetric.sphereAvg (S11.srcH p.d ω) r x)) /
      (ENNReal.ofReal (pinFactor p (S11.srcH p.d) ω) *
        S13.cross (D (srcField p.d ω)).toExtMetric x r (2 * r))
  have hfg : (fun ω => ENNReal.ofReal (c r * Real.exp (p.ξ.1 *
      HigherDimLQGMetric.sphereAvg (S11.srcH p.d ω) r x)) /
      annulusCross (ruleVerPF D ω).toExtMetric z r) =ᵐ[srcP] g := by
    filter_upwards [ruleVer_ae H hD] with ω hω
    simp only [g, ruleVerPF, s10l_annulusCross_scaleR, hω, annulusCross_toFin _ _ hr]
    rfl
  have hcrossm : Measurable fun h : Distribution p.d =>
      S13.cross (D h).toExtMetric x r (2 * r) := measurable_cross_of_epi hBorel x r (2 * r)
  have hgm : Measurable g := by
    refine Measurable.div ?_ ?_
    · exact ENNReal.measurable_ofReal.comp (measurable_const.mul (Real.measurable_exp.comp
        (measurable_const.mul ((HigherDimLQGMetric.measurable_sphereAvg_left r x).comp
          (S11.srcH_measurable p.d)))))
    · exact (ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp (measurable_const.mul
        ((HigherDimLQGMetric.measurable_sphereAvg_left 1 0).comp (S11.srcH_measurable p.d))))).mul
        (hcrossm.comp (srcField_measurable p.d))
  refine ⟨hgm.aemeasurable.congr hfg.symm, ?_⟩
  rw [lintegral_congr_ae (hfg.mono fun ω h => by simp only at h ⊢; rw [h])]
  let F : Distribution p.d → ℝ≥0∞ := fun h =>
    ENNReal.ofReal (s10lPUnit p ε r x h) / S13.cross (D h).toExtMetric x r (2 * r)
  have hFm : Measurable F :=
    (ENNReal.measurable_ofReal.comp (measurable_s10lPUnit p ε r x)).div hcrossm
  have hconv := (s10l_srcH_isWholeSpaceLGF p.d).ae_exists_tendsto_sphereAvgSeq hd hr x
  have hgF : ∀ᵐ ω ∂srcP, g ω ^ q = F (srcField p.d ω) ^ q := by
    filter_upwards [hconv] with ω hω
    obtain ⟨a, ha⟩ := hω
    congr 1
    have hsf : srcField p.d ω = HigherDimLQGMetric.addConst (S11.srcH p.d ω)
        (-S13.srcPin (S11.srcH p.d) ω) := rfl
    simp only [g, F, s10lPUnit, hsf,
      HigherDimLQGMetric.sphereAvg_addConst_of_tendsto (by omega : 1 ≤ p.d) ha]
    rw [← hsf]
    set sA := HigherDimLQGMetric.sphereAvg (S11.srcH p.d ω) r x
    have hB : 0 < pinFactor p (S11.srcH p.d) ω := pinFactor_pos p _ ω
    have h0 : ENNReal.ofReal (pinFactor p (S11.srcH p.d) ω) ≠ 0 :=
      (ENNReal.ofReal_pos.mpr hB).ne'
    have ht : ENNReal.ofReal (pinFactor p (S11.srcH p.d) ω) ≠ ⊤ := ENNReal.ofReal_ne_top
    have hcr : s10lProfile p ε r = c r := rfl
    have e1 : c r * Real.exp (p.ξ.1 * (sA + -S13.srcPin (S11.srcH p.d) ω)) =
        c r * Real.exp (p.ξ.1 * sA) / pinFactor p (S11.srcH p.d) ω := by
      rw [mul_add, Real.exp_add, mul_neg, Real.exp_neg, pinFactor, S13.srcPin]
      field_simp
    rw [hcr, e1, ENNReal.ofReal_div_of_pos hB, div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv,
      ENNReal.mul_inv (Or.inl h0) (Or.inl ht), mul_assoc]
  rw [lintegral_congr_ae hgF]
  have hlaw1 : srcP.map (srcField p.d) = fieldLaw p := srcField_law p
  have hlaw2 : C.P.map C.field = fieldLaw p := hC.2.2.2.2.1
  have hCfm : Measurable C.field := hC.2.2.2.1
  rw [← lintegral_map (hFm.pow_const q) (srcField_measurable p.d), hlaw1, ← hlaw2,
    lintegral_map (hFm.pow_const q) hCfm]
  refine le_trans (le_of_eq (lintegral_congr_ae ?_)) (hmom ε C hC ⟨r, hr⟩ x)
  filter_upwards [hDC] with ω hω
  simp only [F]
  rw [hω]

end PositiveQMetric.S14

#print axioms PositiveQMetric.S14.s10l_shellCrossOpt_ge
#print axioms PositiveQMetric.S14.s10l_srcInvMoment
#print axioms PositiveQMetric.S14.s10l_pairInvMoment
