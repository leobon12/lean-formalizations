import PositiveQMetric.S10.LimitPinFree
import PositiveQMetric.S10.LimitProfileEta
import PositiveQMetric.S14.BridgedPairSrc

/-!
# PR-SV-10 round 4: Theorem 11.1(1),(3) for canonical rules on the source model

`PairSrcInputs p D E cD cE` (PR-SV-14, ASM-5's field 4) asks for profiles `cD`, `cE` with (13.2)
(`hprofE`) and the relative bound `hprofR`, and for Theorem 11.1(3)'s first inverse moment of the
pin-free metric `ruleVerPF D = D(H)` (`H = S11.srcH`, the pre-pinned field) in the unit
`cD_r e^{ξ H_r(z)}`, at every scale (`hinv`).

The profile of a canonical rule `D` is the tight profile `s10lRuleProfile p D` of
`S10/LimitProfile.lean` along the cutoff sequence of the coupled limit that `Canonical p D`
provides (`s10lRuleSeq`). Then:

* `s10l_pairHinv`: `PairSrcInputs.hinv` for `cD = s10lRuleProfile p D` (the moment depends only on
  the law of the field, so it passes from the coupled limit to `srcP`; the pin cancels);
* `s10l_ruleProfile_pos`, `s10l_ruleProfile_ratio` (`hprofE` at `Q = Q p`), and
  `s10l_ruleProfile_rel` (`hprofR` at any `τ > 0`).
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace PositiveQMetric.S14

open S11 Bridges Interfaces Assembly

attribute [local instance] epigraphBorel

variable {p : Parameters}

open Classical in
/-- The cutoff sequence of the coupled limit realizing a canonical rule. -/
def s10lRuleSeq (p : Parameters) (D : Rule p) : ℕ → Scale :=
  if h : Canonical p D then h.2.choose else fun _ => ⟨1, one_pos⟩

/-- **The tight profile of a canonical rule.** -/
def s10lRuleProfile (p : Parameters) (D : Rule p) : ℝ → ℝ := s10lProfile p (s10lRuleSeq p D)

theorem s10lRuleSeq_spec {D : Rule p} (hD : Canonical p D) :
    ∃ C : Coupling p, IsCoupledLimit p (s10lRuleSeq p D) C ∧
      ∀ᵐ ω ∂C.P, D (C.field ω) = C.metric ω := by
  unfold s10lRuleSeq
  rw [dif_pos hD]
  exact hD.2.choose_spec

theorem s10lRuleSeq_tendsto {D : Rule p} (hD : Canonical p D) :
    Tendsto (fun n => (s10lRuleSeq p D n).1) atTop (𝓝 0) := by
  obtain ⟨C, hC, -⟩ := s10lRuleSeq_spec hD
  exact tendsto_comap_iff.mp hC.1

theorem s10l_ruleProfile_pos (est : UniformEstimates p) {D : Rule p} (hD : Canonical p D) :
    ∀ r, 0 < r → 0 < s10lRuleProfile p D r :=
  fun _ hr => s10lProfile_pos p est (s10lRuleSeq_tendsto hD) hr

/-- `PairSrcInputs.hprofE` (with `Q = Q p`). -/
theorem s10l_ruleProfile_ratio (est : UniformEstimates p) {D : Rule p} (hD : Canonical p D) :
    ∃ C₀ : ℝ, 0 < C₀ ∧ ∀ s r : ℝ, 0 < s → s ≤ r →
      s10lRuleProfile p D s / s10lRuleProfile p D r ≤ C₀ * (s / r) ^ (p.ξ.1 * Q p - 1) :=
  s10l_profile_ratio p est (s10lRuleSeq_tendsto hD)

/-- `PairSrcInputs.hprofR` at any `τ > 0`. -/
theorem s10l_ruleProfile_rel (est : UniformEstimates p) {D E : Rule p} (hD : Canonical p D)
    (hE : Canonical p E) {τ : ℝ} (hτ : 0 < τ) :
    ∃ Cprof : ℝ, 1 ≤ Cprof ∧ ∀ r, 0 < r → ∀ ℓ : ℕ,
      s10lRuleProfile p E (r * rscale (ℓ + 1)) / s10lRuleProfile p D (r * rscale (ℓ + 1)) ≤
        Cprof * (s10lRuleProfile p E r / s10lRuleProfile p D r) *
          (2 : ℝ) ^ (2 * τ * ((ℓ : ℝ) + 1)) :=
  s10l_profile_rel p est (s10lRuleSeq_tendsto hD) (s10lRuleSeq_tendsto hE) hτ

/-- The pre-pinned source field is a whole-space LGF under `srcP`. -/
theorem s10l_srcH_isWholeSpaceLGF (d : ℕ) [NeZero d] :
    HigherDimLQGMetric.IsWholeSpaceLGF (S11.srcH d) srcP :=
  isWholeSpaceLGF_of_smoothPinned_realization (srcW_spec d) (srcKernel d)
    (S11.srcH_measurable d) (S11.srcH_pairing d)

/-- **`PairSrcInputs.hinv` with the tight profile of a canonical rule** (Theorem 11.1(3) for the
pin-free metric `D(H)` at every scale `r > 0`, on the source model). -/
theorem s10l_pairHinv (hd : 2 ≤ p.d) [NeZero p.d] (H : XferS11Inputs p) (est : UniformEstimates p)
    {D : Rule p} (hD : Canonical p D) :
    DInverseCrossingInput srcP (ruleVerPF D) (fun z r ω => s10lRuleProfile p D r *
      Real.exp (p.ξ.1 * HigherDimLQGMetric.sphereAvg (S11.srcH p.d ω) r (coordEquiv p.d z))) := by
  obtain ⟨M, hM, hmom⟩ := s10l_raw_cross_moment H est (q := 1) one_pos (by norm_num)
  obtain ⟨C, hC, hDC⟩ := s10lRuleSeq_spec hD
  have hBorel : Measurable fun h => epi (D h) := hD.1
  refine ⟨M, hM, fun z r hr => ?_⟩
  set x : Space p.d := coordEquiv p.d z with hx
  set c : ℝ → ℝ := s10lRuleProfile p D with hc
  set ε := s10lRuleSeq p D with hεdef
  -- the integrand, through the version `D(srcField)` of `ruleVer D`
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
  rw [lintegral_congr_ae hfg]
  -- the law-level integrand
  let F : Distribution p.d → ℝ≥0∞ := fun h =>
    ENNReal.ofReal (s10lPUnit p ε r x h) / S13.cross (D h).toExtMetric x r (2 * r)
  have hFm : Measurable F :=
    (ENNReal.measurable_ofReal.comp (measurable_s10lPUnit p ε r x)).div hcrossm
  have hconv := (s10l_srcH_isWholeSpaceLGF p.d).ae_exists_tendsto_sphereAvgSeq hd hr x
  have hgF : g =ᵐ[srcP] fun ω => F (srcField p.d ω) := by
    filter_upwards [hconv] with ω hω
    obtain ⟨a, ha⟩ := hω
    have hsf : srcField p.d ω = HigherDimLQGMetric.addConst (S11.srcH p.d ω)
        (-S13.srcPin (S11.srcH p.d) ω) := rfl
    simp only [g, F, s10lPUnit, hsf,
      HigherDimLQGMetric.sphereAvg_addConst_of_tendsto (by omega : 1 ≤ p.d) ha]
    rw [← hsf]
    set sA := HigherDimLQGMetric.sphereAvg (S11.srcH p.d ω) r x
    set X := S13.cross (D (srcField p.d ω)).toExtMetric x r (2 * r)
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
  rw [← lintegral_map hFm (srcField_measurable p.d), hlaw1, ← hlaw2, lintegral_map hFm hCfm]
  refine le_trans (le_of_eq (lintegral_congr_ae ?_)) (hmom ε C hC ⟨r, hr⟩ x)
  filter_upwards [hDC] with ω hω
  simp only [F, ENNReal.rpow_one]
  rw [hω]

end PositiveQMetric.S14

#print axioms PositiveQMetric.S14.s10l_ruleProfile_pos
#print axioms PositiveQMetric.S14.s10l_ruleProfile_ratio
#print axioms PositiveQMetric.S14.s10l_ruleProfile_rel
#print axioms PositiveQMetric.S14.s10l_pairHinv
