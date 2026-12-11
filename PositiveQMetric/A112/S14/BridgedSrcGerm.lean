import PositiveQMetric.S14.BridgedSrcGerm
import PositiveQMetric.S11.Prop112Allowed
import PositiveQMetric.A112.Bridges.IndepAnnulusBlocks
import PositiveQMetric.A112.Bridges.IndepFineIdentify
import PositiveQMetric.A112.Bridges.IndepNoiseInstance
import PositiveQMetric.A112.Bridges.IndepNoiseKeeping
import PositiveQMetric.A112.Interfaces.I09Close
import PositiveQMetric.A112.Interfaces.I11Close
import PositiveQMetric.A112.Interfaces.I11Close2
import PositiveQMetric.A112.Interfaces.I11Close3
import PositiveQMetric.A112.Interfaces.I11Close4
import PositiveQMetric.A112.Interfaces.TransferAssembly
import PositiveQMetric.A112.Interfaces.TransferInputs
import PositiveQMetric.A112.Interfaces.TransferProjection
import PositiveQMetric.A112.S11.CubeCoordinates
import PositiveQMetric.A112.S11.FieldPairings
import PositiveQMetric.A112.S11.FieldPairingsAssembly
import PositiveQMetric.A112.S11.LFPPAlmostSure
import PositiveQMetric.A112.S11.LFPPArray
import PositiveQMetric.A112.S11.LFPPCoupling
import PositiveQMetric.A112.S11.LFPPFieldFacts
import PositiveQMetric.A112.S11.LFPPRealization
import PositiveQMetric.A112.S11.NoiseKeeping
import PositiveQMetric.A112.S11.NoiseKeepingHstage
import PositiveQMetric.A112.S11.NoiseKeepingHstageFinal
import PositiveQMetric.A112.S11.NoiseKeepingStage
import PositiveQMetric.A112.S12.BridgedLFPP
import PositiveQMetric.A112.S12.BridgedLFPPProbability
import PositiveQMetric.A112.S14.BridgedSrcBlocks
import PositiveQMetric.A112.S14.BridgedSrcF9
import PositiveQMetric.A112.S14.BridgedSrcReplica
import PositiveQMetric.A112.S15.BridgedNoiseKernel

/-! PR-SV-11 round 8 (ruling Q27): the declarations of `PositiveQMetric.S14.BridgedSrcGerm` that depend on
`S11Prop112`, restated for the allowed-cutoff form `S11Prop112A` (suffix `A`). Generated
copy; proofs unchanged except for the renaming. -/

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal

namespace PositiveQMetric.S14

open Interfaces Assembly S11

attribute [local instance] epigraphBorel

variable {p : Parameters}

/-- **SV-13.3's crossing tail at every scale `r ≤ 1` and centre, on any raw coupled limit**
(IF-11's `i11_canonical_cross_tailA` before its passage to a canonical rule). -/
theorem raw_cross_tailA (H : XferS11InputsA p) (est : UniformEstimates p) :
    ∃ K' : ℝ, 0 ≤ K' ∧ ∀ (ε : ℕ → Scale) (C : Coupling p), IsCoupledLimit p ε C →
      ∀ r : Scale, r.1 ≤ 1 → ∀ (z : Space p.d) (t : ℝ), 0 < t →
        C.P {ω | S13.cross (C.metric ω).toExtMetric z r.1 (2 * r.1) <
          ENNReal.ofReal (t * i11PowUnit p r.1 z (C.field ω))} ≤ ENNReal.ofReal (K' * t ^ 3) := by
  obtain ⟨c₀, hc₀, hratio⟩ := i11_ratio_lower est
  obtain ⟨K, hK, hev⟩ := H.I2c (i11InnerCube p.d) (i11OuterCube p.d) i11_inner_outer 3
    (by norm_num)
  have hK0 : 0 ≤ K.toReal := ENNReal.toReal_nonneg
  refine ⟨K.toReal * (2 / c₀) ^ 3, by positivity, fun ε C hC r hr1 z t ht => ?_⟩
  obtain ⟨hε, hP, hfields, hfield, hlaw, _hmetric, hconv⟩ := hC
  have := hP
  have hr := r.2
  obtain ⟨φ, hφ, hsph⟩ := i12c_sphereAvg_subseq (s19_two_le_dim p) C.P C.fields C.field hfields
    ⟨hfield, hlaw⟩ (hconv.mono fun _ hω => hω.1) r.1 hr z
  set s : ℝ := 2 * t / c₀ with hs_def
  have hs : 0 < s := by positivity
  -- the measurable bad set and the prelimit events
  set S : Set C.Ω := {ω | S13.cross (C.metric ω).toExtMetric z r.1 (2 * r.1) <
    ENNReal.ofReal (t * i11PowUnit p r.1 z (C.field ω))} with hS_def
  set T := i12cNormAffine (d := p.d) r z
  have hTm : Measurable T := i12c_measurable_normAffine r z
  set A : ℕ → Set C.Ω := fun n => {ω | S11.boundaryVal p (S11.divScale (ε (φ n)) r)
    (i11InnerCube p.d) (i11OuterCube p.d) (T (C.fields (φ n) ω)) < ENNReal.ofReal s}
    with hA_def
  -- cutoffs
  have hε0 : Tendsto (fun n => (ε n).1) atTop (𝓝 0) := tendsto_comap_iff.mp hε
  have hεφ : Tendsto (fun n => (ε (φ n)).1) atTop (𝓝 0) := hε0.comp hφ.tendsto_atTop
  have hdiv : Tendsto (fun n => S11.divScale (ε (φ n)) r) atTop smallScales := by
    refine tendsto_comap_iff.mpr ?_
    change Tendsto (fun n => (ε (φ n)).1 / r.1) atTop (𝓝 0)
    simpa using hεφ.div_const r.1
  obtain ⟨n₁, hn₁⟩ := eventually_atTop.mp (hdiv.eventually hev)
  obtain ⟨n₂, hn₂⟩ := eventually_atTop.mp (hεφ.eventually (gt_mem_nhds hr))
  -- the prelimit bound
  have hbound : ∀ n, max n₁ n₂ ≤ n → C.P (A n) ≤ ENNReal.ofReal (K.toReal * s ^ 3) := by
    intro n hn
    have hmom := hn₁ n ((le_max_left _ _).trans hn)
    set f := fun g => S11.boundaryVal p (S11.divScale (ε (φ n)) r) (i11InnerCube p.d)
      (i11OuterCube p.d) g with hf_def
    have hfm : Measurable f := S11.measurable_boundaryVal p _ _ _
    set c3 : ℝ≥0∞ := (ENNReal.ofReal (s ^ 3))⁻¹ with hc3_def
    have hs3 : 0 < s ^ 3 := by positivity
    have hsub : A n ⊆ (T ∘ C.fields (φ n)) ⁻¹' {g | c3 ≤ f g ^ (-(3 : ℝ))} := by
      intro ω hω
      change c3 ≤ f (T (C.fields (φ n) ω)) ^ (-(3 : ℝ))
      rw [ENNReal.rpow_neg, hc3_def]
      refine ENNReal.inv_le_inv.mpr ?_
      have h3 := ENNReal.rpow_le_rpow hω.le (by norm_num : (0 : ℝ) ≤ 3)
      rw [ENNReal.ofReal_rpow_of_nonneg hs.le (by norm_num)] at h3
      have : s ^ (3 : ℝ) = s ^ 3 := by norm_cast
      rwa [this] at h3
    have hlawn : C.P.map (T ∘ C.fields (φ n)) = HigherDimLQGMetric.normLGFLaw p.d := by
      rw [← Measure.map_map hTm (hfields (φ n)).1, (hfields (φ n)).2, i12c_map_normAffine]
    have hsne : c3 ≠ 0 := ENNReal.inv_ne_zero.mpr ENNReal.ofReal_ne_top
    have hsnt : c3 ≠ ⊤ := ENNReal.inv_ne_top.mpr (ne_of_gt (ENNReal.ofReal_pos.mpr hs3))
    calc C.P (A n) ≤ C.P ((T ∘ C.fields (φ n)) ⁻¹' {g | c3 ≤ f g ^ (-(3 : ℝ))}) :=
          measure_mono hsub
      _ ≤ (C.P.map (T ∘ C.fields (φ n))) {g | c3 ≤ f g ^ (-(3 : ℝ))} :=
          Measure.le_map_apply (hTm.comp (hfields (φ n)).1).aemeasurable _
      _ = HigherDimLQGMetric.normLGFLaw p.d {g | c3 ≤ f g ^ (-(3 : ℝ))} := by rw [hlawn]
      _ ≤ (∫⁻ g, f g ^ (-(3 : ℝ)) ∂HigherDimLQGMetric.normLGFLaw p.d) / c3 :=
          meas_ge_le_lintegral_div (hfm.pow_const _).aemeasurable hsne hsnt
      _ ≤ K / c3 := by gcongr; exact hmom
      _ = ENNReal.ofReal (K.toReal * s ^ 3) := by
          rw [hc3_def, div_eq_mul_inv, inv_inv, ENNReal.ofReal_mul hK0, ENNReal.ofReal_toReal hK]
  -- almost surely, a bad limit forces the prelimit events eventually
  have hincl : ∀ᵐ ω ∂C.P, ω ∈ S → ∃ N, ∀ n, N ≤ n → ω ∈ A n := by
    filter_upwards [hconv, hsph] with ω hω hsω hSω
    have hSω' : S13.cross (C.metric ω).toExtMetric z r.1 (2 * r.1) <
        ENNReal.ofReal (t * i11PowUnit p r.1 z (C.field ω)) := hSω
    obtain ⟨x, hSω'⟩ := iInf_lt_iff.mp hSω'
    obtain ⟨hx, hSω'⟩ := iInf_lt_iff.mp hSω'
    obtain ⟨y, hSω'⟩ := iInf_lt_iff.mp hSω'
    obtain ⟨hy, hxy⟩ := iInf_lt_iff.mp hSω'
    have hxr := i11_cubicalRadius_of_mem_lsph hr hx
    have hyr := i11_cubicalRadius_of_mem_lsph (by positivity) hy
    obtain ⟨zs, hzs, hFz⟩ := hω.2.2 (x, y)
    have hzsφ := hzs.comp hφ.tendsto_atTop
    have hFφ := hFz.comp hφ.tendsto_atTop
    set u := i11PowUnit p r.1 z (C.field ω)
    have hu : 0 < u := i11_powUnit_pos p hr z _
    -- the units converge
    have hun : Tendsto (fun n => 2 * t * i11PowUnit p r.1 z (C.fields (φ n) ω)) atTop
        (𝓝 (2 * t * u)) := by
      refine tendsto_const_nhds.mul (tendsto_const_nhds.mul ?_)
      exact (Real.continuous_exp.tendsto _).comp (tendsto_const_nhds.mul hsω)
    have e1 := hFφ.eventually (gt_mem_nhds hxy)
    have e2 := hun.eventually (lt_mem_nhds (show t * u < 2 * t * u by nlinarith))
    -- rescaled positions
    set xs : ℕ → Space p.d × Space p.d := fun n =>
      (r.1⁻¹ • ((zs (φ n)).1 - z), r.1⁻¹ • ((zs (φ n)).2 - z))
    have hρ1 : Tendsto (fun n => cubicalRadius (xs n).1) atTop (𝓝 1) := by
      have hc : Continuous fun q : Space p.d × Space p.d => cubicalRadius (r.1⁻¹ • (q.1 - z)) :=
        i11_cubicalRadius_continuous.comp (by fun_prop)
      have := (hc.tendsto (x, y)).comp hzsφ
      rwa [show cubicalRadius (r.1⁻¹ • ((x, y).1 - z)) = 1 by
        rw [i11_cubicalRadius_smul, hxr, abs_of_pos (inv_pos.mpr hr), inv_mul_cancel₀ hr.ne']]
        at this
    have hρ2 : Tendsto (fun n => cubicalRadius (xs n).2) atTop (𝓝 2) := by
      have hc : Continuous fun q : Space p.d × Space p.d => cubicalRadius (r.1⁻¹ • (q.2 - z)) :=
        i11_cubicalRadius_continuous.comp (by fun_prop)
      have := (hc.tendsto (x, y)).comp hzsφ
      rwa [show cubicalRadius (r.1⁻¹ • ((x, y).2 - z)) = 2 by
        rw [i11_cubicalRadius_smul, hyr, abs_of_pos (inv_pos.mpr hr)]; field_simp]
        at this
    have e3 := hρ1.eventually (gt_mem_nhds (show (1 : ℝ) < 5 / 4 by norm_num))
    have e4 := hρ2.eventually (lt_mem_nhds (show (7 : ℝ) / 4 < 2 by norm_num))
    obtain ⟨N, hN⟩ := eventually_atTop.mp (e1.and (e2.and (e3.and e4)))
    refine ⟨max N n₂, fun n hn => ?_⟩
    obtain ⟨h1, h2, h3, h4⟩ := hN n ((le_max_left _ _).trans hn)
    have hεr : (ε (φ n)).1 ≤ r.1 := (hn₂ n ((le_max_right _ _).trans hn)).le
    -- the affine identity at the recovery pair
    have hpair : zs (φ n) = i12cPairHomeo r z (xs n) := by
      rw [i12cPairHomeo_apply]
      ext <;> simp only [xs, smul_smul, mul_inv_cancel₀ hr.ne', one_smul, sub_add_cancel]
    have haff := i12c_normalizedLFPP_affine p (ε (φ n)) r z (C.fields (φ n) ω) (xs n)
    rw [← hpair] at haff
    have hbV := i11_boundaryVal_le (p := p) (S11.divScale (ε (φ n)) r)
      (T (C.fields (φ n) ω)) h3 h4
    set e := Real.exp (p.ξ.1 * HigherDimLQGMetric.sphereAvg (C.fields (φ n) ω) r.1 z)
    have he : 0 < e := Real.exp_pos _
    set ρn := r.1 * a p (S11.divScale (ε (φ n)) r) / a p (ε (φ n))
    have hρn : c₀ * r.1 ^ (p.ξ.1 * Q p + 1) ≤ ρn := hratio r hr1 (ε (φ n)) hεr
    set w := c₀ * r.1 ^ (p.ξ.1 * Q p + 1) * e
    have hw : 0 < w := by positivity
    -- `ofReal w · bV ≤ F < ofReal (2 t u_n) = ofReal (s w)`
    have hlow : ENNReal.ofReal w * S11.boundaryVal p (S11.divScale (ε (φ n)) r)
        (i11InnerCube p.d) (i11OuterCube p.d) (T (C.fields (φ n) ω)) <
        ENNReal.ofReal (s * w) := by
      have hF : normalizedLFPP p (ε (φ n)) (C.fields (φ n) ω) (zs (φ n)) <
          ENNReal.ofReal (2 * t * i11PowUnit p r.1 z (C.fields (φ n) ω)) :=
        lt_of_lt_of_le h1 (ENNReal.ofReal_le_ofReal h2.le)
      have hsw : s * w = 2 * t * i11PowUnit p r.1 z (C.fields (φ n) ω) := by
        simp only [s, w, i11PowUnit, e]; field_simp
      rw [hsw]
      refine lt_of_le_of_lt ?_ hF
      rw [haff]
      exact mul_le_mul' (ENNReal.ofReal_le_ofReal
        (mul_le_mul_of_nonneg_right hρn he.le)) hbV
    rw [ENNReal.ofReal_mul hs.le, mul_comm (ENNReal.ofReal s)] at hlow
    by_contra hge
    exact absurd hlow (not_lt.mpr (mul_le_mul' le_rfl (not_lt.mp hge)))
  have hmono : Monotone fun N : ℕ => ⋂ n, ⋂ (_ : N ≤ n), A n := by
    intro N N' hNN' ω hω
    simp only [mem_iInter] at hω ⊢
    exact fun n hn => hω n (hNN'.trans hn)
  calc C.P S
      ≤ C.P (⋃ N, ⋂ n, ⋂ (_ : N ≤ n), A n) := by
        refine measure_mono_ae (hincl.mono fun ω hω h1 => ?_)
        obtain ⟨N, hN⟩ := hω h1
        exact mem_iUnion.mpr ⟨N, mem_iInter₂.mpr hN⟩
    _ = ⨆ N, C.P (⋂ n, ⋂ (_ : N ≤ n), A n) := hmono.measure_iUnion
    _ ≤ ENNReal.ofReal (K.toReal * (2 / c₀) ^ 3 * t ^ 3) := by
        refine iSup_le fun N => ?_
        calc C.P (⋂ n, ⋂ (_ : N ≤ n), A n) ≤ C.P (A (max N (max n₁ n₂))) :=
              measure_mono (iInter₂_subset (max N (max n₁ n₂)) (le_max_left _ _))
          _ ≤ ENNReal.ofReal (K.toReal * s ^ 3) := hbound _ (le_max_right _ _)
          _ = ENNReal.ofReal (K.toReal * (2 / c₀) ^ 3 * t ^ 3) := by
              congr 1; rw [hs_def]; ring

/-- **SV-13.3's second inverse moment on any raw coupled limit.** -/
theorem raw_cross_momentA (H : XferS11InputsA p) (est : UniformEstimates p) :
    ∃ M : ℝ≥0∞, M < ⊤ ∧ ∀ (ε : ℕ → Scale) (C : Coupling p), IsCoupledLimit p ε C →
      ∀ r : Scale, r.1 ≤ 1 → ∀ z : Space p.d,
        ∫⁻ ω, (ENNReal.ofReal (S14.profileUnit (i11PowProfile p) p.ξ.1 (C.field ω) r z) /
          S13.cross (C.metric ω).toExtMetric z r.1 (2 * r.1)) ^ (2 : ℝ) ∂C.P ≤ M := by
  obtain ⟨K', hK', htail⟩ := raw_cross_tailA H est
  refine ⟨ENNReal.ofReal (LQGMetric.DFGPS.momBd 2 3 K' 1), ENNReal.ofReal_lt_top,
    fun ε C hC r hr1 z => ?_⟩
  have := hC.2.1
  refine LQGMetric.DFGPS.lintegral_rpow_le_of_tail _ _ (by norm_num) (by norm_num) hK' le_rfl
    fun t ht => ?_
  have ht0 : 0 < t := lt_of_lt_of_le one_pos ht
  have hsub : {ω | ENNReal.ofReal t < ENNReal.ofReal
        (S14.profileUnit (i11PowProfile p) p.ξ.1 (C.field ω) r z) /
          S13.cross (C.metric ω).toExtMetric z r.1 (2 * r.1)} ⊆
      {ω | S13.cross (C.metric ω).toExtMetric z r.1 (2 * r.1) <
        ENNReal.ofReal (t⁻¹ * i11PowUnit p r.1 z (C.field ω))} := by
    intro ω hω
    exact i11_lt_of_lt_div ht0 (i11_powUnit_pos p r.2 z _) hω
  refine (measure_mono hsub).trans ((htail ε C hC r hr1 z t⁻¹ (inv_pos.mpr ht0)).trans ?_)
  apply ENNReal.ofReal_le_ofReal
  rw [Real.rpow_neg ht0.le, inv_pow]
  norm_cast

variable {ε : ℕ → Scale} {I2 : S11Prop112A p ε} {I8 : S11Prop82 p ε}

/-- **SV-14.2 / SV-13.16 for the limit metric of every source-model coupling.** -/
theorem src_SV13_16A (H : XferS11InputsA p) (est : UniformEstimates p)
    (hε : Tendsto ε atTop smallScales) (C : SrcCouplingA p ε I2 I8) :
    S13.SV13_16Input C.P (i09CloseCodeA C) := by
  obtain ⟨M, hM, hmom⟩ := raw_cross_momentA H est
  obtain ⟨k₀, hk₀⟩ := C.toPairing.base.ae_cubeGood H.hQ hε H.I1 H.I2c H.I3
  have hgood : ∀ᵐ x ∂C.P, C.toPairing.base.Good k₀ x := hk₀.mono fun _ h => h.1
  have hCraw := C.toPairing.isCoupledLimit hε k₀ hgood
  have hprob : IsProbabilityMeasure C.P := inferInstance
  have heq : ∀ᵐ x ∂C.P, (C.toPairing.assemblyCoupling k₀).metric x = i09CloseCodeA C x := by
    filter_upwards [C.toPairing.base.ae_mem_goodSet hgood] with x hx
    change C.toPairing.base.limitMetric k₀ x = C.toPairing.base.lfppBorelMetric x
    rw [C.toPairing.base.limitMetric_of_mem hx,
      C.toPairing.base.lfppBorelMetric_eq (C.toPairing.base.good_of_mem_goodSet hx)]
  have hfacts := i09_close_factsA H hε C
  refine S14.canonical_inverse_holder p.dimension C.P (i09CloseCodeA C)
    (C.toPairing.assemblyCoupling k₀).field ?_ p.ξ.1 (Q p) p.ξ.2 H.hQ (i11PowProfile p)
    (fun r hr => Real.rpow_pos_of_pos hr _) one_pos ?_ ?_ ⟨M, hM, fun r hr1 z => ?_⟩ ?_ ?_
  · refine HigherDimLQGMetric.l8_isNormalizedLGF_of_map_eq hCraw.2.2.2.1
      (i11_isNormalizedLGF_id p) ?_
    rw [Measure.map_id]
    exact hCraw.2.2.2.2.1
  · intro s r hs hsr
    have hr : 0 < r := hs.trans_le hsr
    simp only [i11PowProfile, inv_one, one_mul]
    rw [Real.div_rpow hs.le hr.le]
  · intro r z
    exact (measurable_cross_of_epi (i09_close_measurable_epiA C) z r.1 (2 * r.1)).aemeasurable
  · refine le_trans (le_of_eq (lintegral_congr_ae ?_)) (hmom _ _ hCraw r hr1 z)
    filter_upwards [heq] with x hx
    rw [hx]
  · exact hfacts.mono fun x hx => hx.1
  · filter_upwards [hfacts] with x hx γ hγ _
    have hval : Continuous (i09CloseCodeA C x).toExtMetric.val := by
      apply (i09CloseCodeA C x).continuous_val_of_bounded_balls
      intro y
      convert hx.2.1 y 1 (by norm_num) using 1
      ext w
      change (i09CloseCodeA C x).toExtMetric (w, y) ≤ 1 ↔ (i09CloseCodeA C x).toExtMetric (y, w) ≤ 1
      rw [(i09CloseCodeA C x).toExtMetric.comm w y]
    exact hval.comp_continuousOn hγ.2

end PositiveQMetric.S14

