import PositiveQMetric.Interfaces.I11Close4
import PositiveQMetric.S11.Prop112Allowed
import PositiveQMetric.A112.Interfaces.I09Close
import PositiveQMetric.A112.Interfaces.I11Close
import PositiveQMetric.A112.Interfaces.I11Close2
import PositiveQMetric.A112.Interfaces.I11Close3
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
import PositiveQMetric.A112.S12.BridgedLFPP
import PositiveQMetric.A112.S12.BridgedLFPPProbability

/-! PR-SV-11 round 8 (ruling Q27): the declarations of `PositiveQMetric.Interfaces.I11Close4` that depend on
`S11Prop112`, restated for the allowed-cutoff form `S11Prop112A` (suffix `A`). Generated
copy; proofs unchanged except for the renaming. -/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal

namespace PositiveQMetric.Interfaces

open Assembly

attribute [local instance] epigraphBorel

variable {p : Parameters}

/-- **SV-13.3 at every scale `r ≤ 1` and every centre, uniformly over canonical rules**
(lower tail, cubic order). `K'` depends only on Theorem 11.1(1)–(2) constants. -/
theorem i11_canonical_cross_tailA (H : XferS11InputsA p) (est : UniformEstimates p) :
    ∃ K' : ℝ, 0 ≤ K' ∧ ∀ D : Rule p, Canonical p D → ∀ r : Scale, r.1 ≤ 1 →
      ∀ (z : Space p.d) (t : ℝ), 0 < t →
        i11Law p {h | S13.cross (i11Metric D h) z r.1 (2 * r.1) <
          ENNReal.ofReal (t * i11PowUnit p r.1 z h)} ≤ ENNReal.ofReal (K' * t ^ 3) := by
  obtain ⟨c₀, hc₀, hratio⟩ := i11_ratio_lower est
  obtain ⟨K, hK, hev⟩ := H.I2c (i11InnerCube p.d) (i11OuterCube p.d) i11_inner_outer 3
    (by norm_num)
  have hK0 : 0 ≤ K.toReal := ENNReal.toReal_nonneg
  refine ⟨K.toReal * (2 / c₀) ^ 3, by positivity, fun D hD r hr1 z t ht => ?_⟩
  obtain ⟨hB, ε, C, hC, hEC⟩ := hD
  obtain ⟨hε, hP, hfields, hfield, hlaw, _hmetric, hconv⟩ := hC
  have := hP
  have hr := r.2
  obtain ⟨φ, hφ, hsph⟩ := i12c_sphereAvg_subseq (s19_two_le_dim p) C.P C.fields C.field hfields
    ⟨hfield, hlaw⟩ (hconv.mono fun _ hω => hω.1) r.1 hr z
  set s : ℝ := 2 * t / c₀ with hs_def
  have hs : 0 < s := by positivity
  -- the measurable bad set and the prelimit events
  set S : Set (Distribution p.d) := {h | S13.cross (i11Metric D h) z r.1 (2 * r.1) <
    ENNReal.ofReal (t * i11PowUnit p r.1 z h)} with hS_def
  have hSm : MeasurableSet S := measurableSet_lt (i11_measurable_cross hB z _ _)
    (ENNReal.measurable_ofReal.comp (measurable_const.mul (i11_measurable_powUnit p r.1 z)))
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
  have hincl : ∀ᵐ ω ∂C.P, C.field ω ∈ S → ∃ N, ∀ n, N ≤ n → ω ∈ A n := by
    filter_upwards [hconv, hEC, hsph] with ω hω hEω hsω hSω
    simp only [hS_def, mem_ofPred_eq] at hSω
    have hSω' : S13.cross (C.metric ω).toExtMetric z r.1 (2 * r.1) <
        ENNReal.ofReal (t * i11PowUnit p r.1 z (C.field ω)) := by
      have : i11Metric D (C.field ω) = (C.metric ω).toExtMetric := by
        unfold i11Metric; rw [hEω]
      rw [← this]; exact hSω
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
  calc i11Law p S
      = C.P (C.field ⁻¹' S) := by
        rw [show i11Law p = C.P.map C.field from hlaw.symm, Measure.map_apply hfield hSm]
    _ ≤ C.P (⋃ N, ⋂ n, ⋂ (_ : N ≤ n), A n) := by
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

/-- **SV-13.3's second inverse moment at every scale `r ≤ 1` and centre, in the unit
`r^{ξQ+1} e^{ξ h_r(z)}`, uniformly over canonical rules.** -/
theorem i11_canonical_cross_momentA (H : XferS11InputsA p) (est : UniformEstimates p) :
    ∃ M : ℝ≥0∞, M < ⊤ ∧ ∀ D : Rule p, Canonical p D → ∀ r : Scale, r.1 ≤ 1 →
      ∀ z : Space p.d,
        ∫⁻ h, (ENNReal.ofReal (S14.profileUnit (i11PowProfile p) p.ξ.1 h r z) /
          S13.cross (D h).toExtMetric z r.1 (2 * r.1)) ^ (2 : ℝ)
            ∂HigherDimLQGMetric.normLGFLaw p.d ≤ M := by
  obtain ⟨K', hK', htail⟩ := i11_canonical_cross_tailA H est
  have := (HigherDimLQGMetric.normLGFLaw_spec_holds p.d (i11_two_le_dim p)).1
  refine ⟨ENNReal.ofReal (LQGMetric.DFGPS.momBd 2 3 K' 1), ENNReal.ofReal_lt_top,
    fun D hD r hr1 z => ?_⟩
  refine LQGMetric.DFGPS.lintegral_rpow_le_of_tail _ _ (by norm_num) (by norm_num) hK' le_rfl
    fun t ht => ?_
  have ht0 : 0 < t := lt_of_lt_of_le one_pos ht
  have hsub : {h | ENNReal.ofReal t < ENNReal.ofReal
        (S14.profileUnit (i11PowProfile p) p.ξ.1 h r z) /
          S13.cross (D h).toExtMetric z r.1 (2 * r.1)} ⊆
      {h | S13.cross (i11Metric D h) z r.1 (2 * r.1) <
        ENNReal.ofReal (t⁻¹ * i11PowUnit p r.1 z h)} := by
    intro h hh
    exact i11_lt_of_lt_div ht0 (i11_powUnit_pos p r.2 z h) hh
  refine (measure_mono hsub).trans ((htail D hD r hr1 z t⁻¹ (inv_pos.mpr ht0)).trans ?_)
  apply ENNReal.ofReal_le_ofReal
  rw [Real.rpow_neg ht0.le, inv_pow]
  norm_cast

/-- **SV-14.2 for every canonical rule**: a deterministic inverse-Hölder exponent and, almost
surely, a compact inverse-Hölder bound (`S13.SV13_16Input`). It uses S14's
`canonical_inverse_holder` with the profile `r^{ξQ+1}`, whose (13.2) premise holds with
constant one. -/
theorem i11_canonical_inverseHolderA (H : XferS11InputsA p) (est : UniformEstimates p)
    {D : Rule p} (hD : Canonical p D) :
    S13.SV13_16Input (HigherDimLQGMetric.normLGFLaw p.d) D := by
  obtain ⟨M, hM, hmom⟩ := i11_canonical_cross_momentA H est
  have := (HigherDimLQGMetric.normLGFLaw_spec_holds p.d (i11_two_le_dim p)).1
  have hB : BorelRule D := hD.1
  refine S14.canonical_inverse_holder p.dimension (HigherDimLQGMetric.normLGFLaw p.d) D id
    (i11_isNormalizedLGF_id p) p.ξ.1 (Q p) p.ξ.2 H.hQ (i11PowProfile p)
    (fun r hr => Real.rpow_pos_of_pos hr _) one_pos ?_ ?_ ⟨M, hM, fun r hr1 z => ?_⟩ ?_ ?_
  · intro s r hs hsr
    have hr : 0 < r := hs.trans_le hsr
    simp only [i11PowProfile, inv_one, one_mul]
    rw [Real.div_rpow hs.le hr.le]
  · intro r z
    exact (i11_measurable_cross hB z r.1 (2 * r.1)).aemeasurable
  · exact hmom D hD r hr1 z
  · exact xfer_ae_isLengthA H hD
  · filter_upwards [I13CanonicalBoundedBallsInput_holdsA H D hD, xfer_ae_isLengthA H hD]
      with h hBh hLh γ hγ _
    have hval := (i11_unitSpeedGeodesic_of_balls (D h) hLh hBh).1
    exact hval.comp_continuousOn hγ.2

/-- **SV-14.2's `GermInverseHolder` for every canonical rule**, in the coordinates of S14. -/
theorem i11_canonical_germInverseHolderA (H : XferS11InputsA p) (est : UniformEstimates p)
    {D : Rule p} (hD : Canonical p D) :
    ∃ α : ℝ, 0 < α ∧ ∀ᵐ h ∂i11Law p,
      S14.GermInverseHolder (S14.LSCMetric.toFin (D h)).toExtMetric α :=
  S14.germInverseHolder_of_SV13_16 _ D (i11_canonical_inverseHolderA H est hD)

theorem i11_denseSplit_of_densityA (H : XferS11InputsA p) (est : UniformEstimates p)
    {D E : Rule p} (hD : Canonical p D) (hE : Canonical p E) {cD cE : ℝ → ℝ}
    (hdens : I11DensityInput p D E cD cE) : I11DenseSplitInput p D E cD cE := by
  obtain ⟨αD, hαD, hgD⟩ := i11_canonical_germInverseHolderA H est hD
  obtain ⟨αE, hαE, hgE⟩ := i11_canonical_germInverseHolderA H est hE
  exact ⟨αD, αE, hαD, hαE, hgD.and hgE, hdens⟩

end PositiveQMetric.Interfaces

