import PositiveQMetric.S14.BridgedSrcGerm
import PositiveQMetric.S10.LimitProfile

/-!
# Theorem 11.1(2) for the limit metric with the tight profile, at every scale

Packet PR-SV-10 (round 4). PR-SV-14's `raw_cross_tail` / `raw_cross_moment` (IF-11's argument on
any raw coupled limit) bound the limit-metric crossing of the annulus `[r, 2r]` about `z` below by
the unit `r^{ξQ+1} e^{ξ h_r(z)}`, for `r ≤ 1`, using the lossy deterministic bound
`ρ_n(r) ≥ c₀ r^{ξQ+1}` on the prelimit unit `ρ_n(r) = r a_{ε_n/r}/a_{ε_n}`. Here the same argument
is run with the tight profile `c_r = ½ liminf ρ_n(r)` of `LimitProfile.lean`: the only fact used
about the unit is `c_r < ρ_n(r)` for all large `n` (`s10l_eventually_lt_unit`), which holds at
EVERY radius `r > 0`, so the restriction `r ≤ 1` disappears.

* `s10lPUnit p ε r z h = c_r e^{ξ h_r(z)}`;
* `s10l_raw_cross_tail`: `P[cross_D(z; r, 2r) < t c_r e^{ξ h_r(z)}] ≤ K' t³` for every `r > 0`;
* `s10l_raw_cross_moment`: `∫ (c_r e^{ξ h_r(z)} / cross)^q ≤ M_q` for `q ∈ {1, 2}` (any `q < 3`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal

namespace PositiveQMetric.S14

open Interfaces Assembly S11

attribute [local instance] epigraphBorel

variable {p : Parameters}

/-- The tight unit `c_r e^{ξ h_r(z)}` of the coupling's cutoff sequence `ε`. -/
def s10lPUnit (p : Parameters) (ε : ℕ → Scale) (r : ℝ) (z : Space p.d) (h : Distribution p.d) :
    ℝ :=
  s10lProfile p ε r * Real.exp (p.ξ.1 * HigherDimLQGMetric.sphereAvg h r z)

theorem s10lPUnit_pos (p : Parameters) (est : UniformEstimates p) {ε : ℕ → Scale}
    (hε : Tendsto (fun n => (ε n).1) atTop (𝓝 0)) {r : ℝ} (hr : 0 < r) (z : Space p.d)
    (h : Distribution p.d) : 0 < s10lPUnit p ε r z h :=
  mul_pos (s10lProfile_pos p est hε hr) (Real.exp_pos _)

theorem measurable_s10lPUnit (p : Parameters) (ε : ℕ → Scale) (r : ℝ) (z : Space p.d) :
    Measurable (s10lPUnit p ε r z) :=
  measurable_const.mul (Real.measurable_exp.comp
    (measurable_const.mul (HigherDimLQGMetric.measurable_sphereAvg_left r z)))

/-- **SV-13.3's crossing tail at every scale `r > 0` with the tight profile, on any raw coupled
limit** (PR-SV-14's `raw_cross_tail` with `c₀ r^{ξQ+1}` replaced by `c_r`). -/
theorem s10l_raw_cross_tail (H : XferS11Inputs p) (est : UniformEstimates p) :
    ∃ K' : ℝ, 0 ≤ K' ∧ ∀ (ε : ℕ → Scale) (C : Coupling p), IsCoupledLimit p ε C →
      ∀ r : Scale, ∀ (z : Space p.d) (t : ℝ), 0 < t →
        C.P {ω | S13.cross (C.metric ω).toExtMetric z r.1 (2 * r.1) <
          ENNReal.ofReal (t * s10lPUnit p ε r.1 z (C.field ω))} ≤ ENNReal.ofReal (K' * t ^ 3) := by
  obtain ⟨K, hK, hev⟩ := H.I2c (i11InnerCube p.d) (i11OuterCube p.d) i11_inner_outer 3
    (by norm_num)
  have hK0 : 0 ≤ K.toReal := ENNReal.toReal_nonneg
  refine ⟨K.toReal * 2 ^ 3, by positivity, fun ε C hC r z t ht => ?_⟩
  obtain ⟨hε, hP, hfields, hfield, hlaw, _hmetric, hconv⟩ := hC
  have := hP
  have hr := r.2
  obtain ⟨φ, hφ, hsph⟩ := i12c_sphereAvg_subseq (s19_two_le_dim p) C.P C.fields C.field hfields
    ⟨hfield, hlaw⟩ (hconv.mono fun _ hω => hω.1) r.1 hr z
  set s : ℝ := 2 * t with hs_def
  have hs : 0 < s := by positivity
  -- the measurable bad set and the prelimit events
  set S : Set C.Ω := {ω | S13.cross (C.metric ω).toExtMetric z r.1 (2 * r.1) <
    ENNReal.ofReal (t * s10lPUnit p ε r.1 z (C.field ω))} with hS_def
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
  have hε0' : Tendsto (fun n => (ε n).1) atTop (𝓝 0) := hε0
  obtain ⟨n₃, hn₃⟩ := eventually_atTop.mp (hφ.tendsto_atTop.eventually
    (s10l_eventually_lt_unit p est hε0' r.2))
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
        ENNReal.ofReal (t * s10lPUnit p ε r.1 z (C.field ω)) := hSω
    obtain ⟨x, hSω'⟩ := iInf_lt_iff.mp hSω'
    obtain ⟨hx, hSω'⟩ := iInf_lt_iff.mp hSω'
    obtain ⟨y, hSω'⟩ := iInf_lt_iff.mp hSω'
    obtain ⟨hy, hxy⟩ := iInf_lt_iff.mp hSω'
    have hxr := i11_cubicalRadius_of_mem_lsph hr hx
    have hyr := i11_cubicalRadius_of_mem_lsph (by positivity) hy
    obtain ⟨zs, hzs, hFz⟩ := hω.2.2 (x, y)
    have hzsφ := hzs.comp hφ.tendsto_atTop
    have hFφ := hFz.comp hφ.tendsto_atTop
    set u := s10lPUnit p ε r.1 z (C.field ω)
    have hu : 0 < u := s10lPUnit_pos p est hε0' hr z _
    -- the units converge
    have hun : Tendsto (fun n => 2 * t * s10lPUnit p ε r.1 z (C.fields (φ n) ω)) atTop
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
    refine ⟨max N (max n₂ n₃), fun n hn => ?_⟩
    obtain ⟨h1, h2, h3, h4⟩ := hN n ((le_max_left _ _).trans hn)
    have hρev := hn₃ n ((le_max_right _ _).trans ((le_max_right _ _).trans hn))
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
    have hρn : s10lProfile p ε r.1 ≤ ρn := by
      have h := hρev.le
      rwa [s10lUnit_of_pos p ε r.2] at h
    have hc0 := s10lProfile_pos p est hε0' r.2
    set w := s10lProfile p ε r.1 * e
    have hw : 0 < w := by positivity
    -- `ofReal w · bV ≤ F < ofReal (2 t u_n) = ofReal (s w)`
    have hlow : ENNReal.ofReal w * S11.boundaryVal p (S11.divScale (ε (φ n)) r)
        (i11InnerCube p.d) (i11OuterCube p.d) (T (C.fields (φ n) ω)) <
        ENNReal.ofReal (s * w) := by
      have hF : normalizedLFPP p (ε (φ n)) (C.fields (φ n) ω) (zs (φ n)) <
          ENNReal.ofReal (2 * t * s10lPUnit p ε r.1 z (C.fields (φ n) ω)) :=
        lt_of_lt_of_le h1 (ENNReal.ofReal_le_ofReal h2.le)
      have hsw : s * w = 2 * t * s10lPUnit p ε r.1 z (C.fields (φ n) ω) := by
        simp only [s, w, s10lPUnit, e]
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
    _ ≤ ENNReal.ofReal (K.toReal * 2 ^ 3 * t ^ 3) := by
        refine iSup_le fun N => ?_
        calc C.P (⋂ n, ⋂ (_ : N ≤ n), A n) ≤ C.P (A (max N (max n₁ n₂))) :=
              measure_mono (iInter₂_subset (max N (max n₁ n₂)) (le_max_left _ _))
          _ ≤ ENNReal.ofReal (K.toReal * s ^ 3) := hbound _ (le_max_right _ _)
          _ = ENNReal.ofReal (K.toReal * 2 ^ 3 * t ^ 3) := by
              congr 1; rw [hs_def]; ring


/-- **Inverse crossing moments of order `q ∈ (0,3)` at every scale with the tight profile.** -/
theorem s10l_raw_cross_moment (H : XferS11Inputs p) (est : UniformEstimates p) {q : ℝ}
    (hq0 : 0 < q) (hq3 : q < 3) :
    ∃ M : ℝ≥0∞, M < ⊤ ∧ ∀ (ε : ℕ → Scale) (C : Coupling p), IsCoupledLimit p ε C →
      ∀ r : Scale, ∀ z : Space p.d,
        ∫⁻ ω, (ENNReal.ofReal (s10lPUnit p ε r.1 z (C.field ω)) /
          S13.cross (C.metric ω).toExtMetric z r.1 (2 * r.1)) ^ q ∂C.P ≤ M := by
  obtain ⟨K', hK', htail⟩ := s10l_raw_cross_tail H est
  refine ⟨ENNReal.ofReal (LQGMetric.DFGPS.momBd q 3 K' 1), ENNReal.ofReal_lt_top,
    fun ε C hC r z => ?_⟩
  have := hC.2.1
  have hε0 : Tendsto (fun n => (ε n).1) atTop (𝓝 0) := tendsto_comap_iff.mp hC.1
  refine LQGMetric.DFGPS.lintegral_rpow_le_of_tail _ _ hq0 hq3 hK' le_rfl fun t ht => ?_
  have ht0 : 0 < t := lt_of_lt_of_le one_pos ht
  have hsub : {ω | ENNReal.ofReal t < ENNReal.ofReal (s10lPUnit p ε r.1 z (C.field ω)) /
          S13.cross (C.metric ω).toExtMetric z r.1 (2 * r.1)} ⊆
      {ω | S13.cross (C.metric ω).toExtMetric z r.1 (2 * r.1) <
        ENNReal.ofReal (t⁻¹ * s10lPUnit p ε r.1 z (C.field ω))} := by
    intro ω hω
    exact i11_lt_of_lt_div ht0 (s10lPUnit_pos p est hε0 r.2 z _) hω
  refine (measure_mono hsub).trans ((htail ε C hC r z t⁻¹ (inv_pos.mpr ht0)).trans ?_)
  apply ENNReal.ofReal_le_ofReal
  rw [Real.rpow_neg ht0.le, inv_pow]
  norm_cast

end PositiveQMetric.S14

#print axioms PositiveQMetric.S14.s10l_raw_cross_tail
#print axioms PositiveQMetric.S14.s10l_raw_cross_moment
