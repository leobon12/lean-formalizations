import PositiveQMetric.Interfaces.I11Close3
import PositiveQMetric.S14.InverseHolder
import LQGMetric.Papers.DFGPS.P3_10Moment

/-!
# I11, round 4 (continued): SV-14.2 for canonical rules

SV-14.18 for a pair of canonical rules was split (`I11Close3.lean`, `I11DenseSplitInput`)
into SV-14.2's inverse-Hölder exponents and Lemma 2.9's mixed-success density. This file
**proves the SV-14.2 piece** for every canonical rule from XFER-1's bundle and Theorem
11.1's normalizer ratios (`UniformEstimates`, I06). The density piece is then the only part
of SV-14.18 left (`I11DensityInput`, owner INDEP-1 / PR-SV-14, finding F9).

Route, with the pure-power raw unit `u_{r,z}(h) = r^{ξQ+1} e^{ξ h_r(z)}`:
1. **Measurability** of cubical-shell crossings of a Borel rule (`i11_measurable_cross`).
   It uses A.4's open miss tests and a rational between the threshold and the crossing.
2. **Normalizer ratios** (`i11_ratio_lower`): `r a_{ε/r}/a_ε ≥ c₀ r^{ξQ+1}` for
   `ε ≤ r ≤ 1`, from `S13.normalizer_ratio_bounds` at `η = 1`.
3. **Crossing tail at every scale `r ≤ 1` and centre `z`, uniformly over canonical rules**
   (`i11_canonical_cross_tail`): `P(cross_{z,r} < t·u_{r,z}) ≤ K' t³`. On the rule's own
   coupling:
   * a near-crossing pair of the limit has recovery pairs;
   * the exact affine LFPP identity `i12c_normalizedLFPP_affine` maps them to the
     radius-one template at cutoff `ε/r` for the field `h(r·+z) − h_r(z)`, which has the
     pinned law;
   * the coupled sphere averages converge along a subsequence (`i12c_sphereAvg_subseq`);
   * the boundary crossing (`i11_boundaryVal_le`) and Theorem 11.1(2) at `q = 3`
     (`XferS11Inputs.I2c`) bound the prelimit events, and the liminf is handled as for
     SV-13.3 (`I11Close2.lean`).
4. **Second inverse moment** (`i11_canonical_cross_moment`), by DFGPS's tail-to-moment lemma.
5. **SV-13.16 / SV-14.2** (`i11_canonical_inverseHolder`): S14's `canonical_inverse_holder`
   with the profile `r^{ξQ+1}` (its (13.2) premise holds with constant 1), the length
   property and Euclidean continuity of finite curves (XFER-1). Then
   `germInverseHolder_of_SV13_16`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal

namespace PositiveQMetric.Interfaces

open Assembly

attribute [local instance] epigraphBorel

variable {p : Parameters}

/-! ## 1. Measurability of shell crossings of a Borel rule -/

theorem i11_isCompact_lsph_pair (z : Space p.d) (a b : ℝ) :
    IsCompact {k : Space p.d × Space p.d |
      k.1 ∈ HigherDimLQGMetric.DGZ.lsph z a ∧ k.2 ∈ HigherDimLQGMetric.DGZ.lsph z b} := by
  have h1 : IsCompact (HigherDimLQGMetric.DGZ.lsph z a) :=
    (HigherDimLQGMetric.DGZ.isCompact_cbox z a).of_isClosed_subset
      (HigherDimLQGMetric.DGZ.isClosed_lsph z a) sdiff_subset
  have h2 : IsCompact (HigherDimLQGMetric.DGZ.lsph z b) :=
    (HigherDimLQGMetric.DGZ.isCompact_cbox z b).of_isClosed_subset
      (HigherDimLQGMetric.DGZ.isClosed_lsph z b) sdiff_subset
  exact h1.prod h2

/-- **Shell crossings of a Borel rule are measurable functions of the field.** -/
theorem i11_measurable_cross {D : Rule p} (hB : BorelRule D) (z : Space p.d) (a b : ℝ) :
    Measurable (fun h => S13.cross (i11Metric D h) z a b) := by
  set K := {k : Space p.d × Space p.d |
    k.1 ∈ HigherDimLQGMetric.DGZ.lsph z a ∧ k.2 ∈ HigherDimLQGMetric.DGZ.lsph z b}
  refine measurable_of_Ioi fun c => ?_
  have heq : (fun h => S13.cross (i11Metric D h) z a b) ⁻¹' Ioi c =
      ⋃ q : {q : ℚ // c < ENNReal.ofReal q},
        (fun h => epi (D h)) ⁻¹' Appendix.EpigraphFun.miss K (ENNReal.ofReal q) := by
    ext h
    simp only [mem_preimage, mem_Ioi, mem_iUnion]
    constructor
    · intro hc
      obtain ⟨q, -, hcq, hqx⟩ := ENNReal.lt_iff_exists_rat_btwn.mp hc
      refine ⟨⟨q, hcq⟩, fun k hk => lt_of_lt_of_le hqx ?_⟩
      exact (iInf₂_le k.1 hk.1).trans (iInf₂_le k.2 hk.2)
    · rintro ⟨⟨q, hcq⟩, hq⟩
      refine lt_of_lt_of_le hcq ?_
      refine le_iInf₂ fun x hx => le_iInf₂ fun y hy => ?_
      exact (hq (x, y) ⟨hx, hy⟩).le
  rw [heq]
  exact MeasurableSet.iUnion fun q =>
    hB (Appendix.EpigraphFun.isOpen_miss (i11_isCompact_lsph_pair z a b) _).measurableSet

/-! ## 2. Normalizer ratios -/

/-- `r a_{ε/r}/a_ε ≥ c₀ r^{ξQ+1}` for `ε ≤ r ≤ 1` (Theorem 11.1(1) at `η = 1`). -/
theorem i11_ratio_lower (est : UniformEstimates p) :
    ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ r : Scale, r.1 ≤ 1 → ∀ ε : Scale, ε.1 ≤ r.1 →
      c₀ * r.1 ^ (p.ξ.1 * Q p + 1) ≤ r.1 * a p (S11.divScale ε r) / a p ε := by
  obtain ⟨c₀, C₀, hc₀, hC₀, hbd⟩ := est.1 1 one_pos
  refine ⟨c₀, hc₀, fun r hr1 ε hεr => ?_⟩
  have hr := r.2
  have hε0 := ε.2
  have hyx : ε.1 ≤ ε.1 / r.1 := le_div_self hε0.le hr hr1
  have hx1 : ε.1 / r.1 ≤ 1 := (div_le_one hr).mpr hεr
  obtain ⟨h1, -⟩ := S13.normalizer_ratio_bounds p hbd hε0 hyx hx1
  have hxy : ε.1 / r.1 / ε.1 = r.1⁻¹ := by field_simp
  rw [hxy] at h1
  have hδ : a p (S11.divScale ε r) / a p ε =
      a p ⟨ε.1 / r.1, hε0.trans_le hyx⟩ / a p ⟨ε.1, hε0⟩ := rfl
  have hpow : r.1 ^ (p.ξ.1 * Q p + 1) = r.1 * r.1⁻¹ ^ (χ p - 1) := by
    rw [Real.inv_rpow hr.le, ← Real.rpow_neg hr.le, χ]
    rw [show -(1 - p.ξ.1 * Q p - 1) = p.ξ.1 * Q p by ring, Real.rpow_add hr, Real.rpow_one,
      mul_comm]
  rw [mul_div_assoc, hδ, hpow, mul_left_comm]
  exact mul_le_mul_of_nonneg_left h1 hr.le

/-! ## 3. The crossing tail at every scale and centre -/

theorem i11_cubicalRadius_of_mem_lsph {z x : Space p.d} {r : ℝ} (hr : 0 < r)
    (hx : x ∈ HigherDimLQGMetric.DGZ.lsph z r) : cubicalRadius (x - z) = r := by
  have h : x ∈ {x | HigherDimLQGMetric.DGZ.linfDist z x = r} := by
    rw [S13.level_linfDist_eq_lsph z hr]; exact hx
  exact h

/-- The pure-power raw unit `u_{r,z}(h) = r^{ξQ+1} e^{ξ h_r(z)}`. -/
def i11PowUnit (p : Parameters) (r : ℝ) (z : Space p.d) (h : Distribution p.d) : ℝ :=
  r ^ (p.ξ.1 * Q p + 1) * Real.exp (p.ξ.1 * HigherDimLQGMetric.sphereAvg h r z)

theorem i11_measurable_powUnit (p : Parameters) (r : ℝ) (z : Space p.d) :
    Measurable (i11PowUnit p r z) :=
  measurable_const.mul (Real.measurable_exp.comp
    (measurable_const.mul (HigherDimLQGMetric.measurable_sphereAvg_left r z)))

theorem i11_powUnit_pos (p : Parameters) {r : ℝ} (hr : 0 < r) (z : Space p.d)
    (h : Distribution p.d) : 0 < i11PowUnit p r z h :=
  mul_pos (Real.rpow_pos_of_pos hr _) (Real.exp_pos _)

/-- **SV-13.3 at every scale `r ≤ 1` and every centre, uniformly over canonical rules**
(lower tail, cubic order). `K'` depends only on Theorem 11.1(1)–(2) constants. -/
theorem i11_canonical_cross_tail (H : XferS11Inputs p) (est : UniformEstimates p) :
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

/-! ## 4. The second inverse moment -/

/-- `ofReal t < ofReal u / Y` with `t, u > 0` forces `Y < ofReal (t⁻¹ u)`. -/
theorem i11_lt_of_lt_div {t u : ℝ} (ht : 0 < t) (hu : 0 < u) {Y : ℝ≥0∞}
    (h : ENNReal.ofReal t < ENNReal.ofReal u / Y) : Y < ENNReal.ofReal (t⁻¹ * u) := by
  by_contra hY
  have hle : ENNReal.ofReal (t⁻¹ * u) ≤ Y := not_lt.mp hY
  have hpos : 0 < t⁻¹ * u := mul_pos (inv_pos.2 ht) hu
  have h1 : ENNReal.ofReal u / Y ≤ ENNReal.ofReal u / ENNReal.ofReal (t⁻¹ * u) :=
    ENNReal.div_le_div_left hle _
  rw [← ENNReal.ofReal_div_of_pos hpos, show u / (t⁻¹ * u) = t by field_simp] at h1
  exact absurd (lt_of_lt_of_le h h1) (lt_irrefl _)

/-- The pure-power profile `c_r = r^{ξQ+1}` of S14's `profileUnit`. -/
def i11PowProfile (p : Parameters) : ℝ → ℝ := fun r => r ^ (p.ξ.1 * Q p + 1)

/-- **SV-13.3's second inverse moment at every scale `r ≤ 1` and centre, in the unit
`r^{ξQ+1} e^{ξ h_r(z)}`, uniformly over canonical rules.** -/
theorem i11_canonical_cross_moment (H : XferS11Inputs p) (est : UniformEstimates p) :
    ∃ M : ℝ≥0∞, M < ⊤ ∧ ∀ D : Rule p, Canonical p D → ∀ r : Scale, r.1 ≤ 1 →
      ∀ z : Space p.d,
        ∫⁻ h, (ENNReal.ofReal (S14.profileUnit (i11PowProfile p) p.ξ.1 h r z) /
          S13.cross (D h).toExtMetric z r.1 (2 * r.1)) ^ (2 : ℝ)
            ∂HigherDimLQGMetric.normLGFLaw p.d ≤ M := by
  obtain ⟨K', hK', htail⟩ := i11_canonical_cross_tail H est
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

/-! ## 5. SV-14.2 / SV-13.16 for canonical rules -/

/-- **SV-14.2 for every canonical rule**: a deterministic inverse-Hölder exponent and, almost
surely, a compact inverse-Hölder bound (`S13.SV13_16Input`). It uses S14's
`canonical_inverse_holder` with the profile `r^{ξQ+1}`, whose (13.2) premise holds with
constant one. -/
theorem i11_canonical_inverseHolder (H : XferS11Inputs p) (est : UniformEstimates p)
    {D : Rule p} (hD : Canonical p D) :
    S13.SV13_16Input (HigherDimLQGMetric.normLGFLaw p.d) D := by
  obtain ⟨M, hM, hmom⟩ := i11_canonical_cross_moment H est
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
  · exact xfer_ae_isLength H hD
  · filter_upwards [I13CanonicalBoundedBallsInput_holds H D hD, xfer_ae_isLength H hD]
      with h hBh hLh γ hγ _
    have hval := (i11_unitSpeedGeodesic_of_balls (D h) hLh hBh).1
    exact hval.comp_continuousOn hγ.2

/-- **SV-14.2's `GermInverseHolder` for every canonical rule**, in the coordinates of S14. -/
theorem i11_canonical_germInverseHolder (H : XferS11Inputs p) (est : UniformEstimates p)
    {D : Rule p} (hD : Canonical p D) :
    ∃ α : ℝ, 0 < α ∧ ∀ᵐ h ∂i11Law p,
      S14.GermInverseHolder (S14.LSCMetric.toFin (D h)).toExtMetric α :=
  S14.germInverseHolder_of_SV13_16 _ D (i11_canonical_inverseHolder H est hD)

/-! ## 6. SV-14.18 for a canonical pair from Lemma 2.9's density alone -/

/-- **The only remaining piece of SV-14.18 for a pair of canonical rules**: Lemma 2.9's
every-point density of mixed successes (`S14.AnnularMixedDensityInput`) at the pinned law, in
S14's coordinates. This is E-24's / INDEP-1's consumer conclusion. INDEP-1 proved it for
the pair `(D, D)` on the noise-keeping coupling; finding F9 (two canonical rules, through
the locality route) and PR-SV-14's F2 (`MeshCoreEventBound` on rational annuli, for
SV-14.14's event bound) remain. Owners: INDEP-1, PR-SV-14. -/
def I11DensityInput (p : Parameters) (D E : Rule p) (cD cE : ℝ → ℝ) : Prop :=
  S14.AnnularMixedDensityInput (i11Law p) (fun h => (S14.LSCMetric.toFin (D h)).toExtMetric)
    (fun h => (S14.LSCMetric.toFin (E h)).toExtMetric) cD cE

theorem i11_denseSplit_of_density (H : XferS11Inputs p) (est : UniformEstimates p)
    {D E : Rule p} (hD : Canonical p D) (hE : Canonical p E) {cD cE : ℝ → ℝ}
    (hdens : I11DensityInput p D E cD cE) : I11DenseSplitInput p D E cD cE := by
  obtain ⟨αD, hαD, hgD⟩ := i11_canonical_germInverseHolder H est hD
  obtain ⟨αE, hαE, hgE⟩ := i11_canonical_germInverseHolder H est hE
  exact ⟨αD, αE, hαD, hαE, hgD.and hgE, hdens⟩

/-! ## 7. The restated interface -/

/-- The per-pair inputs after round 4, with SV-14.18 reduced to Lemma 2.9's density.
* Lemma 2.9's mixed-success density, both orders (INDEP-1 F9 / PR-SV-14 F2).
* Lemma 2.9 on Lemma 13.29's capped-witness labels, both orders (E-24 / PR-SV-18;
  INDEP-1 F9).
* Lemma 13.14 spans in the raw unit, both orders (PR-SV-15).
* SV-18's scene data (PR-SV-18 run c4).
The common profile is a rescaling profile of `E` (satisfiable, `i11_exists_rescalingProfile`). -/
def I11Close4PairInputs (p : Parameters) (D E : Rule p) : Prop :=
  ∃ (c cD cE : ℝ → ℝ) (aUp AUp pUp aRev ARev pRev : ℝ),
    (∀ r, 0 ≤ c r) ∧ I11RescalingProfile p E c ∧
    (∀ r, 0 < r → 0 < cD r) ∧ (∀ r, 0 < r → 0 < cE r) ∧
    0 < aUp ∧ aUp ≤ AUp ∧ 0 < pUp ∧ 0 < aRev ∧ aRev ≤ ARev ∧ 0 < pRev ∧
    I11DensityInput p D E cD cE ∧ I11DensityInput p E D cE cD ∧
    I11LabelConcentrationInput p D E c (i11Upper p D E) aUp AUp pUp ∧
    I11SpanEnvelopeInput p D c AUp ∧
    I11LabelConcentrationInput p E D c (i11Upper p E D) aRev ARev pRev ∧
    I11SpanEnvelopeInput p E c ARev ∧
    I11SceneInputs p D E c AUp pUp ARev pRev

/-- The remaining per-pair inputs, for every pair of canonical `PreStrong` rules. -/
def I11Close4Inputs (p : Parameters) : Prop :=
  ∀ D E : Rule p, Canonical p D → PreStrong p D → Canonical p E → PreStrong p E →
    I11Close4PairInputs p D E

theorem i11_close3SplitInputs_of_close4 (H : XferS11Inputs p) (est : UniformEstimates p)
    (hrest : I11Close4Inputs p) : I11Close3SplitInputs p := by
  intro D E hD hDpre hE hEpre
  obtain ⟨c, cD, cE, aUp, AUp, pUp, aRev, ARev, pRev, hc0, hprof, hcD, hcE,
    haUp, haAUp, hpUp, haRev, haARev, hpRev, hdDE, hdED,
    hlabelUp, hspanUp, hlabelRev, hspanRev, hscene⟩ := hrest D E hD hDpre hE hEpre
  exact ⟨c, cD, cE, aUp, AUp, pUp, aRev, ARev, pRev, hc0, hprof, hcD, hcE,
    haUp, haAUp, hpUp, haRev, haARev, hpRev,
    i11_denseSplit_of_density H est hD hE hdDE, i11_denseSplit_of_density H est hE hD hdED,
    hlabelUp, hspanUp, hlabelRev, hspanRev, hscene⟩

/-- **Assembly row I11, round 4, final form.** The hypotheses are:
* XFER-1's bundle;
* Theorem 11.1's normalizer ratios (`UniformEstimates p`, I06's conclusion, which assembly
  derives before I11);
* the radius-one occupation input;
* the per-pair inputs `I11Close4Inputs`.

SV-14.2 (canonical inverse-Hölder exponents) is proved here. The interface statement is
unchanged. -/
theorem i11_holds_close4 (p : Parameters) (H : XferS11Inputs p) (est : UniformEstimates p)
    (hU : I11UniformOccupationInput p) (hrest : I11Close4Inputs p) :
    CanonicalRigidityStatement p :=
  i11_holds_close3_split p H hU (i11_close3SplitInputs_of_close4 H est hrest)

end PositiveQMetric.Interfaces

#print axioms PositiveQMetric.Interfaces.i11_measurable_cross
#print axioms PositiveQMetric.Interfaces.i11_ratio_lower
#print axioms PositiveQMetric.Interfaces.i11_canonical_cross_tail
#print axioms PositiveQMetric.Interfaces.i11_canonical_cross_moment
#print axioms PositiveQMetric.Interfaces.i11_canonical_inverseHolder
#print axioms PositiveQMetric.Interfaces.i11_canonical_germInverseHolder
#print axioms PositiveQMetric.Interfaces.i11_holds_close4
