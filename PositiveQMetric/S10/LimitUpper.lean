import PositiveQMetric.S10.LimitShellMeas
import PositiveQMetric.S08.PrelimitMetric
import PositiveQMetric.Bridges.F0.Common
import PositiveQMetric.Bridges.F0.S19
import PositiveQMetric.Interfaces.TransferProjection

/-!
# PR-SV-10 round 4: Theorem 11.1(3) for coupled limits, at every scale and centre

For a coupled LFPP limit `C` along `ε`, every fixed unit point geometry `(V, x, y)` (V open
connected) and every compact `Kc ⊇ V`, the limit's distance in any region containing the rescaled
compact `w + ρ Kc`, normalized by the tight profile and the sphere average,
`D(w + ρx, w + ρy; W) / (c_ρ e^{ξ h_ρ(w)})`, has a bounded `2q`-th moment, uniformly in `ρ`, `w`,
`ε` and `C`, with `q` from `UniformEstimates` item 3 (`s10l_raw_upper_moment`).

Proof (paper, Theorem 11.1(3), transferred to the limit):
* in A.4's epigraph topology the compact weighted distance is lsc (`s10l_lsc_weighted`), so a.s.
  `D(·,·; w + ρ Kc) ≤ liminf D_n(·,·; w + ρ Kc)`, `D_n` the normalized prelimit metrics;
* `D_n(·,·; w + ρKc) ≤ a(ε_n)^{-1} D_{ε_n}(·,·; w + ρV)` (internal distance of the shared prelimit
  metric, `approximation_internal_le`), and `lfppDistanceIn_affine` rescales it to
  `u_n(ρ) e^{ξ h^n_ρ(w)} X_n` with `X_n` the normalized unit-geometry distance of the re-pinned
  field, which has the law of the pinned field (`i12c_map_normAffine`);
* along a subsequence with `u_n(ρ) < 3 c_ρ` (`s10l_frequently_unit_lt`) and convergent sphere
  averages (`i12c_sphereAvg_subseq`), the normalized limit is `≤ liminf 4 X_{n_k}`, and Fatou with
  `UniformEstimates` item 3 bounds its moment.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace PositiveQMetric.S14

open S11 Bridges Interfaces Assembly

attribute [local instance] epigraphBorel

variable {p : Parameters}

/-- The normalized prelimit `a(ε)^{-1} D_ε(h)` as a metric value. -/
def s10lPre (p : Parameters) (ε : Scale) (h : Distribution p.d) : MetricValue p :=
  (approximationLSCMetric p.ξ.1 p.ρ ε h).scaleR (inv_pos.mpr (a_pos' p ε))

theorem s10l_epi_pre (ε : Scale) (h : Distribution p.d) : epi (s10lPre p ε h) = epiVal p ε h := by
  ext z
  rw [xfer_epiVal_apply]
  rfl

/-- Lsc functions of the metric are eventually above their value along epi-convergent metrics. -/
theorem s10l_eventually_lt_of_lsc {Φ : S10lMet p → ℝ≥0∞} (hΦ : LowerSemicontinuous Φ)
    {M : MetricValue p} {Mn : ℕ → MetricValue p}
    (hM : Tendsto (fun n => epi (Mn n)) atTop (𝓝 (epi M))) {b : ℝ≥0∞} (hb : b < Φ M) :
    ∀ᶠ n in atTop, b < Φ (Mn n) := by
  obtain ⟨O, hO, hOe⟩ := isOpen_induced_iff.mp (hΦ.isOpen_preimage b)
  have hMO : epi M ∈ O := by
    have : M ∈ Φ ⁻¹' Ioi b := hb
    rw [← hOe] at this
    exact this
  filter_upwards [hM (hO.mem_nhds hMO)] with n hn
  exact (Set.ext_iff.mp hOe (Mn n)).mp hn

/-- **The prelimit bound in unit coordinates.** The normalized prelimit distance in a compact
`K ⊇ w + ρV` is at most `u(ρ) e^{ξ h_ρ(w)}` times the normalized unit-geometry distance of the
re-pinned field. -/
theorem s10l_pre_le (ε ρ : Scale) (w : Space p.d) (h : Distribution p.d)
    (V : TopologicalSpace.Opens (Space p.d)) {x y : Space p.d} (hx : x ∈ V) (hy : y ∈ V)
    {K : Set (Space p.d)} (hVK : (fun u => w + ρ.1 • u) '' (V : Set (Space p.d)) ⊆ K) :
    (s10lPre p ε h).toExtMetric.weightedDistOn (fun _ => 1) K (w + ρ.1 • x, w + ρ.1 • y) ≤
      ENNReal.ofReal (ρ.1 * a p (divScaleF ε ρ) / a p ε *
        Real.exp (p.ξ.1 * HigherDimLQGMetric.sphereAvg h ρ.1 w)) *
        (ENNReal.ofReal (a p (divScaleF ε ρ))⁻¹ * lfppDistanceIn p.ξ.1 p.ρ (divScaleF ε ρ)
          (i12cNormAffine ρ w h) V x y) := by
  set A : Space p.d → Space p.d := fun u => w + ρ.1 • u
  have hAo : IsOpen (A '' (V : Set (Space p.d))) :=
    ((Homeomorph.smulOfNeZero ρ.1 ρ.2.ne').trans (Homeomorph.addLeft w)).isOpenMap _ V.isOpen
  have hx' : A x ∈ A '' (V : Set (Space p.d)) := mem_image_of_mem A hx
  have hy' : A y ∈ A '' (V : Set (Space p.d)) := mem_image_of_mem A hy
  have hA := a_pos' p ε
  have hA' := a_pos' p (divScaleF ε ρ)
  set E := (approximationLSCMetric p.ξ.1 p.ρ ε h).toExtMetric
  have h1 : (s10lPre p ε h).toExtMetric.weightedDistOn (fun _ => 1) K (A x, A y) ≤
      (s10lPre p ε h).toExtMetric.weightedDistOn (fun _ => 1) (A '' (V : Set (Space p.d)))
        (A x, A y) := ExtMetric.weightedDistOn_anti _ _ hVK _
  have h2 : (s10lPre p ε h).toExtMetric.weightedDistOn (fun _ => 1) (A '' (V : Set (Space p.d)))
      (A x, A y) = ENNReal.ofReal (a p ε)⁻¹ * E.weightedDistOn (fun _ => 1)
        (A '' (V : Set (Space p.d))) (A x, A y) := by
    unfold s10lPre
    rw [LSCMetric.toExtMetric_scaleR, Bridges.weightedDistOn_scaleR]
  have h3 : E.weightedDistOn (fun _ => 1) (A '' (V : Set (Space p.d))) (A x, A y) ≤
      lfppDistanceIn p.ξ.1 p.ρ ε h (A '' (V : Set (Space p.d))) (A x) (A y) := by
    have := E.weightedDistOn_const (A '' (V : Set (Space p.d))) one_pos ⟨A x, hx'⟩ ⟨A y, hy'⟩
    rw [ENNReal.ofReal_one, one_mul] at this
    rw [this]
    exact approximation_internal_le p.ξ.1 p.ρ ε h hAo (A x) (A y) hx' hy'
  have h4 := lfppDistanceIn_affine p.ξ.1 p.ρ ε ρ h w (HigherDimLQGMetric.sphereAvg h ρ.1 w)
    (V : Set (Space p.d)) x y
  calc (s10lPre p ε h).toExtMetric.weightedDistOn (fun _ => 1) K (w + ρ.1 • x, w + ρ.1 • y)
      ≤ ENNReal.ofReal (a p ε)⁻¹ *
          lfppDistanceIn p.ξ.1 p.ρ ε h (A '' (V : Set (Space p.d))) (A x) (A y) := by
        refine h1.trans ?_
        rw [h2]
        gcongr
    _ = ENNReal.ofReal (a p ε)⁻¹ * (ENNReal.ofReal ρ.1 *
          ENNReal.ofReal (Real.exp (p.ξ.1 * HigherDimLQGMetric.sphereAvg h ρ.1 w)) *
          lfppDistanceIn p.ξ.1 p.ρ (divScaleF ε ρ) (i12cNormAffine ρ w h) V x y) := by
        rw [h4]
        rfl
    _ = _ := by
        set e := Real.exp (p.ξ.1 * HigherDimLQGMetric.sphereAvg h ρ.1 w)
        set L := lfppDistanceIn p.ξ.1 p.ρ (divScaleF ε ρ) (i12cNormAffine ρ w h) V x y
        set u := ρ.1 * a p (divScaleF ε ρ) / a p ε
        have hu : 0 ≤ u := (div_pos (mul_pos ρ.2 hA') hA).le
        have e1 : (a p ε)⁻¹ * ρ.1 = u * (a p (divScaleF ε ρ))⁻¹ := by
          simp only [u]
          field_simp
        rw [ENNReal.ofReal_mul hu]
        calc ENNReal.ofReal (a p ε)⁻¹ * (ENNReal.ofReal ρ.1 * ENNReal.ofReal e * L)
            = ENNReal.ofReal ((a p ε)⁻¹ * ρ.1) * ENNReal.ofReal e * L := by
              rw [ENNReal.ofReal_mul (inv_nonneg.mpr hA.le)]
              ring
          _ = ENNReal.ofReal u * ENNReal.ofReal (a p (divScaleF ε ρ))⁻¹ * ENNReal.ofReal e * L := by
              rw [e1, ENNReal.ofReal_mul hu]
          _ = _ := by ring

/-- The normalized unit-geometry prelimit distance of the re-pinned field. -/
def s10lX (p : Parameters) (ε ρ : Scale) (w : Space p.d) (V : Set (Space p.d)) (x y : Space p.d)
    (h : Distribution p.d) : ℝ≥0∞ :=
  ENNReal.ofReal (a p (divScaleF ε ρ))⁻¹ *
    lfppDistanceIn p.ξ.1 p.ρ (divScaleF ε ρ) (i12cNormAffine ρ w h) V x y

/-- **The pointwise liminf bound** along a subsequence with small units and convergent sphere
averages. -/
theorem s10l_upper_pointwise {ε : ℕ → Scale} {C : Coupling p} (hC : IsCoupledLimit p ε C)
    (ρ : Scale) (w : Space p.d) (V : TopologicalSpace.Opens (Space p.d)) {x y : Space p.d}
    (hx : x ∈ V) (hy : y ∈ V) {K W : Set (Space p.d)} (hK : IsCompact K)
    (hVK : (fun u => w + ρ.1 • u) '' (V : Set (Space p.d)) ⊆ K) (hW : K ⊆ W)
    {c : ℝ} (hc : 0 < c) (nk : ℕ → ℕ) (hnk : StrictMono nk)
    (hu : ∀ k, s10lUnit p ε ρ.1 (nk k) < 3 * c)
    (hsph : ∀ᵐ ω ∂C.P, Tendsto (fun k => HigherDimLQGMetric.sphereAvg (C.fields (nk k) ω) ρ.1 w)
      atTop (𝓝 (HigherDimLQGMetric.sphereAvg (C.field ω) ρ.1 w))) :
    ∀ᵐ ω ∂C.P, (C.metric ω).toExtMetric.weightedDistOn (fun _ => 1) W
        (w + ρ.1 • x, w + ρ.1 • y) / ENNReal.ofReal (c * Real.exp (p.ξ.1 *
          HigherDimLQGMetric.sphereAvg (C.field ω) ρ.1 w)) ≤
      liminf (fun k => 4 * s10lX p (ε (nk k)) ρ w V x y (C.fields (nk k) ω)) atTop := by
  have hc2 : Continuous fun M : S10lMet p => (M, (w + ρ.1 • x, w + ρ.1 • y)) :=
    continuous_id.prodMk continuous_const
  have hΦ := (s10l_lsc_weighted p continuous_const (fun _ => one_pos) hK).comp hc2
  filter_upwards [hC.2.2.2.2.2.2, hsph] with ω hω hsω
  have hepi : Tendsto (fun k => epi (s10lPre p (ε (nk k)) (C.fields (nk k) ω))) atTop
      (𝓝 (epi (C.metric ω))) := by
    have h0 := (xfer_tendsto_epi_of_epiConverges hω.2).comp hnk.tendsto_atTop
    refine h0.congr fun k => ?_
    simp only [Function.comp_apply, s10l_epi_pre]
  have hs0 : 0 < c * Real.exp (p.ξ.1 * HigherDimLQGMetric.sphereAvg (C.field ω) ρ.1 w) :=
    mul_pos hc (Real.exp_pos _)
  have hN0 : ENNReal.ofReal (c * Real.exp (p.ξ.1 *
      HigherDimLQGMetric.sphereAvg (C.field ω) ρ.1 w)) ≠ 0 := (ENNReal.ofReal_pos.mpr hs0).ne'
  have hexp : ∀ᶠ k in atTop, Real.exp (p.ξ.1 * HigherDimLQGMetric.sphereAvg
      (C.fields (nk k) ω) ρ.1 w) < 4 / 3 * Real.exp (p.ξ.1 *
        HigherDimLQGMetric.sphereAvg (C.field ω) ρ.1 w) := by
    have ht := (Real.continuous_exp.tendsto _).comp (hsω.const_mul p.ξ.1)
    exact ht.eventually (gt_mem_nhds (by linarith [Real.exp_pos (p.ξ.1 *
      HigherDimLQGMetric.sphereAvg (C.field ω) ρ.1 w)]))
  have hup : ∀ᶠ k in atTop, (s10lPre p (ε (nk k)) (C.fields (nk k) ω)).toExtMetric.weightedDistOn
      (fun _ => 1) K (w + ρ.1 • x, w + ρ.1 • y) ≤
      ENNReal.ofReal (c * Real.exp (p.ξ.1 * HigherDimLQGMetric.sphereAvg (C.field ω) ρ.1 w)) *
        (4 * s10lX p (ε (nk k)) ρ w V x y (C.fields (nk k) ω)) := by
    filter_upwards [hexp] with k hk
    refine (s10l_pre_le (ε (nk k)) ρ w (C.fields (nk k) ω) V hx hy hVK).trans ?_
    have hu' := hu k
    rw [s10lUnit_of_pos p ε ρ.2] at hu'
    have hle : ρ.1 * a p (divScaleF (ε (nk k)) ρ) / a p (ε (nk k)) * Real.exp (p.ξ.1 *
        HigherDimLQGMetric.sphereAvg (C.fields (nk k) ω) ρ.1 w) ≤
          c * Real.exp (p.ξ.1 * HigherDimLQGMetric.sphereAvg (C.field ω) ρ.1 w) * 4 := by
      calc _ ≤ 3 * c * (4 / 3 * Real.exp (p.ξ.1 *
            HigherDimLQGMetric.sphereAvg (C.field ω) ρ.1 w)) :=
            mul_le_mul hu'.le hk.le (Real.exp_pos _).le (by positivity)
        _ = _ := by ring
    calc _ ≤ ENNReal.ofReal (c * Real.exp (p.ξ.1 *
          HigherDimLQGMetric.sphereAvg (C.field ω) ρ.1 w) * 4) *
            s10lX p (ε (nk k)) ρ w V x y (C.fields (nk k) ω) := by
          unfold s10lX
          gcongr
      _ = _ := by
          rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_ofNat]
          ring
  refine le_of_forall_lt fun b hb => ?_
  obtain ⟨b', hbb', hb'⟩ := exists_between hb
  have h1 := (ENNReal.mul_lt_of_lt_div hb').trans_le
    (ExtMetric.weightedDistOn_anti (C.metric ω).toExtMetric (fun _ => (1 : ℝ)) hW
      (w + ρ.1 • x, w + ρ.1 • y))
  have h2 := s10l_eventually_lt_of_lsc hΦ hepi h1
  have h3 : ∀ᶠ k in atTop, b' < 4 * s10lX p (ε (nk k)) ρ w V x y (C.fields (nk k) ω) := by
    filter_upwards [h2, hup] with k hk1 hk2
    have h4 := hk1.trans_le hk2
    by_contra hcon
    have h5 := mul_le_mul_right (not_lt.mp hcon) (ENNReal.ofReal (c * Real.exp (p.ξ.1 *
      HigherDimLQGMetric.sphereAvg (C.field ω) ρ.1 w)))
    rw [mul_comm _ b'] at h5
    exact absurd h4 (not_lt.mpr h5)
  exact hbb'.trans_le (le_liminf_of_le (by isBoundedDefault) (h3.mono fun k hk => hk.le))

/-- **Theorem 11.1(3) for coupled limits, uniformly in scale and centre**, with the tight
profile of the coupling's cutoff sequence and the sphere average at the centre. -/
theorem s10l_raw_upper_moment (est : UniformEstimates p) :
    ∃ q : ℝ, 0 < q ∧ ∀ (V : TopologicalSpace.Opens (Space p.d)),
      IsConnected (V : Set (Space p.d)) → ∀ x y : Space p.d, x ∈ V → y ∈ V →
      ∀ Kc : Set (Space p.d), IsCompact Kc → (V : Set (Space p.d)) ⊆ Kc →
      ∃ M : ℝ≥0∞, M ≠ ⊤ ∧ ∀ (ε : ℕ → Scale) (C : Coupling p), IsCoupledLimit p ε C →
        ∀ (ρ : Scale) (w : Space p.d) (W : Set (Space p.d)),
          (fun u => w + ρ.1 • u) '' Kc ⊆ W →
          ∫⁻ ω, ((C.metric ω).toExtMetric.weightedDistOn (fun _ => 1) W
              (w + ρ.1 • x, w + ρ.1 • y) /
            ENNReal.ofReal (s10lProfile p ε ρ.1 * Real.exp (p.ξ.1 *
              HigherDimLQGMetric.sphereAvg (C.field ω) ρ.1 w))) ^ q ∂C.P ≤ M := by
  obtain ⟨-, -, qe, β, hqe, hβ, hpt, -⟩ := id est
  refine ⟨2 * qe, by positivity, fun V hV x y hx hy Kc hKc hVK => ?_⟩
  obtain ⟨Cg, hCg, hbound⟩ := hpt V hV x y hx hy
  refine ⟨ENNReal.ofReal 4 ^ (2 * qe) * ENNReal.ofReal Cg,
    ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg (by positivity) ENNReal.ofReal_ne_top)
      ENNReal.ofReal_ne_top, fun ε C hC ρ w W hW => ?_⟩
  have hP := hC.2.1
  have hε0 : Tendsto (fun n => (ε n).1) atTop (𝓝 0) := tendsto_comap_iff.mp hC.1
  have hq0 : (0 : ℝ) < 2 * qe := by positivity
  have hc : 0 < s10lProfile p ε ρ.1 := s10lProfile_pos p est hε0 ρ.2
  obtain ⟨ψ, hψ, hψu⟩ := extraction_of_frequently_atTop (s10l_frequently_unit_lt p est hε0 ρ.2)
  have hconvψ : ∀ᵐ ω ∂C.P, ∀ φ' : Test p.d,
      Tendsto (fun k => C.fields (ψ k) ω φ') atTop (𝓝 (C.field ω φ')) :=
    hC.2.2.2.2.2.2.mono fun ω hω φ' => (hω.1 φ').comp hψ.tendsto_atTop
  obtain ⟨φ, hφ, hsph⟩ := i12c_sphereAvg_subseq (s19_two_le_dim p) C.P
    (fun k => C.fields (ψ k)) C.field (fun k => hC.2.2.1 (ψ k)) ⟨hC.2.2.2.1, hC.2.2.2.2.1⟩
    hconvψ ρ.1 ρ.2 w
  have hnk : StrictMono fun k => ψ (φ k) := hψ.comp hφ
  have hK : IsCompact ((fun u => w + ρ.1 • u) '' Kc) := hKc.image (by fun_prop)
  have hpw := s10l_upper_pointwise hC ρ w V hx hy hK (image_mono hVK) hW hc
    (fun k => ψ (φ k)) hnk (fun k => hψu (φ k)) hsph
  let X : ℕ → C.Ω → ℝ≥0∞ := fun k ω => s10lX p (ε (ψ (φ k))) ρ w V x y (C.fields (ψ (φ k)) ω)
  have hTm : ∀ k, Measurable fun g => s10lX p (ε (ψ (φ k))) ρ w V x y g := fun k =>
    (measurable_lfppDistanceIn p.ξ.1 p.ρ _ V.isOpen x y).comp
      (i12c_measurable_normAffine ρ w) |>.const_mul _
  have hXm : ∀ k, Measurable (X k) := fun k => (hTm k).comp (hC.2.2.1 (ψ (φ k))).1
  have hεk : ∀ᶠ k in atTop, (divScaleF (ε (ψ (φ k))) ρ).1 ≤ 1 := by
    have h0 : Tendsto (fun k => (ε (ψ (φ k))).1 / ρ.1) atTop (𝓝 0) := by
      simpa using (hε0.comp hnk.tendsto_atTop).div_const ρ.1
    exact h0.eventually (ge_mem_nhds one_pos)
  have hXint : ∀ᶠ k in atTop, ∫⁻ ω, X k ω ^ (2 * qe) ∂C.P ≤ ENNReal.ofReal Cg := by
    filter_upwards [hεk] with k hk
    have hlawk : C.P.map (C.fields (ψ (φ k))) = HigherDimLQGMetric.normLGFLaw p.d :=
      (hC.2.2.1 (ψ (φ k))).2
    calc ∫⁻ ω, X k ω ^ (2 * qe) ∂C.P
        = ∫⁻ g, s10lX p (ε (ψ (φ k))) ρ w V x y g ^ (2 * qe)
            ∂(C.P.map (C.fields (ψ (φ k)))) := by
          rw [lintegral_map ((hTm k).pow_const _) (hC.2.2.1 (ψ (φ k))).1]
      _ = ∫⁻ g, s10lX p (ε (ψ (φ k))) ρ w V x y g ^ (2 * qe)
            ∂(HigherDimLQGMetric.normLGFLaw p.d) := by rw [hlawk]
      _ = ∫⁻ g, (ENNReal.ofReal (a p (divScaleF (ε (ψ (φ k))) ρ))⁻¹ * lfppDistanceIn p.ξ.1 p.ρ
            (divScaleF (ε (ψ (φ k))) ρ) g V x y) ^ (2 * qe)
            ∂((HigherDimLQGMetric.normLGFLaw p.d).map (i12cNormAffine ρ w)) := by
          rw [lintegral_map ((measurable_lfppDistanceIn p.ξ.1 p.ρ _ V.isOpen x y).const_mul _
            |>.pow_const _) (i12c_measurable_normAffine ρ w)]
          rfl
      _ ≤ ENNReal.ofReal Cg := by
          rw [i12c_map_normAffine]
          exact hbound _ hk
  have hmono : Monotone fun t : ℝ≥0∞ => t ^ (2 * qe) := fun a b hab =>
    ENNReal.rpow_le_rpow hab hq0.le
  calc _ ≤ ∫⁻ ω, liminf (fun k => (4 * X k ω) ^ (2 * qe)) atTop ∂C.P := by
        refine lintegral_mono_ae (hpw.mono fun ω hω => ?_)
        calc _ ≤ (liminf (fun k => 4 * X k ω) atTop) ^ (2 * qe) := ENNReal.rpow_le_rpow hω hq0.le
          _ = liminf (fun k => (4 * X k ω) ^ (2 * qe)) atTop :=
              hmono.map_liminf_of_continuousAt _ ENNReal.continuous_rpow_const.continuousAt
    _ ≤ liminf (fun k => ∫⁻ ω, (4 * X k ω) ^ (2 * qe) ∂C.P) atTop :=
        lintegral_liminf_le fun k => ((hXm k).const_mul 4).pow_const _
    _ ≤ ENNReal.ofReal 4 ^ (2 * qe) * ENNReal.ofReal Cg := by
        refine liminf_le_of_frequently_le' (hXint.mono fun k hk => ?_).frequently
        calc ∫⁻ ω, (4 * X k ω) ^ (2 * qe) ∂C.P = 4 ^ (2 * qe) * ∫⁻ ω, X k ω ^ (2 * qe) ∂C.P := by
              simp_rw [ENNReal.mul_rpow_of_nonneg _ _ hq0.le]
              exact lintegral_const_mul _ ((hXm k).pow_const _)
          _ ≤ ENNReal.ofReal 4 ^ (2 * qe) * ENNReal.ofReal Cg := by
              rw [ENNReal.ofReal_ofNat]
              gcongr

end PositiveQMetric.S14

#print axioms PositiveQMetric.S14.s10l_upper_pointwise
#print axioms PositiveQMetric.S14.s10l_raw_upper_moment
