import PositiveQMetric.S18.T18PDc3cUnit
import PositiveQMetric.S21.ShellQuantileCanonicalQ
import PositiveQMetric.S01.Asm6S10LimitInverse
import PositiveQMetric.S01.T15ConvA15
import PositiveQMetric.S10.LimitPowerFine
import PositiveQMetric.S10.LimitProfileEta

/-!
# D3c-Ratio: (13.2) for the record's rescaling profiles, removing D3c-hlo's hypothesis

Target: `T18PDc3cProfileLowerRatio p c` (`S18/T18PDc3cUnit.lean`), the lower half of (13.2) at
`η = 1`, for every rescaling profile `c` of a canonical rule `E` (`I11RescalingProfile p E c`,
the profile field 4's record carries), under `0 < Q p`.

Route: **every rescaling profile is within constant factors of the tight profile**
`P = s10lRuleProfile p E` (`½ liminf_n r a_{ε_n/r}/a_{ε_n}` along `E`'s own cutoff sequence,
PR-SV-10), for which both halves of (13.2) are proved (`s10l_profile_ratio_eta`, Theorem 11.1(1)).
Fix `R > 0`, the points `x₁ = (1,…,1)`, `x₂ = (2,…,2)` (cubical radii `1`, `2`), and compare the
two units `c_R e^{ξ h_R(0)}` and `P_R e^{ξ h_R(0)}` on the single quantity `E(Rx₁, Rx₂)`:

* *upper, `c`-unit* (`t18pdcr_upper_c`): `E(Rx₁,Rx₂) = c_R e^{ξ h_R(0)} E^{(R)}_{T_R h}(x₁,x₂)` and
  canonical rules have a uniform point upper tail (`canonicalPointUpperTail_of_xferA15`), with
  `T_R` preserving the pinned law (`s19_map_normalizedDilation`);
* *lower, `c`-unit*: Lemma 13.2's quantile in the rescaling-profile unit
  (`s21sq_canonical_annulus_of_profileA`);
* *lower, `P`-unit*: Theorem 11.1(2) for the coupled limit at every scale
  (`s10l_raw_cross_tailA6`), through `cross ≤ E(Rx₁,Rx₂)`;
* *upper, `P`-unit* (`t18pdcr_upper_P`): Theorem 11.1(3) for the coupled limit at every scale
  (`s10l_raw_upper_moment`) and Markov.

Each pair of opposite bounds holds simultaneously with probability `≥ 1/2` on `E`'s coupling, so a
common sample gives `P_R ≤ K c_R` and `c_R ≤ K P_R` with `K` independent of `R`
(`t18pdcr_profile_comparable`). Hence `c` satisfies the full (13.2) (`t18pdcr_s19RawScale`,
`t18pdcr_rawProfileRatio`), and the target follows (`t18pdc3c_profileLowerRatio_holds`).
`t18pdc3c_hlo_event_of_pos` is `t18pdc3c_hlo_event` with its named hypothesis discharged.

All inputs are proved under `0 < Q p`: `XferS11InputsA p` (`s21sq_xferA_of_pos`) and
`UniformEstimates p` (`s09_uniformEstimates_holds`).
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal

namespace PositiveQMetric

open Assembly Interfaces

attribute [local instance] epigraphBorel

variable {p : Parameters}

/-! ## The two reference points -/

/-- `x₁ = (1, …, 1)`: cubical radius `1`. -/
def t18pdcrX1 (p : Parameters) : Space p.d := S14.coordEquiv p.d (fun _ => 1)

/-- `x₂ = (2, …, 2)`: cubical radius `2`. -/
def t18pdcrX2 (p : Parameters) : Space p.d := S14.coordEquiv p.d (fun _ => 2)

theorem t18pdcr_dim_pos (p : Parameters) : 0 < p.d := by have := p.dimension; omega

theorem t18pdcr_norm_const (p : Parameters) (a : ℝ) (ha : 0 ≤ a) :
    ‖(fun _ => a : Fin p.d → ℝ)‖ = a := by
  have : Nonempty (Fin p.d) := ⟨⟨0, t18pdcr_dim_pos p⟩⟩
  rw [pi_norm_const, Real.norm_of_nonneg ha]

theorem t18pdcr_cubicalRadius_X1 (p : Parameters) : cubicalRadius (t18pdcrX1 p) = 1 :=
  t18pdcr_norm_const p 1 zero_le_one

theorem t18pdcr_cubicalRadius_X2 (p : Parameters) : cubicalRadius (t18pdcrX2 p) = 2 :=
  t18pdcr_norm_const p 2 zero_le_two

theorem t18pdcr_mem_lsph (p : Parameters) {R a : ℝ} (hR : 0 < R) (ha : 0 < a)
    (x : Space p.d) (hx : cubicalRadius x = a) :
    R • x ∈ HigherDimLQGMetric.DGZ.lsph (0 : Space p.d) (a * R) := by
  rw [S14.mem_lsph_iff _ (mul_pos ha hR)]
  have h1 := i11_cubicalRadius_smul R x
  rw [hx, abs_of_pos hR] at h1
  have h0 : (S14.coordEquiv p.d).symm (0 : Space p.d) = 0 := rfl
  rw [h0, sub_zero]
  change cubicalRadius (R • x) = a * R
  rw [h1, mul_comm]

/-- The ambient crossing of `{R ≤ ρ ≤ 2R}` is at most the distance between `Rx₁` and `Rx₂`. -/
theorem t18pdcr_cross_le (p : Parameters) (D : ExtMetric (Space p.d)) {R : ℝ} (hR : 0 < R) :
    S13.cross D 0 R (2 * R) ≤ D (R • t18pdcrX1 p, R • t18pdcrX2 p) := by
  have h1 := t18pdcr_mem_lsph p hR one_pos _ (t18pdcr_cubicalRadius_X1 p)
  have h2 := t18pdcr_mem_lsph p hR two_pos _ (t18pdcr_cubicalRadius_X2 p)
  rw [one_mul] at h1
  unfold S13.cross
  exact (iInf₂_le _ h1).trans (iInf₂_le _ h2)

/-! ## Upper bound in the rescaling-profile unit -/

/-- **Upper tail of `E(Rx, Ry)` in the unit `c_R e^{ξ h_R(0)}`, uniformly in `R`**: the rescaling
identity of the profile, the uniform point upper tail of canonical rules, and the invariance of
the pinned law under `T_R`. -/
theorem t18pdcr_upper_c (hup : S15.CanonicalPointUpperTailInput p) {E : Rule p} {c : ℝ → ℝ}
    (hc : I11RescalingProfile p E c) (x y : Space p.d) (q : ℝ) (hq : 0 < q) :
    ∃ m : ℝ, 0 < m ∧ ∀ R : ℝ, 0 < R →
      i11Law p {h | ENNReal.ofReal (m * i11RawUnit p c R 0 h) < E h (R • x, R • y)} ≤
        ENNReal.ofReal q := by
  obtain ⟨M, hM, hunif⟩ := hup (max ‖x‖ ‖y‖) q hq
  refine ⟨M, hM, fun R hR => ?_⟩
  obtain ⟨hcR, E', hE'c, -, hid⟩ := hc R hR
  have hTm := s19_measurable_normalizedDilation p R
  calc i11Law p {h | ENNReal.ofReal (M * i11RawUnit p c R 0 h) < E h (R • x, R • y)}
      ≤ i11Law p (s19NormalizedDilation p R ⁻¹' {g | ENNReal.ofReal M < E' g (x, y)}) := by
        refine measure_mono_ae (hid.mono fun h hh hbad => ?_)
        change ENNReal.ofReal M < E' (s19NormalizedDilation p R h) (x, y)
        have hbad' : ENNReal.ofReal (M * i11RawUnit p c R 0 h) < E h (R • x, R • y) := hbad
        by_contra hle
        rw [not_lt] at hle
        apply (not_le.mpr hbad')
        rw [hh x y, i11RawUnit,
          show M * (c R * Real.exp (p.ξ.1 * HigherDimLQGMetric.sphereAvg h R 0)) =
            c R * (Real.exp (p.ξ.1 * HigherDimLQGMetric.sphereAvg h R 0) * M) by ring,
          ENNReal.ofReal_mul hcR.le, ENNReal.ofReal_mul (Real.exp_pos _).le]
        gcongr
    _ ≤ (i11Law p).map (s19NormalizedDilation p R) {g | ENNReal.ofReal M < E' g (x, y)} :=
        Measure.le_map_apply hTm.aemeasurable _
    _ = i11Law p {g | ENNReal.ofReal M < E' g (x, y)} := by
        rw [s19_map_normalizedDilation p hR]
    _ ≤ ENNReal.ofReal q := hunif E' hE'c x y (le_max_left _ _) (le_max_right _ _)

/-! ## Upper bound in the tight-profile unit (Theorem 11.1(3) for coupled limits) -/

/-- Markov at the explicit level `(4M+1)^{1/q}` (the level of `s10l_markov_quarter`, stated so that
it does not depend on the sample space). -/
theorem t18pdcr_markov {Ω : Type*} [MeasurableSpace Ω] {q : ℝ} (hq : 0 < q) {M : ℝ≥0∞}
    (hM : M ≠ ⊤) (μ : Measure Ω) (X : Ω → ℝ≥0∞) (hX : AEMeasurable X μ)
    (hXM : ∫⁻ ω, X ω ^ q ∂μ ≤ M) :
    μ {ω | ENNReal.ofReal ((4 * M.toReal + 1) ^ (1 / q)) ≤ X ω} ≤ 1 / 4 := by
  set t := (4 * M.toReal + 1) ^ (1 / q) with ht
  have ht0 : 0 < t := by positivity
  have htq : ENNReal.ofReal t ^ q = ENNReal.ofReal (4 * M.toReal + 1) := by
    rw [ENNReal.ofReal_rpow_of_nonneg ht0.le hq.le, ht, ← Real.rpow_mul (by positivity),
      one_div_mul_cancel hq.ne', Real.rpow_one]
  have hsub : {ω | ENNReal.ofReal t ≤ X ω} ⊆ {ω | ENNReal.ofReal t ^ q ≤ X ω ^ q} :=
    fun ω hω => ENNReal.rpow_le_rpow hω hq.le
  have hne0 : ENNReal.ofReal t ^ q ≠ 0 := by
    rw [htq]; exact (ENNReal.ofReal_pos.mpr (by positivity)).ne'
  have hnet : ENNReal.ofReal t ^ q ≠ ⊤ := by rw [htq]; exact ENNReal.ofReal_ne_top
  refine (measure_mono hsub).trans
    ((meas_ge_le_lintegral_div (hX.pow_const q) hne0 hnet).trans ?_)
  rw [htq]
  refine ENNReal.div_le_of_le_mul (hXM.trans ?_)
  have e : (1 / 4 : ℝ≥0∞) = ENNReal.ofReal (1 / 4) := by
    rw [ENNReal.ofReal_div_of_pos (by norm_num), ENNReal.ofReal_one, ENNReal.ofReal_ofNat]
  rw [e, ← ENNReal.ofReal_mul (by norm_num)]
  calc M = ENNReal.ofReal M.toReal := (ENNReal.ofReal_toReal hM).symm
    _ ≤ _ := ENNReal.ofReal_le_ofReal (by nlinarith [ENNReal.toReal_nonneg (a := M)])

/-- **Upper tail of `D(Rx₁, Rx₂)` in the tight unit `P_R e^{ξ h_R(0)}` on every coupled limit,
uniformly in `R`** (`s10l_raw_upper_moment` with the unit geometry of `s10l_ruleProfile_le_power`,
and Markov). -/
theorem t18pdcr_upper_P (est : UniformEstimates p) :
    ∃ t₂ : ℝ, 0 < t₂ ∧ ∀ (ε : ℕ → Scale) (C : Coupling p), IsCoupledLimit p ε C →
      ∀ R : ℝ, 0 < R →
        C.P {ω | ENNReal.ofReal (t₂ * S14.s10lPUnit p ε R 0 (C.field ω)) ≤
          (C.metric ω).toExtMetric (R • t18pdcrX1 p, R • t18pdcrX2 p)} ≤ 1 / 4 := by
  have hsymm : Continuous fun x : Space p.d => (S14.coordEquiv p.d).symm x :=
    PiLp.continuous_ofLp 2 _
  set Vs : Set (Space p.d) := S14.coordEquiv p.d '' Metric.ball (0 : Fin p.d → ℝ) (5 / 2)
    with hVs
  have hVo : IsOpen Vs := by
    rw [hVs, Equiv.image_eq_preimage_symm]
    exact Metric.isOpen_ball.preimage hsymm
  let V : TopologicalSpace.Opens (Space p.d) := ⟨Vs, hVo⟩
  have hVc : IsConnected (V : Set (Space p.d)) :=
    ((convex_ball (0 : Fin p.d → ℝ) (5 / 2)).isConnected
      (Metric.nonempty_ball.mpr (by norm_num))).image _
        (S14.continuous_coordEquiv p.d).continuousOn
  set Kc : Set (Space p.d) := S14.coordEquiv p.d '' Metric.closedBall (0 : Fin p.d → ℝ) (5 / 2)
    with hKc
  have hKcc : IsCompact Kc := (isCompact_closedBall _ _).image (S14.continuous_coordEquiv p.d)
  have hVK : (V : Set (Space p.d)) ⊆ Kc := image_mono Metric.ball_subset_closedBall
  have hnu1 : ‖(fun _ => 1 : Fin p.d → ℝ)‖ = 1 := t18pdcr_norm_const p 1 zero_le_one
  have hnu2 : ‖(fun _ => 2 : Fin p.d → ℝ)‖ = 2 := t18pdcr_norm_const p 2 zero_le_two
  have hx1V : t18pdcrX1 p ∈ (V : Set (Space p.d)) :=
    ⟨fun _ => 1, by rw [mem_ball_zero_iff, hnu1]; norm_num, rfl⟩
  have hx2V : t18pdcrX2 p ∈ (V : Set (Space p.d)) :=
    ⟨fun _ => 2, by rw [mem_ball_zero_iff, hnu2]; norm_num, rfl⟩
  obtain ⟨q, hq, hU1⟩ := S14.s10l_raw_upper_moment est
  obtain ⟨Mu, hMu, hup⟩ := hU1 V hVc _ _ hx1V hx2V Kc hKcc hVK
  refine ⟨(4 * Mu.toReal + 1) ^ (1 / q), by positivity, fun ε C hC R hR => ?_⟩
  set t2 := (4 * Mu.toReal + 1) ^ (1 / q) with ht2def
  have ht2 : 0 < t2 := by positivity
  have hP := hC.2.1
  have hfm : Measurable C.field := hC.2.2.2.1
  have hepi : Measurable fun ω => epi (C.metric ω) := hC.2.2.2.2.2.1
  have hε0 : Tendsto (fun n => (ε n).1) atTop (𝓝 0) := tendsto_comap_iff.mp hC.1
  set W : Set (Space p.d) := S14.coordEquiv p.d '' Metric.ball (0 : Fin p.d → ℝ) (3 * R)
    with hW
  have hWo : IsOpen W := by
    rw [hW, Equiv.image_eq_preimage_symm]
    exact Metric.isOpen_ball.preimage hsymm
  have hWK : IsCompact (S14.coordEquiv p.d '' Metric.closedBall (0 : Fin p.d → ℝ) (3 * R)) :=
    (isCompact_closedBall _ _).image (S14.continuous_coordEquiv p.d)
  have hWcl : IsCompact (closure W) :=
    hWK.of_isClosed_subset isClosed_closure
      (closure_minimal (image_mono Metric.ball_subset_closedBall) hWK.isClosed)
  have himg : (fun u => (0 : Space p.d) + R • u) '' Kc ⊆ W := by
    rintro _ ⟨_, ⟨u, hu, rfl⟩, rfl⟩
    refine ⟨R • u, ?_, ?_⟩
    swap
    · show S14.coordEquiv p.d (R • u) = 0 + R • S14.coordEquiv p.d u
      rw [zero_add]
      rfl
    rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg hR.le]
    have := mem_closedBall_zero_iff.mp hu
    nlinarith
  set Xu : C.Ω → ℝ≥0∞ := fun ω =>
    (C.metric ω).toExtMetric.weightedDistOn (fun _ => 1) W
      ((0 : Space p.d) + R • t18pdcrX1 p, (0 : Space p.d) + R • t18pdcrX2 p) /
    ENNReal.ofReal (s10lProfile p ε R * Real.exp (p.ξ.1 *
      HigherDimLQGMetric.sphereAvg (C.field ω) R 0)) with hXu
  have hXum : AEMeasurable Xu C.P := by
    refine (Measurable.div (S14.s10l_measurable_weightedOpen hepi continuous_const
      (fun _ => one_pos) hWo hWcl _ _) ?_).aemeasurable
    exact ENNReal.measurable_ofReal.comp (measurable_const.mul (Real.measurable_exp.comp
      (measurable_const.mul ((HigherDimLQGMetric.measurable_sphereAvg_left _ _).comp hfm))))
  have hb := t18pdcr_markov hq hMu C.P Xu hXum (hup ε C hC ⟨R, hR⟩ 0 W himg)
  refine le_trans (measure_mono fun ω hω => ?_) hb
  simp only [mem_ofPred_eq] at hω ⊢
  set P := s10lProfile p ε R * Real.exp (p.ξ.1 * HigherDimLQGMetric.sphereAvg (C.field ω) R 0)
    with hPdef
  have hP0 : 0 < P := mul_pos (s10lProfile_pos p est hε0 hR) (Real.exp_pos _)
  change ENNReal.ofReal t2 ≤ _ / ENNReal.ofReal P
  rw [ENNReal.le_div_iff_mul_le (Or.inl (ENNReal.ofReal_pos.mpr hP0).ne')
    (Or.inl ENNReal.ofReal_ne_top), ← ENNReal.ofReal_mul ht2.le]
  have hPU : S14.s10lPUnit p ε R 0 (C.field ω) = P := rfl
  rw [hPU] at hω
  refine hω.trans ?_
  rw [zero_add, zero_add, weightedDistOn_one_eq_internalEDist]
  exact LQGMetric.MetricGeometry.edist_le_internalEDist ((C.metric ω).toExtMetric.pt '' W) _ _

/-! ## Comparison of the rescaling profile with the tight profile -/

theorem t18pdcr_quarter : ENNReal.ofReal (1 / 4) = (1 / 4 : ℝ≥0∞) := by
  rw [ENNReal.ofReal_div_of_pos (by norm_num), ENNReal.ofReal_one, ENNReal.ofReal_ofNat]

/-- A sample outside two events of probability `≤ 1/4` and a null set. -/
theorem t18pdcr_exists_good {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {A B N : Set Ω} (hA : μ A ≤ 1 / 4) (hB : μ B ≤ 1 / 4)
    (hN : μ N = 0) : ∃ ω, ω ∉ A ∧ ω ∉ B ∧ ω ∉ N := by
  by_contra hno
  have hsub : (univ : Set Ω) ⊆ A ∪ B ∪ N := by
    intro ω _
    by_contra h
    simp only [mem_union, not_or] at h
    exact hno ⟨ω, h.1.1, h.1.2, h.2⟩
  have h1 : (1 : ℝ≥0∞) ≤ 1 / 4 + 1 / 4 := by
    calc (1 : ℝ≥0∞) = μ univ := measure_univ.symm
      _ ≤ μ (A ∪ B ∪ N) := measure_mono hsub
      _ ≤ μ (A ∪ B) + μ N := measure_union_le _ _
      _ = μ (A ∪ B) := by rw [hN, add_zero]
      _ ≤ μ A + μ B := measure_union_le _ _
      _ ≤ 1 / 4 + 1 / 4 := add_le_add hA hB
  have h2 : (1 / 4 + 1 / 4 : ℝ≥0∞) < 1 := by
    rw [ENNReal.div_add_div_same, ENNReal.div_lt_iff (by norm_num) (by norm_num), one_mul]
    norm_num
  exact absurd h1 (not_le.mpr h2)

/-- **Every rescaling profile of a canonical rule is within constant factors of its tight
profile** `s10lRuleProfile p E`, uniformly in the radius, under `0 < Q p`. -/
theorem t18pdcr_profile_comparable (hQ : 0 < Q p) {E : Rule p} (hE : Canonical p E)
    {c : ℝ → ℝ} (hc : I11RescalingProfile p E c) :
    ∃ K : ℝ, 0 < K ∧ ∀ R : ℝ, 0 < R →
      S14.s10lRuleProfile p E R ≤ K * c R ∧ c R ≤ K * S14.s10lRuleProfile p E R := by
  have H : XferS11InputsA p := s21sq_xferA_of_pos p hQ
  have est : UniformEstimates p := s09_uniformEstimates_holds p hQ
  obtain ⟨C, hC, hDC⟩ := S14.s10lRuleSeq_spec hE
  have := hC.2.1
  set ε := S14.s10lRuleSeq p E with hεdef
  have hfm : Measurable C.field := hC.2.2.2.1
  have hlaw : C.P.map C.field = i11Law p := hC.2.2.2.2.1
  have hε0 : Tendsto (fun n => (ε n).1) atTop (𝓝 0) := S14.s10lRuleSeq_tendsto hE
  have hnull : C.P {ω | E (C.field ω) ≠ C.metric ω} = 0 := ae_iff.mp hDC
  -- lower bound in the tight unit (Theorem 11.1(2) for the coupled limit)
  obtain ⟨K', hK', hlow⟩ := S14.s10l_raw_cross_tailA6 H est
  set t : ℝ := 1 / (4 * K' + 1) with ht
  have ht0 : 0 < t := by positivity
  have ht1 : t ≤ 1 := by rw [ht, div_le_one (by positivity)]; linarith
  have hKt : K' * t ^ 3 ≤ 1 / 4 := by
    have h3 : t ^ 3 ≤ t := by
      have : t ^ 2 ≤ 1 := pow_le_one₀ ht0.le ht1
      nlinarith
    calc K' * t ^ 3 ≤ K' * t := mul_le_mul_of_nonneg_left h3 hK'
      _ = K' / (4 * K' + 1) := by rw [ht]; ring
      _ ≤ 1 / 4 := by rw [div_le_iff₀ (by positivity)]; linarith
  -- upper bound in the rescaling-profile unit
  obtain ⟨m, hm, hupc⟩ := t18pdcr_upper_c (S15.canonicalPointUpperTail_of_xferA15 H) hc
    (t18pdcrX1 p) (t18pdcrX2 p) (1 / 4) (by norm_num)
  -- lower bound in the rescaling-profile unit (Lemma 13.2's quantile)
  obtain ⟨ℓ, hℓ, hlowc⟩ :=
    s21sq_canonical_annulus_of_profileA H hc one_pos one_lt_two (1 / 4) (by norm_num)
  -- upper bound in the tight unit (Theorem 11.1(3) for the coupled limit)
  obtain ⟨t₂, ht₂, hupP⟩ := t18pdcr_upper_P est
  refine ⟨max (m / t) (t₂ / ℓ), lt_max_of_lt_left (div_pos hm ht0), fun R hR => ⟨?_, ?_⟩⟩
  · -- `P_R ≤ (m/t) c_R`
    set A : Set C.Ω := {ω | S13.cross (C.metric ω).toExtMetric 0 R (2 * R) <
      ENNReal.ofReal (t * S14.s10lPUnit p ε R 0 (C.field ω))} with hAdef
    set B : Set C.Ω := C.field ⁻¹' {h | ENNReal.ofReal (m * i11RawUnit p c R 0 h) <
      E h (R • t18pdcrX1 p, R • t18pdcrX2 p)} with hBdef
    have hA : C.P A ≤ 1 / 4 :=
      (hlow ε C hC ⟨R, hR⟩ 0 t ht0).trans
        ((ENNReal.ofReal_le_ofReal hKt).trans_eq t18pdcr_quarter)
    have hB : C.P B ≤ 1 / 4 :=
      (Measure.le_map_apply hfm.aemeasurable _).trans
        (by rw [hlaw]; exact (hupc R hR).trans_eq t18pdcr_quarter)
    obtain ⟨ω, hωA, hωB, hωN⟩ := t18pdcr_exists_good C.P hA hB hnull
    simp only [hAdef, hBdef, mem_ofPred_eq, mem_preimage, not_lt, not_not] at hωA hωB hωN
    have hcR : 0 < c R := (hc R hR).1
    have he := Real.exp_pos (p.ξ.1 * HigherDimLQGMetric.sphereAvg (C.field ω) R 0)
    have key : ENNReal.ofReal (t * S14.s10lPUnit p ε R 0 (C.field ω)) ≤
        ENNReal.ofReal (m * i11RawUnit p c R 0 (C.field ω)) := by
      refine hωA.trans ((t18pdcr_cross_le p _ hR).trans ?_)
      rw [← hωN]
      exact hωB
    rw [ENNReal.ofReal_le_ofReal_iff (by unfold i11RawUnit; positivity)] at key
    unfold S14.s10lPUnit i11RawUnit at key
    have key' : t * S14.s10lRuleProfile p E R * Real.exp
          (p.ξ.1 * HigherDimLQGMetric.sphereAvg (C.field ω) R 0) ≤
        m * c R * Real.exp (p.ξ.1 * HigherDimLQGMetric.sphereAvg (C.field ω) R 0) := by
      have e1 : S14.s10lRuleProfile p E R = s10lProfile p ε R := rfl
      rw [e1]; linarith [key]
    have key'' := le_of_mul_le_mul_right key' he
    calc S14.s10lRuleProfile p E R ≤ m / t * c R := by
          rw [div_mul_eq_mul_div, le_div_iff₀ ht0]; linarith
      _ ≤ max (m / t) (t₂ / ℓ) * c R :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) hcR.le
  · -- `c_R ≤ (t₂/ℓ) P_R`
    set A : Set C.Ω := {ω | ENNReal.ofReal (t₂ * S14.s10lPUnit p ε R 0 (C.field ω)) ≤
      (C.metric ω).toExtMetric (R • t18pdcrX1 p, R • t18pdcrX2 p)} with hAdef
    set B : Set C.Ω := C.field ⁻¹' {h | ¬ ∀ x y : Space p.d, cubicalRadius x = 1 * R →
      cubicalRadius y = 2 * R → ENNReal.ofReal (ℓ * i11RawUnit p c R 0 h) ≤
        i11Metric E h (x, y)} with hBdef
    have hA : C.P A ≤ 1 / 4 := hupP ε C hC R hR
    have hB : C.P B ≤ 1 / 4 :=
      (Measure.le_map_apply hfm.aemeasurable _).trans
        (by rw [hlaw]; exact (hlowc R hR).trans_eq t18pdcr_quarter)
    obtain ⟨ω, hωA, hωB, hωN⟩ := t18pdcr_exists_good C.P hA hB hnull
    simp only [hAdef, hBdef, mem_ofPred_eq, mem_preimage, not_le, not_not] at hωA hωB hωN
    have hcR : 0 < c R := (hc R hR).1
    have hPR : 0 < S14.s10lRuleProfile p E R := S14.s10l_ruleProfile_pos est hE R hR
    have he := Real.exp_pos (p.ξ.1 * HigherDimLQGMetric.sphereAvg (C.field ω) R 0)
    have hx1 : cubicalRadius (R • t18pdcrX1 p) = 1 * R := by
      rw [i11_cubicalRadius_smul, t18pdcr_cubicalRadius_X1, abs_of_pos hR]; ring
    have hx2 : cubicalRadius (R • t18pdcrX2 p) = 2 * R := by
      rw [i11_cubicalRadius_smul, t18pdcr_cubicalRadius_X2, abs_of_pos hR]; ring
    have key : ENNReal.ofReal (ℓ * i11RawUnit p c R 0 (C.field ω)) <
        ENNReal.ofReal (t₂ * S14.s10lPUnit p ε R 0 (C.field ω)) := by
      refine lt_of_le_of_lt (hωB _ _ hx1 hx2) ?_
      change (E (C.field ω)).toExtMetric (R • t18pdcrX1 p, R • t18pdcrX2 p) < _
      rw [hωN]
      exact hωA
    rw [ENNReal.ofReal_lt_ofReal_iff_of_nonneg (by unfold i11RawUnit; positivity)] at key
    unfold S14.s10lPUnit i11RawUnit at key
    have key' : ℓ * c R * Real.exp (p.ξ.1 * HigherDimLQGMetric.sphereAvg (C.field ω) R 0) <
        t₂ * S14.s10lRuleProfile p E R * Real.exp
          (p.ξ.1 * HigherDimLQGMetric.sphereAvg (C.field ω) R 0) := by
      have e1 : S14.s10lRuleProfile p E R = s10lProfile p ε R := rfl
      rw [e1]; linarith [key]
    have key'' := (lt_of_mul_lt_mul_right key' he.le).le
    calc c R ≤ t₂ / ℓ * S14.s10lRuleProfile p E R := by
          rw [div_mul_eq_mul_div, le_div_iff₀ hℓ]; linarith
      _ ≤ max (m / t) (t₂ / ℓ) * S14.s10lRuleProfile p E R :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) hPR.le

/-! ## (13.2) for the rescaling profile, and the target -/

/-- **(13.2), both halves and every `η > 0`, for every rescaling profile of a canonical rule**
(S19's form), under `0 < Q p`: the tight profile satisfies it (`s10l_profile_ratio_eta`) and the
rescaling profile is comparable to it (`t18pdcr_profile_comparable`). -/
theorem t18pdcr_s19RawScale (hQ : 0 < Q p) {E : Rule p} (hE : Canonical p E) {c : ℝ → ℝ}
    (hc : I11RescalingProfile p E c) : S19RawScaleComparisonInput c p.ξ.1 (Q p) := by
  obtain ⟨K, hK, hcmp⟩ := t18pdcr_profile_comparable hQ hE hc
  have est : UniformEstimates p := s09_uniformEstimates_holds p hQ
  intro η hη
  obtain ⟨c₀, C₀, hc₀, hC₀, hrat⟩ :=
    s10l_profile_ratio_eta p est (S14.s10lRuleSeq_tendsto hE) hη
  set Cm : ℝ := max 1 (max (K ^ 2 / c₀) (K ^ 2 * C₀)) with hCmdef
  refine ⟨Cm, le_max_left _ _, fun r R hr hrR => ?_⟩
  have hR : 0 < R := hr.trans_le hrR
  obtain ⟨h1r, h2r⟩ := hcmp r hr
  obtain ⟨h1R, h2R⟩ := hcmp R hR
  have hPr : 0 < S14.s10lRuleProfile p E r := S14.s10l_ruleProfile_pos est hE r hr
  have hPR : 0 < S14.s10lRuleProfile p E R := S14.s10l_ruleProfile_pos est hE R hR
  have hcr : 0 < c r := (hc r hr).1
  have hcR : 0 < c R := (hc R hR).1
  obtain ⟨hlo, hhi⟩ := hrat r R hr hrR
  change c₀ * (r / R) ^ (p.ξ.1 * Q p + η) ≤
    S14.s10lRuleProfile p E r / S14.s10lRuleProfile p E R at hlo
  change S14.s10lRuleProfile p E r / S14.s10lRuleProfile p E R ≤
    C₀ * (r / R) ^ (p.ξ.1 * Q p - η) at hhi
  set Pr := S14.s10lRuleProfile p E r
  set PR := S14.s10lRuleProfile p E R
  set x := (r / R) ^ (p.ξ.1 * Q p + η)
  set y := (r / R) ^ (p.ξ.1 * Q p - η)
  have hx : 0 ≤ x := Real.rpow_nonneg (div_pos hr hR).le _
  have hy : 0 ≤ y := Real.rpow_nonneg (div_pos hr hR).le _
  have hK2 : 0 < K ^ 2 := by positivity
  constructor
  · have hCm : K ^ 2 / c₀ ≤ Cm := (le_max_left _ _).trans (le_max_right _ _)
    calc Cm⁻¹ * x ≤ (K ^ 2 / c₀)⁻¹ * x := by
          gcongr
      _ = c₀ * x / K ^ 2 := by field_simp
      _ ≤ (Pr / PR) / K ^ 2 := by gcongr
      _ = (Pr / K) / (K * PR) := by field_simp
      _ ≤ c r / c R := by
          refine div_le_div₀ hcr.le ?_ hcR h2R
          rw [div_le_iff₀ hK]; linarith
  · have hCm : K ^ 2 * C₀ ≤ Cm := (le_max_right _ _).trans (le_max_right _ _)
    calc c r / c R ≤ (K * Pr) / (PR / K) := by
          refine div_le_div₀ (by positivity) h2r (div_pos hPR hK) ?_
          rw [div_le_iff₀ hK]; linarith
      _ = K ^ 2 * (Pr / PR) := by field_simp
      _ ≤ K ^ 2 * (C₀ * y) := by gcongr
      _ = (K ^ 2 * C₀) * y := by ring
      _ ≤ Cm * y := by gcongr

/-- (13.2) for the rescaling profile in S15's form. -/
theorem t18pdcr_rawProfileRatio (hQ : 0 < Q p) {E : Rule p} (hE : Canonical p E) {c : ℝ → ℝ}
    (hc : I11RescalingProfile p E c) : S15.RawProfileRatioInput c p.ξ.1 (Q p) :=
  fun η hη => t18pdcr_s19RawScale hQ hE hc η hη

/-- **D3c-Ratio (the target).** The lower half of (13.2) at `η = 1` holds for every rescaling
profile of a canonical rule — the profile field 4's record carries — under `0 < Q p`. -/
theorem t18pdc3c_profileLowerRatio_holds (p : Parameters) (hQ : 0 < Q p) {E : Rule p}
    (hE : Canonical p E) {c : ℝ → ℝ} (hprof : I11RescalingProfile p E c) :
    T18PDc3cProfileLowerRatio p c :=
  t18pdc3cProfileLowerRatio_of_s19 (t18pdcr_s19RawScale hQ hE hprof)

/-! ## D3c-hlo with its hypothesis discharged -/

/-- `t18pdc3c_hlo_event` with no named hypothesis: `0 < Q p` and a canonical rule suffice. -/
theorem t18pdc3c_hlo_event_of_pos (p : Parameters) (hQ : 0 < Q p) {E : Rule p}
    (hE : Canonical p E) {c : ℝ → ℝ} (hprof : I11RescalingProfile p E c) :
    ∀ η : ℝ, 0 < η → ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε < ε₀ → ∀ R : ℝ, 0 < R →
      i11Law p {g | ∃ z : Space p.d, ∃ j : ℤ, cubicalRadius z ≤ 2 * R ∧
          (ε ^ 2 * R ≤ (64 : ℝ) ^ (j + 1) ∧ (64 : ℝ) ^ (j + 1) ≤ R) ∧
          i11RawUnit p c ((64 : ℝ) ^ (j + 1)) z g < ε ^ t18pdc3cB0 p * i11RawUnit p c R 0 g} ≤
        ENNReal.ofReal η :=
  t18pdc3c_hlo_event p hQ.le hprof (t18pdc3c_profileLowerRatio_holds p hQ hE hprof)

/-- `t18pdc3c_hlo_event_real` with no named hypothesis. -/
theorem t18pdc3c_hlo_event_real_of_pos (p : Parameters) (hQ : 0 < Q p) {E : Rule p}
    (hE : Canonical p E) {c : ℝ → ℝ} (hprof : I11RescalingProfile p E c) :
    ∀ η : ℝ, 0 < η → ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε < ε₀ → ∀ R : ℝ, 0 < R →
      (i11Law p).real (t18pdc3cLoEvent p c (t18pdc3cB0 p) ε R) ≤ η :=
  t18pdc3c_hlo_event_real p hQ.le hprof (t18pdc3c_profileLowerRatio_holds p hQ hE hprof)

/-- `t18pdc3c_hlo_ready` (bound and consumption by the heavy-bin count) with no named
hypothesis. -/
theorem t18pdc3c_hlo_ready_of_pos (p : Parameters) (hQ : 0 < Q p) {E : Rule p}
    (hE : Canonical p E) {c : ℝ → ℝ} (hprof : I11RescalingProfile p E c) :
    ∀ η : ℝ, 0 < η → ∃ ε₀ : ℝ, 0 < ε₀ ∧ ε₀ ≤ 1 ∧ ∀ ε : ℝ, 0 < ε → ε < ε₀ → ∀ R : ℝ, 0 < R →
      i11Law p (t18pdc3cLoEvent p c (t18pdc3cB0 p) ε R) ≤ ENNReal.ofReal η ∧
      ∀ g ∉ t18pdc3cLoEvent p c (t18pdc3cB0 p) ε R,
        ∀ (A : ExtMetric (Space p.d)) (Work : Space p.d → ℤ → Prop)
          (gOf : ℤ → Space p.d → Space p.d) (G : Set ℤ) (aH AH Cw bw r₀ L u v : ℝ) (N n : ℕ)
          (P : ℝ → Space p.d),
        ∀ t j z, T18PDc3aLabelAt A (fun r z => i11RawUnit p c r z g) Work gOf G aH AH ε R Cw bw
            r₀ N n P L u v t j z →
          ε ^ t18pdc3cB0 p * i11RawUnit p c R 0 g ≤ i11RawUnit p c ((64 : ℝ) ^ (j + 1)) z g :=
  t18pdc3c_hlo_ready p hQ.le hprof (t18pdc3c_profileLowerRatio_holds p hQ hE hprof)

end PositiveQMetric

#print axioms PositiveQMetric.t18pdcr_upper_c
#print axioms PositiveQMetric.t18pdcr_upper_P
#print axioms PositiveQMetric.t18pdcr_profile_comparable
#print axioms PositiveQMetric.t18pdcr_s19RawScale
#print axioms PositiveQMetric.t18pdcr_rawProfileRatio
#print axioms PositiveQMetric.t18pdc3c_profileLowerRatio_holds
#print axioms PositiveQMetric.t18pdc3c_hlo_event_of_pos
#print axioms PositiveQMetric.t18pdc3c_hlo_event_real_of_pos
#print axioms PositiveQMetric.t18pdc3c_hlo_ready_of_pos
