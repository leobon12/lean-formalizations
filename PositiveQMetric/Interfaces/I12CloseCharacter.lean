import PositiveQMetric.Interfaces.I12ExactCovariance
import PositiveQMetric.Interfaces.I01Normalizer
import PositiveQMetric.S19.Rescaling
import PositiveQMetric.S11.LFPPScaling
import PositiveQMetric.S13.EscapeLaw
import PositiveQMetric.S13.CanonicalProfile
import PositiveQMetric.Appendix.A34
import HigherDimLQGContinuity.Norm.Scaling

/-!
# IF-12-c: the rescaling character of a canonical rule is `r ↦ r^{ξQ}`

Proposition 13.33, paper p. 86, text lines 4532–4553: "The transformed
assignment `E^[r]` is in the canonical weak class ... Proposition 13.31 gives a
deterministic `k(r) > 0` with `E^[r] = k(r) E` ... Uniform crossing quantiles
make `k(r)` comparable to `c_r` ... Taking nth roots gives
`r^{ξQ+η} ≤ k(r) ≤ r^{ξQ−η}`. Let `η ↓ 0`. Thus `k(r) = r^{ξQ}`."

This file proves the identification `k(r) = r^{ξQ}` of the deterministic
rescaling scalar of a canonical `PreStrong` rule (the output of
`s19_exists_transform_scalar`), with no crossing-quantile input (U4) and no
raw-profile input ((13.2) / `CanonicalProfileLimitInput`). The route is shorter
than the paper's (classified SIMPLER in the report):

* **one-sided bound** (`i12c_character_upper`): for every `r`,
  `k(r) ≤ C · (r a_{ε/r}/a_ε) · e^{2ξλ(r)}` with `C` independent of `r`, where
  `λ(r)` is any Chebyshev level for `h_r(0)`. It uses only
  - the pinned identity `E_h(rx,ry) = k(r) e^{ξh_r(0)} E_{T_rh}(x,y)`
    (`s19_pinned_dilation_identity`) and positivity of `E_h(0,e₁)`;
  - the `liminf` clause of epigraph convergence in the canonical coupling
    (the *easy* direction of Γ-convergence: a limit distance is at most the
    lower limit of the prelimit distances; no recovery sequence is used);
  - the exact LFPP scaling `S11.lfppDistance_affine` and the upper point-distance
    moments of Theorem 11.1 (third clause of `UniformEstimates`), by Markov;
  - the variance bound `Var h_r(0) ≤ |log r| + K` (Chebyshev).
* **both bounds from one**: the ratio bounds of Theorem 11.1(1) turn the
  one-sided bound into `k(r) ≤ A r^{ξQ−η}` for `r ≤ 1` and `k(r) ≤ A r^{ξQ+η}`
  for `r ≥ 1`; multiplicativity `k(r)k(1/r) = 1` gives the lower bounds, and the
  landed scalar theorem `s19_character_eq_rpow` concludes.

The remaining input is `S19RescaledWeakClassInput` (Proposition 13.11 for the
transformed assignment, in the assembly vocabulary), which produces the scalar.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace PositiveQMetric.Interfaces

open Assembly

local instance i12cEpiMeasurableSpace {α : Type*} [TopologicalSpace α] [LocallyCompactSpace α]
    [SecondCountableTopology α] : MeasurableSpace (Appendix.EpigraphFun α) := borel _

local instance i12cEpiBorelSpace {α : Type*} [TopologicalSpace α] [LocallyCompactSpace α]
    [SecondCountableTopology α] : BorelSpace (Appendix.EpigraphFun α) := ⟨rfl⟩

/-- Evaluation of a Borel rule at a fixed pair is a Borel function of the field
(joint lower semicontinuity of evaluation, Lemma A.4). -/
theorem i12c_measurable_eval {p : Parameters} {D : Rule p} (hD : BorelRule D)
    (z : Space p.d × Space p.d) : Measurable (fun h : Distribution p.d => D h z) :=
  (Appendix.EpigraphFun.lowerSemicontinuous_eval (X := Space p.d × Space p.d)).measurable.comp
    (hD.prodMk measurable_const)

/-- The normalized prelimit distance at a fixed pair is a Borel function of the field. -/
theorem i12c_measurable_normalizedLFPP (p : Parameters) (ε : Scale)
    (z : Space p.d × Space p.d) :
    Measurable (fun h : Distribution p.d => normalizedLFPP p ε h z) :=
  measurable_const.mul (measurable_lfppDistanceIn p.ξ.1 p.ρ ε isOpen_univ z.1 z.2)

/-- **Transfer through the canonical coupling (lower semicontinuity only).** If a
canonical rule exceeds `t` at a fixed pair with probability at least `β`, then
for every `t' < t` and `β' < β` the normalized prelimit LFPP distances along the
coupling's cutoff sequence exceed `t'` with probability at least `β'`, for all
large indices. Only the `liminf` clause of epigraph convergence is used. -/
theorem i12c_coupling_transfer (p : Parameters) (D : Rule p) (hD : Canonical p D) :
    ∃ ε : ℕ → Scale, Tendsto ε atTop smallScales ∧
      ∀ (z : Space p.d × Space p.d) (t t' : ℝ≥0∞) (β β' : ℝ), t' < t → 0 < β → β' < β →
        ENNReal.ofReal β ≤ HigherDimLQGMetric.normLGFLaw p.d {h | t ≤ D h z} →
        ∀ᶠ n in atTop, ENNReal.ofReal β' ≤
          HigherDimLQGMetric.normLGFLaw p.d {h | t' < normalizedLFPP p (ε n) h z} := by
  obtain ⟨hBorel, ε, C, hC, hae⟩ := hD
  obtain ⟨hε, _hP, hfields, hfield, hlaw, _hmetric, hconv⟩ := hC
  refine ⟨ε, hε, fun z t t' β β' htt hβ0 hββ hβ => ?_⟩
  set μ := HigherDimLQGMetric.normLGFLaw p.d
  let A : ℕ → Set C.Ω := fun N =>
    {ω | ∀ n, N ≤ n → t' < normalizedLFPP p (ε n) (C.fields n ω) z}
  have hAmono : Monotone A := fun N M hNM ω hω n hn => hω n (hNM.trans hn)
  have hsub : C.field ⁻¹' {h | t ≤ D h z} ≤ᵐ[C.P] ⋃ N, A N := by
    filter_upwards [hae, hconv] with ω hω hcv hmem
    have hle : C.metric ω z ≤
        liminf (fun n => normalizedLFPP p (ε n) (C.fields n ω) z) atTop :=
      hcv.2.1 (fun _ => z) z tendsto_const_nhds
    have hm : t ≤ D (C.field ω) z := hmem
    rw [hω] at hm
    have h1 : t' < liminf (fun n => normalizedLFPP p (ε n) (C.fields n ω) z) atTop :=
      lt_of_lt_of_le htt (hm.trans hle)
    obtain ⟨N, hN⟩ := eventually_atTop.mp (eventually_lt_of_lt_liminf h1)
    exact mem_iUnion.mpr ⟨N, fun n hn => hN n hn⟩
  have hbig : ENNReal.ofReal β ≤ C.P (⋃ N, A N) := by
    calc ENNReal.ofReal β ≤ μ {h | t ≤ D h z} := hβ
      _ = C.P (C.field ⁻¹' {h | t ≤ D h z}) := by
          rw [← hlaw, Measure.map_apply hfield
            (measurableSet_le measurable_const (i12c_measurable_eval hBorel z))]
      _ ≤ C.P (⋃ N, A N) := measure_mono_ae hsub
  have hlt : ENNReal.ofReal β' < C.P (⋃ N, A N) :=
    lt_of_lt_of_le ((ENNReal.ofReal_lt_ofReal_iff hβ0).mpr hββ) hbig
  have hlim := tendsto_measure_iUnion_atTop (μ := C.P) hAmono
  obtain ⟨N₀, hN₀⟩ := (hlim.eventually (lt_mem_nhds hlt)).exists
  filter_upwards [eventually_ge_atTop N₀] with n hn
  have hAn : A N₀ ⊆ C.fields n ⁻¹' {h | t' < normalizedLFPP p (ε n) h z} :=
    fun ω hω => hω n hn
  calc ENNReal.ofReal β' ≤ C.P (A N₀) := hN₀.le
    _ ≤ C.P (C.fields n ⁻¹' {h | t' < normalizedLFPP p (ε n) h z}) := measure_mono hAn
    _ = μ {h | t' < normalizedLFPP p (ε n) h z} := by
        rw [← (hfields n).2, Measure.map_apply (hfields n).1
          (measurableSet_lt measurable_const (i12c_measurable_normalizedLFPP p (ε n) z))]

/-- Exact LFPP scaling of the normalized prelimit distance at a dilated pair
(`S11.lfppDistance_affine` at centre `0` with `c = h_r(0)`):
`a_ε⁻¹ D^ε_h(ru,rv) = (r a_{ε/r}/a_ε) e^{ξh_r(0)} · a_{ε/r}⁻¹ D^{ε/r}_{T_rh}(u,v)`. -/
theorem i12c_normalizedLFPP_dilate (p : Parameters) (ε r : Scale) (h : Distribution p.d)
    (u v : Space p.d) :
    normalizedLFPP p ε h (r.1 • u, r.1 • v) =
      ENNReal.ofReal (r.1 * a p (S11.divScale ε r) / a p ε *
          Real.exp (p.ξ.1 * HigherDimLQGMetric.sphereAvg h r.1 0)) *
        normalizedLFPP p (S11.divScale ε r) (s19NormalizedDilation p r.1 h) (u, v) := by
  have ha := (i01_holds p).1
  have hδ := ha (S11.divScale ε r)
  have hε := ha ε
  have h1 := S11.lfppDistance_affine p.ξ.1 p.ρ ε r h 0
    (HigherDimLQGMetric.sphereAvg h r.1 0) u v
  simp only [add_zero] at h1
  unfold normalizedLFPP s19NormalizedDilation
  simp only
  rw [h1, ← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_mul (inv_nonneg.mpr hε.le),
    ← ENNReal.ofReal_mul (mul_nonneg (div_nonneg (mul_nonneg r.2.le hδ.le) hε.le)
      (Real.exp_pos _).le)]
  congr 2
  field_simp

/-- **Prelimit upper tail at radius `r`.** On `{|h_r(0)| < λ}` the normalized
prelimit distance at `(ru,rv)` is at most `B e^{ξλ}` times a normalized distance
of `T_rh`, whose law is the original one; Markov's inequality with the upper
moments of Theorem 11.1 bounds the rest. -/
theorem i12c_prelimit_tail (p : Parameters) {q Cm : ℝ} (hq : 0 < q)
    (u v : Space p.d)
    (hmom : ∀ ε : Scale, ε.1 ≤ 1 →
      (∫⁻ h, (normalizedLFPP p ε h (u, v)) ^ (2 * q) ∂HigherDimLQGMetric.normLGFLaw p.d) ≤
        ENNReal.ofReal Cm)
    (ε r : Scale) (hεr : ε.1 ≤ r.1) {lam B τ : ℝ} (hB : 0 < B) (hτ : 0 < τ)
    (hx : r.1 * a p (S11.divScale ε r) / a p ε ≤ B) :
    HigherDimLQGMetric.normLGFLaw p.d
        {h | ENNReal.ofReal τ < normalizedLFPP p ε h (r.1 • u, r.1 • v)} ≤
      HigherDimLQGMetric.normLGFLaw p.d
          {h | lam ≤ |HigherDimLQGMetric.sphereAvg h r.1 0|} +
        ENNReal.ofReal (Cm / (τ / (B * Real.exp (p.ξ.1 * lam))) ^ (2 * q)) := by
  set μ := HigherDimLQGMetric.normLGFLaw p.d
  have _ := s19_normLGFLaw_prob p
  set δ := S11.divScale ε r
  have hδ1 : δ.1 ≤ 1 := (div_le_one r.2).mpr hεr
  set W : Distribution p.d → ℝ≥0∞ := fun g => normalizedLFPP p δ g (u, v)
  have hWm : Measurable W := i12c_measurable_normalizedLFPP p δ (u, v)
  set E := Real.exp (p.ξ.1 * lam)
  have hE : 0 < E := Real.exp_pos _
  set s := τ / (B * E)
  have hs : 0 < s := div_pos hτ (mul_pos hB hE)
  have hx0 : 0 ≤ r.1 * a p δ / a p ε := by
    have := (i01_holds p).1
    exact div_nonneg (mul_nonneg r.2.le (this δ).le) (this ε).le
  -- the inclusion
  have hincl : {h | ENNReal.ofReal τ < normalizedLFPP p ε h (r.1 • u, r.1 • v)} ⊆
      {h | lam ≤ |HigherDimLQGMetric.sphereAvg h r.1 0|} ∪
        (s19NormalizedDilation p r.1) ⁻¹' {g | ENNReal.ofReal s ≤ W g} := by
    intro h hh
    by_cases hl : lam ≤ |HigherDimLQGMetric.sphereAvg h r.1 0|
    · exact Or.inl hl
    right
    have hl' : HigherDimLQGMetric.sphereAvg h r.1 0 < lam :=
      lt_of_le_of_lt (le_abs_self _) (lt_of_not_ge hl)
    have hexp : Real.exp (p.ξ.1 * HigherDimLQGMetric.sphereAvg h r.1 0) ≤ E :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hl'.le p.ξ.2.le)
    have hfac : r.1 * a p δ / a p ε *
        Real.exp (p.ξ.1 * HigherDimLQGMetric.sphereAvg h r.1 0) ≤ B * E :=
      mul_le_mul hx hexp (Real.exp_pos _).le hB.le
    have hh' : ENNReal.ofReal τ < ENNReal.ofReal (B * E) * W (s19NormalizedDilation p r.1 h) := by
      have h2 := hh
      simp only [mem_ofPred_eq] at h2
      rw [i12c_normalizedLFPP_dilate p ε r h u v] at h2
      refine lt_of_lt_of_le h2 ?_
      gcongr
    have hτs : ENNReal.ofReal τ = ENNReal.ofReal (B * E) * ENNReal.ofReal s := by
      rw [← ENNReal.ofReal_mul (mul_pos hB hE).le]
      congr 1
      show τ = B * E * (τ / (B * E))
      field_simp
    rw [hτs] at hh'
    have hne : ENNReal.ofReal (B * E) ≠ 0 := (ENNReal.ofReal_pos.mpr (mul_pos hB hE)).ne'
    exact ((ENNReal.mul_lt_mul_iff_right hne ENNReal.ofReal_ne_top).mp hh').le
  refine (measure_mono hincl).trans ((measure_union_le _ _).trans (add_le_add le_rfl ?_))
  -- measure preservation of `T_r`
  have hTm := s19_measurable_normalizedDilation p r.1
  have hSm : MeasurableSet {g | ENNReal.ofReal s ≤ W g} := measurableSet_le measurable_const hWm
  rw [← Measure.map_apply hTm hSm, s19_map_normalizedDilation p r.2]
  -- Markov
  have hq2 : (0 : ℝ) ≤ 2 * q := by positivity
  have hsub : {g | ENNReal.ofReal s ≤ W g} ⊆
      {g | ENNReal.ofReal s ^ (2 * q) ≤ W g ^ (2 * q)} :=
    fun g hg => ENNReal.rpow_le_rpow hg hq2
  have hpow : ENNReal.ofReal s ^ (2 * q) = ENNReal.ofReal (s ^ (2 * q)) :=
    ENNReal.ofReal_rpow_of_pos hs
  have hspos : 0 < s ^ (2 * q) := Real.rpow_pos_of_pos hs _
  refine (measure_mono hsub).trans ?_
  refine (meas_ge_le_lintegral_div (hWm.pow_const _).aemeasurable ?_ ?_).trans ?_
  · rw [hpow]; exact (ENNReal.ofReal_pos.mpr hspos).ne'
  · rw [hpow]; exact ENNReal.ofReal_ne_top
  rw [hpow, ENNReal.ofReal_div_of_pos hspos]
  exact ENNReal.div_le_div_right (hmom δ hδ1) _

/-- **The one-sided bound on the rescaling scalar.** There are constants
`y₀, M₀ > 0` and a variance constant `K`, all independent of the radius, such
that for every radius `r`, every deterministic scalar `k > 0` with the
transformed-rule identity, every Chebyshev level `λ` with `8(|log r| + K) ≤ λ²`
and every bound `B` on the prelimit normalizer ratios `r a_{ε/r}/a_ε`
(`ε ≤ 1, ε ≤ r`),
`k ≤ 2 B e^{2ξλ} M₀ / y₀`. -/
theorem i12c_character_upper (p : Parameters) (est : UniformEstimates p) (D : Rule p)
    (hD : Canonical p D) (hPre : PreStrong p D) :
    ∃ y₀ M₀ K : ℝ, 0 < y₀ ∧ 0 < M₀ ∧
      ∀ (r : Scale) (k lam B : ℝ), 0 < k → S19TransformIdentity p D r.1 k → 0 < lam →
        8 * (|Real.log r.1| + K) ≤ lam ^ 2 → 0 < B →
        (∀ ε : Scale, ε.1 ≤ 1 → ε.1 ≤ r.1 → r.1 * a p (S11.divScale ε r) / a p ε ≤ B) →
        k ≤ 2 * B * Real.exp (2 * (p.ξ.1 * lam)) * M₀ / y₀ := by
  have hd : 2 ≤ p.d := s19_two_le_dim p
  have hd0 : 0 < p.d := by omega
  have _ := s19_normLGFLaw_prob p
  set μ := HigherDimLQGMetric.normLGFLaw p.d
  set u : Space p.d := 0
  set v : Space p.d := HigherDimLFPP.e₁ p.d
  have huv : u ≠ v := (HigherDimLFPP.e₁_ne_zero hd0).symm
  -- upper point-distance moments (Theorem 11.1, third clause), on the whole space
  obtain ⟨q, _β, hq, _hβ, hmom3, -⟩ := est.2.2
  obtain ⟨Cm, hCm, hmomC⟩ := hmom3 ⊤ isConnected_univ u v trivial trivial
  have hmom : ∀ ε : Scale, ε.1 ≤ 1 →
      (∫⁻ h, (normalizedLFPP p ε h (u, v)) ^ (2 * q) ∂μ) ≤ ENNReal.ofReal Cm :=
    fun ε hε => hmomC ε hε
  -- a positive lower threshold for `E_h(u,v)`
  have hYm : Measurable (fun h : Distribution p.d => D h (u, v)) := i12c_measurable_eval hD.1 (u, v)
  have hYpos : ∀ᵐ h ∂μ, 0 < D h (u, v) := ae_of_all _ fun h =>
    pos_iff_ne_zero.mpr fun h0 => huv (((D h).toExtMetric.eq_zero_iff u v).mp h0)
  obtain ⟨y₀, hy₀, hPy₀⟩ := S13.exists_pos_lower_threshold μ hYm hYpos
    (by norm_num : (0 : ℝ) < 1 / 4)
  -- the spherical-average variance bound
  obtain ⟨K, hK⟩ := HigherDimLQGContinuity.exists_variance_sphereAvg_le hd
  -- the canonical coupling
  obtain ⟨ε, hε, htransfer⟩ := i12c_coupling_transfer p D hD
  set M₀ : ℝ := (8 / 3 * Cm) ^ (2 * q)⁻¹
  have hM₀ : 0 < M₀ := Real.rpow_pos_of_pos (by positivity) _
  refine ⟨y₀, M₀, K, hy₀, hM₀, ?_⟩
  intro r k lam B hk hT hlam hlamK hB hxB
  have hξ := p.ξ.2
  set t : ℝ := k * Real.exp (-(p.ξ.1 * lam)) * y₀
  have ht : 0 < t := by positivity
  -- Chebyshev for `h_r(0)`
  obtain ⟨hg, hmean⟩ := HigherDimLQGContinuity.hasGaussianLaw_sphereAvg_normLGFLaw hd r.2
  have hcheb : μ {h | lam ≤ |HigherDimLQGMetric.sphereAvg h r.1 0|} ≤ ENNReal.ofReal (1 / 8) := by
    have hincl : {h : Distribution p.d | lam ≤ |HigherDimLQGMetric.sphereAvg h r.1 0|} ⊆
        {h | lam ≤ |HigherDimLQGMetric.sphereAvg h r.1 0 -
          (∫ g, HigherDimLQGMetric.sphereAvg g r.1 0 ∂μ)|} := by
      intro h hh
      change lam ≤ |HigherDimLQGMetric.sphereAvg h r.1 0 -
        (∫ g, HigherDimLQGMetric.sphereAvg g r.1 0 ∂μ)|
      rw [hmean, sub_zero]
      exact hh
    refine (measure_mono hincl).trans
      ((meas_ge_le_variance_div_sq hg.memLp_two hlam).trans (ENNReal.ofReal_le_ofReal ?_))
    have hv := hK r.1 r.2
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  -- step 1: the canonical rule exceeds `t` at `(ru,rv)` with probability ≥ 5/8
  have hTm := s19_measurable_normalizedDilation p r.1
  have hTmap := s19_map_normalizedDilation p r.2
  have hpin := s19_pinned_dilation_identity p D hPre r.2 hT
  have hYT : μ {h | D (s19NormalizedDilation p r.1 h) (u, v) ≤ ENNReal.ofReal y₀} ≤
      ENNReal.ofReal (1 / 4) := by
    have heq : μ ((s19NormalizedDilation p r.1) ⁻¹' {g | D g (u, v) ≤ ENNReal.ofReal y₀}) =
        μ {g | D g (u, v) ≤ ENNReal.ofReal y₀} := by
      rw [← Measure.map_apply hTm (measurableSet_le hYm measurable_const), hTmap]
    exact heq.le.trans hPy₀
  set S := {h : Distribution p.d | ENNReal.ofReal t ≤ D h (r.1 • u, r.1 • v)}
  have hSm : MeasurableSet S := measurableSet_le measurable_const (i12c_measurable_eval hD.1 _)
  have hScompl : (Sᶜ : Set (Distribution p.d)) ≤ᵐ[μ]
      ({h | D (s19NormalizedDilation p r.1 h) (u, v) ≤ ENNReal.ofReal y₀} ∪
        {h | lam ≤ |HigherDimLQGMetric.sphereAvg h r.1 0|} : Set (Distribution p.d)) := by
    filter_upwards [hpin] with h hh hnot
    by_contra hcon
    simp only [mem_union, mem_ofPred_eq, not_or, not_le] at hcon
    apply hnot
    show ENNReal.ofReal t ≤ D h (r.1 • u, r.1 • v)
    rw [hh u v]
    have he : Real.exp (-(p.ξ.1 * lam)) ≤
        Real.exp (p.ξ.1 * HigherDimLQGMetric.sphereAvg h r.1 0) := by
      apply Real.exp_le_exp.mpr
      have h1 := neg_abs_le (HigherDimLQGMetric.sphereAvg h r.1 0)
      have h2 : -lam ≤ HigherDimLQGMetric.sphereAvg h r.1 0 := by linarith [hcon.2]
      nlinarith
    calc ENNReal.ofReal t = ENNReal.ofReal k *
          (ENNReal.ofReal (Real.exp (-(p.ξ.1 * lam))) * ENNReal.ofReal y₀) := by
          rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← ENNReal.ofReal_mul hk.le]
          simp only [t, mul_assoc]
      _ ≤ _ := by
          gcongr
          exact hcon.1.le
  have hS58 : ENNReal.ofReal (5 / 8) ≤ μ S := by
    have hc : μ Sᶜ ≤ ENNReal.ofReal (3 / 8) := by
      calc μ Sᶜ ≤ μ ({h | D (s19NormalizedDilation p r.1 h) (u, v) ≤ ENNReal.ofReal y₀} ∪
            {h | lam ≤ |HigherDimLQGMetric.sphereAvg h r.1 0|}) := measure_mono_ae hScompl
        _ ≤ μ {h | D (s19NormalizedDilation p r.1 h) (u, v) ≤ ENNReal.ofReal y₀} +
            μ {h | lam ≤ |HigherDimLQGMetric.sphereAvg h r.1 0|} := measure_union_le _ _
        _ ≤ ENNReal.ofReal (1 / 4) + ENNReal.ofReal (1 / 8) := add_le_add hYT hcheb
        _ = ENNReal.ofReal (3 / 8) := by
          rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]
          norm_num
    have hsum := measure_add_measure_compl (μ := μ) hSm
    rw [measure_univ] at hsum
    have h1 : ENNReal.ofReal (5 / 8) + ENNReal.ofReal (3 / 8) = 1 := by
      rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]
      norm_num
    have h2 : ENNReal.ofReal (5 / 8) + ENNReal.ofReal (3 / 8) ≤ μ S + ENNReal.ofReal (3 / 8) := by
      rw [h1, ← hsum]
      gcongr
    exact (ENNReal.add_le_add_iff_right ENNReal.ofReal_ne_top).mp h2
  -- step 2: transfer to the prelimit along the coupling sequence
  have hev := htransfer (r.1 • u, r.1 • v) (ENNReal.ofReal t) (ENNReal.ofReal (t / 2))
    (5 / 8) (1 / 2) ((ENNReal.ofReal_lt_ofReal_iff ht).mpr (by linarith)) (by norm_num)
    (by norm_num) hS58
  have hεv : Tendsto (fun n => (ε n).1) atTop (𝓝 0) := tendsto_comap_iff.mp hε
  obtain ⟨n, hn1, hn2⟩ := (hev.and (hεv.eventually (ge_mem_nhds (lt_min one_pos r.2)))).exists
  have hεn1 : (ε n).1 ≤ 1 := hn2.trans (min_le_left _ _)
  have hεnr : (ε n).1 ≤ r.1 := hn2.trans (min_le_right _ _)
  -- step 3: the prelimit tail bound
  have htail := i12c_prelimit_tail p hq u v hmom (ε n) r hεnr (lam := lam) hB
    (half_pos ht) (hxB (ε n) hεn1 hεnr)
  set s : ℝ := t / 2 / (B * Real.exp (p.ξ.1 * lam))
  have hs : 0 < s := by positivity
  have hcomb : ENNReal.ofReal (1 / 2) ≤ ENNReal.ofReal (1 / 8 + Cm / s ^ (2 * q)) := by
    rw [ENNReal.ofReal_add (by norm_num) (by positivity)]
    exact hn1.trans (htail.trans (add_le_add hcheb le_rfl))
  have hreal : 1 / 2 ≤ 1 / 8 + Cm / s ^ (2 * q) :=
    (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hcomb
  have hspos : 0 < s ^ (2 * q) := Real.rpow_pos_of_pos hs _
  have hsq : s ^ (2 * q) ≤ 8 / 3 * Cm := by
    have h3 : 3 / 8 ≤ Cm / s ^ (2 * q) := by linarith
    rw [le_div_iff₀ hspos] at h3
    linarith
  have hsM : s ≤ M₀ := by
    have h2q : (2 * q) ≠ 0 := by positivity
    calc s = (s ^ (2 * q)) ^ (2 * q)⁻¹ := (Real.rpow_rpow_inv hs.le h2q).symm
      _ ≤ (8 / 3 * Cm) ^ (2 * q)⁻¹ :=
          Real.rpow_le_rpow hspos.le hsq (inv_nonneg.mpr (by positivity))
  -- step 4: arithmetic
  have hE := Real.exp_pos (p.ξ.1 * lam)
  have hts : t ≤ 2 * B * Real.exp (p.ξ.1 * lam) * M₀ := by
    have : t / 2 / (B * Real.exp (p.ξ.1 * lam)) ≤ M₀ := hsM
    rw [div_le_iff₀ (by positivity)] at this
    linarith
  have hexp2 : Real.exp (2 * (p.ξ.1 * lam)) =
      Real.exp (p.ξ.1 * lam) * Real.exp (p.ξ.1 * lam) := by
    rw [← Real.exp_add]; ring_nf
  have hinv : Real.exp (-(p.ξ.1 * lam)) * Real.exp (p.ξ.1 * lam) = 1 := by
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  rw [le_div_iff₀ hy₀, hexp2]
  have := mul_le_mul_of_nonneg_right hts hE.le
  calc k * y₀ = t * Real.exp (p.ξ.1 * lam) := by
        simp only [t]
        calc k * y₀ = k * y₀ * (Real.exp (-(p.ξ.1 * lam)) * Real.exp (p.ξ.1 * lam)) := by
              rw [hinv, mul_one]
          _ = _ := by ring
    _ ≤ 2 * B * Real.exp (p.ξ.1 * lam) * M₀ * Real.exp (p.ξ.1 * lam) := this
    _ = _ := by ring

/-- A Chebyshev level `λ = θ|log r| + M` with `M = 4/θ + 8(|K|+1)` satisfies
`8(|log r| + K) ≤ λ²` at every radius. -/
theorem i12c_level_sq {θ K L : ℝ} (hθ : 0 < θ) (hL : 0 ≤ L) :
    8 * (L + K) ≤ (θ * L + (4 / θ + 8 * (|K| + 1))) ^ 2 := by
  set M := 4 / θ + 8 * (|K| + 1)
  have hθM : 8 ≤ 2 * θ * M := by
    have : 2 * θ * M = 8 + 2 * θ * (8 * (|K| + 1)) := by
      simp only [M]; field_simp; ring
    rw [this]
    have : 0 ≤ 2 * θ * (8 * (|K| + 1)) := by positivity
    linarith
  have hM1 : 8 * (|K| + 1) ≤ M := by
    have : 0 ≤ 4 / θ := by positivity
    simp only [M]; linarith
  have hMK : 8 * K ≤ M ^ 2 := by
    have hK : K ≤ |K| := le_abs_self K
    have h1 : 1 ≤ M := by nlinarith [abs_nonneg K]
    nlinarith [abs_nonneg K]
  nlinarith [sq_nonneg (θ * L), mul_nonneg hθ.le hL]

/-- `e^{2ξ(θ|log r| + M)} = e^{2ξM} r^{∓2ξθ}`: below radius one the level costs a
power `r^{-2ξθ}`, above radius one a power `r^{2ξθ}`. -/
theorem i12c_exp_level (ξ θ M r : ℝ) :
    Real.exp (2 * (ξ * (θ * |Real.log r| + M))) =
      Real.exp (2 * (ξ * M)) * Real.exp (2 * ξ * θ * |Real.log r|) := by
  rw [← Real.exp_add]; ring_nf

/-- **The power-type one-sided bounds.** For every `η > 0` there is `A` with
`k(r) ≤ A r^{ξQ−η}` for `r ≤ 1` and `k(r) ≤ A r^{ξQ+η}` for `r ≥ 1`, from
`i12c_character_upper` and the normalizer ratio bounds of Theorem 11.1(1). -/
theorem i12c_character_pow_bounds (p : Parameters) (est : UniformEstimates p) (D : Rule p)
    (hD : Canonical p D) (hPre : PreStrong p D) (k : ℝ → ℝ)
    (hkpos : ∀ r, 0 < r → 0 < k r)
    (hkT : ∀ r : Scale, S19TransformIdentity p D r.1 (k r.1)) :
    ∀ η : ℝ, 0 < η → ∃ A : ℝ, 0 < A ∧
      (∀ r : ℝ, 0 < r → r ≤ 1 → k r ≤ A * r ^ (p.ξ.1 * Q p - η)) ∧
      (∀ r : ℝ, 1 ≤ r → k r ≤ A * r ^ (p.ξ.1 * Q p + η)) := by
  obtain ⟨y₀, M₀, K, hy₀, hM₀, hup⟩ := i12c_character_upper p est D hD hPre
  have hξ := p.ξ.2
  have hχ : 1 - χ p = p.ξ.1 * Q p := by simp only [χ]; ring
  have ha := (i01_holds p).1
  intro η hη
  obtain ⟨c₀, C₀, hc₀, hC₀, hbd⟩ := est.1 (η / 2) (half_pos hη)
  set θ := η / (4 * p.ξ.1)
  have hθ : 0 < θ := by positivity
  set Mθ := 4 / θ + 8 * (|K| + 1)
  have h2ξθ : 2 * p.ξ.1 * θ = η / 2 := by simp only [θ]; field_simp; ring
  set A := 2 * max C₀ c₀⁻¹ * Real.exp (2 * (p.ξ.1 * Mθ)) * M₀ / y₀
  have hA : 0 < A := by positivity
  refine ⟨A, hA, ?_, ?_⟩
  · intro r hr hr1
    set B := max C₀ c₀⁻¹ * r ^ (p.ξ.1 * Q p - η / 2)
    have hB : 0 < B := by positivity
    have hxB : ∀ ε : Scale, ε.1 ≤ 1 → ε.1 ≤ r → r * a p (S11.divScale ε ⟨r, hr⟩) / a p ε ≤ B := by
      intro ε hε1 hεr
      have hε0 := ε.2
      have hyx : ε.1 ≤ ε.1 / r := le_div_self hε0.le hr hr1
      have hx1 : ε.1 / r ≤ 1 := (div_le_one hr).mpr hεr
      obtain ⟨-, h2⟩ := S13.normalizer_ratio_bounds p hbd hε0 hyx hx1
      have hxy : ε.1 / r / ε.1 = r⁻¹ := by field_simp
      rw [hxy] at h2
      have hδ : a p (S11.divScale ε ⟨r, hr⟩) / a p ε =
          a p ⟨ε.1 / r, hε0.trans_le hyx⟩ / a p ⟨ε.1, hε0⟩ := rfl
      rw [mul_div_assoc, hδ]
      calc r * (a p ⟨ε.1 / r, hε0.trans_le hyx⟩ / a p ⟨ε.1, hε0⟩)
          ≤ r * (C₀ * r⁻¹ ^ (χ p + η / 2)) := mul_le_mul_of_nonneg_left h2 hr.le
        _ = C₀ * r ^ (p.ξ.1 * Q p - η / 2) := by
            rw [Real.inv_rpow hr.le, ← Real.rpow_neg hr.le, ← hχ]
            rw [show r * (C₀ * r ^ (-(χ p + η / 2))) = C₀ * (r ^ (1 : ℝ) * r ^ (-(χ p + η / 2))) by
              rw [Real.rpow_one]; ring, ← Real.rpow_add hr]
            ring_nf
        _ ≤ B := mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
    have hlev := i12c_level_sq (K := K) hθ (abs_nonneg (Real.log r))
    have hlam : 0 < θ * |Real.log r| + Mθ := by positivity
    have hk := hup ⟨r, hr⟩ (k r) (θ * |Real.log r| + Mθ) B (hkpos r hr) (hkT ⟨r, hr⟩) hlam
      hlev hB hxB
    rw [i12c_exp_level _ _ _ r, h2ξθ] at hk
    have hlog : |Real.log r| = -Real.log r := abs_of_nonpos (Real.log_nonpos hr.le hr1)
    have hpow : Real.exp (η / 2 * |Real.log r|) = r ^ (-(η / 2)) := by
      rw [hlog, Real.rpow_def_of_pos hr]; ring_nf
    rw [hpow] at hk
    refine hk.trans (le_of_eq ?_)
    have hcomb : r ^ (p.ξ.1 * Q p - η / 2) * r ^ (-(η / 2)) = r ^ (p.ξ.1 * Q p - η) := by
      rw [← Real.rpow_add hr]; ring_nf
    simp only [A, B]
    rw [← hcomb]
    ring
  · intro r hr1
    have hr : 0 < r := lt_of_lt_of_le one_pos hr1
    set B := max C₀ c₀⁻¹ * r ^ (p.ξ.1 * Q p + η / 2)
    have hB : 0 < B := by positivity
    have hxB : ∀ ε : Scale, ε.1 ≤ 1 → ε.1 ≤ r → r * a p (S11.divScale ε ⟨r, hr⟩) / a p ε ≤ B := by
      intro ε hε1 _hεr
      have hε0 := ε.2
      have hy0 : 0 < ε.1 / r := div_pos hε0 hr
      have hyx : ε.1 / r ≤ ε.1 := div_le_self hε0.le hr1
      obtain ⟨h1, -⟩ := S13.normalizer_ratio_bounds p hbd hy0 hyx hε1
      have hxy : ε.1 / (ε.1 / r) = r := by field_simp
      rw [hxy] at h1
      have hδ : a p (S11.divScale ε ⟨r, hr⟩) = a p ⟨ε.1 / r, hy0⟩ := rfl
      have haε : a p ε = a p ⟨ε.1, hy0.trans_le hyx⟩ := rfl
      have hpos1 := ha ⟨ε.1 / r, hy0⟩
      have hpos2 := ha ε
      rw [hδ]
      rw [← haε] at h1
      -- `c₀ r^{χ-η/2} ≤ a_ε / a_{ε/r}`
      have hc : 0 < c₀ * r ^ (χ p - η / 2) := by positivity
      have hinv : a p ⟨ε.1 / r, hy0⟩ / a p ε ≤ (c₀ * r ^ (χ p - η / 2))⁻¹ := by
        rw [div_le_iff₀ hpos2]
        rw [le_div_iff₀ hpos1] at h1
        rw [inv_mul_eq_div, le_div_iff₀ hc]
        linarith
      calc r * a p ⟨ε.1 / r, hy0⟩ / a p ε = r * (a p ⟨ε.1 / r, hy0⟩ / a p ε) := by ring
        _ ≤ r * (c₀ * r ^ (χ p - η / 2))⁻¹ := mul_le_mul_of_nonneg_left hinv hr.le
        _ = c₀⁻¹ * r ^ (p.ξ.1 * Q p + η / 2) := by
            rw [mul_inv, ← Real.rpow_neg hr.le, ← hχ]
            rw [show r * (c₀⁻¹ * r ^ (-(χ p - η / 2))) =
                c₀⁻¹ * (r ^ (1 : ℝ) * r ^ (-(χ p - η / 2))) by rw [Real.rpow_one]; ring,
              ← Real.rpow_add hr]
            ring_nf
        _ ≤ B := mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
    have hlev := i12c_level_sq (K := K) hθ (abs_nonneg (Real.log r))
    have hlam : 0 < θ * |Real.log r| + Mθ := by positivity
    have hk := hup ⟨r, hr⟩ (k r) (θ * |Real.log r| + Mθ) B (hkpos r hr) (hkT ⟨r, hr⟩) hlam
      hlev hB hxB
    rw [i12c_exp_level _ _ _ r, h2ξθ] at hk
    have hlog : |Real.log r| = Real.log r := abs_of_nonneg (Real.log_nonneg hr1)
    have hpow : Real.exp (η / 2 * |Real.log r|) = r ^ (η / 2) := by
      rw [hlog, Real.rpow_def_of_pos hr]; ring_nf
    rw [hpow] at hk
    refine hk.trans (le_of_eq ?_)
    have hcomb : r ^ (p.ξ.1 * Q p + η / 2) * r ^ (η / 2) = r ^ (p.ξ.1 * Q p + η) := by
      rw [← Real.rpow_add hr]; ring_nf
    simp only [A, B]
    rw [← hcomb]
    ring

/-- **SV-19.5, the scalar identification without (13.2) or U4.** A positive
multiplicative family of deterministic rescaling scalars of a canonical
`PreStrong` rule is `k(r) = r^{ξQ}`. -/
theorem i12c_character_eq_rpow (p : Parameters) (est : UniformEstimates p) (D : Rule p)
    (hD : Canonical p D) (hPre : PreStrong p D) (k : ℝ → ℝ)
    (hkpos : ∀ r, 0 < r → 0 < k r)
    (hkmul : ∀ r s, 0 < r → 0 < s → k (r * s) = k r * k s)
    (hkT : ∀ r : Scale, S19TransformIdentity p D r.1 (k r.1)) :
    ∀ r, 0 < r → k r = r ^ (p.ξ.1 * Q p) := by
  have hpb := i12c_character_pow_bounds p est D hD hPre k hkpos hkT
  have hkone : k 1 = 1 := by
    have h := hkmul 1 1 one_pos one_pos
    rw [one_mul] at h
    exact s19_character_one (hkpos 1 one_pos) h
  apply s19_character_eq_rpow k (p.ξ.1 * Q p) hkpos hkmul
  intro η hη
  obtain ⟨A, hA, hsmall, hlarge⟩ := hpb η hη
  refine ⟨A⁻¹, A, inv_pos.mpr hA, hA, fun r hr hr1 => ⟨?_, hsmall r hr hr1⟩⟩
  have hri : 1 ≤ r⁻¹ := one_le_inv_iff₀.mpr ⟨hr, hr1⟩
  have hup := hlarge r⁻¹ hri
  have hm := hkmul r r⁻¹ hr (inv_pos.mpr hr)
  rw [mul_inv_cancel₀ hr.ne', hkone] at hm
  have hkr := hkpos r hr
  have hkri := hkpos r⁻¹ (inv_pos.mpr hr)
  rw [Real.inv_rpow hr.le] at hup
  have hp := Real.rpow_pos_of_pos hr (p.ξ.1 * Q p + η)
  -- `k r = 1 / k r⁻¹ ≥ A⁻¹ r^{ξQ+η}`
  have : A⁻¹ * r ^ (p.ξ.1 * Q p + η) * k r⁻¹ ≤ 1 := by
    calc A⁻¹ * r ^ (p.ξ.1 * Q p + η) * k r⁻¹
        ≤ A⁻¹ * r ^ (p.ξ.1 * Q p + η) * (A * (r ^ (p.ξ.1 * Q p + η))⁻¹) := by
          gcongr
      _ = 1 := by field_simp
  have h2 : A⁻¹ * r ^ (p.ξ.1 * Q p + η) * k r⁻¹ ≤ k r * k r⁻¹ := by rw [← hm]; exact this
  exact le_of_mul_le_mul_right h2 hkri

/-- The exact power profile `r ↦ r^{ξQ}`, used as the shared raw profile of the
I12 inputs. (The identification of the rescaling character with this power is
proved above, so no profile has to be extracted from §12's coordinates.) -/
def i12PowerProfile (p : Parameters) : Rule p → ℝ → ℝ := fun _ r => r ^ (p.ξ.1 * Q p)

/-- **`I12RawScaleComparisonInput`, proved** for the power profile (with
`C_η = 1`). -/
theorem I12RawScaleComparisonInput_holds (p : Parameters) :
    I12RawScaleComparisonInput p (i12PowerProfile p) := by
  intro _ D _ _ η hη
  refine ⟨1, le_rfl, fun r R hr hrR => ?_⟩
  have hR : 0 < R := hr.trans_le hrR
  have hq : r ^ (p.ξ.1 * Q p) / R ^ (p.ξ.1 * Q p) = (r / R) ^ (p.ξ.1 * Q p) :=
    (Real.div_rpow hr.le hR.le _).symm
  have h0 : 0 < r / R := div_pos hr hR
  have h1 : r / R ≤ 1 := (div_le_one hR).mpr hrR
  simp only [i12PowerProfile, hq, inv_one, one_mul]
  exact ⟨Real.rpow_le_rpow_of_exponent_ge h0 h1 (by linarith),
    Real.rpow_le_rpow_of_exponent_ge h0 h1 (by linarith)⟩

/-- **`I12RescalingCharacterInput`, proved from Proposition 13.11 alone** (in its
assembly form `S19RescaledWeakClassInput`), for the power profile: the
character is exactly `k(r) = r^{ξQ}`. Proposition 13.31 and Theorem 11.1 are
the input's own premises (`CanonicalRigidityStatement`, `UniformEstimates`). -/
theorem I12RescalingCharacterInput_holds (p : Parameters)
    (hClass : S19RescaledWeakClassInput p) :
    I12RescalingCharacterInput p (i12PowerProfile p) := by
  intro est rig D hD hPre
  have hex := fun r : Scale => s19_exists_transform_scalar p hClass est rig D hD hPre r
  choose kS hkSpos hkS using hex
  let k : ℝ → ℝ := fun r => if hr : 0 < r then kS ⟨r, hr⟩ else 1
  have hkval : ∀ r : Scale, k r.1 = kS r := fun r => by simp only [k, r.2, ↓reduceDIte]
  have hkpos : ∀ r, 0 < r → 0 < k r := fun r hr => by
    simp only [k, hr, ↓reduceDIte]; exact hkSpos ⟨r, hr⟩
  have hkT : ∀ r : Scale, S19TransformIdentity p D r.1 (k r.1) := fun r => by
    rw [hkval r]; exact hkS r
  have hkmul : ∀ r s, 0 < r → 0 < s → k (r * s) = k r * k s := fun r s hr hs =>
    s19_transform_scalar_mul p D hPre hr hs (hkpos r hr) (hkpos s hs)
      (hkpos (r * s) (mul_pos hr hs)) (hkT ⟨r, hr⟩) (hkT ⟨s, hs⟩) (hkT ⟨r * s, mul_pos hr hs⟩)
  have hk := i12c_character_eq_rpow p est D hD hPre k hkpos hkmul hkT
  refine ⟨fun r => r ^ (p.ξ.1 * Q p), fun r hr => Real.rpow_pos_of_pos hr _,
    fun r s hr hs => Real.mul_rpow hr.le hs.le, ⟨1, 1, one_pos, one_pos, fun r _ => ?_⟩, ?_⟩
  · simp only [i12PowerProfile, Real.one_rpow, div_one, one_mul, le_refl, and_self]
  · intro Ω _ P _ g hg r
    have h := hkT r P g hg
    rw [hk r.1 r.2] at h
    exact h

end PositiveQMetric.Interfaces

#print axioms PositiveQMetric.Interfaces.i12c_coupling_transfer
#print axioms PositiveQMetric.Interfaces.i12c_prelimit_tail
#print axioms PositiveQMetric.Interfaces.i12c_character_upper
#print axioms PositiveQMetric.Interfaces.i12c_character_pow_bounds
#print axioms PositiveQMetric.Interfaces.i12c_character_eq_rpow
#print axioms PositiveQMetric.Interfaces.I12RawScaleComparisonInput_holds
#print axioms PositiveQMetric.Interfaces.I12RescalingCharacterInput_holds
