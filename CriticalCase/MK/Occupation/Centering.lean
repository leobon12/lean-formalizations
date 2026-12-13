import MinkowskiContent.Occupation.Centering

/-!
# Centering the marks: the von Bahr–Esseen sum bound and the spatial `p`-th moment (packet OCC-0)

Source: [MK] = `source/minkowski-content-2026-11-24.pdf`, §11, proof of Theorem 11.2, "It remains to center the marks"
(l. 1666–1683). Packet OCC-0 of `planning/PACKETS-MK.md`; graph nodes `MK:thm11.2#vbe-sum-bound` and
`MK:thm11.2#centering-spatial-moment` of `planning/graph/MK/DEPGRAPH.md`.

Everything here is `δ`-free; it reuses the subcritical F6 (`MinkowskiContent.Filtration.integral_abs_sum_rpow_le`,
`MinkowskiContent.Filtration.integral_abs_integral_rpow_le`) and the δ-free definition
`MinkowskiContent.Occupation.centVar`.

* `integral_sub_integral_eq_zero` — `∫ (g − ∫ g dν) dν = 0` for a probability measure `ν` (no integrability needed);
* `setIntegral_centVar_eq_zero_of_integrable` — freezing the mark: `E[U_x; A] = 0` for `A ∈ 𝓕_t` as soon as `U_x` is
  integrable (no envelope and no parameter relation: the subcritical `setIntegral_centVar_eq_zero` needs both);
* **`vbe_sum_bound`** (node `#vbe-sum-bound`);
* **`centering_spatial_moment`** (node `#centering-spatial-moment`);
* `lintegral_tsum_rpow_le` — Minkowski's inequality for countable sums in `[0, ∞]` (used for "Minkowski over the times").
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal
open HigherDimLFPP (Rd WN IsWhiteNoise)
open HigherDimLQGMetric (wnsSigma)
open MinkowskiContent.Field (filt)
open MinkowskiContent.Filtration (height alive)
open MinkowskiContent.Occupation (centVar meanChar)

namespace CriticalCase.MK.Occupation

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {W : WN d → Ω → ℝ}

/-! ## Freezing the mark: centering without an envelope -/

/-- `∫ (g(z) − ∫ g dν) ν(dz) = 0` for a probability measure `ν` (if `g ∉ L¹(ν)` both Bochner integrals vanish). -/
theorem integral_sub_integral_eq_zero {𝒵 : Type*} [MeasurableSpace 𝒵] {ν : Measure 𝒵} [IsProbabilityMeasure ν]
    (g : 𝒵 → ℝ) : ∫ z, (g z - ∫ z', g z' ∂ν) ∂ν = 0 := by
  by_cases hg : Integrable g ν
  · rw [integral_sub hg (integrable_const _), integral_const, probReal_univ, one_smul, sub_self]
  · refine integral_undef fun h => hg ?_
    exact (h.add (integrable_const (∫ z', g z' ∂ν))).congr (Eventually.of_forall fun z => by simp)

/-- **Centering by freezing the mark** (MK l. 1666–1670): if the mark `Z(x)` is measurable for the noise of scales `< e^{−t}`
and has law `ν`, `φ` is jointly measurable and `U_x = centVar … x` is integrable, then `E[U_x; A] = 0` for every `A ∈ 𝓕_t`. -/
theorem setIntegral_centVar_eq_zero_of_integrable {𝒵 : Type*} [MeasurableSpace 𝒵] (hW : IsWhiteNoise P W)
    (γ Q a : ℝ) {t : ℝ} (ht : 0 ≤ t) (x : Rd d) (T : ℝ) {S : Set (Rd d)} {Z : Rd d → Ω → 𝒵}
    (hZ : Measurable[wnsSigma P W S (Real.exp (-t))] (Z x)) {ν : Measure 𝒵} (hlaw : P.map (Z x) = ν)
    {φ : ℝ → 𝒵 → ℝ} (hφ : Measurable (Function.uncurry φ))
    (hint : Integrable (centVar P W γ Q a t T φ ν Z x) P) {A : Set Ω} (hA : MeasurableSet[filt P W t] A) :
    ∫ ω in A, centVar P W γ Q a t T φ ν Z x ω ∂P = 0 := by
  have := hW.isProbabilityMeasure
  have hZm := MinkowskiContent.Occupation.measurable_of_wnsSigma hZ
  have hν : IsProbabilityMeasure ν :=
    hlaw ▸ (Measure.isProbabilityMeasure_map_iff hZm.aemeasurable).2 inferInstance
  have hν' : IsProbabilityMeasure (P.map (Z x)) := by rw [hlaw]; exact hν
  have hmm := MinkowskiContent.Occupation.measurable_meanChar ν hφ
  set c : Ω → ℝ := (alive P W Q a t x).indicator fun _ => 1 with hc
  have hcm : Measurable[filt P W t] c :=
    measurable_const.indicator (MinkowskiContent.Filtration.measurableSet_alive_filt hW Q a ht le_rfl x)
  set V : Ω → ℝ × ℝ := fun ω => (height P W Q a t x ω, c ω) with hV
  have hVm : Measurable[filt P W t] V :=
    (MinkowskiContent.Filtration.measurable_height_filt hW Q a le_rfl x).prodMk hcm
  set Φ : (ℝ × ℝ) × 𝒵 → ℝ := fun q => q.1.2 * (Real.exp (d * t - γ * T) *
    (φ (q.1.1 - T) q.2 - meanChar ν φ (q.1.1 - T))) with hΦ
  have hΦm : Measurable Φ := (measurable_snd.comp measurable_fst).mul (measurable_const.mul
    ((hφ.comp (((measurable_fst.comp measurable_fst).sub_const T).prodMk measurable_snd)).sub
      (hmm.comp ((measurable_fst.comp measurable_fst).sub_const T))))
  have hU : ∀ ω, centVar P W γ Q a t T φ ν Z x ω = Φ (V ω, Z x ω) := by
    intro ω
    rw [MinkowskiContent.Occupation.centVar_eq P W γ Q a ht T φ ν Z x ω]
    by_cases h : ω ∈ alive P W Q a t x
    · simp [hΦ, hV, hc, indicator_of_mem h]
    · simp [hΦ, hV, hc, indicator_of_notMem h]
  simp_rw [hU]
  rw [MinkowskiContent.Filtration.setIntegral_freeze (MinkowskiContent.Field.filt_le t) hVm hZm
    (MinkowskiContent.Occupation.indep_filt_comap_of_wnsSigma hW hZ) hΦm
    (hint.congr (Eventually.of_forall hU)) hA]
  refine setIntegral_eq_zero_of_forall_eq_zero fun ω _ => ?_
  simp only [hΦ]
  rw [integral_const_mul, integral_const_mul, hlaw]
  have h0 := integral_sub_integral_eq_zero (ν := ν) (φ ((V ω).1 - T))
  rw [show meanChar ν φ ((V ω).1 - T) = ∫ z', φ ((V ω).1 - T) z' ∂ν from rfl, h0, mul_zero, mul_zero]

/-! ## The von Bahr–Esseen sum bound -/

/-- **Graph node `MK:thm11.2#vbe-sum-bound`** (MK l. 1672–1676): for `1 < p ≤ 2` there is `C_p` (depending only on `p`)
such that for random variables `X_i` (`i` in a finite set) which, given a σ-algebra `𝒢 = m none`, are independent and
centred — in the source's form (l. 1670–1672): `X_i` is measurable for `𝒢 ∨ m_i` with `𝒢, m_i` mutually independent
σ-algebras, and `E[X_i; A] = 0` for `A ∈ 𝒢` — one has `E|∑ X_i|^p ≤ C_p ∑ E|X_i|^p`. (Reuse of
`MinkowskiContent.Filtration.integral_abs_sum_rpow_le`, proved by induction from the scalar inequality
`MinkowskiContent.Filtration.abs_add_rpow_le`.) -/
theorem vbe_sum_bound {p : ℝ} (hp1 : 1 < p) (hp2 : p ≤ 2) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {Ω' : Type*} [mΩ : MeasurableSpace Ω'] (P' : Measure Ω') [IsProbabilityMeasure P']
      {ι : Type*} (m : Option ι → MeasurableSpace Ω'), (∀ k, m k ≤ mΩ) → iIndep m P' →
      ∀ (s : Finset ι) (X : ι → Ω' → ℝ), (∀ i ∈ s, AEStronglyMeasurable[m none ⊔ m (some i)] (X i) P') →
        (∀ i ∈ s, MemLp (X i) (ENNReal.ofReal p) P') →
        (∀ i ∈ s, ∀ A, MeasurableSet[m none] A → ∫ ω in A, X i ω ∂P' = 0) →
        ∫ ω, |∑ i ∈ s, X i ω| ^ p ∂P' ≤ C * ∑ i ∈ s, ∫ ω, |X i ω| ^ p ∂P' :=
  ⟨MinkowskiContent.Filtration.vbeConst p, by
    have := MinkowskiContent.Filtration.one_le_vbeConst (p := p) (by linarith); linarith,
    fun P' _ _ m hle hind s X hXm hXp hcent =>
      MinkowskiContent.Filtration.integral_abs_sum_rpow_le hp1 hp2 hle hind s hXm hXp hcent⟩

/-! ## The spatial `p`-th moment -/

/-- A measurable `f` with `∫⁻ ‖f‖ₑ^p < ∞` has `|f|^p` integrable. -/
theorem integrable_abs_rpow_of_lintegral {α : Type*} [MeasurableSpace α] {μ : Measure α} {f : α → ℝ}
    (hf : Measurable f) {p : ℝ} (hp : 0 < p) (hfin : ∫⁻ a, ‖f a‖ₑ ^ p ∂μ < ∞) :
    Integrable (fun a => |f a| ^ p) μ := by
  refine ⟨(hf.abs.pow_const p).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_enorm]
  refine lt_of_eq_of_lt (lintegral_congr fun a => ?_) hfin
  rw [Real.enorm_eq_ofReal_abs, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _),
    ← ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hp.le, Real.enorm_eq_ofReal_abs]

/-- A measurable `f` with `∫⁻ ‖f‖ₑ^p < ∞` is in `L^p`. -/
theorem memLp_of_lintegral {α : Type*} [MeasurableSpace α] {μ : Measure α} {f : α → ℝ} (hf : Measurable f) {p : ℝ}
    (hp : 0 < p) (hfin : ∫⁻ a, ‖f a‖ₑ ^ p ∂μ < ∞) : MemLp f (ENNReal.ofReal p) μ := by
  refine ⟨hf.aestronglyMeasurable, ?_⟩
  rw [eLpNorm_lt_top_iff_lintegral_rpow_enorm_lt_top (by simpa using hp) ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal hp.le]
  exact hfin

/-- **Graph node `MK:thm11.2#centering-spatial-moment`** (MK l. 1670–1683): for `1 < p ≤ 2`, a locality radius `R` and a
Borel weight `w` with compact support `K = tsupport w` and `|w| ≤ C_w`, there is `C` (depending only on `d, p, R, C_w`) such
that for every time `t ≥ 0`, threshold `T`, characteristic `φ`, law `ν` and marks `Z(x)` measurable for the noise of scales
`< e^{−t}` in `B(x, R e^{−t})` with law `ν` (the source's "mark of locality radius `R`, fixed law, independent of `𝓕_t`"),
and with uniformly finite `p`-th moments of the centred variables `U_{t,x} = centVar … x`:
`E|∫ w(x) U_{t,x} dx|^p ≤ C e^{−d(p−1)t} ∫_K E|U_{t,x}|^p dx`. No independence between distinct times is used.
(`centVar = e^{dt−γT} · 1{t<τ_a(x)}[φ(Y−T, Z) − m(Y−T)]` is the source's `U_{t,x}` times the deterministic factor
`e^{dt−γT}`, which appears on both sides with the same power `p`.) -/
theorem centering_spatial_moment (hW : IsWhiteNoise P W) {p : ℝ} (hp1 : 1 < p) (hp2 : p ≤ 2) (R : ℝ)
    {w : Rd d → ℝ} (hwm : Measurable w) (hwc : HasCompactSupport w) {Cw : ℝ} (hCw : ∀ x, |w x| ≤ Cw) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {𝒵 : Type} [MeasurableSpace 𝒵] (γ Q a t T : ℝ) (φ : ℝ → 𝒵 → ℝ) (ν : Measure 𝒵)
      (Z : Rd d → Ω → 𝒵) (K : ℝ), 0 ≤ t → Measurable (Function.uncurry φ) →
      (Measurable fun q : Rd d × Ω => Z q.1 q.2) →
      (∀ x, Measurable[wnsSigma P W (Metric.ball x (R * Real.exp (-t))) (Real.exp (-t))] (Z x)) →
      (∀ x, P.map (Z x) = ν) → (∀ x, ∫⁻ ω, ‖centVar P W γ Q a t T φ ν Z x ω‖ₑ ^ p ∂P ≤ ENNReal.ofReal K) →
      ∫⁻ ω, ‖∫ x, w x * centVar P W γ Q a t T φ ν Z x ω‖ₑ ^ p ∂P ≤
        ENNReal.ofReal (C * Real.exp (-(d * (p - 1) * t))) *
          ∫⁻ x in tsupport w, ∫⁻ ω, ‖centVar P W γ Q a t T φ ν Z x ω‖ₑ ^ p ∂P := by
  have hCw0 : 0 ≤ Cw := (abs_nonneg _).trans (hCw 0)
  have hp0 : 0 < p := by linarith
  have hsc : 0 ≤ MinkowskiContent.Filtration.spatialConst d p R := by
    unfold MinkowskiContent.Filtration.spatialConst MinkowskiContent.Filtration.vbeConst; positivity
  refine ⟨MinkowskiContent.Filtration.spatialConst d p R * Cw ^ p, mul_nonneg hsc (Real.rpow_nonneg hCw0 _),
    fun {𝒵} _ γ Q a t T φ ν Z K ht hφ hZm hZ hlaw hK => ?_⟩
  have := hW.isProbabilityMeasure
  have hν : IsProbabilityMeasure ν := (hlaw 0) ▸ (Measure.isProbabilityMeasure_map_iff
    (MinkowskiContent.Occupation.measurable_of_wnsSigma (hZ 0)).aemeasurable).2 inferInstance
  obtain ⟨U, hUdef⟩ : ∃ U, U = centVar P W γ Q a t T φ ν Z := ⟨_, rfl⟩
  rw [← hUdef] at hK ⊢
  have hUm : Measurable (Function.uncurry U) := by
    rw [hUdef]; exact MinkowskiContent.Occupation.measurable_centVar_uncurry Q a ht γ T hφ ν hZm
  have hUx : ∀ x, Measurable (U x) := fun x => hUm.comp measurable_prodMk_left
  have hUfin : ∀ x, ∫⁻ ω, ‖U x ω‖ₑ ^ p ∂P < ∞ := fun x => (hK x).trans_lt ENNReal.ofReal_lt_top
  have hUp : ∀ x, MemLp (U x) (ENNReal.ofReal p) P := fun x => memLp_of_lintegral (hUx x) hp0 (hUfin x)
  have hUi : ∀ x, Integrable (U x) P := fun x =>
    (hUp x).integrable (by rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hp1.le)
  have hUai : ∀ x, Integrable (fun ω => |U x ω| ^ p) P := fun x =>
    integrable_abs_rpow_of_lintegral (hUx x) hp0 (hUfin x)
  have hUeq : ∀ x, ENNReal.ofReal (∫ ω, |U x ω| ^ p ∂P) = ∫⁻ ω, ‖U x ω‖ₑ ^ p ∂P := fun x =>
    MinkowskiContent.Filtration.ofReal_integral_abs_rpow hp0.le (hUai x)
  have hUK : ∀ x, ∫ ω, |U x ω| ^ p ∂P ≤ max K 0 := by
    intro x
    have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top ((hUeq x).trans_le (hK x))
    rwa [ENNReal.toReal_ofReal (integral_nonneg fun ω => Real.rpow_nonneg (abs_nonneg _) _),
      ENNReal.toReal_ofReal'] at h
  have hcent : ∀ x A, MeasurableSet[filt P W t] A → ∫ ω in A, U x ω ∂P = 0 := by
    intro x A hA
    rw [hUdef] at hUi ⊢
    exact setIntegral_centVar_eq_zero_of_integrable hW γ Q a ht x T (hZ x) (hlaw x) hφ (hUi x) hA
  have hσ : ∀ x, Measurable[filt P W t ⊔ wnsSigma P W (Metric.ball x (R * Real.exp (-t))) (Real.exp (-t))]
      (U x) := by
    intro x
    rw [hUdef]
    exact MinkowskiContent.Occupation.measurable_centVar_sup hW ht T hφ ν x (hZ x)
  have hF6 := MinkowskiContent.Filtration.integral_abs_integral_rpow_le hW hp1 hp2 R t hUm hσ hUp hUK hcent
    hwm hwc hCw
  -- the left side is finite (Jensen), so it is the `ofReal` of its real integral
  have hwi := MinkowskiContent.Occupation.integrable_of_compact hwm hwc hCw
  have hXm : Measurable fun ω => ∫ x, w x * U x ω :=
    (((hwm.comp measurable_fst).mul hUm).stronglyMeasurable.integral_prod_left).measurable
  have hXfin : ∫⁻ ω, ‖∫ x, w x * U x ω‖ₑ ^ p ∂P < ∞ := by
    refine (MinkowskiContent.Occupation.lintegral_enorm_integral_rpow_le hp1 hwm hUm).trans_lt ?_
    refine ENNReal.mul_lt_top (ENNReal.rpow_lt_top_of_nonneg (by linarith) hwi.2.ne) ?_
    refine (lintegral_mono fun x => mul_le_mul' le_rfl (hK x)).trans_lt ?_
    rw [lintegral_mul_const _ hwm.enorm]
    exact ENNReal.mul_lt_top hwi.2 ENNReal.ofReal_lt_top
  rw [← MinkowskiContent.Filtration.ofReal_integral_abs_rpow hp0.le
    (integrable_abs_rpow_of_lintegral hXm hp0 hXfin)]
  refine (ENNReal.ofReal_le_ofReal hF6).trans ?_
  -- the right side: `|w|^p ≤ C_w^p 1_K`
  have hI0 : 0 ≤ ∫ x, |w x| ^ p * ∫ ω, |U x ω| ^ p ∂P :=
    integral_nonneg fun x => mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _)
      (integral_nonneg fun ω => Real.rpow_nonneg (abs_nonneg _) _)
  rw [ENNReal.ofReal_mul (mul_nonneg hsc (Real.exp_pos _).le)]
  have hKer : ENNReal.ofReal (∫ x, |w x| ^ p * ∫ ω, |U x ω| ^ p ∂P) ≤
      ENNReal.ofReal (Cw ^ p) * ∫⁻ x in tsupport w, ∫⁻ ω, ‖U x ω‖ₑ ^ p ∂P := by
    have hEUm : Measurable fun x => ∫ ω, |U x ω| ^ p ∂P :=
      ((hUm.abs.pow_const p).stronglyMeasurable.integral_prod_right' (ν := P)).measurable
    have hgi : Integrable (fun x => |w x| ^ p * ∫ ω, |U x ω| ^ p ∂P) := by
      have hsupp : Function.support (fun x => |w x| ^ p * ∫ ω, |U x ω| ^ p ∂P) ⊆ tsupport w := by
        intro x hx
        refine subset_tsupport w fun hw0 => hx ?_
        simp only [hw0, abs_zero, Real.zero_rpow hp0.ne', zero_mul]
      rw [← integrableOn_iff_integrable_of_support_subset hsupp]
      refine IntegrableOn.of_bound hwc.isCompact.measure_lt_top
        ((hwm.abs.pow_const p).mul hEUm).aestronglyMeasurable (Cw ^ p * max K 0)
        (Eventually.of_forall fun x => ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _)
        (integral_nonneg fun ω => Real.rpow_nonneg (abs_nonneg _) _))]
      exact mul_le_mul (Real.rpow_le_rpow (abs_nonneg _) (hCw x) hp0.le) (hUK x)
        (integral_nonneg fun ω => Real.rpow_nonneg (abs_nonneg _) _) (Real.rpow_nonneg hCw0 _)
    rw [ofReal_integral_eq_lintegral_ofReal hgi (Eventually.of_forall fun x => mul_nonneg
      (Real.rpow_nonneg (abs_nonneg _) _) (integral_nonneg fun ω => Real.rpow_nonneg (abs_nonneg _) _)),
      ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      ← lintegral_indicator (isClosed_tsupport w).measurableSet]
    refine lintegral_mono fun x => ?_
    by_cases hx : x ∈ tsupport w
    · rw [indicator_of_mem hx, ENNReal.ofReal_mul (Real.rpow_nonneg (abs_nonneg _) _), hUeq x]
      exact mul_le_mul' (ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow (abs_nonneg _) (hCw x) hp0.le)) le_rfl
    · rw [indicator_of_notMem hx, image_eq_zero_of_notMem_tsupport hx, abs_zero, Real.zero_rpow hp0.ne',
        zero_mul, ENNReal.ofReal_zero]
  calc ENNReal.ofReal (MinkowskiContent.Filtration.spatialConst d p R * Real.exp (-(d * (p - 1) * t))) *
        ENNReal.ofReal (∫ x, |w x| ^ p * ∫ ω, |U x ω| ^ p ∂P)
      ≤ ENNReal.ofReal (MinkowskiContent.Filtration.spatialConst d p R * Real.exp (-(d * (p - 1) * t))) *
        (ENNReal.ofReal (Cw ^ p) * ∫⁻ x in tsupport w, ∫⁻ ω, ‖U x ω‖ₑ ^ p ∂P) := mul_le_mul' le_rfl hKer
    _ = ENNReal.ofReal (MinkowskiContent.Filtration.spatialConst d p R * Cw ^ p * Real.exp (-(d * (p - 1) * t))) *
        ∫⁻ x in tsupport w, ∫⁻ ω, ‖U x ω‖ₑ ^ p ∂P := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul (mul_nonneg hsc (Real.exp_pos _).le)]
        congr 2
        ring

/-! ## Minkowski over countably many summands -/

/-- **Minkowski's inequality for countable sums** in `[0, ∞]`: `‖∑' fₙ‖_p ≤ ∑' ‖fₙ‖_p` (`p ≥ 1`). -/
theorem lintegral_tsum_rpow_le {α : Type*} [MeasurableSpace α] {μ : Measure α} {p : ℝ} (hp : 1 ≤ p)
    {f : ℕ → α → ℝ≥0∞} (hf : ∀ n, AEMeasurable (f n) μ) :
    (∫⁻ a, (∑' n, f n a) ^ p ∂μ) ^ (1 / p) ≤ ∑' n, (∫⁻ a, f n a ^ p ∂μ) ^ (1 / p) := by
  have hp0 : 0 < p := by linarith
  set c : ℕ → ℝ≥0∞ := fun n => (∫⁻ a, f n a ^ p ∂μ) ^ (1 / p) with hc
  set s : ℕ → α → ℝ≥0∞ := fun N a => ∑ n ∈ Finset.range N, f n a with hs
  have hsm : ∀ N, AEMeasurable (s N) μ := fun N => by
    simp only [hs]; exact Finset.aemeasurable_fun_sum _ fun n _ => hf n
  -- finite Minkowski
  have hfin : ∀ N, (∫⁻ a, s N a ^ p ∂μ) ^ (1 / p) ≤ ∑ n ∈ Finset.range N, c n := by
    intro N
    induction N with
    | zero =>
      simp only [hs, Finset.range_zero, Finset.sum_empty, ENNReal.zero_rpow_of_pos hp0, lintegral_zero]
      rw [ENNReal.zero_rpow_of_pos (by positivity)]
    | succ N ih =>
      have e : s (N + 1) = s N + f N := by
        funext a; simp only [hs, Finset.sum_range_succ, Pi.add_apply]
      rw [e, Finset.sum_range_succ]
      exact (ENNReal.lintegral_Lp_add_le (hsm N) (hf N) hp).trans (add_le_add ih le_rfl)
  -- pass to the limit
  have hmono : ∀ a, Monotone fun N => s N a ^ p := fun a N M hNM =>
    ENNReal.rpow_le_rpow (Finset.sum_le_sum_of_subset (Finset.range_mono hNM)) hp0.le
  have hlim : ∀ a, (∑' n, f n a) ^ p = ⨆ N, s N a ^ p := fun a =>
    tendsto_nhds_unique (((ENNReal.continuous_rpow_const (y := p)).tendsto _).comp (ENNReal.tendsto_nat_tsum _))
      (tendsto_atTop_iSup (hmono a))
  simp_rw [hlim]
  rw [lintegral_iSup' (fun N => (hsm N).pow_const p) (Eventually.of_forall hmono)]
  have hb : ∀ N, ∫⁻ a, s N a ^ p ∂μ ≤ (∑' n, c n) ^ p := by
    intro N
    have h1 := ENNReal.rpow_le_rpow ((hfin N).trans (ENNReal.sum_le_tsum _)) hp0.le
    rwa [← ENNReal.rpow_mul, one_div_mul_cancel hp0.ne', ENNReal.rpow_one] at h1
  calc (⨆ N, ∫⁻ a, s N a ^ p ∂μ) ^ (1 / p) ≤ ((∑' n, c n) ^ p) ^ (1 / p) :=
        ENNReal.rpow_le_rpow (iSup_le hb) (by positivity)
    _ = ∑' n, c n := by rw [← ENNReal.rpow_mul, mul_one_div_cancel hp0.ne', ENNReal.rpow_one]

end CriticalCase.MK.Occupation
