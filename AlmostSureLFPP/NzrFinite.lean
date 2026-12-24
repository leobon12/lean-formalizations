import AlmostSureLFPP.NzrHeat
import AlmostSureLFPP.StatementCheckCutoffs

/-!
# The medians at a positive cutoff

For every normalizer `N` (shell, point pair, unit square) and each of the three cutoffs:
* `measurable_normalizer`: `φ ↦ N(D^φ)` is a Borel function on `C(ℝ^d)`; so `N(D_h^ε)` is a random variable (`measurable_normalizer_mollify`, `measurable_normalizer_sharp`, `aemeasurable_normalizer_heat`).
* the median is a positive real number: `mollify_median_pos`, `sharp_median_pos` (`heat_median_pos` in `NzrHeat`), and `toReal` loses nothing: `ofReal_mollify_median`, `ofReal_sharp_median`, (`ofReal_heat_median`).
* `mollify_median_eq`: the median is the same for every pinned field on every probability space.
* `measurable_medianNormalizer`: `ε ↦ m_ε` is a Borel function on `(0,∞)`; `measurable_aEps`, `measurable_mollify_median`, `measurable_sharp_median`, `measurable_heat_median`.
-/

set_option autoImplicit false
open MeasureTheory Filter Topology Set TopologicalSpace
open PositiveQMetric NonposCharge
open HigherDimLQGMetric (normLGFLaw IsNormalizedLGF)
open HigherDimLFPP.DGZ (cbox obox)
open HigherDimLQGMetric.DGZ (lsph)
open scoped ENNReal NNReal

namespace AlmostSureLFPP.Nzr

variable {d : ℕ}

/-! ### Measurability of the normalizers -/

/-- Fields which are close on `U` have close distances in `U`. -/
theorem weightedDistanceIn_le_mul {ψ η : ℝ} {f g : Space d → ℝ} {U : Set (Space d)} (h : ∀ z ∈ U, ψ * f z ≤ ψ * g z + η) (x y : Space d) :
    weightedDistanceIn ψ f U x y ≤ ENNReal.ofReal (Real.exp η) * weightedDistanceIn ψ g U x y := by
  change (⨅ _, _) ≤ _ * ⨅ _, _
  rw [ENNReal.mul_iInf_of_ne (ENNReal.ofReal_pos.2 (Real.exp_pos _)).ne' ENNReal.ofReal_ne_top]
  refine iInf_mono fun γ => ?_
  change (∫⁻ t in Icc (0 : ℝ) 1, _) ≤ _ * ∫⁻ t in Icc (0 : ℝ) 1, _
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine setLIntegral_mono' measurableSet_Icc fun s hs => ?_
  rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← mul_assoc, ← Real.exp_add]
  refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 ?_) (norm_nonneg _))
  rw [add_comm]; exact h _ (γ.2.2 hs)

/-- A functional of the field in a compact set with this continuity is a Borel function. -/
theorem measurable_of_le_mul {ψ : ℝ} {K : Set (Space d)} (hK : IsCompact K) {G : C(Space d, ℝ) → ℝ≥0∞}
    (h : ∀ (f g : C(Space d, ℝ)) (η : ℝ), (∀ z ∈ K, ψ * f z ≤ ψ * g z + η) → G f ≤ ENNReal.ofReal (Real.exp η) * G g) : Measurable G := by
  refine LowerSemicontinuous.measurable fun f t ht => ?_
  obtain ⟨η, hη, hη'⟩ : ∃ η : ℝ, 0 < η ∧ ENNReal.ofReal (Real.exp η) * t < G f := by
    have h1 : Tendsto (fun η : ℝ => ENNReal.ofReal (Real.exp η) * t) (𝓝[>] 0) (𝓝 (ENNReal.ofReal (Real.exp 0) * t)) :=
      ENNReal.Tendsto.mul_const ((ENNReal.continuous_ofReal.comp Real.continuous_exp).continuousAt.tendsto.mono_left nhdsWithin_le_nhds) (.inr ht.ne_top)
    rw [Real.exp_zero, ENNReal.ofReal_one, one_mul] at h1
    have h0 : ∀ᶠ η : ℝ in 𝓝[>] 0, 0 < η := self_mem_nhdsWithin
    exact (h0.and (h1.eventually (gt_mem_nhds ht))).exists
  have h2 := Metric.tendstoUniformlyOn_iff.1 (ContinuousMap.tendsto_iff_forall_isCompact_tendstoUniformlyOn.1 (tendsto_id (x := 𝓝 f)) K hK) (η / (|ψ| + 1)) (by positivity)
  filter_upwards [h2] with g hg
  by_contra hc
  refine absurd (h f g η fun z hz => ?_) (not_le.2 ((mul_le_mul_right (not_lt.1 hc) _).trans_lt hη'))
  have h3 := (hg z hz).le
  rw [Real.dist_eq, le_div_iff₀ (by positivity)] at h3
  have h4 : ψ * f z - ψ * g z ≤ |ψ| * |f z - g z| := by rw [← mul_sub, ← abs_mul]; exact le_abs_self _
  have h5 : 0 ≤ |f z - g z| := abs_nonneg _
  simp only [id] at h3
  nlinarith

/-- **`φ ↦ N(D^φ)` is a Borel function on `C(ℝ^d)`**, for each allowed normalizer. -/
theorem measurable_normalizer {q : ℝ} {N : InternalDist d → ℝ≥0∞} (hN : IsNormalizer q N) (ψ : ℝ) : Measurable fun φ : C(Space d, ℝ) => N (weightedDistanceIn ψ φ) := by
  cases hN with
  | @shell _ a _ _ => exact ST.measurable_setDist_lfppDist ψ (cbox 0 a) (lsph 0 (2 * a))
  | point _ =>
    refine measurable_of_le_mul (ψ := ψ) (isCompact_cbox 0 2) fun f g η h => weightedDistanceIn_le_mul (fun z hz => h z fun i => (hz i).le) _ _
  | square =>
    refine measurable_of_le_mul (ψ := ψ) ST.isCompact_unitSquare fun f g η h => ?_
    have h0 : ENNReal.ofReal (Real.exp η) ≠ 0 := (ENNReal.ofReal_pos.2 (Real.exp_pos _)).ne'
    unfold squareCrossing
    simp only [ENNReal.mul_iInf_of_ne h0 ENNReal.ofReal_ne_top]
    exact iInf₂_mono fun x _ => iInf₂_mono fun y _ => weightedDistanceIn_le_mul h x y

/-! ### The compact convolution -/

section Mollify
variable {q : ℝ} {N : InternalDist d → ℝ≥0∞} (hN : IsNormalizer q N) (ψ : ℝ) (ϱ : Mollifier d) (ε : Scale)
include hN

theorem measurable_normalizer_mollify : Measurable fun g : Distribution d => N (weightedDistanceIn ψ (mollify ϱ ε g)) :=
  (measurable_normalizer hN ψ).comp (g := fun φ : C(Space d, ℝ) => N (weightedDistanceIn ψ φ)) (f := mollifiedField ϱ ε) (measurable_mollifiedField ϱ ε)

/-- **`0 < m_ε`** for the compact convolution. -/
theorem mollify_median_pos (hd : 2 ≤ d) : 0 < medianNormalizer (normLGFLaw d) ψ N (mollify ϱ ε) := by
  have := (HigherDimLQGMetric.normLGFLaw_spec d hd).1
  exact ST.medianNormalizer_pos (P := normLGFLaw d) (φ := mollifiedField ϱ ε) (by omega) hN ψ (measurable_mollifiedField ϱ ε).aemeasurable

/-- `m_ε` is the median in `[0,∞]`. -/
theorem ofReal_mollify_median (hd : 2 ≤ d) : ENNReal.ofReal (medianNormalizer (normLGFLaw d) ψ N (mollify ϱ ε)) = lowerMed (normLGFLaw d) fun g => N (weightedDistanceIn ψ (mollify ϱ ε g)) := by
  have := (HigherDimLQGMetric.normLGFLaw_spec d hd).1
  exact ST.ofReal_medianNormalizer (P := normLGFLaw d) (φ := mollifiedField ϱ ε) (by omega) hN ψ

/-- **`m_ε = Med N(D_h^ε)` for every pinned field `h`, on every probability space.** -/
theorem mollify_median_eq (hd : 2 ≤ d) {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {h : Ω → Distribution d} (hh : IsNormalizedLGF h P) :
    medianNormalizer (normLGFLaw d) ψ N (mollify ϱ ε) = medianNormalizer P ψ N fun ω => mollify ϱ ε (h ω) :=
  congrArg ENNReal.toReal (ST.lowerMed_normLGFLaw hd hh (measurable_normalizer_mollify hN ψ ϱ ε))

end Mollify

/-! ### The heat kernel and the sharp cutoff -/

theorem aemeasurable_normalizer_heat {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {h : Ω → Distribution 2} {X : Scale → Ω → C(Space 2, ℝ)} (hh : IsNormalizedLGF h P) (hX : IsHeatConvolution P h X)
    {q : ℝ} {N : InternalDist 2 → ℝ≥0∞} (hN : IsNormalizer q N) (ψ : ℝ) (ε : Scale) : AEMeasurable (fun ω => N (weightedDistanceIn ψ (X ε ω))) P :=
  (measurable_normalizer hN ψ).comp_aemeasurable (heat_aemeasurable hh hX ε)

section Sharp
variable [NeZero d] {K : NoiseKernel d} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} (S : Setup K P) {q : ℝ} {N : InternalDist d → ℝ≥0∞} (hN : IsNormalizer q N) (ψ : ℝ) (ε : Scale)
include hN

theorem measurable_normalizer_sharp : Measurable fun ω => N (weightedDistanceIn ψ (S.hcut .sphere ε.1 ω)) :=
  (measurable_normalizer hN ψ).comp (g := fun φ : C(Space d, ℝ) => N (weightedDistanceIn ψ φ)) (S.measurable_hcut .sphere ε.1)

/-- **`0 < m_ε`** for the sharp cutoff. -/
theorem sharp_median_pos : 0 < medianNormalizer P ψ N fun ω => S.hcut .sphere ε.1 ω := by
  have := S.isProbabilityMeasure
  exact ST.medianNormalizer_pos (Nat.pos_of_ne_zero (NeZero.ne d)) hN ψ (S.measurable_hcut .sphere ε.1).aemeasurable

theorem ofReal_sharp_median : ENNReal.ofReal (medianNormalizer P ψ N fun ω => S.hcut .sphere ε.1 ω) = lowerMed P fun ω => N (weightedDistanceIn ψ (S.hcut .sphere ε.1 ω)) := by
  have := S.isProbabilityMeasure
  exact ST.ofReal_medianNormalizer (Nat.pos_of_ne_zero (NeZero.ne d)) hN ψ (S.hcut .sphere ε.1)

end Sharp

/-! ### `ε ↦ m_ε` is a Borel function -/

section Scale
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

theorem lowerMed_le_iff {Z : Ω → ℝ≥0∞} (hZ : Measurable Z) (m : ℝ≥0∞) : lowerMed P Z ≤ m ↔ 2⁻¹ ≤ P {ω | Z ω ≤ m} :=
  ⟨fun h => (half_le_measure_le_lowerMed hZ).trans (measure_mono fun _ hω => le_trans hω h), fun h => sInf_le h⟩

omit [IsProbabilityMeasure P] in
/-- A family of random fields which is jointly continuous almost surely has a jointly measurable version. -/
theorem exists_measurable_version {X : Scale → Ω → C(Space d, ℝ)} (hX : ∀ ε, AEMeasurable (X ε) P) (hc : ∀ᵐ ω ∂P, Continuous fun p : Scale × Space d => X p.1 ω p.2) :
    ∃ Y : Scale → Ω → C(Space d, ℝ), Measurable (Function.uncurry Y) ∧ ∀ᵐ ω ∂P, ∀ ε, X ε ω = Y ε ω := by
  classical
  let u : ℕ → Scale := denseSeq Scale
  obtain ⟨s, hs, hsm, H⟩ := (hc.and (ae_all_iff.2 fun n => (hX (u n)).ae_eq_mk)).exists_measurable_mem
  let Y : Scale → Ω → C(Space d, ℝ) := fun ε ω => if ω ∈ s then X ε ω else 0
  have hYc : ∀ ω, Continuous fun ε => Y ε ω := fun ω => by
    by_cases hω : ω ∈ s
    · simp only [Y, hω, ite_true]; exact ContinuousMap.continuous_of_continuous_uncurry _ (H ω hω).1
    · simp only [Y, hω, ite_false]; exact continuous_const
  have hYu : ∀ n, Measurable (Y (u n)) := fun n => by
    have h1 : Y (u n) = fun ω => if ω ∈ s then (hX (u n)).mk _ ω else 0 := funext fun ω => by
      by_cases hω : ω ∈ s
      · simp only [Y, hω, ite_true]; exact (H ω hω).2 n
      · simp only [Y, hω, ite_false]
    rw [h1]; exact Measurable.ite hsm (hX (u n)).measurable_mk measurable_const
  have hYm : ∀ ε, Measurable (Y ε) := fun ε => by
    obtain ⟨w, hw, hwε⟩ := mem_closure_iff_seq_limit.1 (denseRange_denseSeq Scale ε)
    refine measurable_of_tendsto_metrizable (f := fun n => Y (w n)) (fun n => ?_) (tendsto_pi_nhds.2 fun ω => ((hYc ω).tendsto ε).comp hwε)
    obtain ⟨k, hk⟩ := hw n
    rw [← hk]; exact hYu k
  exact ⟨Y, measurable_uncurry_of_continuous_of_measurable hYc hYm, mem_of_superset hs fun ω hω ε => (ite_eq_left hω).symm⟩

/-- **`ε ↦ Med N(D^{X ε})` is a Borel function on `(0,∞)`**, for every family of random fields which is almost surely continuous in `(ε, x)`. -/
theorem measurable_medianNormalizer {q : ℝ} {N : InternalDist d → ℝ≥0∞} (hN : IsNormalizer q N) (ψ : ℝ) {X : Scale → Ω → C(Space d, ℝ)} (hX : ∀ ε, AEMeasurable (X ε) P)
    (hc : ∀ᵐ ω ∂P, Continuous fun p : Scale × Space d => X p.1 ω p.2) : Measurable fun ε => medianNormalizer P ψ N fun ω => X ε ω := by
  obtain ⟨Y, hY, he⟩ := exists_measurable_version hX hc
  refine Measurable.ennreal_toReal ?_
  have h1 : ∀ ε, (lowerMed P fun ω => N (weightedDistanceIn ψ (X ε ω))) = lowerMed P fun ω => N (weightedDistanceIn ψ (Y ε ω)) := fun ε =>
    lowerMed_congr (he.mono fun ω hω => by simp only [hω ε])
  simp only [h1]
  refine measurable_of_Iic fun m => ?_
  have h2 : MeasurableSet {p : Scale × Ω | N (weightedDistanceIn ψ (Y p.1 p.2)) ≤ m} := ((measurable_normalizer hN ψ).comp hY) measurableSet_Iic
  have h3 := measurable_measure_prodMk_left (ν := P) h2
  convert h3 (measurableSet_Ici (a := (2⁻¹ : ℝ≥0∞))) using 1
  ext ε
  exact lowerMed_le_iff ((measurable_normalizer hN ψ).comp (hY.comp measurable_prodMk_left)) m

end Scale

theorem measurable_mollify_median (hd : 2 ≤ d) {q : ℝ} {N : InternalDist d → ℝ≥0∞} (hN : IsNormalizer q N) (ψ : ℝ) (ϱ : Mollifier d) : Measurable fun ε => medianNormalizer (normLGFLaw d) ψ N (mollify ϱ ε) := by
  have := (HigherDimLQGMetric.normLGFLaw_spec d hd).1
  exact measurable_medianNormalizer (P := normLGFLaw d) (X := fun ε => mollifiedField ϱ ε) hN ψ (fun ε => (measurable_mollifiedField ϱ ε).aemeasurable) (ae_of_all _ fun g => ST.continuous_mollify_joint ϱ g)

/-- `ε ↦ a_ε` is a Borel function. -/
theorem measurable_aEps (hd : 2 ≤ d) (ψ : ℝ) (ϱ : Mollifier d) {a : ℝ} (ha : 0 < a) (ha' : a < 1 / (100 * √d)) : Measurable (aEps ψ ϱ a) := measurable_mollify_median hd (q := 0) (.shell ha ha') ψ ϱ

theorem measurable_heat_median {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {h : Ω → Distribution 2} {X : Scale → Ω → C(Space 2, ℝ)} (hh : IsNormalizedLGF h P) (hX : IsHeatConvolution P h X)
    {q : ℝ} {N : InternalDist 2 → ℝ≥0∞} (hN : IsNormalizer q N) (ψ : ℝ) : Measurable fun ε => medianNormalizer P ψ N fun ω => X ε ω :=
  measurable_medianNormalizer hN ψ (heat_aemeasurable hh hX) hX.joint

theorem measurable_sharp_median [NeZero d] {K : NoiseKernel d} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} (S : Setup K P) (hS : HasJointSharpField S) {q : ℝ} {N : InternalDist d → ℝ≥0∞} (hN : IsNormalizer q N) (ψ : ℝ) :
    Measurable fun ε : Scale => medianNormalizer P ψ N fun ω => S.hcut .sphere ε.1 ω := by
  have := S.isProbabilityMeasure
  exact measurable_medianNormalizer (X := fun ε => S.hcut .sphere ε.1) hN ψ (fun ε => (S.measurable_hcut .sphere ε.1).aemeasurable) (ST.HasJointSharpField.hcut hS)

end AlmostSureLFPP.Nzr
