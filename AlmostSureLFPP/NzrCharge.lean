import AlmostSureLFPP.StatementCheckField
import AlmostSureLFPP.StatementCheckMetric
import AllChargeCovariance.GluScale

/-!
# Consequences of the two statements on the charge

`ChargeEq d`, `ChargePlane` are the statements `lfppCharge_eq_setCharge`, `lfppCharge_plane` as propositions. They are hypotheses here and are proved in `ChgMain.lean`. From them:

* `lfppCharge_eq`: the charge does not depend on the mollifier and the shell.
* `isLQGMetric_unique`: two metrics of the charge of page 1 differ by a deterministic factor.
* `normalizedBy_unique`: for each normalizer the normalized metric is unique.
-/

set_option autoImplicit false
open MeasureTheory Filter Topology Set
open PositiveQMetric NonposCharge AllChargeCovariance
open HigherDimLQGMetric (normLGFLaw IsNormalizedLGF)
open scoped ENNReal

namespace AlmostSureLFPP.Nzr

/-- The content of `lfppCharge_eq_setCharge` in dimension `d`. -/
def ChargeEq (d : ℕ) : Prop :=
  ∀ (_ : 3 ≤ d) {ψ : ℝ} (_ : 0 < ψ) (ϱ : Mollifier d) {a : ℝ} (_ : 0 < a) (_ : a < 1 / (100 * √d)) (K : NoiseKernel d), lfppCharge ψ ϱ a = setCharge K ψ

/-- The content of `lfppCharge_plane`. -/
def ChargePlane : Prop :=
  ∀ {ψ : ℝ} (hψ : ψ ∈ Ioi (0 : ℝ)) (ϱ : Mollifier 2) {a : ℝ} (_ : 0 < a) (_ : a < 1 / (100 * √(2 : ℕ))),
    SupercriticalLQGUniqueness.IsLFPPExponent ⟨ψ, hψ⟩ (lfppCharge ψ ϱ a) ∧ 0 < lfppCharge ψ ϱ a

variable {d : ℕ}

theorem nonempty_noiseKernel (hd : 1 ≤ d) : Nonempty (NoiseKernel d) := ⟨⟨_, (HigherDimLFPP.field_exists_impl d hd).1.choose_spec⟩⟩

/-- **`lfppCharge_eq`**: the charge depends on `d` and `ψ` only. -/
theorem lfppCharge_eq (h3 : ChargeEq d) (h2 : ChargePlane) (hd : 2 ≤ d) {ψ : ℝ} (hψ : 0 < ψ) (ϱ ϱ' : Mollifier d) {a a' : ℝ} (ha : 0 < a) (ha₁ : a < 1 / (100 * √d)) (ha' : 0 < a') (ha₁' : a' < 1 / (100 * √d)) :
    lfppCharge ψ ϱ a = lfppCharge ψ ϱ' a' := by
  rcases hd.eq_or_lt with rfl | hd3
  · exact (SupercriticalLQGUniqueness.existsUnique_isLFPPExponent ⟨ψ, hψ⟩).unique (h2 hψ ϱ ha ha₁).1 (h2 hψ ϱ' ha' ha₁').1
  · obtain ⟨K⟩ := nonempty_noiseKernel (d := d) (by omega)
    rw [h3 hd3 hψ ϱ ha ha₁ K, h3 hd3 hψ ϱ' ha' ha₁' K]

/-- **`isLQGMetric_unique`**: "the same limit up to a deterministic normalization". -/
theorem isLQGMetric_unique (h3 : ChargeEq d) (h2 : ChargePlane) (hd : 2 ≤ d) {ψ : ℝ} (hψ : 0 < ψ) (ϱ : Mollifier d) {a : ℝ} (ha : 0 < a) (ha' : a < 1 / (100 * √d))
    {D D' : Distribution d → LSCMetric (Space d)} (hD : IsLQGMetric ψ (lfppCharge ψ ϱ a) D) (hD' : IsLQGMetric ψ (lfppCharge ψ ϱ a) D') :
    ∃ c : ℝ, 0 < c ∧ ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (h : Ω → Distribution d), IsNormalizedLGF h P →
      ∀ᵐ ω ∂P, ∀ x y : Space d, D' (h ω) (x, y) = ENNReal.ofReal c * D (h ω) (x, y) := by
  rcases hd.eq_or_lt with rfl | hd3
  · exact ST.isLQGMetric_unique_two hψ (h2 hψ ϱ ha ha').1 hD hD'
  · obtain ⟨K⟩ := nonempty_noiseKernel (d := d) (by omega)
    rw [h3 hd3 hψ ϱ ha ha' K] at hD hD'
    exact ST.isLQGMetric_unique_higher hd3 K hψ hD hD'

/-! ### Homogeneity of the normalizers -/

/-- All normalizers are homogeneous. -/
theorem normalizer_smul {q : ℝ} {N : InternalDist d → ℝ≥0∞} (hN : IsNormalizer q N) {c : ℝ≥0∞} (h0 : c ≠ 0) (h1 : c ≠ ∞) (F : InternalDist d) :
    N (fun U x y => c * F U x y) = c * N F := by
  cases hN with
  | shell _ _ => exact setDist_mul c h0 h1 (fun p => F univ p.1 p.2) _ _
  | point _ => rfl
  | square => simp only [squareCrossing, ENNReal.mul_iInf_of_ne h0 h1]

/-- All normalizers are monotone. -/
theorem normalizer_mono {q : ℝ} {N : InternalDist d → ℝ≥0∞} (hN : IsNormalizer q N) {F G : InternalDist d} (h : ∀ U x y, F U x y ≤ G U x y) : N F ≤ N G := by
  cases hN with
  | shell _ _ => exact iInf₂_mono fun x _ => iInf₂_mono fun y _ => h _ _ _
  | point _ => exact h _ _ _
  | square => exact iInf₂_mono fun x _ => iInf₂_mono fun y _ => h _ _ _

/-- The internal distances of `cD`. -/
theorem intDist_of_eq {D D' : ExtMetric (Space d)} {c : ℝ} (hc : 0 < c) (h : ∀ x y, D' (x, y) = ENNReal.ofReal c * D (x, y)) :
    AllChargeCovariance.intDist D' = fun U x y => ENNReal.ofReal c * AllChargeCovariance.intDist D U x y := by
  have e : D' = D.scale c hc := ExtMetric.ext fun p => h p.1 p.2
  funext U x y
  rw [e]; exact AllChargeCovariance.Glu.intDist_scale D hc U x y

/-- The median of `N(D_h)` for proportional metrics. No measurability is needed. -/
theorem lowerMed_normalizer_of_eq {q : ℝ} {N : InternalDist d → ℝ≥0∞} (hN : IsNormalizer q N) {c : ℝ} (hc : 0 < c) {D D' : Distribution d → LSCMetric (Space d)}
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {g : Ω → Distribution d} (h : ∀ᵐ ω ∂P, ∀ x y : Space d, D' (g ω) (x, y) = ENNReal.ofReal c * D (g ω) (x, y)) :
    lowerMed P (fun ω => N (AllChargeCovariance.intDist (D' (g ω)).toExtMetric)) = ENNReal.ofReal c * lowerMed P fun ω => N (AllChargeCovariance.intDist (D (g ω)).toExtMetric) := by
  have h0 := (ENNReal.ofReal_pos.2 hc).ne'
  rw [← lowerMed_mul h0 ENNReal.ofReal_ne_top]
  refine lowerMed_congr (h.mono fun ω hω => ?_)
  change N _ = _
  rw [intDist_of_eq (D := (D (g ω)).toExtMetric) hc hω, normalizer_smul hN h0 ENNReal.ofReal_ne_top]

/-- The factor between two metrics with `Med N = 1` is `1`. -/
theorem factor_one {q : ℝ} {N : InternalDist d → ℝ≥0∞} (hN : IsNormalizer q N) {c : ℝ} (hc : 0 < c) {D D' : Distribution d → LSCMetric (Space d)}
    (hD : IsNormalizedBy N D) (hD' : IsNormalizedBy N D') (h : ∀ᵐ g ∂(normLGFLaw d), ∀ x y : Space d, D' g (x, y) = ENNReal.ofReal c * D g (x, y)) : c = 1 := by
  have e := lowerMed_normalizer_of_eq (P := normLGFLaw d) (g := fun g => g) hN hc h
  unfold IsNormalizedBy at hD hD'
  rw [hD, hD', mul_one, ← ENNReal.ofReal_one] at e
  exact ((ENNReal.ofReal_eq_ofReal_iff zero_le_one hc.le).1 e).symm

/-- **`normalizedBy_unique`**: the metric with `Med N(D_h) = 1` is unique up to a null set. -/
theorem normalizedBy_unique (h3 : ChargeEq d) (h2 : ChargePlane) (hd : 2 ≤ d) {ψ : ℝ} (hψ : 0 < ψ) (ϱ₀ : Mollifier d) {a₀ : ℝ} (ha₀ : 0 < a₀) (ha₀' : a₀ < 1 / (100 * √d)) {N : InternalDist d → ℝ≥0∞} (hN : IsNormalizer (lfppCharge ψ ϱ₀ a₀) N)
    {D D' : Distribution d → LSCMetric (Space d)} (hD : IsLQGMetric ψ (lfppCharge ψ ϱ₀ a₀) D) (hDN : IsNormalizedBy N D) (hD' : IsLQGMetric ψ (lfppCharge ψ ϱ₀ a₀) D') (hDN' : IsNormalizedBy N D')
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (h : Ω → Distribution d) (hh : IsNormalizedLGF h P) : ∀ᵐ ω ∂P, ∀ x y : Space d, D (h ω) (x, y) = D' (h ω) (x, y) := by
  obtain ⟨c, hc, H⟩ := isLQGMetric_unique h3 h2 hd hψ ϱ₀ ha₀ ha₀' hD hD'
  obtain ⟨h1, h2, -⟩ := HigherDimLQGMetric.normLGFLaw_spec d hd
  obtain rfl : c = 1 := factor_one hN hc hDN hDN' (H (normLGFLaw d) id h2)
  filter_upwards [H P h hh] with ω hω x y
  rw [hω, ENNReal.ofReal_one, one_mul]

end AlmostSureLFPP.Nzr
