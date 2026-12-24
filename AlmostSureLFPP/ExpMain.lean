import AlmostSureLFPP.ExpHigh
import AlmostSureLFPP.ExqMain

/-!
# The exponent for every mollifier (steps E2, E3)

`exponent`: for every whole-space log-correlated field `h` on `ℝ^d`, `d ≥ 2`, with sphere average zero, on any probability space, every radial mollifier `ϱ ≥ 0` with integral one, and all `0 < a < b`,
`log Med(crossing from C_a to ∂C_b by the path metric of e^{ψ h∗ϱ_ε}) / log ε → 1 - ψ q` as `ε ↓ 0` through all reals.
Here `q` is the charge of the libraries (`IsLibCharge`): `setCharge K ψ` for `d ≥ 3` (every sign), the exponent `IsLFPPExponent` for `d = 2`.
The files `Exp*`, `Exq*` do not depend on the rest of this library.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Filter Topology Set
open PositiveQMetric NonposCharge
open HigherDimLQGMetric (normLGFLaw IsNormalizedLGF)
open AlmostSureLFPP.Exq (cross measurable_cross)
open scoped ENNReal

namespace AlmostSureLFPP.Exp

variable {d : ℕ}

/-- `q` is the charge of the libraries at `ψ > 0`: for `d ≥ 3` the set charge of a noise kernel, for `d = 2` the planar exponent. False for `d ≤ 1` or `ψ ≤ 0`. -/
def IsLibCharge (d : ℕ) (ψ q : ℝ) : Prop :=
  ∃ h : 0 < ψ, (3 ≤ d ∧ ∃ K : NoiseKernel d, q = AllChargeCovariance.setCharge K ψ) ∨ (d = 2 ∧ SupercriticalLQGUniqueness.IsLFPPExponent ⟨ψ, h⟩ q)

/-- The median depends on the law of the field only. -/
theorem lowerMed_cross_eq (hd : 2 ≤ d) {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {h : Ω → Distribution d} (hh : IsNormalizedLGF h P) (ψ : ℝ) (ϱ : Mollifier d) (a b : ℝ) (ε : Scale) :
    lowerMed P (fun ω => cross ψ ϱ a b ε (h ω)) = lowerMed (normLGFLaw d) (cross ψ ϱ a b ε) :=
  lowerMed_comp (f' := id) hh.1.measurable measurable_id (by rw [Measure.map_id]; exact (HigherDimLQGMetric.normLGFLaw_spec d hd).2.2 _ inferInstance hh.map_id) (measurable_cross ψ ϱ a b ε)

/-- **The exponent for every mollifier.** -/
theorem exponent {ψ q : ℝ} (hq : IsLibCharge d ψ q) {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {h : Ω → Distribution d} (hh : IsNormalizedLGF h P)
    (ϱ : Mollifier d) {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    Tendsto (fun ε : Scale => Real.log (lowerMed P fun ω => crossT (fun p => weightedDistanceIn ψ (mollify ϱ ε (h ω)) univ p.1 p.2) a b).toReal / Real.log ε.1) Assembly.smallScales (𝓝 (1 - ψ * q)) := by
  obtain ⟨hψ, H⟩ := hq
  have hd : 2 ≤ d := by rcases H with ⟨h3, -⟩ | ⟨h2, -⟩ <;> omega
  have e := fun ε => lowerMed_cross_eq hd hh ψ ϱ a b ε
  simp only [cross] at e
  simp only [e]
  rcases H with ⟨h3, K, rfl⟩ | ⟨rfl, hq⟩
  · exact high_exponent h3 K hψ ϱ ha hab
  · exact Exq.plane_exponent hψ hq ϱ ha hab

/-- The same limit through real `ε ↓ 0`: `F ε` is any function which is the median for `ε > 0`. -/
theorem exponent_real {ψ q : ℝ} (hq : IsLibCharge d ψ q) {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {h : Ω → Distribution d} (hh : IsNormalizedLGF h P)
    (ϱ : Mollifier d) {a b : ℝ} (ha : 0 < a) (hab : a < b) {F : ℝ → ℝ}
    (hF : ∀ (ε : ℝ) (hε : 0 < ε), F ε = (lowerMed P fun ω => crossT (fun p => weightedDistanceIn ψ (mollify ϱ ⟨ε, hε⟩ (h ω)) univ p.1 p.2) a b).toReal) :
    Tendsto (fun ε : ℝ => Real.log (F ε) / Real.log ε) (𝓝[>] 0) (𝓝 (1 - ψ * q)) := by
  have h1 := exponent hq hh ϱ ha hab
  have h2 : Tendsto ((fun ε : ℝ => Real.log (F ε) / Real.log ε) ∘ (Subtype.val : Scale → ℝ)) (comap Subtype.val (𝓝 0)) (𝓝 (1 - ψ * q)) :=
    h1.congr fun ε => by simp only [Function.comp, hF ε.1 ε.2]
  rw [← tendsto_map'_iff, Filter.map_comap] at h2
  have e : range (Subtype.val : Scale → ℝ) = Ioi 0 := by ext x; exact ⟨fun ⟨y, hy⟩ => hy ▸ y.2, fun hx => ⟨⟨x, hx⟩, rfl⟩⟩
  exact e ▸ h2

end AlmostSureLFPP.Exp
