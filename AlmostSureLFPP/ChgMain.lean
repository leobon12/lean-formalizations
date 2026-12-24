import AlmostSureLFPP.ExpMain
import AlmostSureLFPP.StatementCutoffs
import SupercriticalLQGUniqueness.Frozen.IsLFPPExponent

/-!
# The charge of the statement is the charge of the libraries (step D6)

The theorems `lfppCharge_eq_setCharge`, `lfppCharge_plane`: from `Exp.exponent` with the shell `(a, 2a)` and `log(1/ε) = -log ε`, the upper limit in `lfppCharge` is the limit `ψq - 1`.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Filter Topology Set
open PositiveQMetric NonposCharge AllChargeCovariance
open HigherDimLQGMetric (normLGFLaw)
open scoped ENNReal

namespace AlmostSureLFPP.Chg

variable {d : ℕ}

instance : NeBot Assembly.smallScales := by
  refine Filter.comap_neBot fun t ht => ?_
  obtain ⟨r, hr, h⟩ := Metric.mem_nhds_iff.1 ht
  exact ⟨⟨r / 2, half_pos hr⟩, h (by simp [abs_of_pos hr, hr])⟩

/-- the first clause of the theorem of page 1 -/
theorem tendsto_quot {ψ q : ℝ} (hq : Exp.IsLibCharge d ψ q) (ϱ : Mollifier d) {a : ℝ} (ha : 0 < a) :
    Tendsto (fun ε : Scale => Real.log (aEps ψ ϱ a ε) / Real.log (1 / ε.1)) Assembly.smallScales (𝓝 (ψ * q - 1)) := by
  have hd : 2 ≤ d := by obtain ⟨-, ⟨h3, -⟩ | ⟨h2, -⟩⟩ := hq <;> omega
  have := (HigherDimLQGMetric.normLGFLaw_spec d hd).1
  have h1 := (Exp.exponent hq (HigherDimLQGMetric.normLGFLaw_spec d hd).2.1 ϱ ha (show a < 2 * a by linarith)).neg
  rw [neg_sub] at h1
  refine h1.congr fun ε => ?_
  rw [one_div, Real.log_inv, div_neg]
  rfl

theorem lfppCharge_of {ψ q : ℝ} (hq : Exp.IsLibCharge d ψ q) (ϱ : Mollifier d) {a : ℝ} (ha : 0 < a) : lfppCharge ψ ϱ a = q := by
  have hψ := hq.1
  rw [lfppCharge, (tendsto_quot hq ϱ ha).limsup_eq]
  field_simp
  ring

/-- **D6, `d ≥ 3`**: `lfppCharge_eq_setCharge`. -/
theorem lfppCharge_eq_setCharge (hd : 3 ≤ d) {ψ : ℝ} (hψ : 0 < ψ) (ϱ : Mollifier d) {a : ℝ} (ha : 0 < a) (ha' : a < 1 / (100 * √d)) (K : NoiseKernel d) :
    lfppCharge ψ ϱ a = setCharge K ψ :=
  lfppCharge_of ⟨hψ, .inl ⟨hd, K, rfl⟩⟩ ϱ ha

/-- **D6, `d = 2`**: `lfppCharge_plane`. -/
theorem lfppCharge_plane {ψ : ℝ} (hψ : ψ ∈ Ioi (0 : ℝ)) (ϱ : Mollifier 2) {a : ℝ} (ha : 0 < a) (ha' : a < 1 / (100 * √(2 : ℕ))) :
    SupercriticalLQGUniqueness.IsLFPPExponent ⟨ψ, hψ⟩ (lfppCharge ψ ϱ a) ∧ 0 < lfppCharge ψ ϱ a := by
  obtain ⟨q, hq, -⟩ := SupercriticalLQGUniqueness.existsUnique_isLFPPExponent ⟨ψ, hψ⟩
  rw [lfppCharge_of ⟨hψ, .inr ⟨rfl, hq⟩⟩ ϱ ha]
  exact ⟨hq, SupercriticalLQGUniqueness.B2.QPos.dg20ExponentPositive_proved _ _ hq⟩

end AlmostSureLFPP.Chg
