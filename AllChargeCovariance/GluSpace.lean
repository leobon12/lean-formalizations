import AllChargeCovariance.GluWeyl
import AllChargeCovariance.PlaneCore
import AllChargeCovariance.AdmFinal
import NonposCharge.Proofs.S11BindBasic

/-!
# Theorem 1.1 from the local hypothesis

* `coordinateChange_of_localBound` (every dimension): `NiceRule`, `TransportAdmissible`, `WeylBound`, `Spans 𝒢` and `LocalBound D q 𝒢` give `CoordinateChange D q`.
* `localBound_of_localRule`: the two-sided local form `Plane.LocalRule` is stronger than `LocalBound`.
* `d ≥ 3`: `niceRule`, `weylBound`, `spans_normalized` for a strong metric, and `coordinate_change_of_localBound`: Theorem 1.1 from `LocalBound D (setCharge K ψ) normClass`,
  where the field `g` is a normalized log-correlated Gaussian field.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory TopologicalSpace Set
open PositiveQMetric
open scoped Distributions ENNReal

namespace AllChargeCovariance.Glu

attribute [local instance] cylinder

section Generic

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasureSpace E] [BorelSpace E]

/-- **Theorem 1.1 from the local hypothesis for all admissible fields**, every dimension. -/
theorem coordinateChange_of_localBound_adm [(volume : Measure E).IsAddHaarMeasure] (SB : ∀ U : Opens E, StandardBorelSpace 𝓓'(U, ℝ)) {D : 𝓓'((⊤ : Opens E), ℝ) → LSCMetric E}
    (hD : Plane.NiceRule D) {q : ℝ} (hA : Plane.TransportAdmissible E q) (HL : LocalBound D q admClass) : CoordinateChange D q :=
  CoordinateChange.of_core (fun P _ h hh => Plane.exists_domainMetric_of_nice SB hD P h hh) (fun φ _ _ P _ h hh => hA φ P h hh)
    (fun φ _ _ P _ h hh _ _ hU hV => eq4_of_localBound SB HL φ hh (hA φ P h hh) hU hV)

/-- **Theorem 1.1 from the local hypothesis for a class of Gaussian fields**, every dimension. -/
theorem coordinateChange_of_localBound [(volume : Measure E).IsAddHaarMeasure] (SB : ∀ U : Opens E, StandardBorelSpace 𝓓'(U, ℝ)) {D : 𝓓'((⊤ : Opens E), ℝ) → LSCMetric E}
    (hD : Plane.NiceRule D) {ψ : ℝ} (hψ : 0 < ψ) (hW : WeylBound ψ D) {q : ℝ} (hA : Plane.TransportAdmissible E q) {𝒢 : FieldClass E} (hG : Spans 𝒢)
    (HL : LocalBound D q 𝒢) : CoordinateChange D q :=
  coordinateChange_of_localBound_adm SB hD hA (localBound_adm hD hψ hW hG HL)

/-- The two-sided local form implies the one-sided one. -/
theorem localBound_of_localRule {D : 𝓓'((⊤ : Opens E), ℝ) → LSCMetric E} {q : ℝ} (hL : Plane.LocalRule D q) : LocalBound D q admClass := by
  intro U V φ x hx c hc
  obtain ⟨B, B', hxB, -, hBU, hB'V, hφB, H⟩ := hL φ x hx U hx
  refine ⟨B, hxB, hBU, fun {Ω} _ P _ g g' hg hg' he => ?_⟩
  filter_upwards [H P (fun ω => restr U (g ω)) g g' (ST.measurable_restr U hg.1) hg hg' (Filter.Eventually.of_forall fun ω => ST.restr_restr hBU le_top _)
    (he.mono fun ω h => by rw [← h, ST.restr_restr hB'V le_top])] with ω h y hy z hz
  refine (Plane.intDist_anti _ (show (B' : Set E) ⊆ V from hB'V) _ _).trans ((h y hy z hz).ge.trans ?_)
  calc _ = 1 * intDist (D (g ω)).toExtMetric B y z := (one_mul _).symm
    _ ≤ _ := mul_le_mul_left (by rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hc.le) _

end Generic

/-! ## `d ≥ 3` -/

variable {d : ℕ}

/-- The class of the normalized log-correlated Gaussian fields. -/
def normClass (d : ℕ) : FieldClass (Space d) := fun _ _ g P => HigherDimLQGMetric.IsNormalizedLGF g P

theorem spans_normalized (hd : 3 ≤ d) : Spans (normClass d) := by
  intro Ω _ P _ g hg
  obtain ⟨g₀, f, h1, h2, h3⟩ := ((ST.isAdmissible_iff_LGF g P).1 hg).exists_normalized hd
  exact ⟨g₀, f, h1, h2, h3⟩

theorem niceRule (hd : 3 ≤ d) {ψ q : ℝ} (hψ : 0 < ψ) {D : Distribution d → LSCMetric (Space d)} (hD : IsStrongMetric ψ q D) : Plane.NiceRule (E := Space d) D where
  meas := S17.measurable_lscMetric_eval.comp ((hD.strong.measurable.comp measurable_fst).prodMk measurable_snd)
  cont P _ g hg := (NonposCharge.Proofs.axioms_locallyRegular hd hψ hD.strong P g ((ST.isAdmissible_iff_LGF g P).1 hg)).mono fun _ h => h.continuous_val
  loc P _ g₁ g₂ h₁ h₂ W h := ST.ae_internal_eq hD.strong P g₁ g₂ ((ST.isAdmissible_iff_LGF g₁ P).1 h₁) ((ST.isAdmissible_iff_LGF g₂ P).1 h₂) W h

theorem weylBound {ψ q : ℝ} (hψ : 0 < ψ) {D : Distribution d → LSCMetric (Space d)} (hD : IsStrongMetric ψ q D) : WeylBound (E := Space d) ψ D := by
  intro Ω _ P _ g hg
  filter_upwards [hD.strong.weyl P g ((ST.isAdmissible_iff_LGF g P).1 hg)] with ω h f S m hm x y
  refine intDist_le_mul_of_len (Real.exp_pos _) (fun P a b hP hL hS => ?_) x y
  refine (h f (P a) (P b)).trans_le ((NonposCharge.weyl_le _ _ hP hL).trans ?_)
  exact NonposCharge.Proofs.Bind.arcIntegral_le hP hL fun t ht => Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (hm _ (hS ht)) hψ.le)

/-- **Theorem 1.1 for `d ≥ 3` from the local hypothesis** `HL`, which concerns only normalized Gaussian fields `g`, one inequality, and a factor `c > 1`. -/
theorem coordinate_change_of_localBound (hd : 3 ≤ d) (K : NoiseKernel d) {ψ : ℝ} (hψ : 0 < ψ) {D : Distribution d → LSCMetric (Space d)}
    (hD : IsStrongMetric ψ (setCharge K ψ) D) (HL : LocalBound (E := Space d) D (setCharge K ψ) (normClass d)) : CoordinateChange D (setCharge K ψ) :=
  coordinateChange_of_localBound (fun U => HigherDimLQGMetric.standardBorelSpace_distOn (U := U)) (niceRule hd hψ hD) hψ (weylBound hψ hD)
    (fun φ _ _ P _ h hh => Adm.admissible hd _ φ P h hh) (spans_normalized hd) HL

end AllChargeCovariance.Glu
