import AlmostSureLFPP.NzrCharge
import AlmostSureLFPP.StatementCheckTopology

/-!
# Exact statements of the steps E2, E3 (exponent for every mollifier); step D6 (the charge) proved from them

**Derivation of D6**: `lfppCharge ψ ϱ a = (1/ψ)(1 + limsup log a_ε / log(1/ε))` and `log(1/ε) = -log ε`, so E3 with `(a, 2a)` gives `limsup = lim = ψq - 1` and `lfppCharge = q`. This is `chargeEq_of`, `chargePlane_of`, with the types `Nzr.ChargeEq d`, `Nzr.ChargePlane`
which the files `Nzr*` use. The positivity in the plane is `dg20ExponentPositive_proved` of the planar library, the existence of the exponent is `existsUnique_isLFPPExponent`.

`medCross` depends on the law of the pinned field only.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Filter Topology Set
open PositiveQMetric NonposCharge AllChargeCovariance
open HigherDimLQGMetric (normLGFLaw)
open scoped ENNReal

namespace AlmostSureLFPP.Skel

variable {d : ℕ}

/-- `Med D_h^ε(C_a, ∂C_b)`, the lower median of the crossing cost of the shell `{a ≤ |x| ≤ b}` for `h ∗ ϱ_ε`. For `b = 2a` it is `aEps ψ ϱ a ε` (by `rfl`). It is in `(0,∞)`, so `toReal` loses nothing. -/
def medCross (ψ : ℝ) (ϱ : Mollifier d) (a b : ℝ) (ε : Scale) : ℝ := (lowerMed (normLGFLaw d) fun h => crossT (lfppDist ψ (mollify ϱ ε h)) a b).toReal

theorem medCross_two (ψ : ℝ) (ϱ : Mollifier d) (a : ℝ) (ε : Scale) : medCross ψ ϱ a (2 * a) ε = aEps ψ ϱ a ε := rfl

/-- **E3 (exponent, `d ≥ 3`, every sign of the charge)**: `log Med D_h^ε(C_a,∂C_b) / log ε → 1 - ψq` through all real `ε ↓ 0`, `q = setCharge K ψ` the charge of the library, for every admissible `ϱ` and every shell. -/
def StE3 (d : ℕ) : Prop := 3 ≤ d → ∀ (K : NoiseKernel d) (ψ : ℝ) (ϱ : Mollifier d) (a b : ℝ), 0 < ψ → 0 < a → a < b →
  Tendsto (fun ε : Scale => Real.log (medCross ψ ϱ a b ε) / Real.log ε.1) Assembly.smallScales (𝓝 (1 - ψ * setCharge K ψ))

/-- **E2 (exponent, `d = 2`)**: the same, `q` the exponent of the planar library (left-right crossings of the unit square, heat kernel). -/
def StE2 : Prop := ∀ (ψ : ℝ) (hψ : ψ ∈ Ioi (0 : ℝ)) (q : ℝ), SupercriticalLQGUniqueness.IsLFPPExponent ⟨ψ, hψ⟩ q → ∀ (ϱ : Mollifier 2) (a b : ℝ), 0 < a → a < b →
  Tendsto (fun ε : Scale => Real.log (medCross ψ ϱ a b ε) / Real.log ε.1) Assembly.smallScales (𝓝 (1 - ψ * q))

/-! ### D6 -/

instance : NeBot Assembly.smallScales := by
  obtain ⟨ε, hε⟩ := ST.exists_seq
  exact (ST.tendsto_smallScales.2 hε).neBot

/-- the first clause of the theorem of page 1, from the exponent -/
theorem tendsto_quot {ψ q : ℝ} {ϱ : Mollifier d} {a : ℝ} (h : Tendsto (fun ε : Scale => Real.log (medCross ψ ϱ a (2 * a) ε) / Real.log ε.1) Assembly.smallScales (𝓝 (1 - ψ * q))) :
    Tendsto (fun ε : Scale => Real.log (aEps ψ ϱ a ε) / Real.log (1 / ε.1)) Assembly.smallScales (𝓝 (ψ * q - 1)) := by
  have h1 := h.neg
  rw [neg_sub] at h1
  refine h1.congr fun ε => ?_
  rw [medCross_two, one_div, Real.log_inv, div_neg]

theorem lfppCharge_of {ψ q : ℝ} (hψ : 0 < ψ) {ϱ : Mollifier d} {a : ℝ} (h : Tendsto (fun ε : Scale => Real.log (medCross ψ ϱ a (2 * a) ε) / Real.log ε.1) Assembly.smallScales (𝓝 (1 - ψ * q))) :
    lfppCharge ψ ϱ a = q := by
  rw [lfppCharge, (tendsto_quot h).limsup_eq]
  field_simp
  ring

/-- **D6, `d ≥ 3`**: `lfppCharge_eq_setCharge`. -/
theorem chargeEq_of (h : StE3 d) : Nzr.ChargeEq d := fun hd _ hψ ϱ _ ha _ K => lfppCharge_of hψ (h hd K _ ϱ _ _ hψ ha (by linarith))

/-- **D6, `d = 2`**: `lfppCharge_plane`. -/
theorem chargePlane_of (h : StE2) : Nzr.ChargePlane := fun {ψ} hψ ϱ a ha _ => by
  obtain ⟨q, hq, -⟩ := SupercriticalLQGUniqueness.existsUnique_isLFPPExponent ⟨ψ, hψ⟩
  rw [lfppCharge_of hψ (h ψ hψ q hq ϱ _ _ ha (by linarith))]
  exact ⟨hq, SupercriticalLQGUniqueness.B2.QPos.dg20ExponentPositive_proved _ _ hq⟩

/-- **The first clause of the theorem of page 1**, every `d ≥ 2`. -/
theorem tendsto_exponent (h3 : StE3 d) (h2 : StE2) (hd : 2 ≤ d) {ψ : ℝ} (hψ : 0 < ψ) (ϱ : Mollifier d) {a : ℝ} (ha : 0 < a) :
    Tendsto (fun ε : Scale => Real.log (aEps ψ ϱ a ε) / Real.log (1 / ε.1)) Assembly.smallScales (𝓝 (ψ * lfppCharge ψ ϱ a - 1)) := by
  obtain ⟨q, hq⟩ : ∃ q, Tendsto (fun ε : Scale => Real.log (medCross ψ ϱ a (2 * a) ε) / Real.log ε.1) Assembly.smallScales (𝓝 (1 - ψ * q)) := by
    rcases hd.eq_or_lt with rfl | hd3
    · obtain ⟨q, hq, -⟩ := SupercriticalLQGUniqueness.existsUnique_isLFPPExponent ⟨ψ, hψ⟩
      exact ⟨q, h2 ψ hψ q hq ϱ _ _ ha (by linarith)⟩
    · obtain ⟨K⟩ := Nzr.nonempty_noiseKernel (d := d) (by omega)
      exact ⟨_, h3 hd3 K ψ ϱ _ _ hψ ha (by linarith)⟩
  rw [lfppCharge_of hψ hq]
  exact tendsto_quot hq

end AlmostSureLFPP.Skel
