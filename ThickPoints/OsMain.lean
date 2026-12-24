import ThickPoints.SkelX
import ThickPoints.SkelRT2
import ThickPoints.SkelRT3
import ThickPoints.OsField
import ThickPoints.OsCurve
import AlmostSureLFPP.ChgMain

/-!
# D18b: one curve for all `β ≥ 0`

`slopeBelow`: the charges reach the slope `a > 0` (S1 and the identification of the charges, `AlmostSureLFPP.Chg.lfppCharge_eq_setCharge`). `aeGood`: good bands for every kernel of Section 2, from E6b for the smooth kernel `κ₀` and the transfer of `OsField.lean`. `main_D18b_of`: the step, from S1, G12, P14, E6b, F9b.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Filter Topology Set
open PositiveQMetric NonposCharge
open scoped unitInterval

namespace ThickPoints.Os

variable {d : ℕ}

/-- For `d ≥ 3` the charge of the libraries is the charge `RT6.IsCharge` at `ξ`. -/
theorem isCharge_charge (hd : 3 ≤ d) (K : NoiseKernel d) {ξ : ℝ} (hξ : 0 < ξ) : RT6.IsCharge d ξ (charge K ξ) := by
  obtain ⟨ϱ⟩ := AlmostSureLFPP.ST.nonempty_mollifier (d := d) (by omega)
  have h : 0 < 1 / (100 * √(d : ℝ)) := by have : 0 < √(d : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast (by omega : 0 < d)); positivity
  exact ⟨ϱ, 1 / (100 * √d) / 2, half_pos h, half_lt_self h, (AlmostSureLFPP.Chg.lfppCharge_eq_setCharge hd hξ ϱ (half_pos h) (half_lt_self h) K).symm⟩

/-- `RT3.SlopeBelow` from the bounds for the charges. -/
theorem slopeBelow [NeZero d] (hd : 3 ≤ d) (K : NoiseKernel d) {a : ℝ} (ha : 0 < a) (h : ∀ {ξ q : ℝ}, 0 < ξ → RT6.IsCharge d ξ q → a - d / ξ ≤ -q ∧ -q ≤ a) : RT3.SlopeBelow K a := by
  intro η hη
  have hd0 : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  set ξ : ℝ := max (1 / η) (max (d / η) (d / a))
  have hξ : 0 < ξ := (by positivity : (0 : ℝ) < 1 / η).trans_le (le_max_left _ _)
  have h1 : (d : ℝ) / ξ ≤ η := by
    rw [div_le_iff₀ hξ, ← div_le_iff₀' hη]; exact (le_max_left _ _).trans (le_max_right _ _)
  have h2 : (d : ℝ) / ξ ≤ a := by
    rw [div_le_iff₀ hξ, ← div_le_iff₀' ha]; exact (le_max_right _ _).trans (le_max_right _ _)
  have h3 := (h hξ (isCharge_charge hd K hξ)).1
  exact ⟨ξ, le_max_left _ _, by linarith, by linarith⟩

/-- The slope `α_c(d)` for the ball kernel is positive, and the charges reach it. -/
theorem exists_slope (h1 : X.StS1) (h2 : RT2.StG12) (h3 : RT4.StP14) (hd : 3 ≤ d) :
    0 < alphaC d ∧ RT4.BandSlope d (ballKernel d) (alphaC d) ∧ ∀ {ξ q : ℝ}, 0 < ξ → RT6.IsCharge d ξ q → alphaC d - d / ξ ≤ -q ∧ -q ≤ alphaC d := by
  obtain ⟨a, ha, hq⟩ := h1 (by omega) (ballKernel d) ST.isBandKernel_ballKernel
  have h0 : 0 < a := h2 d (ballKernel d) a hd ST.isBandKernel_ballKernel ha
  rw [h3 a hd ha h0]
  exact ⟨h0, ha, hq⟩

/-- **Good bands with slope `α_c(d)` for every kernel of Section 2**, `d ≥ 3`. -/
theorem aeGood (h1 : X.StS1) (h2 : RT2.StG12) (h3 : RT4.StP14) (h6 : RT3.StE6b) (h9 : RT1.StF9b) (hd : 3 ≤ d) {K : Space d → ℝ} (hK : IsBandKernel K) : AEGood d K (alphaC d) := by
  obtain ⟨h0, -, hq⟩ := exists_slope h1 h2 h3 hd
  refine ae_goodBands_transfer h9 (by omega) isBandKernel_kappa0 hK fun P W H hW hH => ?_
  refine (h6 _ ConformalDimension.Field.isLFPPKernel_kappa0 (alphaC d) hd (slopeBelow hd _ h0 hq) P W H hW hH).mono fun ω hω => ?_
  exact ⟨hω.cont, hω.osc, hω.routes⟩

/-- **D18b**, with the inner points of the curve: they have slope at least `α_c(d)`. -/
theorem exists_curve_ae (h1 : X.StS1) (h2 : RT2.StG12) (h3 : RT4.StP14) (h6 : RT3.StE6b) (h9 : RT1.StF9b) (hd : 3 ≤ d) {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    (W : WhiteNoiseIndex d → Ω → ℝ) (H : ℕ → Space d → Ω → ℝ) (hW : IsWhiteNoise P W) (hH : IsBandSequence P W (ballKernel d) H) :
    ∀ᵐ ω ∂P, ∀ U : Set (Space d), IsOpen U → IsConnected U → ∀ x ∈ U, ∀ y ∈ U, ∃ γ ∈ pathsBetween {x} {y} U,
      (∀ t ∈ Ioo (0 : I) 1, (alphaC d : EReal) ≤ bandSlope (fun j z => H j z ω) (γ t)) ∧ ∀ β : ℝ, 0 ≤ β →
        min (alphaC d : EReal) (min (bandSlope (fun j z => H j z ω) x + β) (bandSlope (fun j z => H j z ω) y + β)) ≤ bandCurveSlope (fun j z => H j z ω + β * insertion j x y z) γ :=
  (aeGood h1 h2 h3 h6 h9 hd ST.isBandKernel_ballKernel P W H hW hH).mono fun _ hω _ hU hUc _ hx _ hy => exists_curve (by omega) hω hU hUc hx hy

theorem main_D18b_of (h1 : X.StS1) (h2 : RT2.StG12) (h3 : RT4.StP14) (h6 : RT3.StE6b) (h9 : RT1.StF9b) : RT5.StD18b := by
  intro d hd Ω _ P W H hW hH
  refine (exists_curve_ae h1 h2 h3 h6 h9 hd P W H hW hH).mono fun ω hω U hU hUc x hx y hy _ => ?_
  obtain ⟨γ, hγ, -, h⟩ := hω U hU hUc x hx y hy
  exact ⟨γ, hγ, h⟩

end ThickPoints.Os
