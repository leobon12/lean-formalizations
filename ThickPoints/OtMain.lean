import ThickPoints.OtCross
import ThickPoints.OtCore
import ThickPoints.SkelX
import ThickPoints.SkelRT2
import ThickPoints.OsAnnulus
import ThickPoints.OoFixed

/-!
# D18 and D18c: Corollary 9.1

The number `a` of S1 is positive (G12) and equal to `α_c(d)` (P14). S2 gives the annular heights at the dyadic scales around the rational centres, `annular_of_dyadic` at all rational scales, D18a the upper bound, D18b the curve, D11a the slope zero of a fixed point.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Filter Topology Set
open PositiveQMetric
open scoped unitInterval

namespace ThickPoints.Ot

variable {d : ℕ}

/-- The upper bound for almost every outcome, from the slope of the bands and S2. -/
theorem ae_upper (hS2 : X.StS2) (hd : 2 ≤ d) {a : ℝ} (ha : RT4.BandSlope d (ballKernel d) a) {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {W : WhiteNoiseIndex d → Ω → ℝ} {H : ℕ → Space d → Ω → ℝ}
    (hW : IsWhiteNoise P W) (hH : IsBandSequence P W (ballKernel d) H) : ∀ᵐ ω ∂P, Upper (fun n z => H n z ω) a := by
  have : NeZero d := ⟨by omega⟩
  filter_upwards [hS2 (ballKernel d) a hd ST.isBandKernel_ballKernel ha P W H hW hH] with ω hω
  refine Os.main_D18a (by omega) (fun n z => H n z ω) a (fun n => (hH n).continuous ω) fun c s hs η hη => ?_
  refine annular_of_dyadic (by omega) (H := fun n z => H n z ω) (fun n => (hH n).continuous ω) (fun m q hq => ?_) _ (fun i => ⟨c i, rfl⟩) (Rat.cast_pos.2 hs)
  filter_upwards [(hω m q hq).eventually_lt_const (show a < a + η by linarith), Lh.tendsto_bandTime.eventually_gt_atTop 0] with n h1 h2
  exact ((div_lt_iff₀ h2).1 h1).le

/-- The threshold is a positive slope of the bands, `d ≥ 3`. -/
theorem alphaC_slope (hS1 : X.StS1) (hG12 : RT2.StG12) (hP14 : RT4.StP14) (hd : 3 ≤ d) : 0 < alphaC d ∧ RT4.BandSlope d (ballKernel d) (alphaC d) := by
  have : NeZero d := ⟨by omega⟩
  obtain ⟨a, ha, -⟩ := hS1 (by omega : 2 ≤ d) (ballKernel d) ST.isBandKernel_ballKernel
  have h0 : 0 < a := hG12 d (ballKernel d) a hd ST.isBandKernel_ballKernel ha
  rw [hP14 a hd ha h0]
  exact ⟨h0, ha⟩

/-- **D18, (9.1)**, and its attainment by one curve. -/
theorem main_D18 (hS1 : X.StS1) (hG12 : RT2.StG12) (hP14 : RT4.StP14) (hS2 : X.StS2) (hD18b : RT5.StD18b) : RT5.StD18 := by
  intro d hd Ω _ P W H hW hH
  obtain ⟨-, hsl⟩ := alphaC_slope hS1 hG12 hP14 hd
  filter_upwards [ae_upper hS2 (by omega) hsl hW hH, hD18b hd P W H hW hH] with ω hup hcurve U hU hUc x hx y hy hxy
  obtain ⟨γ, hγ, hlow⟩ := hcurve U hU hUc x hx y hy hxy
  have hc : ∀ n, Continuous fun z => H n z ω := fun n => (hH n).continuous ω
  exact ⟨fun β hβ => (liminf_eq hc hup hxy hU hUc hx hy hγ hβ (hlow β hβ)).1, γ, hγ, fun β hβ => (liminf_eq hc hup hxy hU hUc hx hy hγ hβ (hlow β hβ)).2⟩

/-- **D18c, (9.2)**: a fixed pair, all real `β`. -/
theorem main_D18c (hS1 : X.StS1) (hG12 : RT2.StG12) (hP14 : RT4.StP14) (hS2 : X.StS2) (hD18b : RT5.StD18b) : RT5.StD18c := by
  intro d hd Ω _ P W H hW hH x y hxy
  obtain ⟨h0, hsl⟩ := alphaC_slope hS1 hG12 hP14 hd
  filter_upwards [ae_upper hS2 (by omega) hsl hW hH, hD18b hd P W H hW hH, Oo.main_D11a (by omega) P W H hW hH x, Oo.main_D11a (by omega) P W H hW hH y]
    with ω hup hcurve h0x h0y β U hU hUc hx hy
  obtain ⟨γ, hγ, hlow⟩ := hcurve U hU hUc x hx y hy hxy
  exact tendsto_fixed h0 (fun n => (hH n).continuous ω) hup hxy h0x h0y hU hUc hx hy hγ hlow β

end ThickPoints.Ot
