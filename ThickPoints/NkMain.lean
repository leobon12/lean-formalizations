import ThickPoints.VbPath
import ThickPoints.SkelX
import ThickPoints.NiMain
import ThickPoints.StatementCheckThreshold
import ThickPoints.StatementCheckBall
import AlmostSureLFPP.ChgMain
import AlmostSureLFPP.StatementCheckField

/-!
# Step S6: a continuum at every level below the slope, from the paths of finite length for the metric of `-h`

For `ξ > 0`, almost surely `slope ρ h z ≥ -q`, `q` the charge at `ξ`, at every point `z` of every path of finite length for the metric of `-h`: a point where the lower slope is smaller is at infinite distance from all others (`VbSing`).

* `Vb.ae_path` (`VbPath`): with no hypothesis, every `d ≥ 2`, `ξ > 0`: almost surely one nonconstant path lies in `thick ρ h (-q)`.
* `isCharge_of`: `q` is the charge in the sense of `RT6.IsCharge`.
* `main_P17 : X.StS1 → RT4.StP17`: every `d ≥ 2`, every level below the slope.
* `main_S6 : X.StS1 → X.StS6` (with S3, `Ni.main_S3`).
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Filter Topology Set
open PositiveQMetric
open AlmostSureLFPP.Exp (IsLibCharge)
open scoped unitInterval

namespace ThickPoints.Nk

variable {d : ℕ}

theorem thick_anti (ρ : SmoothDensity d) (h : Distribution d) {α β : ℝ} (hαβ : α ≤ β) : thick ρ h β ⊆ thick ρ h α := fun _ hx => (EReal.coe_le_coe_iff.2 hαβ).trans hx

/-- **The charge of the libraries is the charge `RT6.IsCharge`.** -/
theorem isCharge_of {ξ q : ℝ} (hq : IsLibCharge d ξ q) : RT6.IsCharge d ξ q := by
  have hd := Vb.two_le hq
  obtain ⟨ϱ⟩ := AlmostSureLFPP.ST.nonempty_mollifier (d := d) (by omega)
  have hs : 0 < √(d : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast (by omega : 0 < d))
  have ha : 0 < 1 / (200 * √(d : ℝ)) := by positivity
  exact ⟨ϱ, 1 / (200 * √d), ha, one_div_lt_one_div_of_lt (by positivity) (by linarith), (AlmostSureLFPP.Chg.lfppCharge_of hq ϱ ha).symm⟩

/-- `q ≤ d/ξ - a`, `a` the slope, `q` the charge at `ξ`. -/
theorem charge_le (h1 : X.StS1) (hd : 2 ≤ d) {K : Space d → ℝ} (hK : IsBandKernel K) {a : ℝ} (ha : RT4.BandSlope d K a) {ξ q : ℝ} (hq : IsLibCharge d ξ q) : q ≤ d / ξ - a := by
  obtain ⟨b, hb, hbq⟩ := h1 hd K hK
  obtain rfl : a = b := by
    obtain ⟨W, hW⟩ := HigherDimLFPP.exists_isWhiteNoise d
    obtain ⟨H, hH⟩ := ST.exists_isBandSequence hK hW
    have := hW.isProbabilityMeasure
    obtain ⟨ω, e1, e2⟩ := ((ha _ W H hW hH).and (hb _ W H hW hH)).exists
    exact tendsto_nhds_unique e1 e2
  linarith [(hbq hq.1 (isCharge_of hq)).1]

/-- **Below the slope, for every field**: `T_α` contains a nonconstant path, for every `d ≥ 2`, band kernel with slope `a`, `α < a` and density. -/
theorem ae_path_below (h1 : X.StS1) (hd : 2 ≤ d) {K : Space d → ℝ} (hK : IsBandKernel K) {a : ℝ} (ha : RT4.BandSlope d K a) {α : ℝ} (hα : α < a)
    {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {h : Ω → Distribution d} (hh : IsLogField h P) (ρ : SmoothDensity d) :
    ∀ᵐ ω ∂P, HasNonconstantPath (thick ρ (h ω) α) := by
  have h0 : 0 < a - α := sub_pos.2 hα
  have hd0 : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  have hξ : 0 < d / (a - α) := div_pos hd0 h0
  obtain ⟨q, hq'⟩ := Vb.exists_charge hd hξ
  have hq := charge_le h1 hd hK ha hq'
  rw [div_div_cancel₀ hd0.ne'] at hq
  filter_upwards [Vb.ae_path hq' hh ρ] with ω ⟨γ, hγ, hne⟩
  exact ⟨γ, fun t => thick_anti ρ _ (by linarith) (hγ t), hne⟩

/-- **P17 from S1**, for every `d ≥ 2`. -/
theorem main_P17 (h1 : X.StS1) : RT4.StP17 := by
  intro d a hd ha α hα ρ
  have : NeZero d := ⟨by omega⟩
  have := ST.isProbabilityMeasure_law hd
  filter_upwards [ae_path_below h1 hd ST.isBandKernel_ballKernel ha hα (ST.isLogField_id hd) ρ] with g hg using ST.component_of_path hg

/-- In the plane, `d = 2`, every negative level, every field: a nonconstant path. -/
theorem ae_path_plane (h1 : X.StS1) {α : ℝ} (hα : α < 0) {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {h : Ω → Distribution 2}
    (hh : IsLogField h P) (ρ : SmoothDensity 2) : ∀ᵐ ω ∂P, HasNonconstantPath (thick ρ (h ω) α) := by
  obtain ⟨a, ha, -⟩ := h1 le_rfl (ballKernel 2) ST.isBandKernel_ballKernel
  exact ae_path_below h1 le_rfl ST.isBandKernel_ballKernel ha (hα.trans_le (Ni.main_S3 _ a le_rfl ST.isBandKernel_ballKernel ha)) hh ρ

/-- **S6.** -/
theorem main_S6 (h1 : X.StS1) : X.StS6 := by
  intro α hα ρ
  have := ST.isProbabilityMeasure_law (d := 2) le_rfl
  filter_upwards [ae_path_plane h1 hα (ST.isLogField_id le_rfl) ρ] with g hg using ST.component_of_path hg

end ThickPoints.Nk
