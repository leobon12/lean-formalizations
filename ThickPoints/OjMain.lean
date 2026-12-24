import ThickPoints.OjSlope
import ThickPoints.PjMain

/-!
# P14 and P18: the threshold is the slope of the annular heights

* `main_P14 : RT4.StP13 → RT4.StP14`, `d ≥ 3`: the package for the field (P13) and P10.
* `main_P18`: the planar endpoint, from S1 (the slope exists), S3 (`0 ≤ a`), `RT6.StL8bPlane` (`a ≤ 0`), S5 (dimension zero above the slope) and S6 (a component at every negative level).
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Filter Topology Set
open PositiveQMetric
open HigherDimLQGMetric (normLGFLaw)

namespace ThickPoints.Oj

variable {d : ℕ}

/-- **P14**: `α_c(d) = a` for `d ≥ 3`. -/
theorem main_P14 (h13 : RT4.StP13) : RT4.StP14 := fun a hd ha h0 =>
  ST.alphaC_eq_of_dichotomy (by omega) fun ρ => (h13 a hd ha h0 ρ).mono fun _ hg => (Pj.levels (by omega) hg).1

/-- The threshold from the two open half lines of levels: nothing is said about the level `a` itself. -/
theorem alphaC_eq_of_open (hd : 2 ≤ d) {a : ℝ} (h1 : ∀ α < a, ∀ ρ : SmoothDensity d, ∀ᵐ h ∂normLGFLaw d, HasNonsingletonComponent (thick ρ h α))
    (ρ₀ : SmoothDensity d) (h2 : ∀ α > a, ∀ᵐ h ∂normLGFLaw d, IsTotallyDisconnected (thick ρ₀ h α)) : alphaC d = a := by
  have := ST.isProbabilityMeasure_law hd
  have up : ∀ α ∈ {α : ℝ | ∀ ρ : SmoothDensity d, ∀ᵐ h ∂normLGFLaw d, HasNonsingletonComponent (thick ρ h α)}, α ≤ a := fun α hα => by
    by_contra hlt
    obtain ⟨g, hg1, hg2⟩ := ((hα ρ₀).and (h2 α (not_le.1 hlt))).exists
    exact ST.not_hasNonsingletonComponent_iff.2 hg2 hg1
  refine le_antisymm (csSup_le ⟨a - 1, h1 _ (by linarith)⟩ up) (le_of_forall_lt fun c hc => ?_)
  obtain ⟨b, hcb, hba⟩ := exists_between hc
  exact hcb.trans_le (le_csSup ⟨a, up⟩ (h1 b hba))

/-- In the plane every band kernel has the slope `0`. -/
theorem bandSlope_two (h1 : X.StS1) (h3 : X.StS3) (h8 : RT6.StL8bPlane) {K : Space 2 → ℝ} (hK : IsBandKernel K) : RT4.BandSlope 2 K 0 := by
  obtain ⟨a, ha, -⟩ := h1 (d := 2) le_rfl K hK
  have h : a = 0 := le_antisymm (h8 K a hK fun P W H hW hH => ha P W H hW hH) (h3 K a le_rfl hK ha)
  subst h
  assumption

/-- **P18**: the planar endpoint. -/
theorem main_P18 (h1 : X.StS1) (h3 : X.StS3) (h5 : X.StS5) (h6 : X.StS6) (h8 : RT6.StL8bPlane) : RT4.StP18 := by
  have h0 : RT4.BandSlope 2 (ballKernel 2) 0 := bandSlope_two h1 h3 h8 ST.isBandKernel_ballKernel
  have hdim := (h5 (ballKernel 2) 0 le_rfl ST.isBandKernel_ballKernel h0).2
  obtain ⟨ρ₀⟩ := ST.nonempty_smoothDensity (d := 2) (by norm_num)
  exact ⟨alphaC_eq_of_open le_rfl h6 ρ₀ fun α hα => (hdim ρ₀).mono fun g hg => isTotallyDisconnected_of_coveringDim_le_zero (hg α hα), h0, hdim⟩

end ThickPoints.Oj
