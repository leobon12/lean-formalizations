import AlmostSureLFPP.PrtMain
import AlmostSureLFPP.ShlMain
import AlmostSureLFPP.SkelChC

/-!
# Step C10a at the charge

`main_ch : Skel.StC10ac d`: C10a when `q` is the charge (`IsCh d ψ q`), from `StMANYc` (good package tests at many levels).
This is a file of its own, because `ShlMain` has large imports.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology PositiveQMetric NonposCharge AlmostSureLFPP.Skel
open scoped ENNReal NNReal

namespace AlmostSureLFPP.Prt
variable {d : ℕ}

theorem manyPkg_of_ch [NeZero d] (h : StMANYc d) : ManyPkg d (IsCh d) := by
  intro hd k δ cs A hδ hcs
  obtain ⟨p₀, hp₀, h⟩ := h hd k δ cs A hδ hcs
  refine ⟨p₀, hp₀, fun ψ hψ => ?_⟩
  obtain ⟨B, b, -, -, h⟩ := h ψ hψ
  exact ⟨b, fun Λ hΛ => h (.pkg Λ) hΛ⟩

/-- **C10a at the charge**, from the package tests at many levels; B11 is `Shl.main_ch`. -/
theorem main_ch_of_pkg [NeZero d] (hM : ManyPkg d (IsCh d)) : Skel.StC10ac d := by
  intro hd k
  obtain ⟨p₀, hp₀, h⟩ := core hM hd k
  exact ⟨p₀, hp₀, fun ψ q D hψ hc hD Λ hΛ Ω _ P _ W hW o a ρ v hS H => h ψ q D hψ hc hD Λ hΛ P W hW (Shl.main_ch d hd ψ q D hc hD P W.h W.isNormalizedLGF) o a ρ v hS H⟩

/-- **C10a at the charge** -/
theorem main_ch (d : ℕ) [NeZero d] (hMany : Skel.StMANYc d) : Skel.StC10ac d := main_ch_of_pkg (manyPkg_of_ch hMany)

end AlmostSureLFPP.Prt
