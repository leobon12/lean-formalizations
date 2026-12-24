import AlmostSureLFPP.ShrSep
import AlmostSureLFPP.ShrProb
import AlmostSureLFPP.SkelChB

/-!
# Step D1: the shell cost of `D_h` is continuous in the radii

* `main_ch : StD1c d`: D1 in every dimension `d ≥ 2` when `q` is the charge (`IsCh`).
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Filter Topology Set
open PositiveQMetric NonposCharge
open HigherDimLQGMetric (IsNormalizedLGF)
open scoped ENNReal

namespace AlmostSureLFPP.Shr
open Skel
variable {d : ℕ}

/-- separability in the plane, every real `q` -/
theorem ae_sep_two {ψ q : ℝ} {D : Distribution 2 → LSCMetric (Space 2)} (hD : IsLQGMetric ψ q D) {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (h : Ω → Distribution 2) (hh : IsNormalizedLGF h P) :
    ∀ᵐ ω ∂P, Sep (D (h ω)).toExtMetric := by
  have hL := ST.ae_isLength hD P h hh
  have hE := Nzr.ae_continuous_val P h hD hh
  cases hD with
  | higher _ h3 => omega
  | @plane hψ D hD =>
    obtain ⟨ρ⟩ := StrongConfluence.Pin.nonempty_pin 2
    have hA := StrongConfluence.Plane.measurePreserving_toSpace
    have hX := StrongConfluence.Plane.isExponentialMetric_carry hA (Shl.exp_plane hD (StrongConfluence.Plane.pushPin StrongConfluence.Plane.measurePreserving_toSpace_symm ρ))
    rw [← Shl.ofPlane_eq_carry] at hX
    refine ae_sep_of_exp le_rfl hψ hX P h hh ?_ hL hE
    filter_upwards [StrongConfluence.Plane.ae_const hD P (ST.isGFFPlusCont_toPlane hh)] with ω hω c x y
    have h1 := hω c (planeIso.symm x) (planeIso.symm y)
    rw [← Slf.toPlane_addConst] at h1
    exact h1

/-- separability at the charge, every `d ≥ 2`, every sign -/
theorem ae_sep (hd : 2 ≤ d) {ψ q : ℝ} {D : Distribution d → LSCMetric (Space d)} (hc : IsCh d ψ q) (hD : IsLQGMetric ψ q D) {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (h : Ω → Distribution d) (hh : IsNormalizedLGF h P) :
    ∀ᵐ ω ∂P, Sep (D (h ω)).toExtMetric := by
  rcases hc with ⟨h3, hc⟩ | ⟨rfl, -⟩
  · have hL := ST.ae_isLength hD P h hh
    have hE := Nzr.ae_continuous_val P h hD hh
    obtain ⟨K⟩ := Nzr.nonempty_noiseKernel (d := d) (by omega)
    obtain ⟨ρ⟩ := StrongConfluence.Pin.nonempty_pin d
    cases hD with
    | plane _ _ => omega
    | higher hψ _ hD =>
      rw [← hc K] at hD
      exact ae_sep_of_exp hd hψ (StrongConfluence.Can.isExponentialMetric h3 K hψ hD ρ) P h hh (hD.strong.addConst P h (ST.isLGFPlusCont_of_normalized hh)) hL hE
  · exact ae_sep_two hD P h hh

/-- **D1 at the charge, `d ≥ 2`, every sign**. -/
theorem main_ch (d : ℕ) : StD1c d := fun hd _ _ _ hc hD _ _ P _ h hh _ _ ha hab => core hd hD P h hh (ae_sep hd hc hD P h hh) ha hab

end AlmostSureLFPP.Shr
