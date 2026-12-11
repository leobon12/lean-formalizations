import LBMHigherDim.GMC.Kernel
import GMCTilings.GMC.Tilt

/-!
# The Cameron–Martin shift of a covariance field, at the level of distributions (blueprint L1, Prop L1.13 (4))

For a field `h` with the covariance of the normalized LGF (GMCTilings' `IsCovField`) and a test function `m`, put
`u_m = ∫ K(·, y) m(y) dy` (`kernelPot m`, continuous) and `v = ⟨m, m⟩_K`. Then for every Borel `G ≥ 0` on distributions,
`E[G(h) e^{(h,m) − v/2}] = E[G(h + u_m)]` (`IsCovField.lintegral_tilt_dist`): the law of `h` under the tilted measure is the
law of `h + u_m`. This is GMCTilings' `IsCovField.lintegral_tilt` (stated for functions of the pairings) transported through
the factorization of a Borel function of a distribution through its pairings (Doob–Dynkin, Mathlib
`Measurable.exists_eq_measurable_comp`), with `covBil φ m = ∫ φ u_m` (GMC2's `covBil_eq_kernelBil'`).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal

namespace LBMHigherDim

open HigherDimLQGMetric
open HigherDimLFPP (Rd)

variable {d : ℕ}

open Classical in
/-- `u_m = ∫ K(·, y) m(y) dy` as a continuous function (`0` if `d < 2`, where it is not used). -/
noncomputable def kernelPotC (d : ℕ) (m : TestRd d) : C(Rd d, ℝ) :=
  if hd : 2 ≤ d then ⟨kernelPot m, continuous_kernelPot hd m⟩ else 0

theorem kernelPotC_apply (hd : 2 ≤ d) (m : TestRd d) (x : Rd d) : kernelPotC d m x = kernelPot m x := by
  simp [kernelPotC, hd]

/-- The pairings of `g + u_m`: `(g + u_m, φ) = (g, φ) + ⟨φ, m⟩_K`. -/
theorem addFun_kernelPotC_apply (hd : 2 ≤ d) (g : DistRd d) (m φ : TestRd d) :
    addFun g (kernelPotC d m) φ = g φ + GMCTilings.covBil φ m := by
  rw [addFun_apply, ← Copy.covBil_eq, covBil_eq_kernelBil' hd, kernelBil]
  congr 1
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  simp only [kernelPotC_apply hd]

/-- `g ↦ g + f` is measurable for a fixed continuous `f`. -/
theorem measurable_addFun_const (f : C(Rd d, ℝ)) : Measurable fun g : DistRd d => addFun g f := by
  refine measurable_distOn_iff.2 fun φ => ?_
  simp_rw [addFun_apply]
  exact (measurable_distOn_apply φ).add_const _

/-- A Borel function of a distribution is a Borel function of its pairings. -/
theorem exists_eq_comp_pairings {G : DistRd d → ℝ≥0∞} (hG : Measurable G) :
    ∃ Φ : (TestRd d → ℝ) → ℝ≥0∞, Measurable Φ ∧ ∀ g : DistRd d, G g = Φ fun φ => g φ := by
  obtain ⟨Φ, hΦ, e⟩ := Measurable.exists_eq_measurable_comp (f := fun (g : DistRd d) (φ : TestRd d) => g φ)
    (mY := MeasurableSpace.pi) (g := G) hG
  exact ⟨Φ, hΦ, fun g => congrFun e g⟩

/-- **Cameron–Martin for the field, on distributions**: `E[G(h) e^{(h,m) − v/2}] = E[G(h + u_m)]`. -/
theorem _root_.GMCTilings.IsCovField.lintegral_tilt_dist (hd : 2 ≤ d) {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {h : Ω → DistRd d} (hh : GMCTilings.IsCovField h P) (m : TestRd d) {G : DistRd d → ℝ≥0∞}
    (hG : Measurable G) :
    ∫⁻ ω, G (h ω) * ENNReal.ofReal (Real.exp (h ω m - GMCTilings.covBil m m / 2)) ∂P =
      ∫⁻ ω, G (addFun (h ω) (kernelPotC d m)) ∂P := by
  obtain ⟨Φ, hΦ, e⟩ := exists_eq_comp_pairings hG
  have h1 := hh.lintegral_tilt 1 m hΦ
  simp only [one_mul, one_pow] at h1
  simp_rw [e]
  rw [h1]
  refine lintegral_congr fun ω => ?_
  congr 1
  funext φ
  rw [addFun_kernelPotC_apply hd]

/-- The tilted law: `(P with density e^{(h,m) − v/2}) ∘ h⁻¹ = P ∘ (h + u_m)⁻¹`. -/
theorem _root_.GMCTilings.IsCovField.map_withDensity_tilt (hd : 2 ≤ d) {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {h : Ω → DistRd d} (hh : GMCTilings.IsCovField h P) (m : TestRd d) :
    (P.withDensity fun ω => ENNReal.ofReal (Real.exp (h ω m - GMCTilings.covBil m m / 2))).map h =
      P.map fun ω => addFun (h ω) (kernelPotC d m) := by
  have hmh := hh.measurable
  have hdens : Measurable fun ω => ENNReal.ofReal (Real.exp (h ω m - GMCTilings.covBil m m / 2)) :=
    (Real.measurable_exp.comp (((measurable_distOn_apply m).comp hmh).sub_const _)).ennreal_ofReal
  have hsh : Measurable fun ω => addFun (h ω) (kernelPotC d m) := (measurable_addFun_const _).comp hmh
  ext A hA
  rw [Measure.map_apply hmh hA, Measure.map_apply hsh hA, withDensity_apply _ (hmh hA)]
  have := hh.lintegral_tilt_dist hd m (G := A.indicator 1) (measurable_one.indicator hA)
  rw [← lintegral_indicator (hmh hA)]
  convert this using 1
  · refine lintegral_congr fun ω => ?_
    by_cases hω : h ω ∈ A <;> simp [indicator, hω, Set.mem_preimage]
  · rw [← lintegral_indicator_one (hsh hA)]
    rfl

end LBMHigherDim
