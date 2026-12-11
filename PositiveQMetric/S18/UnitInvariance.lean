import PositiveQMetric.Field.WholeSpace
import HigherDimLQGMetric.Field.SphereAvgBasic

/-!
# SV-18.20: the units are unchanged by every selected shift

Proposition 13.31, paper text lines 4402–4406 (PDF p. 83), blueprint SV-18.20:
"The micro units are unchanged by **all** selected shifts: the averaging sphere
of each label lies in its own support's inner hole and avoids all other
possible supports in the bin. The macro sphere avoids every possible support."

For a unit `s = c_r exp(ξ h_r(z))` (`HigherDimLQGMetric.sphereAvg`), wherever
the defining sphere-average limit of `h` exists (almost surely, Lemma 2.1 /
`ae_exists_tendsto_sphereAvgSeq`), a continuous shift `f` vanishing on the
averaging sphere `{z + r u : ‖u‖ = 1}` leaves `h_r(z)` and hence the unit
unchanged (`sphereAvg_addFun_eq_of_vanish`, `unit_addFun_eq_of_vanish`).
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Filter Topology HigherDimLQGMetric

namespace PositiveQMetric

/-- A shift vanishing on the averaging sphere does not change the sphere
average. -/
theorem sphereAvg_addFun_eq_of_vanish {d : ℕ} {h : DistRd d} {r : ℝ} {z : HigherDimLFPP.Rd d}
    {a : ℝ} (ha : Tendsto (sphereAvgSeq h r z) atTop (𝓝 a)) (f : C(HigherDimLFPP.Rd d, ℝ))
    (hf : ∀ u : HigherDimLFPP.Rd d, ‖u‖ = 1 → f (z + r • u) = 0) :
    sphereAvg (addFun h f) r z = sphereAvg h r z := by
  rw [sphereAvg_addFun_of_tendsto ha f]
  have : ∫ u, f (z + r • u) ∂(unitSphereProb d) = 0 := by
    apply integral_eq_zero_of_ae
    filter_upwards [ae_unitSphereProb_norm_eq_one d] with u hu
    exact hf u hu
  rw [this, add_zero]

/-- SV-18.20: the raw unit `c_r e^{ξ h_r(z)}` is unchanged by the shift. -/
theorem unit_addFun_eq_of_vanish {d : ℕ} {h : DistRd d} {r : ℝ} {z : HigherDimLFPP.Rd d}
    {a : ℝ} (ha : Tendsto (sphereAvgSeq h r z) atTop (𝓝 a)) (f : C(HigherDimLFPP.Rd d, ℝ))
    (hf : ∀ u : HigherDimLFPP.Rd d, ‖u‖ = 1 → f (z + r • u) = 0) (cr ξ : ℝ) :
    cr * Real.exp (ξ * sphereAvg (addFun h f) r z) = cr * Real.exp (ξ * sphereAvg h r z) := by
  rw [sphereAvg_addFun_eq_of_vanish ha f hf]

end PositiveQMetric

#print axioms PositiveQMetric.sphereAvg_addFun_eq_of_vanish
#print axioms PositiveQMetric.unit_addFun_eq_of_vanish
