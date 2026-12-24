import ThickPoints.NkMain
import ThickPoints.NhMain
import ThickPoints.OfMain
import ThickPoints.NcFinal
import ThickPoints.NfMain

/-!
# Negative levels in the plane

* `main_S1`, `main_S6_full`: S1 and S6 with no hypothesis (F8as, F9b, L8a, S3 put in).
* `main_planar_negative_levels`: the statement `planar_negative_levels` of `Proofs.lean`: almost surely, for all `α < 0` at once, the thick set has a nonsingleton component. From S6 at the levels `-1/(k+1)`, since the thick sets increase as the level decreases.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Filter Topology Set
open PositiveQMetric

namespace ThickPoints.Nk

/-- S1, with no hypothesis. -/
theorem main_S1 : X.StS1 := Nh.main_S1 (Of.main_L8a Nf.main_F9b) Nc.main_F8as

/-- **S6**, with no hypothesis. -/
theorem main_S6_full : X.StS6 := main_S6 main_S1

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- In the plane, almost surely, for every `α < 0` the thick set of level `α` has a nonsingleton connected component. -/
theorem main_planar_negative_levels [IsProbabilityMeasure P] (h : Ω → Distribution 2) (hh : IsLogField h P) (ρ : SmoothDensity 2) : ∀ᵐ ω ∂P,
    ∀ α < 0, HasNonsingletonComponent (thick ρ (h ω) α) := by
  refine ST.ae_field le_rfl (Φ := fun g => ∀ α < 0, HasNonsingletonComponent (thick ρ g α)) (fun g c H α hα => ?_) ?_ hh
  · have := H α hα
    rwa [ST.thick_addConst] at this
  · filter_upwards [ae_all_iff.2 fun k : ℕ => main_S6_full (-(1 / ((k : ℝ) + 1))) (neg_lt_zero.2 (by positivity)) ρ] with g hg α hα
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt (neg_pos.2 hα)
    exact ST.component_mono (hg k) (ST.thick_antitone ρ g (by linarith))

end ThickPoints.Nk
