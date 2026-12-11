import PositiveQMetric.S11.CubeCoordinates
import PositiveQMetric.S11.Prop112Allowed
import PositiveQMetric.A112.S11.LFPPAlmostSure
import PositiveQMetric.A112.S11.LFPPArray
import PositiveQMetric.A112.S11.LFPPCoupling
import PositiveQMetric.A112.S11.LFPPFieldFacts
import PositiveQMetric.A112.S11.LFPPRealization

/-! PR-SV-11 round 8 (ruling Q27): the declarations of `PositiveQMetric.S11.CubeCoordinates` that depend on
`S11Prop112`, restated for the allowed-cutoff form `S11Prop112A` (suffix `A`). Generated
copy; proofs unchanged except for the renaming. -/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal NNReal

namespace PositiveQMetric.S11

open Assembly HigherDimLQGMetric

local instance instA112_CubeCoordinates_1 {X : Type*} [TopologicalSpace X] [LocallyCompactSpace X]
    [SecondCountableTopology X] : MeasurableSpace (Appendix.EpigraphFun X) := borel _

variable {p : Parameters}

namespace S11LFPPCouplingA

variable {ε : ℕ → Scale} {I2 : S11Prop112A p ε} {I8 : S11Prop82 p ε}
variable (C : S11LFPPCouplingA p ε I2 I8)

/-- Index of the retained cube coordinate `(c, x, y)` (the polycube `{c}`). -/
abbrev iIdx (c : RationalCube p.d) (x y : Fin p.d → ℚ) : S11ScalarIndex p.d I8.Core :=
  .inr (.inr (.inr (.inl ({c}, x, y))))

/-- (12.1): every retained rational cube coordinate is finite almost surely. -/
theorem ae_cubeFin (I3 : S11InternalPointMomentLFPP p) (hε : Tendsto ε atTop smallScales) :
    ∀ᵐ ω ∂C.P, ∀ (c : RationalCube p.d) (x y : Fin p.d → ℚ),
      HigherDimLFPP.ratPt x ∈ c.openSet → HigherDimLFPP.ratPt y ∈ c.openSet →
        C.scalLim (iIdx c x y) ω < ∞ := by
  have hall : ∀ t : RationalCube p.d × (Fin p.d → ℚ) × (Fin p.d → ℚ), ∀ᵐ ω ∂C.P,
      HigherDimLFPP.ratPt t.2.1 ∈ t.1.openSet → HigherDimLFPP.ratPt t.2.2 ∈ t.1.openSet →
        C.scalLim (iIdx t.1 t.2.1 t.2.2) ω < ∞ := by
    rintro ⟨c, x, y⟩
    by_cases hx : HigherDimLFPP.ratPt x ∈ c.openSet
    · by_cases hy : HigherDimLFPP.ratPt y ∈ c.openSet
      · obtain ⟨q, hq, K, hK, hev⟩ := cube_moment_rational I3 c x y hx hy
        have h := s11_retained_scalar_finite C.P (fun k => C.scal k (iIdx c x y)) (C.scalLim _)
          (fun k => C.measurable_scal k _) (C.measurable_scalLim _)
          (C.conv.mono fun _ h => h (.inr (.inl (iIdx c x y)))) hq hK (by
            filter_upwards [(C.tendsto_cutoff hε).eventually hev] with k hk
            rw [C.lintegral_scal k _ (ENNReal.continuous_rpow_const.measurable)]
            exact hk)
        exact h.mono fun _ h _ _ => h
      · exact Eventually.of_forall fun _ _ h => (hy h).elim
    · exact Eventually.of_forall fun _ h => (hx h).elim
  filter_upwards [ae_all_iff.mpr hall] with ω hω c x y hx hy
  exact hω (c, x, y) hx hy

/-- The good event of round 2 together with finiteness of every retained cube coordinate. -/
def CubeGood (k₀ : ℕ) (ω : C.Ω) : Prop :=
  C.Good k₀ ω ∧ ∀ (c : RationalCube p.d) (x y : Fin p.d → ℚ),
    HigherDimLFPP.ratPt x ∈ c.openSet → HigherDimLFPP.ratPt y ∈ c.openSet →
      C.scalLim (iIdx c x y) ω < ∞

theorem ae_cubeGood (hQ : 0 < Q p) (hε : Tendsto ε atTop smallScales)
    (I1 : S11NormalizerRatioLFPP p) (I2c : S11InverseCrossingLFPP p)
    (I3 : S11InternalPointMomentLFPP p) : ∃ k₀ : ℕ, ∀ᵐ ω ∂C.P, C.CubeGood k₀ ω := by
  obtain ⟨k₀, hk₀⟩ := C.ae_good hQ hε I1 I2c (pointMoment_of_internal I3)
  exact ⟨k₀, by filter_upwards [hk₀, C.ae_cubeFin I3 hε] with ω h1 h2; exact ⟨h1, h2⟩⟩

/-- SV-11.1/SV-11.2: the realization of the actual coupling keeps finite rational cube
coordinates, i.e. `FiniteRationalCubeCoordinateInput` holds for its prelimit metrics. -/
theorem cubeCoordinates (k₀ : ℕ) (ω : C.Ω) (hω : C.CubeGood k₀ ω) :
    FiniteRationalCubeCoordinateInput (C.realizationAt k₀ ω hω.1).Dext := by
  intro c x y hx hy
  refine ⟨C.scalLim (iIdx c x y) ω, hω.2 c x y hx hy, ?_⟩
  refine (hω.1.2.1 (.inr (.inl (iIdx c x y)))).congr fun k => ?_
  change C.scal k (iIdx c x y) ω = (contExtMetric (prelimitMetric p (ε (C.φ k)) (C.hk k ω))).internal
    c.openSet (⟨HigherDimLFPP.ratPt x, hx⟩, ⟨HigherDimLFPP.ratPt y, hy⟩)
  rw [C.scal_eq_of_graph hω.1.1 k, prelimit_internal_eq_internalVal]
  rfl

end S11LFPPCouplingA

end PositiveQMetric.S11

