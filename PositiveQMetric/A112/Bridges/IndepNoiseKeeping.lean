import PositiveQMetric.Bridges.IndepNoiseKeeping
import PositiveQMetric.S11.Prop112Allowed
import PositiveQMetric.A112.S11.CubeCoordinates
import PositiveQMetric.A112.S11.FieldPairings
import PositiveQMetric.A112.S11.FieldPairingsAssembly
import PositiveQMetric.A112.S11.LFPPAlmostSure
import PositiveQMetric.A112.S11.LFPPArray
import PositiveQMetric.A112.S11.LFPPCoupling
import PositiveQMetric.A112.S11.LFPPFieldFacts
import PositiveQMetric.A112.S11.LFPPRealization
import PositiveQMetric.A112.S11.NoiseKeeping

/-! PR-SV-11 round 8 (ruling Q27): the declarations of `PositiveQMetric.Bridges.IndepNoiseKeeping` that depend on
`S11Prop112`, restated for the allowed-cutoff form `S11Prop112A` (suffix `A`). Generated
copy; proofs unchanged except for the renaming. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal

namespace PositiveQMetric.Bridges

open HigherDimLFPP

variable {p : Assembly.Parameters} {ε : ℕ → Scale} {I2 : S11.S11Prop112A p ε}
  {I8 : S11.S11Prop82 p ε} {N : S11.S11NoiseModel p}

/-- **A `FineBlockLimit` on the noise-keeping coupling.** Label `i` reads the retained fine
coordinates `sel i m`; model blocks of labels with disjoint footprints are independent at all
large cutoffs. -/
def fineBlockLimitOfNoiseCouplingA (C : S11.S11LFPPNoiseCouplingA p ε I2 I8 N) {ι : Type*}
    (foot : ι → Set (Rd p.d)) (sel : ι → ℕ → N.J)
    (hmodel : ∀ (M : ℕ) (κ : Fin M → ι),
      Pairwise (fun j k => Disjoint (foot (κ j)) (foot (κ k))) →
      ∀ᶠ n in atTop, iIndepFun (fun j ω (m : ℕ) => N.fine n (sel (κ j) m) ω) N.PW) :
    FineBlockLimit C.P foot where
  Yn := fun k i x m => C.finek k x (sel i m)
  Y := fun i x m => C.fineLim x (sel i m)
  measurable_Yn := fun i => Eventually.of_forall fun k =>
    measurable_pi_iff.mpr fun m => (measurable_pi_apply (sel i m)).comp (C.measurable_finek k)
  measurable_Y := fun i =>
    measurable_pi_iff.mpr fun m => (measurable_pi_apply (sel i m)).comp C.measurable_fineLim
  tendsto := fun i => by
    filter_upwards [C.ae_tendsto_noise_fine] with x hx
    have hc : Continuous fun f : N.J → ℝ≥0∞ => fun m : ℕ => f (sel i m) :=
      continuous_pi fun m => continuous_apply (sel i m)
    exact (hc.tendsto _).comp hx.2
  indep := fun M κ hdisj => by
    have hφ : Tendsto C.φ atTop atTop := C.mono.tendsto_atTop
    filter_upwards [hφ.eventually (hmodel M κ hdisj)] with k hk
    -- the law of the index-`k` fine coordinates is the model's at cutoff `φ k`
    have hlaw : C.P.map (C.finek k) = N.PW.map (fun ω j => N.fine (C.φ k) j ω) := by
      have h := C.map_law k (F := fun y => y.fine) (S11.measurable_S11NArray_fine _ _ _)
      exact h
    have hmf : Measurable (fun ω j => N.fine (C.φ k) j ω) :=
      measurable_pi_iff.mpr fun j => N.measurable_fine (C.φ k) j
    exact iIndepFun_of_map_eq (C.measurable_finek k) hmf hlaw
      (fun j (f : N.J → ℝ≥0∞) (m : ℕ) => f (sel (κ j) m))
      (fun j => measurable_pi_iff.mpr fun m => measurable_pi_apply (sel (κ j) m)) hk

end PositiveQMetric.Bridges

