import PositiveQMetric.Assembly.Interfaces
import PositiveQMetric.S19.Inputs

/-!
# I12: the outstanding metric construction inputs

These are conditional section-result obligations. The raw profile family is
explicit, so the profile in SV-13.3 and the comparison in SV-19.4 are the same
function. No profile or rescaling character is defined by an arbitrary choice.
The scalar identification in SV-19.5 is already proved in `S19.ProfileCharacter`.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory
open scoped ENNReal

namespace PositiveQMetric.Interfaces

open Assembly

/-- **SV-13.3**, "moment units and the raw ratio bound (13.2)":
"For every `η>0` there is `C_η≥1`, depending only on `η,ξ,Q` and the
uniform construction constants, such that
`C_η⁻¹(r/R)^(ξQ+η) ≤ c_r/c_R ≤ C_η(r/R)^(ξQ-η)` for `0<r≤R`."

Only the displayed raw ratio bound is needed here. `raw D` is the profile
of the same canonical assignment used by `I12RescalingCharacterInput`.
Producer: PR-SV-13, SV-13.3, using the real-cutoff estimates of I06 and
the enhanced normalizer coordinates of §12. This is the existing exact
`S19RawScaleComparisonInput`, not an assumed exact power law. -/
def I12RawScaleComparisonInput (p : Parameters)
    (raw : Rule p → ℝ → ℝ) : Prop :=
  UniformEstimates p → ∀ D : Rule p, Canonical p D → PreStrong p D →
    S19RawScaleComparisonInput (raw D) p.ξ.1 (Q p)

/-- **SV-19.4**, "Rescaled assignment and its deterministic character":
"For each `r>0`, define the actual transformed assignment
`E^[r]_g(x,y)=E_[g(·/r)](rx,ry)`.
It belongs to the canonical weak class, and there is a deterministic
`k(r)>0` with `E^[r]=k(r)E` a.s. on all pairs for the source field input
class. For fixed `r,s>0`, `k(rs)=k(r)k(s)` and `k(1)=1`."
Also: "There are deterministic `0<m≤M<∞`, independent of `r`, with
`m c_r/c_1 ≤ k(r) ≤ M c_r/c_1`."

The input retains precisely positivity, multiplicativity, the displayed
comparison, and the actual transformed-assignment equality. The redundant
`k(1)=1` and coarse-subtracted-field identity are not consumed. The source
field input class is `IsLGFPlusCont`, including dependent continuous
perturbations. The producer owes this extension by simultaneous Weyl scaling;
base-field equality alone does not discharge the input.

Producer: PR-SV-19, SV-19.4, with PR-SV-15's SV-15.7–15.9 / Proposition
13.11 enhanced rescaling closure, exact LFPP coordinate change, and I11.
`Canonical` here is the assembly's fixed-normalization LFPP projection;
the producer must supply its adapter to the paper's canonical weak class.
No assertion that an unnormalized transformed rule is itself `Canonical`
is built into this input. -/
def I12RescalingCharacterInput (p : Parameters)
    (raw : Rule p → ℝ → ℝ) : Prop :=
  UniformEstimates p → CanonicalRigidityStatement p →
    ∀ D : Rule p, Canonical p D → PreStrong p D →
      ∃ k : ℝ → ℝ,
        (∀ r, 0 < r → 0 < k r) ∧
        (∀ r s, 0 < r → 0 < s → k (r * s) = k r * k s) ∧
        (∃ m M : ℝ, 0 < m ∧ 0 < M ∧
          ∀ r, 0 < r →
            m * (raw D r / raw D 1) ≤ k r ∧
              k r ≤ M * (raw D r / raw D 1)) ∧
        ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
          (g : Ω → Distribution p.d), HigherDimLQGMetric.IsLGFPlusCont g P →
            ∀ r : Scale, ∀ᵐ ω ∂P, ∀ x y,
              D (HigherDimLQGMetric.affineComp r.1⁻¹ 0 (g ω))
                  (r.1 • x, r.1 • y) =
                ENNReal.ofReal (k r.1) * D (g ω) (x, y)

/-- **SV-19.5**, the explicitly listed predecessor "translation covariance"
in "SV-19.4, (13.2), translation covariance and constant Weyl scaling."

For each fixed translation, the canonical weak assignment's coordinate
translation identity holds a.s. on all pairs for the source field input
class. This is only the `r=1` identity, with no dilation or unknown scalar.
Constant Weyl scaling is proved from `PreStrong` in the I12 provider.

Producer: PR-SV-19, SV-19.5's translation predecessor, using the canonical
construction / Proposition 13.11 and its simultaneous Weyl extension.
Neither `PreStrong` nor the assembly's raw `Canonical` predicate contains
translation covariance, so it must remain an explicit producer obligation. -/
def I12TranslationInput (p : Parameters) : Prop :=
  ∀ D : Rule p, Canonical p D → PreStrong p D →
    ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (g : Ω → Distribution p.d), HigherDimLQGMetric.IsLGFPlusCont g P →
        ∀ z : Space p.d, ∀ᵐ ω ∂P, ∀ x y,
          D (g ω) (x + z, y + z) =
            D (HigherDimLQGMetric.affineComp 1 z (g ω)) (x, y)

end PositiveQMetric.Interfaces
