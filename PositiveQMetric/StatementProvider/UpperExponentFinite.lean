import PositiveQMetric.Frozen.UpperExponent
import PositiveQMetric.S01.PointMedian

/-!
# Provider of `PositiveQMetric.STMTREC.upperExponent_finite` (seal, rulings Q16 and Q18)

Provider identity reserved by STMT-REC and kept by packet FREEZE-1 (ruling Q12): module
`PositiveQMetric.StatementProvider.UpperExponentFinite`, export `PositiveQMetric.StatementProvider.upperExponent_finite`.
The frozen anchor `PositiveQMetric/Frozen/UpperExponentFinite.lean` (display (2.9) and the sentence after it: the upper
exponent is one finite real number) is proved here by the argument of SV-01.18 (packet PR-SV-01,
`PositiveQMetric.S01.sv01_18_frozen_upperExponent_finite` in `S01/FrozenBridge.lean`), repeated in this module so that the
seal imports only `S01.PointMedian` and its committed dependencies, not the Theorem 1.2 assembly (seal audit AUD-SEAL-UEF).
The unique real value is `Assembly.Q p`. This module never imports the frozen theorem modules.
-/

set_option autoImplicit false
noncomputable section
open Filter

namespace PositiveQMetric.StatementProvider
open Assembly

/-- The literal body of the frozen `STMTREC.upperExponent p`. -/
abbrev upperExponentBody (p : Parameters) : EReal :=
  (p.ξ.1⁻¹ : ℝ) * (1 + limsup
    (fun ε : Scale => ((Real.log (a p ε) / Real.log (1 / ε.1) : ℝ) : EReal)) smallScales)

/-- The frozen upper exponent is the real number `Q p` (the log ratio is bounded above and below along the small scales:
`normalizerLogRatio_limsup_coe`). -/
theorem upperExponentBody_eq (p : Parameters) : upperExponentBody p = ((Q p : ℝ) : EReal) := by
  have h := normalizerLogRatio_limsup_coe ⟨p.d, p.dimension⟩ p.ξ.1 p.ρ
  have hfilt : smallScales = smallScale := S01.assembly_smallScales_eq
  unfold upperExponentBody
  rw [hfilt]
  change (p.ξ.1⁻¹ : ℝ) * (1 + limsup (fun ε => (normalizerLogRatio ⟨p.d, p.dimension⟩
    p.ξ.1 p.ρ ε : EReal)) smallScale) = _
  rw [h, S01.assembly_Q_eq]
  change _ = (((1 / p.ξ.1) * (1 + Filter.limsup (normalizerLogRatio ⟨p.d, p.dimension⟩
    p.ξ.1 p.ρ) smallScale) : ℝ) : EReal)
  rw [one_div, EReal.coe_mul, EReal.coe_add, EReal.coe_one]

/-- (2.9) is a finite real number, for every admissible parameter set (implicit, so that the frozen anchor's body is
exactly `by exact PositiveQMetric.StatementProvider.upperExponent_finite`, as the guard requires). -/
theorem upperExponent_finite {p : Parameters} :
    ∃! q : ℝ, PositiveQMetric.STMTREC.upperExponent p = (q : EReal) :=
  ⟨Q p, upperExponentBody_eq p, fun _ hq => EReal.coe_injective (hq.symm.trans (upperExponentBody_eq p))⟩

end PositiveQMetric.StatementProvider
