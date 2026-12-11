import LBMHigherDim.Field.JointCont

/-!
# Named inputs of block FIELD that remain (packet LBM-FIELD; LEAN-COMMON "named input" rule)

* `SphereAvgHolderInput d` (`Field/JointCont.lean`): the Hölder part of Lemma L1.3b.
* **`RadialFubiniInput d`** (blueprint L4, Lemma L4.8a(b), request L5B-R1): for a whole-space LGF `h` (any additive constant),
  a.s., for EVERY radial test function `ψ`, `(h, ψ) = ∫ ψ(x) h_{|x|}(0) dx`. Reason it is left: the blueprint's proof is an
  `L²` computation (Steps 1–3: the log-kernel bound (L4.lk), Fubini against `w_ψ(r) dr`, the polar formula (L4.pol), and a
  countable dense family of radial test functions); none of these integrals is in the libraries, and the blueprint records the
  lemma as "Lean: not formalized" (it only justifies the meaning of a definition in Lemma L5B.17(c); Lemma L5B.20 uses
  Lemma L4.4a, proved here as `IsWholeSpaceLGF.ae_tendstoUniformlyOn_sphereAvgSeq`). Statement (a) of L4.8a (one radial `ψ`)
  is the special case.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory

namespace LBMHigherDim

open HigherDimLQGMetric
open HigherDimLFPP (Rd)

universe u

/-- **Named input, Lemma L4.8a(b)** (radial Fubini identity): a.s., for every radial test function `ψ`,
`(h, ψ) = ∫ ψ(x) h_{|x|}(0) dx`. -/
def RadialFubiniInput (d : ℕ) : Prop :=
  ∀ {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {h : Ω → DistRd d},
    IsWholeSpaceLGF h P → ∀ᵐ ω ∂P, ∀ ψ : TestRd d, (∀ x y : Rd d, ‖x‖ = ‖y‖ → ψ x = ψ y) →
      h ω ψ = ∫ x, ψ x * sphereAvg (h ω) ‖x‖ 0

end LBMHigherDim
