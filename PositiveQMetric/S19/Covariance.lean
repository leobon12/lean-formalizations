import PositiveQMetric.S19.Rescaling

/-!
# SV-19.5: exact affine covariance (Proposition 13.33)

Paper p. 86, text lines 4547–4553: "For fixed `0<r<1`, apply this comparison
and (13.2) to `k(r)^n=k(r^n)`. Taking nth roots gives, for every `η>0`,
`r^{ξQ+η} ≤ k(r) ≤ r^{ξQ−η}`. Let `η↓0`. Thus `k(r)=r^{ξQ}` ... Translation
covariance and the simultaneous Weyl rule finish the proof."

Blueprint `SV-19.5`. The scalar identification is
`s19_character_eq_rpow_of_raw_profile` (`ProfileCharacter.lean`); its assembly
with translation covariance and constant Weyl scaling is IF-12's
`Interfaces.i12_holds`, which consumes exactly SV-19.4's conclusion. This module
discharges that SV-19.4 argument by `s19_rescaling_character`, so that exact
covariance (for each fixed `r,z`, a.s. on all pairs, for every source input
including dependent continuous perturbations) depends only on the named inputs
listed in the theorem.
-/

set_option autoImplicit false
noncomputable section

namespace PositiveQMetric

open Assembly

/-- **SV-19.5 / Proposition 13.33.** Exact coordinate covariance of every
canonical `PreStrong` rule, from (13.2) (`I12RawScaleComparisonInput`, SV-13.3),
the SV-19.4 producers (`S19RescaledWeakClassInput`,
`S19UniformCrossingQuantileInput`) and the translation predecessor
(`I12TranslationInput`, the recentering case of 13.11 listed as an input of
SV-19.5). Proposition 13.31 and Theorem 11.1 remain the architecture's
arguments of `ExactCovarianceStatement`. -/
theorem s19_exact_covariance (p : Parameters) (raw : Rule p → ℝ → ℝ)
    (hRaw : Interfaces.I12RawScaleComparisonInput p raw)
    (hClass : S19RescaledWeakClassInput p)
    (hCross : S19UniformCrossingQuantileInput p raw)
    (hTranslation : Interfaces.I12TranslationInput p) :
    ExactCovarianceStatement p :=
  Interfaces.i12_holds p raw hRaw (s19_rescaling_character p raw hClass hCross) hTranslation

end PositiveQMetric

#print axioms PositiveQMetric.s19_exact_covariance
