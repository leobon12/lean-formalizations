import LFPPSmallDisorder.Frozen.Theorem11

/-!
# The small-disorder constant of whole-space LFPP in every dimension d ≥ 2

Library root written for the public release. It imports the sealed frozen theorem `LFPPSmallDisorder.theorem11`: Theorem 1.1
of *The small-disorder constant for exponential metrics of the whole-space log-correlated field*. There is one function
`k : ℕ → ℝ` such that, for every d ≥ 2 and every admissible mollifier, `k d` is the coefficient of `ξ^{4/3}` in the exponent
`λ_d(ξ)` of the lower median of the LFPP distance (1.7); `0.19967021 (d − 1)^{2/3} < k d ≤ C∞ (d − 1)^{2/3}` (1.8); and
`k d / (d − 1)^{2/3} → C∞ = 3 π^{2/3} / 2^{7/3}` (1.9).

The anchor's body is `by exact` its provider in `LFPPSmallDisorder/Frozen/Provider/`. Everything else in the
`LFPPSmallDisorder` folder is exactly the import closure of the anchor module.
-/
