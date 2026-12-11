import MinkowskiContent.Killed.Defs
import MinkowskiContent.Killed.Laplace
import MinkowskiContent.Killed.Reflection
import MinkowskiContent.Killed.Drift
import MinkowskiContent.Killed.Semigroup
import MinkowskiContent.Killed.Harmonic
import MinkowskiContent.Killed.Green
import MinkowskiContent.Killed.Sampled

/-!
# The one-dimensional killed Brownian motion toolkit, part 1 (blueprint C, packet P-C1a)

Umbrella module (ruling K4: shared by parts A, B and C). `import MinkowskiContent.Killed.Toolkit` gives, in the namespace
`MinkowskiContent.Killed`:

* kernels (`Defs`): `heatDens` (`p_t`), `killedDens` (`p⁺`), `killedDriftDens` (`p^{μ,+}`), `driftDens` (`p^μ`),
  `resolventR` (`R_δ`), `harmonicH` (`h_δ`);
* **K1** `setLIntegral_survSet_eq`, `map_restrict_survSet_eq` (`Reflection`; survival event `survSet y μ t`);
* **K2 (a)** `setLIntegral_survSet_drift_eq` (+ `setLIntegral_driftBMLaw_eq`, `setLIntegral_survSet_drift_eq_of_map`,
  Cameron–Martin `lintegral_addDriftStop`) (`Drift`);
* **K2 (b)** `integral_killedDriftDens_mul_killedDriftDens`, `integral_killedDens_mul_killedDens` (`Semigroup`);
* **K3** `integral_exp_mul_heatDens`, `integral_exp_mul_killedDens`, `integral_exp_mul_killedDriftDens` (`Laplace`);
* **H** `harmonic_identity`, `integral_harmonicH_mul_killedDriftDens`; **G0** `lintegral_potential_eq`; **G1**
  `exp_mul_resolventR_le`; **G2** `resolventR_le`; **G3** `harmonicH_le_min`, `harmonicH_le_exp_half`; **G4**
  `two_mul_exp_mul_harmonicH`; density identity `two_mul_exp_mul_exp_mul_harmonicH` (`Harmonic`);
* variance-`σ²` kernel and Green function of [MC] §6.1: `killedDensVar`, `setLIntegral_survVar_eq`, `greenVar`,
  `greenVar_eq_of_le`, `greenVar_eq_of_lt`, `greenVar_le` (`Green`);
* **Lemma 11.1 (a)** `sampledGreen_le`, `sampledGreenOne_le`, `tsum_ite_ofReal_exp_mul_killedDens_le`;
  **(a′)** `tsum_driftDens_le`, `tsum_ite_driftDens_le` (`Sampled`).
-/
