import OddDimQuantumCones.Proofs

/-!
# Odd-dimensional fields and quantum cones

"The paper" in the comments is "Odd-Dimensional Fields and Quantum Cones". The theorems are in `OddDimQuantumCones.Proofs`:

* `theoremA`: Theorem A, (2.3), the radial process is a Brownian moving average.
* `transferFunction_eq`, `corollary43`: (2.4) and (2.5), the Fourier transform of the kernel and the power spectrum.
* `theoremB`, `theoremC`: the radial limit at the first passage, and the quantum cone as the local limit of the field.
* `theorem71`: Theorem 7.1, regularity. `proposition72`: Proposition 7.2, no rational spectrum and no finite linear state.
* `theorem73`: Theorem 7.3, the memory process. `corollary74`: Corollary 7.4, the variance.

`Frozen/IsQuantumCone.lean` has Definition 2.1, `Frozen/IsWienerIntegral.lean` the integral of a deterministic function against Brownian
motion. The first two letters of a file name show the group:

* `Br`: Theorems A, B, C and Corollary 7.4, from the libraries `GMCTilings` and `LBMHigherDim`.
* `Tf`: Section 4.2, the Fourier transform.
* `Kd`, `Hk`, `Vk`, `Vb`, `Sh`: Theorem 7.1 (derivatives, Hölder estimate, second moments, transfer to the field).
* `Rs`, `Fd`, `Lt`: Proposition 7.2 (the comparison, differences of the radial process, differences of the output of a linear system).
* `Wi`, `Mm`, `Mk`, `Ms`: Theorem 7.3 (Wiener integrals, the memory, Markov property, the theorem).
-/
