# The numbered results of the paper and their Lean counterparts

"The paper" is *Odd-Dimensional Fields and Quantum Cones*, consolidated edition of 11 October 2026, 30 pages. The nine main results are formalized in full.
The last column says how a Lean statement is related to the text: "as stated", "another form" (a Lean theorem with the same role; the difference is named), or "replaced": the proof here goes another way, the
result of the paper is not formalized, and it is neither confirmed nor refuted.

Names without a namespace are in `OddDimQuantumCones` or one of its sub-namespaces.

## Main results

| Paper | Content | Lean | Relation |
|---|---|---|---|
| **Theorem A**, (2.3), p. 4 | S is a moving average of Brownian motion | [`Proofs.theoremA`](../../OddDimQuantumCones/Proofs.lean#L64) | **in full** |
| (2.4), p. 4; **Lemma 4.2**, p. 9 | Fourier transform of q_d | [`Proofs.transferFunction_eq`](../../OddDimQuantumCones/Proofs.lean#L83) | **in full** |
| (2.5), p. 4; **Corollary 4.3**, p. 10 | the power spectrum for d = 2m + 1 | [`Proofs.corollary43`](../../OddDimQuantumCones/Proofs.lean#L97) | **in full** |
| **Theorem B**, p. 4 | total-variation limit at the first passage | [`Proofs.theoremB`](../../OddDimQuantumCones/Proofs.lean#L116) | **in full**, with the finiteness of σ_b |
| **Definition 2.1**, p. 4 | the β-quantum cone | [`IsQuantumCone`](../../OddDimQuantumCones/Frozen/IsQuantumCone.lean#L44) | as stated |
| **Theorem C**, p. 5 | the cone as a local limit | [`Proofs.theoremC`](../../OddDimQuantumCones/Proofs.lean#L136) | **in full**, with the existence of the cone |
| **Theorem 7.1**, (7.1), (7.2), p. 25 | sharp regularity | [`Proofs.theorem71`](../../OddDimQuantumCones/Proofs.lean#L163) | **in full** |
| **Proposition 7.2**, p. 26 | spectrum not rational; no finite linear state | [`Proofs.proposition72`](../../OddDimQuantumCones/Proofs.lean#L190) | **in full**, for a larger class of systems |
| **Theorem 7.3**, (7.6)–(7.8), pp. 26–27 | the memory process | [`Proofs.theorem73`](../../OddDimQuantumCones/Proofs.lean#L215) | **in full** |
| **Corollary 7.4**, p. 27 | long-time variance | [`Proofs.corollary74`](../../OddDimQuantumCones/Proofs.lean#L272) | **in full** |

## Intermediate results

| Paper | Content | Lean | Relation |
|---|---|---|---|
| (1.7), p. 3 | Laplace transform of q_d | [`Tf.integral_qd_mul_cexp`](../../OddDimQuantumCones/TfLaplace.lean#L112) | as stated, for Re z > −2 and every d ≥ 3 |
| **Lemma 3.1**, p. 7 | the radial and the spherical part of h are independent | [`GMCTilings.indepFun_radialPath_sphericalPart`](../../GMCTilings/Field/Split.lean#L505) | another form: for the field itself, not for the Hilbert spaces |
| **Lemma 4.1**, p. 8 | Fourier transform of the derivative of the covariance | | **replaced** by a differential equation for the variance |
| **Proposition 4.4**, (4.17), p. 10 | S = B + Z − Z_0 with Z stationary | | not used and not stated |
| (4.18), p. 11 | S_t/\|t\| → 0 | [`GMCTilings.ae_sublinear_lgfRadialLaw`](../../GMCTilings/Field/RadialLaw.lean#L412) | as stated |
| (5.7), p. 12 | the memory of a path | [`GMCTilings.Mt`](../../GMCTilings/Field/MovingAverage.lean#L26) | definition; used for Theorem 7.3 |
| **Lemma 5.1**, p. 11 | sublinear growth of the moving average | [`GMCTilings.Sublinear.Sd`](../../GMCTilings/Field/MovingAverage.lean#L359) | as stated |
| **Definition 5.2**, **Lemma 5.3**, p. 12 | the space E_(λ,m), continuity of the memory in it | | **replaced** by a weighted L¹ norm of the past path |
| **Proposition 5.4**, p. 13 | conditional law after a stopping time | | not used and not stated; (7.7), (7.8) are the case of a deterministic time |
| **Lemmas 5.5, 5.6**, **Proposition 5.7**, pp. 14–15 | extension by zero, Paley–Wiener | | **replaced** |
| **Proposition 5.8**, p. 15 | inverse of the convolution with q_d | [`GMCTilings.Forgetting.lam_invH`](../../GMCTilings/Forgetting/Invert.lean#L414) | another form: an explicit inverse for smooth functions, for every d ≥ 3 |
| **Proposition 5.9**, (2.13), p. 16 | the laws of the future for two memories are close | [`GMCTilings.Forgetting.tv_future`](../../GMCTilings/Forgetting/Forget.lean#L339) | another form: with another norm of the memory |
| **Lemmas 6.1–6.4**, **Propositions 6.5–6.7**, pp. 19–22 | hitting times, tightness, Cauchy property | | **replaced**: the limit law is a Palm measure of the process of record levels |
| (7.3), p. 25 | asymptotics of the spectrum | | not used and not stated |
| proof of Theorem 7.1 | derivatives of the moving average | [`Kd.contDiff_Sd_odd`](../../OddDimQuantumCones/KdDeriv.lean#L200), [`Kd.iteratedDeriv_Sd_odd`](../../OddDimQuantumCones/KdDeriv.lean#L217) | another form: for every continuous path of polynomial growth |
| proof of Theorem 7.1 | Hölder continuity | [`Hk.holder_kernelConv_all`](../../OddDimQuantumCones/HkMain.lean#L172) | another form: a kernel of size x^(−1/2) raises the exponent by one half |
| proof of Theorem 7.1 | no m-th mean-square derivative | [`Vk.no_ms_deriv`](../../OddDimQuantumCones/VkNoDeriv.lean#L82) | another form: from the lower bound in (7.2) |
| proof of Proposition 7.2 | the output of a linear system | [`Lt.lti_decomp`](../../OddDimQuantumCones/LtDecomp.lean#L200), [`Rs.compare_false`](../../OddDimQuantumCones/RsCompare.lean#L53) | another form: by second moments of finite differences |
| (7.5), p. 26 | the Fourier multiplier which maps ∂_t S to white noise | | **not formalized** |
| (7.9), p. 27 | continuity of the memory in mean square | [`Mm.continuousOn_Mt_joint`](../../OddDimQuantumCones/MmMemory.lean#L115) | another form: joint continuity path by path |
| **Lemma A.1**, p. 28 | Cameron–Martin shift on the half-line | [`GMCTilings.Forgetting.abs_real_shift_sub_le`](../../GMCTilings/Forgetting/CameronMartin.lean#L292) | another form: for smooth shifts |
| **Lemma A.2**, p. 29 | point evaluation in E_(λ,m) | | **replaced** |
| **Appendix B**, pp. 29–30 | first passage, couplings, compatible laws | | **replaced** |

## Forms with weaker hypotheses

The main theorems keep the hypotheses of the paper. These theorems need less:

| Result | Lean | Hypotheses |
|---|---|---|
| Theorem A | [`GMCTilings.map_twoSidedWienerLaw_maPath`](../../GMCTilings/Field/RadialLaw.lean#L195); [`LBMHigherDim.map_sphPath`](../../LBMHigherDim/Field/SphPath.lean#L109) for the averages around any fixed point | every d ≥ 3; every d ≥ 2 for the second |
| (2.4) | [`Tf.integral_qd_fourier`](../../OddDimQuantumCones/TfLaplace.lean#L132) | every d ≥ 3 |
| Theorem B | [`LBMHigherDim.isFirstPassageLimit_coneRadialLaw`](../../LBMHigherDim/Cone/TheoremC.lean#L59) | every d ≥ 2 and every a > 0 |
| Theorem C | [`LBMHigherDim.tendsto_tvDist_zoom`](../../LBMHigherDim/Cone/TheoremD.lean#L127) | every d ≥ 2 and every β < Q |
| Corollary 7.4 | [`Br.abs_secondMoment_sub_le`](../../OddDimQuantumCones/BrCorollary74.lean#L95) | the bound max((d − 2)/2, 1) for every t |
