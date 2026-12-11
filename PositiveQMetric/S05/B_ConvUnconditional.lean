import PositiveQMetric.S05.B_ConvLemma54
import PositiveQMetric.S05.FieldLocality
import PositiveQMetric.S05.ConvolutionField
import PositiveQMetric.Prelim.E21FullInfimum

/-!
# §5 for the actual convolution field, with no input (second prover, round 2)

The F-0 stationary convolution model of PR-SV-05's `FieldSplit`: `X_n = H_{0,∞} * ρ_(2^-n)`
(`convField`), coarse field `G_(ℓ,n) = H_ℓ * ρ_(2^-n)` (`convCoarse`), fine field
`F_(ℓ,n) = (H_{0,∞} - H_ℓ) * ρ_(2^-n)` (`convFine`); the barrier field is the sharp `H_k`.
Two producers landed after round 1 and close the convolution model's last §2 inputs:

* E-21's `fullInfimumTailInput_holds` / `fullInfimumTailInput_obox` (`Prelim/E21FullInfimum`):
  the `X_n` clause of `CoarseInfimumTailInput` (`FullInfimumTailInput`);
* the rename `wnsNoiseSpace_mono_of_subset` (991c08452): PR-SV-05's `FieldLocality` (with the
  proved convolution split `fineSplitInput_conv`) now imports together with `S03.SourceBridge`
  (the sharp bridge), so `hsplit` is discharged by `fineSplitInput_of_parts (fineSplitLaw_conv …)
  (fineLocality_conv …)` with range `R_K + R_ρ`.

Results (all with no input):

* `convSplit_holds`, `coarseInfimumTail_conv`: the convolution split and the full
  `CoarseInfimumTailInput` (coarse clause `convCoarse_infimum_tail`, full clause E-21);
* SV-05.4 `fine_shell_detection_across_conv`, SV-05.5 `crossing_inverse_tail_conv`,
  SV-05.6 `crossing_inverse_moment_conv`, SV-05.7 `simultaneous_shell_lower_conv`;
* Lemma 5.4 (SV-05.13 with SV-05.9) `lemma54_conv_unconditional`.

SV-05.1 for this model is PR-SV-05's `low_crossing_quantile_le_point_conv` (no input);
SV-05.9, .12 and .14 only involve the sharp field (`weighted_short_arms_sharp` holds for every
distance `D`, in particular the convolution `D_n`).
-/

set_option autoImplicit false
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology
open HigherDimLFPP HigherDimLFPP.Perc HigherDimLQGMetric.DGZ
open HigherDimLFPP.DGZ (latPt cbox obox)
open scoped ENNReal NNReal

namespace PositiveQMetric

variable {d : ℕ} {Ω : Type} [MeasurableSpace Ω]

/-- The ℕ-indexed sharp versions underlying the convolution split. -/
theorem B_sharpNat_isSharpVersion {P : Measure Ω} {W : WhiteNoiseIndex d → Ω → ℝ}
    {K : NoiseKernel d} {Hs : ℝ≥0 → Space d → Ω → ℝ}
    (hH : ∀ k, IsSharpVersion P W K k (Hs k)) :
    ∀ k : ℕ, IsSharpVersion P W K (k : ℝ≥0) ((fun m : ℕ => Hs (m : ℝ≥0)) k) :=
  fun k => hH (k : ℝ≥0)

/-- **The convolution split (4.1), range `R_K + R_ρ`**, no input. -/
theorem convSplit_holds [NeZero d] {P : Measure Ω} {W : WhiteNoiseIndex d → Ω → ℝ}
    (hW : IsWhiteNoise P W) (K : NoiseKernel d) {Hs : ℝ≥0 → Space d → Ω → ℝ}
    (hH : ∀ k, IsSharpVersion P W K k (Hs k))
    {Fd : Ω → Distribution d} (hF : IsFineVersion P W K ⟨1, zero_lt_one⟩ Fd) (ρ : Mollifier d)
    {R_K : ℝ} (hRK0 : 0 ≤ R_K) (hK : ∀ v, R_K ≤ ‖v‖ → K.1 v = 0)
    {Rρ : ℝ} (hRρ0 : 0 ≤ Rρ) (hRρ : ∀ v, Rρ ≤ ‖v‖ → ρ.1 v = 0) :
    FineSplitInput P W (convField ρ Fd)
      (convCoarse ρ (fun m : ℕ => Hs (m : ℝ≥0)) fun k => hH (k : ℝ≥0))
      (convFine ρ Fd (fun m : ℕ => Hs (m : ℝ≥0)) fun k => hH (k : ℝ≥0)) (R_K + Rρ) :=
  fineSplitInput_of_parts (fineSplitLaw_conv hW K hF ρ _ (B_sharpNat_isSharpVersion hH))
    (fineLocality_conv hW K hF ρ _ (B_sharpNat_isSharpVersion hH) hRK0 hK hRρ0 hRρ)

/-- **`CoarseInfimumTailInput` for the convolution model**, every bounded set, no input. -/
theorem coarseInfimumTail_conv [NeZero d] {P : Measure Ω} [IsProbabilityMeasure P]
    {W : WhiteNoiseIndex d → Ω → ℝ} (hW : IsWhiteNoise P W) (K : NoiseKernel d)
    {Hs : ℝ≥0 → Space d → Ω → ℝ} (hH : ∀ k, IsSharpVersion P W K k (Hs k))
    {Fd : Ω → Distribution d} (hF : IsFineVersion P W K ⟨1, zero_lt_one⟩ Fd) (ρ : Mollifier d)
    (V : Set (Space d)) (hV : Bornology.IsBounded V) :
    CoarseInfimumTailInput P (convField ρ Fd)
      (convCoarse ρ (fun m : ℕ => Hs (m : ℝ≥0)) fun k => hH (k : ℝ≥0)) V := by
  obtain ⟨K₁, hK₁, hG₁⟩ := convCoarse_infimum_tail hW K ρ _ (B_sharpNat_isSharpVersion hH) V hV
  obtain ⟨K₂, hK₂, hX₂⟩ := fullInfimumTailInput_holds K ρ hW hF hV
  exact coarseInfimumTail_of_parts hK₁ hK₂ hG₁ hX₂

/-- **Lemma 5.4 (source form, SV-05.13 with SV-05.9) for the actual convolution field,
no input.** Same conclusion as `lemma54_conv`; `hsplit` and `hfull` are discharged. -/
theorem lemma54_conv_unconditional [NeZero d] (hd : 3 ≤ d) (P : Measure Ω) [IsProbabilityMeasure P]
    {W : WhiteNoiseIndex d → Ω → ℝ} (hW : IsWhiteNoise P W) (K : NoiseKernel d)
    {Hs : ℝ≥0 → Space d → Ω → ℝ} (hH : ∀ k, IsSharpVersion P W K k (Hs k))
    {Fd : Ω → Distribution d} (hF : IsFineVersion P W K ⟨1, zero_lt_one⟩ Fd) (ρ : Mollifier d)
    {R_K : ℝ} (hRK0 : 0 ≤ R_K) (hK : ∀ v, R_K ≤ ‖v‖ → K.1 v = 0)
    {Rρ : ℝ} (hRρ0 : 0 ≤ Rρ) (hRρ : ∀ v, Rρ ≤ ‖v‖ → ρ.1 v = 0)
    {xi : ℝ} (hxi : 0 < xi) {R : ℕ} (hR : 0 < R) {p₀ : ℝ} (hp₀ : 0 < p₀) (hp₁ : p₀ < 1)
    {theta : ℝ≥0∞} (htheta : theta ≤ 1) (hcount : (3 : ℝ≥0∞) ^ d * theta ≤ 2⁻¹)
    (hsmall : ENNReal.ofReal p₀ ≤ theta ^ ((⌈2 * (2 * (R : ℝ) + (R_K + Rρ))⌉₊ + 1) ^ d))
    (hsmallsh : ENNReal.ofReal p₀ ≤ theta ^ ((⌈2 * (2 * (R : ℝ) + R_K)⌉₊ + 1) ^ d))
    {M : ℕ} (hM : 1 ≤ M)
    {a₁ a₂ κ : ℝ} (ha₁ : 0 ≤ a₁) (hκ : 0 < κ) (hgap : a₁ + κ < a₂ - κ)
    (hA : cbox (0 : Space d) (a₂ - κ) ⊆ obox (0 : Space d) M)
    {RW : ℝ} (hRW : 0 ≤ RW) (i₀ : Fin d) {a b : ℝ} (hab : a < b)
    (hboxsh : cbox (0 : Space d) (RW + (b - a) / 2) ⊆ obox (0 : Space d) M)
    {C0 : ℕ} (hC0 : a₂ * rscale C0 < 1 / (100 * (d : ℝ)))
    {alpha L eps : ℝ} (halpha : 0 ≤ alpha) (hβ₀ : 0 < 1 + xi * alpha - xi * annularQ K xi)
    (hL : 0 < L) (heps : 0 < eps) :
    ∃ Cmesh : ℝ, 0 < Cmesh ∧ ∃ σ : ℕ → ℝ, ∃ N : ℕ → ℕ,
      (∀ m, 0 < σ m ∧ ((boxF (0 : Zd d) (N m)).card : ℝ) ≤ Cmesh * (2 : ℝ) ^ (d * m)) ∧
      ∃ delta : ℝ, 0 < delta ∧ ∃ zeta : ℝ, 0 < zeta ∧ ∃ eta0 : ℝ, 0 < eta0 ∧
      ∀ eta : ℝ, 0 < eta → eta ≤ eta0 → ∀ pe : ℝ, 0 < pe → ∃ Mm : ℕ, ∀ m : ℕ, Mm ≤ m →
        ∀ n : ℕ, m ≤ n → ∃ E : Set Ω, MeasurableSet E ∧ 1 - pe ≤ P.real E ∧
          ∀ ω ∈ E, ∀ (Pp : ℝ → Space d) (s t : ℝ), s ≤ t → ContinuousOn Pp (Icc s t) →
            MapsTo Pp (Icc s t) (cbox (0 : Space d) RW) → Pp s i₀ ≤ a → b ≤ Pp t i₀ →
            HigherDimLQGMetric.curveLengthWith (weightedDistanceIn xi (convField ρ Fd n ω) univ)
                Pp s t ≤
              ENNReal.ofReal (L * crossingEnvelope (lowCrossingQuantile P (convField ρ Fd) xi p₀ R)
                (1 - xi * annularQ K xi - eta) n) →
            ∃ u v : ℝ, s ≤ u ∧ u < v ∧ v ≤ t ∧
              ∃ S : FiniteExitDecomposition Pp u v (rscale m),
                ∃ k < S.count, ∃ z ∈ boxF (0 : Zd d) (N m), SlabArmDataAt S (σ m) k z ∧
                  HigherDimLQGMetric.curveLengthWith (weightedDistanceIn xi (convField ρ Fd n ω) univ)
                      Pp (S.time k) (S.time (k + 1)) ≤
                    ENNReal.ofReal (L * crossingEnvelope
                        (lowCrossingQuantile P (convField ρ Fd) xi p₀ R)
                        (1 - xi * annularQ K xi - eta) n *
                      Real.exp (-(xi * annularQ K xi) * m * Real.log 2 +
                        xi * sharpX hH m ω (latPt (σ m) z)) *
                      Real.exp (zeta * m)) ∧
                  ∀ (j : Fin d) (g : ℤ),
                    min (Pp (S.time k) j) (Pp (S.time (k + 1)) j) + rscale m / (100 * (d : ℝ)) ≤
                        (g : ℝ) * (rscale m / (100 * (d : ℝ))) →
                    ((g : ℝ) + 1) * (rscale m / (100 * (d : ℝ))) ≤
                        max (Pp (S.time k) j) (Pp (S.time (k + 1)) j) - rscale m / (100 * (d : ℝ)) →
                    ∀ sec : ℝ → Space d, AEMeasurable sec (volume.restrict (Icc
                        ((g : ℝ) * (rscale m / (100 * (d : ℝ))))
                        (((g : ℝ) + 1) * (rscale m / (100 * (d : ℝ)))))) →
                      (∀ τ ∈ Icc ((g : ℝ) * (rscale m / (100 * (d : ℝ))))
                          (((g : ℝ) + 1) * (rscale m / (100 * (d : ℝ)))),
                        sec τ ∈ Pp '' Icc (S.time k) (S.time (k + 1)) ∧ sec τ j = τ) →
                      (∫ τ in Icc ((g : ℝ) * (rscale m / (100 * (d : ℝ))))
                          (((g : ℝ) + 1) * (rscale m / (100 * (d : ℝ)))),
                          barrier alpha m n (fun k x => sharpX hH k ω x) (latPt (σ m) z)
                            (sec τ)) /
                        (((g : ℝ) + 1) * (rscale m / (100 * (d : ℝ))) -
                          (g : ℝ) * (rscale m / (100 * (d : ℝ)))) ≤ eps * m  := by
  have hfull : FullInfimumTailInput P (convField ρ Fd) (obox (0 : Space d) M) :=
    fullInfimumTailInput_obox K ρ hW hF (M : ℝ)
  exact lemma54_conv hd P hW K hH hF ρ hK
    (convSplit_holds hW K hH hF ρ hRK0 hK hRρ0 hRρ) hxi hR hp₀ hp₁ htheta hcount hsmall
    hsmallsh hM hfull ha₁ hκ hgap hA hRW i₀ hab hboxsh hC0 halpha hβ₀ hL heps

end PositiveQMetric

#print axioms PositiveQMetric.convSplit_holds
#print axioms PositiveQMetric.coarseInfimumTail_conv
#print axioms PositiveQMetric.lemma54_conv_unconditional
