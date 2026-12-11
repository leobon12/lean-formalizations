import PositiveQMetric.S05.B_SharpLemma54
import PositiveQMetric.S05.B_ConvInfimum
import PositiveQMetric.S05.B_Inputs

/-!
# Lemma 5.4 (source form) for the actual convolution field (second prover)

SV-05.13 with SV-05.9 (the source Lemma 5.4, paper text lines 1301–1333) for the F-0
stationary convolution model `X_n = H_{0,∞} * ρ_(2^-n)` (`convField`), which defines `D_n`
and the crossing envelope `C_n`; SV-05.9 uses the sharp model, as in the source; the barrier
uses the sharp field. Every input of `lemma54_cheap_arms_averaged_barrier` is discharged
EXCEPT the full-field clause `FullInfimumTailInput P (convField ρ Fd) (obox 0 M)` (the `X_n`
clause of `CoarseInfimumTailInput`; E-21's open kernel bounds P1–P2), and

* the convolution split `hsplit : FineSplitInput … (convField ρ Fd) (convCoarse …)
  (convFine …) B`, which IS proved — PR-SV-05's `fineSplitInput_conv` / `fineSplitInput_of_parts
  (fineSplitLaw_conv …) (fineLocality_conv …)` in `S05/FieldLocality.lean` — but cannot be
  imported here: `FieldLocality` declares `PositiveQMetric.wnsNoiseSpace_mono`, a name already
  declared (with a different statement) in `S03/SourceBridge.lean`, which the sharp bridge
  `Bridges/F0/S05.lean` imports. Once one of the two is renamed, `hsplit` is discharged by
  `fineSplitInput_of_parts (fineSplitLaw_conv hW K hF ρ _ hHk) (fineLocality_conv hW K hF ρ _ hHk
  hRK0 hK hRρ0 hRρ)` with `B = R_K + R_ρ` for any kernel and mollifier support radii;
* coarse infimum clause: `convCoarse_infimum_tail`; combined by `coarseInfimumTail_of_parts`;
* coarse shell comparison: `coarseShellOscillation_conv`;
* the sharp-model inputs of SV-05.9 and the cell oscillation: as in `lemma54_sharp`.
-/

set_option autoImplicit false
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology
open HigherDimLFPP HigherDimLFPP.Perc HigherDimLQGMetric.DGZ
open HigherDimLFPP.DGZ (latPt cbox obox)
open scoped ENNReal NNReal

namespace PositiveQMetric

variable {d : ℕ} {Ω : Type} [MeasurableSpace Ω]

/-- **Lemma 5.4 (source form) for the actual convolution field.** Only open input:
`FullInfimumTailInput` for `X_n = H_{0,∞} * ρ_(2^-n)` on the working box; `hsplit` is
PR-SV-05's proved `fineSplitInput_conv` (see the module docstring). -/
theorem lemma54_conv [NeZero d] (hd : 3 ≤ d) (P : Measure Ω) [IsProbabilityMeasure P]
    {W : WhiteNoiseIndex d → Ω → ℝ} (hW : IsWhiteNoise P W) (K : NoiseKernel d)
    {Hs : ℝ≥0 → Space d → Ω → ℝ} (hH : ∀ k, IsSharpVersion P W K k (Hs k))
    {Fd : Ω → Distribution d} (hF : IsFineVersion P W K ⟨1, zero_lt_one⟩ Fd) (ρ : Mollifier d)
    {R_K : ℝ} (hK : ∀ v, R_K ≤ ‖v‖ → K.1 v = 0) {Rρ : ℝ}
    (hsplit : FineSplitInput P W (convField ρ Fd)
      (convCoarse ρ (fun m : ℕ => Hs (m : ℝ≥0)) fun k => hH (k : ℝ≥0))
      (convFine ρ Fd (fun m : ℕ => Hs (m : ℝ≥0)) fun k => hH (k : ℝ≥0)) (R_K + Rρ))
    {xi : ℝ} (hxi : 0 < xi) {R : ℕ} (hR : 0 < R) {p₀ : ℝ} (hp₀ : 0 < p₀) (hp₁ : p₀ < 1)
    {theta : ℝ≥0∞} (htheta : theta ≤ 1) (hcount : (3 : ℝ≥0∞) ^ d * theta ≤ 2⁻¹)
    (hsmall : ENNReal.ofReal p₀ ≤ theta ^ ((⌈2 * (2 * (R : ℝ) + (R_K + Rρ))⌉₊ + 1) ^ d))
    (hsmallsh : ENNReal.ofReal p₀ ≤ theta ^ ((⌈2 * (2 * (R : ℝ) + R_K)⌉₊ + 1) ^ d))
    {M : ℕ} (hM : 1 ≤ M) (hfull : FullInfimumTailInput P (convField ρ Fd) (obox (0 : Space d) M))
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
  have hd0 : 0 < d := by omega
  have hHk : ∀ k : ℕ, IsSharpVersion P W K (k : ℝ≥0) ((fun m : ℕ => Hs (m : ℝ≥0)) k) :=
    fun k => hH (k : ℝ≥0)
  -- the convolution model
  have hXm : ∀ n, Measurable (convField ρ Fd n) := fun n =>
    (measurable_mollifiedField ρ _).comp hF.measurable
  obtain ⟨K₁, hK₁, hG₁⟩ := convCoarse_infimum_tail hW K ρ _ hHk (obox (0 : Space d) M)
    (B_isBounded_obox 0 M)
  obtain ⟨K₂, hK₂, hX₂⟩ := hfull
  have hcoarse := coarseInfimumTail_of_parts (G := convCoarse ρ _ hHk) hK₁ hK₂ hG₁ hX₂
  have hshellosc := coarseShellOscillation_conv hW K ρ _ hHk (cbox (0 : Space d) RW) hRW
    (subset_refl _) (a := a₂) (by linarith) (by norm_num : (0 : ℝ) ≤ 3) (le_refl (0 : ℝ))
    (fun k x => cbox x (3 * rscale k))
    fun k x => by simp only [Real.rpow_zero, mul_one]; exact subset_refl _
  -- the sharp model of SV-05.9
  have hsplitsh := Bridges.FineSplitInput_holds_sharp hW K hH hK
  have hcoarsesh := coarseInfimumTail_sharp hW K (sharpX hH) (sharpX_isSharpVersion hH) _
    (B_isBounded_obox (0 : Space d) M)
  have hosc3 := coarseShellOscillation_sharp hW K (sharpX hH) (sharpX_isSharpVersion hH)
    (cbox (0 : Space d) RW) hRW (subset_refl _) (a := 3) (by norm_num)
    (by norm_num : (0 : ℝ) ≤ 3) (le_refl (0 : ℝ)) (fun k x => cbox x (3 * rscale k))
    fun k x => by simp only [Real.rpow_zero, mul_one]; exact subset_refl _
  exact lemma54_cheap_arms_averaged_barrier hd0 P hW (convField ρ Fd) hXm
    (convCoarse ρ _ hHk) (convFine ρ Fd _ hHk)
    hsplit (finiteCutoffDistanceInput_holds d) hxi hR hp₀ hp₁ htheta hcount hsmall hM hcoarse
    ha₁ hκ hgap hA
    (sharpX hH) (measurable_sharpX hH)
    (fun ℓ _ => sharpX hH ℓ) (Bridges.natSharpFine Hs fun k => (hH k).continuous)
    hsplitsh hsmallsh hM hcoarsesh
    (annularQuantileRate_sharp hd hW K hH hxi hR hp₀ hp₁)
    (fun k x ω => sharpX hH k ω x) (fun _ _ _ => rfl) (fun k ω => (sharpX hH k ω).continuous)
    hRW (fun k x => cbox x (3 * rscale k)) hosc3
    (fun k x _ => B_ball_subset_cbox k x)
    i₀ hab hboxsh
    (fun k x => cbox x (3 * rscale k)) hshellosc
    (cellOscillationTailAll_sharp hW K (fun k x ω => sharpX hH k ω x)
      (sharpX_isSharpVersion hH) _ (by norm_num : (0 : ℝ) < 2) C0)
    hC0 halpha hβ₀ hL heps

end PositiveQMetric

#print axioms PositiveQMetric.lemma54_conv
