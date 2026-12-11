import PositiveQMetric.S05.B_SharpAssembly2
import PositiveQMetric.S05.Lemma54

/-!
# Lemma 5.4 (source form) for the actual sharp field, with no input (second prover)

SV-05.13 together with SV-05.9 (the source Lemma 5.4, paper text lines 1301–1333,
PDF pp. 24–25), for the actual sharp model of §2 (`X_n = H_n`, `G_(ℓ,n) = H_ℓ`,
`F_(ℓ,n) = H_n - H_ℓ`, `Q_a = annularQ K ξ`): on one event of probability at least
`1 - tolerance`, every crossing of the fixed slab with `D_n`-cost at most `L C_n` has a
full arm at a predetermined mesh center `z` with the cost bound (5.7), and for every
buffered grid interval `I` of that arm and every measurable section `s`,
`|I|⁻¹ ∫_I Z_(m,n,z)(s(t)) dt ≤ εm`.

This instantiates the first prover's `lemma54_cheap_arms_averaged_barrier` and
discharges ALL its inputs:

* `FineSplitInput` (twice) — `Bridges.FineSplitInput_holds_sharp` (F-0 bridge);
* `FiniteCutoffDistanceInput` — `finiteCutoffDistanceInput_holds` (S04, SV-04.1);
* `CoarseInfimumTailInput` (twice) — `coarseInfimumTail_sharp` (E-21);
* `AnnularQuantileRateInput` — `annularQuantileRate_sharp` (S04, Proposition 4.4);
* `CoarseShellOscillationInput` (twice) — `coarseShellOscillation_sharp` (E-21, (2.14)),
  with the neighbourhoods `cbox x (3·2^-k)`;
* `CellOscillationTailAllInput` — `cellOscillationTailAll_sharp` (E-21 + F-0).

Only the source's parameter choices remain as hypotheses.
-/

set_option autoImplicit false
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology
open HigherDimLFPP HigherDimLFPP.Perc HigherDimLQGMetric.DGZ
open HigherDimLFPP.DGZ (latPt cbox obox)
open scoped ENNReal NNReal

namespace PositiveQMetric

variable {d : ℕ} {Ω : Type} [MeasurableSpace Ω]

/-- The neighbourhoods `cbox x (3·2^-k)` contain the Euclidean balls `ball x (3·2^-k)`. -/
theorem B_ball_subset_cbox (k : ℕ) (x : Space d) :
    Metric.ball x (3 * rscale k) ⊆ cbox x (3 * rscale k) := by
  intro y hy j
  have h := PiLp.norm_apply_le (y - x) j
  rw [PiLp.sub_apply, Real.norm_eq_abs] at h
  rw [Metric.mem_ball, dist_eq_norm] at hy
  linarith

/-- **Lemma 5.4 (source form, SV-05.13 with SV-05.9) for the actual sharp field,
no input.** -/
theorem lemma54_sharp (hd : 3 ≤ d) (P : Measure Ω) [IsProbabilityMeasure P]
    {W : WhiteNoiseIndex d → Ω → ℝ} (hW : IsWhiteNoise P W) (K : NoiseKernel d)
    {Hs : ℝ≥0 → Space d → Ω → ℝ} (hH : ∀ k, IsSharpVersion P W K k (Hs k))
    {R_K : ℝ} (hK : ∀ v, R_K ≤ ‖v‖ → K.1 v = 0)
    {xi : ℝ} (hxi : 0 < xi) {R : ℕ} (hR : 0 < R) {p₀ : ℝ} (hp₀ : 0 < p₀) (hp₁ : p₀ < 1)
    {theta : ℝ≥0∞} (htheta : theta ≤ 1) (hcount : (3 : ℝ≥0∞) ^ d * theta ≤ 2⁻¹)
    (hsmall : ENNReal.ofReal p₀ ≤ theta ^ ((⌈2 * (2 * (R : ℝ) + R_K)⌉₊ + 1) ^ d))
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
            HigherDimLQGMetric.curveLengthWith (weightedDistanceIn xi (sharpX hH n ω) univ)
                Pp s t ≤
              ENNReal.ofReal (L * crossingEnvelope (lowCrossingQuantile P (sharpX hH) xi p₀ R)
                (1 - xi * annularQ K xi - eta) n) →
            ∃ u v : ℝ, s ≤ u ∧ u < v ∧ v ≤ t ∧
              ∃ S : FiniteExitDecomposition Pp u v (rscale m),
                ∃ k < S.count, ∃ z ∈ boxF (0 : Zd d) (N m), SlabArmDataAt S (σ m) k z ∧
                  HigherDimLQGMetric.curveLengthWith (weightedDistanceIn xi (sharpX hH n ω) univ)
                      Pp (S.time k) (S.time (k + 1)) ≤
                    ENNReal.ofReal (L * crossingEnvelope
                        (lowCrossingQuantile P (sharpX hH) xi p₀ R)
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
                          (g : ℝ) * (rscale m / (100 * (d : ℝ)))) ≤ eps * m := by
  have : NeZero d := ⟨by omega⟩
  have hd0 : 0 < d := by omega
  have hsplit := Bridges.FineSplitInput_holds_sharp hW K hH hK
  have hcoarse := coarseInfimumTail_sharp hW K (sharpX hH) (sharpX_isSharpVersion hH) _
    (B_isBounded_obox (0 : Space d) M)
  have hosc3 := coarseShellOscillation_sharp hW K (sharpX hH) (sharpX_isSharpVersion hH)
    (cbox (0 : Space d) RW) hRW (subset_refl _) (a := 3) (by norm_num)
    (by norm_num : (0 : ℝ) ≤ 3) (le_refl (0 : ℝ)) (fun k x => cbox x (3 * rscale k))
    fun k x => by simp only [Real.rpow_zero, mul_one]; exact subset_refl _
  have hosca₂ := coarseShellOscillation_sharp hW K (sharpX hH) (sharpX_isSharpVersion hH)
    (cbox (0 : Space d) RW) hRW (subset_refl _) (a := a₂) (by linarith)
    (by norm_num : (0 : ℝ) ≤ 3) (le_refl (0 : ℝ)) (fun k x => cbox x (3 * rscale k))
    fun k x => by simp only [Real.rpow_zero, mul_one]; exact subset_refl _
  exact lemma54_cheap_arms_averaged_barrier hd0 P hW (sharpX hH) (measurable_sharpX hH)
    (fun ℓ _ => sharpX hH ℓ) (Bridges.natSharpFine Hs fun k => (hH k).continuous)
    hsplit (finiteCutoffDistanceInput_holds d) hxi hR hp₀ hp₁ htheta hcount hsmall hM hcoarse
    ha₁ hκ hgap hA
    (sharpX hH) (measurable_sharpX hH)
    (fun ℓ _ => sharpX hH ℓ) (Bridges.natSharpFine Hs fun k => (hH k).continuous)
    hsplit hsmall hM hcoarse
    (annularQuantileRate_sharp hd hW K hH hxi hR hp₀ hp₁)
    (fun k x ω => sharpX hH k ω x) (fun _ _ _ => rfl) (fun k ω => (sharpX hH k ω).continuous)
    hRW (fun k x => cbox x (3 * rscale k)) hosc3
    (fun k x _ => B_ball_subset_cbox k x)
    i₀ hab hboxsh
    (fun k x => cbox x (3 * rscale k)) hosca₂
    (cellOscillationTailAll_sharp hW K (fun k x ω => sharpX hH k ω x)
      (sharpX_isSharpVersion hH) _ (by norm_num : (0 : ℝ) < 2) C0)
    hC0 halpha hβ₀ hL heps

end PositiveQMetric

#print axioms PositiveQMetric.lemma54_sharp
