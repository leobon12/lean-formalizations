import PositiveQMetric.S05.B_SharpAssembly
import PositiveQMetric.S05.ShortArms
import PositiveQMetric.S05.InitialScales
import PositiveQMetric.S05.B_CellOscillation
import PositiveQMetric.S04.Similarity

/-!
# Lemma 5.3 and the initial scales of Lemma 5.4 for the actual sharp field (second prover)

SV-05.9 (Lemma 5.3, (5.7): cheap arms with a coarse weighted sum) and SV-05.12 (the
initial relative scales of Lemma 5.4), paper text lines 1269–1331, for the actual sharp
model (`X_n = H_n`, `G_(ℓ,n) = H_ℓ`, `F_(ℓ,n) = H_n - H_ℓ`), with no input:

* `AnnularQuantileRateInput` (Proposition 4.4, SV-04.11) for the low wide-shell quantile
  `c_n` of SV-05.1 is S04's proved `annulusQuantile_annularQ_limit` (cube annuli
  `B̄_{2R}(0) \ B_R(0)`, every level `p₀ ∈ (0,1)`), with `Q_a = annularQ K ξ` — the
  exponent §4 defines from the `∃!` theorem; `c_n` is literally S04's `annulusQuantile`;
* the other inputs are those of `B_SharpAssembly` (F-0 bridge, S04 SV-04.1, E-21);
* `CellOscillationTailInput` is `cellOscillationTail_sharp` (E-21 + F-0), for the
  Euclidean target cells `ball(z, Crad 2^-m)` of any predetermined mesh.
-/

set_option autoImplicit false
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology
open HigherDimLFPP HigherDimLFPP.Perc HigherDimLQGMetric.DGZ
open HigherDimLFPP.DGZ (latPt cbox obox)
open scoped ENNReal NNReal

namespace PositiveQMetric

variable {d : ℕ} {Ω : Type} [MeasurableSpace Ω]

/-- The sharp versions at integer cutoffs form a library dyadic realization. -/
theorem isDyadicRealization_sharp {P : Measure Ω} {W : WhiteNoiseIndex d → Ω → ℝ}
    (hW : IsWhiteNoise P W) (K : NoiseKernel d) {Hs : ℝ≥0 → Space d → Ω → ℝ}
    (hH : ∀ k, IsSharpVersion P W K k (Hs k)) :
    IsDyadicRealization K.1 P W (fun n x ω => sharpX hH n ω x) where
  whiteNoise := hW
  band n := by
    have h := sharpX_isSharpVersion hH n
    simp only [IsSharpVersion, dyadicScale, NNReal.coe_natCast,
      Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_natCast] at h
    rw [inv_pow]
    exact h

/-- **`AnnularQuantileRateInput` for the sharp field** (Proposition 4.4, S04):
`log₂ c_n / n → -(1 - ξ Q_a)` with `Q_a = annularQ K ξ`. -/
theorem annularQuantileRate_sharp (hd : 3 ≤ d) {P : Measure Ω}
    {W : WhiteNoiseIndex d → Ω → ℝ} (hW : IsWhiteNoise P W) (K : NoiseKernel d)
    {Hs : ℝ≥0 → Space d → Ω → ℝ} (hH : ∀ k, IsSharpVersion P W K k (Hs k))
    {xi : ℝ} (hxi : 0 < xi) {R : ℕ} (hR : 0 < R) {p₀ : ℝ} (hp₀ : 0 < p₀) (hp₁ : p₀ < 1) :
    AnnularQuantileRateInput (lowCrossingQuantile P (sharpX hH) xi p₀ R)
      (1 - xi * annularQ K xi) := by
  have h := annulusQuantile_annularQ_limit hd K hxi (r := (R : ℝ)) (by exact_mod_cast hR)
    (0 : Space d) hp₀ hp₁ (isDyadicRealization_sharp hW K hH)
  refine h.congr fun n => ?_
  rw [div_div, mul_comm]
  rfl

/-- **SV-05.9 (Lemma 5.3, (5.7)) for the actual sharp field, no input.**
The exponent is §4's annular exponent `Q_a = annularQ K ξ`. -/
theorem weighted_short_arms_sharp (hd : 3 ≤ d) (P : Measure Ω) [IsProbabilityMeasure P]
    {W : WhiteNoiseIndex d → Ω → ℝ} (hW : IsWhiteNoise P W) (K : NoiseKernel d)
    {Hs : ℝ≥0 → Space d → Ω → ℝ} (hH : ∀ k, IsSharpVersion P W K k (Hs k))
    {R_K : ℝ} (hK : ∀ v, R_K ≤ ‖v‖ → K.1 v = 0)
    {xi : ℝ} (hxi : 0 < xi) {R : ℕ} (hR : 0 < R) {p₀ : ℝ} (hp₀ : 0 < p₀) (hp₁ : p₀ < 1)
    {theta : ℝ≥0∞} (htheta : theta ≤ 1) (hcount : (3 : ℝ≥0∞) ^ d * theta ≤ 2⁻¹)
    (hsmall : ENNReal.ofReal p₀ ≤ theta ^ ((⌈2 * (2 * (R : ℝ) + R_K)⌉₊ + 1) ^ d))
    {Msh : ℕ} (hMsh : 1 ≤ Msh) {RW : ℝ} (hRW : 0 ≤ RW)
    (i : Fin d) {a b : ℝ} (hab : a < b)
    (hbox : cbox (0 : Space d) (RW + (b - a) / 2) ⊆ obox (0 : Space d) Msh) :
    ∃ Cmesh : ℝ, 0 < Cmesh ∧ ∃ σ : ℕ → ℝ, ∃ N : ℕ → ℕ,
      (∀ m, 0 < σ m ∧ ((boxF (0 : Zd d) (N m)).card : ℝ) ≤ Cmesh * ((rscale m)⁻¹) ^ d) ∧
      ∀ L : ℝ, 0 < L → ∀ zeta : ℝ, 0 < zeta →
      ∀ pe : ℝ, 0 < pe → ∃ Mm : ℕ, ∀ m : ℕ, Mm ≤ m →
        ∃ E : Set Ω, MeasurableSet E ∧ 1 - pe ≤ P.real E ∧
          ∀ ω ∈ E, ∀ (D : Space d → Space d → ℝ≥0∞) (Cn : ℝ), 0 ≤ Cn →
            ∀ (Pp : ℝ → Space d) (s t : ℝ), s ≤ t → ContinuousOn Pp (Icc s t) →
              MapsTo Pp (Icc s t) (cbox (0 : Space d) RW) → Pp s i ≤ a → b ≤ Pp t i →
              HigherDimLQGMetric.curveLengthWith D Pp s t ≤ ENNReal.ofReal (L * Cn) →
              ∃ u v : ℝ, s ≤ u ∧ u < v ∧ v ≤ t ∧
                ∃ S : FiniteExitDecomposition Pp u v (rscale m),
                  ∃ k < S.count, ∃ z ∈ boxF (0 : Zd d) (N m), SlabArmDataAt S (σ m) k z ∧
                    HigherDimLQGMetric.curveLengthWith D Pp (S.time k) (S.time (k + 1)) ≤
                      ENNReal.ofReal (L * Cn *
                        Real.exp (-(xi * annularQ K xi) * m * Real.log 2 +
                          xi * sharpX hH m ω (latPt (σ m) z)) *
                        Real.exp (zeta * m)) := by
  have : NeZero d := ⟨by omega⟩
  have hd0 : 0 < d := by omega
  refine weighted_short_arms hd0 P hW (sharpX hH) (measurable_sharpX hH)
    (fun ℓ _ => sharpX hH ℓ) (Bridges.natSharpFine Hs fun k => (hH k).continuous)
    (Bridges.FineSplitInput_holds_sharp hW K hH hK) (finiteCutoffDistanceInput_holds d)
    hxi hR hp₀ hp₁ htheta hcount hsmall hMsh
    (coarseInfimumTail_sharp hW K (sharpX hH) (sharpX_isSharpVersion hH) _
      (B_isBounded_obox 0 Msh))
    (annularQuantileRate_sharp hd hW K hH hxi hR hp₀ hp₁)
    (fun k x ω => sharpX hH k ω x) (fun _ _ _ => rfl) hRW (aT := 3)
    (fun k x => cbox x (3 * rscale k))
    (coarseShellOscillation_sharp hW K (sharpX hH) (sharpX_isSharpVersion hH)
      (cbox (0 : Space d) RW) hRW (subset_refl _) (by norm_num) (by norm_num : (0 : ℝ) ≤ 3)
      (le_refl (0 : ℝ)) _ fun k x => by simp only [Real.rpow_zero, mul_one]; exact subset_refl _)
    (fun k x _ y hy j => by
      have h := PiLp.norm_apply_le (y - x) j
      rw [PiLp.sub_apply, Real.norm_eq_abs] at h
      rw [Metric.mem_ball, dist_eq_norm] at hy
      linarith)
    i hab hbox

/-- **SV-05.12 for the actual sharp field, no input.** For every predetermined mesh
with `#mesh m ≤ Cm 2^{dm}` and Euclidean target cells `ball(z, Crad 2^-m)`. -/
theorem initial_barrier_scales_sublinear_sharp [NeZero d] {P : Measure Ω}
    [IsProbabilityMeasure P] {W : WhiteNoiseIndex d → Ω → ℝ} (hW : IsWhiteNoise P W)
    (K : NoiseKernel d) {Hs : ℝ≥0 → Space d → Ω → ℝ} (hH : ∀ k, IsSharpVersion P W K k (Hs k))
    {Crad : ℝ} (hCrad : 0 < Crad) (C0 : ℕ) (mesh : ℕ → Finset (Space d)) {Cm : ℝ}
    (hmesh : ∀ m : ℕ, ((mesh m).card : ℝ) ≤ Cm * (2 : ℝ) ^ (d * m)) {a : ℝ} (ha : 0 < a) :
    ∀ probError > 0, ∃ M : ℕ, ∀ m ≥ M, ∃ E : Set Ω, MeasurableSet E ∧
      1 - probError ≤ P.real E ∧ ∀ ω ∈ E, ∀ z ∈ mesh m,
        ∀ x ∈ Metric.ball z (Crad * rscale m), ∀ j < C0,
          |sharpX hH (m + j) ω x - sharpX hH m ω z| ≤ a * m :=
  initial_barrier_scales_sublinear
    (cellOscillationTail_sharp hW K (fun k x ω => sharpX hH k ω x) (sharpX_isSharpVersion hH)
      hCrad C0 mesh) hmesh ha

end PositiveQMetric

#print axioms PositiveQMetric.annularQuantileRate_sharp
#print axioms PositiveQMetric.weighted_short_arms_sharp
#print axioms PositiveQMetric.initial_barrier_scales_sublinear_sharp
