import PositiveQMetric.S09.BridgedConvCells
import PositiveQMetric.S09.BridgedCellFx

/-!
# Proposition 9.3 for the convolution objective from the cell block data (bridged)

`network_bernstein_conv_cellAE`: Proposition 9.3, (9.8), for the convolution objective (density
`exp(ξ Xₙ)` of `Xₙ = srcX ρ Fd n`, sharp barriers) on the paper's probability space. Built: the
realization, the coarse × fine split with the coarse-projected convolution kernel, the cell blocks, the
regularized realization `convRcR`, and the clauses `G`, `X` (coarse sharp field), measurability, `L²`,
integrable sections and block count. Remaining hypothesis: `S09CellBlockDataAE` for the convolution
block functional (`Fx`, `M`/`Pc`, and the per-ε clause off a null set of configurations).
-/

noncomputable section

open MeasureTheory ProbabilityTheory
open GaussianLQG GaussianLQG.GaussLp
open PositiveQMetric.Bridges
open scoped NNReal

namespace PositiveQMetric

variable {d : ℕ} [NeZero d]

/-- **Proposition 9.3, (9.8), for the convolution objective, from the a.e. cell block data.** -/
theorem network_bernstein_conv_cellAE (Kn : NoiseKernel d) (ρ : Mollifier d) (Mb : ℕ)
    {CW cI ξ α : ℝ} (hCW : 0 ≤ CW) (hcI : 0 < cI)
    (Cs : ℕ → Scale) (Rr : ℕ → ℝ) (hRr : ∀ n, 1 ≤ Rr n)
    (InFamily : ℕ → NetworkGeometry d → Prop)
    (hfam : ∀ m T, InFamily m T →
      (∀ i, ∀ x ∈ T.target i, ‖x - T.center i‖ ≤ CW * (2 : ℝ) ^ (-(m : ℝ))) ∧
      (∀ i, cI * (2 : ℝ) ^ (-(m : ℝ)) ≤ T.right i - T.left i))
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {W : WhiteNoiseIndex d → Ω → ℝ}
    (hW : IsWhiteNoise P W) {Fd : Ω → Distribution d}
    (hF : IsFineVersion P W Kn ⟨1, zero_lt_one⟩ Fd)
    {Hs : ℝ≥0 → Space d → Ω → ℝ} (hH : ∀ k, IsSharpVersion P W Kn k (Hs k))
    (x₀ : ℕ → NetworkGeometry d → Space d) {Sbox Rosc : ℝ} (hSbox : 0 ≤ Sbox) (hRosc : 0 ≤ Rosc)
    (pt : (K : ℕ) → CellIdx d K Mb → Space d)
    {C aT k N gc Eexp Θ carm Dδ Bx Cent Aco : ℝ} {qo : ℕ} (C₀ L₀ : ℕ) (hC : 0 < C)
    (haT : 0 < aT) (hξ : 0 < ξ) (hqo : 1 ≤ qo) (hN : 0 ≤ N) (hk : 0 ≤ k)
    (hqrate : gc / (qo : ℝ) ≤ gaussianTruncationRate aT ξ / 4)
    (hcarm : 0 < carm) (hΘ : 0 ≤ Θ) (hDδ : 0 < Dδ) (hBx : 0 < Bx) (hAco : 1 ≤ Aco)
    (hEexp : 0 ≤ Eexp) (hCent : 0 < Cent) (hNbox : (1 + (2 * Mb + 3 : ℝ) ^ d) ≤ N)
    (hgc : (d : ℝ) * Real.log 2 ≤ gc)
    (hdata : ∀ n m T (lam : NetworkPenaltyParameter) (K L : ℕ), InFamily m T →
      m ≤ n → m + C₀ ≤ K → K ≤ n → L₀ ≤ L →
      S09CellBlockDataAE (fun _ : CellIdx d K Mb => stdP)
        (fun p => s06_logRatioF T ξ α m n (Cs n) lam
          (convRcR Kn ρ Mb n K (p.1, blockMerge (cellEnum d K Mb) p.2)))
        (coarseBufferOsc (cellCoarseField Kn K Mb) (x₀ m T) Sbox Rosc K)
        (fun S => cellCoarseField Kn K Mb (pt K S))
        (Rr n) (1 + Real.log (Rr n)) lam.val m K L (Cs n).val C aT ξ k N gc Eexp Θ carm
        Dδ Bx Cent Aco qo) :
    ∃ C c κ₀ : ℝ, 0 < C ∧ 0 < c ∧ 0 < κ₀ ∧
      ∀ (n m : ℕ) (T : NetworkGeometry d) (lam : NetworkPenaltyParameter),
        InFamily m T → m ≤ n → (m : ℝ) ≤ κ₀ * (1 + Real.log (Rr n)) →
        ∀ t : ℝ, 0 ≤ t →
          P {ω | t < |Real.log (s06_fieldF T ξ α
              (fun k => srcH Hs (fun k => (hH k).continuous) k ω) (srcX ρ Fd n ω) m n (Cs n) lam) -
              ∫ ω', Real.log (s06_fieldF T ξ α
                (fun k => srcH Hs (fun k => (hH k).continuous) k ω') (srcX ρ Fd n ω') m n (Cs n)
                lam) ∂P|} ≤
            ENNReal.ofReal (C * Real.exp
              (-c * t ^ 2 / (1 + Real.log (Rr n) + lam.val ^ 2 + t))) := by
  obtain ⟨H₀, hH₀, hosc⟩ := cell_oscillation_clauses Kn hRosc hSbox hC
  obtain ⟨V₁, hV₁, hq⟩ := convKernelMap_variance Kn ρ
  obtain ⟨V₂, hV₂, hqc⟩ := coarseConvKernel_variance Kn ρ
  have hV : (0 : ℝ) < max V₁ V₂ := lt_of_lt_of_le one_pos (le_max_of_le_left hV₁)
  have hreal := fun n => coordRfT_realization hW Kn (convKernelMap Kn ρ n)
    (srcH Hs (fun k => (hH k).continuous)) (fun k => hH (k : ℝ≥0)) (srcX ρ Fd n)
    (convKernel_version Kn hF ρ n)
  refine network_bernstein_bridged (C := C) (Cent := Cent) (H₀ := H₀) Kn hCW hcI hV stdP Rr hRr
    Cs InFamily hfam (fun _ => coordBasis d) (fun _ => orthonormal_coordBasis)
    (convKernelMap Kn ρ) (fun n x => (hq n x).trans (mul_le_mul_of_nonneg_right
      (le_max_left _ _) (by positivity)))
    (convRf Kn ρ) (fun n => (hreal n).1) (fun n => (hreal n).2.1)
    (fun _ K => coarseBasis d (cutoffScale K))
    (fun _ K => (cellSplit_spec d K Mb).orth_c)
    (fun n K => coarseConvKernel Kn ρ n K)
    (fun n K x => (hqc n K x).trans (mul_le_mul_of_nonneg_right (le_max_right _ _)
      (by positivity)))
    (fun n K => convRcR Kn ρ Mb n K) (fun n K => measurable_convRcR Kn ρ Mb n K)
    (fun n K _ => convRcR_covariant Kn ρ)
    (fun _ K => splitMapG (coarseBasis d (cutoffScale K)) (cellFineBasis d K Mb))
    (fun _ K _ => measurePreserving_splitMapG (cellSplit_spec d K Mb))
    (fun n K _ => convRf_eq_convRcR Kn ρ Mb n K)
    hW (srcH Hs (fun k => (hH k).continuous)) (srcX ρ Fd) (fun n => (hreal n).2.2)
    (fun n m T lam _ _ => integrable_logRatio_conv hW Kn hF ρ hH T ξ α m n (Cs n) lam)
    C₀ L₀ haT hξ hH₀ hqo hN hk hqrate hcarm hΘ hDδ hBx.le hAco hEexp ?_
  intro n m T lam K L hT hmn hK hKn hL
  obtain ⟨hGm, hG1, hb1, hG2, hb2⟩ := hosc K Mb (x₀ m T)
  have hcard : (Fintype.card (CellIdx d K Mb) : ℝ) ≤ N * Real.exp (gc * K) := by
    refine (cellIdx_card_le d K Mb).trans ?_
    exact mul_le_mul hNbox (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right hgc (Nat.cast_nonneg K)))
      (Real.exp_pos _).le hN
  have hYs : Measurable (fun p : Coord × Coord => s06_logRatioF T ξ α m n (Cs n) lam
      (convRcR Kn ρ Mb n K p)) :=
    measurable_s06_logRatioF_comp T ξ α m n (Cs n) lam (measurable_convRcR Kn ρ Mb n K)
  have hA := blockAnalytic_of_cellSurgery (H₀ := H₀) hGm
    (fun S => cellCoarseField_hasLaw Kn K Mb (pt K S)) hG1 hb1 hG2 hb2
    (cellSurgery_of_core (conv_YsR_measurable Kn ρ Mb n K T ξ α m (Cs n) lam)
      (conv_YsR_memLp Kn ρ Mb n K T ξ α m (Cs n) lam)
      (core_of_blockData (conv_YsR_sections Kn ρ Mb n K T ξ α m (Cs n) lam)
        (blockData_of_AE (conv_YsR_measurable Kn ρ Mb n K T ξ α m (Cs n) lam)
          (conv_YsR_sections Kn ρ Mb n K T ξ α m (Cs n) lam) hcard hBx hCent hDδ (Cs n).2
          (lt_of_lt_of_le one_pos lam.property) (le_trans zero_le_one (hRr n))
          (hdata n m T lam K L hT hmn hK hKn hL))))
  exact (blockPresentation_split (fun _ : CellIdx d K Mb => stdP)
    (measurePreserving_blockMerge (cellEnum d K Mb)) hYs hA).congr_mean
    (integral_logRatio_convRcR Kn ρ Mb n K T ξ α m (Cs n) lam)

end PositiveQMetric

#print axioms PositiveQMetric.network_bernstein_conv_cellAE
