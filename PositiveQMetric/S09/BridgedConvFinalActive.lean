import PositiveQMetric.S09.BridgedConvActive

/-!
# Proposition 9.3 for the convolution objective from the per-ε data at active cells (bridged)
-/

noncomputable section

open MeasureTheory ProbabilityTheory
open GaussianLQG GaussianLQG.GaussLp
open PositiveQMetric.Bridges
open scoped NNReal

namespace PositiveQMetric

variable {d : ℕ} [NeZero d]

/-- **Proposition 9.3, (9.8), for the convolution objective, from the per-ε data at active cells.** -/
theorem network_bernstein_conv_cellActive (Kn : NoiseKernel d) (ρ : Mollifier d) (Mb : ℕ)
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
    (pt : (K : ℕ) → CellIdx d K Mb → Space d) {Rk Rρ : ℝ}
    (hKr : ∀ v : Space d, Rk ≤ ‖v‖ → Kn.1 v = 0) (hRρ : 0 ≤ Rρ)
    (hρ : tsupport (ρ.1 : Space d → ℝ) ⊆ Metric.closedBall 0 Rρ)
    {C aT k N gc Eexp Θ carm Dδ Bx Cent Aco : ℝ} {qo : ℕ} (C₀ L₀ : ℕ) (hC : 0 < C)
    (haT : 0 < aT) (hξ : 0 < ξ) (hqo : 1 ≤ qo) (hN : 0 ≤ N) (hk : 0 ≤ k)
    (hqrate : gc / (qo : ℝ) ≤ gaussianTruncationRate aT ξ / 4)
    (hcarm : 0 < carm) (hΘ : 0 ≤ Θ) (hDδ : 0 < Dδ) (hBx : 0 < Bx) (hAco : 1 ≤ Aco)
    (hEexp : 0 ≤ Eexp) (hCent : 0 < Cent) (hNbox : (1 + (2 * Mb + 3 : ℝ) ^ d) ≤ N)
    (hgc : (d : ℝ) * Real.log 2 ≤ gc)
    (hdata : ∀ n m T (lam : NetworkPenaltyParameter) (K L : ℕ), InFamily m T →
      m ≤ n → m + C₀ ≤ K → K ≤ n → L₀ ≤ L →
      S09ConvBlockDataActive Kn ρ Mb n K T α (Cs n) lam Rk Rρ
        (coarseBufferOsc (cellCoarseField Kn K Mb) (x₀ m T) Sbox Rosc K)
        (fun S => cellCoarseField Kn K Mb (pt K S))
        (Rr n) (1 + Real.log (Rr n)) m L C aT ξ k Eexp Θ carm Dδ Bx Cent Aco qo) :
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
  refine network_bernstein_conv_cellAE (C := C) (Cent := Cent) Kn ρ Mb hCW hcI Cs Rr hRr InFamily
    hfam hW hF hH x₀ hSbox hRosc pt C₀ L₀ hC haT hξ hqo hN hk hqrate hcarm hΘ hDδ hBx hAco hEexp
    hCent hNbox hgc ?_
  intro n m T lam K L hT hmn hK hKn hL
  exact blockDataAE_of_convActive Kn hKr ρ hRρ hρ (by omega) T ξ α (Cs n) lam
    (le_trans zero_le_one (hRr n)) (hdata n m T lam K L hT hmn hK hKn hL)

end PositiveQMetric

#print axioms PositiveQMetric.network_bernstein_conv_cellActive
