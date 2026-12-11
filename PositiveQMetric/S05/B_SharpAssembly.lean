import PositiveQMetric.S05.CrossingTail
import PositiveQMetric.S05.ShellSimultaneous
import PositiveQMetric.S05.B_Discharges
import PositiveQMetric.S05.B_ShellOscillation
import PositiveQMetric.S05.B_CoarseInfimum
import PositiveQMetric.Bridges.F0.S05

/-!
# Lemma 5.2 for the actual sharp field, with no input (second prover)

SV-05.5 (the inverse crossing tail (5.5)), SV-05.6 (all inverse moments) and SV-05.7
((5.6), simultaneous shell charges and polynomial-tube oscillations), paper text
lines 1224–1266 (PDF pp. 23–24), for the ACTUAL sharp model of §2:

* `Hs t` are continuous versions of the sharp field `H_t` of (2.1) on a white noise `W`
  (F-0's `IsSharpVersion`, every real `t ≥ 0`), `X_n = H_n` (`Bridges.natSharp`),
  coarse field `G_(ℓ,n) = H_ℓ`, fine field `F_(ℓ,n) = H_n - H_ℓ`, kernel range `R_K`.

The first prover's theorems `crossing_inverse_tail`, `crossing_inverse_moment` and
`simultaneous_shell_lower` take four §2/§4 inputs; here all four are discharged:

* `FineSplitInput` — `Bridges.FineSplitInput_holds_sharp` (F-0 bridge);
* `FiniteCutoffDistanceInput` — `finiteCutoffDistanceInput_holds` (S04, SV-04.1);
* `CoarseInfimumTailInput` — `coarseInfimumTail_sharp` (E-21, Lemmas 2.4–2.5);
* `CoarseShellOscillationInput` — `coarseShellOscillation_sharp` (E-21, (2.14)),
  for polynomial neighbourhoods `Tpoly k x ⊆ cbox x (Rt (1+k)^At 2^-k)`.

So in the sharp model these three steps are PROVED outright; only the source's
choice of parameters (`R`, `p₀`, `θ`, `M`, shell radii) appears as hypotheses.
-/

set_option autoImplicit false
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology
open HigherDimLFPP HigherDimLFPP.Perc HigherDimLQGMetric.DGZ
open HigherDimLFPP.DGZ (latPt cbox obox)
open scoped ENNReal NNReal

namespace PositiveQMetric

variable {d : ℕ} {Ω : Type} [MeasurableSpace Ω]

/-- The sharp field at the integer cutoffs, as the shared `C(ℝ^d,ℝ)`-valued field. -/
abbrev sharpX {P : Measure Ω} {W : WhiteNoiseIndex d → Ω → ℝ} {K : NoiseKernel d}
    {Hs : ℝ≥0 → Space d → Ω → ℝ} (hH : ∀ k, IsSharpVersion P W K k (Hs k)) :
    ℕ → Ω → C(Space d, ℝ) :=
  Bridges.natSharp Hs fun k => (hH k).continuous

theorem sharpX_isSharpVersion {P : Measure Ω} {W : WhiteNoiseIndex d → Ω → ℝ}
    {K : NoiseKernel d} {Hs : ℝ≥0 → Space d → Ω → ℝ}
    (hH : ∀ k, IsSharpVersion P W K k (Hs k)) (k : ℕ) :
    IsSharpVersion P W K (k : ℝ≥0) (fun x ω => sharpX hH k ω x) :=
  hH (k : ℝ≥0)

theorem measurable_sharpX {P : Measure Ω} {W : WhiteNoiseIndex d → Ω → ℝ}
    {K : NoiseKernel d} {Hs : ℝ≥0 → Space d → Ω → ℝ}
    (hH : ∀ k, IsSharpVersion P W K k (Hs k)) (n : ℕ) : Measurable (sharpX hH n) :=
  Bridges.measurable_sourceSharp (fun k => (hH k).continuous) (fun k => (hH k).measurable) _

theorem B_isBounded_obox (c : Space d) (r : ℝ) : Bornology.IsBounded (obox c r) := by
  rw [Metric.isBounded_iff_subset_closedBall c]
  refine ⟨Real.sqrt d * |r|, fun z hz => ?_⟩
  rw [Metric.mem_closedBall, dist_eq_norm, EuclideanSpace.norm_eq]
  calc Real.sqrt (∑ i, ‖(z - c) i‖ ^ 2) ≤ Real.sqrt (∑ _i : Fin d, |r| ^ 2) := by
        apply Real.sqrt_le_sqrt
        apply Finset.sum_le_sum
        intro i _
        rw [PiLp.sub_apply, Real.norm_eq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) ((hz i).le.trans (le_abs_self r)) 2
    _ = Real.sqrt d * |r| := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          Real.sqrt_mul (Nat.cast_nonneg d), Real.sqrt_sq (abs_nonneg r)]

/-- **SV-05.5, (5.5), sharp model, no input.** -/
theorem crossing_inverse_tail_sharp [NeZero d] (P : Measure Ω) [IsProbabilityMeasure P]
    {W : WhiteNoiseIndex d → Ω → ℝ} (hW : IsWhiteNoise P W) (K : NoiseKernel d)
    {Hs : ℝ≥0 → Space d → Ω → ℝ} (hH : ∀ k, IsSharpVersion P W K k (Hs k))
    {R_K : ℝ} (hK : ∀ v, R_K ≤ ‖v‖ → K.1 v = 0)
    {xi : ℝ} (hxi : 0 < xi) {R : ℕ} (hR : 0 < R) {p₀ : ℝ} (hp₀ : 0 < p₀) (hp₁ : p₀ < 1)
    {theta : ℝ≥0∞} (htheta : theta ≤ 1) (hcount : (3 : ℝ≥0∞) ^ d * theta ≤ 2⁻¹)
    (hsmall : ENNReal.ofReal p₀ ≤ theta ^ ((⌈2 * (2 * (R : ℝ) + R_K)⌉₊ + 1) ^ d))
    {M : ℕ} (hM : 1 ≤ M)
    (z : Space d) {ρi ρo : ℝ} (hρi : 0 ≤ ρi) (hρ : ρi < ρo)
    (hA : cbox z ρo ⊆ obox (0 : Space d) M) (chiA eta : ℝ) :
    ∃ CA : ℝ, 0 < CA ∧ ∃ cA : ℝ, 0 < cA ∧ ∃ tA : ℝ, 2 ≤ tA ∧
      ∀ n : ℕ, ∀ t : ℝ, tA ≤ t →
        P.real {ω | acrossDist xi (sharpX hH n ω) z ρo ρi <
            Real.exp (-t) * crossingEnvelope (lowCrossingQuantile P (sharpX hH) xi p₀ R)
              (chiA - eta) n} ≤
          CA * Real.exp (-cA * t ^ 2 / Real.log (t + 2)) :=
  crossing_inverse_tail (Nat.pos_of_ne_zero (NeZero.ne d)) P hW (sharpX hH)
    (measurable_sharpX hH) (fun ℓ _ => sharpX hH ℓ)
    (Bridges.natSharpFine Hs fun k => (hH k).continuous)
    (Bridges.FineSplitInput_holds_sharp hW K hH hK) (finiteCutoffDistanceInput_holds d)
    hxi hR hp₀ hp₁ htheta hcount hsmall hM
    (coarseInfimumTail_sharp hW K (sharpX hH) (sharpX_isSharpVersion hH) _
      (B_isBounded_obox 0 M))
    z hρi hρ hA chiA eta

/-- **SV-05.6, all inverse moments, sharp model, no input.** -/
theorem crossing_inverse_moment_sharp [NeZero d] (P : Measure Ω) [IsProbabilityMeasure P]
    {W : WhiteNoiseIndex d → Ω → ℝ} (hW : IsWhiteNoise P W) (K : NoiseKernel d)
    {Hs : ℝ≥0 → Space d → Ω → ℝ} (hH : ∀ k, IsSharpVersion P W K k (Hs k))
    {R_K : ℝ} (hK : ∀ v, R_K ≤ ‖v‖ → K.1 v = 0)
    {xi : ℝ} (hxi : 0 < xi) {R : ℕ} (hR : 0 < R) {p₀ : ℝ} (hp₀ : 0 < p₀) (hp₁ : p₀ < 1)
    {theta : ℝ≥0∞} (htheta : theta ≤ 1) (hcount : (3 : ℝ≥0∞) ^ d * theta ≤ 2⁻¹)
    (hsmall : ENNReal.ofReal p₀ ≤ theta ^ ((⌈2 * (2 * (R : ℝ) + R_K)⌉₊ + 1) ^ d))
    {M : ℕ} (hM : 1 ≤ M)
    (z : Space d) {ρi ρo : ℝ} (hρi : 0 ≤ ρi) (hρ : ρi < ρo)
    (hA : cbox z ρo ⊆ obox (0 : Space d) M) (chiA eta : ℝ) {s : ℝ} (hs : 0 < s) :
    ∃ Mmom : ℝ, 0 < Mmom ∧ ∀ n : ℕ,
      Integrable (fun ω => (crossingEnvelope (lowCrossingQuantile P (sharpX hH) xi p₀ R)
        (chiA - eta) n / acrossDist xi (sharpX hH n ω) z ρo ρi) ^ s) P ∧
      (∫ ω, (crossingEnvelope (lowCrossingQuantile P (sharpX hH) xi p₀ R) (chiA - eta) n /
        acrossDist xi (sharpX hH n ω) z ρo ρi) ^ s ∂P) ≤ Mmom :=
  crossing_inverse_moment (Nat.pos_of_ne_zero (NeZero.ne d)) P hW (sharpX hH)
    (measurable_sharpX hH) (fun ℓ _ => sharpX hH ℓ)
    (Bridges.natSharpFine Hs fun k => (hH k).continuous)
    (Bridges.FineSplitInput_holds_sharp hW K hH hK) (finiteCutoffDistanceInput_holds d)
    hxi hR hp₀ hp₁ htheta hcount hsmall hM
    (coarseInfimumTail_sharp hW K (sharpX hH) (sharpX_isSharpVersion hH) _
      (B_isBounded_obox 0 M))
    z hρi hρ hA chiA eta hs

/-- **SV-05.7, (5.6) and the simultaneous assertion of Lemma 5.2, sharp model, no
input.** The polynomial neighbourhoods are any `Tpoly k x ⊆ cbox x (Rt (1+k)^At 2^-k)`. -/
theorem simultaneous_shell_lower_sharp [NeZero d] (P : Measure Ω) [IsProbabilityMeasure P]
    {W : WhiteNoiseIndex d → Ω → ℝ} (hW : IsWhiteNoise P W) (K : NoiseKernel d)
    {Hs : ℝ≥0 → Space d → Ω → ℝ} (hH : ∀ k, IsSharpVersion P W K k (Hs k))
    {R_K : ℝ} (hK : ∀ v, R_K ≤ ‖v‖ → K.1 v = 0)
    {xi : ℝ} (hxi : 0 < xi) {R : ℕ} (hR : 0 < R) {p₀ : ℝ} (hp₀ : 0 < p₀) (hp₁ : p₀ < 1)
    {theta : ℝ≥0∞} (htheta : theta ≤ 1) (hcount : (3 : ℝ≥0∞) ^ d * theta ≤ 2⁻¹)
    (hsmall : ENNReal.ofReal p₀ ≤ theta ^ ((⌈2 * (2 * (R : ℝ) + R_K)⌉₊ + 1) ^ d))
    {M : ℕ} (hM : 1 ≤ M)
    {a₁ a₂ κ : ℝ} (ha₁ : 0 ≤ a₁) (hκ : 0 < κ) (hgap : a₁ + κ < a₂ - κ)
    (hA : cbox (0 : Space d) (a₂ - κ) ⊆ obox (0 : Space d) M)
    (Kc : Set (Space d)) {RK : ℝ} (hRK : 0 ≤ RK) (hKc : Kc ⊆ cbox (0 : Space d) RK)
    {Rt At : ℝ} (hRt : 0 ≤ Rt) (hAt : 0 ≤ At) (Tpoly : ℕ → Space d → Set (Space d))
    (hT : ∀ k x, Tpoly k x ⊆ cbox x (Rt * (1 + (k : ℝ)) ^ At * rscale k))
    (Qa : ℝ) {delta : ℝ} (hdelta : 0 < delta) :
    ∃ eta0 : ℝ, 0 < eta0 ∧ ∀ eta : ℝ, 0 < eta → eta ≤ eta0 →
      ∃ err : ℕ → ℝ, (∀ m, 0 ≤ err m) ∧ Tendsto err atTop (𝓝 0) ∧ ∀ m n : ℕ, m ≤ n →
        ∃ Gev : Set Ω, MeasurableSet Gev ∧ 1 - err m ≤ P.real Gev ∧
          ∀ ω ∈ Gev, ∀ k : ℕ, m ≤ k → k ≤ n →
            ShellChargeBound (weightedDistanceIn xi (sharpX hH n ω) univ) Kc a₁ a₂ k
              (fun x => crossingEnvelope (lowCrossingQuantile P (sharpX hH) xi p₀ R)
                  (1 - xi * Qa - eta) n *
                Real.exp (-(xi * Qa + delta) * k * Real.log 2) *
                  Real.exp (xi * sharpX hH k ω x)) ∧
            ∀ x ∈ Kc, ∀ y ∈ Tpoly k x, |sharpX hH k ω y - sharpX hH k ω x| ≤ delta * k :=
  simultaneous_shell_lower (Nat.pos_of_ne_zero (NeZero.ne d)) P hW (sharpX hH)
    (measurable_sharpX hH) (fun ℓ _ => sharpX hH ℓ)
    (Bridges.natSharpFine Hs fun k => (hH k).continuous)
    (Bridges.FineSplitInput_holds_sharp hW K hH hK) (finiteCutoffDistanceInput_holds d)
    hxi hR hp₀ hp₁ htheta hcount hsmall hM
    (coarseInfimumTail_sharp hW K (sharpX hH) (sharpX_isSharpVersion hH) _
      (B_isBounded_obox 0 M))
    ha₁ hκ hgap hA (fun k x ω => sharpX hH k ω x) Kc hRK hKc Tpoly
    (coarseShellOscillation_sharp hW K (sharpX hH) (sharpX_isSharpVersion hH) Kc hRK hKc
      (by linarith) hRt hAt Tpoly hT)
    Qa hdelta

end PositiveQMetric

#print axioms PositiveQMetric.crossing_inverse_tail_sharp
#print axioms PositiveQMetric.crossing_inverse_moment_sharp
#print axioms PositiveQMetric.simultaneous_shell_lower_sharp
