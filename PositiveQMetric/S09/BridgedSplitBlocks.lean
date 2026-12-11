import PositiveQMetric.S09.BridgedSplitCoarse
import PositiveQMetric.S09.BridgedBlocks
import PositiveQMetric.S09.B_22S06

/-!
# Proposition 9.3 for the actual sharp fields from analytic per-block data (bridged)

The structural part of `S09BlockPresentation` (copies, independence, laws, factorization through the
coarse average, mean) is discharged here for the split of `BridgedSplit.lean`, for any
measure-preserving block decomposition `qf : ∏ᵢ Eᵢ → Coord` of the fine coordinates:

* `S09BlockPresentation.of_comp`: a block presentation of `g ∘ qf` gives one of `g` when `qf` is
  measure preserving;
* `S09BlockPresentation.congr_mean`;
* `blockPresentation_split`: `S09BlockAnalytic` (the analytic clauses, BridgedBlocks.lean) for
  `Ys ∘ (id × qf)` gives the block presentation of the coarse average of `Ys` on the fine coordinates,
  with mean `∫ Ys d(stdP ⊗ stdP)`;
* `integral_logRatio_split`: that mean is the full-field mean `∫ log(F/Cₙ)(coordRf) dstdP`;
* `network_bernstein_actual_blocks`: Proposition 9.3, (9.8), for the actual sharp fields on the
  paper's probability space; remaining hypothesis: for each `(n, m, T, λ, K, L)` in range, a
  measure-preserving block decomposition of the fine noise with the analytic block data
  `S09BlockAnalytic` (SV-09.4–09.19: coarse oscillation, Gaussian centers, exterior products of
  Prop. 8.2 × Lemma 5.2, penalty coefficients, per-error surgery structure).
-/

noncomputable section

open MeasureTheory ProbabilityTheory
open GaussianLQG GaussianLQG.GaussLp
open PositiveQMetric.Bridges
open scoped NNReal

namespace PositiveQMetric

variable {d : ℕ}

/-- **Transport of a block presentation along a measure-preserving map.** -/
theorem S09BlockPresentation.of_comp {F F' : Type} [MeasurableSpace F] [MeasurableSpace F']
    {μF : Measure F} {μF' : Measure F'} {qf : F' → F} (hqf : MeasurePreserving qf μF' μF)
    {g : F → ℝ} (hg : Measurable g) {mean R s lam : ℝ} {m K L : ℕ}
    {Cn C H₀ aT ξ k N gc Eexp Θ carm Dδ Bx Cent Aco : ℝ} {q : ℕ}
    (h : S09BlockPresentation μF' (g ∘ qf) mean R s lam m K L Cn C H₀ aT ξ k N gc Eexp Θ carm
      Dδ Bx Cent Aco q) :
    S09BlockPresentation μF g mean R s lam m K L Cn C H₀ aT ξ k N gc Eexp Θ carm Dδ Bx Cent
      Aco q := by
  obtain ⟨-, Ω, hΩ, P, hP, ι, hι, hιd, hιn, E, hE, Z, Z', qmap, Y, G, X, Fx, Pc, M,
    hZ, hZ', hind, hlaw, hqmp, hfac, rest⟩ := h
  exact ⟨hg, Ω, hΩ, P, hP, ι, hι, hιd, hιn, E, hE, Z, Z', qf ∘ qmap, Y, G, X, Fx, Pc, M,
    hZ, hZ', hind, hlaw, hqf.comp hqmp, fun ω => hfac ω, rest⟩

theorem S09BlockPresentation.congr_mean {F : Type} [MeasurableSpace F] {μF : Measure F}
    {g : F → ℝ} {mean mean' R s lam : ℝ} {m K L : ℕ}
    {Cn C H₀ aT ξ k N gc Eexp Θ carm Dδ Bx Cent Aco : ℝ} {q : ℕ}
    (h : S09BlockPresentation μF g mean R s lam m K L Cn C H₀ aT ξ k N gc Eexp Θ carm Dδ Bx Cent
      Aco q) (he : mean = mean') :
    S09BlockPresentation μF g mean' R s lam m K L Cn C H₀ aT ξ k N gc Eexp Θ carm Dδ Bx Cent
      Aco q :=
  he ▸ h

/-- **Block presentation of the split coarse average from analytic block data.** -/
theorem blockPresentation_split {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {E : ι → Type} [∀ i, MeasurableSpace (E i)] (ν : ∀ i, Measure (E i))
    [∀ i, IsProbabilityMeasure (ν i)] {qf : (∀ i, E i) → Coord}
    (hqf : MeasurePreserving qf (Measure.pi ν) stdP)
    {Ys : Coord × Coord → ℝ} (hYs : Measurable Ys) {R s lam : ℝ} {m K L : ℕ}
    {Cn C H₀ aT ξ k N gc Eexp Θ carm Dδ Bx Cent Aco : ℝ} {q : ℕ}
    (h : S09BlockAnalytic ν (fun p => Ys (p.1, qf p.2)) R s lam m K L Cn C H₀ aT ξ k N gc Eexp
      Θ carm Dδ Bx Cent Aco q) :
    S09BlockPresentation stdP (coarseAverage stdP Ys) (∫ p, Ys p ∂(stdP.prod stdP)) R s lam m K L
      Cn C H₀ aT ξ k N gc Eexp Θ carm Dδ Bx Cent Aco q := by
  have hmean : ∫ p, Ys (p.1, qf (fun i => copyZ i p.2)) ∂(stdP.prod (copyLaw ν)) =
      ∫ p, Ys p ∂(stdP.prod stdP) := by
    have hmp : MeasurePreserving (Prod.map id (qf ∘ copyFst (E := E)))
        (stdP.prod (copyLaw ν)) (stdP.prod stdP) :=
      (MeasurePreserving.id stdP).prod (hqf.comp (copySpace_fst_measurePreserving ν))
    rw [← hmp.map_eq, integral_map hmp.measurable.aemeasurable hYs.aestronglyMeasurable]
    rfl
  exact S09BlockPresentation.of_comp hqf (measurable_coarseAverage stdP hYs)
    ((blockPresentation_of_product ν h).congr_mean hmean)

/-- The mean of the split log-ratio is the full-field mean. -/
theorem integral_logRatio_split (Kn : NoiseKernel d) (T : NetworkGeometry d) (ξ α : ℝ)
    (m n : ℕ) (Cs : Scale) (lam : NetworkPenaltyParameter) (K : ℕ) :
    ∫ p, s06_logRatioF T ξ α m n Cs lam (splitRc Kn n K p) ∂(stdP.prod stdP) =
      ∫ y, s06_logRatioF T ξ α m n Cs lam (coordRf Kn n y) ∂stdP := by
  have hmp := measurePreserving_splitMap (d := d) K
  have hm := measurable_s06_logRatioF_comp T ξ α m n Cs lam (measurable_splitRc Kn n K)
  rw [← hmp.map_eq, integral_map hmp.measurable.aemeasurable hm.aestronglyMeasurable]
  refine integral_congr_ae ?_
  filter_upwards [coordRf_eq_splitRc Kn n K] with y hy
  rw [hy]

/-- **Proposition 9.3, (9.8), for the actual sharp fields on the paper's probability space, from
analytic per-block data.** The full-field realization (COORD-1), the coarse × fine split of
SV-09.1, and the structural part of the block presentation are built. Remaining hypothesis: for
each `(n, m, T, λ, K, L)` in range, a measure-preserving block decomposition `qf` of the fine
coordinates with the analytic block data `S09BlockAnalytic`. -/
theorem network_bernstein_actual_blocks [NeZero d] (Kn : NoiseKernel d) {CW cI ξ α : ℝ}
    (hCW : 0 ≤ CW) (hcI : 0 < cI)
    (R : ℕ → ℝ) (hR : ∀ n, 1 ≤ R n) (Cs : ℕ → Scale)
    (InFamily : ℕ → NetworkGeometry d → Prop)
    (hfam : ∀ m T, InFamily m T →
      (∀ i, ∀ x ∈ T.target i, ‖x - T.center i‖ ≤ CW * (2 : ℝ) ^ (-(m : ℝ))) ∧
      (∀ i, cI * (2 : ℝ) ^ (-(m : ℝ)) ≤ T.right i - T.left i))
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {W : WhiteNoiseIndex d → Ω → ℝ} (hW : IsWhiteNoise P W)
    (H : ℕ → Ω → C(Space d, ℝ))
    (hsharp : ∀ k : ℕ, IsSharpVersion P W Kn (k : ℝ≥0) (fun x ω => H k ω x))
    {C H₀ aT k N gc Eexp Θ carm Dδ Bx Cent Aco : ℝ} {qo : ℕ} (C₀ L₀ : ℕ)
    (haT : 0 < aT) (hξ : 0 < ξ) (hH₀ : 0 ≤ H₀) (hqo : 1 ≤ qo) (hN : 0 ≤ N) (hk : 0 ≤ k)
    (hqrate : gc / (qo : ℝ) ≤ gaussianTruncationRate aT ξ / 4)
    (hcarm : 0 < carm) (hΘ : 0 ≤ Θ) (hDδ : 0 < Dδ) (hBx : 0 ≤ Bx) (hAco : 1 ≤ Aco)
    (hEexp : 0 ≤ Eexp)
    (hblocks : ∀ n m T (lam : NetworkPenaltyParameter) (K L : ℕ), InFamily m T →
      m ≤ n → m + C₀ ≤ K → K ≤ n → L₀ ≤ L →
      ∃ (ι : Type) (_ : Fintype ι) (_ : DecidableEq ι) (_ : Nonempty ι)
        (E : ι → Type) (_ : ∀ i, MeasurableSpace (E i)) (ν : ∀ i, Measure (E i))
        (_ : ∀ i, IsProbabilityMeasure (ν i)) (qf : (∀ i, E i) → Coord),
        MeasurePreserving qf (Measure.pi ν) stdP ∧
        S09BlockAnalytic ν
          (fun p => s06_logRatioF T ξ α m n (Cs n) lam (splitRc Kn n K (p.1, qf p.2)))
          (R n) (1 + Real.log (R n)) lam.val m K L (Cs n).val C H₀ aT ξ k N gc Eexp Θ carm
          Dδ Bx Cent Aco qo) :
    ∃ C c κ₀ : ℝ, 0 < C ∧ 0 < c ∧ 0 < κ₀ ∧
      ∀ (n m : ℕ) (T : NetworkGeometry d) (lam : NetworkPenaltyParameter),
        InFamily m T → m ≤ n → (m : ℝ) ≤ κ₀ * (1 + Real.log (R n)) →
        ∀ t : ℝ, 0 ≤ t →
          P {ω | t < |Real.log (s06_fieldF T ξ α (fun k => H k ω) (H n ω) m n (Cs n) lam) -
              ∫ ω', Real.log (s06_fieldF T ξ α (fun k => H k ω') (H n ω') m n (Cs n) lam) ∂P|} ≤
            ENNReal.ofReal (C * Real.exp
              (-c * t ^ 2 / (1 + Real.log (R n) + lam.val ^ 2 + t))) := by
  refine network_bernstein_actual_split (C := C) (Cent := Cent) Kn hCW hcI R hR Cs InFamily hfam
    hW H hsharp C₀ L₀ haT hξ hH₀ hqo hN hk hqrate hcarm hΘ hDδ hBx hAco hEexp ?_
  intro n m T lam K L hT hmn hK hKn hL
  obtain ⟨ι, _, _, _, E, _, ν, _, qf, hqf, hA⟩ := hblocks n m T lam K L hT hmn hK hKn hL
  have hYs := measurable_s06_logRatioF_comp T ξ α m n (Cs n) lam (measurable_splitRc Kn n K)
  exact (blockPresentation_split ν hqf hYs hA).congr_mean
    (integral_logRatio_split Kn T ξ α m n (Cs n) lam K)

end PositiveQMetric

#print axioms PositiveQMetric.S09BlockPresentation.of_comp
#print axioms PositiveQMetric.blockPresentation_split
#print axioms PositiveQMetric.integral_logRatio_split
#print axioms PositiveQMetric.network_bernstein_actual_blocks
