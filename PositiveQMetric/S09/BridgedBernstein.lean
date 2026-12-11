import PositiveQMetric.S09.VarianceAssembly
import PositiveQMetric.S09.B_22S06
import PositiveQMetric.S09.BridgedInputs
import PositiveQMetric.S09.BridgedIntegrability

/-!
# Proposition 9.3 on the paper's probability space (PR-SV-09, bridged)

Paper Proposition 9.3, (9.8), (9.15), PDF pp. 35–36, text lines 1877–1967.

The second prover's `network_bernstein_of_whiteNoise` (`B_22S06.lean`) proves (9.8) for the
literal `log Fₙ,ₘ,λ` of the fields on any space `(Ω, P)` carrying a white noise `W`, with the
Lemma 6.1 energies discharged from SV-06.11. Its one §9 premise is the SV-09.20 export
`S09FineVarianceInput` on the fine law `μF`. This file supplies that premise from this packet's
`fineVarianceInput_of_block_structure` (SV-09.10–SV-09.20 composed) and
`S09FineVarianceInput.of_pullback`:

* `S09BlockPresentation` is the per-block data of SV-09.1 and SV-09.7–SV-09.19 for one
  coarse-averaged functional `g` on `μF`: a fine space carrying the independent fine block
  coordinates `Z` with independent copies `Z'` (Efron–Stein data), a measure-preserving map onto
  `μF` along which `g` is the coarse average of a functional `Y` of the blocks, and, for every
  near-minimizer error, the pointwise per-block bounds produced by `network_refresh_log_increment_le`,
  `core_ratio_min_le`, `sum_core_ratio_le`, `sectionPenalty_replacement_posPart_le`, together with the
  ε-independent moment data (SV-09.10, SV-09.14, SV-09.15; Proposition 8.2 × Lemma 5.2 exterior
  moments). Its structural constants are parameters fixed before every cutoff.
* `fineVarianceInput_of_blockPresentation`: the presentation gives `S09FineVarianceInput`.
* `network_bernstein_bridged`: (9.8) on `(Ω, P, W)` from the field realization (as in
  `network_bernstein_of_whiteNoise`), the integrability of `log F`, and the block presentations.

No conclusion of a §9 step is assumed: the presentation is the *input data* of the §9 step
theorems, and every analytic inequality from it to (9.8) is proved.
-/

noncomputable section

open MeasureTheory ProbabilityTheory
open GaussianLQG GaussianLQG.GaussLp
open scoped NNReal

namespace PositiveQMetric

/-- **The per-block presentation of SV-09.20** for a coarse-averaged functional `g` on the fine
law `μF`, with fixed structural constants. See the module docstring; each clause is a hypothesis of
`fineVarianceInput_of_block_structure` (coarse space: the white-noise coordinates `(Coord, stdP)`). -/
def S09BlockPresentation {F : Type} [MeasurableSpace F] (μF : Measure F) (g : F → ℝ)
    (mean R s lam : ℝ) (m K L : ℕ) (Cn C H₀ aT ξ k N gc Eexp Θ carm Dδ Bx Cent Aco : ℝ)
    (q : ℕ) : Prop :=
  Measurable g ∧
  ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
    (ι : Type) (_ : Fintype ι) (_ : DecidableEq ι) (_ : Nonempty ι)
    (E : ι → Type) (_ : ∀ i, MeasurableSpace (E i))
    (Z Z' : ∀ i, Ω → E i) (qmap : Ω → F) (Y : Coord × (∀ i, E i) → ℝ)
    (G : Coord → ℝ) (X : ι → Coord → ℝ) (Fx : ι → Ω → ℝ)
    (Pc : Fin 2 → ι → Coord × Ω → ℝ) (M : Coord × Ω → ℝ),
    -- fine block coordinates and copies (SV-09.1), and the factorization of `g`
    (∀ i, Measurable (Z i)) ∧ (∀ i, Measurable (Z' i)) ∧
    iIndep (LQGMetric.esCopySigma Z Z') P ∧ (∀ i, P.map (Z' i) = P.map (Z i)) ∧
    MeasurePreserving qmap P μF ∧
    (∀ ω, g (qmap ω) = coarseAverage stdP Y (fun i => Z i ω)) ∧
    (∫ p, Y (p.1, fun i => Z i p.2) ∂(stdP.prod P)) = mean ∧
    Measurable Y ∧ MemLp (fun p : Coord × Ω => Y (p.1, fun i => Z i p.2)) 2 (stdP.prod P) ∧
    (∀ x, Integrable (fun h => Y (h, x)) stdP) ∧
    -- coarse oscillation (SV-09.15) and Gaussian centers (SV-09.14)
    Measurable G ∧ (∀ S, HasLaw (X S) (gaussianReal 0 ((K : ℝ) * Real.log 2).toNNReal) stdP) ∧
    Integrable (fun h => Real.exp (C * G h)) stdP ∧
    (∫ h, Real.exp (C * G h) ∂stdP) ≤ H₀ * Real.exp (H₀ * Real.sqrt K) ∧
    Integrable (fun h => Real.exp (2 * C * G h)) stdP ∧
    (∫ h, Real.exp (2 * C * G h) ∂stdP) ≤ H₀ * Real.exp (H₀ * Real.sqrt K) ∧
    -- exterior products (Prop. 8.2 × Lemma 5.2) and block count
    (∀ S, Measurable (Fx S)) ∧ (∀ ω S, 0 ≤ Fx S ω) ∧
    (∀ S, Integrable (fun ω => Fx S ω ^ (2 * q)) P) ∧
    (Fintype.card ι : ℝ) ≤ N * Real.exp (gc * K) ∧
    (∀ S, (∫ ω, Fx S ω ^ (2 * q) ∂P) ≤ Real.exp (Eexp * L)) ∧
    -- penalty coefficients (SV-09.10)
    Integrable (fun p => M p ^ 2) (stdP.prod P) ∧
    (∫ p, M p ^ 2 ∂(stdP.prod P)) ≤ (Aco * ((K : ℝ) + s + L + 1)) ^ 2 ∧
    (∀ p i S, 1 ≤ Pc i S p) ∧ (∀ p i S, Pc i S p ≤ M p) ∧
    -- per-error structure (SV-09.10–SV-09.19)
    ∀ ε : ℝ, 0 < ε → ε ≤ 2 * Cn →
      ∃ (u θ : ι → Coord × Ω → ℝ) (xf d : Fin 2 → ι → Coord × Ω → ℝ),
        (∀ S, Measurable (u S)) ∧ (∀ S p, 0 ≤ u S p) ∧
        (∀ S h ω, u S (h, ω) ≤ (k * R * Fx S ω) *
          (Real.exp (C * G h) * min 1 ((2 : ℝ) ^ (-aT * (K : ℝ)) * Real.exp (ξ * X S h)))) ∧
        (∀ h ω, ∑ S, u S (h, ω) ≤
          k * R * (Finset.univ.sup' Finset.univ_nonempty fun T => Fx T ω) *
            Real.exp (C * G h)) ∧
        (∀ S, Measurable (θ S)) ∧ (∀ p S, 0 ≤ θ S p) ∧ (∀ p, ∑ S, θ S p ≤ Θ) ∧
        (∀ i S, Measurable (d i S)) ∧
        (∀ S ω, Integrable (fun h => d 0 S (h, ω) + d 1 S (h, ω)) stdP) ∧
        (∀ p i S, 0 ≤ xf i S p) ∧ (∀ p i S, xf i S p ≤ Dδ * (2 : ℝ) ^ ((m : ℝ) - K)) ∧
        (∀ p i, ∑ S, xf i S p ≤ Bx) ∧ (∀ p i S, 0 ≤ d i S p) ∧
        (∀ p i S, xf i S p = 0 → d i S p = 0) ∧
        (∀ p i S, 0 < xf i S p → d i S p ≤ Cent * xf i S p *
          (Pc i S p + Real.log (Dδ * (2 : ℝ) ^ ((m : ℝ) - K) / xf i S p))) ∧
        (∀ S h ω, max (Y (h, Function.update (fun j => Z j ω) S (Z' S ω)) -
          Y (h, fun j => Z j ω)) 0 ≤
            u S (h, ω) + (R * (2 : ℝ) ^ (-carm * L)) * Real.exp (C * G h) * θ S (h, ω) +
              lam * (d 0 S (h, ω) + d 1 S (h, ω)) + Real.log (1 + ε / (2 * Cn)))

/-- The SV-09.20 export from a block presentation. -/
theorem fineVarianceInput_of_blockPresentation {F : Type} [MeasurableSpace F]
    {μF : Measure F} {g : F → ℝ} {mean R s lam : ℝ} {m K L : ℕ}
    {Cn C H₀ aT ξ k N gc Eexp Θ carm Dδ Bx Cent Aco : ℝ} {q : ℕ}
    (hCn : 0 < Cn) (hR : 0 ≤ R) (hlam : 0 ≤ lam) (hKs : 1 ≤ (K : ℝ) + s + L + 1)
    (haT : 0 < aT) (hξ : 0 < ξ) (hH₀ : 0 ≤ H₀) (hq : 1 ≤ q) (hN : 0 ≤ N) (hk : 0 ≤ k)
    (hqrate : gc / (q : ℝ) ≤ gaussianTruncationRate aT ξ / 4)
    (hcarm : 0 < carm) (hΘ : 0 ≤ Θ) (hDδ : 0 < Dδ) (hBx : 0 ≤ Bx) (hAco : 1 ≤ Aco)
    (h : S09BlockPresentation μF g mean R s lam m K L Cn C H₀ aT ξ k N gc Eexp Θ carm Dδ Bx
      Cent Aco q) :
    S09FineVarianceInput μF g mean R s lam m K L
      (4 * ((k * (Real.sqrt H₀ * Real.sqrt 2 + H₀)) ^ 2 * N ^ ((q : ℝ)⁻¹) + Θ ^ 2 * H₀ +
        64 * Cent ^ 2 * Bx * Dδ * Aco ^ 2))
      (gaussianTruncationRate aT ξ / 4) (2 * carm * Real.log 2) (Eexp * (q : ℝ)⁻¹)
      (H₀ / 2 + H₀) H₀ := by
  obtain ⟨hgm, Ω, _, P, _, ι, _, _, _, E, _, Z, Z', qmap, Y, G, X, Fx, Pc, M,
    hZ, hZ', hind, hlaw, hqmp, hfac, hmean, hYm, hY, hsec, hG, hX, hG1, hosc1, hG2, hosc2,
    hFm, hF0, hFq, hcard, hmoment, hM2, hMmom, hP1, hPM, hstruct⟩ := h
  have hP := fineVarianceInput_of_block_structure stdP P hZ hZ' hind hlaw hYm hY hsec hCn hR
    hlam hKs G hG X haT hξ hH₀ hX hG1 hosc1 hG2 hosc2 Fx q hq hN hk hqrate hFm hF0 hFq hcard
    hmoment hcarm hΘ Pc M hDδ hBx hAco hM2 hMmom hP1 hPM hstruct
  rw [hmean] at hP
  have hcomp : (fun ω => coarseAverage stdP Y (fun i => Z i ω)) = g ∘ qmap := by
    funext ω
    exact (hfac ω).symm
  rw [hcomp] at hP
  exact S09FineVarianceInput.of_pullback hgm hqmp hP

/-- **Proposition 9.3, (9.8), on the paper's probability space, bridged.** For a white noise
`W` on `(Ω, P)` whose fields are almost surely the coordinate realization `Rf n` (as in
`S02CoordinateRealizationInput`), with the coarse × fine split `Rc, split` of SV-09.1, the
integrability of `log F` (SV-09.6), and, for every admissible `n, m, T, λ, K, L`, a block
presentation (`S09BlockPresentation`) of the literal coarse-averaged `log(F/Cₙ)` with structural
constants fixed before all cutoffs: there are `C, c, κ₀ > 0` with
`P(|log Fₙ,ₘ,λ − E log Fₙ,ₘ,λ| > t) ≤ C exp(−c t²/(1 + log Rₙ + λ² + t))` for every
`m ≤ n`, `m ≤ κ₀(1 + log Rₙ)`, `λ ≥ 1`, target in the family and `t ≥ 0`.
The Lemma 6.1 energies are proved (SV-06.11, via `network_bernstein_of_whiteNoise`), and the
variance bound (9.15) is proved from the presentations (`fineVarianceInput_of_blockPresentation`). -/
theorem network_bernstein_bridged
    {d : ℕ} (Kn : NoiseKernel d) {CW cI V ξ α : ℝ}
    (hCW : 0 ≤ CW) (hcI : 0 < cI) (hV : 0 < V)
    {F : Type} [MeasurableSpace F] (μF : Measure F) [IsProbabilityMeasure μF]
    (R : ℕ → ℝ) (hR : ∀ n, 1 ≤ R n) (Cs : ℕ → Scale)
    (InFamily : ℕ → NetworkGeometry d → Prop)
    (hfam : ∀ m T, InFamily m T →
      (∀ i, ∀ x ∈ T.target i, ‖x - T.center i‖ ≤ CW * (2 : ℝ) ^ (-(m : ℝ))) ∧
      (∀ i, cI * (2 : ℝ) ^ (-(m : ℝ)) ≤ T.right i - T.left i))
    (v : ℕ → ℕ → WhiteNoiseIndex d) (hv : ∀ n, Orthonormal ℝ (v n))
    (q : ℕ → C(Space d, WhiteNoiseIndex d))
    (hq : ∀ n x, ‖q n x‖ ^ 2 ≤ V * ((n : ℝ) + 1))
    (Rf : ℕ → Coord → (ℕ → C(Space d, ℝ)) × C(Space d, ℝ))
    (hRfm : ∀ n, Measurable (Rf n))
    (hRf : ∀ n, S06CoordinateCovariant Kn (q n) (v n) (Rf n))
    (vc : ℕ → ℕ → ℕ → WhiteNoiseIndex d) (hvc : ∀ n k, Orthonormal ℝ (vc n k))
    (qc : ℕ → ℕ → C(Space d, WhiteNoiseIndex d))
    (hqc : ∀ n k x, ‖qc n k x‖ ^ 2 ≤ V * ((k : ℝ) + 1))
    (Rc : ℕ → ℕ → Coord × F → (ℕ → C(Space d, ℝ)) × C(Space d, ℝ))
    (hRcm : ∀ n k, Measurable (Rc n k))
    (hRc : ∀ n k, k ≤ n →
      ∀ᵐ f ∂μF, S06CoordinateCovariant Kn (qc n k) (vc n k) (fun y => Rc n k (y, f)))
    (split : ℕ → ℕ → Coord → Coord × F)
    (hsp : ∀ n k, k ≤ n → MeasurePreserving (split n k) stdP (stdP.prod μF))
    (hsplit : ∀ n k, k ≤ n → Rf n =ᵐ[stdP] fun y => Rc n k (split n k y))
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {W : WhiteNoiseIndex d → Ω → ℝ} (hW : IsWhiteNoise P W)
    (H : ℕ → Ω → C(Space d, ℝ)) (X : ℕ → Ω → C(Space d, ℝ))
    (hHX : ∀ n, ∀ᵐ ω ∂P, ((fun k => H k ω), X n ω) = Rf n (fun i => W (v n i) ω))
    (hYi : ∀ n m T (lam : NetworkPenaltyParameter), InFamily m T → m ≤ n →
      Integrable (fun ω => s06_logRatioF T ξ α m n (Cs n) lam ((fun k => H k ω), X n ω)) P)
    {C H₀ aT k N gc Eexp Θ carm Dδ Bx Cent Aco : ℝ} {qo : ℕ} (C₀ L₀ : ℕ)
    (haT : 0 < aT) (hξ : 0 < ξ) (hH₀ : 0 ≤ H₀) (hqo : 1 ≤ qo) (hN : 0 ≤ N) (hk : 0 ≤ k)
    (hqrate : gc / (qo : ℝ) ≤ gaussianTruncationRate aT ξ / 4)
    (hcarm : 0 < carm) (hΘ : 0 ≤ Θ) (hDδ : 0 < Dδ) (hBx : 0 ≤ Bx) (hAco : 1 ≤ Aco)
    (hEexp : 0 ≤ Eexp)
    (hblocks : ∀ n m T (lam : NetworkPenaltyParameter) (K L : ℕ), InFamily m T →
      m ≤ n → m + C₀ ≤ K → K ≤ n → L₀ ≤ L →
      S09BlockPresentation μF
        (coarseAverage stdP (fun p => s06_logRatioF T ξ α m n (Cs n) lam (Rc n K p)))
        (∫ y, s06_logRatioF T ξ α m n (Cs n) lam (Rf n y) ∂stdP)
        (R n) (1 + Real.log (R n)) lam.val m K L (Cs n).val C H₀ aT ξ k N gc Eexp Θ carm
        Dδ Bx Cent Aco qo) :
    ∃ C c κ₀ : ℝ, 0 < C ∧ 0 < c ∧ 0 < κ₀ ∧
      ∀ (n m : ℕ) (T : NetworkGeometry d) (lam : NetworkPenaltyParameter),
        InFamily m T → m ≤ n → (m : ℝ) ≤ κ₀ * (1 + Real.log (R n)) →
        ∀ t : ℝ, 0 ≤ t →
          P {ω | t < |Real.log (s06_fieldF T ξ α (fun k => H k ω) (X n ω) m n (Cs n) lam) -
              ∫ ω', Real.log (s06_fieldF T ξ α (fun k => H k ω') (X n ω') m n (Cs n) lam) ∂P|} ≤
            ENNReal.ofReal (C * Real.exp
              (-c * t ^ 2 / (1 + Real.log (R n) + lam.val ^ 2 + t))) := by
  have hrate := gaussianTruncationRate_pos haT hξ
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  set Cv : ℝ := 4 * ((k * (Real.sqrt H₀ * Real.sqrt 2 + H₀)) ^ 2 * N ^ ((qo : ℝ)⁻¹) +
    Θ ^ 2 * H₀ + 64 * Cent ^ 2 * Bx * Dδ * Aco ^ 2) with hCvdef
  have hCv : 0 ≤ Cv := by rw [hCvdef]; positivity
  have ha₁ : 0 < gaussianTruncationRate aT ξ / 4 := by positivity
  have ha₂ : 0 < 2 * carm * Real.log 2 := by positivity
  have hC₁ : 0 ≤ Eexp * (qo : ℝ)⁻¹ := by positivity
  have hC₂ : 0 ≤ H₀ / 2 + H₀ := by positivity
  have hvar : ∀ n m T (lam : NetworkPenaltyParameter) (K L : ℕ), InFamily m T →
      m ≤ n → m + C₀ ≤ K → K ≤ n → L₀ ≤ L →
      S09FineVarianceInput μF
        (coarseAverage stdP (fun p => s06_logRatioF T ξ α m n (Cs n) lam (Rc n K p)))
        (∫ y, s06_logRatioF T ξ α m n (Cs n) lam (Rf n y) ∂stdP)
        (R n) (1 + Real.log (R n)) lam.val m K L Cv (gaussianTruncationRate aT ξ / 4)
        (2 * carm * Real.log 2) (Eexp * (qo : ℝ)⁻¹) (H₀ / 2 + H₀) H₀ := by
    intro n m T lam K L hT hmn hK hKn hL
    have hKs : 1 ≤ (K : ℝ) + (1 + Real.log (R n)) + L + 1 := by
      have := Real.log_nonneg (hR n)
      have := Nat.cast_nonneg (α := ℝ) K
      have := Nat.cast_nonneg (α := ℝ) L
      linarith
    exact fineVarianceInput_of_blockPresentation (Cs n).property
      (le_trans zero_le_one (hR n)) (le_trans zero_le_one lam.property) hKs haT hξ hH₀ hqo hN
      hk hqrate hcarm hΘ hDδ hBx hAco (hblocks n m T lam K L hT hmn hK hKn hL)
  exact network_bernstein_of_whiteNoise Kn hCW hcI hV μF R hR Cs InFamily hfam v hv q hq Rf
    hRfm hRf vc hvc qc hqc Rc hRcm hRc split hsp hsplit hW H X hHX hYi hCv ha₁ ha₂ hC₁ hC₂ hH₀
    C₀ L₀ hvar

/-- **Proposition 9.3 for the sharp model, bridged.** As `network_bernstein_bridged`, for the
sharp fields (`Xₙ = Hₙ`, each `H_j` a continuous band version on `(2^{-j}, 1)` of the white noise
`W`, as F-0's `IsSharpVersion`). The integrability of `log F` (SV-09.6) is now proved
(`integrable_s06_logRatioF_sharp`, from E-21's Lemma 2.5(1)), so the remaining hypotheses are the
coordinate realization and coarse × fine split (§2 / SV-09.1) and the block presentations. -/
theorem network_bernstein_bridged_sharp
    {d : ℕ} [NeZero d] (Kn : NoiseKernel d) {CW cI V ξ α : ℝ}
    (hCW : 0 ≤ CW) (hcI : 0 < cI) (hV : 0 < V)
    {F : Type} [MeasurableSpace F] (μF : Measure F) [IsProbabilityMeasure μF]
    (R : ℕ → ℝ) (hR : ∀ n, 1 ≤ R n) (Cs : ℕ → Scale)
    (InFamily : ℕ → NetworkGeometry d → Prop)
    (hfam : ∀ m T, InFamily m T →
      (∀ i, ∀ x ∈ T.target i, ‖x - T.center i‖ ≤ CW * (2 : ℝ) ^ (-(m : ℝ))) ∧
      (∀ i, cI * (2 : ℝ) ^ (-(m : ℝ)) ≤ T.right i - T.left i))
    (v : ℕ → ℕ → WhiteNoiseIndex d) (hv : ∀ n, Orthonormal ℝ (v n))
    (q : ℕ → C(Space d, WhiteNoiseIndex d))
    (hq : ∀ n x, ‖q n x‖ ^ 2 ≤ V * ((n : ℝ) + 1))
    (Rf : ℕ → Coord → (ℕ → C(Space d, ℝ)) × C(Space d, ℝ))
    (hRfm : ∀ n, Measurable (Rf n))
    (hRf : ∀ n, S06CoordinateCovariant Kn (q n) (v n) (Rf n))
    (vc : ℕ → ℕ → ℕ → WhiteNoiseIndex d) (hvc : ∀ n k, Orthonormal ℝ (vc n k))
    (qc : ℕ → ℕ → C(Space d, WhiteNoiseIndex d))
    (hqc : ∀ n k x, ‖qc n k x‖ ^ 2 ≤ V * ((k : ℝ) + 1))
    (Rc : ℕ → ℕ → Coord × F → (ℕ → C(Space d, ℝ)) × C(Space d, ℝ))
    (hRcm : ∀ n k, Measurable (Rc n k))
    (hRc : ∀ n k, k ≤ n →
      ∀ᵐ f ∂μF, S06CoordinateCovariant Kn (qc n k) (vc n k) (fun y => Rc n k (y, f)))
    (split : ℕ → ℕ → Coord → Coord × F)
    (hsp : ∀ n k, k ≤ n → MeasurePreserving (split n k) stdP (stdP.prod μF))
    (hsplit : ∀ n k, k ≤ n → Rf n =ᵐ[stdP] fun y => Rc n k (split n k y))
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {W : WhiteNoiseIndex d → Ω → ℝ} (hW : IsWhiteNoise P W)
    (H : ℕ → Ω → C(Space d, ℝ))
    (hband : ∀ j : ℕ,
      HigherDimLFPP.IsBandVersion P W Kn.1 ((2 : ℝ) ^ (-(j : ℝ))) 1 (fun x ω => H j ω x))
    (hHX : ∀ n, ∀ᵐ ω ∂P, ((fun k => H k ω), H n ω) = Rf n (fun i => W (v n i) ω))
    {C H₀ aT k N gc Eexp Θ carm Dδ Bx Cent Aco : ℝ} {qo : ℕ} (C₀ L₀ : ℕ)
    (haT : 0 < aT) (hξ : 0 < ξ) (hH₀ : 0 ≤ H₀) (hqo : 1 ≤ qo) (hN : 0 ≤ N) (hk : 0 ≤ k)
    (hqrate : gc / (qo : ℝ) ≤ gaussianTruncationRate aT ξ / 4)
    (hcarm : 0 < carm) (hΘ : 0 ≤ Θ) (hDδ : 0 < Dδ) (hBx : 0 ≤ Bx) (hAco : 1 ≤ Aco)
    (hEexp : 0 ≤ Eexp)
    (hblocks : ∀ n m T (lam : NetworkPenaltyParameter) (K L : ℕ), InFamily m T →
      m ≤ n → m + C₀ ≤ K → K ≤ n → L₀ ≤ L →
      S09BlockPresentation μF
        (coarseAverage stdP (fun p => s06_logRatioF T ξ α m n (Cs n) lam (Rc n K p)))
        (∫ y, s06_logRatioF T ξ α m n (Cs n) lam (Rf n y) ∂stdP)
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
  have hYi : ∀ n m T (lam : NetworkPenaltyParameter), InFamily m T → m ≤ n →
      Integrable (fun ω => s06_logRatioF T ξ α m n (Cs n) lam ((fun k => H k ω), H n ω)) P := by
    intro n m T lam _ _
    apply integrable_s06_logRatioF_sharp Kn hW hband T ξ α m n (Cs n) lam
    have hcoord : Measurable (fun ω => fun i => W (v n i) ω) :=
      measurable_pi_iff.mpr fun i => hW.measurable _
    have hm := (measurable_s06_logRatioF_comp T ξ α m n (Cs n) lam (hRfm n)).comp hcoord
    refine hm.aestronglyMeasurable.congr ?_
    filter_upwards [hHX n] with ω hω
    simp only [Function.comp_apply]
    rw [hω]
  exact network_bernstein_bridged Kn hCW hcI hV μF R hR Cs InFamily hfam v hv q hq Rf hRfm hRf
    vc hvc qc hqc Rc hRcm hRc split hsp hsplit hW H H hHX hYi C₀ L₀ haT hξ hH₀ hqo hN hk hqrate
    hcarm hΘ hDδ hBx hAco hEexp hblocks

end PositiveQMetric

#print axioms PositiveQMetric.fineVarianceInput_of_blockPresentation
#print axioms PositiveQMetric.network_bernstein_bridged
#print axioms PositiveQMetric.network_bernstein_bridged_sharp
