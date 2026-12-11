import PositiveQMetric.Lit.ESFinite
import PositiveQMetric.S09.CoarseAverage
import PositiveQMetric.S09.VarianceLimit

/-!
# Fine-coordinate Efron–Stein and the zero-error limit (SV-09.20)

Blueprint step SV-09.20; paper Proposition 9.3, (9.14)–(9.15), PDF p. 36,
text lines 1941–1956.

The coarse average `g(f) = ∫_H Y(h, f) dμ_H` of the log network objective is a
function of the finitely many independent fine block coordinates `Z_S`.
The proved one-sided Efron–Stein inequality (`Lit.efronStein_finite`, (2.12),
new-minus-old orientation, with an independent copy `Z'`) bounds its variance
by the summed squared positive resampling increments. Positive-part Jensen
(`coarseAverage_refresh_posPart_le`) moves the positive part inside the coarse
integral, where SV-09.19 bounds the increment by `a_S + b_S + c_S + e(ε)`
(core ratio, relative-arm ratio, penalty increments and the near-minimizer
error). The four-term square bound and summation give
`Var g ≤ 4(A + B + C + #blocks · e(ε)²)`, uniformly in `ε`; the block set is
finite and the error is sent to zero **in the variance inequality only**
(`variance_le_of_nearMin_errors`): no limiting network is formed.
-/

noncomputable section

open MeasureTheory ProbabilityTheory

namespace PositiveQMetric

/-- **SV-09.20, square integrability and mean of the coarse average** on the
product of the coarse law and the fine coordinates. -/
theorem coarseAverage_fine_memLp_and_mean
    {H Ω ι : Type*} [MeasurableSpace H] [MeasurableSpace Ω]
    {E : ι → Type*} [∀ i, MeasurableSpace (E i)]
    (μH : Measure H) [IsProbabilityMeasure μH] (P : Measure Ω) [IsProbabilityMeasure P]
    {Z : ∀ i, Ω → E i} (hZ : ∀ i, Measurable (Z i))
    {Y : H × (∀ i, E i) → ℝ} (hYm : Measurable Y)
    (hY : MemLp (fun q : H × Ω => Y (q.1, fun i => Z i q.2)) 2 (μH.prod P)) :
    Measurable (fun ω => coarseAverage μH Y (fun i => Z i ω)) ∧
      MemLp (fun ω => coarseAverage μH Y (fun i => Z i ω)) 2 P ∧
      (∫ ω, coarseAverage μH Y (fun i => Z i ω) ∂P) =
        ∫ q, Y (q.1, fun i => Z i q.2) ∂(μH.prod P) := by
  have hZv : Measurable (fun ω => fun i => Z i ω) := measurable_pi_iff.mpr hZ
  set μF := P.map (fun ω => fun i => Z i ω) with hμF
  have : IsProbabilityMeasure μF := by
    rw [hμF]; infer_instance
  have hmap : (μH.prod P).map (fun q : H × Ω => (q.1, fun i => Z i q.2)) = μH.prod μF := by
    have hpm : (fun q : H × Ω => (q.1, fun i => Z i q.2)) =
        Prod.map id (fun ω => fun i => Z i ω) := rfl
    rw [hpm, ← Measure.map_prod_map μH P measurable_id hZv, Measure.map_id]
  have hpm : Measurable (fun q : H × Ω => (q.1, fun i => Z i q.2)) :=
    measurable_fst.prodMk (hZv.comp measurable_snd)
  have hYF : MemLp Y 2 (μH.prod μF) := by
    rw [← hmap]
    exact (memLp_map_measure_iff hYm.aestronglyMeasurable hpm.aemeasurable).mpr hY
  obtain ⟨hg, hmean, _⟩ := memLp_coarseAverage_and_mean μH μF hYm hYF
  have hgm := measurable_coarseAverage μH (F := ∀ i, E i) hYm
  refine ⟨hgm.comp hZv, ?_, ?_⟩
  · exact (memLp_map_measure_iff hgm.aestronglyMeasurable hZv.aemeasurable).mp hg
  · rw [← integral_map hZv.aemeasurable hgm.aestronglyMeasurable, ← hμF, hmean, ← hmap,
      integral_map hpm.aemeasurable hYm.aestronglyMeasurable]

/-- **SV-09.20 at a fixed error `e`.** Efron–Stein on the fine blocks, positive-part
Jensen in the coarse variable, the SV-09.19 increment bound and the four-term square
bound. -/
theorem variance_coarseAverage_le_four_parts
    {H Ω ι : Type*} [MeasurableSpace H] [MeasurableSpace Ω] [Fintype ι] [DecidableEq ι]
    {E : ι → Type*} [∀ i, MeasurableSpace (E i)]
    (μH : Measure H) [IsProbabilityMeasure μH] (P : Measure Ω) [IsProbabilityMeasure P]
    {Z Z' : ∀ i, Ω → E i} (hZ : ∀ i, Measurable (Z i)) (hZ' : ∀ i, Measurable (Z' i))
    (hind : iIndep (LQGMetric.esCopySigma Z Z') P)
    (hlaw : ∀ i, P.map (Z' i) = P.map (Z i))
    {Y : H × (∀ i, E i) → ℝ} (hYm : Measurable Y)
    (hY : MemLp (fun q : H × Ω => Y (q.1, fun i => Z i q.2)) 2 (μH.prod P))
    (hsec : ∀ x, Integrable (fun h => Y (h, x)) μH)
    (a b c : ι → H × Ω → ℝ) {e : ℝ} (he : 0 ≤ e)
    (ha0 : ∀ S q, 0 ≤ a S q) (hb0 : ∀ S q, 0 ≤ b S q) (hc0 : ∀ S q, 0 ≤ c S q)
    (hai : ∀ S ω, Integrable (fun h => a S (h, ω)) μH)
    (hbi : ∀ S ω, Integrable (fun h => b S (h, ω)) μH)
    (hci : ∀ S ω, Integrable (fun h => c S (h, ω)) μH)
    (hinc : ∀ S h ω, max (Y (h, Function.update (fun j => Z j ω) S (Z' S ω)) -
        Y (h, fun j => Z j ω)) 0 ≤ a S (h, ω) + b S (h, ω) + c S (h, ω) + e)
    (haL : ∀ S, Integrable (fun ω => (∫ h, a S (h, ω) ∂μH) ^ 2) P)
    (hbL : ∀ S, Integrable (fun ω => (∫ h, b S (h, ω) ∂μH) ^ 2) P)
    (hcL : ∀ S, Integrable (fun ω => (∫ h, c S (h, ω) ∂μH) ^ 2) P) :
    variance (fun ω => coarseAverage μH Y (fun i => Z i ω)) P ≤
      4 * ((∑ S, ∫ ω, (∫ h, a S (h, ω) ∂μH) ^ 2 ∂P) +
        (∑ S, ∫ ω, (∫ h, b S (h, ω) ∂μH) ^ 2 ∂P) +
        (∑ S, ∫ ω, (∫ h, c S (h, ω) ∂μH) ^ 2 ∂P) + (Fintype.card ι) * e ^ 2) := by
  obtain ⟨_, hgL, _⟩ := coarseAverage_fine_memLp_and_mean μH P hZ hYm hY
  have hgm := measurable_coarseAverage μH (F := ∀ i, E i) hYm
  have hES := Lit.efronStein_finite hZ hZ' hind hlaw hgm hgL
  -- the positive resampling increment of the coarse average
  set d : ι → Ω → ℝ := fun S ω =>
    max (coarseAverage μH Y (Function.update (fun j => Z j ω) S (Z' S ω)) -
      coarseAverage μH Y (fun j => Z j ω)) 0 with hd
  have hupd : ∀ S, Measurable (fun ω => Function.update (fun j => Z j ω) S (Z' S ω)) := by
    intro S
    apply measurable_pi_iff.mpr
    intro j
    by_cases hj : j = S
    · subst hj
      simpa using hZ' j
    · simpa [Function.update_of_ne hj] using hZ j
  have hdm : ∀ S ∈ (Finset.univ : Finset ι), Measurable (d S) := by
    intro S _
    exact ((hgm.comp (hupd S)).sub (hgm.comp (measurable_pi_iff.mpr hZ))).max measurable_const
  have hd0 : ∀ ω S, S ∈ (Finset.univ : Finset ι) → 0 ≤ d S ω :=
    fun ω S _ => le_max_right _ _
  have hdb : ∀ ω S, S ∈ (Finset.univ : Finset ι) →
      d S ω ≤ (∫ h, a S (h, ω) ∂μH) + (∫ h, b S (h, ω) ∂μH) + (∫ h, c S (h, ω) ∂μH) + e := by
    intro ω S _
    have hJ := coarseAverage_refresh_posPart_le μH
      (hsec (Function.update (fun j => Z j ω) S (Z' S ω))) (hsec (fun j => Z j ω))
    have hab : Integrable (fun h => a S (h, ω) + b S (h, ω)) μH := (hai S ω).add (hbi S ω)
    have habc : Integrable (fun h => a S (h, ω) + b S (h, ω) + c S (h, ω)) μH :=
      hab.add (hci S ω)
    have hsum : Integrable (fun h => a S (h, ω) + b S (h, ω) + c S (h, ω) + e) μH :=
      habc.add (integrable_const e)
    have hpos : Integrable (fun h => max (Y (h, Function.update (fun j => Z j ω) S (Z' S ω)) -
        Y (h, fun j => Z j ω)) 0) μH :=
      ((hsec _).sub (hsec _)).sup (integrable_zero H ℝ μH)
    have hmono := integral_mono hpos hsum (fun h => hinc S h ω)
    rw [integral_add habc (integrable_const e), integral_add hab (hci S ω),
      integral_add (hai S ω) (hbi S ω), integral_const] at hmono
    simp only [probReal_univ, smul_eq_mul, one_mul] at hmono
    exact hJ.trans hmono
  obtain ⟨_, hfour⟩ := sum_resampling_integral_sq_le_four_parts P Finset.univ d
    (fun S ω => ∫ h, a S (h, ω) ∂μH) (fun S ω => ∫ h, b S (h, ω) ∂μH)
    (fun S ω => ∫ h, c S (h, ω) ∂μH) hdm (fun S _ => haL S) (fun S _ => hbL S)
    (fun S _ => hcL S) hd0 hdb
  calc _ ≤ ∑ S, ∫ ω, d S ω ^ 2 ∂P := hES
    _ ≤ _ := by simpa [Finset.card_univ] using hfour

/-- **SV-09.20, (9.15).** If for every near-minimizer error `0 < ε ≤ 2C_n` the
SV-09.19 increments are bounded with error `log(1 + ε/(2C_n))` and the three
summed squared coarse averages are bounded uniformly in `ε` by `A, B, C`, then
`Var g ≤ 4(A + B + C)`. The error is sent to zero in the inequality only. -/
theorem variance_coarseAverage_le_of_nearMin
    {H Ω ι : Type*} [MeasurableSpace H] [MeasurableSpace Ω] [Fintype ι] [DecidableEq ι]
    {E : ι → Type*} [∀ i, MeasurableSpace (E i)]
    (μH : Measure H) [IsProbabilityMeasure μH] (P : Measure Ω) [IsProbabilityMeasure P]
    {Z Z' : ∀ i, Ω → E i} (hZ : ∀ i, Measurable (Z i)) (hZ' : ∀ i, Measurable (Z' i))
    (hind : iIndep (LQGMetric.esCopySigma Z Z') P)
    (hlaw : ∀ i, P.map (Z' i) = P.map (Z i))
    {Y : H × (∀ i, E i) → ℝ} (hYm : Measurable Y)
    (hY : MemLp (fun q : H × Ω => Y (q.1, fun i => Z i q.2)) 2 (μH.prod P))
    (hsec : ∀ x, Integrable (fun h => Y (h, x)) μH)
    {Cn A B C : ℝ} (hCn : 0 < Cn)
    (hbounds : ∀ ε : ℝ, 0 < ε → ε ≤ 2 * Cn → ∃ a b c : ι → H × Ω → ℝ,
      (∀ S q, 0 ≤ a S q) ∧ (∀ S q, 0 ≤ b S q) ∧ (∀ S q, 0 ≤ c S q) ∧
      (∀ S ω, Integrable (fun h => a S (h, ω)) μH) ∧
      (∀ S ω, Integrable (fun h => b S (h, ω)) μH) ∧
      (∀ S ω, Integrable (fun h => c S (h, ω)) μH) ∧
      (∀ S h ω, max (Y (h, Function.update (fun j => Z j ω) S (Z' S ω)) -
        Y (h, fun j => Z j ω)) 0 ≤
          a S (h, ω) + b S (h, ω) + c S (h, ω) + Real.log (1 + ε / (2 * Cn))) ∧
      (∀ S, Integrable (fun ω => (∫ h, a S (h, ω) ∂μH) ^ 2) P) ∧
      (∀ S, Integrable (fun ω => (∫ h, b S (h, ω) ∂μH) ^ 2) P) ∧
      (∀ S, Integrable (fun ω => (∫ h, c S (h, ω) ∂μH) ^ 2) P) ∧
      (∑ S, ∫ ω, (∫ h, a S (h, ω) ∂μH) ^ 2 ∂P) ≤ A ∧
      (∑ S, ∫ ω, (∫ h, b S (h, ω) ∂μH) ^ 2 ∂P) ≤ B ∧
      (∑ S, ∫ ω, (∫ h, c S (h, ω) ∂μH) ^ 2 ∂P) ≤ C) :
    Measurable (fun ω => coarseAverage μH Y (fun i => Z i ω)) ∧
      MemLp (fun ω => coarseAverage μH Y (fun i => Z i ω)) 2 P ∧
      (∫ ω, coarseAverage μH Y (fun i => Z i ω) ∂P) =
        ∫ q, Y (q.1, fun i => Z i q.2) ∂(μH.prod P) ∧
      variance (fun ω => coarseAverage μH Y (fun i => Z i ω)) P ≤ 4 * (A + B + C) := by
  obtain ⟨hgm, hgL, hmean⟩ := coarseAverage_fine_memLp_and_mean μH P hZ hYm hY
  refine ⟨hgm, hgL, hmean, ?_⟩
  apply variance_le_of_nearMin_errors (D := 4 * Fintype.card ι) hCn
  intro ε hε hεC
  obtain ⟨a, b, c, ha0, hb0, hc0, hai, hbi, hci, hinc, haL, hbL, hcL, hA, hB, hC⟩ :=
    hbounds ε hε hεC
  have he : 0 ≤ Real.log (1 + ε / (2 * Cn)) :=
    Real.log_nonneg (le_add_of_nonneg_right (by positivity))
  have h := variance_coarseAverage_le_four_parts μH P hZ hZ' hind hlaw hYm hY hsec a b c he
    ha0 hb0 hc0 hai hbi hci hinc haL hbL hcL
  calc _ ≤ _ := h
    _ ≤ 4 * (A + B + C + (Fintype.card ι) * Real.log (1 + ε / (2 * Cn)) ^ 2) := by
        have : 0 ≤ (Fintype.card ι : ℝ) * Real.log (1 + ε / (2 * Cn)) ^ 2 := by positivity
        linarith
    _ = 4 * (A + B + C) + 4 * (Fintype.card ι) * Real.log (1 + ε / (2 * Cn)) ^ 2 := by ring

end PositiveQMetric

#print axioms PositiveQMetric.coarseAverage_fine_memLp_and_mean
#print axioms PositiveQMetric.variance_coarseAverage_le_four_parts
#print axioms PositiveQMetric.variance_coarseAverage_le_of_nearMin
