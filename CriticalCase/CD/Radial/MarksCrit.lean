import CriticalCase.CD.Radial.InterfacesMark
import CriticalCase.CD.Radial.Marks
import CriticalCase.CD.Radial.DurationsPlug
import CriticalCase.CD.Radial.BuffersPlug
import ConformalDimension.Radial.PB9Decouple

/-!
# Lemma 4.3 for `critMark` (PLAN-CD-ENDGAME step M43; CD Lemma 4.3, l. 587–613, with (4.5) l. 583)

* `lintegral_prod_resMark_rpow_le_crit`: the decoupling of the residual marks at separated deterministic scales,
  `E_{μ_G} ∏_{i∈s} M^⊥(g(e^{t_i}·))^q ≤ K^{|s|}`, for the residual mark `Marks.resMark hL hD a γ` with `a ≥ 0` and
  `0 ≤ Q`. This is CDL `Radial.PB9.lintegral_prod_resMark_rpow_le` with its `RadialSetting` replaced by the hypotheses
  its proof actually uses (`a_pos` only as `0 ≤ a`, and `0 ≤ Q`); in particular it holds at `a = 0`, `Q = γ = √(2d)`.
* `marksBuffered_critMark` (STEP M43, statement verbatim from the probe): R8b's landed generic theorem
  `MarksB.marksBuffered_generic_crit_of` with the landed R5/R6 headlines, R12a's stationarity and window bound, and the
  decoupling above at `H₀ = resSep`, over `Fin N`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory Filter Topology Set Metric ProbabilityTheory
open scoped ENNReal NNReal
open HigherDimLFPP (Rd WN IsWhiteNoise)

namespace CriticalCase.CD.Radial

open ConformalDimension ConformalDimension.Radial ConformalDimension.Graph HigherDimLQGMetric

variable {d : ℕ} [NeZero d]

/-- **Residual marks at deterministic separated scales, `a ≥ 0`.** The copy of CDL
`Radial.PB9.lintegral_prod_resMark_rpow_le` without the `RadialSetting` (whose `0 < a` is not used beyond `0 ≤ a`). -/
theorem lintegral_prod_resMark_rpow_le_crit {ξ Q a γ : ℝ} {D L : DistRd d → ContMetric d} (hd : 2 ≤ d)
    (hξ : 0 < ξ) (hQ0 : 0 ≤ Q) (ha : 0 ≤ a) (hL : Covariant.IsCovariantVersion d ξ Q D L)
    (hD : IsStrongExpMetric d ξ Q D) {q : ℝ} (hq : 1 ≤ q) :
    ∃ K : ℝ≥0∞, K ≠ ⊤ ∧ ∀ {ι : Type*} (s : Finset ι) (t : ι → ℝ),
      (∀ i ∈ s, ∀ j ∈ s, i ≠ j → PB9.resSep ≤ |t i - t j|) →
      ∫⁻ g, ∏ i ∈ s, Marks.resMark hL hD a γ (distDilate (t i) g) ^ q
          ∂(Field.residualLaw d) ≤ K ^ s.card := by
  have hq0 : 0 ≤ q := by linarith
  obtain ⟨C, hC, hdec⟩ := Marks.resMark_fine_decomp hd hξ hQ0 hL hD ha γ (q := 2 * q) (by linarith)
  refine ⟨ENNReal.ofReal (Field.decConst d (q * ξ) 2 Marks.markRhoOut Field.fineCutoff) * C ^ (1 / 2 : ℝ),
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.rpow_ne_top_of_nonneg (by norm_num) hC), ?_⟩
  intro ι s t hsep
  have hW := Field.isWhiteNoise_stdWN (d := d)
  set P := LQGDimension.ExistAsm.stdP with hP
  set W := Field.stdWN d with hWdef
  set R := Marks.resMark hL hD a γ with hR
  have hRm : Measurable R := Marks.measurable_resMark hL hD a γ
  have hΦ : Measurable fun g : DistRd d => ∏ i ∈ s, R (distDilate (t i) g) ^ q :=
    Finset.measurable_prod _ fun i _ => (hRm.comp (measurable_distDilate (t i))).pow_const q
  rw [Field.lintegral_residualLaw_eq hW hΦ]
  choose Y hY using fun i => hdec hW (t i)
  have key := Field.residual_decoupling_rv hW (ρ₁ := Marks.markRhoIn) (ρ₂ := Marks.markRhoOut)
    (r₀ := Field.fineCutoff) (ξ := q * ξ) (r := 2) PB9.fineCutoff_pos PB9.two_mul_fineCutoff_le_markRhoIn
    PB9.markRhoOut_pos (mul_pos (by linarith) hξ) one_lt_two s hsep
    (fun i ω => R (distDilate (t i) (Field.residual P W ω)) ^ q) (fun i ω => Y i ω ^ q) ?_ ?_
  rotate_left
  · intro i _
    obtain ⟨Y', hY'm, hY'e⟩ := (hY i).1
    exact ⟨fun ω => Y' ω ^ q, hY'm.pow_const q, hY'e.fun_comp (· ^ q)⟩
  · have hall : ∀ᵐ ω ∂P, ∀ i ∈ s, R (distDilate (t i) (Field.residual P W ω)) ≤
        ENNReal.ofReal (Real.exp (ξ * Field.supAbs (Field.closedAnnulus (Marks.markRhoIn * Real.exp (t i))
          (Marks.markRhoOut * Real.exp (t i))) (Field.coarseField P W (Field.fineCutoff * Real.exp (t i)) ω))) *
          Y i ω :=
      (Filter.eventually_all_finset s).2 fun i _ => (hY i).2.1
    filter_upwards [hall] with ω hω i hi
    refine (ENNReal.rpow_le_rpow (hω i hi) hq0).trans (le_of_eq ?_)
    rw [ENNReal.mul_rpow_of_nonneg _ _ hq0, ENNReal.ofReal_rpow_of_nonneg (Real.exp_pos _).le hq0,
      ← Real.exp_mul]
    congr 3
    ring
  refine key.trans ?_
  rw [mul_pow]
  refine mul_le_mul' le_rfl ?_
  rw [← Finset.prod_const]
  refine Finset.prod_le_prod fun i _ => ?_
  refine ENNReal.rpow_le_rpow ?_ (by norm_num)
  calc ∫⁻ ω, (Y i ω ^ q) ^ (2 : ℝ) ∂P = ∫⁻ ω, Y i ω ^ (2 * q) ∂P := by
        refine lintegral_congr fun ω => ?_
        rw [← ENNReal.rpow_mul, mul_comm]
    _ ≤ C := (hY i).2.2

section Radial

variable {ξ : ℝ} {D L : DistRd d → ContMetric d}

-- STEP M43
/-- **CD Lemma 4.3 for `critMark`** (PLAN-CD-ENDGAME step M43, statement verbatim from the probe). -/
theorem marksBuffered_critMark (hd : 2 ≤ d) (hξ : 0 < ξ)
    (hD : IsStrongExpMetric d ξ (Real.sqrt (2 * d)) D)
    (hL : Covariant.IsCovariantVersion d ξ (Real.sqrt (2 * d)) D L) :
    MarksBufferedStatementM d ξ (critMark hL hD (Real.sqrt (2 * d))) := by
  have hdec : ∀ q : ℝ, 1 ≤ q → ∃ K : ℝ≥0∞, K ≠ ⊤ ∧ ∀ (N : ℕ) (t : Fin N → ℝ),
      (∀ i j, i ≠ j → PB9.resSep ≤ |t i - t j|) →
      ∫⁻ g, ∏ i, Marks.resMark hL hD 0 (Real.sqrt (2 * d)) (distDilate (t i) g) ^ q
          ∂(Field.residualLaw d) ≤ K ^ N := by
    intro q hq
    obtain ⟨K, hK, h⟩ := lintegral_prod_resMark_rpow_le_crit hd hξ (Real.sqrt_nonneg _) le_rfl hL hD
      (γ := Real.sqrt (2 * d)) hq
    refine ⟨K, hK, fun N t hsep => ?_⟩
    have := h (Finset.univ : Finset (Fin N)) t fun i _ j _ hij => hsep i j hij
    simpa only [Finset.card_univ, Fintype.card_fin] using this
  exact MarksB.marksBuffered_generic_crit_of
    (fun hξ' _ hG' _ _ hb hb2 hg₀ => lintegral_prod_duration_rpow_le_crit hξ' hG' hb hb2 hg₀)
    (fun hξ' _ hG' _ _ _ hD' hc₁ hB' => measure_short_buffers_le_crit hξ' hG' hD' hc₁ hB') hξ
    Field.isDilationInvariant_residualLaw
    (fun u₀ => Filter.Eventually.of_forall fun ω v => (critMark_uShift hL hD _ u₀ v ω).symm)
    (c₃ := |ξ| * Marks.markWindowConst d) (T₀ := 0)
    (mul_nonneg (abs_nonneg ξ) Marks.markWindowConst_nonneg) PB9.one_le_resSep
    (Marks.measurable_resMark hL hD 0 _) hdec
    (ae_critMark_le_window hξ hL hD _)

end Radial

end CriticalCase.CD.Radial
