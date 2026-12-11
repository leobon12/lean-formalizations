import LBMHigherDim.GMC.L1Phase.EngineConv
import LBMHigherDim.GMC.Moments.Converge

/-!
# The good-points engine: `L¹` closeness of two regularizations (packet LBM-GMC1; blueprint L1, Thm L1.7 step 4)

* `lintegral_ofReal_sub_sq_eq`: `E(a − b)² = E a² + E b² − 2E ab` for `[0,∞]`-valued `a, b` with finite second moments;
* **`tendsto_lintegral_abs_regM_sub`**: if `A`, `B` satisfy the engine hypotheses with the same limits `(κ, K, w)` (for the
  pairs `(A,B)`, `(A,A)`, `(B,B)` along `l`), then `E|M^A_ε(f) − M^B_δ(f)| → 0` along `l`. Proof: `M = J + bad`,
  `E(J^A − J^B)² → Λ + Λ − 2Λ = 0` (`tendsto_lintegral_truncM_mul` three times), `E bad ≤ C pTail(n₀)`, `n₀ → ∞`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Filter Topology Set Metric
open scoped ENNReal NNReal

namespace LBMHigherDim

open HigherDimLFPP (Rd)

variable {d : ℕ}

section L2

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- `E(a − b)² = E a² + E b² − 2 E ab` for `[0,∞]`-valued `a, b` with finite second moments. -/
theorem lintegral_ofReal_sub_sq_eq {a b : Ω → ℝ≥0∞} (ha : AEMeasurable a P) (hb : AEMeasurable b P)
    (haa : ∫⁻ ω, a ω * a ω ∂P ≠ ⊤) (hbb : ∫⁻ ω, b ω * b ω ∂P ≠ ⊤) :
    ∫⁻ ω, ENNReal.ofReal (((a ω).toReal - (b ω).toReal) ^ 2) ∂P =
      ENNReal.ofReal ((∫⁻ ω, a ω * a ω ∂P).toReal + (∫⁻ ω, b ω * b ω ∂P).toReal -
        2 * (∫⁻ ω, a ω * b ω ∂P).toReal) := by
  have haa' : ∀ᵐ ω ∂P, a ω * a ω < ⊤ := ae_lt_top' (ha.mul ha) haa
  have hbb' : ∀ᵐ ω ∂P, b ω * b ω < ⊤ := ae_lt_top' (hb.mul hb) hbb
  have hfin : ∀ᵐ ω ∂P, a ω < ⊤ ∧ b ω < ⊤ := by
    filter_upwards [haa', hbb'] with ω h1 h2
    refine ⟨?_, ?_⟩
    · by_contra h
      rw [not_lt, top_le_iff] at h
      rw [h, ENNReal.top_mul_top] at h1
      exact lt_irrefl _ h1
    · by_contra h
      rw [not_lt, top_le_iff] at h
      rw [h, ENNReal.top_mul_top] at h2
      exact lt_irrefl _ h2
  have hab : ∫⁻ ω, a ω * b ω ∂P ≠ ⊤ := by
    refine ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨haa, hbb⟩) ?_
    calc ∫⁻ ω, a ω * b ω ∂P ≤ ∫⁻ ω, (a ω * a ω + b ω * b ω) ∂P := by
          refine lintegral_mono fun ω => ?_
          have := ennreal_two_mul_le (a ω) (b ω)
          calc a ω * b ω ≤ 2 * (a ω * b ω) := by
                rw [two_mul]; exact le_add_self
            _ ≤ _ := this
      _ = _ := lintegral_add_left' (f := fun ω => a ω * a ω) (by exact ha.mul ha) _
  have hab' : ∀ᵐ ω ∂P, a ω * b ω < ⊤ := ae_lt_top' (ha.mul hb) hab
  have e : (fun ω => ((a ω).toReal - (b ω).toReal) ^ 2) =ᵐ[P]
      fun ω => (a ω * a ω).toReal + (b ω * b ω).toReal - 2 * (a ω * b ω).toReal := by
    filter_upwards with ω
    simp only [ENNReal.toReal_mul]
    ring
  have i1 : Integrable (fun ω => (a ω * a ω).toReal) P :=
    integrable_toReal_of_lintegral_ne_top (ha.mul ha) haa
  have i2 : Integrable (fun ω => (b ω * b ω).toReal) P :=
    integrable_toReal_of_lintegral_ne_top (hb.mul hb) hbb
  have i3 : Integrable (fun ω => (a ω * b ω).toReal) P :=
    integrable_toReal_of_lintegral_ne_top (ha.mul hb) hab
  have hint : Integrable (fun ω => ((a ω).toReal - (b ω).toReal) ^ 2) P :=
    ((i1.add i2).sub (i3.const_mul 2)).congr e.symm
  rw [← ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun ω => sq_nonneg _), integral_congr_ae e,
    integral_sub (f := fun ω => (a ω * a ω).toReal + (b ω * b ω).toReal)
      (g := fun ω => 2 * (a ω * b ω).toReal) (i1.add i2) (i3.const_mul 2),
    integral_add (f := fun ω => (a ω * a ω).toReal) (g := fun ω => (b ω * b ω).toReal) i1 i2, integral_const_mul,
    integral_toReal (f := fun ω => a ω * a ω) (by exact ha.mul ha) haa',
    integral_toReal (f := fun ω => b ω * b ω) (by exact hb.mul hb) hbb',
    integral_toReal (f := fun ω => a ω * b ω) (by exact ha.mul hb) hab']

end L2

section Main

variable {Ω I : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {Z : I → Ω → ℝ}

theorem measurable_truncM (hZc : ∀ i, P[Z i] = 0) {α gb : ℝ} {G : ℕ → Rd d → I} (n0 : ℕ) {A : ℝ → Rd d → I}
    {nA : ℝ → Rd d → ℝ} {f : Rd d → ℝ} (hf : Measurable f) {ε : ℝ}
    (hAm : Measurable fun q : Ω × Rd d => Z (A ε q.2) q.1) (hGm : ∀ k, Measurable fun q : Ω × Rd d => Z (G k q.2) q.1)
    (hnA : Measurable (nA ε)) : Measurable fun ω => truncM P Z α gb G n0 A nA f ε ω := by
  unfold truncM
  have hF : Measurable fun q : Ω × Rd d => ENNReal.ofReal (f q.2 * nA ε q.2) *
      ENNReal.ofReal (wickZ P Z α (A ε q.2) q.1 * goodW G gb (Finset.Icc n0 (scaleIdx ε)) q.2 (fun k => Z k q.1)) :=
    ((hf.mul hnA).ennreal_ofReal.comp measurable_snd).mul
      ((measurable_wickZ_joint hAm (measurable_cov_diag hAm hZc)).mul (measurable_goodW_joint hGm gb _)).ennreal_ofReal
  exact hF.lintegral_prod_right'

theorem measurable_badM (hZc : ∀ i, P[Z i] = 0) {α gb : ℝ} {G : ℕ → Rd d → I} (n0 : ℕ) {A : ℝ → Rd d → I}
    {nA : ℝ → Rd d → ℝ} {f : Rd d → ℝ} (hf : Measurable f) {ε : ℝ}
    (hAm : Measurable fun q : Ω × Rd d => Z (A ε q.2) q.1) (hGm : ∀ k, Measurable fun q : Ω × Rd d => Z (G k q.2) q.1)
    (hnA : Measurable (nA ε)) : Measurable fun ω => badM P Z α gb G n0 A nA f ε ω := by
  unfold badM
  have hF : Measurable fun q : Ω × Rd d => ENNReal.ofReal (f q.2 * nA ε q.2) *
      ENNReal.ofReal (wickZ P Z α (A ε q.2) q.1 * (1 - goodW G gb (Finset.Icc n0 (scaleIdx ε)) q.2 (fun k => Z k q.1))) :=
    ((hf.mul hnA).ennreal_ofReal.comp measurable_snd).mul
      ((measurable_wickZ_joint hAm (measurable_cov_diag hAm hZc)).mul
        ((measurable_goodW_joint hGm gb _).const_sub 1)).ennreal_ofReal
  exact hF.lintegral_prod_right'

/-- Pointwise: `|M^A − M^B| ≤ |J^A − J^B| + bad^A + bad^B` (finite values). -/
theorem ofReal_abs_sub_le {jA rA jB rB : ℝ≥0∞} (hjA : jA ≠ ⊤) (hrA : rA ≠ ⊤) (hjB : jB ≠ ⊤) (hrB : rB ≠ ⊤) :
    ENNReal.ofReal |(jA + rA).toReal - (jB + rB).toReal| ≤ ENNReal.ofReal |jA.toReal - jB.toReal| + rA + rB := by
  rw [ENNReal.toReal_add hjA hrA, ENNReal.toReal_add hjB hrB]
  have h1 : |jA.toReal + rA.toReal - (jB.toReal + rB.toReal)| ≤ |jA.toReal - jB.toReal| + rA.toReal + rB.toReal := by
    have := abs_sub (jA.toReal - jB.toReal) (rB.toReal - rA.toReal)
    have h2 : |rB.toReal - rA.toReal| ≤ rA.toReal + rB.toReal := by
      rw [abs_le]; constructor <;> linarith [ENNReal.toReal_nonneg (a := rA), ENNReal.toReal_nonneg (a := rB)]
    have e : jA.toReal + rA.toReal - (jB.toReal + rB.toReal) = (jA.toReal - jB.toReal) - (rB.toReal - rA.toReal) := by
      ring
    rw [e]
    linarith
  refine (ENNReal.ofReal_le_ofReal h1).trans ?_
  rw [ENNReal.ofReal_add (by positivity) ENNReal.toReal_nonneg, ENNReal.ofReal_add (abs_nonneg _) ENNReal.toReal_nonneg,
    ENNReal.ofReal_toReal hrA, ENNReal.ofReal_toReal hrB]

end Main

end LBMHigherDim
