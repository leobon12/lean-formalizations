import PositiveQMetric.S21.UnitWindow

/-!
# SV-21.3: core finiteness and measurability from the ENNReal core moments

Lemma 13.14's core inputs stated on the (extended) core values themselves:
measurability of every chain core and a uniform moment of
`(u_k/u_{k+1})(Y_k + δ₀)` in `ℝ≥0∞`. They give the measurability clauses and the
real moment clause of `S21ChainDriftCoreInputs`, and the a.s. finiteness of all
chain cores (no separate finiteness input).
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace PositiveQMetric

open Assembly HigherDimLQGMetric

/-- The extended normalized core `(u_k/u_{k+1})(Y_k + δ₀)` of the chain. -/
def s21ChainYnE (p : Parameters) (E : Rule p) (C ε ρ R δ₀ : ℝ) (c : Space p.d) (k : ℕ)
    (g : Distribution p.d) : ℝ≥0∞ :=
  ENNReal.ofReal (s21Unit p (ρ * R / 128 * 64⁻¹ ^ k) c g /
      s21Unit p (ρ * R / 128 * 64⁻¹ ^ (k + 1)) c g) *
    (s21ChainCore (E g).toExtMetric (cappedConstraint (0 : Space p.d) R) c (ρ * R / 128) ε C
      (fun k => s21Unit p (ρ * R / 128 * 64⁻¹ ^ k) c g) k + ENNReal.ofReal δ₀)

/-- **Lemma 13.14's core inputs on the extended cores**: local σ-algebras with the
colored block inequality, measurability of every chain core, locality of the
normalized cores and unit ratios, and the uniform extended core moment. -/
def S21ChainCoreMomentInputs (p : Parameters) (E : Rule p) (C α ε δ₀ ρ : ℝ) (ℓ : ℕ) (pH : ℝ)
    (M : ℝ≥0∞) : Prop :=
  ∀ R : ℝ, 0 < R → ∀ c : Space p.d,
    ∃ (localSigma : ℕ → MeasurableSpace (Distribution p.d)) (color : ℕ → Fin ℓ),
      (∀ i, localSigma i ≤ (inferInstance : MeasurableSpace (Distribution p.d))) ∧
      (∀ (I : Finset ℕ) (cl : Fin ℓ) (F : ℕ → Distribution p.d → ℝ≥0∞),
        (∀ i ∈ I.filter (fun i => color i = cl), Measurable[localSigma i] (F i)) →
        (∫⁻ ω, ∏ i ∈ I.filter (fun i => color i = cl), F i ω ∂normLGFLaw p.d) ≤
          ∏ i ∈ I.filter (fun i => color i = cl), (∫⁻ ω, (F i ω) ^ pH ∂normLGFLaw p.d) ^ (1 / pH)) ∧
      (∀ k, Measurable fun g => s21ChainCore (E g).toExtMetric (cappedConstraint (0 : Space p.d) R)
        c (ρ * R / 128) ε C (fun k => s21Unit p (ρ * R / 128 * 64⁻¹ ^ k) c g) k) ∧
      (∀ k, Measurable[localSigma k]
        (s21ChainYn (fun g => (E g).toExtMetric) (s21Unit p) C ε ρ R δ₀ c k)) ∧
      (∀ k, Measurable[localSigma k]
        fun ω => Real.log (s21ChainRn (s21Unit p) ρ R c k ω) + Real.log 2) ∧
      (∀ k, ∫⁻ g, (s21ChainYnE p E C ε ρ R δ₀ c k g) ^ (pH * (ℓ : ℝ) * 3 + 1) ∂normLGFLaw p.d ≤ M)

theorem s21Unit_measurable (p : Parameters) (r : ℝ) (c : Space p.d) :
    Measurable (s21Unit p r c) := by
  unfold s21Unit
  have hm : Measurable fun h : Distribution p.d => sphereAvg h r c := measurable_sphereAvg_left r c
  fun_prop

/-- **The core drift inputs and the a.s. finiteness of the cores from the extended
core moments.** -/
theorem s21_chainDriftCoreInputs_of_moments (p : Parameters) (E : Rule p)
    {C α ε δ₀ ρ pH : ℝ} {ℓ : ℕ} {M : ℝ≥0∞} (hρ : 0 < ρ) (hδ₀ : 0 ≤ δ₀) (hpH : 0 < pH)
    (hM : M < ⊤) (h : S21ChainCoreMomentInputs p E C α ε δ₀ ρ ℓ pH M) :
    S21ChainDriftCoreInputs p E C α ε δ₀ ρ ℓ pH M ∧
      ∀ R : ℝ, 0 < R → ∀ c : Space p.d, ∀ᵐ g ∂normLGFLaw p.d, ∀ k : ℕ,
        s21ChainCore (E g).toExtMetric (cappedConstraint (0 : Space p.d) R) c (ρ * R / 128) ε C
          (fun k => s21Unit p (ρ * R / 128 * 64⁻¹ ^ k) c g) k ≠ ⊤ := by
  have hd2 : 2 ≤ p.d := le_trans (by norm_num) p.dimension
  have := (s21_normLGFLaw_isLGFPlusCont hd2).1
  have hq : 0 < pH * (ℓ : ℝ) * 3 + 1 := by
    have : (0 : ℝ) ≤ ℓ := Nat.cast_nonneg _; positivity
  have hpos : ∀ R : ℝ, 0 < R → ∀ c k g, 0 < s21Unit p (ρ * R / 128 * 64⁻¹ ^ k) c g :=
    fun R hR c k g => s21Unit_pos p (by positivity) c g
  -- the real normalized core is dominated by the extended one
  have hdom : ∀ R : ℝ, 0 < R → ∀ c k g,
      ENNReal.ofReal |s21ChainYn (fun g => (E g).toExtMetric) (s21Unit p) C ε ρ R δ₀ c k g| ≤
        s21ChainYnE p E C ε ρ R δ₀ c k g := by
    intro R hR c k g
    have hr0 : 0 ≤ s21Unit p (ρ * R / 128 * 64⁻¹ ^ k) c g /
        s21Unit p (ρ * R / 128 * 64⁻¹ ^ (k + 1)) c g :=
      div_nonneg (hpos R hR c k g).le (hpos R hR c (k + 1) g).le
    unfold s21ChainYn s21ChainYnE
    rw [abs_of_nonneg (mul_nonneg hr0 (add_nonneg ENNReal.toReal_nonneg hδ₀)),
      ENNReal.ofReal_mul hr0]
    gcongr
    rw [ENNReal.ofReal_add ENNReal.toReal_nonneg hδ₀]
    gcongr
    exact ENNReal.ofReal_toReal_le
  refine ⟨fun R hR c => ?_, fun R hR c => ?_⟩
  · obtain ⟨localSigma, color, hS, hblock, hmC, hlY, hlV, hmom⟩ := h R hR c
    have hmu : ∀ k, Measurable (s21Unit p (ρ * R / 128 * 64⁻¹ ^ k) c) :=
      fun k => s21Unit_measurable p _ c
    have hmY : ∀ k, Measurable (s21ChainYn (fun g => (E g).toExtMetric) (s21Unit p) C ε ρ R δ₀ c k) := by
      intro k
      unfold s21ChainYn
      exact ((hmu k).div (hmu (k + 1))).mul ((hmC k).ennreal_toReal.add measurable_const)
    refine ⟨localSigma, color, hS, hblock, fun N => ?_, hmY, hlY, hlV, fun k => ?_⟩
    · unfold s21ChainEnvAt s21CoreEnv
      refine Finset.measurable_sum _ fun i _ => ?_
      exact (measurable_const.mul ((hmu i).div (hmu N))).mul
        ((hmC i).ennreal_toReal.add measurable_const)
    · refine le_trans (lintegral_mono fun g => ?_) (hmom k)
      exact ENNReal.rpow_le_rpow (hdom R hR c k g) hq.le
  · obtain ⟨localSigma, color, hS, hblock, hmC, hlY, hlV, hmom⟩ := h R hR c
    rw [ae_all_iff]
    intro k
    have hmu : ∀ k, Measurable (s21Unit p (ρ * R / 128 * 64⁻¹ ^ k) c) :=
      fun k => s21Unit_measurable p _ c
    have hmE : AEMeasurable (fun g => (s21ChainYnE p E C ε ρ R δ₀ c k g) ^ (pH * (ℓ : ℝ) * 3 + 1))
        (normLGFLaw p.d) := by
      unfold s21ChainYnE
      exact ((ENNReal.measurable_ofReal.comp ((hmu k).div (hmu (k + 1)))).mul
        ((hmC k).add measurable_const)).pow_const _ |>.aemeasurable
    have hfin := ae_lt_top' hmE ((hmom k).trans_lt hM).ne
    filter_upwards [hfin] with g hg
    have hg' : s21ChainYnE p E C ε ρ R δ₀ c k g < ⊤ := by
      by_contra hc
      rw [not_lt, top_le_iff] at hc
      rw [hc, ENNReal.top_rpow_of_pos hq] at hg
      exact lt_irrefl _ hg
    intro htop
    unfold s21ChainYnE at hg'
    rw [htop, top_add, ENNReal.mul_top] at hg'
    · exact lt_irrefl _ hg'
    · exact (ENNReal.ofReal_pos.mpr (div_pos (hpos R hR c k g) (hpos R hR c (k + 1) g))).ne'

end PositiveQMetric

#print axioms PositiveQMetric.s21Unit_measurable
#print axioms PositiveQMetric.s21_chainDriftCoreInputs_of_moments
