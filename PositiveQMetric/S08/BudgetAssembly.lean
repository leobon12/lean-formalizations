import PositiveQMetric.S08.GoodMoment

/-!
# SV-08.13: the branch budget `Y_{N,L}` and its moments

Proposition 8.2, (8.2), paper text lines 1674–1690 and 1711–1735 (PDF pp. 31–32): "If `N < L`,
use the smooth fallback ... If `N ≥ L` and `M ≤ N`, use the good-depth core at `M`, with
`Y_{N,L} = Z_{N,M}`. Otherwise use the fallback and set `Y_{N,L} = F_{N,L}`."

`commonCore_budget_moment` combines the three exhaustive, disjoint branches. Its quantitative
hypotheses are exactly the conclusions of SV-08.4 (the depth tail (8.3)), SV-08.7 (fixed
deterministic-depth moments of the envelope `Z_{N,m}`) and SV-08.10 (the `2q` moment of the
fallback budget `F_{N,L}`). For `q < 1` no norm triangle inequality is used: the branches are
disjoint and the `q`-th powers are added.
-/

noncomputable section
open MeasureTheory Set
open scoped ENNReal

namespace PositiveQMetric

/-- The budget of the three branches of SV-08.13. -/
def commonCoreBudget {Ω : Type*} (N L : ℕ) (M : Ω → ℕ) (Z : ℕ → Ω → ℝ≥0∞) (F : Ω → ℝ≥0∞)
    (ω : Ω) : ℝ≥0∞ :=
  if N < L then F ω else if M ω ≤ N then Z (M ω) ω else F ω

/-- XR-1 glossary name for the normalized retained budget `Y_{N,L}`; the actual network mass stays
the §6 union mass. -/
abbrev commonCoreMassBound {Ω : Type*} (N L : ℕ) (M : Ω → ℕ) (Z : ℕ → Ω → ℝ≥0∞)
    (F : Ω → ℝ≥0∞) : Ω → ℝ≥0∞ :=
  commonCoreBudget N L M Z F

/-- **SV-08.13, moments.** Uniformly in `N` and `L ≥ 1`, every fixed positive moment of the branch
budget is at most `e^{C_q L}`. -/
theorem commonCore_budget_moment {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {A AF D c q : ℝ} (hA : 0 ≤ A) (hAF : 0 ≤ AF) (hc : 0 < c)
    (hq : 0 < q) :
    ∃ C : ℝ, 0 < C ∧ ∀ N L : ℕ, 1 ≤ L →
      ∀ (M : Ω → ℕ) (Z : ℕ → Ω → ℝ≥0∞) (F : Ω → ℝ≥0∞), Measurable M →
        (∀ m, AEMeasurable (Z m) μ) → AEMeasurable F μ →
        (∀ ω, L ≤ N → L ≤ M ω) → (∀ ω, M ω ≤ N + 1) →
        (∀ m ∈ Finset.Icc L N, (∫⁻ ω, Z m ω ^ (2 * q) ∂μ) ≤
          ENNReal.ofReal (Real.exp (A * (m + 1)))) →
        (∀ m, L ≤ m → μ {ω | m < M ω} ≤
          ENNReal.ofReal (Real.exp (D - c * armDepthRate m))) →
        (∫⁻ ω, F ω ^ (2 * q) ∂μ) ≤ ENNReal.ofReal (Real.exp (AF * ((N : ℝ) + L + 1))) →
        (∫⁻ ω, commonCoreBudget N L M Z F ω ^ q ∂μ) ≤ ENNReal.ofReal (Real.exp (C * L)) := by
  obtain ⟨C₁, hC₁, hgood⟩ := moment_goodCore_at_firstDepth μ (D := D) hA hc hq
  obtain ⟨C₂, hC₂, hfb⟩ := fallback_on_terminalFailure_moment μ (q := q) (D := D) hAF hc
  refine ⟨max C₁ C₂ + AF + 1, by positivity, fun N L hL M Z F hM hZ hF hML hMN hZm htail hFm
    => ?_⟩
  have hLr : (1 : ℝ) ≤ L := by exact_mod_cast hL
  by_cases hNL : N < L
  · -- the deterministic fallback branch
    have hY : ∀ ω, commonCoreBudget N L M Z F ω = F ω := fun ω => by
      simp [commonCoreBudget, hNL]
    simp_rw [hY]
    have hp : μ univ ≤ ENNReal.ofReal (Real.exp 0) := by simp
    have hcs := indicator_moment_le_exp_of_moment_and_tail μ MeasurableSet.univ hF q
      (AF * ((N : ℝ) + L + 1)) 0 hFm hp
    simp only [indicator_univ] at hcs
    refine hcs.trans (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_))
    have hN : (N : ℝ) + 1 ≤ L := by exact_mod_cast hNL
    have hm : max C₁ C₂ ≥ 0 := le_max_of_le_left hC₁.le
    nlinarith
  · push Not at hNL
    -- split into the good-depth branch and terminal failure
    have hsplit : ∀ ω, commonCoreBudget N L M Z F ω ^ q =
        finiteSelectedArmBudget (Finset.Icc L N) M Z ω ^ q +
          {ω | N < M ω}.indicator (fun ω => F ω ^ q) ω := by
      intro ω
      have h1 := hML ω hNL
      by_cases hm : M ω ≤ N
      · have hmem : M ω ∈ Finset.Icc L N := Finset.mem_Icc.mpr ⟨h1, hm⟩
        have hnot : ω ∉ {ω | N < M ω} := by simp only [mem_ofPred_eq, not_lt]; exact hm
        simp [commonCoreBudget, not_lt.mpr hNL, hm, finiteSelectedArmBudget, hmem,
          indicator_of_notMem hnot]
      · have hnotmem : M ω ∉ Finset.Icc L N := fun h => hm (Finset.mem_Icc.mp h).2
        have hin : ω ∈ {ω | N < M ω} := by simp only [mem_ofPred_eq]; omega
        simp [commonCoreBudget, not_lt.mpr hNL, hm, finiteSelectedArmBudget, hnotmem,
          indicator_of_mem hin, ENNReal.zero_rpow_of_pos hq]
    simp_rw [hsplit]
    have hmeasZ : AEMeasurable (fun ω => finiteSelectedArmBudget (Finset.Icc L N) M Z ω ^ q) μ :=
      by
      have hsum : AEMeasurable (fun ω => finiteSelectedArmBudget (Finset.Icc L N) M Z ω) μ := by
        have : (fun ω => finiteSelectedArmBudget (Finset.Icc L N) M Z ω) =
            fun ω => ∑ m ∈ Finset.Icc L N, {ω | M ω = m}.indicator (Z m) ω :=
          funext (finiteSelectedArmBudget_eq_sum _ M Z)
        rw [this]
        exact Finset.aemeasurable_fun_sum _ fun m _ =>
          (hZ m).indicator (measurableSet_eq_fun hM measurable_const)
      exact hsum.pow_const q
    rw [lintegral_add_left' hmeasZ]
    have h1 := hgood N L hL M Z hM hZ hZm htail
    have hE : MeasurableSet {ω | N < M ω} := measurableSet_lt measurable_const hM
    have h2 := hfb N L hL F {ω | N < M ω} hF hE hFm (htail N hNL)
    calc _ ≤ ENNReal.ofReal (Real.exp (C₁ * L)) + ENNReal.ofReal (Real.exp (C₂ * L)) :=
          add_le_add h1 h2
      _ ≤ ENNReal.ofReal (Real.exp (max C₁ C₂ * L)) +
          ENNReal.ofReal (Real.exp (max C₁ C₂ * L)) := by
          gcongr
          · exact le_max_left _ _
          · exact le_max_right _ _
      _ = ENNReal.ofReal (2 * Real.exp (max C₁ C₂ * L)) := by
          rw [← ENNReal.ofReal_add (Real.exp_nonneg _) (Real.exp_nonneg _), two_mul]
      _ ≤ ENNReal.ofReal (Real.exp ((max C₁ C₂ + AF + 1) * L)) := by
          apply ENNReal.ofReal_le_ofReal
          have h2le : (2 : ℝ) ≤ Real.exp L := by
            have := Real.add_one_le_exp (L : ℝ)
            linarith
          calc 2 * Real.exp (max C₁ C₂ * L) ≤ Real.exp L * Real.exp (max C₁ C₂ * L) := by
                gcongr
            _ = Real.exp (L + max C₁ C₂ * L) := by rw [Real.exp_add]
            _ ≤ _ := by
                apply Real.exp_le_exp.mpr
                nlinarith

end PositiveQMetric

#print axioms PositiveQMetric.commonCore_budget_moment
