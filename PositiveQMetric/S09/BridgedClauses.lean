import PositiveQMetric.S09.BridgedBlocks
import PositiveQMetric.S09.BridgedConsumers

/-!
# Analytic clauses of `S09BlockAnalytic` proved from the landed producers (bridged)

For a coarse field that is a continuous band version of a white noise on the coarse space
(`(2^{-K}, 1)`, the sharp field at depth `K`), and for exterior products `Fx S = Y_S Z_S`:

* `measurable_iSup_of_continuous`: measurability of a supremum over any set of a separable space,
  for fields measurable at each point and continuous in the parameter (countable dense subset);
* `bandVersion_point_hasLaw`: the exact one-point law `N(0, K log 2)` (SV-09.14's centers), from
  the white-noise law and `‖k_{2^{-K},1,z}‖² = K log 2` (`norm_bandVec_sq`);
* `oscillation_clauses_sharp` (SV-09.15): the four `G`-clauses with `G = coarseBufferOsc`, from
  E-21's fixed-enlargement moment, with one `H₀` fixed before the noise space and `K`;
* `exterior_product_clauses` (SV-09.13/17): the `Fx`-clauses with `Eexp` depending only on the
  §8 core-budget and §5 inverse-crossing moment constants (uniform in `L ≥ 1`).
-/

noncomputable section

open MeasureTheory ProbabilityTheory Set
open HigherDimLFPP
open scoped NNReal

namespace PositiveQMetric

/-- A supremum over any subset of a second-countable space of a family that is measurable at each
parameter and continuous in the parameter is measurable. -/
theorem measurable_iSup_of_continuous {α Ω : Type*} [TopologicalSpace α]
    [SecondCountableTopology α] [MeasurableSpace Ω] {f : α → Ω → ℝ}
    (hm : ∀ a, Measurable (f a)) (hc : ∀ ω, Continuous (fun a => f a ω)) (s : Set α) :
    Measurable (fun ω => ⨆ a : s, f a ω) := by
  obtain ⟨D, hDc, hDd⟩ := TopologicalSpace.exists_countable_dense s
  have : Countable D := hDc.to_subtype
  have heq : (fun ω => ⨆ a : s, f a ω) = fun ω => ⨆ a : D, f a.1.1 ω := by
    funext ω
    exact (hDd.ciSup' ((hc ω).comp continuous_subtype_val)).symm
  rw [heq]
  exact Measurable.iSup fun a => hm a.1.1

/-- The maximal coarse buffer increment of a continuous, pointwise measurable field is measurable. -/
theorem measurable_coarseBufferOsc {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {H : Space d → Ω → ℝ} (hm : ∀ z, Measurable (H z)) (hc : ∀ ω, Continuous (fun z => H z ω))
    (x₀ : Space d) (S R : ℝ) (K : ℕ) : Measurable (coarseBufferOsc H x₀ S R K) := by
  unfold coarseBufferOsc
  exact measurable_iSup_of_continuous (f := fun p : Space d × Space d × Space d => fun ω =>
    |H p.2.1 ω - H p.2.2 ω|) (fun p => ((hm p.2.1).sub (hm p.2.2)).abs)
    (fun ω => continuous_abs.comp (((hc ω).comp (continuous_fst.comp continuous_snd)).sub
      ((hc ω).comp (continuous_snd.comp continuous_snd)))) _

/-- **The one-point law of the sharp field at depth `K`**: `N(0, K log 2)`. -/
theorem bandVersion_point_hasLaw {d : ℕ} {κ : Rd d → ℝ} (hκ : IsLFPPKernel κ)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {W : WN d → Ω → ℝ} (hW : IsWhiteNoise P W)
    {K : ℕ} {H : Rd d → Ω → ℝ} (hH : IsBandVersion P W κ ((2 : ℝ) ^ (-(K : ℝ))) 1 H)
    (z : Rd d) :
    HasLaw (H z) (gaussianReal 0 ((K : ℝ) * Real.log 2).toNNReal) P := by
  have h1 := hW.hasLaw (ι := Unit) (fun _ => bandVec κ ((2 : ℝ) ^ (-(K : ℝ))) 1 z) (fun _ => 1)
  simp only [Finset.univ_unique, Finset.sum_singleton, one_mul, one_smul] at h1
  have ha : (0 : ℝ) < (2 : ℝ) ^ (-(K : ℝ)) := by positivity
  have ha1 : (2 : ℝ) ^ (-(K : ℝ)) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by simp)
  rw [norm_bandVec_sq hκ ha ha1 z, one_div, ← Real.rpow_neg (by norm_num), neg_neg,
    Real.log_rpow (by norm_num)] at h1
  exact h1.congr (hH.ae_eq z)

/-- **The SV-09.15 clauses for the sharp field at depth `K`.** One `H₀`, chosen before the noise
space, `K` and the center, bounds both `∫ e^{CG}` and `∫ e^{2CG}` by `H₀ e^{H₀ √K}`. -/
theorem oscillation_clauses_sharp {d : ℕ} [NeZero d] {κ : Rd d → ℝ} (hκ : IsLFPPKernel κ)
    {R S C : ℝ} (hR : 0 ≤ R) (hS : 0 ≤ S) (hC : 0 < C) :
    ∃ H₀ : ℝ, 0 ≤ H₀ ∧
      ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {W : WN d → Ω → ℝ},
      IsWhiteNoise P W → ∀ (K : ℕ) {H : Rd d → Ω → ℝ},
      IsBandVersion P W κ ((2 : ℝ) ^ (-(K : ℝ))) 1 H → ∀ x₀ : Rd d,
      Measurable (coarseBufferOsc H x₀ S R K) ∧
      Integrable (fun ω => Real.exp (C * coarseBufferOsc H x₀ S R K ω)) P ∧
      (∫ ω, Real.exp (C * coarseBufferOsc H x₀ S R K ω) ∂P) ≤
        H₀ * Real.exp (H₀ * Real.sqrt K) ∧
      Integrable (fun ω => Real.exp (2 * C * coarseBufferOsc H x₀ S R K ω)) P ∧
      (∫ ω, Real.exp (2 * C * coarseBufferOsc H x₀ S R K ω) ∂P) ≤
        H₀ * Real.exp (H₀ * Real.sqrt K) := by
  obtain ⟨H₁, hH₁, h1⟩ := sharp_coarse_osc_exp_moment hκ hR hS hC
  obtain ⟨H₂, hH₂, h2⟩ := sharp_coarse_osc_exp_moment hκ hR hS (by positivity : 0 < 2 * C)
  refine ⟨max H₁ H₂, le_max_of_le_left hH₁, ?_⟩
  intro Ω _ P W hW K H hH x₀
  have hmono : ∀ {A : ℝ}, 0 ≤ A → A ≤ max H₁ H₂ →
      A * Real.exp (A * Real.sqrt K) ≤ max H₁ H₂ * Real.exp (max H₁ H₂ * Real.sqrt K) :=
    fun hA hAM => mul_le_mul hAM (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_right hAM (Real.sqrt_nonneg _))) (Real.exp_pos _).le
      (hA.trans hAM)
  obtain ⟨i1, b1⟩ := h1 hW K hH x₀
  obtain ⟨i2, b2⟩ := h2 hW K hH x₀
  exact ⟨measurable_coarseBufferOsc hH.measurable hH.continuous x₀ S R K, i1,
    b1.trans (hmono hH₁ (le_max_left _ _)), i2, b2.trans (hmono hH₂ (le_max_right _ _))⟩

/-- **The exterior-product clauses (SV-09.13/17)** from the Proposition 8.2 core-budget moments
(`∫ Y^{4q} ≤ e^{C_Y L}`) and the Lemma 5.2 inverse-crossing moments (`∫ Z^{4q} ≤ C_Z`), with
`Eexp = max C_Y 0 / 2 + log (max C_Z 1) / 2` independent of the block and of `L ≥ 1`. -/
theorem exterior_product_clauses {Ω ι : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {Yb Zb : ι → Ω → ℝ} {L q : ℕ} (hL : 1 ≤ L) {CY CZ : ℝ}
    (hYm : ∀ S, Measurable (Yb S)) (hZm : ∀ S, Measurable (Zb S))
    (hY0 : ∀ S ω, 0 ≤ Yb S ω) (hZ0 : ∀ S ω, 0 ≤ Zb S ω)
    (hY : ∀ S, Integrable (fun ω => Yb S ω ^ (4 * q)) P ∧
      (∫ ω, Yb S ω ^ (4 * q) ∂P) ≤ Real.exp (CY * L))
    (hZ : ∀ S, Integrable (fun ω => Zb S ω ^ (4 * q)) P ∧ (∫ ω, Zb S ω ^ (4 * q) ∂P) ≤ CZ) :
    (∀ S, Measurable (fun ω => Yb S ω * Zb S ω)) ∧ (∀ ω S, 0 ≤ Yb S ω * Zb S ω) ∧
      (∀ S, Integrable (fun ω => (Yb S ω * Zb S ω) ^ (2 * q)) P) ∧
      (∀ S, (∫ ω, (Yb S ω * Zb S ω) ^ (2 * q) ∂P) ≤
        Real.exp ((max CY 0 / 2 + Real.log (max CZ 1) / 2) * L)) := by
  refine ⟨fun S => (hYm S).mul (hZm S), fun ω S => mul_nonneg (hY0 S ω) (hZ0 S ω),
    fun S => ?_, fun S => ?_⟩
  · exact (core_product_high_moment_le P (Yb S) (Zb S) q (hYm S).aestronglyMeasurable
      (hZm S).aestronglyMeasurable (ae_of_all _ (hY0 S)) (ae_of_all _ (hZ0 S)) (hY S).1
      (hZ S).1).1
  · obtain ⟨_, hbd⟩ := core_product_high_moment_le P (Yb S) (Zb S) q
      (hYm S).aestronglyMeasurable (hZm S).aestronglyMeasurable (ae_of_all _ (hY0 S))
      (ae_of_all _ (hZ0 S)) (hY S).1 (hZ S).1
    refine hbd.trans ?_
    have hLr : (1 : ℝ) ≤ L := by exact_mod_cast hL
    have hY' : Real.sqrt (∫ ω, Yb S ω ^ (4 * q) ∂P) ≤ Real.exp (max CY 0 / 2 * L) := by
      rw [show max CY 0 / 2 * L = (max CY 0 * L) / 2 by ring, ← sqrt_exp_eq_exp_half]
      exact Real.sqrt_le_sqrt ((hY S).2.trans (Real.exp_le_exp.mpr
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))))
    have hZ' : Real.sqrt (∫ ω, Zb S ω ^ (4 * q) ∂P) ≤
        Real.exp (Real.log (max CZ 1) / 2 * L) := by
      have h1 : Real.sqrt (∫ ω, Zb S ω ^ (4 * q) ∂P) ≤ Real.sqrt (max CZ 1) :=
        Real.sqrt_le_sqrt ((hZ S).2.trans (le_max_left _ _))
      have h2 : Real.sqrt (max CZ 1) = Real.exp (Real.log (max CZ 1) / 2) := by
        rw [← sqrt_exp_eq_exp_half, Real.exp_log (lt_of_lt_of_le one_pos (le_max_right _ _))]
      have h3 : Real.log (max CZ 1) / 2 ≤ Real.log (max CZ 1) / 2 * L := by
        have : 0 ≤ Real.log (max CZ 1) / 2 :=
          div_nonneg (Real.log_nonneg (le_max_right _ _)) (by norm_num)
        nlinarith
      exact h1.trans (h2 ▸ Real.exp_le_exp.mpr h3)
    calc _ ≤ Real.exp (max CY 0 / 2 * L) * Real.exp (Real.log (max CZ 1) / 2 * L) :=
          mul_le_mul hY' hZ' (Real.sqrt_nonneg _) (Real.exp_pos _).le
      _ = _ := by rw [← Real.exp_add]; ring_nf

end PositiveQMetric

#print axioms PositiveQMetric.measurable_iSup_of_continuous
#print axioms PositiveQMetric.measurable_coarseBufferOsc
#print axioms PositiveQMetric.bandVersion_point_hasLaw
#print axioms PositiveQMetric.oscillation_clauses_sharp
#print axioms PositiveQMetric.exterior_product_clauses
