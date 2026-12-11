import PositiveQMetric.S06.CountableNetworks
import PositiveQMetric.S09.NearMin
import PositiveQMetric.Prelim.E21SharpMoment
import PositiveQMetric.Field.ExponentBounds
import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import Mathlib.Probability.Moments.IntegrableExpMul
import Mathlib.Tactic

/-!
# Regularity of the literal network infimum

SV-09.6, paper Proposition 9.3, text lines 1875–1896, using the countable
family in Lemma 6.1, (6.2), text lines 1363–1384. The enumeration below is
chosen once for the deterministic geometry and works for every density,
barrier pair, normalization and penalty coefficient. Square integrability
uses a single deterministic competitor and a square-integrable field bound;
it does not use the concentration theorem being proved.
-/

noncomputable section

open Set MeasureTheory

namespace PositiveQMetric

/-- Convert the exact exponential-moment output of Lemma 2.5 to the
square-integrability needed below. Measurability follows from `log ∘ exp`;
the polynomial-moment conversion is Mathlib's proved MGF lemma. -/
theorem memLp_two_of_nonneg_exp_integrable
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]
    {V : Ω → ℝ} (hV : ∀ ω, 0 ≤ V ω)
    (hint : Integrable (fun ω => Real.exp (V ω)) P) : MemLp V 2 P := by
  have hVm : AEStronglyMeasurable V P := by
    have hm := hint.aestronglyMeasurable.aemeasurable.log
    simpa only [Real.log_exp] using hm.aestronglyMeasurable
  have hneg : Integrable (fun ω => Real.exp (-V ω)) P := by
    apply (integrable_const (1 : ℝ)).mono_nonneg
      hVm.aemeasurable.neg.exp.aestronglyMeasurable
    · exact Filter.Eventually.of_forall fun _ => Real.exp_nonneg _
    · exact Filter.Eventually.of_forall fun ω => by
        simpa using Real.exp_le_one_iff.mpr (neg_nonpos.mpr (hV ω))
  have hpos' : Integrable (fun ω => Real.exp ((1 : ℝ) * V ω)) P := by simpa using hint
  have hneg' : Integrable (fun ω => Real.exp (-(1 : ℝ) * V ω)) P := by simpa using hneg
  apply (memLp_two_iff_integrable_sq hVm).mpr
  exact ProbabilityTheory.integrable_pow_of_integrable_exp_mul (by norm_num : (1 : ℝ) ≠ 0)
    hpos' hneg' 2

/-- The literal sharp-field compact supremum in Lemma 2.5 belongs to
`L²`, by specialization of its already proved exponential moments. -/
theorem sharp_field_compact_sup_memLp_two
    {d : ℕ} [NeZero d] {κ : HigherDimLFPP.Rd d → ℝ}
    (hκ : HigherDimLFPP.IsLFPPKernel κ) {R : ℝ} (hR : 0 ≤ R)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {W : HigherDimLFPP.WN d → Ω → ℝ} (hW : IsWhiteNoise P W)
    {a : ℝ} (ha : 0 < a) (ha₁ : a ≤ 1)
    {H : HigherDimLFPP.Rd d → Ω → ℝ}
    (hH : HigherDimLFPP.IsBandVersion P W κ a 1 H) (x₀ : HigherDimLFPP.Rd d) :
    MemLp (fun ω => ⨆ z : HigherDimLFPP.Osc.box x₀ R, |H z ω|) 2 P := by
  let _ : IsProbabilityMeasure P := hW.isProbabilityMeasure
  let _ : Nonempty (HigherDimLFPP.Osc.box x₀ R) :=
    ⟨⟨x₀, fun _ => by simpa using hR⟩⟩
  obtain ⟨C, hC, hmoment⟩ := sharp_field_exp_sup_abs hκ hR (by norm_num : (0 : ℝ) < 1)
  have hint := (hmoment hW ha ha₁ hH x₀).1
  simp only [one_mul] at hint
  exact memLp_two_of_nonneg_exp_integrable
    (fun _ => Real.iSup_nonneg fun _ => abs_nonneg _) hint

/-- The actual compact-mollifier supremum also has a square-integrable
norm, using F-0's proved Fernique bound for that same convolution. -/
theorem compactMollifiedField_norm_memLp_two (d : Dimension)
    (ρ : Mollifier d.1) (ε : Scale) (K : TopologicalSpace.Compacts (Space d.1)) :
    MemLp (fun h => ‖compactMollifiedField ρ ε K h‖) 2 (wholeSpaceLaw d) := by
  obtain ⟨c, hc, hint⟩ := compactMollifiedField_fernique d ρ ε K
  have hm := (measurable_compactMollifiedField ρ ε K).norm
  apply (memLp_two_iff_integrable_sq hm.aestronglyMeasurable).mpr
  apply (hint.div_const c).mono_nonneg (hm.pow_const 2).aestronglyMeasurable
  · exact Filter.Eventually.of_forall fun _ => sq_nonneg _
  · apply Filter.Eventually.of_forall
    intro h
    apply (le_div_iff₀ hc).mpr
    have he := Real.add_one_le_exp (c * ‖compactMollifiedField ρ ε K h‖ ^ 2)
    nlinarith only [he]

/-- A deterministic enumeration represents the unrestricted source infimum
simultaneously for all parameters. -/
theorem exists_network_enumeration {d : ℕ} (T : NetworkGeometry d) :
    ∃ G : ℕ → MarkedPolygonalNetwork T,
      ∀ (w : NetworkDensity d) (Z : Fin 2 → NetworkBarrier d)
        (C : Scale) (lam : NetworkPenaltyParameter),
        networkF T w Z C lam = ⨅ k, (G k).objective w Z C lam := by
  obtain ⟨S, hS, hSne, hInf⟩ := exists_countable_network_family T
  obtain ⟨G, hG⟩ := hS.exists_eq_range hSne
  refine ⟨G, fun w Z C lam => ?_⟩
  rw [← hInf w Z C lam, hG, ← Set.range_comp]
  rfl

/-- The exact network objective is measurable, with a measurable least
near-minimizer in one fixed countable family. -/
theorem measurable_networkF_and_nearMinIndex
    {d : ℕ} (T : NetworkGeometry d) {Ω : Type*} [MeasurableSpace Ω]
    (w : Ω → NetworkDensity d) (Z : Fin 2 → Ω → NetworkBarrier d)
    (hw : Measurable w) (hZ : ∀ i, Measurable (Z i))
    (C : Scale) (lam : NetworkPenaltyParameter) :
    Measurable (fun ω => networkF T (w ω) (fun i => Z i ω) C lam) ∧
      ∃ G : ℕ → MarkedPolygonalNetwork T, ∀ ε > 0,
        ∃ k : Ω → ℕ, Measurable k ∧
          ∀ ω, (G (k ω)).objective (w ω) (fun i => Z i ω) C lam <
            networkF T (w ω) (fun i => Z i ω) C lam + ε := by
  obtain ⟨G, hG⟩ := exists_network_enumeration T
  let F : Ω → ℝ := fun ω => networkF T (w ω) (fun i => Z i ω) C lam
  let J : ℕ → Ω → ℝ := fun k ω => (G k).objective (w ω) (fun i => Z i ω) C lam
  have hJF : ∀ ω, F ω = ⨅ k, J k ω := fun ω => hG _ _ _ _
  have hJ : ∀ k, Measurable (J k) := fun k => (G k).measurable_objective hw hZ C lam
  have hF : Measurable F := by
    have hFeq : F = fun ω => ⨅ k, J k ω := funext hJF
    rw [hFeq]
    exact Measurable.iInf hJ
  refine ⟨hF, G, fun ε hε => ?_⟩
  exact ⟨countableNearMinIndex J F hJF hε,
    measurable_countableNearMinIndex J F hJF hJ hF hε,
    countableNearMinIndex_spec J F hJF hε⟩

/-- The three nonnegative terms of the actual near-minimizing objective
inherit the common `2 F` budget. -/
theorem network_nearMin_component_budgets {d : ℕ} {T : NetworkGeometry d}
    (G : MarkedPolygonalNetwork T) (w : NetworkDensity d)
    (Z : Fin 2 → NetworkBarrier d) (C : Scale) (lam : NetworkPenaltyParameter)
    {ε : ℝ} (hεC : ε ≤ 2 * C.val)
    (hnear : G.objective w Z C lam ≤ networkF T w Z C lam + ε) :
    (G.graph.mass (fun x => ENNReal.ofReal (w.val x))).toReal ≤
        2 * networkF T w Z C lam ∧
      C.val * Real.exp (lam.val * G.penalty (Z 0) 0) ≤
        2 * networkF T w Z C lam ∧
      C.val * Real.exp (lam.val * G.penalty (Z 1) 1) ≤
        2 * networkF T w Z C lam :=
  nearMin_component_budgets ENNReal.toReal_nonneg
    (mul_nonneg C.property.le (Real.exp_nonneg _))
    (mul_nonneg C.property.le (Real.exp_nonneg _)) hnear hεC
    (networkF_ge_two T w Z C lam)

/-- A single deterministic network bounds the infimum by an exponential of
the compact field bound. Its geometric mass coefficient is deterministic. -/
theorem networkF_le_compact_exponential {d : ℕ} {T : NetworkGeometry d}
    (G : MarkedPolygonalNetwork T) (w : NetworkDensity d)
    (Z : Fin 2 → NetworkBarrier d) (C : Scale) (lam : NetworkPenaltyParameter)
    {V : ℝ} (hV : 0 ≤ V)
    (hw : ∀ x ∈ G.graph.trace, w.val x ≤ Real.exp V)
    (hZ : ∀ i, ∀ x ∈ (G.mark i).trace, (Z i).val x ≤ V) :
    networkF T w Z C lam ≤
      (((Measure.hausdorffMeasure 1).real G.graph.trace) + 2 * C.val) *
        Real.exp (lam.val * V) := by
  let μ : Measure (Space d) := (Measure.hausdorffMeasure 1).restrict G.graph.trace
  have : IsFiniteMeasure μ :=
    ⟨by simpa [μ] using G.graph.hausdorff_trace_lt_top⟩
  have hwint : Integrable w.val μ :=
    Integrable.of_bound w.val.continuous.measurable.aestronglyMeasurable
      (Real.exp V) ((ae_restrict_iff' G.graph.measurableSet_trace).mpr
        (Filter.Eventually.of_forall fun x hx => by
          rw [Real.norm_eq_abs, abs_of_pos (w.property x)]
          exact hw x hx))
  have hm : (G.graph.mass (fun x => ENNReal.ofReal (w.val x))).toReal ≤
      (Measure.hausdorffMeasure 1).real G.graph.trace * Real.exp V := by
    rw [G.graph.mass_toReal_eq_integral]
    have hh := integral_mono_ae hwint (integrable_const (Real.exp V))
      ((ae_restrict_iff' G.graph.measurableSet_trace).mpr
        (Filter.Eventually.of_forall fun x hx => hw x hx))
    simpa only [integral_const, smul_eq_mul, μ, measureReal_restrict_apply_univ] using hh
  have hp (i : Fin 2) : G.penalty (Z i) i ≤ V :=
    sectionPenalty_le_bound (T.interval_pos i) (G.mark i).isCompact_trace
      (T.continuous_coord i) (Z i).val.continuous (hZ i) (G.covers i)
  have hlam : 0 ≤ lam.val := le_trans zero_le_one lam.property
  have heV : Real.exp V ≤ Real.exp (lam.val * V) :=
    Real.exp_le_exp.mpr (by nlinarith [lam.property])
  have hm' := hm.trans (mul_le_mul_of_nonneg_left heV (measureReal_nonneg))
  have hp' (i : Fin 2) := mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (hp i) hlam)) C.property.le
  have hf := networkF_le_objective T w Z C lam G
  dsimp [MarkedPolygonalNetwork.objective] at hf
  nlinarith [hp' 0, hp' 1]

/-- SV-09.6 square integrability before concentration. The input is the
square-integrable compact field bound provided by Lemma 2.5, rather than a
concentration or integrability assumption on the network infimum. -/
theorem memLp_log_networkF_of_compact_bound
    {d : ℕ} {T : NetworkGeometry d} {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsFiniteMeasure P]
    (G : MarkedPolygonalNetwork T) (w : Ω → NetworkDensity d)
    (Z : Fin 2 → Ω → NetworkBarrier d)
    (hw : Measurable w) (hZ : ∀ i, Measurable (Z i))
    (C : Scale) (lam : NetworkPenaltyParameter) (V : Ω → ℝ)
    (hVm : MemLp V 2 P) (hV : ∀ ω, 0 ≤ V ω)
    (hwV : ∀ ω, ∀ x ∈ G.graph.trace, (w ω).val x ≤ Real.exp (V ω))
    (hZV : ∀ ω i, ∀ x ∈ (G.mark i).trace, (Z i ω).val x ≤ V ω) :
    MemLp (fun ω => Real.log (networkF T (w ω) (fun i => Z i ω) C lam)) 2 P := by
  obtain ⟨D, hDdef⟩ : ∃ D : ℝ,
      D = (Measure.hausdorffMeasure 1).real G.graph.trace + 2 * C.val := ⟨_, rfl⟩
  have hD : 0 < D := by
    rw [hDdef]
    exact add_pos_of_nonneg_of_pos measureReal_nonneg (by linarith [C.property])
  have hF := (measurable_networkF_and_nearMinIndex T w Z hw hZ C lam).1
  obtain ⟨c₀, hc₀⟩ : ∃ c₀ : ℝ, c₀ = |Real.log (2 * C.val)| + |Real.log D| := ⟨_, rfl⟩
  have hconst : MemLp (fun _ : Ω => c₀) 2 P := memLp_const c₀
  have hlin : MemLp (fun ω => lam.val * V ω) 2 P := hVm.const_mul lam.val
  have hbound : MemLp (fun ω => c₀ + lam.val * V ω) 2 P := hconst.add hlin
  refine hbound.mono' hF.log.aestronglyMeasurable (Filter.Eventually.of_forall fun ω => ?_)
  have hC2 : 0 < 2 * C.val := by linarith [C.property]
  have hlo : Real.log (2 * C.val) ≤
      Real.log (networkF T (w ω) (fun i => Z i ω) C lam) :=
    Real.log_le_log hC2 (networkF_ge_two T (w ω) (fun i => Z i ω) C lam)
  have hup : networkF T (w ω) (fun i => Z i ω) C lam ≤ D * Real.exp (lam.val * V ω) := by
    rw [hDdef]
    exact networkF_le_compact_exponential G (w ω) (fun i => Z i ω) C lam
      (hV ω) (hwV ω) (hZV ω)
  have hhi : Real.log (networkF T (w ω) (fun i => Z i ω) C lam) ≤
      Real.log D + lam.val * V ω := by
    have h := Real.log_le_log (networkF_pos T (w ω) (fun i => Z i ω) C lam) hup
    rwa [Real.log_mul hD.ne' (Real.exp_ne_zero _), Real.log_exp] at h
  have hlamV : 0 ≤ lam.val * V ω :=
    mul_nonneg (le_trans zero_le_one lam.property) (hV ω)
  have h1 := le_abs_self (Real.log D)
  have h2 := neg_abs_le (Real.log (2 * C.val))
  have h3 := abs_nonneg (Real.log D)
  have h4 := abs_nonneg (Real.log (2 * C.val))
  generalize Real.log (networkF T (w ω) (fun i => Z i ω) C lam) = y at hlo hhi ⊢
  rw [hc₀, Real.norm_eq_abs, abs_le]
  exact ⟨by linarith, by linarith⟩

end PositiveQMetric

#print axioms PositiveQMetric.exists_network_enumeration
#print axioms PositiveQMetric.measurable_networkF_and_nearMinIndex
#print axioms PositiveQMetric.network_nearMin_component_budgets
#print axioms PositiveQMetric.networkF_le_compact_exponential
#print axioms PositiveQMetric.memLp_log_networkF_of_compact_bound
