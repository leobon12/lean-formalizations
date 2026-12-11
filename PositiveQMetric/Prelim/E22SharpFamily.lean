import PositiveQMetric.Prelim.E22FamilyCover
import PositiveQMetric.Prelim.E22ReverseCover
import PositiveQMetric.Prelim.E22SimilarityQuantile
import PositiveQMetric.Prelim.E22Levels
import PositiveQMetric.Prelim.E22ChainLevel
import PositiveQMetric.Prelim.E22CopyBound

/-! Lemma 2.7 for sharp fields, every real positive logarithmic cutoff,
and every fixed reference quantile. No exponent or Q assumption occurs. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set
open HigherDimLFPP HigherDimLFPP.Conc
open scoped ENNReal BigOperators

namespace PositiveQMetric

theorem e22_sharp_buffered_family
    {d : ℕ} (hd : 2 ≤ d) {ι : Type*} (G : E22BufferedFamily d ι)
    {κ : Rd d → ℝ} (hκ : IsLFPPKernel κ) {ξ : ℝ} (hξ : 0 < ξ)
    {p q : ℝ≥0∞} (hp0 : 0 < p) (hp1 : p < 1) (hq0 : 0 < q) (hq1 : q < 1) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {W : WN d → Ω → ℝ},
      IsWhiteNoise P W → ∀ {a : ℝ}, 0 < a → a < 1 →
      ∀ {H : Rd d → Ω → ℝ}, IsBandVersion P W κ a 1 H →
      ∀ i : ι,
        |Real.log (LQGMetric.lowerQuantile
            (P.map fun ω => lfppDistOn ξ (fun z => H z ω) (G.domain i) (G.x i) (G.y i)) p) -
          Real.log (LQGMetric.lowerQuantile
            (P.map fun ω => lfppDistance d ξ (fun z => H z ω)) q)| ≤
          C * Real.sqrt (Real.log (1 / a) + 1) := by
  classical
  letI : NeZero d := ⟨by omega⟩
  obtain ⟨r, L, hr, hr1, hL, hcover⟩ := e22_buffered_family_cover hd G
  choose c O hj hchain using hcover
  let I := Fin G.segments × (Fin L × Fin 2)
  haveI : Nonempty (Fin G.segments) := ⟨⟨0, G.segments_pos⟩⟩
  haveI : Nonempty (Fin L) := ⟨⟨0, hL⟩⟩
  haveI : Nonempty I := inferInstance
  obtain ⟨high₁, hh₁0, hh₁1, hbudget₁⟩ := e22_chain_probability_level (Fintype.card I) hp0 hp1
  obtain ⟨δ₁, lo₁, hi₁, hδ₁0, hδ₁1, hlo₁0, hlo₁1, hhi₁0, hhi₁1, hup₁, hlow₁⟩ :=
    e22_probability_margins hh₁0 hh₁1
  obtain ⟨A, hA, hforward⟩ := e22_similarity_quantiles hκ (R := 2) (by norm_num) hr hr1 hξ
    hδ₁0 hδ₁1 hh₁0 hh₁1 hq0 hq1 hlo₁0 hlo₁1 hhi₁0 hhi₁1 hup₁ hlow₁
  obtain ⟨M, hM⟩ := exists_nat_gt ((2 * G.R + 1) / G.separation)
  have hMpos : 0 < M := by
    have hpos : (0 : ℝ) < (2 * G.R + 1) / G.separation := by
      exact div_pos (by nlinarith [G.R_pos]) G.separation_pos
    exact_mod_cast hpos.trans hM
  have hbig : 2 * G.R + 1 < (M : ℝ) * G.separation := by
    have h := (div_lt_iff₀ G.separation_pos).mp hM
    nlinarith
  let ρ := min (1 / ((M : ℝ) * (2 * G.R))) 1
  have hMr : (0 : ℝ) < M := by exact_mod_cast hMpos
  have hρ : 0 < ρ := lt_min
    (one_div_pos.mpr (mul_pos hMr (mul_pos (by norm_num) G.R_pos))) zero_lt_one
  have hρ1 : ρ ≤ 1 := min_le_right _ _
  haveI : Nonempty (Fin M) := ⟨⟨0, hMpos⟩⟩
  obtain ⟨high₂, hh₂0, hh₂1, hbudget₂⟩ := e22_chain_probability_level M hq0 hq1
  obtain ⟨δ₂, lo₂, hi₂, hδ₂0, hδ₂1, hlo₂0, hlo₂1, hhi₂0, hhi₂1, hup₂, hlow₂⟩ :=
    e22_probability_margins hh₂0 hh₂1
  obtain ⟨B, hB, hreverse⟩ := e22_similarity_quantiles hκ G.R_pos.le hρ hρ1 hξ
    hδ₂0 hδ₂1 hh₂0 hh₂1 hp0 hp1 hlo₂0 hlo₂1 hhi₂0 hhi₂1 hup₂ hlow₂
  let C₁ := |Real.log r| + Real.log (Fintype.card I : ℝ) + A
  let C₂ := |Real.log ρ| + Real.log (M : ℝ) + B
  have hlogI : 0 ≤ Real.log (Fintype.card I : ℝ) :=
    Real.log_nonneg (by exact_mod_cast (Fintype.card_pos : 0 < Fintype.card I))
  have hlogM : 0 ≤ Real.log (M : ℝ) := Real.log_nonneg (by exact_mod_cast hMpos)
  have hC₁ : 0 < C₁ := by dsimp [C₁]; positivity
  have hC₂ : 0 < C₂ := by dsimp [C₂]; positivity
  refine ⟨C₁ + C₂, by positivity, ?_⟩
  intro Ω _ P W hW a ha ha1 H hH i
  have := hW.isProbabilityMeasure
  let S := Real.sqrt (Real.log (1 / a) + 1)
  have hS : 1 ≤ S :=
    Real.one_le_sqrt.mpr (by have := Real.log_nonneg ((one_le_div ha).mpr ha1.le); linarith)
  have hS0 : 0 ≤ S := Real.sqrt_nonneg _
  have hxy : G.x i ≠ G.y i := by
    intro heq
    have h := G.separated i
    rw [← heq, sub_self, norm_zero] at h
    exact (not_le.mpr G.separation_pos) h
  have hrefxy : (0 : Rd d) ≠ e₁ d := (e₁_ne_zero (by omega)).symm
  have hrefBox : cube d ⊆ Osc.box (0 : Rd d) 2 := by
    intro z hz j
    simpa only [PiLp.zero_apply, sub_zero] using (hz j).le
  have hUBox : G.domain i ⊆ Osc.box (0 : Rd d) G.R := by
    intro z hz j
    simpa only [PiLp.zero_apply, sub_zero] using
      (HigherDimLFPP.DGZ.abs_apply_le_norm z j).trans (G.bounded i z hz)
  let D := fun ω => lfppDistOn ξ (fun z => H z ω) (G.domain i) (G.x i) (G.y i)
  let Y := fun ω => lfppDistance d ξ (fun z => H z ω)
  have hD : AEMeasurable D P := (measurable_lfppDistOn hH.continuous hH.measurable (G.isOpen i) ξ _ _).aemeasurable
  have hY : AEMeasurable Y P := (measurable_lfppDistance hH.continuous hH.measurable ξ).aemeasurable
  have hDpos : ∀ᵐ ω ∂P, 0 < D ω := ae_of_all _ fun ω => lfppDistOn_pos (hH.continuous ω) hxy (hj i)
  have hYpos : ∀ᵐ ω ∂P, 0 < Y ω := ae_of_all _ fun ω => by
    simpa only [Y, lfppDistance_eq_lfppDistOn] using
      (lfppDistOn_pos (ζ := ξ) (hH.continuous ω) hrefxy (pcwJoined_cube d))
  let copy₁ : I → Ω → ℝ := fun j ω => lfppDistance d ξ (fun w => H (c i j + r • O i j w) ω)
  have hc₁ (j : I) : ∀ ω, Continuous fun w => H (c i j + r • O i j w) ω :=
    fun ω => (hH.continuous ω).comp (continuous_const.add ((O i j).continuous.const_smul r))
  have hm₁ (j : I) : AEMeasurable (copy₁ j) P :=
    (measurable_lfppDistance (hc₁ j) (fun _ => hH.measurable _) ξ).aemeasurable
  have hp₁ (j : I) : ∀ᵐ ω ∂P, 0 < copy₁ j ω := ae_of_all _ fun ω => by
    simpa only [copy₁, lfppDistance_eq_lfppDistOn] using
      (lfppDistOn_pos (ζ := ξ) (hc₁ j ω) hrefxy (pcwJoined_cube d))
  have hcomp₁ (j : I) : |Real.log (LQGMetric.lowerQuantile (P.map (copy₁ j)) high₁) -
      Real.log (LQGMetric.lowerQuantile (P.map Y) q)| ≤ A * S := by
    simpa only [copy₁, Y, lfppDistance_eq_lfppDistOn, S] using
      hforward hW ha ha1 hH (isOpen_cube d) hrefBox hrefxy (pcwJoined_cube d)
        (O i j) (c i j) hr le_rfl hr1
  have hupper := e22_log_quantile_bound_of_copies hD hY hDpos hYpos copy₁ hm₁ hp₁
    hr hr le_rfl hr1 hA.le hS (fun ω => hchain i ξ (fun z => H z ω) (hH.continuous ω))
    hp0 hp1 hq0 hq1 hh₁0 hh₁1 hbudget₁ hcomp₁
  have hxR := G.bounded i _ (hj i).mem_left
  have hyR := G.bounded i _ (hj i).mem_right
  have hsep' : ‖G.y i - G.x i‖ ≤ 2 * G.R :=
    (norm_sub_le _ _).trans (by linarith)
  have hbound : ∀ z ∈ G.domain i, ‖z - G.x i‖ ≤ 2 * G.R := by
    intro z hz
    have hzR := G.bounded i z hz
    exact (norm_sub_le _ _).trans (by linarith)
  obtain ⟨r', c', O', hr', hρ', hr's, hback⟩ := e22_reverse_cover (by omega) hMpos
    G.separation_pos (G.separated i) hsep' hbound (by linarith) (hj i)
  have hr'1 : r' ≤ 1 := by
    have hMs : 0 < (M : ℝ) * G.separation := by linarith [G.R_pos]
    exact hr's.trans ((div_le_one hMs).mpr (by linarith [G.R_pos]))
  have hρr' : ρ ≤ r' := (min_le_left _ _).trans hρ'
  let copy₂ : Fin M → Ω → ℝ := fun j ω =>
    lfppDistOn ξ (fun w => H (c' j + r' • O' w) ω) (G.domain i) (G.x i) (G.y i)
  have hc₂ (j : Fin M) : ∀ ω, Continuous fun w => H (c' j + r' • O' w) ω :=
    fun ω => (hH.continuous ω).comp (continuous_const.add (O'.continuous.const_smul r'))
  have hm₂ (j : Fin M) : AEMeasurable (copy₂ j) P :=
    (measurable_lfppDistOn (hc₂ j) (fun _ => hH.measurable _) (G.isOpen i) ξ _ _).aemeasurable
  have hp₂ (j : Fin M) : ∀ᵐ ω ∂P, 0 < copy₂ j ω :=
    ae_of_all _ fun ω => lfppDistOn_pos (hc₂ j ω) hxy (hj i)
  have hcomp₂ (j : Fin M) : |Real.log (LQGMetric.lowerQuantile (P.map (copy₂ j)) high₂) -
      Real.log (LQGMetric.lowerQuantile (P.map D) p)| ≤ B * S :=
    hreverse hW ha ha1 hH (G.isOpen i) hUBox hxy (hj i) O' (c' j) hr' hρr' hr'1
  have hlower := e22_log_quantile_bound_of_copies hY hD hYpos hDpos copy₂ hm₂ hp₂
    hr' hρ hρr' hr'1 hB.le hS (fun ω => hback ξ (fun z => H z ω) (hH.continuous ω))
    hq0 hq1 hp0 hp1 hh₂0 hh₂1 (by simpa using hbudget₂) hcomp₂
  change |Real.log (LQGMetric.lowerQuantile (P.map D) p) -
    Real.log (LQGMetric.lowerQuantile (P.map Y) q)| ≤ (C₁ + C₂) * S
  change _ ≤ C₁ * S at hupper
  simp only [Fintype.card_fin] at hlower
  change _ ≤ C₂ * S at hlower
  rw [abs_le]
  constructor <;> nlinarith [mul_nonneg hC₁.le hS0, mul_nonneg hC₂.le hS0]

end PositiveQMetric

#print axioms PositiveQMetric.e22_sharp_buffered_family
