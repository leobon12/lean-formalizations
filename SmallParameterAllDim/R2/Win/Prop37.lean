import HigherDimLQGContinuity.Seed.Prop37
import SmallParameterAllDim.R2.Gen.Prop37
import SmallParameterAllDim.R2.Win.Defs

/-!
# Proposition 3.7 on a small window, every `d ≥ 2` (packet RB-WIN, route R2)

HDLC's `prop37Shape_of` (forked for `2 ≤ d` in `R2/Gen/Prop37.lean`) proves `Prop37Shape d` one window end `ξ̄` at a
time: at each `ξ̄` it uses only `Prop35Shape d ξ̄` and `UniformEstimates d ξ̄ s` (`s ∈ [1, 10]`). `prop37At_of` is that
per-window body (verbatim; the only edits: the binder line, and `intro ξbar h0 hsub` / `hU'`'s definition dropped
because the inputs are now given at `ξ̄`).

* `prop37ShapeSmall_of_inputs`: `2 ≤ d`, `LeadsInput d` and `UniformEstimatesSmall d ξ₀ s` (`s ∈ [1, 10]`) give
  `Prop37ShapeSmall d ξ₀` (Proposition 3.5 at each window end from RB-GEN's `prop35_of_inputs`).
* `prop37ShapeSmall_of_three`: for `d ≥ 3`, every `ξ₀` (coercion of `Gen.prop37Shape_of_three`, which equals HDLC's
  `prop37Shape_of_prop35 …`).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

namespace SmallParameterAllDim.R2.Win

open HigherDimLQGContinuity
open SmallParameterAllDim.R2.Gen (LeadsInput prop35_of_inputs leadsInput_of_three prop37Shape_of_three)

section

open MeasureTheory Filter Topology Set Metric
open scoped ENNReal
open HigherDimLQGMetric
open HigherDimLFPP (Rd)

/-- **Proposition 3.7 at one window end** (the body of `prop37Shape_of`, every `d ≥ 2`): Proposition 3.5 and the
uniform estimates on `(0, ξ̄]` give `Prop37At d ξ̄`. -/
theorem prop37At_of {d : ℕ} (hd : 2 ≤ d) {ξbar : ℝ}
    (h35 : Prop35Shape d ξbar) (hU' : ∀ s ∈ Icc (1 : ℝ) 10, UniformEstimates d ξbar s) :
    Prop37At d ξbar := by
  have hd2 : 2 ≤ d := by omega
  obtain ⟨ps, cs, hps, hcs, -, hS⟩ := prop37_of_seed hd2 hU'
  have h37 := prop37 hd2 hU' h35
  refine ⟨min ps (1 / 2), cs, lt_min hps (by norm_num), (min_le_right _ _).trans_lt (by norm_num), hcs,
    fun R hR => ?_⟩
  obtain ⟨M₁, C₁, c₁, hM₁, hC₁, hc₁, hS'⟩ := hS 1 R le_rfl hR
  obtain ⟨B, M₂, C₂, c₂, hB, hM₂, hC₂, hc₂, hG⟩ := h37 R hR
  have hcpos : 0 < min (min c₁ c₂) 1 := lt_min (lt_min hc₁ hc₂) one_pos
  refine ⟨B, max M₁ M₂, max (max C₁ C₂) 1, min (min c₁ c₂) 1, hB, lt_max_of_lt_left hM₁, hcpos,
    min_le_right _ _, le_max_right _ _, ?_⟩
  intro a ha ξ hξ η hη D E hD hE δ hδ hδ8 n hn hdrift hbranch
  have hC1 : 1 ≤ max (max C₁ C₂) 1 := le_max_right _ _
  have hδ0 : 0 ≤ δ := hδ.le
  rcases hbranch with hGb | hSb
  · -- (G): Proposition 3.7 with its constants
    obtain ⟨hdepth, hbound⟩ := p8b_const_mono (M₁ := M₂) (C₁ := C₂) (c₁ := c₂) hδ hδ8 hC₂ hcpos
      (le_max_right _ _) ((le_max_right _ _).trans (le_max_left _ _)) hC1
      ((min_le_left _ _).trans (min_le_right _ _)) hn
    have hG' : |ξ - η| ≤ Real.exp (-(C₂ * a ^ (-B) * δ ^ (-B))) := by
      refine hGb.trans (Real.exp_le_exp.2 ?_)
      have hpos : 0 ≤ a ^ (-B) * δ ^ (-B) :=
        mul_nonneg (Real.rpow_pos_of_pos ha.1 _).le (Real.rpow_pos_of_pos hδ _).le
      have hCC : C₂ ≤ max (max C₁ C₂) 1 := (le_max_right _ _).trans (le_max_left _ _)
      have := mul_le_mul_of_nonneg_right hCC hpos
      have e1 : C₂ * a ^ (-B) * δ ^ (-B) = C₂ * (a ^ (-B) * δ ^ (-B)) := by ring
      have e2 : max (max C₁ C₂) 1 * a ^ (-B) * δ ^ (-B) = max (max C₁ C₂) 1 * (a ^ (-B) * δ ^ (-B)) := by
        ring
      rw [e1, e2]
      linarith
    have hdr : |ξ - η| * n ≤ c₂ * δ := hdrift.trans (mul_le_mul_of_nonneg_right
      ((min_le_left _ _).trans (min_le_right _ _)) hδ0)
    exact (hG a ha ξ hξ η hη D E hD hE δ hδ hδ8 n hG' hdepth hdr).trans (ENNReal.ofReal_le_ofReal hbound)
  · -- (S): Proposition 3.7 with a supplied seed, at `R_s = 1`
    obtain ⟨hdepth, hbound⟩ := p8b_const_mono (M₁ := M₁) (C₁ := C₁) (c₁ := c₁) hδ hδ8 hC₁ hcpos
      (le_max_left _ _) ((le_max_left _ _).trans (le_max_left _ _)) hC1
      ((min_le_left _ _).trans (min_le_left _ _)) hn
    have hdr : |ξ - η| * n ≤ c₁ * δ := hdrift.trans (mul_le_mul_of_nonneg_right
      ((min_le_left _ _).trans (min_le_left _ _)) hδ0)
    have hξ' : ξ ∈ Ioc (0 : ℝ) ξbar := ⟨ha.1.trans_le hξ.1, hξ.2⟩
    have hη' : η ∈ Ioc (0 : ℝ) ξbar := ⟨ha.1.trans_le hη.1, hη.2⟩
    have hSb' : pinLaw d 10 {g | ENNReal.ofReal (cs * δ) < supDistLU d 1 (rho D g).1 (rho E g).1} ≤
        ENNReal.ofReal ps := hSb.trans (ENNReal.ofReal_le_ofReal (min_le_left _ _))
    exact (hS' ξ hξ' η hη' D E hD hE δ hδ hδ8 n hSb' hdepth hdr).trans (ENNReal.ofReal_le_ofReal hbound)

end

/-- **RB-WIN (1).** For every `d ≥ 2` and every `ξ₀`, the two-leads input and the small-window uniform estimates give
Proposition 3.7 on the window: `Prop37ShapeSmall d ξ₀`. -/
theorem prop37ShapeSmall_of_inputs {d : ℕ} (hd : 2 ≤ d) (hlead : LeadsInput d) {ξ₀ : ℝ}
    (hU : ∀ s ∈ Set.Icc (1 : ℝ) 10, UniformEstimatesSmall d ξ₀ s) :
    Prop37ShapeSmall d ξ₀ := fun ξbar h0 hle hsub =>
  prop37At_of hd (prop35_of_inputs hd hlead ⟨h0, hsub⟩ fun s hs => hU s hs ξbar ⟨h0, hsub⟩ hle)
    fun s hs => hU s hs ξbar ⟨h0, hsub⟩ hle

/-- At `d ≥ 3`, `Prop37ShapeSmall d ξ₀` holds for every `ξ₀` (HDLC's Proposition 3.7). -/
theorem prop37ShapeSmall_of_three {d : ℕ} (hd : 3 ≤ d) (ξ₀ : ℝ) : Prop37ShapeSmall d ξ₀ :=
  prop37ShapeSmall_of_prop37Shape (prop37Shape_of_three hd) ξ₀

/-- The small-window statements at every `ξ₀` give back the full `Prop37Shape d`. -/
theorem prop37Shape_of_small {d : ℕ} (hP : ∀ ξ₀ : ℝ, Prop37ShapeSmall d ξ₀) : Prop37Shape d :=
  (prop37Shape_iff_forall_small d).2 hP

end SmallParameterAllDim.R2.Win
