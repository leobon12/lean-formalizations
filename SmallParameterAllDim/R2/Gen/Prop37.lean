import HigherDimLQGContinuity.Seed.Prop37
import HigherDimLQGContinuity.Discharge.Estimates
import SmallParameterAllDim.R2.Gen.Prop35

/-!
# Proposition 3.7 in the form used by §5, every `d ≥ 2`, from named inputs

Packet RB-P37V (route R2, `blueprint/RB.md` §6 row RB-P37). HDLC's `prop37Shape_of` (`Seed/Prop37.lean:123`) is stated
for `3 ≤ d`, but its body uses `hd` only through `have hd2 : 2 ≤ d := by omega` (it calls `prop37_of_seed` and `prop37`,
both already `2 ≤ d`). The fork below is a verbatim copy with `(hd : 3 ≤ d)` replaced by `(hd : 2 ≤ d)` (0 changed
proof lines).

* `prop37Shape_of` (fork): `Prop35Shape` and the uniform estimates at every positive subcritical `ξ̄` give
  `Prop37Shape d`, for `2 ≤ d`.
* `prop37Shape_of_inputs`: `2 ≤ d`, the two-leads input `LeadsInput d` and the uniform-estimates family
  (`∀ ξ̄ ∈ subcritSet d, ∀ s ∈ [1, 10], UniformEstimates d ξ̄ s`) give `Prop37Shape d` (Proposition 3.5 from
  RB-GEN's `prop35_of_inputs`).
* `prop37Shape_of_three`: for `d ≥ 3` the inputs are discharged by HDLC (`Routing.exists_leads`,
  `uniformEstimates_holds`); same statement as HDLC's `prop37Shape_of_prop35 hd (fun _ h0 hsub => prop35_of …)`
  (`Discharge/Theorem11.lean:50`).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

namespace SmallParameterAllDim.R2.Gen

open HigherDimLQGContinuity

/-! ### Fork of `HigherDimLQGContinuity/Seed/Prop37.lean` (`prop37Shape_of`) -/

section

open MeasureTheory Filter Topology Set Metric
open scoped ENNReal
open HigherDimLQGMetric
open HigherDimLFPP (Rd)

/-- **`Prop37Shape d`** (interface I16; Part C `c:lem-p37`): Propositions 3.7 and 3.7-with-a-supplied-seed, merged into
one set of constants (seed at radius `R_s = 1`, `p_s < 1`). Hypotheses: the interfaces I15 (`Prop35Shape`, producer
Q11) and I1 (`UniformEstimates`, producer L4) at every positive subcritical `ξ̄`. Fork of HDLC's `prop37Shape_of` with
`2 ≤ d`. -/
theorem prop37Shape_of {d : ℕ} (hd : 2 ≤ d)
    (h35 : ∀ ξbar : ℝ, 0 < ξbar → Real.sqrt (2 * d) < distExp d ξbar → Prop35Shape d ξbar)
    (hU : ∀ ξbar : ℝ, 0 < ξbar → Real.sqrt (2 * d) < distExp d ξbar →
      ∀ s : ℝ, 1 ≤ s → s ≤ 10 → UniformEstimates d ξbar s) :
    Prop37Shape d := by
  intro ξbar h0 hsub
  have hd2 : 2 ≤ d := by omega
  have hU' : ∀ s ∈ Icc (1 : ℝ) 10, UniformEstimates d ξbar s := fun s hs => hU ξbar h0 hsub s hs.1 hs.2
  obtain ⟨ps, cs, hps, hcs, -, hS⟩ := prop37_of_seed hd2 hU'
  have h37 := prop37 hd2 hU' (h35 ξbar h0 hsub)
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

/-! ### `Prop37Shape d` from the named inputs -/

/-- **RB-P37V (1).** For every `d ≥ 2`, the two-leads input and the uniform estimates (Lemma 2.1 at every positive
subcritical `ξ̄` and every pin `s ∈ [1, 10]`) give HDLC's `Prop37Shape d` (Proposition 3.7 in the form used by §5). -/
theorem prop37Shape_of_inputs {d : ℕ} (hd : 2 ≤ d) (hlead : LeadsInput d)
    (hU : ∀ ξbar ∈ subcritSet d, ∀ s ∈ Set.Icc (1 : ℝ) 10, UniformEstimates d ξbar s) :
    Prop37Shape d :=
  prop37Shape_of hd (fun ξbar h0 hsub => prop35_of_inputs hd hlead ⟨h0, hsub⟩ (hU ξbar ⟨h0, hsub⟩))
    (fun ξbar h0 hsub s hs1 hs10 => hU ξbar ⟨h0, hsub⟩ s ⟨hs1, hs10⟩)

/-- At `d ≥ 3` the named inputs are discharged by HDLC (`Routing.exists_leads` via `leadsInput_of_three`,
`uniformEstimates_holds`): the fork reproduces HDLC's `Prop37Shape d` (`prop37Shape_of_prop35`,
`Discharge/Theorem11.lean:50`). -/
theorem prop37Shape_of_three {d : ℕ} (hd : 3 ≤ d) : Prop37Shape d :=
  prop37Shape_of_inputs (by omega) (leadsInput_of_three hd)
    (fun _ hbar _ hs => uniformEstimates_holds hd hbar hs.1 hs.2)

end SmallParameterAllDim.R2.Gen
