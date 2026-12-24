import AlmostSureLFPP.LczLow
import AlmostSureLFPP.LocMain
import AlmostSureLFPP.JonMain

/-!
# Step J19c: all bounded weights at once

`main_of`: J19a (recovery near a curve), J19b (limits of curves in a compact set) and J1 (chain through `N` shells) give `Skel.StJ19c d`. `main`: the same without hypotheses, with the proofs of the three (`Loc.main_a`, `Loc.main_b`, `Jon.main_b`).
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology PositiveQMetric NonposCharge NonposCharge.Proofs
open scoped ENNReal

namespace AlmostSureLFPP.Lcz
open Skel

/-- **Step J19c** from J19a, J19b, J1 -/
theorem main_of {d : ℕ} (hJ : Skel.StJ1c d) (hA : Skel.StJ19a d) (hB : Skel.StJ19b d) : Skel.StJ19c d := by
  intro hd ψ f D φ h hS g g₀ B hgB hg
  have hD := reg h
  have hb : ∀ x, |g₀ x| ≤ B := fun x =>
    le_of_tendsto' ((continuous_abs.tendsto _).comp (((continuous_eval_const x).tendsto g₀).comp hg)) fun n => hgB n x
  have e1 : ∀ n p, lfppDist ψ (φ n + g n) p = pathMet ψ (φ n + g n) p := fun n p => (pathMet_apply ψ (φ n + g n) p.1 p.2).symm
  refine epi_of (fun z p hz => ?_) fun p c ε hc hε => ?_
  · rw [← W_apply D hD]
    refine le_of_forall_gt_imp_ge_of_dense fun a ha => ?_
    rcases eq_or_ne a ∞ with rfl | ha'
    · exact le_top
    obtain ⟨s, hs, hF⟩ := extraction_of_frequently_atTop (frequently_lt_of_liminf_lt (by isBoundedDefault) ha)
    have hst := hs.tendsto_atTop
    rw [← ENNReal.ofReal_toReal ha']
    refine low hJ hB hd (sub h hst) hS (hg.comp hst) hb (hz.fst_nhds.comp hst) (hz.snd_nhds.comp hst) fun n => ?_
    rw [ENNReal.ofReal_toReal ha']
    exact (e1 (s n) (z (s n))).symm.trans_lt (hF n)
  · rw [← W_apply D hD] at hc
    obtain ⟨ρ₁, h1, h1'⟩ := exists_cbox_sub_ball p.1 hε
    obtain ⟨ρ₂, h2, h2'⟩ := exists_cbox_sub_ball p.2 hε
    filter_upwards [recovery hA hd h hg hc (lt_min h1 h2)] with n ⟨x', hx', y', hy', hn⟩
    exact ⟨(x', y'), max_lt (h1' fun i => (hx' i).trans (min_le_left _ _)) (h2' fun i => (hy' i).trans (min_le_right _ _)), (e1 n (x', y')).trans_lt hn⟩

/-- **Step J19c** -/
theorem main (d : ℕ) : Skel.StJ19c d := main_of Jon.main_b (Loc.main_a d) (Loc.main_b d)

end AlmostSureLFPP.Lcz
