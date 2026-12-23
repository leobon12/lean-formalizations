import NonposCharge.Proofs.S10CanD
import NonposCharge.Proofs.S10Sys

/-!
# Proposition 10.5 (`prop:canonsystem`): the approximations converge in the sense of `EpiLim`

`Good.epiLim` is the deterministic half of `PartKey`: if `D_k` is a good sequence (`S10Loc.Good`) and the families converge to `M`, then `D_k → famMet M` in the sense of `EpiLim`.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology TopologicalSpace
open PositiveQMetric HigherDimLQGMetric
open scoped NNReal ENNReal

namespace NonposCharge.Proofs.S10Can
open S10Loc

variable {d : ℕ}

theorem good_epiLim {D : ℕ → ExtMetric (Space d)} {M : FamLSC d} (hD : Good D) (hM : ∀ F, Tendsto (fun n => (D n).fam F) atTop (𝓝 (M F))) :
    EpiLim D (famMet M) where
  up V hV hVc x y x₀ y₀ c c₀ hx hy hc hle := by
    have hreg := hD.isLocallyRegular hM
    rcases eq_top_or_lt_top c₀ with rfl | hc₀
    · exact le_top
    rw [← Sys.outD_famO isOpen_univ hreg hV hVc (subset_univ V)]
    refine iSup₂_le fun F hF => ?_
    have hVF : V ⊆ (F.1 : Set (Space d)) := hF.trans interior_subset
    let l : Filter ℕ := atTop ⊓ 𝓟 {k | intDist (D k) V (x k) (y k) ≤ c k}
    have hne : l.NeBot := frequently_mem_iff_neBot.1 hle
    have h1 : ev M F.1 x₀ y₀ ≤ c₀ := ev_le_of_filter hD.reg hM (l := l) inf_le_left (hx.mono_left inf_le_left) (hy.mono_left inf_le_left) hc₀ fun c' hc' => by
      have h2 : ∀ᶠ k in l, c k < c' := (hc.mono_left inf_le_left).eventually (gt_mem_nhds hc')
      have h3 : ∀ᶠ k in l, intDist (D k) V (x k) (y k) ≤ c k := mem_inf_of_right (mem_principal_self _)
      filter_upwards [h2, h3] with k h4 h5
      exact (Sys.intDist_anti' _ hVF _ _).trans (h5.trans h4.le)
    obtain ⟨hx0, hy0⟩ := ev_mem (h1.trans_lt hc₀)
    rw [Sys.evF, dite_eq_left ⟨hx0, hy0⟩]
    exact ((hreg.fam_apply F.1 _).le.trans (hD.intDist_le_ev hM F.1 x₀ y₀)).trans h1
  lo x₀ y₀ c hlt := by
    rw [hD.famMet_eq hM] at hlt
    obtain ⟨F, hF⟩ := iInf_lt_iff.1 hlt
    obtain ⟨u, v, hu, hv, h⟩ := apr_ev hD.reg hM (hF.trans_le le_top)
    exact ⟨u, v, hu, hv, (h c hF).mono fun k hk => (le_intDist _ _ _ _).trans_lt hk⟩

end NonposCharge.Proofs.S10Can
