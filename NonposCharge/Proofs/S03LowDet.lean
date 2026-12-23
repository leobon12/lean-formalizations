import NonposCharge.Proofs.S03RatShell
import PositiveQMetric.S04.AlmostSuperadditiveProb
import PositiveQMetric.S04.B2_Erasure

/-!
# Deterministic part of Lemma 3.6 (`lem:lowratio`): bad clusters are erased from a crossing
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set
open PositiveQMetric HigherDimLQGMetric
open HigherDimLFPP.DGZ (cbox obox latPt)
open HigherDimLQGMetric.DGZ
open HigherDimLFPP.Perc
open scoped NNReal ENNReal

namespace NonposCharge.Proofs

variable {d : ℕ}

/-- If no bad `3`-component which meets a box has diameter `≥ l`, then the components of the bad vertices in the box have at most `(2l+1)^d` vertices. -/
theorem badComponentsSmall_of_notMem {Ω : Type*} {B : Zd d → Set Ω} {N l : ℕ} {ω : Ω}
    (h : ω ∉ largeBadKComponent 3 B (boxF 0 N) l) :
    S04.BadComponentsSmall (fun z => ω ∈ B z ∧ z ∈ boxF 0 N) ((2 * l + 1) ^ d) := by
  classical
  intro z hz
  set G := S04.badMeshGraph (fun z : Zd d => ω ∈ B z ∧ z ∈ boxF 0 N)
  have hreach : ∀ v, G.Reachable z v → Relation.ReflTransGen (StepIn {w | ω ∈ B w} (KAdj 3)) z v := fun v hv => by
    rw [SimpleGraph.reachable_iff_reflTransGen] at hv
    induction hv with
    | refl => exact .refl
    | tail _ hab ih => exact ih.tail ⟨hab.1.1, hab.2.1.1, hab.2.2.1, fun i => hab.2.2.2 i⟩
  refine ⟨(boxF z l).filter fun v => G.Reachable z v, ?_, fun v => ?_⟩
  · exact (Finset.card_filter_le _ _).trans (card_boxF _ _).le
  · rw [Finset.mem_filter, and_iff_right_iff_imp]
    intro hv
    rw [mem_boxF]
    by_contra hno
    simp only [WithinInf, not_forall, not_le] at hno
    obtain ⟨i, hi⟩ := hno
    refine h ⟨z, hz.2, hz.1, v, z, hreach v hv, .refl, i, ?_⟩
    exact_mod_cast hi.le

/-- The crossing distance in `f + g` is at least a multiple of the crossing distance in `f`, if the good shells are expensive for `g`, the bad components are
small, and `f` varies little on the scale of the bad components. -/
theorem crossing_add_ge (hd : 0 < d) {ξ : ℝ} (hξ : 0 < ξ) {f g : Space d → ℝ} (hf : Continuous f) (hg : Continuous g) {m : ℕ} {a osc : ℝ}
    {L : ℕ} (ha : 0 < a) (ho : 0 ≤ osc) {bad : Zd d → Prop} (hsmall : S04.BadComponentsSmall bad L)
    (hshell : ∀ z, S04.RelevantMeshCenter (cbox (0 : Space d) 2) ((2 : ℝ) ^ (-(m : ℝ))) z → ¬ bad z →
      ENNReal.ofReal ((2 : ℝ) ^ (-(m : ℝ)) * a) ≤ shellCross ξ g m (latPt ((2 : ℝ) ^ (-(m : ℝ))) z))
    (hosc : ∀ x ∈ cbox (0 : Space d) 2, ∀ y ∈ cbox (0 : Space d) 2, ‖x - y‖ ≤ 8 * Real.sqrt d * (L + 1) * (2 : ℝ) ^ (-(m : ℝ)) → |f x - f y| ≤ osc)
    (hsep : 6 * ((L : ℝ) + 1) * (2 : ℝ) ^ (-(m : ℝ)) < 1) :
    ENNReal.ofReal (a * Real.exp (-2 * ξ * osc) / (12 * Real.sqrt d * (L + 1))) * crossing ξ f ≤ crossing ξ (fun x => f x + g x) := by
  set r : ℝ := (2 : ℝ) ^ (-(m : ℝ)) with hr
  have hr0 : 0 < r := Real.rpow_pos_of_pos two_pos _
  have hr2 : (2 : ℝ) ^ (1 - (m : ℝ)) = 2 * r := by rw [hr, sub_eq_add_neg, Real.rpow_add two_pos, Real.rpow_one]
  have hcv := tn_convex_cbox (0 : Space d) 2
  have hcross : ∀ {F : Space d → ℝ}, Continuous F → crossing ξ F = weightedSetDistanceIn ξ F (cbox 0 2) (cbox 0 1) (lsph 0 2) := fun {F} hF => by
    rw [crossing_eq_ofReal hd ξ hF, closed_crossing_eq_ofReal_acrossDist hd ξ hF 0 zero_le_one one_lt_two]
  have hfg : Continuous fun x => f x + g x := hf.add hg
  rw [hcross hfg]
  refine le_iInf fun p => ?_
  have hx : p.1.1 ∈ cbox (0 : Space d) 2 := cbox_mono one_le_two p.1.2
  have hy : p.2.1 ∈ cbox (0 : Space d) 2 := p.2.2.1
  have hjoin := HigherDimLFPP.PcwJoined.of_convex hcv hx hy
  have h1 : crossing ξ f ≤ weightedDistanceIn ξ f (cbox 0 2) p.1.1 p.2.1 := by
    rw [hcross hf]
    exact weightedSetDistanceIn_le ξ f p.1.2 p.2.2
  refine (mul_le_mul_right h1 _).trans ?_
  rw [weightedDistanceIn_eq_ofReal ξ hf hjoin, weightedDistanceIn_eq_ofReal ξ hfg hjoin, ← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal (S04.B2.erase_bad_clusters_relative_lfpp ξ hξ f g hf hg _ (isCompact_cbox _ _) hcv r a osc L hr0 ha ho bad hsmall ?_ hosc
    _ hx _ hy ?_)
  · intro z hz hzg x' hx' hx'r y' hy' hy'r
    have h2 := hshell z hz hzg
    rw [shellCross_eq_ofReal hd ξ hg, hr2, ← hr, ← closed_crossing_eq_ofReal_acrossDist hd ξ hg _ hr0.le (by linarith),
      closed_crossing_eq_unrestricted ξ hg _ (by linarith)] at h2
    have h3 := (h2.trans (weightedSetDistanceIn_le ξ g (HigherDimLFPP.DGZ.obox_subset_cbox _ _ hx'r) hy'r)).trans
      (weightedDistanceIn_anti ξ g (subset_univ (cbox (0 : Space d) 2)) x' y')
    rw [weightedDistanceIn_eq_ofReal ξ hg (HigherDimLFPP.PcwJoined.of_convex hcv hx' hy')] at h3
    exact (ENNReal.ofReal_le_ofReal_iff (HigherDimLFPP.lfppDistOn_nonneg ..)).1 h3
  · obtain ⟨-, i, hi⟩ := mem_lsph_iff.1 p.2.2
    refine ⟨i, hsep.trans_le ?_⟩
    have h4 := p.1.2 i
    have h5 := abs_sub_abs_le_abs_sub (p.2.1 i) (p.1.1 i)
    rw [abs_sub_comm] at h5
    simp only [PiLp.zero_apply, sub_zero] at hi h4
    linarith

end NonposCharge.Proofs
