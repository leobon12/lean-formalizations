import Mathlib.Dynamics.Ergodic.Conservative
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli

/-!
# Packet ERG-MAH: conservativity from recurrence to a countable family of finite-measure sets

Source: `source/higher-dimensional-local-measure-nonexistence.txt` l. 579–581 (Appendix A, "A measure-preserving
transformation exhausted by finite recurrent sets is conservative"), blueprint node A15; graph node
`ext:poincare-recurrence` (contract `lm.ext:poincare-recurrence`, version 1).

Proof of the headline (counting argument on a wandering set, LM-A §5 step 3, used in place of the note's "inducing on the
finite sets"): if a measurable `s` with `ν s ≠ 0` had no returning point, then `s` is strictly wandering, so the sets
`(e⁻¹)^[n] ⁻¹' s` are pairwise disjoint; by invariance `ν (s ∩ e^[n] ⁻¹' C j) = ν ((e⁻¹)^[n] ⁻¹' s ∩ C j)`, whence
`∑ₙ ν (s ∩ e^[n] ⁻¹' C j) ≤ ν (C j) < ∞`. Borel–Cantelli and a countable intersection over `j` show that a.e. point of `s`
visits every `C j` only finitely often, contradicting `hvis`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory Filter Set
open scoped ENNReal

namespace LocalMeasureNonexistence.Ergodic

/-- Graph node `ext:poincare-recurrence` (contract `lm.ext:poincare-recurrence` v1; source l. 579–580, "applying
finite-measure Poincaré recurrence"): a measure-preserving self-map of a finite measure space is conservative, and almost
every point of a measurable set `A` returns to `A` infinitely often. Bound to Mathlib's `MeasurePreserving.conservative`
and `Conservative.ae_mem_imp_frequently_image_mem`. -/
theorem poincare_recurrence {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsFiniteMeasure μ] {f : α → α}
    (hf : MeasurePreserving f μ μ) :
    Conservative f μ ∧ ∀ A : Set α, MeasurableSet A → ∀ᵐ x ∂μ, x ∈ A → ∃ᶠ n in atTop, f^[n] x ∈ A :=
  ⟨hf.conservative, fun _ hA => hf.conservative.ae_mem_imp_frequently_image_mem hA.nullMeasurableSet⟩

/-- ERG-MAH (A15): an invertible measure-preserving map whose a.e. orbit visits some finite-measure set of a countable
family infinitely often is conservative. -/
theorem conservative_of_frequently_mem {α : Type*} [MeasurableSpace α] {ν : Measure α} (e : α ≃ᵐ α)
    (he : MeasurePreserving e ν ν) {C : ℕ → Set α} (hC : ∀ j, MeasurableSet (C j)) (hCfin : ∀ j, ν (C j) ≠ ∞)
    (hvis : ∀ᵐ x ∂ν, ∃ j, ∃ᶠ n in atTop, (⇑e)^[n] x ∈ C j) : Conservative e ν := by
  refine ⟨he.quasiMeasurePreserving, ?_⟩
  intro s hs hs0
  by_contra hcon
  push Not at hcon
  -- `hcon : ∀ x ∈ s, ∀ m ≠ 0, e^[m] x ∉ s`: `s` is strictly wandering.
  have hg : MeasurePreserving (⇑e.symm) ν ν := he.symm
  have hinv : ∀ n x, (⇑e)^[n] ((⇑e.symm)^[n] x) = x := fun n =>
    Function.LeftInverse.iterate (fun x => e.apply_symm_apply x) n
  have hfin : ∀ j, (∑' n, ν (s ∩ (⇑e)^[n] ⁻¹' C j)) ≠ ∞ := by
    intro j
    have key : ∀ n, ν (s ∩ (⇑e)^[n] ⁻¹' C j) = ν ((⇑e.symm)^[n] ⁻¹' s ∩ C j) := by
      intro n
      rw [← (hg.iterate n).measure_preimage
        (hs.inter (he.measurable.iterate n (hC j))).nullMeasurableSet]
      congr 1
      ext x
      simp only [mem_preimage, mem_inter_iff, hinv n x]
    have hdisj : Pairwise (Function.onFun Disjoint fun n => (⇑e.symm)^[n] ⁻¹' s ∩ C j) := by
      refine (pairwise_disjoint_on _).2 fun m k hmk => ?_
      refine Set.disjoint_left.2 fun x hxm hxk => ?_
      have hsplit : (⇑e.symm)^[k] x = (⇑e.symm)^[k - m] ((⇑e.symm)^[m] x) := by
        rw [← Function.iterate_add_apply, Nat.sub_add_cancel hmk.le]
      have hret : (⇑e)^[k - m] ((⇑e.symm)^[k] x) = (⇑e.symm)^[m] x := by
        rw [hsplit, hinv]
      have hk : (⇑e.symm)^[k] x ∈ s := hxk.1
      exact hcon _ hk (k - m) (Nat.sub_ne_zero_of_lt hmk) (hret ▸ hxm.1)
    have hmeas : ∀ n, MeasurableSet ((⇑e.symm)^[n] ⁻¹' s ∩ C j) := fun n =>
      (hg.measurable.iterate n hs).inter (hC j)
    rw [tsum_congr key, ← measure_iUnion hdisj hmeas]
    exact ne_top_of_le_ne_top (hCfin j) (measure_mono (iUnion_subset fun n => inter_subset_right))
  have hae : ∀ᵐ x ∂ν, ∀ j, ∀ᶠ n in atTop, x ∉ s ∩ (⇑e)^[n] ⁻¹' C j :=
    ae_all_iff.2 fun j => ae_eventually_notMem (hfin j)
  apply hs0
  rw [measure_eq_zero_iff_ae_notMem]
  filter_upwards [hae, hvis] with x hx hxv hxs
  obtain ⟨j, hj⟩ := hxv
  obtain ⟨n, hn1, hn2⟩ := (hj.and_eventually (hx j)).exists
  exact hn2 ⟨hxs, hn1⟩

end LocalMeasureNonexistence.Ergodic
