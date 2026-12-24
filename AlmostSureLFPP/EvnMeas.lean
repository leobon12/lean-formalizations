import AlmostSureLFPP.EvnCore
import AlmostSureLFPP.EvfTst
import AlmostSureLFPP.LimBor
import AlmostSureLFPP.NerNear

/-!
# Step B1 (noise model), part 6: the hypothesis of a test is a measurable event of the pair (field, cutoff field)

For `lm` the hypothesis is asked for all weights `g ∈ Wgt d B`; its failure is a projection along `C(ℝ^d)`. The tests themselves are measurable conditions by `Evf.ng_on`.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology TopologicalSpace PositiveQMetric NonposCharge NonposCharge.Proofs
open HigherDimLFPP.DGZ (cbox obox)
open HigherDimLQGMetric (addFun)
open scoped ENNReal NNReal

namespace AlmostSureLFPP.Evn
open Skel Evf
variable {d : ℕ}

theorem isClosed_wgt (B : ℝ) : IsClosed (Wgt d B) := by
  have hev : ∀ x : Space d, Continuous fun g : C(Space d, ℝ) => g x := fun x => continuous_eval_const x
  have e : Wgt d B = (⋂ x ∈ cbox (0 : Space d) 80, {g : C(Space d, ℝ) | |g x| ≤ B}) ∩ ⋂ x ∈ cbox (0 : Space d) 80, ⋂ y ∈ cbox (0 : Space d) 80, {g : C(Space d, ℝ) | |g x - g y| ≤ B * ‖x - y‖} := by
    ext g; simp only [Wgt, mem_ofPred_eq, mem_inter_iff, mem_iInter]
  rw [e]
  exact (isClosed_biInter fun x _ => isClosed_le (hev x).abs continuous_const).inter
    (isClosed_biInter fun x _ => isClosed_biInter fun y _ => isClosed_le ((hev x).sub (hev y)).abs continuous_const)

section
variable {ψ α : ℝ} {D : Distribution d → LSCMetric (Space d)}

/-- a path metric as an lsc metric -/
def pM (ψ : ℝ) (φ : C(Space d, ℝ)) : LSCMetric (Space d) := ⟨pathMet ψ φ, (pathMet ψ φ).isExtMetric, (pLSC ψ φ).2⟩

theorem pM_toExt (ψ : ℝ) (φ : C(Space d, ℝ)) : (pM ψ φ).toExtMetric = pathMet ψ φ := rfl

theorem measurable_pM (ψ : ℝ) : Measurable (pM (d := d) ψ) := Lim.measurable_of_toEpi (Ner.measurable_pLSC ψ)

theorem polish_cont : PolishSpace C(Space d, ℝ) := LQGMetric.polishSpace_continuousMap _ _

theorem measurable_nfld (ψ α : ℝ) : Measurable (nfld (d := d) ψ α) := measurable_id.sub_const _

/-- the pair of metrics for a weight -/
theorem measurable_pair (hD : Measurable D) : Measurable fun p : (Distribution d × C(Space d, ℝ)) × C(Space d, ℝ) => (D (addFun p.1.1 p.2), pM ψ (nfld ψ α p.1.2 + p.2)) :=
  (hD.comp (HigherDimLQGMetric.Measurable.addFun (measurable_fst.comp measurable_fst) measurable_snd)).prodMk
    ((measurable_pM ψ).comp (((measurable_nfld ψ α).comp (measurable_snd.comp measurable_fst)).add measurable_snd))

/-- the failure of the hypothesis of a test is, for good fields, the projection of a Borel set -/
theorem pj_hyp (hD : Measurable D) (B v : ℝ) : ∀ t : Tst, ∃ S : Set (Distribution d × C(Space d, ℝ)), Pj S ∧
    ∀ p, GoodD ψ D p.1 → (p ∈ S ↔ ¬ HypW t B v (fun g => Lcz.W ψ (D p.1).toExtMetric g) fun g => pathMet ψ (nfld ψ α p.2 + g)) := by
  -- one weight
  have key : ∀ t : Tst, ∃ S : Set ((Distribution d × C(Space d, ℝ)) × C(Space d, ℝ)), Pj S ∧ ∀ p g, GoodD ψ D p.1 → ((p, g) ∈ S ↔ ¬ t.On v (Lcz.W ψ (D p.1).toExtMetric g) (pathMet ψ (nfld ψ α p.2 + g))) := fun t => by
    obtain ⟨S, h1, h2⟩ := ng_on (d := d) t v
    refine ⟨_, h1.preimage (measurable_pair (ψ := ψ) (α := α) hD), fun p g hp => ?_⟩
    have h3 := h2 (D (addFun p.1 g)) (pM ψ (nfld ψ α p.2 + g)) (by rw [hp.weyl]; exact Lcz.W_reg hp.reg g) (pathMet_isLocallyRegular ψ _)
    rw [hp.weyl, pM_toExt] at h3
    exact h3
  -- the weight `1`
  have zero : ∀ t : Tst, ∃ S : Set (Distribution d × C(Space d, ℝ)), Pj S ∧ ∀ p, GoodD ψ D p.1 → (p ∈ S ↔ ¬ t.On v (Lcz.W ψ (D p.1).toExtMetric 0) (pathMet ψ (nfld ψ α p.2 + 0))) := fun t => by
    obtain ⟨S, h1, h2⟩ := key t
    exact ⟨_, h1.preimage (measurable_id.prodMk measurable_const), fun p hp => h2 p 0 hp⟩
  intro t
  induction t with
  | pkg Λ => exact zero (.pkg Λ)
  | tau H τ => exact zero (.tau H τ)
  | root H τ => exact zero (.root H τ)
  | junc η C N => exact zero (.junc η C N)
  | lm cap η ζ =>
    have := polish_cont (d := d)
    obtain ⟨S, h1, h2⟩ := key (.lm cap η ζ)
    refine ⟨{p | ∃ g, (p, g) ∈ Prod.snd ⁻¹' Wgt d B ∩ S}, ((Pj.of_meas (measurable_snd (isClosed_wgt B).measurableSet)).inter h1).exists, fun p hp => ?_⟩
    simp only [HypW, not_forall, mem_ofPred_eq, mem_inter_iff, mem_preimage, h2 p _ hp, exists_prop]
  | and t t' h h' =>
    obtain ⟨S, h1, h2⟩ := h
    obtain ⟨S', h1', h2'⟩ := h'
    exact ⟨S ∪ S', h1.union h1', fun p hp => by rw [mem_union, h2 p hp, h2' p hp, HypW, not_and_or]⟩

/-- **The hypothesis of a test is a null-measurable event** for every law of the pair under which the field is almost surely good. -/
theorem nullMeasurable_hyp (hD : Measurable D) (t : Tst) (B v : ℝ) (μ : Measure (Distribution d × C(Space d, ℝ))) [IsFiniteMeasure μ] (hμ : ∀ᵐ p ∂μ, GoodD ψ D p.1) :
    NullMeasurableSet {p : Distribution d × C(Space d, ℝ) | HypW t B v (fun g => Lcz.W ψ (D p.1).toExtMetric g) fun g => pathMet ψ (nfld ψ α p.2 + g)} μ := by
  have := polish_cont (d := d)
  obtain ⟨S, h1, h2⟩ := pj_hyp (ψ := ψ) (α := α) hD B v t
  refine (h1.uMeas.compl.nullMeasurableSet μ).congr ?_
  filter_upwards [hμ] with p hp
  exact propext (by change p ∈ Sᶜ ↔ _; rw [mem_compl_iff, h2 p hp, not_not])

end

end AlmostSureLFPP.Evn
