import AlmostSureLFPP.BorCopy
import AlmostSureLFPP.LczMain

/-!
# Step C11 on the canonical space

`Dat.canon`: the limit is a Borel function `Φ` of the planar field, and along a subsequence the cutoff metrics converge almost surely to it with all bounded continuous weights.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology PositiveQMetric NonposCharge AlmostSureLFPP.Skel
open LQGMetric (DistC normGFFLaw)
open SupercriticalLQGUniqueness.B2.PfeLocal
open scoped ENNReal NNReal

namespace AlmostSureLFPP.Bor

variable {ψ q : ℝ} {D : Distribution 2 → LSCMetric (Space 2)} {f : ℕ → C(Space 2, ℝ)} {κ : ℕ → Mollifier 2} {ε : ℕ → Scale} {a ρ : ℕ → ℝ} {CE Cs : ℝ}

local instance borMeasurableSpaceLSC3 : MeasurableSpace (LSC 2) := borel _
local instance borBorelSpaceLSC3 : BorelSpace (LSC 2) := ⟨rfl⟩

theorem Dat.canon (h : Dat ψ q D f κ ε a ρ CE Cs) {B : ℝ} (hB0 : 0 ≤ B) (hB : ∀ x, |f 0 x| ≤ B) :
    ∃ s : ℕ → ℕ, StrictMono s ∧ ∃ Φ : DistC → LSCMetric (Space 2), Measurable Φ ∧ ∀ᵐ g ∂normGFFLaw, LimAll ψ (Real.exp (ψ * B) * CE * Real.exp (ψ * B)) (D (kk g)) (Φ g) fun n => fl ψ κ ε a (s n) g := by
  have : IsProbabilityMeasure normGFFLaw := isProb
  have : CompactSpace (LSC 2) := (Appendix.epigraph_topology (Space 2 × Space 2)).1
  have : TopologicalSpace.MetrizableSpace (LSC 2) := (Appendix.epigraph_topology (Space 2 × Space 2)).2.1
  have hψ := h.pos
  have h1C := h.C1
  have he : 1 ≤ Real.exp (ψ * B) := Real.one_le_exp (by positivity)
  set C : ℝ := Real.exp (ψ * B) * CE * Real.exp (ψ * B) with hC
  have hC1 : 1 ≤ C := one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le he h1C) he
  obtain ⟨s, hs, Ω', i1, i2, P', i3, hN, h', Z, r⟩ := h.run hB
  have : Nonempty Ω' := nonempty_of_isProbabilityMeasure P'
  have hcopy := r.copy (h.sub hs.tendsto_atTop) hC1
  have hm := r.coup.m'
  have : Nonempty (LSC 2) := ⟨Z (Classical.arbitrary Ω') 0⟩
  -- the sequence of limits
  obtain ⟨Ψ, hΨ, hΨZ⟩ := det_of_copy hm r.mZ hcopy
  -- the limit metric
  obtain ⟨M, hM, hMe⟩ := lift (P' := P') (Z := fun ω => Z ω 0) ((measurable_pi_apply 0).comp r.mZ).aemeasurable (r.cfg.mono fun ω k => ⟨k.met, rfl⟩)
  obtain ⟨Φ, hΦ, hΦM⟩ := l5_exists_measurable_of_copy P' hm (L := fun ω => toPl (M ω)) (continuous_toPl.measurable.comp hM) (by
    filter_upwards [hcopy, l4Copy_ae_fst P' h' hm hMe, l4Copy_ae_snd P' h' hm hMe] with p k1 k2 k3
    exact congrArg toPl (LSCMetric.isEmbedding_toEpigraph.injective (k2.trans ((congrFun k1 0).trans k3.symm))))
  obtain ⟨t, ht, hconv⟩ := r.coup.transfer_back (X := XX ψ f (fun n => κ (s n)) (fun n => ε (s n)) fun n => a (s n)) (fun n => measurable_XX n) hΨ (by
    filter_upwards [r.lim, hΨZ] with ω k1 k2
    rw [← k2]; exact k1)
  have hfacts : ∀ᵐ g ∂normGFFLaw, ∃ ω, h' ω = g ∧ (Z ω = Ψ (h' ω) ∧ toPl (M ω) = Φ (h' ω) ∧ (M ω).toEpigraph = Z ω 0 ∧ Cfg ψ (fun n => fl ψ (fun n => κ (s n)) (fun n => ε (s n)) (fun n => a (s n)) n (hN n ω)) (Z ω 0) (D (kk (h' ω))) ∧
      (∀ p, D (kk (h' ω)) p ≤ ENNReal.ofReal C * Z ω 0 p ∧ Z ω 0 p ≤ ENNReal.ofReal C * D (kk (h' ω)) p) ∧ ∃ M : LSCMetric (Space 2), (∀ p, M p = Z ω 0 p) ∧ ∀ i p, Z ω i p = expWeight ψ (wt f i) M p) := by
    rw [← r.coup.l']
    refine ae_pull hm ?_
    filter_upwards [hΨZ, hΦM, hMe, r.cfg, r.comp, r.all h.bdd] with ω k1 k2 k3 k4 k5 k6
    exact ⟨k1, k2, k3, k4, k5, k6⟩
  refine ⟨fun n => s (t n), hs.comp ht, fun g => Lim.ofPl (Φ g), Lim.continuous_ofPl.borel_measurable.comp hΦ, ?_⟩
  filter_upwards [hconv, hfacts, ae_geom hψ h.ch h.lqg] with g k1 ⟨ω, hω, k2, k3, k4, k5, k6, M', k7, k8⟩ k9
  subst hω
  have e1 : Lim.ofPl (Φ (h' ω)) = k5.met := by
    rw [← k3, ofPl_toPl]
    exact LSCMetric.isEmbedding_toEpigraph.injective k4
  have e2 : M' = k5.met := eq_of_met k7
  subst e2
  have hC0 : 0 < C := one_pos.trans_le hC1
  have hL : Lim ψ 1 f k5.met fun n => fl ψ κ ε a (s (t n)) (h' ω) := ⟨hψ, le_rfl, h.dir, k5.length, k5.eucCont, fun i => Ψ (h' ω) (i + 1), fun i => (tendsto_pi_nhds.1 k1) (i + 1), fun i p => by
    rw [← k2, k8, inv_one, ENNReal.ofReal_one, one_mul]; exact ⟨le_rfl, le_rfl⟩⟩
  have hS : SInf k5.met.toExtMetric := sInf_of_comp (E := (D (kk (h' ω))).toExtMetric) hC0 (fun p => (k6 p).2) (fun p => (k6 p).1) k9.2.2.2
  rw [e1]
  exact ⟨fun p => ⟨(k6 p).2, (k6 p).1⟩, k5.length, fun g ⟨B', hB'⟩ => Lcz.main 2 le_rfl ψ f k5.met _ hL hS (fun _ => g) g B' (fun _ => hB') tendsto_const_nhds⟩

end AlmostSureLFPP.Bor
