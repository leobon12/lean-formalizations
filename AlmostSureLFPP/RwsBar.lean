import AlmostSureLFPP.RwsLcl
import AlmostSureLFPP.StatementMetric
import AlmostSureLFPP.SkelD1

/-!
# C7: the metric `D(H_{0,∞})` is a component of the rows

`isCpt_bar`: the regular version `B` of `w ↦ D(H_{0,∞}(w))`, the same for all members and all depths, with the ratios `2^{χ j}`, is a component in the sense of `IsCpt`.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology TopologicalSpace
open PositiveQMetric HigherDimLQGMetric NonposCharge NonposCharge.Proofs
open NonposCharge.Proofs.S10Loc NonposCharge.Proofs.S10Scl NonposCharge.Proofs.S10Lcl NonposCharge.Proofs.S10Lim NonposCharge.Proofs.S10Can
open scoped NNReal ENNReal

namespace AlmostSureLFPP.Rws
variable {d : ℕ} [NeZero d] {K : NoiseKernel d}

omit [NeZero d] in
theorem measurable_smulF (c : PosReal) (F : Polycube d) : Measurable (smulF c F) := by
  have := S10Can.std (d := d)
  exact (continuous_smulF c F).measurable

omit [NeZero d] in
/-- the converse of `tilt_fam` -/
theorem fam_wt (ξ : ℝ) (j : ℕ) (κ : PosReal) (f : C(Space d, ℝ)) {D : ExtMetric (Space d)} (hD : IsLocallyRegular D) (F : Polycube d) :
    (weylMet D (ew (wt ξ j κ f))).fam F = smulF (fac ξ j κ)⁻¹ F ((weylMet D fun x => Real.exp (-ξ * f x)).fam F) := by
  have hr := weylMet_isLocallyRegular hD (ew_cont (wt ξ j κ f)) (ew_pos (wt ξ j κ f))
  rw [tilt_fam ξ j κ f hD F, ← smulMet_fam hr, ← smulMet_fam (Nor.isLocallyRegular_smulMet hr _), smulMet_inv]

omit [NeZero d] in
theorem measurable_wt (ξ : ℝ) (j : ℕ) (κ : PosReal) : Measurable (wt ξ j κ : C(Space d, ℝ) → C(Space d, ℝ)) := ((continuous_wt ξ j).comp (Continuous.prodMk_right κ)).measurable

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}

theorem isCpt_bar (hd : 3 ≤ d) {ξ : ℝ} (hξ : 0 < ξ) (hq : charge K ξ ≤ 0) {X : Distribution d → LSCMetric (Space d)} (hX : IsStrongExpMetric ξ (charge K ξ) X) (S : Setup K P)
    {B : Noise d → ExtMetric (Space d)} (hB : Sys14.IsBar S X B) :
    IsCpt (setup₀ S) ξ (fun _ _ => B) fun _ j => twoPow (chi K ξ * j) where
  reg _ _ := hB.regular
  low _ _ := (measurable_fam (d := d)).comp hB.low
  shift v := ⟨fun _ => TC v K, tendsto_const_nhds, Eventually.of_forall fun _ => Sys14.bar_shift hd hξ hq hX hB v⟩
  zoom j := by
    refine ⟨fun _ => (setup₀ S).sharp j, fun _ => (setup₀ S).measurable_sharp _, Eventually.of_forall fun _ => tendsto_const_nhds, fun z _ => Eventually.of_forall fun _ => Sys14.bar_zoom hd hξ hq hX hB z j,
      fun R hR U hU hUb F hF => Eventually.of_forall fun _ => ?_⟩
    obtain ⟨G, hG, hGe⟩ := (axioms_structure hd K hξ hq hX (setup₀ S)).2.2 R hR U hU hUb j F hF
    refine measurable_block_of_ae ((measurable_pi_apply F).comp (measurable_weyl hB.regular (measurable_fam.comp hB.measurable) ?_)) ((measurable_smulF (fac ξ j (twoPow (chi K ξ * j)))⁻¹ F).comp hG) ?_
    · exact (measurable_wt ξ j _).comp ((setup₀ S).measurable_sharp _)
    · filter_upwards [hGe, hB.ae_eq] with w h1 h2
      have h1' : (weylMet (B w) fun x => Real.exp (-ξ * (setup₀ S).sharp j w x)).fam F = G w := by rw [h2]; exact h1
      exact (fam_wt ξ j _ _ (hB.regular w) F).trans (congrArg _ h1')

omit [NeZero d] in
/-- the strong metrics of the library and the value of the charge -/
theorem strong_of (hd : 3 ≤ d) [NeZero d] {ψ q : ℝ} (hc : Skel.IsCh d ψ q) {D : Distribution d → LSCMetric (Space d)} (hD : IsLQGMetric ψ q D) (K : NoiseKernel d) :
    charge K ψ = q ∧ IsStrongExpMetric ψ (charge K ψ) D := by
  have h : charge K ψ = q := by
    rcases hc with h | h
    · exact h.2 K
    · omega
  refine ⟨h, ?_⟩
  rw [h]
  cases hD with
  | plane => omega
  | higher _ _ h => exact h.strong

end AlmostSureLFPP.Rws
