import AlmostSureLFPP.LwoTests
import AlmostSureLFPP.LimBor
import AlmostSureLFPP.SlfMain
import AlmostSureLFPP.DirWeyl
import AlmostSureLFPP.NogDet
import AlmostSureLFPP.NerNear
import AlmostSureLFPP.SkelC6

/-!
# Step C10b: only the law of the world counts

`exists_hyp_set`: for every test the pairs `(h, φ)` for which `Tst.Hyp` fails are, for almost every `h`, an analytic set in the sense of `An`. For local match the quantifier over the weights `g` is a projection along `C(ℝ^d)`; by Weyl scaling for all continuous functions at once
`e^{ψg}·D_h = D_{h+g}`, and `(h,g) ↦ D_{h+g}` is measurable, so no measurability of `(D,g) ↦ e^{ψg}·D` is needed. Analytic sets are null-measurable, so their probability is a function of the law of `(h, W.cut o ε)`, which is the same for the two worlds (`Slf.main_law`, B0L).
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory TopologicalSpace Set Filter Topology
open PositiveQMetric NonposCharge NonposCharge.Proofs AlmostSureLFPP.Skel
open HigherDimLFPP.DGZ (cbox obox)
open HigherDimLQGMetric (IsNormalizedLGF addFun measurable_addFun)
open scoped ENNReal

namespace AlmostSureLFPP.Lwo
variable {d : ℕ}

/-- the path metric as an lsc metric -/
def tM (ψ : ℝ) (φ : C(Space d, ℝ)) : Sp d := ⟨fun p => pathMet ψ φ p, (pathMet ψ φ).isExtMetric, (pLSC ψ φ).2⟩

theorem tM_ext (ψ : ℝ) (φ : C(Space d, ℝ)) : (tM ψ φ).toExtMetric = pathMet ψ φ := rfl

theorem measurable_tM (ψ : ℝ) : Measurable (tM (d := d) ψ) := Lim.measurable_of_toEpi (Ner.measurable_pLSC ψ)

theorem isClosed_Wgt (B : ℝ) : IsClosed (Wgt d B) := by
  have e : ∀ x : Space d, Continuous fun g : C(Space d, ℝ) => g x := fun x => continuous_eval_const x
  simp only [Wgt, ofPred_and, ofPred_forall]
  exact (isClosed_iInter fun x => isClosed_iInter fun _ => isClosed_le (e x).abs continuous_const).inter
    (isClosed_iInter fun x => isClosed_iInter fun _ => isClosed_iInter fun y => isClosed_iInter fun _ => isClosed_le ((e x).sub (e y)).abs continuous_const)

/-- what is needed of a realization of the field -/
def Gd (ψ : ℝ) (D : Distribution d → LSCMetric (Space d)) (h : Distribution d) : Prop :=
  IsLocallyRegular (D h).toExtMetric ∧ ∀ (f : C(Space d, ℝ)) (p : Space d × Space d), D (addFun h f) p = expWeight ψ f (D h) p

theorem Gd.weyl {ψ : ℝ} {D : Distribution d → LSCMetric (Space d)} {h : Distribution d} (H : Gd ψ D h) (g : C(Space d, ℝ)) :
    (D (addFun h g)).toExtMetric = weylMet (D h).toExtMetric fun x => Real.exp (ψ * g x) := by
  have hc : Continuous fun x : Space d => Real.exp (ψ * g x) := by fun_prop
  have h1 : (D (addFun h g)).toExtMetric.dist = (weylMet (D h).toExtMetric fun x => Real.exp (ψ * g x)).dist :=
    funext fun p => (H.2 g p).trans (H.1.weylMet_apply hc (fun _ => Real.exp_pos _) p).symm
  revert h1
  generalize (D (addFun h g)).toExtMetric = X
  generalize (weylMet (D h).toExtMetric fun x => Real.exp (ψ * g x)) = Y
  cases X; cases Y; rintro ⟨⟩; rfl

/-- **The failure of the hypothesis of a test is an analytic condition on `(h, φ)`.** -/
theorem exists_hyp_set {ψ q : ℝ} {D : Distribution d → LSCMetric (Space d)} (hD : IsLQGMetric ψ q D) (t : Tst) (B v : ℝ) :
    ∃ S : Set (Distribution d × C(Space d, ℝ)), An S ∧ ∀ h φ, Gd ψ D h → ((h, φ) ∈ S ↔ ¬ t.Hyp ψ B v (D h).toExtMetric φ) := by
  have hDm := Lim.measurable_D hD
  have simple : ∀ t : Tst, ∃ S : Set (Distribution d × C(Space d, ℝ)), An S ∧ ∀ h φ, Gd ψ D h → ((h, φ) ∈ S ↔ ¬ t.On v (D h).toExtMetric (pathMet ψ φ)) := fun t => by
    obtain ⟨S, hS, e⟩ := cod_on (d := d) t v
    exact ⟨(fun p => (D p.1, tM ψ p.2)) ⁻¹' S, hS.preimage ((hDm.comp measurable_fst).prodMk ((measurable_tM ψ).comp measurable_snd)), fun h φ H => e _ (tM ψ φ) H.1 (pathMet_isLocallyRegular ψ φ)⟩
  induction t with
  | pkg Λ => exact simple (.pkg Λ)
  | tau H τ => exact simple (.tau H τ)
  | root H τ => exact simple (.root H τ)
  | junc η C N => exact simple (.junc η C N)
  | and t t' h h' =>
    obtain ⟨S, hS, e⟩ := h
    obtain ⟨S', hS', e'⟩ := h'
    exact ⟨S ∪ S', hS.union hS', fun h φ H => by rw [mem_union, e h φ H, e' h φ H, ← not_and_or]; rfl⟩
  | lm cap η ζ =>
    have : PolishSpace C(Space d, ℝ) := LQGMetric.polishSpace_continuousMap _ _
    obtain ⟨S, hS, e⟩ := cod_on (d := d) (.lm cap η ζ) v
    have hm : Measurable fun p : (Distribution d × C(Space d, ℝ)) × C(Space d, ℝ) => (D (addFun p.1.1 p.2), tM ψ (p.1.2 + p.2)) :=
      (hDm.comp (measurable_addFun.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd))).prodMk ((measurable_tM ψ).comp ((measurable_snd.comp measurable_fst).add measurable_snd))
    refine ⟨_, ((An.of_meas (MeasurableSet.univ.prod (isClosed_Wgt B).measurableSet)).inter (hS.preimage hm)).proj, fun h φ H => ?_⟩
    have key : ∀ g, (D (addFun h g), tM ψ (φ + g)) ∈ S ↔ ¬ (Tst.lm cap η ζ).On v (weylMet (D h).toExtMetric fun x => Real.exp (ψ * g x)) (pathMet ψ (φ + g)) := fun g => by
      have h1 := e (D (addFun h g)) (tM ψ (φ + g)) (by rw [H.weyl g]; exact weylMet_isLocallyRegular H.1 (by fun_prop) fun _ => Real.exp_pos _) (pathMet_isLocallyRegular ψ _)
      rwa [H.weyl g] at h1
    change (∃ g, ((h, φ), g) ∈ (univ ×ˢ Wgt d B) ∩ _) ↔ ¬ ∀ g ∈ Wgt d B, _
    simp only [not_forall, exists_prop]
    refine exists_congr fun g => ?_
    rw [← key g]
    exact ⟨fun h => ⟨h.1.2, h.2⟩, fun h => ⟨⟨mem_univ _, h.1⟩, h.2⟩⟩

variable [NeZero d]

section
variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

theorem ae_gd {ψ q : ℝ} {D : Distribution d → LSCMetric (Space d)} (hD : IsLQGMetric ψ q D) (W : World (d := d) P) : ∀ᵐ ω ∂P, Gd ψ D (W.h ω) := by
  filter_upwards [Nog.ae_regular P hD W.isNormalizedLGF, Dir.ae_weyl hD W.isNormalizedLGF] with ω h1 h2
  exact ⟨h1, h2⟩

/-- the probability that the hypothesis of a test fails, as a function of the law of `(h, W.cut o ε)` -/
theorem badHyp_law {ψ q : ℝ} {D : Distribution d → LSCMetric (Space d)} (W : World (d := d) P) (o : Option (Mollifier d)) (hD : IsLQGMetric ψ q D) {S : Set (Distribution d × C(Space d, ℝ))} (hS : An S) {t : Tst} {B v : ℝ}
    (e : ∀ h φ, Gd ψ D h → ((h, φ) ∈ S ↔ ¬ t.Hyp ψ B v (D h).toExtMetric φ)) (a : Scale → ℝ) (hm : AEMeasurable (fun ω => (W.h ω, W.cut o (dep v) ω)) P) :
    P (W.badHyp o ψ a D t B v) = (P.map fun ω => (W.h ω, W.cut o (dep v) ω)) ((fun p => (p.1, nfld ψ (a (dep v)) p.2)) ⁻¹' S) := by
  have hn : Measurable fun p : Distribution d × C(Space d, ℝ) => (p.1, nfld ψ (a (dep v)) p.2) := measurable_fst.prodMk (measurable_snd.sub_const _)
  have := Measure.isFiniteMeasure_map P fun ω => (W.h ω, W.cut o (dep v) ω)
  rw [Measure.map_apply₀ hm ((hS.preimage hn).nullMeasurableSet _)]
  refine measure_congr ?_
  filter_upwards [ae_gd hD W] with ω hω
  exact propext (e _ _ hω).symm

end

/-- **C10b: only the law of the world counts.** -/
theorem main (d : ℕ) [NeZero d] : StC10b d := by
  intro hd ψ q D _ hD Ω Ω' _ _ P P' _ _ W W' hk o ρ₀ ho v hv
  have h1 : (dep v).1 ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos one_le_two (neg_nonpos.2 hv)
  obtain ⟨m, l⟩ := Slf.main_law d hd P P' W W' hk o ρ₀ ho (dep v) (.inr h1)
  have m' := (Slf.main_law d hd P' P' W' W' rfl o ρ₀ (adm_congr hk ho) (dep v) (.inr h1)).1
  have key : ∀ a a' : Scale → ℝ, a (dep v) = a' (dep v) → ∀ (t : Tst) (B : ℝ), P (W.badHyp o ψ a D t B v) = P' (W'.badHyp o ψ a' D t B v) := fun a a' ha t B => by
    obtain ⟨S, hS, e⟩ := exists_hyp_set hD t B v
    rw [badHyp_law W o hD hS e a m, badHyp_law W' o hD hS e a' m', l, ha]
  refine ⟨fun s => ?_, fun a a' _ ha => ⟨fun Λ p h => ?_, key a a' ha⟩⟩
  · have hT : Measurable fun p : Distribution d × C(Space d, ℝ) => crossT (lfppDist ψ p.2) s (2 * s) := (ST.measurable_setDist_lfppDist ψ _ _).comp measurable_snd
    have e : ∀ x, P {ω | crossT (lfppDist ψ (W.cut o (dep v) ω)) s (2 * s) ≤ x} = P' {ω | crossT (lfppDist ψ (W'.cut o (dep v) ω)) s (2 * s) ≤ x} := fun x => by
      have hs : MeasurableSet {p : Distribution d × C(Space d, ℝ) | crossT (lfppDist ψ p.2) s (2 * s) ≤ x} := hT measurableSet_Iic
      have k1 := Measure.map_apply_of_aemeasurable m hs
      have k2 := Measure.map_apply_of_aemeasurable m' hs
      rw [l] at k1
      exact k1.symm.trans k2
    simp only [World.med, lowerMed, e]
  · exact (key a a' ha (.pkg Λ) 0).symm.le.trans h

end AlmostSureLFPP.Lwo
