import AlmostSureLFPP.AvgDir
import AlmostSureLFPP.SkelC7
import AlmostSureLFPP.ShrMain
import AlmostSureLFPP.MunMain
import AlmostSureLFPP.MdnTight
import AlmostSureLFPP.RtlMain
import AlmostSureLFPP.NerNear
import AlmostSureLFPP.LmtMain
import AlmostSureLFPP.LocRec
import AlmostSureLFPP.LocLim

/-!
# Step C9, fifth part: the factor is one, and the local match holds

Let the rows of members `o k` at depths `t k → ∞`, in the units of their medians, tend to a law under which `E = c·D`.
* `one`: `c = 1`: along a subsequence `T_k → c·D(h)` almost surely, so (D1, D2) the medians of the crossings of `T_k`, which are `1`, tend to `c`.
* `bad`: hence `T_k → D(h)` with all weights (`Near`), and B7 gives `P[the local match fails] → 0`.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology TopologicalSpace PositiveQMetric NonposCharge NonposCharge.Proofs AlmostSureLFPP.Skel
open HigherDimLFPP.DGZ (cbox obox)
open HigherDimLQGMetric (IsNormalizedLGF normLGFLaw)
open scoped ENNReal NNReal

namespace AlmostSureLFPP.Avg
variable {d : ℕ} [NeZero d] {K : NoiseKernel d} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}

theorem wld_lgf [IsProbabilityMeasure P] (S : Setup K P) (hd : 3 ≤ d) (hS : HasJointSharpField S) (θ : Bool) : IsNormalizedLGF (wld S hd hS θ).h P := by
  cases θ <;> exact S.isNormalizedLGF_h hd

theorem aemeas_phi [IsProbabilityMeasure P] (W : World (d := d) P) (o : Option (Mollifier d)) (ψ : ℝ) (a : Scale → ℝ) (v : ℝ) : AEMeasurable (W.φ o ψ a v) P :=
  (Rtl.aemeasurable_cut W o _).sub_const _

omit [NeZero d] in
/-- **the factor is one**, for fields with crossings of median one -/
theorem one_core [IsProbabilityMeasure P] (hd2 : 2 ≤ d) {ψ q s : ℝ} {D : Distribution d → LSCMetric (Space d)} (hch : IsCh d ψ q) (hD : IsLQGMetric ψ q D) (hs : 0 < s) (hs' : s < 1 / (100 * √d)) (hN : IsNormalized s D)
    {h : Ω → Distribution d} (hh : IsNormalizedLGF h P) {φ : ℕ → Ω → C(Space d, ℝ)} (hφ : ∀ n, AEMeasurable (φ n) P) (hm : ∀ n, lowerMed P (fun ω => crossT (lfppDist ψ (φ n ω)) s (2 * s)) = 1) {c : ℝ} (hc0 : 0 < c)
    (H : ∀ᵐ ω ∂P, Assembly.EpiConverges (fun n p => lfppDist ψ (φ n ω) p) fun p => ENNReal.ofReal c * D (h ω) p) : c = 1 := by
  have hGm : Measurable fun g => crossT (D g) s (2 * s) := Nzr.measurable_setDist hD (isCompact_cbox 0 s) (isCompact_lsph 0 _)
  have hmeas : ∀ n, AEMeasurable (fun ω => ENNReal.ofReal c⁻¹ * crossT (lfppDist ψ (φ n ω)) s (2 * s)) P := fun n =>
    ((ST.measurable_setDist_lfppDist ψ _ _).comp_aemeasurable (hφ n)).const_mul _
  have hlm : ∀ᵐ ω ∂P, Tendsto (fun n => ENNReal.ofReal c⁻¹ * crossT (lfppDist ψ (φ n ω)) s (2 * s)) atTop (𝓝 (crossT (D (h ω)) s (2 * s))) := by
    filter_upwards [H, Shr.main_ch d hd2 ψ q D hch hD P h hh s (2 * s) hs (by linarith)] with ω h1 h3
    refine epi_crossT (by omega) (fun _ => inv_pos.2 hc0) ?_ hs (by linarith) h3
    have h5 := epi_const_mul h1 (ENNReal.ofReal_ne_top (r := c⁻¹))
    have e1 : (fun p => ENNReal.ofReal c⁻¹ * (ENNReal.ofReal c * D (h ω) p)) = D (h ω) := funext fun p => by
      rw [← mul_assoc, ← ENNReal.ofReal_mul (inv_pos.2 hc0).le, inv_mul_cancel₀ hc0.ne', ENNReal.ofReal_one, one_mul]
    rw [e1] at h5
    exact h5
  have hun : UniqMed P fun ω => crossT (D (h ω)) s (2 * s) := by
    obtain ⟨hP, hid, -⟩ := HigherDimLQGMetric.normLGFLaw_spec d hd2
    have e : (fun g => shell s (AllChargeCovariance.intDist (D g).toExtMetric)) =ᵐ[normLGFLaw d] fun g => crossT (D g) s (2 * s) := by
      filter_upwards [ST.ae_isLength hD (normLGFLaw d) id hid] with g hg
      exact congrArg (fun F => crossT F s (2 * s)) (funext fun p => ST.intDist_univ hg p.1 p.2)
    exact uniqMed_comp hd2 hh hGm.aemeasurable ((Mun.main d hd2 ψ q D (shell s) hch hD (.shell hs hs') (hGm.aemeasurable.congr e.symm)).congr e)
  have h5 := med_tendsto hmeas hlm hun
  have h6 : ∀ n, lowerMed P (fun ω => ENNReal.ofReal c⁻¹ * crossT (lfppDist ψ (φ n ω)) s (2 * s)) = ENNReal.ofReal c⁻¹ := fun n => by
    rw [lowerMed_mul (ENNReal.ofReal_pos.2 (inv_pos.2 hc0)).ne' ENNReal.ofReal_ne_top, hm, mul_one]
  simp only [h6] at h5
  have h8 : lowerMed P (fun ω => crossT (D (h ω)) s (2 * s)) = 1 := (lowerMed_comp' hd2 hh hGm.aemeasurable).trans hN
  have h9 := tendsto_nhds_unique tendsto_const_nhds h5
  rw [h8, ENNReal.ofReal_eq_one] at h9
  exact inv_eq_one.1 h9

/-- **the factor is one** -/
theorem one (S : Setup K P) [IsProbabilityMeasure P] (hd : 3 ≤ d) (hS : HasJointSharpField S) {ψ q s : ℝ} (hψ : 0 < ψ) {D : Distribution d → LSCMetric (Space d)} (hch : IsCh d ψ q) (hD : IsLQGMetric ψ q D) (hs : 0 < s) (hs' : s < 1 / (100 * √d)) (hN : IsNormalized s D)
    {θ : Bool} {o : ℕ → Option (Mollifier d)} {t : ℕ → ℝ≥0} {r : ℕ → ℝ} (h0 : ∀ k, 0 ≤ r k) (hA : ∀ k, (wld S hd hS θ).Adm (o k) (r k)) (ht : Tendsto t atTop atTop) (hr : Tendsto (fun k => r k * (dep (t k)).1) atTop (𝓝 0))
    {ν : NoiseLaw d (FamLSC d × FamLSC d)} (hlim : Tendsto (fun k => S.lawWith (pr S θ ψ D (o k) ((wld S hd hS θ).med (o k) ψ s (dep (t k))) (t k))) atTop (𝓝 ν)) {c : PosReal} (hν : Mult c ν) : (c : ℝ) = 1 := by
  obtain ⟨u, hu, H⟩ := ae_epi S hd hS hψ hch hD h0 hA ht hr hlim hν (u := fun _ => 0) fun _ => ⟨0, fun x => by simp⟩
  have hh := wld_lgf S hd hS θ
  generalize wld S hd hS θ = Wo at *
  have hd2 : 2 ≤ d := by omega
  refine one_core hd2 hch hD hs hs' hN hh (φ := fun n => Wo.φ (o (u n)) ψ (Wo.med (o (u n)) ψ s) (t (u n))) (fun n => aemeas_phi Wo _ ψ _ _)
    (fun n => lowerMed_nfld Wo (o (u n)) hψ ((Mdn.main_a d hd2 ψ s hs P Wo _ _ (hA (u n))).1 _)) c.2 ?_
  filter_upwards [H, ST.ae_isLength hD P Wo.h hh] with ω h1 h4
  have h5 := h1 0
  have e0 : expWeight ψ (0 : C(Space d, ℝ)) (D (Wo.h ω)) = D (Wo.h ω) := ST.expWeight_zero ψ h4
  rw [e0] at h5
  simp only [add_zero] at h5
  exact h5

/-- **the local match along the sequence** -/
theorem bad (S : Setup K P) [IsProbabilityMeasure P] (hd : 3 ≤ d) (hS : HasJointSharpField S) {ψ q s : ℝ} (hψ : 0 < ψ) {D : Distribution d → LSCMetric (Space d)} (hch : IsCh d ψ q) (hD : IsLQGMetric ψ q D) (hs : 0 < s) (hs' : s < 1 / (100 * √d)) (hN : IsNormalized s D)
    {θ : Bool} {o : ℕ → Option (Mollifier d)} {t : ℕ → ℝ≥0} {r : ℕ → ℝ} (h0 : ∀ k, 0 ≤ r k) (hA : ∀ k, (wld S hd hS θ).Adm (o k) (r k)) (ht : Tendsto t atTop atTop) (hr : Tendsto (fun k => r k * (dep (t k)).1) atTop (𝓝 0))
    {ν : NoiseLaw d (FamLSC d × FamLSC d)} (hlim : Tendsto (fun k => S.lawWith (pr S θ ψ D (o k) ((wld S hd hS θ).med (o k) ψ s (dep (t k))) (t k))) atTop (𝓝 ν)) {c : PosReal} (hν : Mult c ν)
    {B cap η ζ : ℝ} (hB : 0 ≤ B) (hcap : 0 < cap) (hη : 0 < η) (hζ : 0 < ζ) : Tendsto (fun k => P ((wld S hd hS θ).badHyp (o k) ψ ((wld S hd hS θ).med (o k) ψ s) D (.lm cap η ζ) B (t k))) atTop (𝓝 0) := by
  have hc := one S hd hS hψ hch hD hs hs' hN h0 hA ht hr hlim hν
  have hd2 : 2 ≤ d := by omega
  obtain ⟨f, hf, hdir⟩ := (Dir.dns_csm (d := d)).exists_seq
  have hfb : ∀ j, ∃ B, ∀ x, |f j x| ≤ B := fun j => by
    obtain ⟨B, hB⟩ := (hf j).2.exists_bound_of_continuous (f j).continuous
    exact ⟨B, hB⟩
  refine Lmt.main (Loc.main_a d) (Loc.main_b d) hd2 ψ q D hD f hdir P (wld S hd hS θ).h (wld_lgf S hd hS θ) (fun k => (wld S hd hS θ).φ (o k) ψ ((wld S hd hS θ).med (o k) ψ s) (t k)) ?_ B cap η ζ hB hcap hη hζ
  refine Ner.main_a d ψ f hψ P (fun ω => D ((wld S hd hS θ).h ω)) _ (Eventually.of_forall fun k => aemeas_phi _ _ ψ _ _) fun u hu => ?_
  obtain ⟨u', hu', H⟩ := ae_epi S hd hS hψ hch hD (fun k => h0 (u k)) (fun k => hA (u k)) (ht.comp hu.tendsto_atTop) (hr.comp hu.tendsto_atTop) (hlim.comp hu.tendsto_atTop) hν hfb
  refine ⟨u', hu', H.mono fun ω hω i => ?_⟩
  have h1 := hω i
  simp only [hc, ENNReal.ofReal_one, one_mul] at h1
  exact h1

end AlmostSureLFPP.Avg
