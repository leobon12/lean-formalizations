import AllChargeCovariance.FewLoc
import AllChargeCovariance.FewDen
import NonposCharge.Proofs.S12AllA

/-!
# The event of one label

`exists_label_ev`: for the label `(z, j)` there is an event `Ev`, determined by the noise in the region of the label and the band fields between `j - b` and `j`, such that, if the coarse field `g_j` is at most `ε₁`:
label far with `(ε, A)` ⇒ `Ev` ⇒ label far with `(ε/4, A + 2)`. `Ev` is the event that the pair of the band metrics (the label metrics without the coarse field) is far with `(ε/2, A + 1)`.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology TopologicalSpace
open PositiveQMetric HigherDimLQGMetric NonposCharge NonposCharge.Proofs LQGMetric.MetricGeometry
open HigherDimLFPP.DGZ (cbox obox latPt)
open scoped NNReal ENNReal

namespace AllChargeCovariance.Few
open NonposCharge.Proofs.Sys

variable {d : ℕ}

theorem kap_add (K : NoiseKernel d) (ξ : ℝ) (a b : ℕ) : Cer.kapX K ξ (a + b) = Cer.kapX K ξ a * Cer.kapX K ξ b := Subtype.ext (by
  change (2 : ℝ) ^ (chi K ξ * ((a + b : ℕ) : ℝ)) = (2 : ℝ) ^ (chi K ξ * (a : ℝ)) * (2 : ℝ) ^ (chi K ξ * (b : ℝ))
  rw [← Real.rpow_add two_pos]; congr 1; push_cast; ring)

theorem starNorm_neg (g : Space d → ℝ) : starNorm (fun x => -g x) = starNorm g := by
  unfold starNorm
  refine iSup_congr fun x => iSup_congr fun _ => ?_
  rw [abs_neg, show (fun x => -g x) = -g from rfl, fderiv_neg, norm_neg]

variable [NeZero d] {K : NoiseKernel d} {ξ : ℝ} {X : Distribution d → LSCMetric (Space d)}

theorem exists_label_ev (hd : 3 ≤ d) (hξ : 0 < ξ) (hX : IsStrongExpMetric ξ (charge K ξ) X) (T : Pul.PullTheory ξ (charge K ξ) X) {b₀ : ℕ} (hb₀ : IsBaseShift K b₀) (b : ℕ)
    {ε A ε₁ : ℝ} (hε₁ : 0 ≤ ε₁) (hε : ε ≤ 1) (hA : 1 ≤ A) (hs : 8 * (ξ * ε₁) * (A + 2) ≤ ε / 2)
    {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} (S : Setup K P) {p : Space d} (hp : p ≠ 0) (hpR : 64 * (d : ℝ) ≤ ‖p‖)
    {M : Ω → ExtMetric (Space d)} (hM : Ske.IsChartMet X (charge K ξ) hp P S.Hfine M) {z : Space d} (hz : z ∈ cbox (0 : Space d) 3) {j : ℕ} (hj : 8 ≤ j) (hbj : b ≤ j) :
    ∃ Ev : Set Ω, DeterminedBy P (sigN S b₀ b z j) Ev ∧
      (∀ᵐ ω ∂P, ω ∈ farEvent K ξ X S M ε A z j → starNorm (S.coarseIncr b z j ω) ≤ ENNReal.ofReal ε₁ → ω ∈ Ev) ∧
      ∀ᵐ ω ∂P, ω ∈ Ev → starNorm (S.coarseIncr b z j ω) ≤ ENNReal.ofReal ε₁ → ω ∈ farEvent K ξ X S M (ε / 4) (A + 2) z j := by
  have := S.isProbabilityMeasure
  obtain ⟨Dh, hDr, hDm, hD⟩ := exists_local hd T S hp hpR hM hb₀ le_rfl hz hj
  obtain ⟨G, hGm, hG⟩ := exists_local_bar hd hξ hX S hb₀ le_rfl z j
  obtain ⟨c, rfl⟩ : ∃ c, j = c + b := ⟨j - b, by omega⟩
  have hcb := Nat.le_add_right c b
  have hεε : 0 ≤ ξ * ε₁ := by positivity
  obtain ⟨T', hT', hT'i⟩ := All12.exists_farSet (d := d) (by omega) (ε / 2) (A := A + 1) (by linarith)
  let BM : Ω → ExtMetric (Space d) := fun ω => bandMet S ξ (Cer.kapX K ξ c) (Cer.kapX K ξ b) c b z ω (M ω)
  let BE : Ω → ExtMetric (Space d) := fun ω => bandMet S ξ (Cer.kapX K ξ c) (Cer.kapX K ξ b) c b z ω (S.barMet X ω)
  let Y : Ω → Den.FamA d := fun ω => annPair (BM ω) (BE ω)
  have hreg : ∀ᵐ ω ∂P, IsLocallyRegular (BM ω) ∧ IsLocallyRegular (BE ω) := by
    filter_upwards [hD, hG] with ω h1 h2
    exact ⟨bandMet_regular S ξ _ _ c b z ω h1.1, bandMet_regular S ξ _ _ c b z ω h2.1⟩
  -- the data which are measurable for the noise near the label
  let D₀ : Ω → Den.DatW d := fun ω => (Cor.bfA S hcb z (b₀ : ℝ≥0) ω, famU (Dh ω), G ω)
  have hD₀ : Measurable[sigN S b₀ b z (c + b)] D₀ := by
    refine Measurable.prodMk ?_ (Measurable.prodMk (hDm.mono le_sup_left le_rfl) (hGm.mono le_sup_left le_rfl))
    refine (Cor.measurable_bfA S hcb z (b₀ : ℝ≥0)).mono ?_ le_rfl
    rw [sigN, Nat.add_sub_cancel]; exact le_sup_right
  have hle : sigN S b₀ b z (c + b) ≤ (inferInstance : MeasurableSpace Ω) := sup_le (wnsComplete_le _ _) (sig_le S (Nat.sub_le _ _) z)
  have key : ∀ B : Set (Den.FamA d), MeasurableSet B → ∃ B' : Set (Den.DatW d), MeasurableSet B' ∧ Y ⁻¹' B =ᵐ[P] D₀ ⁻¹' B' := by
    intro B hB
    obtain ⟨B', hB', hiff⟩ := Den.exists_borel (d := d) (by omega) hξ.le hB
    refine ⟨B', hB', ?_⟩
    filter_upwards [hD, hG, Den.band_eq_weyl hd S ξ c b b₀ z] with ω h1 h2 h3
    have hc : Continuous fun x => S.H 0 ((c + b + b₀ : ℕ) : ℝ) x ω := S.continuous_H (Nat.cast_nonneg _) ω
    have r1 := Nor.zoomMet_isLocallyRegular ξ (Cer.kapX K ξ (c + b)) hc z (c + b) h1.1
    have r2 := Nor.zoomMet_isLocallyRegular ξ (Cer.kapX K ξ (c + b)) hc z (c + b) h2.1
    have h4 := hiff (Cor.bfC S hcb z (b₀ : ℝ≥0) ω) (Dh ω) _ (hDr ω) r2
    rw [h2.2] at h4
    refine propext (Iff.trans ?_ h4)
    change annPair (BM ω) (BE ω) ∈ B ↔ _
    have e1 : BM ω = weylMet (zoomMet ξ (Cer.kapX K ξ (c + b)) (fun x => S.H 0 ((c + b + b₀ : ℕ) : ℝ) x ω) z (c + b) (M ω)) (Den.wg ξ (Cor.bfC S hcb z (b₀ : ℝ≥0) ω)) := by
      rw [kap_add]; exact h3 _ _ _ h1.1
    have e2 : BE ω = weylMet (zoomMet ξ (Cer.kapX K ξ (c + b)) (fun x => S.H 0 ((c + b + b₀ : ℕ) : ℝ) x ω) z (c + b) (S.barMet X ω)) (Den.wg ξ (Cor.bfC S hcb z (b₀ : ℝ≥0) ω)) := by
      rw [kap_add]; exact h3 _ _ _ h2.1
    have e3 : annPair (BM ω) (BE ω) = annPair (weylMet (Dh ω) (Den.wg ξ (Cor.bfC S hcb z (b₀ : ℝ≥0) ω))) (BE ω) := by
      funext F
      refine Prod.ext ?_ rfl
      change (BM ω).fam F.1 = (weylMet (Dh ω) _).fam F.1
      rw [e1]
      exact weyl_congr r1 (hDr ω) h1.2 ξ _ F.1 F.2
    rw [e3, e2]
  have hY : AEMeasurable Y P := by
    have : ∀ F : Polycube d, SecondCountableTopology (LSCOn F.1) := fun F => Nor.secondCountable_lscOn (d := d) F.1
    refine NullMeasurable.aemeasurable fun B hB => ?_
    obtain ⟨B', hB', he⟩ := key B hB
    exact NullMeasurableSet.congr (((hD₀.mono hle le_rfl) hB').nullMeasurableSet) he.symm
  have hlab : ∀ᵐ ω ∂P, (labelMet ξ (Cer.kapX K ξ) (S.levels ω) (M ω) z (c + b) = weylMet (BM ω) fun x => Real.exp (ξ * S.coarseIncr b z (c + b) ω x)) ∧
      labelMet ξ (Cer.kapX K ξ) (S.levels ω) (S.barMet X ω) z (c + b) = weylMet (BE ω) fun x => Real.exp (ξ * S.coarseIncr b z (c + b) ω x) := by
    filter_upwards [hD, hG, Den.label_eq_weyl hd S ξ c b z] with ω h1 h2 h3
    exact ⟨h3 _ _ _ (kap_add K ξ c b) _ h1.1, h3 _ _ _ (kap_add K ξ c b) _ h2.1⟩
  refine ⟨Y ⁻¹' T', ?_, ?_, ?_⟩
  · have := Measure.isFiniteMeasure_map P Y
    obtain ⟨B, hB, hBe⟩ := (hT' (P.map Y)).exists_measurable_superset_ae_eq |>.imp fun G h => h.2
    obtain ⟨B', hB', he⟩ := key B hB
    have hBe' : Y ⁻¹' B =ᵐ[P] Y ⁻¹' T' := ae_of_ae_map hY hBe
    exact ⟨D₀ ⁻¹' B', hD₀ hB', hBe'.symm.trans he⟩
  · filter_upwards [hreg, hlab, Den.ae_contDiff_coarseIncr hd S b z (c + b)] with ω h1 h2 h3 h4 h5
    refine (hT'i _ _ h1.1 h1.2).2 (All12.isFar_tilt hξ hε₁ hε hA (by nlinarith) h1.1 h1.2 h3.continuous h5 ?_)
    rw [← h2.1, ← h2.2]; exact h4
  · filter_upwards [hreg, hlab, Den.ae_contDiff_coarseIncr hd S b z (c + b)] with ω h1 h2 h3 h4 h5
    have h6 := (hT'i _ _ h1.1 h1.2).1 h4
    have hback : ∀ D : ExtMetric (Space d), IsLocallyRegular D →
        (weylMet (weylMet D fun x => Real.exp (ξ * S.coarseIncr b z (c + b) ω x)) fun x => Real.exp (ξ * -S.coarseIncr b z (c + b) ω x)) = D := fun D hD => by
      refine (weyl_add hD ξ h3.continuous h3.continuous.neg).trans (Eq.trans ?_ (weyl_zero hD ξ))
      congr 1; funext x; exact congrArg (fun t => Real.exp (ξ * t)) (add_neg_cancel _)
    have hw : Continuous fun x => Real.exp (ξ * S.coarseIncr b z (c + b) ω x) := Real.continuous_exp.comp (continuous_const.mul h3.continuous)
    have h7 := All12.isFar_tilt (ε := ε / 2) (a := A + 1) hξ hε₁ (by linarith) (by linarith) (by linarith)
      (weylMet_isLocallyRegular h1.1 hw fun _ => Real.exp_pos _) (weylMet_isLocallyRegular h1.2 hw fun _ => Real.exp_pos _) h3.continuous.neg
      ((starNorm_neg _).trans_le h5) (by rw [← hback _ h1.1, ← hback _ h1.2] at h6; exact h6)
    change IsFar (ε / 4) (A + 2) _ _
    rw [h2.1, h2.2]
    convert h7 using 1 <;> ring

end AllChargeCovariance.Few
