import AlmostSureLFPP.AvgPr
import AlmostSureLFPP.CptMain
import NonposCharge.Proofs.S11Rig

/-!
# Step C9, sixth part: rigidity on the limits of rows

* `cstar_mem`: `C⁻¹D ≤ E ≤ CD` and a pair of points with `0 < D < ∞` give bounds for the optimal constant.
* `mult_of_system`: normalization and rigidity: in a scale system with bounded optimal constants almost surely `E = c(ω)·D`.
* `row_facts`: these hypotheses for the limit of a sequence of rows, from the clause of C6.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology TopologicalSpace PositiveQMetric NonposCharge NonposCharge.Proofs AlmostSureLFPP.Skel
open NonposCharge.Proofs.S10Lim NonposCharge.Proofs.S10Can NonposCharge.Proofs.S10Scl NonposCharge.Proofs.S10Loc NonposCharge.Proofs.Sys14
open scoped ENNReal NNReal

namespace AlmostSureLFPP.Avg
variable {d : ℕ}

/-- a pair of points at positive finite distance -/
def Fin1 (E : ExtMetric (Space d)) : Prop := ∃ x y : Space d, E (x, y) ≠ 0 ∧ E (x, y) ≠ ∞

theorem cstar_mem {O : Type*} (A : ScaleData d O) (ω : O) [IsProbabilityMeasure (A.law ω)] {C : ℝ} (hC : 1 ≤ C) (h : ∀ᵐ p ∂A.law ω, Cpt.Le p.2.2 C p.2.1 ∧ Cpt.Le p.2.1 C p.2.2 ∧ Fin1 p.2.1) :
    A.Cstar ω ∈ Icc (ENNReal.ofReal (C + 1)⁻¹) (ENNReal.ofReal (C + 1)) := by
  constructor
  · refine le_iInf fun c => le_iInf fun hc => le_iInf fun hle => ENNReal.ofReal_le_ofReal ?_
    have hc' : (0 : ℝ) < c := by exact_mod_cast hc
    obtain ⟨p, ⟨-, h2, x, y, h0, h1⟩, h3⟩ := (h.and hle).exists
    have h4 : 1 * p.2.1 (x, y) ≤ ENNReal.ofReal (C * c) * p.2.1 (x, y) := by
      rw [one_mul, ENNReal.ofReal_mul (by linarith), mul_assoc]
      exact (h2 x y).trans (mul_le_mul' le_rfl (h3 x y))
    have h5 := ENNReal.one_le_ofReal.1 ((ENNReal.mul_le_mul_iff_left h0 h1).1 h4)
    rw [inv_le_iff_one_le_mul₀' (by linarith)]
    nlinarith
  · obtain ⟨c, hc1, hc2⟩ := exists_rat_btwn (lt_add_one C)
    have hc3 : 0 < c := by exact_mod_cast (by linarith : (0 : ℝ) < c)
    refine le_trans (iInf_le_of_le c (iInf_le_of_le hc3 (iInf_le _ ?_))) (ENNReal.ofReal_le_ofReal hc2.le)
    filter_upwards [h] with p hp x y
    exact (hp.1 x y).trans (mul_le_mul' (ENNReal.ofReal_le_ofReal hc1.le) le_rfl)

variable [NeZero d] {K : NoiseKernel d}

theorem mult_of_system (hd : 3 ≤ d) {ψ : ℝ} (hψ : 0 < ψ) (hq : charge K ψ ≤ 0) {O : Type*} [MeasurableSpace O] {A : ScaleData d O} {Pi : Measure O} (hS : IsScaleSystem K ψ A Pi) {C₁ : ℝ} (hC₁ : 0 < C₁) (hC : ∀ᵐ ω ∂Pi, A.Cstar ω ∈ Icc (ENNReal.ofReal C₁⁻¹) (ENNReal.ofReal C₁)) :
    ∀ᵐ ω ∂Pi, ∀ᵐ p ∂A.law ω, p.2.2 = smulMet (Nor.cst A ω) p.2.1 := by
  obtain ⟨⟨O', hm, h0, hmaps, hO⟩, hN⟩ := normalized_scaleSystem hd hψ hq A Pi hS hC₁ hC
  obtain ⟨h1, h2⟩ := hN O' hmaps hm h0 hO
  have h3 : ∀ᵐ ω : O' ∂Pi.comap Subtype.val, ∀ᵐ p ∂A.law ω, p.2.2 = smulMet (Nor.cst A ω) p.2.1 := by
    filter_upwards [NonposCharge.Proofs.rigidity hd hψ hq h1 h2] with ω hω
    rw [Nor.normalize_law, (Nor.scE d _).measurableEmbedding.ae_map_iff] at hω
    filter_upwards [hω] with p hp
    have hp' : p.2.1 = smulMet (Nor.cst A ω)⁻¹ p.2.2 := hp
    rw [hp', Nor.smulMet_smulMet, mul_inv_cancel, Nor.smulMet_one]
  have h4 := (ae_restrict_iff_subtype hm (p := fun ω => ∀ᵐ p ∂A.law ω, p.2.2 = smulMet (Nor.cst A ω) p.2.1)).2 h3
  rwa [Measure.restrict_eq_self_of_ae_mem (mem_ae_iff.2 h0)] at h4

/-- the clause of C6 for one law -/
def Cl (C : ℝ) (ν : NoiseLaw d (FamLSC d × FamLSC d)) : Prop := ∀ᵐ q ∂ν.toMeasure, Rws.LimO q.2.1 ∧ Rws.LimO q.2.2 ∧ ∀ x, famMet q.2.2 x ≤ ENNReal.ofReal C * famMet q.2.1 x ∧ famMet q.2.1 x ≤ ENNReal.ofReal C * famMet q.2.2 x

omit [NeZero d] in
theorem aemeas_fmap {C : ℝ} {ν : NoiseLaw d (FamLSC d × FamLSC d)} (h : Cl C ν) : AEMeasurable (Cpt.fmap (d := d)) ν.toMeasure :=
  measurable_fst.aemeasurable.prodMk
    ((aemeasurable_famMet (measurable_fst.comp measurable_snd) (h.mono fun _ h => ⟨h.1.reg, S10Loc.famMet_fam h.1.reg h.1.out⟩)).prodMk
      (aemeasurable_famMet (measurable_snd.comp measurable_snd) (h.mono fun _ h => ⟨h.2.1.reg, S10Loc.famMet_fam h.2.1.reg h.2.1.out⟩)))

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}

theorem row_facts (S : Setup K P) (hd : 3 ≤ d) {ψ q : ℝ} (hψ : 0 < ψ) {D : Distribution d → LSCMetric (Space d)} (hD : IsLQGMetric ψ q D) {C : ℝ} (hC : 1 ≤ C) {θ : Bool} {o : ℕ → Option (Mollifier d)} {a : ℕ → ℝ} {t : ℕ → ℝ≥0} {ν : NoiseLaw d (FamLSC d × FamLSC d)}
    (hlim : Tendsto (fun k => S.lawWith (pr S θ ψ D (o k) (a k) (t k))) atTop (𝓝 ν)) (h : Cl C ν) :
    IsProbabilityMeasure (ν.toMeasure.map Cpt.fmap) ∧ ∀ᵐ p ∂ν.toMeasure.map Cpt.fmap, Cpt.Le p.2.2 C p.2.1 ∧ Cpt.Le p.2.1 C p.2.2 ∧ Fin1 p.2.1 := by
  have hst := Rwl.strong_of hd hD
  obtain ⟨B, hB⟩ := exists_bar hd hψ hst S
  obtain ⟨hp, h1⟩ := Cpt.ae_first hB (fun k => Rwl.measurable_finFam S hψ θ (o k) (a k) (t k)) hlim
  have hF := aemeas_fmap h
  refine ⟨(Measure.isProbabilityMeasure_map_iff hF).2 hp, ?_⟩
  have h2 := Cpt.ae_good hB hC h1 (h.mono fun q h => ⟨h.1.reg, h.2.1.reg, h.1.out, h.2.1.out, h.2.2⟩)
  have := (setup₀ S).isProbabilityMeasure
  have h3 : ∀ᵐ w ∂noiseLaw S, Fin1 (B w) := by
    filter_upwards [S14Unq.ae_exists_finite hd hst _ (isLGFPlusCont_Hfine hd (setup₀ S)), hB.ae_eq] with w ⟨x, y, hxy, hw⟩ h5
    have h6 : B w (x, y) < ∞ := by rw [h5]; exact hw
    exact ⟨x, y, fun h0 => hxy (((B w).eq_zero_iff _ _).1 h0), h6.ne⟩
  have h4 : (ν.toMeasure.map Cpt.fmap).map Prod.fst = noiseLaw S := by
    rw [AEMeasurable.map_map_of_aemeasurable measurable_fst.aemeasurable hF]
    exact mem_lawSet_of_tendsto (fun k => lawWith_mem S (measurable_pr S hd hψ hD θ (o k) (a k) (t k))) hlim
  rw [← h4] at h3
  filter_upwards [h2, ae_of_ae_map measurable_fst.aemeasurable h3] with p h5 h6
  exact ⟨h5.2.1, h5.2.2, by rw [h5.1]; exact h6⟩

end AlmostSureLFPP.Avg
