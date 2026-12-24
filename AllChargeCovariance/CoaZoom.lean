import AllChargeCovariance.CoaUnit
import NonposCharge.Proofs.S10SysD
import NonposCharge.Proofs.S14SysE

/-!
# The zoom of the pulled-back metric

`zoom_isPullMet`: the zoom `zoomMet ξ κ_j f_j z j M` of the pulled-back metric of `H_{0,∞}` for the chart `ψ_p` is the pulled-back metric of `H'_{0,∞}` (the field of the noise rescaled at `(z, j)`) for the chart `ψ_{p'}`,
`p' = 2^j (p - z)`, and the window `2^j (W - z)`. Here the Weyl law and the zoom of `Pul.PullTheory` are used, and nothing else. `zoom_tail`: with `UnitTail` the escape distances at all labels have the same tail; this is the analogue of `Sys14.tail_point`.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology TopologicalSpace
open PositiveQMetric HigherDimLQGMetric NonposCharge NonposCharge.Proofs
open HigherDimLFPP.DGZ (cbox obox)
open scoped NNReal ENNReal Distributions

namespace AllChargeCovariance.Coa

attribute [local instance] cylinder

variable {d : ℕ}

theorem IsPullMet.congr {D : Distribution d → LSCMetric (Space d)} {q : ℝ} {U V : Opens (Space d)} {φ : ConformalDiffeo U V} {W : Set (Space d)} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    {η η' : Ω → Distribution d} {M M' : Ω → ExtMetric (Space d)} (h : Pul.IsPullMet D q φ W P η M) (hη : ∀ᵐ ω ∂P, η ω = η' ω) (hM : ∀ᵐ ω ∂P, M ω = M' ω) :
    Pul.IsPullMet D q φ W P η' M' := by
  intro N h1 h2 Ω' _ P' π g' hr
  have hq := hr.mp.quasiMeasurePreserving
  filter_upwards [h N h1 h2 P' π g' ⟨hr.mp, hr.adm, by
    filter_upwards [hr.eq, hq.ae hη] with ω' e1 e2
    rw [e1, e2]⟩, hq.ae hM] with ω' e1 e2
  rw [← e2, e1]

theorem two_pow_pos (x : ℝ) : (0 : ℝ) < (2 : ℝ) ^ x := Real.rpow_pos_of_pos two_pos x

theorem affineComp_congr_r {r r' : ℝ} (h : r = r') (z : Space d) (T : Distribution d) : affineComp r z T = affineComp r' z T := by rw [h]

variable [NeZero d] {K : NoiseKernel d} {ξ : ℝ} {X : Distribution d → LSCMetric (Space d)}

/-- **The zoom of the pulled-back metric.** -/
theorem zoom_isPullMet (hd : 3 ≤ d) (T : Pul.PullTheory ξ (charge K ξ) X) {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} (S : Setup K P) {p z : Space d} (hp : p ≠ 0) (hz : z ≠ p) (j : ℕ)
    (hp' : ((2 : ℝ) ^ (-(j : ℝ)))⁻¹ • (p - z) ≠ 0) (S' : Setup K P) (hS' : S'.W = fun v => S.W (noiseSim (j : ℝ) z (LinearIsometryEquiv.refl ℝ (Space d)) v))
    {W : Set (Space d)} (hWc : IsCompact W) (hWU : W ⊆ Cha.away p) {M : Ω → ExtMetric (Space d)} (hM : Pul.IsPullMet X (charge K ξ) (Cha.chart hp) W P S.Hfine M) :
    Pul.IsPullMet X (charge K ξ) (Cha.chart hp') ((fun x => z + (2 : ℝ) ^ (-(j : ℝ)) • x) ⁻¹' W) P S'.Hfine fun ω => zoomMet ξ (Cer.kapX K ξ j) (S.levels ω j) z j (M ω) := by
  have := S.isProbabilityMeasure
  have hU := Cha.isPreconnected_away (by omega : 2 ≤ d) p
  have hU' := Cha.isPreconnected_away (by omega : 2 ≤ d) (((2 : ℝ) ^ (-(j : ℝ)))⁻¹ • (p - z))
  set q := charge K ξ with hq
  set r : PosReal := twoPow (-(j : ℝ)) with hr
  have hrv : (r : ℝ) = (2 : ℝ) ^ (-(j : ℝ)) := rfl
  have hηL := isLGFPlusCont_Hfine hd S
  have hηA : IsAdmissible (E := Space d) S.Hfine P := (ST.isAdmissible_iff_LGF _ _).2 hηL
  set f : Ω → C(Space d, ℝ) := fun ω => -S.sharp (j : ℝ≥0) ω with hf
  have hfm : Measurable f := ContinuousMap.measurable_iff_eval.2 fun x => ((ContinuousMap.measurable_iff_eval.1 (S.measurable_sharp _)) x).neg
  have h1 := T.weyl (Cha.chart hp) hU hWc hWU P _ hηA f hfm M hM
  have h1L : IsLGFPlusCont (fun ω => addFun (S.Hfine ω) (f ω)) P := hηL.addFun hfm
  have h1r := T.regular (Cha.chart hp) hU hWc hWU P _ ((ST.isAdmissible_iff_LGF _ _).2 h1L) _ h1
  have hWp : (fun x => z + (r : ℝ) • x) ⁻¹' W ⊆ Cha.away ((r : ℝ)⁻¹ • (p - z)) := fun x hx h => hWU hx (by
    change x = _ at h
    change z + (r : ℝ) • x = p
    rw [h, smul_smul, mul_inv_cancel₀ r.2.ne', one_smul, add_sub_cancel])
  have hWc' : IsCompact ((fun x => z + (r : ℝ) • x) ⁻¹' W) := by
    let e : Space d ≃ₜ Space d := (Homeomorph.smulOfNeZero (r : ℝ) r.2.ne').trans (Homeomorph.addLeft z)
    exact e.isCompact_preimage.2 hWc
  have h2 := T.zoom (Cha.chart hp) (Cha.chart hp') z (Cha.psi p z) r (r * ⟨Cha.lamP p z, Cha.lamP_pos hp hz⟩) ((Cha.refl (z - p)).trans (Cha.refl p)) hU (Cha.chart_zoom hp hz r.2 hp') hWc hWU hWp
    P _ ((ST.isAdmissible_iff_LGF _ _).2 h1L) _ h1
  have h2L := h1L.affine r.2 z (q * Real.log r)
  have h3 := T.weyl (Cha.chart hp') hU' hWc' hWp P _ ((ST.isAdmissible_iff_LGF _ _).2 h2L) (fun _ => ContinuousMap.const _ (-(q * Real.log r))) measurable_const _ h2
  refine IsPullMet.congr h3 ?_ ?_
  · have hs := fineBelow_scaling S (j : ℝ) z S' hS' (t := (j : ℝ≥0)) (t' := 0) (by simp)
    filter_upwards [hs] with ω e
    rw [fineBelow_eq_addFun, fineBelow_eq_addFun] at e
    have e0 : -S'.sharp 0 ω = 0 := by
      ext x
      change -(S'.H 0 ((0 : ℝ≥0) : ℝ) x ω) = 0
      rw [NNReal.coe_zero, S'.band_self, neg_zero]
    rw [e0] at e
    have e1 : ∀ F : Distribution d, addFun F 0 = F := fun F => by rw [addFun, ofCont_zero, add_zero]
    rw [e1] at e
    rw [← e, HigherDimLQGMetric.addConst, addFun, addFun, add_assoc, ← ofCont_add]
    have e2 : ContinuousMap.const (Space d) (q * Real.log r) + ContinuousMap.const (Space d) (-(q * Real.log r)) = 0 := by
      ext x; exact add_neg_cancel _
    rw [e2, ofCont_zero, add_zero]
    rfl
  · filter_upwards [h1r] with ω hreg
    have hreg2 := affMet_isLocallyRegular hreg 1 r z
    have ew : (weylMet (M ω) fun x => Real.exp (ξ * f ω x)) = weylMet (M ω) fun x => Real.exp (-ξ * S.levels ω j x) := by
      congr 1; funext x; congr 1
      change ξ * -(S.H 0 ((j : ℝ≥0) : ℝ) x ω) = -ξ * S.H 0 (j : ℝ) x ω
      rw [NNReal.coe_natCast]; ring
    have hc : (twoPow (j : ℝ) * (Cer.kapX K ξ j)⁻¹ : PosReal) = expPos (ξ * -(q * Real.log r)) := Subtype.ext <| by
      change (2 : ℝ) ^ (j : ℝ) * ((2 : ℝ) ^ (chi K ξ * j))⁻¹ = Real.exp (ξ * -(q * Real.log ((2 : ℝ) ^ (-(j : ℝ)))))
      rw [Real.log_rpow two_pos, ← Real.rpow_neg two_pos.le, Real.rpow_def_of_pos two_pos, Real.rpow_def_of_pos two_pos, ← Real.exp_add, chi, ← hq]
      congr 1; ring
    have e3 : (weylMet (affMet 1 r z (weylMet (M ω) fun x => Real.exp (ξ * f ω x))) fun x => Real.exp (ξ * (ContinuousMap.const (Space d) (-(q * Real.log r))) x)) =
        smulMet (expPos (ξ * -(q * Real.log r))) (affMet 1 r z (weylMet (M ω) fun x => Real.exp (ξ * f ω x))) := Nor.weylMet_const hreg2 (expPos (ξ * -(q * Real.log r)))
    rw [e3, Nor.smulMet_affMet, ← hc, mul_one, ew]
    rfl

/-- **Escape tail at all labels**, `z ∈ C_2`, `j ≥ 3`, for the metric of the window `C_3`. -/
theorem zoom_tail (hd : 3 ≤ d) (T : Pul.PullTheory ξ (charge K ξ) X) (U : UnitTail K ξ X (4096 * d)) {a : ℝ} (ha : 0 ≤ a) : ∃ C : ℝ, 0 < C ∧
    ∀ {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} (S : Setup K P) {p : Space d} (hp : p ≠ 0), 4096 * (d : ℝ) ≤ ‖p‖ → ∀ M : Ω → ExtMetric (Space d),
      Pul.IsPullMet X (charge K ξ) (Cha.chart hp) (cbox 0 3) P S.Hfine M → ∀ z ∈ cbox (0 : Space d) 2, ∀ j : ℕ, 3 ≤ j → ∀ v : ℝ, 0 ≤ v →
        P {ω | Sys14.esc (zoomMet ξ (Cer.kapX K ξ j) (S.levels ω j) z j (M ω)) < ENNReal.ofReal (Real.exp (-v))} ≤ ENNReal.ofReal (C * Real.exp (-(a * v))) := by
  obtain ⟨C, hC, h⟩ := U a ha
  refine ⟨C, hC, fun {Ω _ P} S {p} hp hpR M hM z hz j hj v hv => ?_⟩
  have hd0 : 0 < d := by omega
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd0
  have hW3 : cbox (0 : Space d) 3 ⊆ Cha.away p := fun x hx => cbox8_subset_away hd0 hpR fun i => (hx i).trans (by norm_num)
  have hzp : z ≠ p := hW3 fun i => (hz i).trans (by norm_num)
  have hr0 := two_pow_pos (-(j : ℝ))
  have hr8 : (2 : ℝ) ^ (-(j : ℝ)) ≤ 1 / 8 := by
    calc (2 : ℝ) ^ (-(j : ℝ)) ≤ (2 : ℝ) ^ (-(3 : ℝ)) := Real.rpow_le_rpow_of_exponent_le one_le_two (neg_le_neg (by exact_mod_cast hj))
      _ = 1 / 8 := by norm_num [Real.rpow_neg]
  have hp' : ((2 : ℝ) ^ (-(j : ℝ)))⁻¹ • (p - z) ≠ 0 := smul_ne_zero (inv_ne_zero hr0.ne') (sub_ne_zero.2 hzp.symm)
  have hR : 4096 * (d : ℝ) ≤ ‖((2 : ℝ) ^ (-(j : ℝ)))⁻¹ • (p - z)‖ := by
    rw [norm_smul, norm_inv, Real.norm_eq_abs, abs_of_pos hr0]
    have h1 := Cha.norm_le_of_cbox (by norm_num) hz
    have h2 := norm_sub_norm_le p z
    have h3 : 8 ≤ ((2 : ℝ) ^ (-(j : ℝ)))⁻¹ := by
      rw [le_inv_comm₀ (by norm_num) hr0]; linarith
    have h4 : 0 ≤ ‖p - z‖ := norm_nonneg _
    nlinarith
  obtain ⟨S', hS'⟩ := Setup.exists_setup (Proofs.noise_scaling hd S j z (LinearIsometryEquiv.refl ℝ (Space d))).1 K
  have key := zoom_isPullMet hd T S hp hzp j hp' S' hS' (isCompact_cbox _ _) hW3 hM
  let e : Space d ≃ₜ Space d := (Homeomorph.smulOfNeZero ((2 : ℝ) ^ (-(j : ℝ))) hr0.ne').trans (Homeomorph.addLeft z)
  refine h S' hp' hR _ (e.isCompact_preimage.2 (isCompact_cbox (0 : Space d) 3)) (fun x hx i => ?_) (fun x hx h => ?_) _ key v hv
  · change |(z + (2 : ℝ) ^ (-(j : ℝ)) • x) i - (0 : Space d) i| ≤ 3
    have h1 := hx i; have h2 := hz i
    rw [PiLp.zero_apply, sub_zero] at h1 h2 ⊢
    rw [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_of_pos hr0]
    have : (2 : ℝ) ^ (-(j : ℝ)) * |x i| ≤ 1 / 8 * 8 := mul_le_mul hr8 h1 (abs_nonneg _) (by norm_num)
    linarith
  · refine hW3 hx ?_
    change x = _ at h
    change z + (2 : ℝ) ^ (-(j : ℝ)) • x = p
    rw [h, smul_smul, mul_inv_cancel₀ hr0.ne', one_smul, add_sub_cancel]

end AllChargeCovariance.Coa
