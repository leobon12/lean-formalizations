import AlmostSureLFPP.SkelChSeamD
import AlmostSureLFPP.NogMed
import AlmostSureLFPP.RtlMain
import AlmostSureLFPP.ChgMain

/-!
# No gain from medians (B9) and the ratio limits (D5, D5h), from D1 and D2

`isCh_of_lib`, `lib_of_isCh`: the two words for the charge, `Skel.IsCh` and `Exp.IsLibCharge`, agree for `ψ > 0`.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Filter Topology Set PositiveQMetric NonposCharge AllChargeCovariance SupercriticalLQGUniqueness
open HigherDimLQGMetric (normLGFLaw IsNormalizedLGF sphereAvg)
open LQGMetric (heatMollify)
open HigherDimLFPP.DGZ (cbox obox)
open HigherDimLQGMetric.DGZ (lsph)
open scoped ENNReal

namespace AlmostSureLFPP.SkelCh
open Skel Nog Rtl
variable {d : ℕ}

/-- **B9 from D1 and D2** -/
theorem b9_of (h1 : StD1c d) (h2 : StD2 d) : StB9 d := by
  intro hd ψ q D hc hD s hs hs' hN Ω _ P _ h hh φ hφ hmed k hk δ hδ t ht
  have hX := med_cross P hd hD hh hN
  have hmeas := measurable_cross P hD hh
  have hT : ∀ n ω, IsLocallyRegular (pathMet ψ (φ n ω)) := fun n ω => NonposCharge.Proofs.pathMet_isLocallyRegular ψ _
  have hcr : ∀ n ω, crossT (lfppDist ψ (φ n ω)) s (2 * s) = crossT (pathMet ψ (φ n ω)) s (2 * s) := fun n ω => congrArg (fun F => crossT F s (2 * s)) (funext fun p => (pathMet_apply ψ (φ n ω) p.1 p.2).symm)
  simp only [hcr] at hmed
  obtain ⟨m, hm1, hm2, hkm⟩ := exists_factor hk
  have hm1' : (1 : ℝ≥0∞) < ENNReal.ofReal m := ENNReal.one_lt_ofReal.2 hm1
  obtain ⟨ρ, hρ, hρ0⟩ := exists_radii (show 0 < s / 4 by linarith)
  constructor
  · intro hbad
    have hbad := hbad (3 * s) 2
    -- `P(X < m) > 1/2`
    have hlt : 2⁻¹ < P {ω | crossT (D (h ω)) s (2 * s) < ENNReal.ofReal m} := by
      by_contra hcon
      push Not at hcon
      have h3 := half_le_of_lt (hmeas s (2 * s)) hcon
      have h4 := uniqMed_cross P h2 hd hc hD hh hs hs' (ENNReal.ofReal m) ⟨half_le_of_med_lt (hX.trans_lt hm1'), by rw [ENNReal.one_sub_inv_two]; exact h3⟩
      rw [hX] at h4
      exact hm1'.ne' h4
    obtain ⟨j, hj⟩ := exists_gt (A := fun j => {ω | crossT (D (h ω)) (s - ρ j) (2 * s + ρ j) ≤ ENNReal.ofReal m} ∩ {ω | IsLocallyRegular (D (h ω)).toExtMetric}) hlt <| by
      filter_upwards [h1 hd ψ q D hc hD P h hh s (2 * s) hs (by linarith), ae_regular P hD hh] with ω hω hr hlt
      filter_upwards [(hω.comp hρ0).eventually (gt_mem_nhds hlt)] with j hj
      exact ⟨le_of_lt hj, hr⟩
    refine absurd hj (not_lt.2 (le_of_bad (B := fun n => {ω | crossT (pathMet ψ (φ (t n) ω)) s (2 * s) ≤ ENNReal.ofReal k * ENNReal.ofReal m}) hbad ?_ fun n => (lt_half_of_lt_med (hkm.trans_eq (hmed _).symm)).le))
    filter_upwards [hδ.eventually (gt_mem_nhds (hρ j).1)] with n hn
    refine measure_mono fun ω hω => ?_
    by_cases hg : GeoPart (D (h ω)).toExtMetric (pathMet ψ (φ (t n) ω)) (3 * s) 2 k (δ n)
    · left
      have h5 := gain hω.2 (hT _ ω) hg (a := s - ρ j) (b := 2 * s + ρ j) (by linarith [(hρ j).2]) (by linarith [(hρ j).2]) (hω.1.trans (ENNReal.ofReal_le_ofReal hm2)) hn (hρ j).1 (by linarith)
      rw [sub_add_cancel, add_sub_cancel_right] at h5
      exact h5.trans (mul_le_mul_right hω.1 _)
    · exact Or.inr hg
  · intro hbad
    have hbad := hbad (3 * s) 2
    -- `P(X > k m) > 1/2`
    have hlt : 2⁻¹ < P {ω | ENNReal.ofReal k * ENNReal.ofReal m < crossT (D (h ω)) s (2 * s)} := half_lt_of_lt (hmeas s (2 * s)) (lt_half_of_lt_med (hkm.trans_eq hX.symm))
    obtain ⟨j, hj⟩ := exists_gt (A := fun j => {ω | ENNReal.ofReal k * ENNReal.ofReal m < crossT (D (h ω)) (s + ρ j) (2 * s - ρ j)}) hlt <| by
      filter_upwards [ae_regular P hD hh] with ω hr hlt
      exact ((tendsto_crossT_inner (by omega) hr.isLength hr.continuous_val hs (show s < 2 * s by linarith)).comp hρ0).eventually (lt_mem_nhds hlt)
    have hm3 : MeasurableSet {ω | ENNReal.ofReal k * ENNReal.ofReal m < crossT (D (h ω)) (s + ρ j) (2 * s - ρ j)} := hmeas _ _ measurableSet_Ioi
    have hle : 2⁻¹ ≤ P {ω | ENNReal.ofReal k * ENNReal.ofReal m < crossT (D (h ω)) (s + ρ j) (2 * s - ρ j)}ᶜ := by
      have h0 : Tendsto (fun n => P {ω | ENNReal.ofReal k * ENNReal.ofReal m < crossT (D (h ω)) (s + ρ j) (2 * s - ρ j)}ᶜ + P {ω | ¬ GeoPart (pathMet ψ (φ (t n) ω)) (D (h ω)).toExtMetric (3 * s) 2 k (δ n)}) atTop
          (𝓝 (P {ω | ENNReal.ofReal k * ENNReal.ofReal m < crossT (D (h ω)) (s + ρ j) (2 * s - ρ j)}ᶜ)) := by simpa using tendsto_const_nhds.add hbad
      refine ge_of_tendsto h0 ?_
      filter_upwards [hδ.eventually (gt_mem_nhds (hρ j).1)] with n hn
      refine (half_le_of_med_lt ((hmed (t n)).trans_lt hm1')).trans ((measure_mono_ae ?_).trans (measure_union_le _ _))
      filter_upwards [ae_regular P hD hh] with ω hr hω
      by_cases hg : GeoPart (pathMet ψ (φ (t n) ω)) (D (h ω)).toExtMetric (3 * s) 2 k (δ n)
      · left
        have hω' : crossT (pathMet ψ (φ (t n) ω)) s (2 * s) ≤ ENNReal.ofReal m := hω
        have h5 := gain (hT _ ω) hr hg hs (by linarith) (hω'.trans (ENNReal.ofReal_le_ofReal hm2)) hn (hρ j).1 (by linarith [(hρ j).2])
        exact not_lt.2 (h5.trans (mul_le_mul_right hω' _))
      · exact Or.inr hg
    have h6 := prob_add_prob_compl (μ := P) hm3
    have h7 := ENNReal.add_lt_add_of_lt_of_le (by simp) hj hle
    rw [h6, ENNReal.inv_two_add_inv_two] at h7
    exact lt_irrefl _ h7

/-- the core of D5 -/
theorem ratio_core (nd1 : StD1c d) (nd2 : StD2 d) (hd : 2 ≤ d) {ψ q : ℝ} (hq : IsCh d ψ q) {D : Distribution d → LSCMetric (Space d)} (hD : IsLQGMetric ψ q D) {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {h h' : Ω → Distribution d} (hh : IsNormalizedLGF h P) (hh' : IsNormalizedLGF h' P) {φ φ' : Scale → Ω → C(Space d, ℝ)} (hφ : ∀ ε, AEMeasurable (φ ε) P) (hφ' : ∀ ε, AEMeasurable (φ' ε) P)
    {m : Scale → ℝ} (hm : ∀ ε, 0 < m ε) (H : ConvP P ψ m φ fun ω => D (h ω)) (l : Scale) {c : Ω → ℝ}
    (hcut : ∀ᶠ ε : Scale in Assembly.smallScales, ∀ᵐ ω ∂P, ∀ x, φ ⟨l.1 * ε.1, mul_pos l.2 ε.2⟩ ω ((0 : Space d) + l.1 • x) = φ' ε ω x + c ω)
    (hcov : ∀ᵐ ω ∂P, ∀ x y, D (h ω) ((0 : Space d) + l.1 • x, (0 : Space d) + l.1 • y) = ENNReal.ofReal (l.1 ^ (ψ * q) * Real.exp (ψ * c ω)) * D (h' ω) (x, y))
    (hlaw : ∀ a : ℝ, ∀ᶠ ε : Scale in Assembly.smallScales, lowerMed P (fun ω => crossT (lfppDist ψ (φ ε ω)) a (2 * a)) = lowerMed P fun ω => crossT (lfppDist ψ (φ' ε ω)) a (2 * a)) :
    Tendsto (fun ε : Scale => m ⟨l.1 * ε.1, mul_pos l.2 ε.2⟩ / m ε) Assembly.smallScales (𝓝 (l.1 ^ (1 - ψ * q))) := by
  have hl : 0 < l.1 := l.2
  obtain ⟨a, ha, ha'⟩ : ∃ a : ℝ, 0 < a ∧ a < 1 / (100 * √d) := exists_between (by have : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
                                                                                  positivity)
  obtain ⟨M, hM, HM⟩ := shell_limit nd2 hd hq hD ha ha'
  have hN : IsNormalizer q (shell (d := d) a) := .shell ha ha'
  -- the two families of medians
  have key : ∀ (f : Scale → Ω → C(Space d, ℝ)) (g : Ω → Distribution d) (u : Scale → ℝ), (∀ ε, AEMeasurable (f ε) P) → IsNormalizedLGF g P → (∀ ε, 0 < u ε) →
      SeqConv P (fun ε ω => ENNReal.ofReal (u ε)⁻¹ * crossT (lfppDist ψ (f ε ω)) a (2 * a)) (fun ω => crossT (D (g ω)) a (2 * a)) →
      Tendsto (fun ε => medianNormalizer P ψ (shell a) (fun ω => f ε ω) / u ε) Assembly.smallScales (𝓝 M) := fun f g u hf hg hu hc =>
    unit_tendsto (X := fun ε ω => crossT (lfppDist ψ (f ε ω)) a (2 * a)) (fun ε => (Nzr.measurable_normalizer hN ψ).comp_aemeasurable (hf ε)) hu hc (fun ε => ST.ofReal_medianNormalizer (by omega) hN ψ (f ε))
      (fun ε => ST.medianNormalizer_pos (by omega) hN ψ (hf ε)) hM (HM P g hg).1 (HM P g hg).2
  have h1 := key φ h m hφ hh hm (crossConv_ch nd1 hd hq hD P h hh hm H ha (by linarith))
  set k : ℝ := l.1 ^ (ψ * q - 1) with hk
  have hk0 : 0 < k := Real.rpow_pos_of_pos hl _
  have h2 := key φ' h' (fun ε => m ⟨l.1 * ε.1, mul_pos l.2 ε.2⟩ * k) hφ' hh' (fun ε => mul_pos (hm _) hk0) fun ε hε => by
    have h3 := (tendsto_mul_scale l).comp hε
    obtain ⟨s, hs, H'⟩ := crossConv_ch nd1 hd hq hD P h hh hm H (a := l.1 * a) (b := l.1 * (2 * a)) (by positivity) (mul_lt_mul_of_pos_left (by linarith) hl) _ h3
    obtain ⟨N, hN'⟩ := eventually_atTop.1 (hε.eventually hcut)
    refine ⟨s, hs, ?_⟩
    have h4 : ∀ᵐ ω ∂P, ∀ n, N ≤ n → ∀ x, φ ⟨l.1 * (ε n).1, mul_pos l.2 (ε n).2⟩ ω ((0 : Space d) + l.1 • x) = φ' (ε n) ω x + c ω := by
      refine ae_all_iff.2 fun n => ?_
      by_cases hn : N ≤ n
      · exact (hN' n hn).mono fun ω h5 _ => h5
      · exact ae_of_all _ fun ω h5 => absurd h5 hn
    filter_upwards [H', h4, hcov] with ω h5 h6 h7
    have hw : 0 < l.1 ^ (ψ * q) * Real.exp (ψ * c ω) := by positivity
    have h0 : ENNReal.ofReal (l.1 ^ (ψ * q) * Real.exp (ψ * c ω)) ≠ 0 := (ENNReal.ofReal_pos.2 hw).ne'
    rw [crossT_zoom l hw h7] at h5
    have h8 := ENNReal.Tendsto.const_mul (a := (ENNReal.ofReal (l.1 ^ (ψ * q) * Real.exp (ψ * c ω)))⁻¹) h5 (Or.inr (ENNReal.inv_ne_top.2 h0))
    rw [ENNReal.inv_mul_cancel_left h0 ENNReal.ofReal_ne_top] at h8
    refine h8.congr' ?_
    filter_upwards [eventually_ge_atTop N] with n hn
    have h9 : 0 < l.1 * Real.exp (ψ * c ω) := by positivity
    change _ * (_ * crossT (lfppDist ψ (φ ⟨l.1 * (ε (s n)).1, mul_pos l.2 (ε (s n)).2⟩ ω)) (l.1 * a) (l.1 * (2 * a))) = _
    rw [crossT_zoom l h9 (lfppDist_zoom ψ l (h6 (s n) (hn.trans (hs.id_le n)))), ← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_inv_of_pos hw, ← ENNReal.ofReal_mul (inv_pos.2 hw).le, ← ENNReal.ofReal_mul (mul_pos (inv_pos.2 hw) (inv_pos.2 (hm _))).le]
    congr 2
    have h10 := (hm ⟨l.1 * (ε (s n)).1, mul_pos l.2 (ε (s n)).2⟩).ne'
    have h11 := (Real.exp_pos (ψ * c ω)).ne'
    have h12 : l.1 ^ (ψ * q) = k * l.1 := by rw [hk, ← Real.rpow_add_one hl.ne']; congr 1; ring
    change (_ * (m ⟨l.1 * (ε (s n)).1, mul_pos l.2 (ε (s n)).2⟩)⁻¹) * _ = _
    rw [h12]
    field_simp
  have h3 := h1.div h2 hM.ne'
  rw [div_self hM.ne'] at h3
  have h4 := h3.mul_const k⁻¹
  have e : 1 * k⁻¹ = l.1 ^ (1 - ψ * q) := by rw [one_mul, hk, ← Real.rpow_neg hl.le]; congr 1; ring
  rw [e] at h4
  refine h4.congr' ?_
  filter_upwards [hlaw a] with ε h5
  have h6 : medianNormalizer P ψ (shell a) (fun ω => φ ε ω) = medianNormalizer P ψ (shell a) fun ω => φ' ε ω := congrArg ENNReal.toReal h5
  have h7 := (ST.medianNormalizer_pos (by omega) hN ψ (hφ' ε)).ne'
  have h8 := (hm ε).ne'
  have h9 := (hm ⟨l.1 * ε.1, mul_pos l.2 ε.2⟩).ne'
  simp only [Pi.div_apply, h6]
  field_simp

/-- **D5 from D1 and D2** -/
theorem d5_of (d : ℕ) [NeZero d] (nd1 : Skel.StD1c d) (nd2 : Skel.StD2 d) : Skel.StD5 d := by
  intro hd ψ q D hq hD Ω _ P _ W o ρ₀ ho m hm H l
  obtain ⟨W', c, hk, -, h1, h2⟩ := Slf.main d hd ψ q D hD P W 0 l
  refine ratio_core nd1 nd2 hd hq hD P W.isNormalizedLGF W'.isNormalizedLGF (aemeasurable_cut W o) (aemeasurable_cut W' o) hm H l (c := c) ?_ h2 fun a => ?_
  · filter_upwards [eventually_le_one l] with ε hε
    exact h1 o ρ₀ ho ε (.inr hε)
  · filter_upwards [eventually_le_one l] with ε hε
    obtain ⟨-, h3⟩ := Slf.main_law d hd P P W W' hk.symm o ρ₀ ho ε (.inr hε.1)
    have h4 : P.map (W.cut o ε) = P.map (W'.cut o ε) := by
      have h5 := congrArg (Measure.map Prod.snd) h3
      rwa [AEMeasurable.map_map_of_aemeasurable measurable_snd.aemeasurable (W.isNormalizedLGF.1.measurable.aemeasurable.prodMk (aemeasurable_cut W o ε)),
        AEMeasurable.map_map_of_aemeasurable measurable_snd.aemeasurable (W'.isNormalizedLGF.1.measurable.aemeasurable.prodMk (aemeasurable_cut W' o ε))] at h5
    have hF : Measurable fun f : C(Space d, ℝ) => crossT (lfppDist ψ f) a (2 * a) := ST.measurable_setDist_lfppDist ψ _ _
    unfold lowerMed
    congr 1; ext t
    refine iff_of_eq (congrArg (fun x : ℝ≥0∞ => 2⁻¹ ≤ x) ?_)
    have h6 := congrArg (fun μ : Measure C(Space d, ℝ) => μ ((fun f => crossT (lfppDist ψ f) a (2 * a)) ⁻¹' Iic t)) h4
    rwa [Measure.map_apply_of_aemeasurable (aemeasurable_cut W o ε) (hF measurableSet_Iic), Measure.map_apply_of_aemeasurable (aemeasurable_cut W' o ε) (hF measurableSet_Iic)] at h6

/-- **D5 for the heat kernel** -/
theorem d5h_of (nd1 : Skel.StD1c 2) (nd2 : Skel.StD2 2) : Skel.StD5h := by
  intro ψ q D hq hD Ω _ P _ h hh X hX m hm H l
  have hh' := isNormalizedLGF_resc hh l
  have hl : 0 < l.1 := l.2
  let S : C(Space 2, Space 2) := ⟨fun x => (0 : Space 2) + l.1 • x, by fun_prop⟩
  let X' : Scale → Ω → C(Space 2, ℝ) := fun ε ω => (X ⟨l.1 * ε.1, mul_pos l.2 ε.2⟩ ω).comp S - ContinuousMap.const _ (sphereAvg (h ω) l.1 0)
  have hc : Measurable fun ω => sphereAvg (h ω) l.1 0 := (HigherDimLQGMetric.measurable_sphereAvg_left l.1 0).comp hh.1.measurable
  have hX' : ∀ ε, AEMeasurable (X' ε) P := fun ε => Nzr.aemeasurable_continuousMap fun x =>
    ((ContinuousMap.measurable_iff_eval.1 measurable_id (S x)).comp_aemeasurable (Nzr.heat_aemeasurable hh hX _)).sub hc.aemeasurable
  refine ratio_core nd1 nd2 le_rfl hq hD P hh hh' (Nzr.heat_aemeasurable hh hX) hX' hm H l (c := fun ω => sphereAvg (h ω) l.1 0) (Eventually.of_forall fun ε => ae_of_all _ fun ω x => ?_) ?_ fun a => Eventually.of_forall fun ε => ?_
  · exact (sub_add_cancel _ _).symm
  · refine Slf.ae_covariance P hD hh hh' 0 hl (ae_of_all _ fun ω => ?_)
    rw [Exq.resc, HigherDimLQGMetric.addConst_addConst, neg_add_cancel, HigherDimLQGMetric.addConst_zero]
  · have e1 : (fun ω => crossT (lfppDist ψ (X ε ω)) a (2 * a)) =ᵐ[P] fun ω => hcost ψ a ε (h ω) := by
      filter_upwards [heat_eq hh hX ε] with ω hω
      exact congrArg (fun f => crossT (lfppDist ψ f) a (2 * a)) (funext hω)
    have hr : ∀ᵐ ω ∂P, ∀ w : ℂ, heatMollify (l.1 * ε.1) (Exq.toC (h ω)) (Exq.iso.symm 0 + l.1 * w) = heatMollify (l.1 * ε.1 / l.1) (Exq.toC (Exq.resc l.1 0 (h ω))) w + sphereAvg (h ω) l.1 0 := by
      have h1 := Exq.heat_resc (mul_pos hl ε.2) hl 0
      rw [← Exq.map_normLGF hh] at h1
      exact ae_of_ae_map hh.1.measurable.aemeasurable h1
    have e2 : (fun ω => crossT (lfppDist ψ (X' ε ω)) a (2 * a)) =ᵐ[P] fun ω => hcost ψ a ε (Exq.resc l.1 0 (h ω)) := by
      filter_upwards [heat_eq hh hX ⟨l.1 * ε.1, mul_pos l.2 ε.2⟩, hr] with ω h1 h2
      refine congrArg (fun f => crossT (lfppDist ψ f) a (2 * a)) (funext fun x => ?_)
      change X _ ω ((0 : Space 2) + l.1 • x) - sphereAvg (h ω) l.1 0 = _
      have h3 := h2 (planeIso.symm x)
      rw [mul_div_cancel_left₀ _ hl.ne'] at h3
      rw [h1, sub_eq_iff_eq_add, ← h3, map_add, map_smul, Complex.real_smul]
      rfl
    rw [lowerMed_congr e1, lowerMed_congr e2, lowerMed_comp' le_rfl hh (aemeasurable_hcost ψ a ε), lowerMed_comp' le_rfl hh' (aemeasurable_hcost ψ a ε)]

theorem lib_of_isCh {ψ q : ℝ} (hψ : 0 < ψ) (h : IsCh d ψ q) : Exp.IsLibCharge d ψ q := by
  rcases h with ⟨h3, h⟩ | ⟨h2, h', h⟩
  · obtain ⟨K⟩ := Nzr.nonempty_noiseKernel (d := d) (by omega)
    exact ⟨hψ, .inl ⟨h3, K, (h K).symm⟩⟩
  · exact ⟨hψ, .inr ⟨h2, h⟩⟩

theorem isCh_of_lib {ψ q : ℝ} (h : Exp.IsLibCharge d ψ q) : IsCh d ψ q := by
  obtain ⟨hψ, ⟨h3, K, rfl⟩ | ⟨rfl, h⟩⟩ := h
  · obtain ⟨ϱ⟩ := ST.nonempty_mollifier (d := d) (by omega)
    exact .inl ⟨h3, fun K' => (Chg.lfppCharge_of ⟨hψ, .inl ⟨h3, K', rfl⟩⟩ ϱ one_pos).symm.trans (Chg.lfppCharge_of ⟨hψ, .inl ⟨h3, K, rfl⟩⟩ ϱ one_pos)⟩
  · exact .inr ⟨rfl, hψ, h⟩

end AlmostSureLFPP.SkelCh
