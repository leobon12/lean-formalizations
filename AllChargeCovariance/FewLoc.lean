import AllChargeCovariance.CoaLoc
import AllChargeCovariance.CerStruct
import AllChargeCovariance.FewDefs

/-!
# The two metrics at a label are functions of the noise near the label

`exists_local`: the metric `M` in the window, seen from the label `(z, j)`, with the field `f_{j+b₁}` removed by the Weyl law. The proof is the one of `Coa.exists_local` (file `CoaLoc`) with the bound `64 d ≤ ‖p‖`
for the pole. `exists_local_bar`: the same for `D̄`, from `Cer.axioms_structure`. `weyl_congr`: internal distances in `𝐀` determine those of the Weyl changes.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology TopologicalSpace
open PositiveQMetric HigherDimLQGMetric NonposCharge NonposCharge.Proofs LQGMetric.MetricGeometry
open HigherDimLFPP.DGZ (cbox obox latPt)
open scoped NNReal ENNReal Distributions

namespace AllChargeCovariance.Few

attribute [local instance] cylinder

variable {d : ℕ}

theorem isCompact_win : IsCompact (Ske.win d) := HigherDimLFPP.Osc.isCompact_box _ _

theorem win_sub_away (hd : 0 < d) {p : Space d} (hp : 64 * (d : ℝ) ≤ ‖p‖) : Ske.win d ⊆ Cha.away p :=
  fun _ hx => Cha.cbox_subset_away hd hp fun i => (hx i).trans (by norm_num)

theorem zU_sub {z : Space d} (hz : z ∈ cbox (0 : Space d) 3) {j : ℕ} (hj : 8 ≤ j) : Sys.zU z j ⊆ cbox (0 : Space d) 4 := by
  rintro _ ⟨x, hx, rfl⟩ i
  have hr8 : (2 : ℝ) ^ (-(j : ℝ)) ≤ 1 / 256 := by
    calc (2 : ℝ) ^ (-(j : ℝ)) ≤ (2 : ℝ) ^ (-(8 : ℝ)) := Real.rpow_le_rpow_of_exponent_le one_le_two (neg_le_neg (by exact_mod_cast hj))
      _ = 1 / 256 := by norm_num [Real.rpow_neg]
  have h1 := hz i; have h2 := (hx.1 i).le
  rw [PiLp.zero_apply, sub_zero] at h1 h2 ⊢
  rw [affE_coord]
  change |z i + (2 : ℝ) ^ (-(j : ℝ)) * x i| ≤ 4
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_of_pos (Real.rpow_pos_of_pos two_pos _)]
  have := mul_le_mul hr8 h2 (abs_nonneg _) (by norm_num)
  linarith

/-- The internal distances in `𝐀` determine the internal distances of the Weyl changes. -/
theorem weyl_congr {D D' : ExtMetric (Space d)} (hD : IsLocallyRegular D) (hD' : IsLocallyRegular D')
    (h : ∀ x ∈ (annA : Set (Space d)), ∀ y ∈ (annA : Set (Space d)), NonposCharge.intDist D annA x y = NonposCharge.intDist D' annA x y) (ξ : ℝ) (g : C(Space d, ℝ))
    (F : Polycube d) (hF : (F : Set (Space d)) ⊆ annA) : (weylMet D (Den.wg ξ g)).fam F = (weylMet D' (Den.wg ξ g)).fam F := by
  have hi : D.internalMetric (annA : Set (Space d)) = D'.internalMetric annA := ExtMetric.ext fun ⟨x, y⟩ => h x x.2 y y.2
  have key : ∀ (E : ExtMetric (Space d)), IsLocallyRegular E → ∀ x : F.1 × F.1, (weylMet E (Den.wg ξ g)).internal F.1 x =
      (E.internalMetric annA).weightedDistOn (Den.wg ξ g ∘ Subtype.val) (Subtype.val ⁻¹' (F : Set (Space d))) (⟨x.1, hF x.1.2⟩, ⟨x.2, hF x.2.2⟩) := fun E hE x => by
    have hw := (Den.wg_cont ξ g).comp hE.continuous_val
    rw [Den.weighted_internal _ hw (Den.wg_pos ξ g) hF, weylMet_eq hw (Den.wg_pos ξ g)]
    exact E.internal_weighted _ hw (Den.wg_pos ξ g) F x.1 x.2
  have he : (weylMet D (Den.wg ξ g)).internal F.1 = (weylMet D' (Den.wg ξ g)).internal F.1 := funext fun x => by rw [key D hD, key D' hD', hi]
  change epiOn F.1 _ = epiOn F.1 _
  rw [he]

variable [NeZero d] {K : NoiseKernel d} {ξ : ℝ} {X : Distribution d → LSCMetric (Space d)}

theorem isAdmissible_Hfine (hd : 3 ≤ d) {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} (S : Setup K P) : IsAdmissible (E := Space d) S.Hfine P :=
  (ST.isAdmissible_iff_LGF _ P).2 (isLGFPlusCont_Hfine hd S)

omit [NeZero d] in
/-- `M = ∞` off the window. -/
theorem ae_off (hd : 3 ≤ d) {ψ q : ℝ} (T : Pul.PullTheory ψ q X) {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {η : Ω → Distribution d} (hη : IsAdmissible (E := Space d) η P)
    {p : Space d} (hp : p ≠ 0) (hp' : 64 * (d : ℝ) ≤ ‖p‖) {M : Ω → ExtMetric (Space d)} (hM : Ske.IsChartMet X q hp P η M) :
    ∀ᵐ ω ∂P, ∀ x y : Space d, x ≠ y → ¬(x ∈ Ske.win d ∧ y ∈ Ske.win d) → M ω (x, y) = ∞ := by
  obtain ⟨N, hN, hNU, Q, f, -, hdes, -, -, hrep⟩ := T.exists_rep (Cha.chart hp) (Cha.isPreconnected_away (by omega) p) isCompact_win (win_sub_away (by omega) hp') P η hη
  refine hdes.2 (fun ω => ∀ x y : Space d, x ≠ y → ¬(x ∈ Ske.win d ∧ y ∈ Ske.win d) → M ω (x, y) = ∞) ?_
  filter_upwards [hM N hN hNU Q Prod.fst _ hrep] with ω h x y hne hxy
  rw [h]; exact Pul.pull_of_ne _ hne hxy

theorem exists_local (hd : 3 ≤ d) (T : Pul.PullTheory ξ (charge K ξ) X) {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} (S : Setup K P) {p : Space d} (hp : p ≠ 0) (hpR : 64 * (d : ℝ) ≤ ‖p‖)
    {M : Ω → ExtMetric (Space d)} (hM : Ske.IsChartMet X (charge K ξ) hp P S.Hfine M) {b₀ b₁ : ℕ} (hb₀ : IsBaseShift K b₀) (hb : b₀ ≤ b₁) {z : Space d} (hz : z ∈ cbox (0 : Space d) 3) {j : ℕ} (hj : 8 ≤ j) :
    ∃ Dh : Ω → ExtMetric (Space d), (∀ ω, IsLocallyRegular (Dh ω)) ∧ Measurable[noiseBlockSigma P S.W (labelRegion b₀ z j)] (fun ω => Sys.famU (Dh ω)) ∧
      ∀ᵐ ω ∂P, IsLocallyRegular (M ω) ∧ ∀ x ∈ (annA : Set (Space d)), ∀ y ∈ (annA : Set (Space d)),
        NonposCharge.intDist (zoomMet ξ (Cer.kapX K ξ j) (fun u => S.H 0 ((j + b₁ : ℕ) : ℝ) u ω) z j (M ω)) annA x y = NonposCharge.intDist (Dh ω) annA x y := by
  have := S.isProbabilityMeasure
  have hU := Cha.isPreconnected_away (by omega : 2 ≤ d) p
  have hWU : Ske.win d ⊆ Cha.away p := win_sub_away (by omega) hpR
  have hWc : IsCompact (Ske.win d) := isCompact_win
  have hηL := isLGFPlusCont_Hfine hd S
  set s : ℝ≥0 := ((j + b₁ : ℕ) : ℝ≥0) with hs
  have hsv : (s : ℝ) = ((j + b₁ : ℕ) : ℝ) := NNReal.coe_natCast _
  let f : Ω → C(Space d, ℝ) := fun ω => -S.sharp s ω
  have hfm : Measurable f := ContinuousMap.measurable_iff_eval.2 fun x => ((ContinuousMap.measurable_iff_eval.1 (S.measurable_sharp _)) x).neg
  have h1 := T.weyl (Cha.chart hp) hU hWc hWU P _ ((ST.isAdmissible_iff_LGF _ _).2 hηL) f hfm M hM
  have h1A : IsAdmissible (E := Space d) (fun ω => addFun (S.Hfine ω) (f ω)) P := (ST.isAdmissible_iff_LGF _ _).2 (hηL.addFun hfm)
  let O : Opens (Space d) := ⟨Sys.zU z j, Sys.isOpen_zU z j⟩
  have hO : O ≤ Cha.away p := fun x hx => Cha.cbox_subset_away (by omega) hpR (zU_sub hz hj hx)
  have hOc : IsPreconnected (O : Set (Space d)) := Coa.isPreconnected_zU hd z j
  set F : Set (Space d) := affE (twoPow (-(j : ℝ))) z '' annA with hF
  have hFc : IsCompact F := Cor.isCompact_annA.image (continuous_affE _ z)
  have hF'c : IsCompact (F ∩ Ske.win d) := hFc.inter_right hWc.isClosed
  have hFO : F ∩ Ske.win d ⊆ O := fun x hx => image_mono Sys.annA_sub_annU hx.1
  have h2 := T.mono (Cha.chart hp) hU hWc hWU O hO hF'c inter_subset_right hFO P _ h1A _ h1
  obtain ⟨Φ, hΦm, hΦr, hΦ⟩ := T.functional (Glu.res (Cha.chart hp) O hO) hOc hF'c hFO (ι := Unit) (fun _ => P) (fun _ ω => addFun (S.Hfine ω) (f ω)) fun _ => h1A
  have h3 := T.unique (Glu.res (Cha.chart hp) O hO) hOc hF'c hFO P _ h1A _ _ h2 (hΦ ())
  refine ⟨fun ω => affMet (twoPow (j : ℝ) * (Cer.kapX K ξ j)⁻¹) (twoPow (-(j : ℝ))) z (Φ (restr O (addFun (S.Hfine ω) (f ω)))), fun ω => affMet_isLocallyRegular (hΦr _) _ _ _, ?_, ?_⟩
  · obtain ⟨R, hR, hRb⟩ := hb₀
    have m1 := (Proofs.band_field_local hd S hR).2 O s
    have m2 : Measurable[noiseBlockSigma P S.W (labelRegion b₀ z j)] fun ω => restr O (addFun (S.Hfine ω) (f ω)) := by
      have hle := Sys.noise_mono (P := P) (W := S.W) (Sys.noiseBox_zU_sub (zero_le_one.trans hR.1) hRb hb z j)
      rw [← hsv] at hle
      have e : (fun ω => restr O (addFun (S.Hfine ω) (f ω))) = fun ω => restrictTo O (fineBelow (S.Hfine ω) (S.sharp s ω)) := funext fun ω => by
        rw [fineBelow_eq_addFun]; rfl
      rw [e]
      exact m1.mono hle le_rfl
    have m3 := (Sys.measurable_affFam (U := Sys.zU z j) (twoPow (-(j : ℝ))) z).comp ((measurable_const (a := twoPow (j : ℝ) * (Cer.kapX K ξ j)⁻¹)).prodMk (((Sys.measurable_famO (Sys.zU z j)).comp hΦm).comp m2))
    have e : (fun ω => Sys.famU (affMet (twoPow (j : ℝ) * (Cer.kapX K ξ j)⁻¹) (twoPow (-(j : ℝ))) z (Φ (restr O (addFun (S.Hfine ω) (f ω)))))) =
        fun ω => Sys.affFam (twoPow (-(j : ℝ))) z (twoPow (j : ℝ) * (Cer.kapX K ξ j)⁻¹, Sys.famO (Sys.zU z j) (Φ (restr O (addFun (S.Hfine ω) (f ω))))) :=
      funext fun ω => Sys.famU_affMet (Sys.isOpen_zU z j) (hΦr _) _ _ z Subset.rfl
    rw [e]
    exact m3
  · filter_upwards [h3, ae_off hd T ((ST.isAdmissible_iff_LGF _ _).2 hηL) hp hpR hM, T.regular (Cha.chart hp) hU hWc hWU P _ ((ST.isAdmissible_iff_LGF _ _).2 hηL) M hM] with ω e1 e2 e3
    refine ⟨e3, fun x hx y hy => ?_⟩
    have hwc : Continuous fun x => Real.exp (ξ * f ω x) := by fun_prop
    have h4 : ∀ u v, u ≠ v → ¬(u ∈ Ske.win d ∧ v ∈ Ske.win d) → (weylMet (M ω) fun x => Real.exp (ξ * f ω x)) (u, v) = ∞ := fun u v hne h => by
      rw [e3.weylMet_apply hwc fun x => Real.exp_pos _]
      exact weyl_eq_top (e2 u v hne h)
    have h5 := Coa.intDist_window (F := F) h4 (mem_image_of_mem _ hx) (mem_image_of_mem _ hy)
    have h6 : (fun u => Real.exp (-ξ * S.H 0 ((j + b₁ : ℕ) : ℝ) u ω)) = fun u => Real.exp (ξ * f ω u) := by
      funext u; congr 1
      change _ = ξ * -(S.H 0 (s : ℝ) u ω)
      rw [hsv]; ring
    rw [zoomMet, h6, affMet_intDist, affMet_intDist]
    refine congrArg _ (h5.trans ?_)
    exact congrArg (fun D : ExtMetric (Space d) => AllChargeCovariance.intDist D F _ _) e1

theorem exists_local_bar (hd : 3 ≤ d) (hξ : 0 < ξ) (hX : IsStrongExpMetric ξ (charge K ξ) X) {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} (S : Setup K P)
    {b₀ b₁ : ℕ} (hb₀ : IsBaseShift K b₀) (hb : b₀ ≤ b₁) (z : Space d) (j : ℕ) :
    ∃ G : Ω → Sys.FamU d, Measurable[noiseBlockSigma P S.W (labelRegion b₀ z j)] G ∧
      ∀ᵐ ω ∂P, IsLocallyRegular (S.barMet X ω) ∧ Sys.famU (zoomMet ξ (Cer.kapX K ξ j) (fun u => S.H 0 ((j + b₁ : ℕ) : ℝ) u ω) z j (S.barMet X ω)) = G ω := by
  have := S.isProbabilityMeasure
  obtain ⟨R, hR, hRb⟩ := hb₀
  have hle := Sys.noise_mono (P := P) (W := S.W) (Sys.noiseBox_zU_sub (zero_le_one.trans hR.1) hRb hb z j)
  have hbd : Bornology.IsBounded (Sys.zU z j) :=
    ((HigherDimLFPP.Osc.isCompact_box (0 : Space d) (17 : ℝ)).image (continuous_affE (twoPow (-(j : ℝ))) z)).isBounded.subset (image_mono fun x hx i => (hx.1 i).le.trans (by norm_num))
  have h3 := (Cer.axioms_structure hd K hξ hX S).2.2 R hR (Sys.zU z j) (Sys.isOpen_zU z j) hbd (j + b₁)
  choose G hG hGe using fun F : {F : Polycube d // (F : Set (Space d)) ⊆ Sys.zU z j} => h3 F.1 F.2
  refine ⟨fun ω => Sys.affFam (twoPow (-(j : ℝ))) z (twoPow (j : ℝ) * (Cer.kapX K ξ j)⁻¹, fun F => G F ω), ?_, ?_⟩
  · refine (Sys.measurable_affFam (U := Sys.zU z j) _ z).comp (measurable_const.prodMk ?_)
    exact (@measurable_pi_iff _ _ _ (noiseBlockSigma P S.W (labelRegion b₀ z j)) _ _).2 fun F => (hG F).mono hle le_rfl
  · filter_upwards [axioms_locallyRegular hd hξ hX P _ (isLGFPlusCont_Hfine hd S), ae_all_iff.2 hGe] with ω h1 h2
    have h1 : IsLocallyRegular (S.barMet X ω) := h1
    refine ⟨h1, ?_⟩
    rw [Sys.famU_zoom h1 ξ _ (S.continuous_H (Nat.cast_nonneg _) ω) z j]
    exact congrArg (fun m => Sys.affFam _ z (_, m)) (funext h2)

end AllChargeCovariance.Few
