import AllChargeCovariance.CoaLower
import NonposCharge.Proofs.S10SysG
import NonposCharge.Proofs.S11BindThin
import NonposCharge.Proofs.S16Set

/-!
# The local metric at a label

`intDist_window`: a metric which is `∞` off the window `W` has the same internal distances in `F` as its restriction to `F ∩ W`. `exists_local`: the metric `M`, seen from the label `(z, j)` and with the field `f_{j+b₁}` removed by
the Weyl law, has in `𝐀` the internal distances of a metric `D̂` which is a Borel function of the noise in the label region. Here `functional`, `mono` and `weyl` of `Pul.PullTheory` are used.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology TopologicalSpace
open PositiveQMetric HigherDimLQGMetric NonposCharge NonposCharge.Proofs LQGMetric.MetricGeometry
open HigherDimLFPP.DGZ (cbox obox latPt)
open scoped NNReal ENNReal Distributions

namespace AllChargeCovariance.Coa

attribute [local instance] cylinder

variable {d : ℕ}

theorem intDist_window {M : ExtMetric (Space d)} {F W : Set (Space d)} (hM : ∀ x y, x ≠ y → ¬(x ∈ W ∧ y ∈ W) → M (x, y) = ∞) {x y : Space d} (hx : x ∈ F) (hy : y ∈ F) :
    AllChargeCovariance.intDist M F x y = AllChargeCovariance.intDist (Pul.pull id (F ∩ W) M) F x y := by
  by_cases h : x = y
  · rw [h, Plane.intDist_self _ hy, Plane.intDist_self _ hy]
  by_cases hm : x ∈ W ∧ y ∈ W
  swap
  · refine le_antisymm (le_top.trans_eq ?_) (le_top.trans_eq ?_) <;> refine (top_le_iff.1 ?_).symm
    · exact (Pul.pull_of_ne M h fun h' => hm ⟨h'.1.2, h'.2.2⟩).symm.le.trans (Plane.le_intDist_self _ _ _ _)
    · exact (hM x y h hm).symm.le.trans (Plane.le_intDist_self _ _ _ _)
  have hx' : x ∈ F ∩ W := ⟨hx, hm.1⟩
  have hy' : y ∈ F ∩ W := ⟨hy, hm.2⟩
  apply le_antisymm
  · refine le_trans ?_ (Plane.le_intDist_self _ _ _ _)
    rw [Pul.pull_of_mem (injOn_id _) _ hx' hy', image_id]
    exact Plane.intDist_anti _ inter_subset_left _ _
  · refine (Plane.intDist_anti _ (inter_subset_left (t := W)) _ _).trans ?_
    rw [Pul.intDist_pull (injOn_id _) _ subset_rfl hx' hy', image_id]
    refine Plane.le_intDist _ fun P hP hPF h0 h1 hL => ?_
    change AllChargeCovariance.intDist M (F ∩ W) x y ≤ _
    rw [← h0, ← h1]
    refine Plane.intDist_le_len _ hP fun t ht => ⟨hPF ht, ?_⟩
    by_contra ht'
    refine hL (top_le_iff.1 ?_)
    have h2 : P 0 ≠ P t := fun e => ht' (e ▸ h0 ▸ hm.1)
    have h3 := Plane.intDist_le_len M (S := univ) ⟨ht.1, hP.2.mono (Icc_subset_Icc le_rfl ht.2)⟩ (mapsTo_univ _ _)
    have h4 := (Plane.le_intDist_self M univ (P 0) (P t)).trans h3
    rw [hM _ _ h2 fun h => ht' h.2] at h4
    exact h4.trans (curveLength_mono _ le_rfl ht.2)

theorem isPreconnected_zU (hd : 3 ≤ d) (z : Space d) (j : ℕ) : IsPreconnected (Sys.zU z j) := by
  have h : IsConnected (Sys.annU : Set (Space d)) := Bind.isConnected_obox_sdiff hd (by norm_num) (by norm_num : (1 / 16 - 1 / 512 : ℝ) < 1) fun x hx i => (hx i).trans_lt (by norm_num)
  exact h.isPreconnected.image _ (continuous_affE _ z).continuousOn

theorem zU_sub {z : Space d} (hz : z ∈ cbox (0 : Space d) 3) {j : ℕ} (hj : 8 ≤ j) : Sys.zU z j ⊆ cbox (0 : Space d) 8 := by
  rintro _ ⟨x, hx, rfl⟩ i
  have hr8 : (2 : ℝ) ^ (-(j : ℝ)) ≤ 1 / 256 := by
    calc (2 : ℝ) ^ (-(j : ℝ)) ≤ (2 : ℝ) ^ (-(8 : ℝ)) := Real.rpow_le_rpow_of_exponent_le one_le_two (neg_le_neg (by exact_mod_cast hj))
      _ = 1 / 256 := by norm_num [Real.rpow_neg]
  have h1 := hz i; have h2 := (hx.1 i).le
  rw [PiLp.zero_apply, sub_zero] at h1 h2 ⊢
  rw [affE_coord]
  change |z i + (2 : ℝ) ^ (-(j : ℝ)) * x i| ≤ 8
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_of_pos (two_pow_pos _)]
  have := mul_le_mul hr8 h2 (abs_nonneg _) (by norm_num)
  linarith

variable [NeZero d] {K : NoiseKernel d} {ξ : ℝ} {X : Distribution d → LSCMetric (Space d)}

theorem exists_local (hd : 3 ≤ d) (T : Pul.PullTheory ξ (charge K ξ) X) {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} (S : Setup K P) {p : Space d} (hp : p ≠ 0) (hpR : 4096 * (d : ℝ) ≤ ‖p‖)
    {M : Ω → ExtMetric (Space d)} (hM : Ske.IsChartMet X (charge K ξ) hp P S.Hfine M) {b₀ b₁ : ℕ} (hb₀ : IsBaseShift K b₀) (hb : b₀ ≤ b₁) {z : Space d} (hz : z ∈ cbox (0 : Space d) 3) {j : ℕ} (hj : 8 ≤ j) :
    ∃ Dh : Ω → ExtMetric (Space d), (∀ ω, IsLocallyRegular (Dh ω)) ∧ Measurable[noiseBlockSigma P S.W (labelRegion b₀ z j)] (fun ω => Sys.famU (Dh ω)) ∧
      ∀ᵐ ω ∂P, IsLocallyRegular (M ω) ∧ ∀ x ∈ (annA : Set (Space d)), ∀ y ∈ (annA : Set (Space d)),
        NonposCharge.intDist (zoomMet ξ (Cer.kapX K ξ j) (fun u => S.H 0 ((j + b₁ : ℕ) : ℝ) u ω) z j (M ω)) annA x y = NonposCharge.intDist (Dh ω) annA x y := by
  have := S.isProbabilityMeasure
  have hU := Cha.isPreconnected_away (by omega : 2 ≤ d) p
  have hWU : Ske.win d ⊆ Cha.away p := fun x hx => cbox8_subset_away (by omega) hpR fun i => (hx i).trans (by norm_num)
  have hWc : IsCompact (Ske.win d) := isCompact_cbox _ _
  have hηL := isLGFPlusCont_Hfine hd S
  set s : ℝ≥0 := ((j + b₁ : ℕ) : ℝ≥0) with hs
  have hsv : (s : ℝ) = ((j + b₁ : ℕ) : ℝ) := NNReal.coe_natCast _
  let f : Ω → C(Space d, ℝ) := fun ω => -S.sharp s ω
  have hfm : Measurable f := ContinuousMap.measurable_iff_eval.2 fun x => ((ContinuousMap.measurable_iff_eval.1 (S.measurable_sharp _)) x).neg
  have h1 := T.weyl (Cha.chart hp) hU hWc hWU P _ ((ST.isAdmissible_iff_LGF _ _).2 hηL) f hfm M hM
  have h1A : IsAdmissible (E := Space d) (fun ω => addFun (S.Hfine ω) (f ω)) P := (ST.isAdmissible_iff_LGF _ _).2 (hηL.addFun hfm)
  let O : Opens (Space d) := ⟨Sys.zU z j, Sys.isOpen_zU z j⟩
  have hO : O ≤ Cha.away p := fun x hx => cbox8_subset_away (by omega) hpR (zU_sub hz hj hx)
  have hOc : IsPreconnected (O : Set (Space d)) := isPreconnected_zU hd z j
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
  · filter_upwards [h3, (window_mono hd T S hp hpR hM).choose_spec.2.2, T.regular (Cha.chart hp) hU hWc hWU P _ ((ST.isAdmissible_iff_LGF _ _).2 hηL) M hM] with ω e1 e2 e3
    refine ⟨e3, fun x hx y hy => ?_⟩
    have hwc : Continuous fun x => Real.exp (ξ * f ω x) := by fun_prop
    have h4 : ∀ u v, u ≠ v → ¬(u ∈ Ske.win d ∧ v ∈ Ske.win d) → (weylMet (M ω) fun x => Real.exp (ξ * f ω x)) (u, v) = ∞ := fun u v hne h => by
      rw [e3.weylMet_apply hwc fun x => Real.exp_pos _]
      exact weyl_eq_top (e2.2 u v hne h)
    have h5 := intDist_window (F := F) h4 (mem_image_of_mem _ hx) (mem_image_of_mem _ hy)
    have h6 : (fun u => Real.exp (-ξ * S.H 0 ((j + b₁ : ℕ) : ℝ) u ω)) = fun u => Real.exp (ξ * f ω u) := by
      funext u; congr 1
      change _ = ξ * -(S.H 0 (s : ℝ) u ω)
      rw [hsv]; ring
    rw [zoomMet, h6, affMet_intDist, affMet_intDist]
    refine congrArg _ (h5.trans ?_)
    exact congrArg (fun D : ExtMetric (Space d) => AllChargeCovariance.intDist D F _ _) e1

end AllChargeCovariance.Coa
