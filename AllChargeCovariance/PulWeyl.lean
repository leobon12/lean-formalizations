import AllChargeCovariance.PulDet
import NonposCharge.Proofs.S16Set

/-!
# The Weyl law for the pulled-back metric, deterministic part

`weylMet_pull`: if `X` is locally regular and `w' ∘ φ = w` on the compact window `W`, then `weylMet (pull φ W X) w = pull φ W (weylMet X w')`.
A path `P` in `W` and its image `φ ∘ P` have the same lengths, so also the same weighted lengths.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory TopologicalSpace Set Filter Topology
open PositiveQMetric NonposCharge HigherDimLQGMetric LQGMetric.MetricGeometry
open NonposCharge.Proofs (exists_unit_path lip_iff len_le_of_lip weylMet_curve_iff weylMet_len_eq weylMet_isLocallyRegular)
open scoped ENNReal

namespace AllChargeCovariance.Pul

variable {d : ℕ} {φ : Space d → Space d} {W : Set (Space d)}

theorem le_pull (hφ : InjOn φ W) (X : ExtMetric (Space d)) {x y : Space d} (hx : x ∈ W) (hy : y ∈ W) : X (φ x, φ y) ≤ pull φ W X (x, y) := by
  rw [pull_of_mem hφ X hx hy]; exact Plane.le_intDist_self _ _ _ _

theorem curve_of_pull (hφ : InjOn φ W) (X : ExtMetric (Space d)) {P : ℝ → Space d} {a b : ℝ} (hPW : MapsTo P (Icc a b) W) (hP : (pull φ W X).IsCurve P a b) :
    X.IsCurve (φ ∘ P) a b := by
  refine Plane.isCurve_of_locally hP fun t ht => ?_
  filter_upwards [self_mem_nhdsWithin] with s hs using le_pull hφ X (hPW ht) (hPW hs)

/-- A path and its image have the same length. -/
theorem len_pull (hφ : InjOn φ W) (X : ExtMetric (Space d)) {P : ℝ → Space d} {a b : ℝ} (hPW : MapsTo P (Icc a b) W) (hP : X.IsCurve (φ ∘ P) a b) :
    (pull φ W X).len P a b = X.len (φ ∘ P) a b := by
  apply le_antisymm
  · refine Plane.len_le_of_dist_le fun s t hs hst ht => ?_
    have hsub : Icc s t ⊆ Icc a b := Icc_subset_Icc hs ht
    rw [pull_of_mem hφ X (hPW (hsub (left_mem_Icc.2 hst))) (hPW (hsub (right_mem_Icc.2 hst)))]
    exact Plane.intDist_le_len X (P := φ ∘ P) ⟨hst, hP.2.mono hsub⟩ fun r hr => mem_image_of_mem φ (hPW (hsub hr))
  · refine Plane.len_le_of_dist_le fun s t hs hst ht => ?_
    have hsub : Icc s t ⊆ Icc a b := Icc_subset_Icc hs ht
    exact (le_pull hφ X (hPW (hsub (left_mem_Icc.2 hst))) (hPW (hsub (right_mem_Icc.2 hst)))).trans ((pull φ W X).le_len P hst)

/-- A path and its image have the same weighted length. -/
theorem weightedLen_pull (hφ : InjOn φ W) (X : ExtMetric (Space d)) {w w' : Space d → ℝ} (hw : ∀ x ∈ W, w' (φ x) = w x) {P : ℝ → Space d} {a b : ℝ}
    (hPW : MapsTo P (Icc a b) W) (hP : X.IsCurve (φ ∘ P) a b) : (pull φ W X).weightedLen w P a b = X.weightedLen w' (φ ∘ P) a b := by
  refine partitionSup_congr fun u v hu huv hv => ?_
  have hsub : Icc u v ⊆ Icc a b := Icc_subset_Icc hu hv
  have h1 := len_pull hφ X (hPW.mono_left hsub) ⟨huv, hP.2.mono hsub⟩
  have h2 : infAlong (w ∘ (pull φ W X).val) ((pull φ W X).pt ∘ P) u v = infAlong (w' ∘ X.val) (X.pt ∘ (φ ∘ P)) u v := by
    refine iInf_congr fun s => iInf_congr fun hs => ?_
    change ENNReal.ofReal (w (P s)) = ENNReal.ofReal (w' (φ (P s)))
    rw [hw _ (hPW (hsub hs))]
  change infAlong _ _ u v * (pull φ W X).len P u v = infAlong _ _ u v * X.len (φ ∘ P) u v
  rw [h1, h2]

/-- **The Weyl law, deterministic.** -/
theorem weylMet_pull (hW : IsCompact W) (hc : ContinuousOn φ W) (hφ : InjOn φ W) (X : LSCMetric (Space d)) (hX : IsLocallyRegular X.toExtMetric) {w w' : Space d → ℝ}
    (hwc : Continuous w) (hw0 : ∀ x, 0 < w x) (hwc' : Continuous w') (hw0' : ∀ x, 0 < w' x) (hw : ∀ x ∈ W, w' (φ x) = w x) :
    weylMet (pull φ W X.toExtMetric) w = pull φ W (weylMet X.toExtMetric w') := by
  set A := pull φ W X.toExtMetric with hA
  set Y := weylMet X.toExtMetric w' with hY
  have hAr : IsLocallyRegular A := pull_isLocallyRegular hW hc hφ X
  have hBr : IsLocallyRegular (weylMet A w) := weylMet_isLocallyRegular hAr hwc hw0
  refine ExtMetric.ext fun ⟨x, y⟩ => ?_
  by_cases hxy : x = y
  · subst hxy; rw [pull_self]; exact (weylMet A w).self x
  by_cases hm : x ∈ W ∧ y ∈ W
  swap
  · rw [pull_of_ne _ hxy hm, hAr.weylMet_apply hwc hw0]
    exact NonposCharge.Proofs.weyl_eq_top (pull_of_ne _ hxy hm)
  rw [pull_of_mem hφ _ hm.1 hm.2]
  apply le_antisymm
  · -- a path in `φ(W)` is moved to `W`
    have : Nonempty (Space d) := ⟨x⟩
    refine le_of_forall_gt_imp_ge_of_dense fun c hlt => ?_
    obtain ⟨l, R, hl, hRW, h0, h1, hlc, hlip⟩ := exists_unit_path (D := Y) (U := φ '' W) hlt
    let e : Space d → Space d := Function.invFunOn φ W
    have he : ∀ u ∈ W, e (φ u) = u := fun u hu => hφ.leftInvOn_invFunOn hu
    set Q : ℝ → Space d := fun t => e (R t) with hQ
    have hQW : MapsTo Q (Icc 0 l) W := fun t ht => by
      obtain ⟨u, hu, hu'⟩ := hRW ht
      change e (R t) ∈ W; rw [← hu', he u hu]; exact hu
    have hφQ : ∀ t ∈ Icc 0 l, φ (Q t) = R t := fun t ht => by
      obtain ⟨u, hu, hu'⟩ := hRW ht
      change φ (e (R t)) = _; rw [← hu', he u hu]
    have hlip' : LipschitzOnWith 1 (Y.pt ∘ (φ ∘ Q)) (Icc 0 l) := lip_iff.2 fun s hs t ht => by
      change Y (φ (Q s), φ (Q t)) ≤ _
      rw [hφQ s hs, hφQ t ht]; exact hlip s hs t ht
    have hYlen : ∀ s t, 0 ≤ s → s ≤ t → t ≤ l → Y.len (φ ∘ Q) s t ≤ ENNReal.ofReal (t - s) := fun s t hs _ ht => len_le_of_lip (hlip'.mono (Icc_subset_Icc hs ht))
    have hXc := (weylMet_curve_iff hX hwc' hw0' (φ ∘ Q) 0 l).1 ⟨⟨hl, hlip'.continuousOn⟩, ((hYlen 0 l le_rfl hl le_rfl).trans_lt ENNReal.ofReal_lt_top).ne⟩
    obtain ⟨m, hm0, hmW⟩ : ∃ m : ℝ, 0 < m ∧ ∀ u ∈ W, m ≤ w u := by
      obtain ⟨u, _, hu⟩ := hW.exists_isMinOn ⟨x, hm.1⟩ hwc.continuousOn
      exact ⟨w u, hw0 u, fun v hv => hu hv⟩
    have hXlen : ∀ s t, 0 ≤ s → s ≤ t → t ≤ l → X.toExtMetric.len (φ ∘ Q) s t ≤ ENNReal.ofReal m⁻¹ * ENNReal.ofReal (t - s) := fun s t hs hst ht => by
      have hsub : Icc s t ⊆ Icc 0 l := Icc_subset_Icc hs ht
      have k1 : ENNReal.ofReal m * X.toExtMetric.len (φ ∘ Q) s t ≤ ENNReal.ofReal (t - s) :=
        (ofReal_mul_curveLength_le_weightedLength (w := w' ∘ X.toExtMetric.val) hst fun r hr => by
          change m ≤ w' (φ (Q r)); rw [hw _ (hQW (hsub hr))]; exact hmW _ (hQW (hsub hr))).trans
          ((weylMet_len_eq hX hwc' hw0' ⟨hst, hXc.1.2.mono hsub⟩).symm.trans_le (hYlen s t hs hst ht))
      rw [ENNReal.ofReal_inv_of_pos hm0]
      exact (ENNReal.mul_le_iff_le_inv (ENNReal.ofReal_pos.2 hm0).ne' ENNReal.ofReal_ne_top).1 k1
    have hAd : ∀ s t, 0 ≤ s → s ≤ t → t ≤ l → A (Q s, Q t) ≤ ENNReal.ofReal m⁻¹ * ENNReal.ofReal (t - s) := fun s t hs hst ht => by
      have hsub : Icc s t ⊆ Icc 0 l := Icc_subset_Icc hs ht
      rw [hA, pull_of_mem hφ _ (hQW (hsub (left_mem_Icc.2 hst))) (hQW (hsub (right_mem_Icc.2 hst)))]
      exact (Plane.intDist_le_len X.toExtMetric (P := φ ∘ Q) ⟨hst, hXc.1.2.mono hsub⟩ fun r hr => mem_image_of_mem φ (hQW (hsub hr))).trans (hXlen s t hs hst ht)
    have hAc : A.IsCurve Q 0 l := by
      have k2 : LipschitzOnWith (Real.toNNReal m⁻¹) (A.pt ∘ Q) (Icc 0 l) := fun s hs t ht => by
        rw [edist_dist s, Real.dist_eq]
        rcases le_total s t with h | h
        · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.2 h)]; exact hAd s t hs.1 h ht.2
        · rw [abs_of_nonneg (sub_nonneg.2 h), edist_comm]; exact hAd t s ht.1 h hs.2
      exact ⟨hl, k2.continuousOn⟩
    have hAl := len_pull hφ X.toExtMetric hQW hXc.1
    have hB := (weylMet_curve_iff hAr hwc hw0 Q 0 l).2 ⟨hAc, by rw [hA, hAl]; exact hXc.2⟩
    have hQ0 : Q 0 = x := by change e (R 0) = x; rw [h0, he x hm.1]
    have hQl : Q l = y := by change e (R l) = y; rw [h1, he y hm.2]
    calc weylMet A w (x, y) ≤ (weylMet A w).len Q 0 l := by rw [← hQ0, ← hQl]; exact (weylMet A w).le_len Q hl
      _ = Y.len (φ ∘ Q) 0 l := by
          rw [weylMet_len_eq hAr hwc hw0 hAc, weylMet_len_eq hX hwc' hw0' hXc.1, hA, weightedLen_pull hφ _ hw hQW hXc.1]
      _ ≤ ENNReal.ofReal (l - 0) := hYlen 0 l le_rfl hl le_rfl
      _ ≤ c := by rw [sub_zero]; exact hlc.le
  · -- a path in `W` is moved to `φ(W)`
    refine le_of_forall_gt_imp_ge_of_dense fun c hlt => ?_
    have hlt' : NonposCharge.intDist (weylMet A w) univ x y < c := by
      refine lt_of_le_of_lt (le_of_eq ?_) hlt
      have hi : (weylMet A w).pt '' univ = univ := image_univ_of_surjective fun u => ⟨u, rfl⟩
      change internalEDist ((weylMet A w).pt '' univ) _ _ = _
      rw [hi]
      exact hBr.isLength x y
    obtain ⟨l, Q, hl, -, h0, h1, hlc, hlip⟩ := exists_unit_path hlt'
    have hlip' := lip_iff.2 hlip
    have hBlen : (weylMet A w).len Q 0 l ≤ ENNReal.ofReal (l - 0) := len_le_of_lip hlip'
    have hBc : (weylMet A w).IsCurve Q 0 l := ⟨hl, hlip'.continuousOn⟩
    have hAc := (weylMet_curve_iff hAr hwc hw0 Q 0 l).1 ⟨hBc, (hBlen.trans_lt ENNReal.ofReal_lt_top).ne⟩
    have hQW : MapsTo Q (Icc 0 l) W := fun t ht => by
      by_contra hn
      have hne : Q 0 ≠ Q t := fun e => hn (e ▸ h0 ▸ hm.1)
      have k1 := A.le_len Q ht.1
      rw [hA, pull_of_ne _ hne fun h => hn h.2] at k1
      exact hAc.2 (top_le_iff.1 (k1.trans (curveLength_mono _ le_rfl ht.2)))
    have hXc := curve_of_pull hφ X.toExtMetric hQW hAc.1
    have hXl := len_pull hφ X.toExtMetric hQW hXc
    have hYc := (weylMet_curve_iff hX hwc' hw0' (φ ∘ Q) 0 l).2 ⟨hXc, by rw [← hXl]; exact hAc.2⟩
    calc AllChargeCovariance.intDist Y (φ '' W) (φ x) (φ y) ≤ Y.len (φ ∘ Q) 0 l := by
          rw [← h0, ← h1]
          exact Plane.intDist_le_len Y (P := φ ∘ Q) hYc.1 fun r hr => mem_image_of_mem φ (hQW hr)
      _ = (weylMet A w).len Q 0 l := by
          rw [weylMet_len_eq hAr hwc hw0 hAc.1, weylMet_len_eq hX hwc' hw0' hXc, hA, weightedLen_pull hφ _ hw hQW hXc]
      _ ≤ ENNReal.ofReal (l - 0) := hBlen
      _ ≤ c := by rw [sub_zero]; exact hlc.le

end AllChargeCovariance.Pul
