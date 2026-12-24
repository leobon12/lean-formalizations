import AlmostSureLFPP.BorLoc
import AlmostSureLFPP.BorWgt
import AlmostSureLFPP.LimPkgB
import AlmostSureLFPP.LocMain
import AlmostSureLFPP.SkelD4
import SupercriticalLQGUniqueness.B2.QPos.QPosClosure
import SupercriticalLQGUniqueness.Uniqueness.BiLipschitz.Barrier.Prob
import SupercriticalLQGUniqueness.B2.PfeLocal.L5Main

/-!
# Step C11: transport of the deterministic results from `ℝ²` to `ℂ` (one realization)

* `toPl`: a metric on `ℝ²` as a planar metric; `toPl_plM`: the cutoff metrics.
* `far_of_barrier`: the metric is infinite at infinity.
* `Cfg.geo`: the limit has the geometry (`L5Geo`) used by the planar library.
* `Cfg.sand`: the upper half of the sandwich, `Sand`, from J19 (a).
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology PositiveQMetric NonposCharge AlmostSureLFPP.Skel
open NonposCharge.Proofs.Bind (isCurve_sub len_mono cbox_trans cbox_le cbox_symm exists_exit)
open HigherDimLFPP.DGZ (cbox obox)
open SupercriticalLQGUniqueness.B2.PfeLocal (L5Geo L5Code l5Obs l6Enlarge l5CircDist l6_enlarge_margin l5_compactPathInf_le)
open scoped ENNReal NNReal

namespace AlmostSureLFPP.Bor

/-- a metric on `ℝ²` as a planar metric -/
def toPl (M : LSCMetric (Space 2)) : SupercriticalLQGUniqueness.LSCMetric :=
  ⟨fun p => M (planeIso p.1, planeIso p.2), ⟨fun _ => M.2.1.1 _, fun _ _ h => planeIso.injective (M.2.1.2.1 _ _ h), fun _ _ => M.2.1.2.2.1 _ _, fun _ _ _ => M.2.1.2.2.2 _ _ _⟩,
    M.2.2.comp ((planeIso.continuous.comp continuous_fst).prodMk (planeIso.continuous.comp continuous_snd))⟩

theorem toPl_apply (M : LSCMetric (Space 2)) (p : ℂ × ℂ) : (toPl M).1 p = M (planeIso p.1, planeIso p.2) := rfl

theorem ofPl_apply (M : SupercriticalLQGUniqueness.LSCMetric) (p : Space 2 × Space 2) : Lim.ofPl M p = M.1 (planeIso.symm p.1, planeIso.symm p.2) := rfl

theorem toPl_ofPl (M : SupercriticalLQGUniqueness.LSCMetric) : toPl (Lim.ofPl M) = M := Subtype.ext (funext fun p => by
  rw [toPl_apply, ofPl_apply, planeIso.symm_apply_apply, planeIso.symm_apply_apply])

theorem ofPl_toPl (M : LSCMetric (Space 2)) : Lim.ofPl (toPl M) = M := Subtype.ext (funext fun p => by
  change M (planeIso (planeIso.symm p.1), planeIso (planeIso.symm p.2)) = M p
  rw [planeIso.apply_symm_apply, planeIso.apply_symm_apply])

theorem len_toPl (M : LSCMetric (Space 2)) (γ : ℝ → ℂ) (a b : ℝ) : (toPl M).len γ a b = M.toExtMetric.len (fun t => planeIso (γ t)) a b := rfl

theorem len_toPl' (M : LSCMetric (Space 2)) (P : ℝ → Space 2) (a b : ℝ) : (toPl M).len (fun t => planeIso.symm (P t)) a b = M.toExtMetric.len P a b := by
  rw [len_toPl]; simp only [planeIso.apply_symm_apply]

theorem isCurve_toPl (M : LSCMetric (Space 2)) (γ : ℝ → ℂ) (a b : ℝ) : (toPl M).IsCurve γ a b ↔ M.toExtMetric.IsCurve (fun t => planeIso (γ t)) a b :=
  and_congr Iff.rfl ⟨fun h => by have h1 := EMetric.continuousOn_iff.1 h; exact EMetric.continuousOn_iff.2 h1, fun h => by have h1 := EMetric.continuousOn_iff.1 h; exact EMetric.continuousOn_iff.2 h1⟩

theorem isCurve_toPl' (M : LSCMetric (Space 2)) (P : ℝ → Space 2) (a b : ℝ) : (toPl M).IsCurve (fun t => planeIso.symm (P t)) a b ↔ M.toExtMetric.IsCurve P a b := by
  rw [isCurve_toPl]; simp only [planeIso.apply_symm_apply]

/-- the cutoff metrics -/
theorem toPl_plM {ψ : ℝ} (hψ : 0 < ψ) (a : Ioi (0 : ℝ)) (χ : C(Space 2, ℝ)) : toPl (Lim.plM ψ (nfld ψ a χ)) = SupercriticalLQGUniqueness.B2.PfeWeyl.normalizedLFPPMetric ψ a (onC χ) := Subtype.ext (funext fun p => by
  rw [SupercriticalLQGUniqueness.B2.PfeWeyl.normalizedLFPPMetric_apply]
  change pathMet ψ (nfld ψ a χ) (planeIso p.1, planeIso p.2) = _
  rw [pathMet_nfld hψ a.2, ← lfppDistance_onC, planeIso.symm_apply_apply, planeIso.symm_apply_apply])

theorem dist_le_of_cbox {x y : Space 2} {ρ : ℝ} (h : y ∈ cbox x ρ) : dist y x ≤ 2 * ρ := by
  have h0 := (abs_nonneg _).trans (h 0)
  rw [EuclideanSpace.dist_eq, Fin.sum_univ_two]
  refine Real.sqrt_le_iff.2 ⟨by linarith, ?_⟩
  have h1 := h 0; have h2 := h 1
  rw [← Real.dist_eq] at h1 h2
  nlinarith [dist_nonneg (x := y 0) (y := x 0), dist_nonneg (x := y 1) (y := x 1)]

theorem dist_symm (x y : Space 2) : dist (planeIso.symm x) (planeIso.symm y) = dist x y := planeIso.symm.isometry.dist_eq x y

/-- **the metric is infinite at infinity** -/
theorem far_of_barrier {D : SupercriticalLQGUniqueness.LSCMetric} (hb : SupercriticalLQGUniqueness.Uniqueness.BiLipschitz.Barrier.Barrier D) (hl : (Lim.ofPl D).toExtMetric.IsLength) (hc : EucCont (Lim.ofPl D).toExtMetric)
    (x : Space 2) (c : ℝ) : ∃ R : ℝ, ∀ v, v ∉ obox 0 R → ENNReal.ofReal c < Lim.ofPl D (x, v) := by
  obtain ⟨n₀, hn₀⟩ := pow_unbounded_of_one_lt ‖x‖ one_lt_two
  obtain ⟨n, hn, hacr⟩ := hb n₀ (⌈c⌉₊)
  refine ⟨(2 : ℝ) ^ (n + 1), fun v hv => ?_⟩
  by_contra! hcon
  have h1 : Lim.ofPl D (x, v) < SupercriticalLQGUniqueness.acrossDist D (SupercriticalLQGUniqueness.Uniqueness.BiLipschitz.Barrier.dyadicAnnulus n) := by
    refine hcon.trans_lt (lt_of_le_of_lt ?_ hacr)
    rw [← ENNReal.ofReal_natCast]; exact ENNReal.ofReal_le_ofReal (Nat.le_ceil c)
  obtain ⟨P, a, b, hP, ha, hb', hlen⟩ := NonposCharge.Proofs.exists_isCurve_len_lt hl h1
  have h2 := hc P a b hP hlen.ne_top
  have h3 : D.len (fun t => planeIso.symm (P t)) a b = (Lim.ofPl D).toExtMetric.len P a b := by
    have := len_toPl' (Lim.ofPl D) P a b
    rwa [toPl_ofPl] at this
  have h4 := SupercriticalLQGUniqueness.B2.PfeWeyl.curve_mem_ball_of_len_lt_acrossDist D (SupercriticalLQGUniqueness.Uniqueness.BiLipschitz.Barrier.dyadicAnnulus n) (P := fun t => planeIso.symm (P t)) (planeIso.symm.continuous.comp_continuousOn h2)
    (by
      change dist (planeIso.symm (P a)) 0 ≤ (2 : ℝ) ^ n
      rw [ha, dist_zero_right, planeIso.symm.norm_map]
      exact hn₀.le.trans (pow_le_pow_right₀ one_le_two hn)) (by rw [h3]; exact hlen) b ⟨hP.1, le_rfl⟩
  have h5 : dist (planeIso.symm (P b)) 0 < (2 : ℝ) ^ (n + 1) := h4
  rw [hb', dist_zero_right, planeIso.symm.norm_map] at h5
  have h6 := le_dist_of_not_obox hv
  rw [dist_zero_left] at h6
  linarith

variable {ψ : ℝ} {φ : ℕ → C(Space 2, ℝ)} {L : LSC 2} {D : LSCMetric (Space 2)}

/-- short curves of the limit stay in a cube -/
theorem Cfg.farL (h : Cfg ψ φ L D) (x : Space 2) (c : ℝ) : ∃ R : ℝ, ∀ v, h.met (x, v) ≤ ENNReal.ofReal c → v ∈ obox 0 R := by
  obtain ⟨K, hK, H⟩ := h.comp
  obtain ⟨R, hR⟩ := h.far x (K * c)
  refine ⟨R, fun v hv => by_contra fun hout => absurd (hR v hout) (not_lt.2 ((H _).1.trans ?_))⟩
  rw [ENNReal.ofReal_mul hK.le]
  exact mul_le_mul_right hv _

/-- **the geometry of the limit** -/
theorem Cfg.geo (h : Cfg ψ φ L D) : L5Geo (toPl h.met) := by
  constructor
  · intro u δ hδ
    obtain ⟨R, hR⟩ := h.farL (planeIso u) 1
    obtain ⟨κ, hκ, hsep⟩ := h.met.compact_pair_separation (isCompact_cbox (0 : Space 2) (max R ‖planeIso u‖)) hδ
    refine ⟨min κ 1, lt_min hκ one_pos, fun v hv => ?_⟩
    rw [toPl_apply] at hv
    have h1 := hR (planeIso v) (hv.le.trans (ENNReal.ofReal_le_ofReal (min_le_right _ _)))
    by_contra! hcon
    rw [← planeIso.isometry.dist_eq] at hcon
    exact absurd (hv.trans_le (ENNReal.ofReal_le_ofReal (min_le_left _ _))) (not_lt.2 (hsep _ (cbox_le (Acv.mem_cbox_norm _) (le_max_right _ _)) _ (cbox_le (HigherDimLFPP.DGZ.obox_subset_cbox _ _ h1) (le_max_left _ _)) hcon))
  · intro u v huv
    rw [toPl_apply] at huv
    set x := planeIso u
    set y := planeIso v
    have hfin : h.met (x, y) < ∞ := huv
    obtain ⟨R, hR⟩ := h.farL x ((h.met (x, y)).toReal + 1)
    have hin : intDist h.met.toExtMetric (cbox 0 R) x y ≤ h.met (x, y) := by
      refine le_of_forall_gt_imp_ge_of_dense fun A hA => ?_
      have hA' : h.met (x, y) < min A (ENNReal.ofReal ((h.met (x, y)).toReal + 1)) := lt_min hA (by
        conv_lhs => rw [← ENNReal.ofReal_toReal hfin.ne]
        exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).2 (lt_add_one _))
      obtain ⟨P, a, b, hP, ha, hb, hlen⟩ := NonposCharge.Proofs.exists_isCurve_len_lt h.length hA'
      have hm : MapsTo P (Icc a b) (cbox 0 R) := fun t ht => HigherDimLFPP.DGZ.obox_subset_cbox _ _ (hR _ (ha ▸ (Acv.dist_le_len_sub ht).trans (hlen.le.trans (min_le_right _ _))))
      have h2 := NonposCharge.Proofs.intDist_le_len hP hm
      rw [ha, hb] at h2
      exact h2.trans (hlen.le.trans (min_le_left _ _))
    obtain ⟨P, a, b, hP, -, ha, hb, hlen⟩ := NonposCharge.Proofs.exists_geodesic_compact h.regular (isCompact_cbox 0 R) (hin.trans_lt hfin)
    refine ⟨fun t => planeIso.symm (P t), a, b, (isCurve_toPl' _ _ _ _).2 hP, ?_, ?_, ?_⟩
    · simp only [ha, x, planeIso.symm_apply_apply]
    · simp only [hb, y, planeIso.symm_apply_apply]
    · rw [len_toPl', hlen]
      exact le_antisymm hin (Acv.le_intDist h.met.toExtMetric _ x y)

/-- **recovery**: the upper half of the sandwich -/
theorem Cfg.sand (h : Cfg ψ φ L D) {f : ℕ → C(Space 2, ℝ)} (hf : IsDir f) (hb : ∀ i, ∃ B, ∀ x, |f i x| ≤ B) : Sand (fun n => toPl (Lim.plM ψ (φ n))) (toPl h.met) := by
  intro c m₁ m₂ hm
  obtain ⟨hK, hE, hF⟩ := l6_enlarge_margin c hm
  set η : ℝ := (SupercriticalLQGUniqueness.B2.PfeLocal.l6δ m₁ : ℝ) - SupercriticalLQGUniqueness.B2.PfeLocal.l6δ m₂ with hη
  have hη0 : 0 < η := by
    have := SupercriticalLQGUniqueness.B2.PfeLocal.l6δ_anti hm
    rw [hη, sub_pos]; exact_mod_cast this
  refine le_of_forall_gt_imp_ge_of_dense fun A hA => ?_
  obtain ⟨A', hA1, hA2⟩ := exists_between hA
  obtain ⟨γ, a, b, hγ, h1, h2, h3, hlen⟩ : ∃ (γ : ℝ → ℂ) (a b : ℝ), (toPl h.met).IsCurve γ a b ∧ (∀ t ∈ Icc a b, γ t ∈ SupercriticalLQGUniqueness.B2.PfeLocal.l5Rect (l6Enlarge c m₂).1) ∧
      γ a ∈ SupercriticalLQGUniqueness.B2.PfeLocal.l5Ball (l6Enlarge c m₂).2.1 ∧ γ b ∈ SupercriticalLQGUniqueness.B2.PfeLocal.l5Ball (l6Enlarge c m₂).2.2 ∧ (toPl h.met).len γ a b < A' := by
    unfold SupercriticalLQGUniqueness.B2.PfeLocal.l5Obs SupercriticalLQGUniqueness.Uniqueness.Toolkit.CompactPathInfimum.compactPathInf at hA1
    simp only [iInf_lt_iff] at hA1
    obtain ⟨γ, a, b, h0, h1, h2, h3, h4⟩ := hA1
    exact ⟨γ, a, b, h0, h1, h2, h3, h4⟩
  obtain ⟨θ, hθ, hθA⟩ : ∃ θ : ℝ, 0 < θ ∧ A' + ENNReal.ofReal θ ≤ A := by
    rcases eq_or_ne A ∞ with rfl | hAt
    · exact ⟨1, one_pos, le_top⟩
    · refine ⟨(A - A').toReal, ENNReal.toReal_pos (tsub_pos_of_lt hA2).ne' (ENNReal.sub_ne_top hAt), ?_⟩
      rw [ENNReal.ofReal_toReal (ENNReal.sub_ne_top hAt), add_tsub_cancel_of_le hA2.le]
  have hP := (isCurve_toPl _ _ _ _).1 hγ
  rw [len_toPl] at hlen
  have key := Loc.main_a 2 le_rfl ψ 1 f h.met φ (h.lim hf hb) (fun t => planeIso (γ t)) a b (η / 4) θ (by positivity) hθ ⟨hP, hlen.ne_top, mapsTo_univ _ _⟩
  refine limsup_le_of_le (by isBoundedDefault) (key.mono fun n hn => ?_)
  obtain ⟨P', a', b', hc', ha', hb', htr, hl'⟩ := hn
  rw [ENNReal.ofReal_one, one_mul] at hl'
  have hd : ∀ (x : Space 2) (z : ℂ), x ∈ cbox (planeIso z) (η / 4) → dist (planeIso.symm x) z < η := fun x z hx => by
    have h5 := dist_le_of_cbox hx
    have h6 := dist_symm x (planeIso z)
    rw [planeIso.symm_apply_apply] at h6
    rw [h6]; linarith
  have h7 : (toPl (Lim.plM ψ (φ n))).IsCurve (fun t => planeIso.symm (P' t)) a' b' := (isCurve_toPl' _ _ _ _).2 hc'
  refine (l5_compactPathInf_le _ _ a' b' h7 (fun t ht => hK ?_) (hE ?_) (hF ?_)).trans ?_
  · obtain ⟨_, ⟨s, hs, rfl⟩, hy⟩ := htr (mem_image_of_mem P' ht)
    exact Metric.mem_thickening_iff.2 ⟨γ s, h1 s hs, hd _ _ hy⟩
  · exact Metric.mem_thickening_iff.2 ⟨γ a, h2, hd _ _ ha'⟩
  · exact Metric.mem_thickening_iff.2 ⟨γ b, h3, hd _ _ hb'⟩
  · rw [len_toPl']
    exact hl'.trans ((add_le_add_left hlen.le _).trans hθA)

theorem circDist_le {M N : SupercriticalLQGUniqueness.LSCMetric} {K : ℝ≥0} (hK : 0 < K) (h : ∀ p, M.1 p ≤ K * N.1 p) (q q' : ℚ × ℚ × ℚ) : l5CircDist M q q' ≤ K * l5CircDist N q q' := by
  have h0 : (K : ℝ≥0∞) ≠ 0 := by simpa using hK.ne'
  unfold l5CircDist SupercriticalLQGUniqueness.B2.Iface.setDistance
  simp only [ENNReal.mul_iInf_of_ne h0 ENNReal.coe_ne_top]
  exact iInf₂_mono fun u _ => iInf₂_mono fun v _ => h _

end AlmostSureLFPP.Bor
