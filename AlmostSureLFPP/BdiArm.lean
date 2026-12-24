import AlmostSureLFPP.BdiPath
import AlmostSureLFPP.ShlMain
import StrongConfluence.RfpMeas

/-!
# B3b, part 4: arms of the metric through thin tubes, crossings, solid boxes (random constants)

`tube y δ`: the closed `δ`-neighbourhood of the segment `[0, 2y]`; for `|y|_∞ = 3/2` it crosses the first shell, and its points at level `3/2` are near `y`.
* `tight_tube`: an arm in the tube of length `≤ Λ + 1`, outside an event of small probability.
* `tight_cross_lower`, `tight_cross_upper`, `tight_solid`: the first three parts of the half package.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology PositiveQMetric NonposCharge
open HigherDimLFPP.DGZ (cbox obox)
open HigherDimLQGMetric.DGZ (lsph)
open HigherDimLQGMetric (IsNormalizedLGF)
open NonposCharge.Proofs (supD)
open scoped ENNReal NNReal

namespace AlmostSureLFPP.Bdi
open AlmostSureLFPP.Skel
variable {d : ℕ}

/-! ### Tubes -/

/-- the closed `δ`-neighbourhood of `[0, 2y]` -/
def tube (y : Space d) (δ : ℝ) : Set (Space d) := Metric.cthickening δ (segment ℝ 0 ((2 : ℝ) • y))

theorem mem_cbox_dist (x y : Space d) : x ∈ cbox y (dist x y) := fun i => by
  have := PiLp.norm_apply_le (x - y) i
  rwa [PiLp.sub_apply, Real.norm_eq_abs, ← dist_eq_norm] at this

/-- a point of the tube at level `3/2` is near `y` -/
theorem tube_near (hd : 0 < d) {y g : Space d} {δ : ℝ} (hδ : 0 ≤ δ) (hy : supD 0 y = 3 / 2) (hg : g ∈ tube y δ) (hl : supD 0 g = 3 / 2) : g ∈ cbox y (2 * δ) := by
  have hK : IsCompact (segment ℝ 0 ((2 : ℝ) • y)) := NonposCharge.Proofs.isCompact_segment' _ _
  rw [tube, hK.cthickening_eq_biUnion_closedBall hδ, mem_iUnion₂] at hg
  obtain ⟨p, hp, hgp⟩ := hg
  rw [segment_eq_image] at hp
  obtain ⟨θ, hθ, rfl⟩ := hp
  simp only [smul_zero, zero_add, smul_smul] at hgp
  set t := θ * 2
  have ht : 0 ≤ t := mul_nonneg hθ.1 zero_le_two
  have h1 : g ∈ cbox (t • y) δ := fun i => (mem_cbox_dist g (t • y) i).trans (Metric.mem_closedBall.1 hgp)
  have h2 := NonposCharge.Proofs.supD_lip hd 0 _ _ _ h1
  rw [NonposCharge.Proofs.supD_smul, hy, hl, abs_of_nonneg ht] at h2
  intro i
  have h3 := h1 i
  have h4 := (NonposCharge.Proofs.supD_le_iff (by norm_num)).1 hy.le i
  rw [PiLp.zero_apply, sub_zero] at h4
  rw [PiLp.smul_apply, smul_eq_mul] at h3
  have h5 : |(t - 1) * y i| ≤ δ := by
    rw [abs_mul]
    refine (mul_le_mul_of_nonneg_left h4 (abs_nonneg _)).trans (le_trans (le_of_eq ?_) h2)
    rw [← abs_of_pos (show (0 : ℝ) < 3 / 2 by norm_num), ← abs_mul, abs_of_pos (show (0 : ℝ) < 3 / 2 by norm_num)]; congr 1; ring
  calc |g i - y i| = |(g i - t * y i) + (t - 1) * y i| := by congr 1; ring
    _ ≤ _ := (abs_add_le _ _).trans (by linarith)

/-- the part of the tube in the closed first shell -/
def tubeS (y : Space d) (δ : ℝ) : Set (Space d) := shl 0 1 ∩ tube y δ

theorem isCompact_tubeS (y : Space d) (δ : ℝ) : IsCompact (tubeS y δ) := isCompact_shl0.inter_right Metric.isClosed_cthickening

theorem isClosed_lsph0 (r : ℝ) : IsClosed (lsph (0 : Space d) r) := (NonposCharge.isCompact_lsph 0 r).isClosed

/-- the constrained distance of the ends of the tube -/
def tubeX (F : ExtMetric (Space d)) (y : Space d) (δ : ℝ) : ℝ≥0∞ := intSetDist F (tubeS y δ) (tubeS y δ ∩ lsph 0 1) (tubeS y δ ∩ lsph 0 2)

/-- a curve through the open tube gives a finite distance of the ends -/
theorem tubeX_lt_top {F : ExtMetric (Space d)} (hF : EucCont F) {y : Space d} {δ : ℝ} {u v : Space d} (hu : supD 0 u ≤ 1) (hv : 2 ≤ supD 0 v)
    (h : intDist F (tube y δ) u v < ∞) : tubeX F y δ < ∞ := by
  obtain ⟨Q, s, t, hQ, rfl, rfl, hV, hl⟩ := Jon.exists_curve h
  have hc := (StrongConfluence.Tkt.cont_supD (0 : Space d)).comp_continuousOn (hF Q s t hQ hl.ne)
  obtain ⟨a, b, h1, h2, h3, h4, h5, h6⟩ := StrongConfluence.Tkt.exists_level_piece hQ.1 hc hu one_lt_two hv
  have hs : ∀ x ∈ Icc a b, Q x ∈ tubeS y δ := fun x hx => ⟨mem_shl_iff.2 (h6 x hx), hV (mem_image_of_mem Q ⟨h1.trans hx.1, hx.2.trans h3⟩)⟩
  have hab : F.IsCurve Q a b := ⟨h2, hQ.2.mono (Icc_subset_Icc h1 h3)⟩
  have ha' : Q a ∈ tubeS y δ ∩ lsph 0 1 := ⟨hs a (left_mem_Icc.2 h2), (mem_lsph_iff one_pos).2 h4⟩
  have hb' : Q b ∈ tubeS y δ ∩ lsph 0 2 := ⟨hs b (right_mem_Icc.2 h2), (mem_lsph_iff two_pos).2 h5⟩
  refine (intSetDist_le_of ha' hb').trans_lt
    ((NonposCharge.Proofs.intDist_le_len hab hs).trans_lt (lt_of_le_of_lt ?_ hl))
  exact eVariationOn.mono _ (Icc_subset_Icc h1 h3)

/-- a finite distance of the ends gives an arm in the tube -/
theorem exists_arm {F : ExtMetric (Space d)} {y : Space d} {δ c : ℝ} (hc : 0 ≤ c) (h : tubeX F y δ ≤ ENNReal.ofReal c) :
    ∃ (Γ : ℝ → Space d) (s t : ℝ), IsArm F 0 1 Γ s t ∧ F.len Γ s t ≤ ENNReal.ofReal (c + 1) ∧ ∀ u ∈ Icc s t, Γ u ∈ tube y δ := by
  have h1 : tubeX F y δ < ENNReal.ofReal (c + 1) := h.trans_lt ((ENNReal.ofReal_lt_ofReal_iff (by linarith)).2 (by linarith))
  simp only [tubeX, intSetDist, iInf_lt_iff] at h1
  obtain ⟨a, ha, b, hb, h1⟩ := h1
  obtain ⟨Q, s, t, hQ, rfl, rfl, hV, hl⟩ := Jon.exists_curve h1
  have hm : ∀ u ∈ Icc s t, Q u ∈ tubeS y δ := fun u hu => hV (mem_image_of_mem Q hu)
  exact ⟨Q, s, t, ⟨⟨hQ, hl.ne_top, fun u hu => (hm u hu).1⟩, ha.2, by rw [mul_one]; exact hb.2⟩, hl.le, fun u hu => (hm u hu).2⟩

theorem intDist_anti' {F : ExtMetric (Space d)} {S T : Set (Space d)} (h : S ⊆ T) (x y : Space d) : intDist F T x y ≤ intDist F S x y := StrongConfluence.Tkt.intDist_anti h x y

/-! ### Random constants -/

section
variable {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] {ψ q : ℝ} {D : Distribution d → LSCMetric (Space d)}

/-- `g ↦ D_g` is Borel. -/
theorem measurable_metric (hD : IsLQGMetric ψ q D) : Measurable D := by
  cases hD with
  | plane _ hD =>
    rw [Shl.ofPlane_eq_carry]
    exact (StrongConfluence.Plane.measurable_pullM _).comp ((StrongConfluence.Lm2.measurable_ofPlanar.comp hD.1).comp Nzr.measurable_toPlane)
  | higher _ _ hD => exact hD.strong.measurable

omit [IsProbabilityMeasure P] in
theorem measurable_setD (hD : IsLQGMetric ψ q D) {h : Ω → Distribution d} (hh : IsNormalizedLGF h P) {F X Y : Set (Space d)} (hF : IsCompact F) (hX : IsClosed X) (hY : IsClosed Y) (h1 : X ⊆ F) (h2 : Y ⊆ F) :
    Measurable fun ω => intSetDist (D (h ω)).toExtMetric F X Y := (StrongConfluence.Rfp.measurable_out hF hX hY h1 h2).comp ((measurable_metric hD).comp hh.1.measurable)

theorem tight_tube (hd : 0 < d) (hD : IsLQGMetric ψ q D) {h : Ω → Distribution d} (hh : IsNormalizedLGF h P) {y : Space d} (hy : supD 0 y = 3 / 2) {δ : ℝ} (hδ : 0 < δ) :
    Tight P fun Λ => {ω | tubeX (D (h ω)).toExtMetric y δ ≤ ENNReal.ofReal Λ} := by
  have hm : Measurable fun ω => tubeX (D (h ω)).toExtMetric y δ :=
    measurable_setD P hD hh (isCompact_tubeS y δ) ((isCompact_tubeS y δ).isClosed.inter (isClosed_lsph0 1)) ((isCompact_tubeS y δ).isClosed.inter (isClosed_lsph0 2)) inter_subset_left inter_subset_left
  refine tight_le hm.aemeasurable ?_
  set r := min (δ / 2) (1 / 2)
  have hr : 0 < r := lt_min (by linarith) (by norm_num)
  have hr1 : r < δ := (min_le_left _ _).trans_lt (by linarith)
  have hr2 : r ≤ 1 / 2 := min_le_right _ _
  let U : TopologicalSpace.Opens (Space d) := ⟨Metric.thickening δ (segment ℝ 0 ((2 : ℝ) • y)), Metric.isOpen_thickening⟩
  have hball : ∀ z ∈ segment ℝ 0 ((2 : ℝ) • y), Metric.closedBall z r ⊆ U := fun z hz x hx => Metric.mem_thickening_iff.2 ⟨z, hz, (Metric.mem_closedBall.1 hx).trans_lt hr1⟩
  have h0 : (0 : Space d) ∈ segment ℝ 0 ((2 : ℝ) • y) := left_mem_segment _ _ _
  have h2 : (2 : ℝ) • y ∈ segment ℝ 0 ((2 : ℝ) • y) := right_mem_segment _ _ _
  have hU : IsConnected (U : Set (Space d)) := ((convex_segment (𝕜 := ℝ) _ _).thickening δ).isConnected ⟨0, hball 0 h0 (Metric.mem_closedBall_self hr.le)⟩
  have hl : ∀ {z x : Space d}, x ∈ Metric.closedBall z r → |supD 0 z - supD 0 x| ≤ r := fun {z x} hx =>
    NonposCharge.Proofs.supD_lip hd 0 _ _ _ fun i => (mem_cbox_dist x z i).trans (Metric.mem_closedBall.1 hx)
  have e0 : supD 0 (0 : Space d) = 0 := NonposCharge.Proofs.supD_self 0
  have e2 : supD 0 ((2 : ℝ) • y) = 3 := by rw [NonposCharge.Proofs.supD_smul, hy]; norm_num
  have hdis : Disjoint (Metric.closedBall (0 : Space d) r) (Metric.closedBall ((2 : ℝ) • y) r) := Set.disjoint_left.2 fun x h3 h4 => by
    have h5 := (abs_le.1 (hl h3)).1
    have h6 := (abs_le.1 (hl h4)).2
    rw [e0] at h5; rw [e2] at h6; linarith
  filter_upwards [Nzr.ae_exists_balls P h hD hh hU hr hr (hball _ h0) (hball _ h2) hdis, Nzr.ae_continuous_val P h hD hh] with ω ⟨u, hu, v, hv, huv⟩ hc
  have h5 := (abs_le.1 (hl hu)).1
  have h6 := (abs_le.1 (hl hv)).2
  rw [e0] at h5; rw [e2] at h6
  exact (tubeX_lt_top (eucCont_of hc) (by linarith) (by linarith) ((intDist_anti' (Metric.thickening_subset_cthickening _ _) u v).trans_lt huv)).ne

theorem lsph_sub_shl : lsph (0 : Space d) 1 ⊆ shl 0 1 ∧ lsph (0 : Space d) 2 ⊆ shl 0 1 :=
  ⟨fun x hx => mem_shl_iff.2 (by rw [(mem_lsph_iff one_pos).1 hx]; norm_num), fun x hx => mem_shl_iff.2 (by rw [(mem_lsph_iff two_pos).1 hx]; norm_num)⟩

/-- for every lsc metric the crossing of the closed shell has positive cost -/
theorem cross_ne_zero (M : LSCMetric (Space d)) : intSetDist M.toExtMetric (shl 0 1) (lsph 0 1) (lsph 0 2) ≠ 0 := by
  intro h0
  have hK : IsCompact (lsph (0 : Space d) 1 ×ˢ lsph (0 : Space d) 2) := (NonposCharge.isCompact_lsph 0 1).prod (NonposCharge.isCompact_lsph 0 2)
  have hf : LowerSemicontinuous fun p : Space d × Space d => intDist M.toExtMetric (shl 0 1) p.1 p.2 :=
    (NonposCharge.Proofs.lsc_internal_joint (d := d) isCompact_shl0).comp (g := fun p : Space d × Space d => (M, p)) (Continuous.prodMk_right M)
  rcases (lsph (0 : Space d) 1 ×ˢ lsph (0 : Space d) 2).eq_empty_or_nonempty with he | hne
  · have h1 : (⊤ : ℝ≥0∞) ≤ intSetDist M.toExtMetric (shl 0 1) (lsph 0 1) (lsph 0 2) := le_iInf₂ fun x hx => le_iInf₂ fun y hy => absurd (show (x, y) ∈ (∅ : Set (Space d × Space d)) from he ▸ ⟨hx, hy⟩) (notMem_empty _)
    rw [h0] at h1; exact ENNReal.zero_lt_top.not_ge h1
  obtain ⟨p, hp, hmin⟩ := hf.lowerSemicontinuousOn _ |>.exists_isMinOn hne hK
  have h1 : intDist M.toExtMetric (shl 0 1) p.1 p.2 ≤ 0 := by
    rw [← h0]; exact le_iInf₂ fun x hx => le_iInf₂ fun y hy => hmin (show (x, y) ∈ _ from ⟨hx, hy⟩)
  have h2 : M.toExtMetric (p.1, p.2) = 0 := le_antisymm (StrongConfluence.Tkt.le_intDist.trans h1) bot_le
  have h3 := (M.toExtMetric.eq_zero_iff _ _).1 h2
  have h4 := (mem_lsph_iff one_pos).1 hp.1
  rw [h3, (mem_lsph_iff two_pos).1 hp.2] at h4
  norm_num at h4

omit [IsProbabilityMeasure P] in
theorem measurable_cross (hD : IsLQGMetric ψ q D) {h : Ω → Distribution d} (hh : IsNormalizedLGF h P) : Measurable fun ω => intSetDist (D (h ω)).toExtMetric (shl 0 1) (lsph 0 1) (lsph 0 2) :=
  measurable_setD P hD hh isCompact_shl0 (isClosed_lsph0 1) (isClosed_lsph0 2) lsph_sub_shl.1 lsph_sub_shl.2

theorem tight_cross_lower (hD : IsLQGMetric ψ q D) {h : Ω → Distribution d} (hh : IsNormalizedLGF h P) :
    Tight P fun Λ => {ω | ENNReal.ofReal Λ⁻¹ ≤ intSetDist (D (h ω)).toExtMetric (shl 0 1) (lsph 0 1) (lsph 0 2)} :=
  tight_ge (measurable_cross P hD hh).aemeasurable (ae_of_all _ fun _ => cross_ne_zero _)

theorem cross_le_tubeX {F : ExtMetric (Space d)} (y : Space d) (δ : ℝ) : intSetDist F (shl 0 1) (lsph 0 1) (lsph 0 2) ≤ tubeX F y δ :=
  le_iInf₂ fun _ hu => le_iInf₂ fun _ hv => (intSetDist_le_of hu.2 hv.2).trans (intDist_anti' inter_subset_left _ _)

theorem tight_cross_upper (hd : 0 < d) (hD : IsLQGMetric ψ q D) {h : Ω → Distribution d} (hh : IsNormalizedLGF h P) :
    Tight P fun Λ => {ω | intSetDist (D (h ω)).toExtMetric (shl 0 1) (lsph 0 1) (lsph 0 2) ≤ ENNReal.ofReal Λ} := by
  have hy : supD 0 ((3 / 2 : ℝ) • one1 d) = 3 / 2 := by rw [supD_one1 hd]; norm_num
  exact (tight_tube P hd hD hh hy one_pos).mono_ae ⟨0, fun Λ _ => ae_of_all _ fun ω hω => (cross_le_tubeX _ _).trans hω⟩

end

end AlmostSureLFPP.Bdi
