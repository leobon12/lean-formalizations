import NonposCharge.Defs.S07
import NonposCharge.Proofs.S07LipSeg

/-!
# Lemma 7.5 (`lem:marklip`), part 4: `len_{f,Φ}` of segments, and perturbation of the vertices of a subdivided graph

`isConnected_perturb`: the graph with moved vertices is connected. `eventually_graphLen_lt`: its length has the length of `G` as an upper limit.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Filter Topology Set
open PositiveQMetric HigherDimLQGMetric
open HigherDimLFPP.DGZ (cbox obox)
open scoped NNReal ENNReal

namespace NonposCharge.Proofs

variable {d : ℕ}

/-- the union of the edges in `D` after the vertices are moved by `φ` -/
def edgeUnion (D : Finset (Space d × Space d)) (φ : Space d → Space d) : Set (Space d) := ⋃ e ∈ D, segment ℝ (φ e.1) (φ e.2)

theorem isCompact_segment' (p q : Space d) : IsCompact (segment ℝ p q) := by
  rw [segment_eq_image_lineMap]; exact isCompact_Icc.image AffineMap.lineMap_continuous

theorem isCompact_edgeUnion (D : Finset (Space d × Space d)) (φ : Space d → Space d) : IsCompact (edgeUnion D φ) :=
  D.isCompact_biUnion fun _ _ => isCompact_segment' _ _

theorem isConnected_perturb {V : Finset (Space d)} {D : Finset (Space d × Space d)} (φ : Space d → Space d)
    (hends : ∀ e ∈ D, ∀ x ∈ V, x ∈ segment ℝ e.1 e.2 → x = e.1 ∨ x = e.2)
    (hinter : ∀ e ∈ D, ∀ e' ∈ D, e ≠ e' → segment ℝ e.1 e.2 ∩ segment ℝ e'.1 e'.2 ⊆ V)
    (hG : IsConnected (⋃ e ∈ D, segment ℝ e.1 e.2)) : IsConnected (edgeUnion D φ) := by
  classical
  refine ⟨?_, ?_⟩
  · obtain ⟨x, hx⟩ := hG.nonempty
    obtain ⟨e, he, -⟩ := mem_iUnion₂.1 hx
    exact ⟨φ e.1, mem_iUnion₂.2 ⟨e, he, left_mem_segment ℝ _ _⟩⟩
  set s : Space d × Space d → Set (Space d) := fun e => segment ℝ (φ e.1) (φ e.2) with hs
  refine IsPreconnected.biUnion_of_reflTransGen (t := (D : Set (Space d × Space d))) (s := s)
    (fun e _ => (convex_segment _ _).isPreconnected) fun i hi j hj => ?_
  by_contra hnot
  set R := Relation.ReflTransGen (fun i j => (s i ∩ s j).Nonempty ∧ i ∈ (D : Set (Space d × Space d))) i with hR
  have hcl : ∀ D' : Finset (Space d × Space d), IsClosed (⋃ e ∈ D', segment ℝ e.1 e.2) := fun D' =>
    (D'.isCompact_biUnion fun _ _ => isCompact_segment' _ _).isClosed
  obtain ⟨x, -, hx1, hx2⟩ := isPreconnected_closed_iff.1 hG.isPreconnected _ _ (hcl (D.filter fun e => R e)) (hcl (D.filter fun e => ¬ R e))
    (fun x hx => by
      obtain ⟨e, he, hxe⟩ := mem_iUnion₂.1 hx
      by_cases h : R e
      · exact Or.inl (mem_iUnion₂.2 ⟨e, Finset.mem_filter.2 ⟨he, h⟩, hxe⟩)
      · exact Or.inr (mem_iUnion₂.2 ⟨e, Finset.mem_filter.2 ⟨he, h⟩, hxe⟩))
    ⟨i.1, mem_iUnion₂.2 ⟨i, hi, left_mem_segment ℝ _ _⟩,
      mem_iUnion₂.2 ⟨i, Finset.mem_filter.2 ⟨hi, .refl⟩, left_mem_segment ℝ _ _⟩⟩
    ⟨j.1, mem_iUnion₂.2 ⟨j, hj, left_mem_segment ℝ _ _⟩,
      mem_iUnion₂.2 ⟨j, Finset.mem_filter.2 ⟨hj, hnot⟩, left_mem_segment ℝ _ _⟩⟩
  obtain ⟨e, he, hxe⟩ := mem_iUnion₂.1 hx1
  obtain ⟨e', he', hxe'⟩ := mem_iUnion₂.1 hx2
  rw [Finset.mem_filter] at he he'
  have hne : e ≠ e' := by rintro rfl; exact he'.2 he.2
  have hxV := hinter e he.1 e' he'.1 hne ⟨hxe, hxe'⟩
  have hmem : ∀ e ∈ D, x ∈ segment ℝ e.1 e.2 → φ x ∈ s e := fun e he hxe => by
    rcases hends e he x hxV hxe with h | h <;> rw [h]
    · exact left_mem_segment ℝ _ _
    · exact right_mem_segment ℝ _ _
  exact he'.2 (he.2.tail ⟨⟨φ x, hmem e he.1 hxe, hmem e' he'.1 hxe'⟩, he.1⟩)

/-! ### the weight -/

theorem mem_obox_iff {x : Space d} {r : ℝ} (hr : 0 < r) : x ∈ obox (0 : Space d) r ↔ ‖WithLp.ofLp x‖ < r := by
  rw [pi_norm_lt_iff hr]
  refine forall_congr' fun i => ?_
  rw [PiLp.zero_apply, sub_zero, Real.norm_eq_abs]

theorem convex_obox (r : ℝ) : Convex ℝ (obox (0 : Space d) r) := by
  intro x hx y hy a b ha hb hab i
  have h1 := abs_lt.1 (hx i)
  have h2 := abs_lt.1 (hy i)
  simp only [PiLp.zero_apply, sub_zero, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at h1 h2 ⊢
  rw [abs_lt]
  obtain rfl : b = 1 - a := by linarith
  rcases ha.eq_or_lt with rfl | ha
  · constructor <;> linarith
  · constructor <;> nlinarith

/-- the density `Φ e^{ξf}` -/
def dens (ξ : ℝ) (a : ℕ) (f : Space d → ℝ) (x : Space d) : ℝ := phiW a x * Real.exp (ξ * f x)

theorem dens_nonneg (ξ : ℝ) (a : ℕ) (f : Space d → ℝ) (x : Space d) : 0 ≤ dens ξ a f x :=
  mul_nonneg (zero_le_one.trans (le_max_left _ _)) (Real.exp_pos _).le

theorem continuous_supNorm : Continuous fun x : Space d => ‖WithLp.ofLp x‖ := by fun_prop

theorem measurable_dens (ξ : ℝ) (a : ℕ) {f : Space d → ℝ} (hf : Continuous f) : Measurable (dens ξ a f) := by
  have h1 : Measurable fun x : Space d => ((8 - ‖WithLp.ofLp x‖) ^ a)⁻¹ :=
    ((measurable_const.sub continuous_supNorm.measurable).pow_const a).inv
  exact (measurable_const.max h1).mul (Real.measurable_exp.comp (hf.measurable.const_mul ξ))

theorem continuousAt_dens (ξ : ℝ) (a : ℕ) {f : Space d → ℝ} (hf : Continuous f) {x : Space d} (hx : x ∈ obox (0 : Space d) 8) :
    ContinuousAt (dens ξ a f) x := by
  have h0 : (8 - ‖WithLp.ofLp x‖) ^ a ≠ 0 := pow_ne_zero _ (sub_pos.2 ((mem_obox_iff (by norm_num)).1 hx)).ne'
  have h1 : ContinuousAt (fun x : Space d => ((8 - ‖WithLp.ofLp x‖) ^ a)⁻¹) x :=
    ((continuous_const.sub continuous_supNorm).pow a).continuousAt.inv₀ h0
  exact (continuousAt_const.max h1).mul (Real.continuous_exp.comp (continuous_const.mul hf)).continuousAt

theorem exists_dens_le (ξ : ℝ) (a : ℕ) {f : Space d → ℝ} (hf : Continuous f) {ρ : ℝ} (hρ : ρ < 8) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ x : Space d, ‖WithLp.ofLp x‖ ≤ ρ → dens ξ a f x ≤ B := by
  have hK : IsCompact {x : Space d | ‖WithLp.ofLp x‖ ≤ ρ} := by
    have h := (isCompact_closedBall (0 : Fin d → ℝ) ρ).image (PiLp.continuous_toLp 2 fun _ : Fin d => ℝ)
    refine h.of_isClosed_subset (isClosed_le continuous_supNorm continuous_const) fun x hx => ⟨WithLp.ofLp x, by simpa using hx, rfl⟩
  have hc : ContinuousOn (dens ξ a f) {x : Space d | ‖WithLp.ofLp x‖ ≤ ρ} := fun x hx =>
    (continuousAt_dens ξ a hf ((mem_obox_iff (by norm_num)).2 (lt_of_le_of_lt hx hρ))).continuousWithinAt
  obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn hc
  exact ⟨max B 0, le_max_right _ _, fun x hx => (le_abs_self _).trans ((hB x hx).trans (le_max_left _ _))⟩

theorem supNorm_lineMap_le {p q : Space d} {ρ t : ℝ} (hp : ‖WithLp.ofLp p‖ ≤ ρ) (hq : ‖WithLp.ofLp q‖ ≤ ρ) (ht : t ∈ Icc (0 : ℝ) 1) :
    ‖WithLp.ofLp (AffineMap.lineMap p q t : Space d)‖ ≤ ρ := by
  have h := convex_closedBall (0 : Fin d → ℝ) ρ (mem_closedBall_zero_iff.2 hp) (mem_closedBall_zero_iff.2 hq)
    (sub_nonneg.2 ht.2) ht.1 (sub_add_cancel _ _)
  rw [mem_closedBall_zero_iff] at h
  rwa [AffineMap.lineMap_apply_module]

/-! ### the length of a segment -/

theorem graphLen_segment (ξ : ℝ) (a : ℕ) (f : Space d → ℝ) (p q : Space d) :
    graphLen ξ a f (segment ℝ p q) = ∫⁻ t in Icc (0 : ℝ) 1, ENNReal.ofReal (dens ξ a f (AffineMap.lineMap p q t) * dist p q) := by
  rcases eq_or_ne p q with rfl | hpq
  · have := Measure.nullSingletonClass_hausdorff (Space d) one_pos
    rw [graphLen, segment_same, Measure.restrict_singleton, measure_singleton]
    simp
  have hemb : MeasurableEmbedding (AffineMap.lineMap p q : ℝ → Space d) :=
    AffineMap.lineMap_continuous.measurableEmbedding (AffineMap.lineMap_injective ℝ hpq)
  have hcomap : (Measure.hausdorffMeasure 1 : Measure (Space d)).comap (AffineMap.lineMap p q : ℝ → Space d) = nndist p q • volume := by
    ext s hs
    rw [hemb.comap_apply, hausdorffMeasure_lineMap_image, hausdorffMeasure_real, Measure.smul_apply]
  have hsub : segment ℝ p q ⊆ range (AffineMap.lineMap p q : ℝ → Space d) := by
    rw [segment_eq_image_lineMap]; exact image_subset_range _ _
  have hrestr : (Measure.hausdorffMeasure 1 : Measure (Space d)).restrict (segment ℝ p q) =
      ((nndist p q • volume : Measure ℝ).map (AffineMap.lineMap p q : ℝ → Space d)).restrict (segment ℝ p q) := by
    rw [← hcomap, hemb.map_comap, Measure.restrict_restrict_of_subset hsub]
  have hpre : (AffineMap.lineMap p q : ℝ → Space d) ⁻¹' segment ℝ p q = Icc 0 1 := by
    rw [segment_eq_image_lineMap]; exact preimage_image_eq _ (AffineMap.lineMap_injective ℝ hpq)
  rw [graphLen, hrestr, hemb.restrict_map, hemb.lintegral_map, hpre, Measure.restrict_smul, lintegral_smul_measure]
  change ((nndist p q : ℝ≥0) : ℝ≥0∞) * _ = _
  rw [← lintegral_const_mul' _ _ ENNReal.coe_ne_top]
  refine lintegral_congr fun t => ?_
  rw [mul_comm, ENNReal.ofReal_mul (dens_nonneg _ _ _ _), ← coe_nndist, ENNReal.ofReal_coe_nnreal]
  rfl

theorem graphLen_segment_lt_top (ξ : ℝ) (a : ℕ) {f : Space d → ℝ} (hf : Continuous f) {p q : Space d}
    (hp : p ∈ obox (0 : Space d) 8) (hq : q ∈ obox (0 : Space d) 8) : graphLen ξ a f (segment ℝ p q) < ∞ := by
  obtain ⟨B, hB0, hB⟩ := exists_dens_le ξ a hf (max_lt ((mem_obox_iff (by norm_num)).1 hp) ((mem_obox_iff (by norm_num)).1 hq))
  rw [graphLen_segment]
  refine (setLIntegral_mono' (g := fun _ => ENNReal.ofReal (B * dist p q)) measurableSet_Icc fun t ht => ENNReal.ofReal_le_ofReal
    (mul_le_mul_of_nonneg_right (hB _ (supNorm_lineMap_le (le_max_left _ _) (le_max_right _ _) ht)) dist_nonneg)).trans_lt ?_
  rw [setLIntegral_const]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (by simp)

theorem graphLen_edgeUnion_le (ξ : ℝ) (a : ℕ) (f : Space d → ℝ) (D : Finset (Space d × Space d)) (φ : Space d → Space d) :
    graphLen ξ a f (edgeUnion D φ) ≤ ∑ e ∈ D, graphLen ξ a f (segment ℝ (φ e.1) (φ e.2)) := by
  rw [edgeUnion, ← Finset.tsum_subtype]
  have : (⋃ e ∈ D, segment ℝ (φ e.1) (φ e.2)) = ⋃ e : D, segment ℝ (φ e.1.1) (φ e.1.2) := by
    ext x; simp
  rw [this]
  exact lintegral_iUnion_le _ _

theorem graphLen_lt_top (ξ : ℝ) (a : ℕ) {f : Space d → ℝ} (hf : Continuous f) {G : Set (Space d)} (hG : G ∈ segGraphs d) : graphLen ξ a f G < ∞ := by
  obtain ⟨-, hG, F, rfl⟩ := hG
  have hmem : ∀ e ∈ F, segment ℝ e.1 e.2 ⊆ obox 0 8 := fun e he => (subset_biUnion_of_mem (u := fun e : Space d × Space d => segment ℝ e.1 e.2) he).trans hG
  refine (graphLen_edgeUnion_le ξ a f F id).trans_lt (ENNReal.sum_lt_top.2 fun e he => ?_)
  exact graphLen_segment_lt_top ξ a hf (hmem e he (left_mem_segment ℝ _ _)) (hmem e he (right_mem_segment ℝ _ _))

theorem tendsto_graphLen_segment (ξ : ℝ) (a : ℕ) {f : Space d → ℝ} (hf : Continuous f) {p q : Space d} {p' q' : ℕ → Space d}
    (hp : p ∈ obox (0 : Space d) 8) (hq : q ∈ obox (0 : Space d) 8) (hp' : Tendsto p' atTop (𝓝 p)) (hq' : Tendsto q' atTop (𝓝 q)) :
    Tendsto (fun n => graphLen ξ a f (segment ℝ (p' n) (q' n))) atTop (𝓝 (graphLen ξ a f (segment ℝ p q))) := by
  obtain ⟨ρ, hρ, hρ8⟩ := exists_between (max_lt ((mem_obox_iff (by norm_num)).1 hp) ((mem_obox_iff (by norm_num)).1 hq))
  obtain ⟨B, hB0, hB⟩ := exists_dens_le ξ a hf hρ8
  have ep := ((continuous_supNorm.tendsto p).comp hp').eventually_lt_const ((le_max_left _ _).trans_lt hρ)
  have eq := ((continuous_supNorm.tendsto q).comp hq').eventually_lt_const ((le_max_right _ _).trans_lt hρ)
  have hdist := hp'.dist hq'
  have ed := hdist.eventually_lt_const (lt_add_one (dist p q))
  simp only [graphLen_segment]
  refine tendsto_lintegral_filter_of_dominated_convergence (fun _ => ENNReal.ofReal (B * (dist p q + 1)))
    (Eventually.of_forall fun n => (((measurable_dens ξ a hf).comp AffineMap.lineMap_continuous.measurable).mul_const _).ennreal_ofReal) ?_ ?_ ?_
  · filter_upwards [ep, eq, ed] with n h1 h2 h3
    refine (ae_restrict_iff' measurableSet_Icc).2 (Eventually.of_forall fun t ht => ENNReal.ofReal_le_ofReal ?_)
    exact mul_le_mul (hB _ (supNorm_lineMap_le (le_of_lt h1) (le_of_lt h2) ht)) h3.le dist_nonneg hB0
  · rw [setLIntegral_const]; exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (by simp)
  · refine (ae_restrict_iff' measurableSet_Icc).2 (Eventually.of_forall fun t ht => ENNReal.tendsto_ofReal ?_)
    have hmem : AffineMap.lineMap p q t ∈ obox (0 : Space d) 8 :=
      (convex_obox 8).segment_subset hp hq (by rw [segment_eq_image_lineMap]; exact mem_image_of_mem _ ht)
    have hl : Tendsto (fun n => (AffineMap.lineMap (p' n) (q' n) t : Space d)) atTop (𝓝 (AffineMap.lineMap p q t)) := by
      simp only [AffineMap.lineMap_apply_module]
      exact (hp'.const_smul _).add (hq'.const_smul _)
    exact ((continuousAt_dens ξ a hf hmem).tendsto.comp hl).mul hdist

/-- The length of the perturbed graph. -/
theorem eventually_graphLen_lt (ξ : ℝ) (a : ℕ) {f : Space d → ℝ} (hf : Continuous f) {V : Finset (Space d)} {D : Finset (Space d × Space d)}
    (hinter : ∀ e ∈ D, ∀ e' ∈ D, e ≠ e' → segment ℝ e.1 e.2 ∩ segment ℝ e'.1 e'.2 ⊆ V)
    (hV : ∀ e ∈ D, e.1 ∈ obox (0 : Space d) 8 ∧ e.2 ∈ obox (0 : Space d) 8) {φ : ℕ → Space d → Space d}
    (hφ : ∀ x, Tendsto (fun n => φ n x) atTop (𝓝 x)) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, graphLen ξ a f (edgeUnion D (φ n)) ≤ graphLen ξ a f (⋃ e ∈ D, segment ℝ e.1 e.2) + ENNReal.ofReal ε := by
  have := Measure.nullSingletonClass_hausdorff (Space d) one_pos
  have hsum : graphLen ξ a f (⋃ e ∈ D, segment ℝ e.1 e.2) = ∑ e ∈ D, graphLen ξ a f (segment ℝ e.1 e.2) :=
    lintegral_biUnion_finset₀ (fun e he e' he' hne => measure_mono_null (hinter e he e' he' hne) (V.countable_toSet.measure_zero _))
      (fun e _ => (isCompact_segment' _ _).measurableSet.nullMeasurableSet) _
  have hfin : graphLen ξ a f (⋃ e ∈ D, segment ℝ e.1 e.2) ≠ ∞ := by
    rw [hsum]
    exact (ENNReal.sum_lt_top.2 fun e he => graphLen_segment_lt_top ξ a hf (hV e he).1 (hV e he).2).ne
  have ht : Tendsto (fun n => ∑ e ∈ D, graphLen ξ a f (segment ℝ (φ n e.1) (φ n e.2))) atTop
      (𝓝 (graphLen ξ a f (⋃ e ∈ D, segment ℝ e.1 e.2))) := by
    rw [hsum]
    exact tendsto_finsetSum _ fun e he => tendsto_graphLen_segment ξ a hf (hV e he).1 (hV e he).2 (hφ _) (hφ _)
  filter_upwards [ht.eventually_lt_const (ENNReal.lt_add_right hfin (ENNReal.ofReal_pos.2 hε).ne')] with n hn
  exact (graphLen_edgeUnion_le ξ a f D (φ n)).trans hn.le

end NonposCharge.Proofs
