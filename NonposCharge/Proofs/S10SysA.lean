import NonposCharge.Proofs.S09CorEvt
import NonposCharge.Proofs.S04LawCube
import NonposCharge.Checks.S10

/-!
# Corollary 10.3 (`cor:certsystem`), part 1: internal metrics of sets in `𝐀` from the polycubes near `𝐀`

`famO U D` is the family of the internal metrics `D(·,·;F)` for the polycubes `F ⊂ U`; `famU D` is this family for a neighborhood `𝐔` of `𝐀`. For a compact connected `V ⊂ U` the internal metric
`D(·,·;V)` is a function `outD (famO U D) V` of this family (`outD_famO`), and `outD` is lower semicontinuous in all its arguments (`lsc_outD`).
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology TopologicalSpace
open PositiveQMetric HigherDimLQGMetric LQGMetric.MetricGeometry
open HigherDimLFPP.DGZ (cbox obox latPt)
open scoped NNReal ENNReal

namespace NonposCharge.Proofs.Sys

variable {d : ℕ}

/-- The neighborhood `{1/16 - 2^{-9} < |x|_∞ < 16 + 2^{-9}}` of `𝐀`. -/
def annU : Set (Space d) := obox 0 (16 + 1 / 512) \ cbox 0 (1 / 16 - 1 / 512)

theorem isOpen_annU : IsOpen (annU : Set (Space d)) :=
  (HigherDimLFPP.DGZ.isOpen_obox _ _).sdiff (HigherDimLFPP.DGZ.isClosed_cbox _ _)

theorem annA_sub_annU : (annA : Set (Space d)) ⊆ annU := fun x hx =>
  ⟨fun i => (hx.1 i).trans_lt (by norm_num), fun h => hx.2 fun i => (h i).trans_lt (by norm_num)⟩

/-- The polycubes in `U`. -/
abbrev Idx (U : Set (Space d)) := {F : Polycube d // (F : Set (Space d)) ⊆ U}

/-- Families of lsc functions indexed by the polycubes in `U`. -/
abbrev Fam (U : Set (Space d)) := ∀ F : Idx U, LSCOn F.1.1

/-- `(D(·,·;F))_F`, `F ⊂ U`. -/
def famO (U : Set (Space d)) (D : ExtMetric (Space d)) : Fam U := fun F => D.fam F.1

abbrev FamU (d : ℕ) := Fam (annU : Set (Space d))

abbrev famU (D : ExtMetric (Space d)) : FamU d := famO annU D

variable {U : Set (Space d)}

open Classical in
/-- `f(x,y)`, and `∞` if `x` or `y` is not in `F`. -/
def evF (F : Closeds (Space d)) (f : LSCOn F) (x y : Space d) : ℝ≥0∞ :=
  if h : x ∈ F ∧ y ∈ F then f (⟨x, h.1⟩, ⟨y, h.2⟩) else ∞

theorem lsc_evF (F : Closeds (Space d)) :
    LowerSemicontinuous fun p : LSCOn F × (Space d × Space d) => evF F p.1 p.2.1 p.2.2 := by
  refine lowerSemicontinuous_iff_isClosed_preimage.2 fun a => ?_
  rcases eq_or_ne a ∞ with rfl | ha
  · simp
  let e : LSCOn F × (F × F) → LSCOn F × (Space d × Space d) := Prod.map id (Prod.map Subtype.val Subtype.val)
  have hv : IsClosedEmbedding (Subtype.val : F → Space d) := F.isClosed.isClosedEmbedding_subtypeVal
  have he : IsClosedEmbedding e := IsClosedEmbedding.id.prodMap (hv.prodMap hv)
  have hc : IsClosed {p : LSCOn F × (F × F) | p.1 p.2 ≤ a} :=
    (Appendix.EpigraphFun.lowerSemicontinuous_eval (X := F × F)).isClosed_preimage a
  convert he.isClosedMap _ hc using 1
  ext ⟨f, x, y⟩
  simp only [mem_preimage, mem_Iic, mem_image, mem_ofPred_eq, evF]
  constructor
  · intro h
    split_ifs at h with hxy
    · exact ⟨(f, (⟨x, hxy.1⟩, ⟨y, hxy.2⟩)), h, rfl⟩
    · exact absurd (top_le_iff.1 h) ha
  · rintro ⟨⟨f', x', y'⟩, h, hq⟩
    obtain ⟨rfl, h2⟩ := Prod.mk.inj hq
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj h2
    rw [dite_eq_left ⟨x'.2, y'.2⟩]
    exact h

/-- The supremum of the values for the polycubes which are neighborhoods of `V`. -/
def outD (m : Fam U) (V : Set (Space d)) (x y : Space d) : ℝ≥0∞ :=
  ⨆ (F : Idx U) (_ : V ⊆ interior (F.1 : Set (Space d))), evF F.1.1 (m F) x y

/-- `outD` is lsc, also in the set `V` if this set depends upper semicontinuously on the parameter. -/
theorem lsc_outD {T : Type*} [TopologicalSpace T] {m : T → Fam U} {V : T → Set (Space d)} {x y : T → Space d}
    (hm : Continuous m) (hV : ∀ O : Set (Space d), IsOpen O → IsOpen {t | V t ⊆ O}) (hx : Continuous x) (hy : Continuous y) :
    LowerSemicontinuous fun t => outD (m t) (V t) (x t) (y t) := by
  refine lowerSemicontinuous_iSup fun F => ?_
  intro t a ha
  obtain ⟨h1, h2⟩ := lt_iSup_iff.1 ha
  have h3 : LowerSemicontinuous fun t => evF F.1.1 (m t F) (x t) (y t) :=
    (lsc_evF F.1.1).comp (((continuous_apply F).comp hm).prodMk (hx.prodMk hy))
  filter_upwards [(hV _ isOpen_interior).mem_nhds h1, h3 t a h2] with s hs hs'
  exact lt_iSup_iff.2 ⟨hs, hs'⟩

theorem intDist_anti' (D : ExtMetric (Space d)) {F G : Set (Space d)} (h : F ⊆ G) (x y : Space d) :
    intDist D G x y ≤ intDist D F x y := internalEDist_anti (image_mono h) _ _

theorem mem_of_intDist_lt {D : ExtMetric (Space d)} {V : Set (Space d)} {x y : Space d} (h : intDist D V x y < ∞) :
    x ∈ V ∧ y ∈ V := by
  obtain ⟨l, P, hl, hPV, h0, h1, -, -⟩ := exists_unit_path h
  exact ⟨h0 ▸ hPV (left_mem_Icc.2 hl), h1 ▸ hPV (right_mem_Icc.2 hl)⟩

/-- For locally regular `D`, open `U` and compact connected `V ⊂ U` the family determines `D(·,·;V)`. -/
theorem outD_famO (hU : IsOpen U) {D : ExtMetric (Space d)} (hD : IsLocallyRegular D) {V : Set (Space d)} (hV : IsCompact V) (hVc : IsConnected V)
    (hVU : V ⊆ U) (x y : Space d) : outD (famO U D) V x y = intDist D V x y := by
  apply le_antisymm
  · refine iSup₂_le fun F hF => ?_
    have hVF := hF.trans interior_subset
    by_cases h : intDist D V x y < ∞
    · obtain ⟨hx, hy⟩ := mem_of_intDist_lt h
      have hxy : x ∈ F.1.1 ∧ y ∈ F.1.1 := ⟨hVF hx, hVF hy⟩
      rw [evF, dite_eq_left hxy]
      exact (hD.fam_apply F.1 _).trans_le (intDist_anti' D hVF x y)
    · rw [not_lt_top_iff.1 h]; exact le_top
  · refine le_of_forall_gt_imp_ge_of_dense fun c hc => ?_
    let G : ℕ → Set (Space d) := fun n => Metric.cthickening (1 / ((n : ℝ) + 1)) V
    have hG : ∀ n, IsCompact (G n) := fun n => hV.cthickening
    have hpos : ∀ n : ℕ, (0 : ℝ) < 1 / ((n : ℝ) + 1) := fun n => by positivity
    have hanti : Antitone G := fun n k hnk => Metric.cthickening_mono (by
      have : (n : ℝ) ≤ k := by exact_mod_cast hnk
      exact one_div_le_one_div_of_le (by positivity) (by linarith)) V
    have hinter : ⋂ n, G n = V := by
      refine Subset.antisymm (fun w hw => ?_) (subset_iInter fun n => Metric.self_subset_cthickening V)
      have h1 := Metric.cthickening_eq_iInter_cthickening' (E := V) (δ := 0) (range fun n : ℕ => 1 / ((n : ℝ) + 1))
        (by rintro _ ⟨n, rfl⟩; exact hpos n) (fun ε hε => by
          obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
          exact ⟨_, ⟨n, rfl⟩, hpos n, hn.le⟩)
      rw [Metric.cthickening_zero, hV.isClosed.closure_eq] at h1
      rw [h1]
      refine mem_iInter₂.2 ?_
      rintro _ ⟨n, rfl⟩
      exact mem_iInter.1 hw n
    refine intDist_le_of_frequently hD hG hanti hinter (x := fun _ => x) (y := fun _ => y) tendsto_const_nhds tendsto_const_nhds
      (Eventually.of_forall fun n => ?_).frequently
    obtain ⟨F, h1, h2, -⟩ := exists_polycube hV hVc ((Metric.isOpen_thickening (δ := 1 / ((n : ℝ) + 1)) (E := V)).inter hU)
      (subset_inter (Metric.self_subset_thickening (hpos n) V) hVU)
    refine lt_of_le_of_lt ?_ hc
    let F' : Idx U := ⟨F, h2.trans inter_subset_right⟩
    refine le_trans ?_ (le_iSup₂ (f := fun (F : Idx U) (_ : V ⊆ interior (F.1 : Set (Space d))) => evF F.1.1 (famO U D F) x y) F' h1)
    rw [evF]
    split_ifs with hxy
    · refine le_trans ?_ (hD.fam_apply F _).ge
      exact intDist_anti' D ((h2.trans inter_subset_left).trans (Metric.thickening_subset_cthickening _ _)) x y
    · exact le_top

theorem outD_famU {D : ExtMetric (Space d)} (hD : IsLocallyRegular D) {V : Set (Space d)} (hV : IsCompact V) (hVc : IsConnected V)
    (hVU : V ⊆ annU) (x y : Space d) : outD (famU D) V x y = intDist D V x y := outD_famO isOpen_annU hD hV hVc hVU x y

/-- The cubes `C_r(v)` depend upper semicontinuously on `(v,r)`. -/
theorem isOpen_cbox_sub {T : Type*} [TopologicalSpace T] {v : T → Space d} {r : T → ℝ} (hv : Continuous v) (hr : Continuous r)
    {O : Set (Space d)} (hO : IsOpen O) : IsOpen {t | cbox (v t) (r t) ⊆ O} := by
  suffices h : IsClosed {q : Space d × ℝ | ∃ w ∈ cbox q.1 q.2, w ∉ O} by
    have h1 := (h.preimage (hv.prodMk hr)).isOpen_compl
    convert h1 using 1
    ext t
    simp only [mem_ofPred_eq, mem_compl_iff, mem_preimage, not_exists, not_and, not_not]
    rfl
  refine IsSeqClosed.isClosed fun u q hu hlim => ?_
  choose w hw hwO using hu
  have h1 : Tendsto (fun n => (u n).1) atTop (𝓝 q.1) := (continuous_fst.tendsto q).comp hlim
  have h2 : Tendsto (fun n => (u n).2) atTop (𝓝 q.2) := (continuous_snd.tendsto q).comp hlim
  have h3 : ∀ᶠ n in atTop, w n ∈ cbox q.1 (q.2 + 2) := by
    filter_upwards [h1.eventually ((HigherDimLFPP.DGZ.isOpen_obox q.1 1).mem_nhds fun i => by simp),
      h2.eventually (gt_mem_nhds (by linarith : q.2 < q.2 + 1))] with n h4 h5 i
    have h6 := hw n i
    have h7 := h4 i
    have h8 := abs_sub_le (w n i) ((u n).1 i) (q.1 i)
    linarith
  obtain ⟨w₀, -, φ, hφ, hlim'⟩ := (HigherDimLFPP.Osc.isCompact_box q.1 (q.2 + 2)).tendsto_subseq' h3.frequently
  refine ⟨w₀, fun i => ?_, fun hmem => ?_⟩
  · have hp : ∀ a : Space d, Tendsto (fun y : Space d => y i) (𝓝 a) (𝓝 (a i)) := fun a => (EuclideanSpace.proj i).continuous.tendsto a
    exact le_of_tendsto_of_tendsto (((hp _).comp hlim').sub ((hp _).comp (h1.comp hφ.tendsto_atTop))).abs
      (h2.comp hφ.tendsto_atTop) (Eventually.of_forall fun n => hw (φ n) i)
  · obtain ⟨n, hn⟩ := (hlim'.eventually (hO.mem_nhds hmem)).exists
    exact hwO _ hn

theorem isOpen_const_sub {T : Type*} [TopologicalSpace T] (V O : Set (Space d)) : IsOpen {_t : T | V ⊆ O} := isOpen_const

/-- Restriction of a lsc function to a closed set of parameters, `∞` elsewhere. -/
theorem lsc_ite {T : Type*} [TopologicalSpace T] {C : Set T} [DecidablePred (· ∈ C)] (hC : IsClosed C) {f : T → ℝ≥0∞} (hf : LowerSemicontinuous f) :
    LowerSemicontinuous fun t => if t ∈ C then f t else ∞ := by
  intro t a ha
  by_cases h : t ∈ C
  · have ha' : a < f t := by simpa only [h, ite_true] using ha
    filter_upwards [hf t a ha'] with s hs
    split_ifs
    · exact hs
    · exact hs.trans_le le_top
  · filter_upwards [hC.isOpen_compl.mem_nhds h] with s hs
    simp only [show s ∉ C from hs, ite_false]
    simpa only [h, ite_false] using ha

end NonposCharge.Proofs.Sys
