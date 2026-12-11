import PositiveQMetric.S08.GeodAttachCode
import PositiveQMetric.S08.GeodAttachMenu
import PositiveQMetric.S12.T12LSMain
import PositiveQMetric.S08.VertexUnits
import PositiveQMetric.S09.R7FieldOneT12

/-!
# T08-GA (4b): the local vertex-shell input, and `S08CollarGeodesicMenuInput` under `Q > 0`

* `t08ga_local`: the vertex code event `CodeGoodV` is measurable for the field on an open `J`
  modulo constants (T12-LS's `t12ls_local`, with `t08ga_nullMeasurable_codeGoodV` and
  `t08ga_codeGoodV_scale`).
* `t08ga_prob`: `CodeGoodV` fails with probability `≤ qq` on the standard template at `(q, m)`
  with menu point `q + 2^{1-m}(1,…,1)`: T12-LS's `t12ls_prob` with the **attachment** clause of
  S11's prelimit events and `t08ga_retained_attach` in place of the connector clause.
* `t08ga_localVertexShell_of_std`: **`S08GALocalVertexShellInput p`** from the transfer bundle and
  Proposition 11.2 at unit scale on the standard template — at a site `(z, j)`, `r = 64^j`,
  `2^{-m} = 2r`, a **dyadic** centre `q` of level `m + 3` within `r/4` of `z` (so the menu point is
  the dyadic vertex `w = q + 2^{1-m}(1,…,1)` of level `m+3`, at cubical distance `∈ [3r, 8r]`
  from `z`); the all-arm half is T12-LS's (`t12ls_prob`, `t12ls_local`,
  `t12ls_allArm_of_codeGood`), the vertex half is ours; the failure event is the union.
* **`t08ga_collarGeodesicMenuInput`**: for `0 < Q p`, every canonical PreStrong `D` and every unit
  profile `c`, `S08CollarGeodesicMenuInput p D c (t08gaPt₁ p D c) (t08gaPt₂ p D c)
  (t08gaU₁ p D c) (t08gaU₂ p D c)`; `t08ga_hmenu`: the consumer's `hmenu` premise verbatim.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory LQGMetric.MetricGeometry
open scoped ENNReal NNReal
open HigherDimLFPP (Rd ratPt)

namespace PositiveQMetric

open Assembly Interfaces S11 T12LS HigherDimLQGMetric

local instance t08gaEpiMeasurableSpace {α : Type*} [TopologicalSpace α] [LocallyCompactSpace α]
    [SecondCountableTopology α] : MeasurableSpace (Appendix.EpigraphFun α) := borel _

local instance t08gaEpiBorelSpace {α : Type*} [TopologicalSpace α] [LocallyCompactSpace α]
    [SecondCountableTopology α] : BorelSpace (Appendix.EpigraphFun α) := ⟨rfl⟩

theorem t08ga_codeGoodV_mono {d : ℕ} {f : Space d → Space d → ℝ≥0∞} {Kp W : Set (Space d)}
    {I O : RationalCube d} {C C' : ℝ≥0} {v : Space d} (hCC : C ≤ C')
    (h : CodeGoodV f Kp W I O C v) : CodeGoodV f Kp W I O C' v := by
  rintro P ⟨hP, t, ht, htW⟩
  refine h P ⟨hP, t, lt_of_le_of_lt ?_ ht, htW⟩
  gcongr

/-! ### Locality -/

/-- **The vertex code event is measurable for the field on `J` modulo constants.** -/
theorem t08ga_local (p : Parameters) (E : Rule p) (hE : PreStrong p E)
    (J : TopologicalSpace.Opens (Space p.d)) (z : Space p.d) {ρ : ℝ} (hρ : 0 < ρ)
    (hS : Metric.sphere z ρ ⊆ J) {W : Set (Space p.d)} (hW : IsCompact W)
    (hWJ : W ⊆ J) (I O : RationalCube p.d) (C : ℝ≥0) (v : Space p.d) :
    ∃ F : Set (Distribution p.d),
      MeasurableSet[restrictionSigma (id : Distribution p.d → Distribution p.d) J] F ∧
      {h | CodeGoodV (fun x y => (E h).toExtMetric (x, y)) W W I O C v} =ᵐ[i11Law p] F := by
  set Ev : Set (Distribution p.d) :=
    {h | CodeGoodV (fun x y => (E h).toExtMetric (x, y)) W W I O C v} with hEv
  have hmeas : NullMeasurableSet Ev (i11Law p) :=
    t08ga_nullMeasurable_codeGoodV p hE.borel hW hW I O C v
  let gf : Distribution p.d → Distribution p.d := fun ω =>
    addConst ω (-sphereAvg ω ρ z)
  have hid := (i11_isNormalizedLGF_id p).1
  have hgf : IsWholeSpaceLGF gf (i11Law p) :=
    hid.addConst (measurable_sphereAvg_left ρ z).neg
  obtain ⟨FE, -, hFE⟩ := hE.locality (i11Law p) gf hgf.isLGFPlusCont J
  have hscale : ∀ᵐ h ∂i11Law p, ∀ κ : ℝ,
      (E (addConst h κ)).toExtMetric =
        (E h).toExtMetric.scale (Real.exp (p.ξ.1 * κ)) (Real.exp_pos _) := by
    filter_upwards [hE.weyl (i11Law p) id hid.isLGFPlusCont,
      hE.length (i11Law p) id hid.isLGFPlusCont] with h hW hL κ
    exact s18b2_addConst_eq_scale (fun g => (E g).toExtMetric) h (fun f x y => hW f x y) hL κ
  let Good : Distribution p.d → Prop := fun h =>
    (∀ κ : ℝ, (E (addConst h κ)).toExtMetric =
        (E h).toExtMetric.scale (Real.exp (p.ξ.1 * κ)) (Real.exp_pos _)) ∧
    (∀ q : J × J, internal (E (gf h)) J q.1 q.2 = FE (restrictTo J (gf h)) q)
  have hGood : ∀ᵐ h ∂i11Law p, Good h := by
    filter_upwards [hscale, hFE] with h h1 h2
    exact ⟨h1, h2⟩
  have hsc : ∀ h, Good h →
      (CodeGoodV (fun x y => (E (gf h)).toExtMetric (x, y)) W W I O C v ↔
        CodeGoodV (fun x y => (E h).toExtMetric (x, y)) W W I O C v) := by
    intro h hg
    have h2 : (E (gf h)).toExtMetric = (E h).toExtMetric.scale
        (Real.exp (p.ξ.1 * -sphereAvg h ρ z)) (Real.exp_pos _) := hg.1 _
    rw [h2]
    exact t08ga_codeGoodV_scale _ _ _ W W I O C v
  refine (fun hloc => ?_) (e24_localVersion_of_fiber p (J := J) (V := J) le_rfl z hρ hS Ev hmeas
    Good hGood ?_)
  · obtain ⟨F, hFm, hFeq⟩ := hloc
    exact ⟨F, hFm, hFeq⟩
  intro h h' hg hg' hrec
  have hrec' : restrictTo J (gf h) = restrictTo J (gf h') := hrec
  have hsame : E24SameInternal (E (gf h)).toExtMetric (E (gf h')).toExtMetric
      (J : Set (Space p.d)) := by
    intro x hx y hy
    have e1 := hg.2 (⟨x, hx⟩, ⟨y, hy⟩)
    have e2 := hg'.2 (⟨x, hx⟩, ⟨y, hy⟩)
    rw [hrec'] at e1
    exact e1.trans e2.symm
  have hmid : CodeGoodV (fun x y => (E (gf h)).toExtMetric (x, y)) W W I O C v ↔
      CodeGoodV (fun x y => (E (gf h')).toExtMetric (x, y)) W W I O C v := by
    unfold CodeGoodV
    rw [t12ls_gIn_eq_of_sameInternal hWJ hsame]
  simp only [hEv, mem_ofPred_eq]
  rw [← hsc h hg, ← hsc h' hg']
  exact hmid

/-! ### Probability -/

/-- The menu vertex of the standard template at `(q, m)`. -/
def t08gaVtx {d : ℕ} (q : Fin d → ℚ) (m : ℕ) : Fin d → ℚ := fun i => q i + (1 / 2 : ℚ) ^ m * 2

/-- **The vertex code event fails with small probability**, for every canonical rule: Lemma 12.9's
argument on the SV-11.2 coupling, with the attachment clause of Proposition 11.2's events. -/
theorem t08ga_prob (p : Parameters) (H : XferS11InputsA p) {E : Rule p} (hcan : Canonical p E)
    (q : Fin p.d → ℚ) (m : ℕ) {C₀ : ℝ≥0} {s₁ qq : ℝ} (hs₁ : 0 < s₁) (hqq : 0 ≤ qq)
    (hsmall : ∀ ε : Scale, (divScale ε (dyScale m)).1 ≤ s₁ →
      srcP.real (srcField p.d ⁻¹' (stdEv p ε q m C₀)ᶜ) ≤ qq)
    (I O : RationalCube p.d) (h10 : closure I.openSet ⊆ (dcube q m stdA0).openSet)
    (h01 : closure (dcube q m stdB0).openSet ⊆ O.openSet) {C : ℝ≥0} (hC : C₀ ≤ C) :
    i11Law p {h | ¬ CodeGoodV (fun x y => (E h).toExtMetric (x, y)) (stdWork q m) (stdWork q m)
      I O C (ratPt (t08gaVtx q m))} ≤ ENNReal.ofReal qq := by
  obtain ⟨hDB, ε, Cp, hCp, hDC⟩ := hcan
  obtain ⟨I2⟩ := H.I2 ε hCp.1
  obtain ⟨I8⟩ := H.I8 ε hCp.1
  obtain ⟨S, -⟩ := xfer_exists_lfppCoupling_sbA I2 I8
  obtain ⟨k₀, hgood⟩ := S.ae_good H.hQ hCp.1 H.I1 H.I2c (pointMoment_of_internal H.I3)
  have hSG : ∀ᵐ ω ∂S.P, S.epiLim ω = epi (E (S.hlim ω)) := by
    let G : Set (Distribution p.d × Appendix.EpigraphFun (Space p.d × Space p.d)) :=
      {x | x.2 = epi (E x.1)}
    have hG : MeasurableSet G := measurableSet_eq_fun measurable_snd (hDB.comp measurable_fst)
    have hCG : ∀ᵐ ω ∂Cp.P, (Cp.field ω, epi (Cp.metric ω)) ∈ G := by
      filter_upwards [hDC] with ω hω
      change epi (Cp.metric ω) = epi (E (Cp.field ω))
      rw [hω]
    have hmS : Measurable fun ω => (S.hlim ω, S.epiLim ω) :=
      S.measurable_hlim.prodMk S.measurable_epiLim
    have hm : Measurable fun ω => (Cp.field ω, epi (Cp.metric ω)) :=
      hCp.2.2.2.1.prodMk hCp.2.2.2.2.2.1
    have h1 : ∀ᵐ x ∂Cp.P.map (fun ω => (Cp.field ω, epi (Cp.metric ω))), x ∈ G :=
      (ae_map_iff hm.aemeasurable hG).mpr hCG
    rw [← xfer_projection_lawA S hCp] at h1
    exact (ae_map_iff hmS.aemeasurable hG).mp h1
  have h00 : closure (dcube q m stdA0).openSet ⊆ (dcube q m stdB0).openSet :=
    dcube_closure_subset q m (by norm_num [stdA0, stdB0])
  have hkey : ∀ ω, S.Good k₀ ω → S.epiLim ω = epi (E (S.hlim ω)) →
      (∃ᶠ k in atTop, S.hk k ω ∈ stdEv p (ε (S.φ k)) q m C₀) →
      CodeGoodV (fun x y => (E (S.hlim ω)).toExtMetric (x, y)) (stdWork q m) (stdWork q m)
        I O C (ratPt (t08gaVtx q m)) := by
    intro ω hω hepi hfreq
    obtain ⟨ψ, hψ, hψev⟩ := Filter.extraction_of_frequently_atTop hfreq
    have hd := xfer_dim_pos p
    set ρ := S.realizationAt k₀ ω hω with hρ
    have hD : SupercriticalLQGUniqueness.LSCTendsto
        (fun n x => (ρ.Dext (ψ n) x : EReal)) (fun x => (ρ.metric hd x : EReal)) :=
      (ρ.lscTendsto hd).comp_strictMono hψ
    have hrec := finite_path_recovery (ρ.metric hd) (fun n => ρ.Dext (ψ n)) hD
      (fun n => contExtMetric_isLength _ (ρ.isLength (ψ n))) (fun n => contExtMetric_lt_top _)
      (fun n => continuous_contExtMetric_val _) (fun n => ρ.continuous_pt (ψ n))
      (ρ.bounded_unit hd) (ρ.rational_near hd)
      (fun a b => ((ρ.prop_12_3 hd).2.2.2.2 a b).1.comp hψ.tendsto_atTop)
    have hatt := t08ga_retained_attach (ρ.metric hd) (fun n => ρ.Dext (ψ n)) hD
      (fun n => continuous_contExtMetric_val _) (ρ.bounded_unit hd) hrec
      (dcube q m stdA0) (dcube q m stdB0) I O (stdWork q m) (t08gaVtx q m) C₀
      (stdWork_compact q m) h10 h00 h01 (Eventually.of_forall fun n => (hψev n).1)
    have hcg := t08ga_codeGoodV_mono hC
      (t08ga_codeGoodV_of_attach (Kp := stdWork q m) _ hatt)
    have hfun : (fun x y => (ρ.metric hd).toExtMetric (x, y)) =
        fun x y => (E (S.hlim ω)).toExtMetric (x, y) := by
      funext x y
      have := S.realizationAt_metric k₀ ω hω hd (x, y)
      rw [hepi] at this
      exact this
    rw [← hfun]
    exact hcg
  have hε0 : Tendsto (fun k => (ε (S.φ k)).1 / (dyScale m).1) atTop (𝓝 0) := by
    have h1 : Tendsto (fun n => (ε n).1) atTop (𝓝 0) := by
      have := hCp.1
      unfold smallScales at this
      exact tendsto_comap_iff.1 this
    have h2 := (h1.comp S.mono.tendsto_atTop).div_const (dyScale m).1
    simpa using h2
  obtain ⟨K₀, hK₀⟩ := eventually_atTop.1 (hε0.eventually (ge_mem_nhds hs₁))
  have hbound : ∀ k, K₀ ≤ k → S.P (S.hk k ⁻¹' (stdEv p (ε (S.φ k)) q m C₀)ᶜ) ≤
      ENNReal.ofReal qq := fun k hk =>
    t12ls_law_small p S.P (S.measurable_hk k) (S.hk_law k) _ q m C₀ hqq
      (hsmall _ (hK₀ k hk))
  have hev : S.P {ω | ∀ᶠ k in atTop, S.hk k ω ∉ stdEv p (ε (S.φ k)) q m C₀} ≤
      ENNReal.ofReal qq := by
    have hset : {ω | ∀ᶠ k in atTop, S.hk k ω ∉ stdEv p (ε (S.φ k)) q m C₀} =
        ⋃ N, {ω | ∀ k ≥ N, S.hk k ω ∉ stdEv p (ε (S.φ k)) q m C₀} := by
      ext ω
      simp only [mem_ofPred_eq, mem_iUnion, eventually_atTop]
    rw [hset]
    have hmono : Monotone fun N => {ω | ∀ k ≥ N, S.hk k ω ∉ stdEv p (ε (S.φ k)) q m C₀} :=
      fun N N' hNN' ω hω k hk => hω k (hNN'.trans hk)
    refine le_of_tendsto' (tendsto_measure_iUnion_atTop hmono) fun N => ?_
    calc S.P {ω | ∀ k ≥ N, S.hk k ω ∉ stdEv p (ε (S.φ k)) q m C₀}
        ≤ S.P (S.hk (max N K₀) ⁻¹' (stdEv p (ε (S.φ (max N K₀))) q m C₀)ᶜ) :=
          measure_mono fun ω hω => hω _ (le_max_left _ _)
      _ ≤ _ := hbound _ (le_max_right _ _)
  have hnull : NullMeasurableSet
      {h | CodeGoodV (fun x y => (E h).toExtMetric (x, y)) (stdWork q m) (stdWork q m) I O C
        (ratPt (t08gaVtx q m))} (i11Law p) :=
    t08ga_nullMeasurable_codeGoodV p hDB (stdWork_compact q m) (stdWork_compact q m) I O C _
  have hmap : i11Law p {h | ¬ CodeGoodV (fun x y => (E h).toExtMetric (x, y)) (stdWork q m)
      (stdWork q m) I O C (ratPt (t08gaVtx q m))} =
      S.P (S.hlim ⁻¹' {h | ¬ CodeGoodV (fun x y => (E h).toExtMetric (x, y))
        (stdWork q m) (stdWork q m) I O C (ratPt (t08gaVtx q m))}) := by
    have hlaw : S.P.map S.hlim = i11Law p := S.hlim_law
    rw [← hlaw, Measure.map_apply₀ S.measurable_hlim.aemeasurable (by rw [hlaw]; exact hnull.compl)]
  rw [hmap]
  calc S.P (S.hlim ⁻¹' _)
      ≤ S.P ({ω | ¬ (S.Good k₀ ω ∧ S.epiLim ω = epi (E (S.hlim ω)))} ∪
          {ω | ∀ᶠ k in atTop, S.hk k ω ∉ stdEv p (ε (S.φ k)) q m C₀}) := by
        refine measure_mono fun ω hω => ?_
        by_cases hg : S.Good k₀ ω ∧ S.epiLim ω = epi (E (S.hlim ω))
        · exact Or.inr (Filter.not_frequently.1 fun hfr => hω (hkey ω hg.1 hg.2 hfr))
        · exact Or.inl hg
    _ ≤ S.P {ω | ¬ (S.Good k₀ ω ∧ S.epiLim ω = epi (E (S.hlim ω)))} +
          S.P {ω | ∀ᶠ k in atTop, S.hk k ω ∉ stdEv p (ε (S.φ k)) q m C₀} := measure_union_le _ _
    _ ≤ 0 + ENNReal.ofReal qq := add_le_add (le_of_eq (ae_iff.1 (hgood.and hSG))) hev
    _ = ENNReal.ofReal qq := zero_add _

/-! ### The geometry of a dyadic site -/

section Geometry

variable {d : ℕ}

/-- The dyadic centre of level `m + 3` below `z`. -/
def t08gaQ (z : Space d) (m : ℕ) : Fin d → ℚ := fun i => (⌊z i * 2 ^ (m + 3)⌋ : ℚ) / 2 ^ (m + 3)

theorem t08ga_Q_near (z : Space d) {r : ℝ} {m : ℕ} (hm : (1 / 2 : ℝ) ^ m = 2 * r) (i : Fin d) :
    0 ≤ z i - ratPt (t08gaQ z m) i ∧ z i - ratPt (t08gaQ z m) i < r / 4 := by
  have e : ratPt (t08gaQ z m) i = (⌊z i * 2 ^ (m + 3)⌋ : ℝ) / 2 ^ (m + 3) := by
    show ((t08gaQ z m i : ℚ) : ℝ) = _
    simp [t08gaQ]
  have h2 : (2 : ℝ) ^ (m + 3) * r = 4 := by
    have h' : (2 : ℝ) ^ m * (1 / 2) ^ m = 1 := by rw [← mul_pow]; norm_num
    rw [hm] at h'
    rw [pow_add]; nlinarith
  have hpos : (0 : ℝ) < 2 ^ (m + 3) := by positivity
  have f1 := Int.floor_le (z i * 2 ^ (m + 3))
  have f2 := Int.lt_floor_add_one (z i * 2 ^ (m + 3))
  rw [e]
  constructor
  · rw [sub_nonneg, div_le_iff₀ hpos]; exact f1
  · have h3 : z i - 1 / 2 ^ (m + 3) < (⌊z i * 2 ^ (m + 3)⌋ : ℝ) / 2 ^ (m + 3) := by
      rw [lt_div_iff₀ hpos, sub_mul, one_div_mul_cancel hpos.ne']
      linarith
    have h4 : (1 : ℝ) / 2 ^ (m + 3) = r / 4 := by
      rw [div_eq_div_iff hpos.ne' (by norm_num)]
      linarith
    linarith

theorem t08ga_vtx_apply (q : Fin d → ℚ) (m : ℕ) (i : Fin d) :
    ratPt (t08gaVtx q m) i = ratPt q i + 2 * (1 / 2 : ℝ) ^ m := by
  show ((t08gaVtx q m i : ℚ) : ℝ) = ((q i : ℚ) : ℝ) + _
  simp [t08gaVtx]
  ring

theorem t08ga_vtx_work [NeZero d] (q : Fin d → ℚ) (m : ℕ) :
    ratPt (t08gaVtx q m) ∈ stdWork q m := by
  rw [stdWork_eq]
  have hp : (0 : ℝ) < (1 / 2 : ℝ) ^ m := by positivity
  refine ⟨fun i => ?_, fun h => ?_⟩
  · rw [t08ga_vtx_apply, add_sub_cancel_left, abs_of_pos (by positivity)]
    linarith
  · have := h 0
    rw [t08ga_vtx_apply, add_sub_cancel_left, abs_of_pos (by positivity)] at this
    linarith

theorem t08ga_vtx_dist [NeZero d] (z : Space d) {r : ℝ} (hr : 0 < r) {m : ℕ}
    (hm : (1 / 2 : ℝ) ^ m = 2 * r) :
    3 * r ≤ cubicalRadius (ratPt (t08gaVtx (t08gaQ z m) m) - z) ∧
      cubicalRadius (ratPt (t08gaVtx (t08gaQ z m) m) - z) ≤ 8 * r := by
  have hc : ∀ i, (ratPt (t08gaVtx (t08gaQ z m) m) - z) i =
      4 * r - (z i - ratPt (t08gaQ z m) i) := fun i => by
    rw [PiLp.sub_apply, t08ga_vtx_apply, hm]; ring
  constructor
  · have h1 := abs_apply_le_cubicalRadius (ratPt (t08gaVtx (t08gaQ z m) m) - z) 0
    rw [hc] at h1
    have := t08ga_Q_near z hm 0
    rw [abs_of_pos (by linarith)] at h1
    linarith
  · refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => ?_
    rw [Real.norm_eq_abs]
    show |(ratPt (t08gaVtx (t08gaQ z m) m) - z) i| ≤ 8 * r
    rw [hc]
    have := t08ga_Q_near z hm i
    rw [abs_le]
    constructor <;> linarith

theorem t08ga_vtx_box (z : Space d) {r : ℝ} (hr : 0 < r) (hr1 : r ≤ 1 / 128)
    (hz : cubicalRadius (z - 0) ≤ 3) {m : ℕ} (hm : (1 / 2 : ℝ) ^ m = 2 * r) :
    t08gaVtx (t08gaQ z m) m ∈ s08gaDyadicBox d (m + 3) := by
  unfold s08gaDyadicBox
  refine Finset.mem_image.2 ⟨fun i => ⌊z i * 2 ^ (m + 3)⌋ + 16,
    Fintype.mem_piFinset.2 fun i => ?_, ?_⟩
  · have h2 : (2 : ℝ) ^ (m + 3) * r = 4 := by
      have h' : (2 : ℝ) ^ m * (1 / 2) ^ m = 1 := by rw [← mul_pow]; norm_num
      rw [hm] at h'
      rw [pow_add]; nlinarith
    have hpos : (0 : ℝ) < 2 ^ (m + 3) := by positivity
    have hzi : |z i| ≤ 3 := by
      have := abs_apply_le_cubicalRadius (z - 0) i
      have hz' : cubicalRadius z ≤ 3 := by simpa using hz
      simp only [sub_zero] at this
      linarith
    rw [abs_le] at hzi
    have f1 := Int.floor_le (z i * 2 ^ (m + 3))
    have f2 := Int.lt_floor_add_one (z i * 2 ^ (m + 3))
    have hbig : (1 : ℝ) ≤ 2 ^ (m + 3) := one_le_pow₀ (by norm_num)
    rw [Finset.mem_Icc]
    constructor
    · have : (-(8 * 2 ^ (m + 3)) : ℝ) ≤ (⌊z i * 2 ^ (m + 3)⌋ : ℝ) + 16 := by nlinarith
      exact_mod_cast this
    · have : (⌊z i * 2 ^ (m + 3)⌋ : ℝ) + 16 ≤ 8 * 2 ^ (m + 3) := by nlinarith
      exact_mod_cast this
  · funext i
    simp only [t08gaVtx, t08gaQ]
    have h8 : ((1 : ℚ) / 2) ^ m * 2 = 16 / 2 ^ (m + 3) := by
      rw [div_pow, one_pow, pow_add]
      field_simp
      norm_num
    rw [h8]
    push_cast
    ring

end Geometry

/-! ### The local vertex-shell input -/

/-- **`S08GALocalVertexShellInput p` from the transfer bundle and Proposition 11.2 at unit scale
on the standard template.** -/
theorem t08ga_localVertexShell_of_std (p : Parameters) (H : XferS11InputsA p) {γ : Scale}
    (hstd : S11StdProp112Fine p γ) : S08GALocalVertexShellInput p := by
  haveI : NeZero p.d := ⟨by have := p.dimension; omega⟩
  intro qq hqq
  obtain ⟨C₀, s₁, hs₁, hsmall⟩ := t12ls_std_actual_small p hstd (qq / 2) (half_pos hqq)
  set C : ℝ≥0 := max C₀ 1 with hCdef
  have hC0 : 0 < C := lt_of_lt_of_le one_pos (le_max_right _ _)
  refine ⟨2 * (C : ℝ), by positivity, fun E hcan hPS z j hsite => ?_⟩
  obtain ⟨hz1, hz2, hj⟩ := hsite
  have hz1' : 3 / 4 ≤ cubicalRadius (z - 0) := by linarith
  have hz2' : cubicalRadius (z - 0) ≤ 3 := by linarith
  have hj' : (64 : ℝ) ^ j ≤ 1 / 128 := by linarith
  set r : ℝ := (64 : ℝ) ^ j with hrdef
  have hr : 0 < r := zpow_pos (by norm_num) _
  obtain ⟨m, hm⟩ := t12ls_exists_level (t12ls_j_le j hj')
  set q : Fin p.d → ℚ := t08gaQ z m with hqdef
  have hq : ∀ i, |ratPt q i - z i| < r / 4 := fun i => by
    have := t08ga_Q_near z hm i
    rw [abs_sub_comm, abs_of_nonneg this.1]
    exact this.2
  set J : TopologicalSpace.Opens (Space p.d) :=
    ⟨ann z ((1 : ℝ) * r) ((64 * (Real.sqrt p.d + 1)) * r), isOpen_ann _ _ _⟩ with hJ
  have hWJ : stdWork q m ⊆ (J : Set (Space p.d)) := t12ls_work_ann hr hq hm
  obtain ⟨F₁, hF₁m, hF₁eq⟩ := t12ls_local p E hPS J z (ρ := 3 / 2 * r) (by positivity)
    (t12ls_sphere_ann hr) (stdWork_compact q m) hWJ (dcube q m aI) (dcube q m aO) C
  obtain ⟨F₂, hF₂m, hF₂eq⟩ := t08ga_local p E hPS J z (ρ := 3 / 2 * r) (by positivity)
    (t12ls_sphere_ann hr) (stdWork_compact q m) hWJ (dcube q m aI) (dcube q m aO) C
    (ratPt (t08gaVtx q m))
  have h10 : closure (dcube q m aI).openSet ⊆ (dcube q m stdA0).openSet :=
    dcube_closure_subset q m (by norm_num [aI, stdA0])
  have h01 : closure (dcube q m stdB0).openSet ⊆ (dcube q m aO).openSet :=
    dcube_closure_subset q m (by norm_num [aO, stdB0])
  refine ⟨F₁ᶜ ∪ F₂ᶜ, hF₁m.compl.union hF₂m.compl, ?_, ?_⟩
  · have hP1 : i11Law p F₁ᶜ ≤ ENNReal.ofReal (qq / 2) := by
      rw [← measure_congr hF₁eq.compl]
      exact t12ls_prob p H hcan q m hs₁ (by positivity) (fun ε hε => hsmall ε m q hε)
        (dcube q m aI) (dcube q m aO) h10 h01 (le_max_left _ _)
    have hP2 : i11Law p F₂ᶜ ≤ ENNReal.ofReal (qq / 2) := by
      rw [← measure_congr hF₂eq.compl]
      exact t08ga_prob p H hcan q m hs₁ (by positivity) (fun ε hε => hsmall ε m q hε)
        (dcube q m aI) (dcube q m aO) h10 h01 (le_max_left _ _)
    calc i11Law p (F₁ᶜ ∪ F₂ᶜ) ≤ i11Law p F₁ᶜ + i11Law p F₂ᶜ := measure_union_le _ _
      _ ≤ ENNReal.ofReal (qq / 2) + ENNReal.ofReal (qq / 2) := add_le_add hP1 hP2
      _ = ENNReal.ofReal qq := by
          rw [← ENNReal.ofReal_add (by positivity) (by positivity)]; congr 1; ring
  · filter_upwards [hF₁eq, hF₂eq] with h hh1 hh2 hnot
    have hin1 : h ∈ F₁ := by by_contra hc; exact hnot (Or.inl hc)
    have hin2 : h ∈ F₂ := by by_contra hc; exact hnot (Or.inr hc)
    have hgood : CodeGood (fun x y => (E h).toExtMetric (x, y)) (stdWork q m) (stdWork q m)
        (dcube q m aI) (dcube q m aO) C := by
      have := hin1
      rw [← hh1] at this
      exact this
    have hgoodV : CodeGoodV (fun x y => (E h).toExtMetric (x, y)) (stdWork q m) (stdWork q m)
        (dcube q m aI) (dcube q m aO) C (ratPt (t08gaVtx q m)) := by
      have := hin2
      rw [← hh2] at this
      exact this
    have hIO := dcube_closure_subset q m (d := p.d) (by norm_num [aI, aO] : aI.1 < aO.1)
    have hWK := t12ls_work_capped hr hj' hz1' hz2' hq hm
    refine ⟨t12ls_allArm_of_codeGood _ hC0 hIO (t12ls_band_subset_work q m) hWK
      (t12ls_hole hr hq hm) (t12ls_outer hr hq hm) hgood, m + 3, ?_, t08gaVtx q m,
      t08ga_vtx_box z hr hj' hz2' hm, ?_, ?_, ?_⟩
    · -- the resolution of the vertex
      have h2 : (1 : ℝ) / 2 ^ (m + 3) = r / 4 := by
        have h' : (1 / 2 : ℝ) ^ (m + 3) = (1 / 2) ^ m / 8 := by rw [pow_add]; ring
        rw [one_div, ← inv_pow, ← one_div, h', hm]; ring
      rw [h2, zpow_sub_one₀ (by norm_num), ← hrdef]
      linarith
    · rw [one_smul]; exact (t08ga_vtx_dist z hr hm).1
    · rw [one_smul]; exact (t08ga_vtx_dist z hr hm).2
    · rw [one_smul]
      exact t08ga_vattach_of_codeGoodV _ hC0 hIO (t12ls_band_subset_work q m) hWK
        (t12ls_hole hr hq hm) (t12ls_outer hr hq hm) (t08ga_vtx_work q m) hgoodV

/-- **`S08GALocalVertexShellInput p` from the transfer bundle and PR-SV-10's standard capped
input.** -/
theorem t08ga_localVertexShell_of_capped (p : Parameters) (H : XferS11InputsA p)
    (hs : S11StdCappedInput p) : S08GALocalVertexShellInput p := by
  obtain ⟨γ, hγ⟩ := hs.stdT
  exact t08ga_localVertexShell_of_std p H hγ.toStd

/-- **`S08GALocalVertexShellInput p` under `Q > 0`.** -/
theorem t08ga_localVertexShell (p : Parameters) (hQ : 0 < Q p) : S08GALocalVertexShellInput p :=
  t08ga_localVertexShell_of_capped p
    (S01.s09_xferS11InputsA_holds p hQ
      (S11.t08vu_stdCappedInput hQ (s09_uniformEstimates_holds p hQ)))
    (S11.t08vu_stdCappedInput hQ (s09_uniformEstimates_holds p hQ))

/-! ### The collar input under `Q > 0` -/

/-- **T1 (T08-GA): `S08CollarGeodesicMenuInput` for the explicit collar menus**, for every
canonical PreStrong `D` and every unit profile `c`, under `Q > 0`. -/
theorem t08ga_collarGeodesicMenuInput (p : Parameters) (hQ : 0 < Q p) {D : Rule p}
    (hD : Canonical p D) (hDpre : PreStrong p D) (c : ℝ → ℝ) :
    S08CollarGeodesicMenuInput p D c (t08gaPt₁ p D c) (t08gaPt₂ p D c) (t08gaU₁ p D c)
      (t08gaU₂ p D c) := by
  have est := s09_uniformEstimates_holds p hQ
  have hs := S11.t08vu_stdCappedInput hQ est
  exact t08ga_collarGeodesicMenuInput_of_local (S01.s09_xferS11InputsA_holds p hQ hs) est
    (t08ga_localVertexShell p hQ) hD hDpre c

/-- **The consumer's premise `hmenu`** (`s18_asm5PairPredecessorField_of_pathMenusP`), verbatim,
for the explicit collar menus, under `Q > 0`. -/
theorem t08ga_hmenu (p : Parameters) (hQ : 0 < Q p) :
    ∀ D E : Rule p, Canonical p D → PreStrong p D → Canonical p E → PreStrong p E →
      ∀ c : ℝ → ℝ, (∀ r, 0 ≤ c r) → I11RescalingProfile p E c →
      S08CollarGeodesicMenuInput p D c (t08gaPt₁ p D c) (t08gaPt₂ p D c) (t08gaU₁ p D c)
        (t08gaU₂ p D c) :=
  fun _ _ hD hDpre _ _ c _ _ => t08ga_collarGeodesicMenuInput p hQ hD hDpre c

end PositiveQMetric

#print axioms PositiveQMetric.t08ga_local
#print axioms PositiveQMetric.t08ga_prob
#print axioms PositiveQMetric.t08ga_localVertexShell_of_std
#print axioms PositiveQMetric.t08ga_localVertexShell
#print axioms PositiveQMetric.t08ga_collarGeodesicMenuInput
#print axioms PositiveQMetric.t08ga_hmenu
