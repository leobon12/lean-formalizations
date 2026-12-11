import PositiveQMetric.S08.GeodAttachGeom
import PositiveQMetric.S12.T12LSGeom
import PositiveQMetric.S11.LimitConnectors

/-!
# T08-GA (4a): the code-level vertex-attachment event (Proposition 11.2's attachment, retained)

The vertex half of the vertex shell, by T12-LS's code-level sandwich with one arm instead of two
(T12-LS proved the all-arm half, `T12LS.CodeGood`):

* `CodeFailV gK gW I O C v P`: a code arm `P` of the band `I ⊂ O` (for the arm code `gK`) and a
  level `t` strictly between `C·len P` and every connection cost `gW (P u) v` to the vertex `v`;
  `CodeGoodV`: no such arm.
* `t08ga_measurableSet_codeFailV`, `t08ga_nullMeasurable_codeGoodV`: Borel failure set,
  null-measurable event for a Borel rule (Lemma A.8's analytic projection).
* `t08ga_codeGoodV_scale`: invariance under scaling the metric.
* `T08GAActualAttach D I O W v C`: every finite arm of the band attaches to `v` inside `W` at cost
  `≤ C·len`; `t08ga_codeGoodV_of_attach` (actual attachment ⇒ code event) and
  `t08ga_vattach_of_codeGoodV` (code event ⇒ `S08GAVertexAttach` with constant `2C`).
* **`t08ga_retained_attach`**: Lemma 12.9's limit argument (`S11.retained_success_actual_connector`)
  for S11's prelimit **attachment** event with a one-point menu: if the prelimit attachment events
  of the narrower band hold eventually along an LSC-convergent sequence with full path recovery,
  the limit metric has the actual attachment property of the wider band.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory LQGMetric.MetricGeometry
open scoped ENNReal NNReal

namespace PositiveQMetric

open Assembly Interfaces T12LS

attribute [local instance] epigraphBorel

variable {d : ℕ}

/-! ### The code event -/

/-- A failing code arm for the vertex `v`. -/
def CodeFailV (gK gW : Space d → Space d → ℝ≥0∞) (I O : RationalCube d) (C : ℝ≥0) (v : Space d)
    (P : E24Curve d) : Prop :=
  CodeArm gK I O P ∧ ∃ t : ℝ≥0∞, (C : ℝ≥0∞) * lenC gK P < t ∧ ∀ u : Icc (0 : ℝ) 1, t < gW (P u) v

/-- The code-level vertex-attachment event for the codes `gK, gW`. -/
def CodeGoodVG (gK gW : Space d → Space d → ℝ≥0∞) (I O : RationalCube d) (C : ℝ≥0)
    (v : Space d) : Prop :=
  ∀ P : E24Curve d, ¬ CodeFailV gK gW I O C v P

/-- The code-level vertex-attachment event of a distance code `f`. -/
def CodeGoodV (f : Space d → Space d → ℝ≥0∞) (Kp W : Set (Space d)) (I O : RationalCube d)
    (C : ℝ≥0) (v : Space d) : Prop :=
  CodeGoodVG (gIn f Kp) (gIn f W) I O C v

theorem t08ga_codeFailV_scale {gK gW : Space d → Space d → ℝ≥0∞} {I O : RationalCube d}
    {C : ℝ≥0} {v : Space d} {c : ℝ≥0∞} (hc0 : c ≠ 0) (hc : c ≠ ∞) {P : E24Curve d}
    (h : CodeFailV gK gW I O C v P) :
    CodeFailV (fun x y => c * gK x y) (fun x y => c * gW x y) I O C v P := by
  obtain ⟨⟨hP1, hP2, hP4, hP5⟩, t, ht, htW⟩ := h
  have hlen : ∀ R : E24Curve d, lenC (fun x y => c * gK x y) R = c * lenC gK R := fun R =>
    HigherDimLQGMetric.curveLengthWith_const_mul c
  refine ⟨⟨hP1, hP2, t12ls_uCode_of_le hc (fun _ _ => le_rfl) hP4,
    by rw [hlen]; exact ENNReal.mul_lt_top hc.lt_top hP5⟩,
    c * t, ?_, fun u => ENNReal.mul_lt_mul_right hc0 hc (htW u)⟩
  rw [hlen, mul_left_comm]
  exact ENNReal.mul_lt_mul_right hc0 hc ht

theorem t08ga_codeGoodVG_scale {gK gW : Space d → Space d → ℝ≥0∞} {I O : RationalCube d}
    {C : ℝ≥0} {v : Space d} {c : ℝ≥0∞} (hc0 : c ≠ 0) (hc : c ≠ ∞) :
    CodeGoodVG (fun x y => c * gK x y) (fun x y => c * gW x y) I O C v ↔
      CodeGoodVG gK gW I O C v := by
  constructor
  · intro h P hf
    exact h P (t08ga_codeFailV_scale hc0 hc hf)
  · intro h P hf
    have hc0' : c⁻¹ ≠ 0 := ENNReal.inv_ne_zero.2 hc
    have hc' : c⁻¹ ≠ ∞ := ENNReal.inv_ne_top.2 hc0
    have h2 := t08ga_codeFailV_scale hc0' hc' hf
    have e : ∀ g : Space d → Space d → ℝ≥0∞, (fun x y => c⁻¹ * (c * g x y)) = g := by
      intro g; funext x y; rw [← mul_assoc, ENNReal.inv_mul_cancel hc0 hc, one_mul]
    rw [e gK, e gW] at h2
    exact h P h2

/-- Scaling the metric does not change the vertex code event. -/
theorem t08ga_codeGoodV_scale (D : ExtMetric (Space d)) (c : ℝ) (hc : 0 < c)
    (Kp W : Set (Space d)) (I O : RationalCube d) (C : ℝ≥0) (v : Space d) :
    CodeGoodV (fun u v => (D.scale c hc) (u, v)) Kp W I O C v ↔
      CodeGoodV (fun u v => D (u, v)) Kp W I O C v := by
  unfold CodeGoodV
  rw [t12ls_gIn_scale, t12ls_gIn_scale]
  exact t08ga_codeGoodVG_scale (ENNReal.ofReal_pos.2 hc).ne' ENNReal.ofReal_ne_top

/-! ### Measurability -/

local instance t08gaCurveMeas : MeasurableSpace (E24Curve d) := borel _
local instance t08gaCurveBorel : BorelSpace (E24Curve d) := ⟨rfl⟩

/-- **The vertex failure set is Borel** (in code and the first curve of a pair). -/
theorem t08ga_measurableSet_codeFailV {Kp W : Set (Space d)} (hKp : IsCompact Kp)
    (hW : IsCompact W) (I O : RationalCube d) (C : ℝ≥0) (v : Space d) :
    MeasurableSet {x : Code d × Data d |
      CodeFailV (gIn (fun u v => x.1 (u, v)) Kp) (gIn (fun u v => x.1 (u, v)) W) I O C v
        x.2.1} := by
  have hP : Continuous (fun y : Data d => y.1) := continuous_fst
  have harm : MeasurableSet {x : Code d × Data d |
      CodeArm (gIn (fun u v => x.1 (u, v)) Kp) I O x.2.1} := by
    have hs : Continuous (fun x : Code d × Data d => x.2.1) := hP.comp continuous_snd
    simp only [CodeArm, ofPred_and]
    have hfr : ∀ τ : Icc (0 : ℝ) 1, ∀ R : RationalCube d,
        IsClosed {x : Code d × Data d | x.2.1 τ ∈ frontier R.openSet} := fun τ R =>
      isClosed_frontier.preimage ((continuous_eval_const τ).comp hs)
    refine MeasurableSet.inter ?_ (MeasurableSet.inter ?_
      (MeasurableSet.inter (t12ls_measurableSet_uCode hKp (fun y : Data d => y.1) hP) ?_))
    · simp only [ofPred_forall]
      exact (isClosed_iInter fun τ => (t12ls_isClosed_band I O).preimage
        ((continuous_eval_const τ).comp hs)).measurableSet
    · simp only [ofPred_or, ofPred_and]
      exact (((hfr _ I).inter (hfr _ O)).union ((hfr _ I).inter (hfr _ O))).measurableSet
    · exact measurableSet_lt (t12ls_measurable_lenC hKp _ hP) measurable_const
  have hlev : {x : Code d × Data d | ∃ t : ℝ≥0∞,
      (C : ℝ≥0∞) * lenC (gIn (fun u v => x.1 (u, v)) Kp) x.2.1 < t ∧
      ∀ u : Icc (0 : ℝ) 1, t < gIn (fun u v => x.1 (u, v)) W (x.2.1 u) v} =
      ⋃ q : ℚ, ({x : Code d × Data d |
        (C : ℝ≥0∞) * lenC (gIn (fun u v => x.1 (u, v)) Kp) x.2.1 < ENNReal.ofReal q} ∩
        {x | ∀ u ∈ (univ : Set (Icc (0 : ℝ) 1)),
          ENNReal.ofReal q < gIn (fun u v => x.1 (u, v)) W (x.2.1 u) v}) := by
    ext x
    simp only [mem_ofPred_eq, mem_iUnion, mem_inter_iff, mem_univ, true_implies]
    constructor
    · rintro ⟨t, ht, htW⟩
      obtain ⟨q, -, hq1, hq2⟩ := ENNReal.lt_iff_exists_rat_btwn.1 ht
      refine ⟨q, ?_, fun u => ?_⟩
      · rwa [ENNReal.ofReal]
      · exact (by rw [ENNReal.ofReal]; exact hq2.le : ENNReal.ofReal q ≤ t).trans_lt (htW u)
    · rintro ⟨q, h1, h2⟩
      exact ⟨ENNReal.ofReal q, h1, h2⟩
  simp only [CodeFailV, ofPred_and]
  refine harm.inter ?_
  rw [hlev]
  refine MeasurableSet.iUnion fun q => MeasurableSet.inter ?_ ?_
  · exact measurableSet_lt (measurable_const.mul (t12ls_measurable_lenC hKp _ hP))
      (measurable_const : Measurable fun _ : Code d × Data d => ENNReal.ofReal q)
  · have hLW := t12ls_lsc_gIn hW
    let O' := {w : (Code d × Data d) × Icc (0 : ℝ) 1 |
      ENNReal.ofReal q < gIn (fun u v => w.1.1 (u, v)) W (w.1.2.1 w.2) v}
    have hO' : IsOpen O' := by
      have hc : Continuous (fun w : (Code d × Data d) × Icc (0 : ℝ) 1 =>
          (w.1.1, (w.1.2.1 w.2, v))) :=
        (continuous_fst.comp continuous_fst).prodMk
          ((continuous_eval.comp ((continuous_fst.comp (continuous_snd.comp continuous_fst)).prodMk
            continuous_snd)).prodMk continuous_const)
      have h := (e24_isClosed_lsc_le (hLW.comp hc) (continuous_const (y := ENNReal.ofReal q)))
      have h2 := h.isOpen_compl
      convert h2 using 1
      ext w
      simp only [O', mem_ofPred_eq, mem_compl_iff, not_le, Function.comp_apply]
    exact (t21r2_isOpen_forall_mem hO' isCompact_univ).measurableSet

/-- **The vertex code event of a Borel rule is null-measurable** (Lemma A.8). -/
theorem t08ga_nullMeasurable_codeGoodV (p : Parameters) {E : Rule p} (hE : BorelRule E)
    {Kp W : Set (Space p.d)} (hKp : IsCompact Kp) (hW : IsCompact W) (I O : RationalCube p.d)
    (C : ℝ≥0) (v : Space p.d) :
    NullMeasurableSet {h | CodeGoodV (fun x y => (E h).toExtMetric (x, y)) Kp W I O C v}
      (i11Law p) := by
  let σ : Distribution p.d → Code p.d := fun h => epi (E h)
  have hσ : Measurable σ := hE
  set F := {x : Code p.d × Data p.d |
      CodeFailV (gIn (fun u v => x.1 (u, v)) Kp) (gIn (fun u v => x.1 (u, v)) W) I O C v
        x.2.1} with hFdef
  have hF : MeasurableSet F := t08ga_measurableSet_codeFailV hKp hW I O C v
  have hpre : {h | CodeGoodV (fun x y => (E h).toExtMetric (x, y)) Kp W I O C v} =
      σ ⁻¹' (Prod.fst '' F)ᶜ := by
    ext h
    simp only [mem_ofPred_eq, mem_preimage, mem_compl_iff, mem_image, hFdef, CodeGoodV,
      CodeGoodVG, not_exists, not_and]
    constructor
    · rintro hg ⟨x, PQ⟩ hx hxh
      simp only at hxh
      subst hxh
      exact hg PQ.1 hx
    · intro hg P hf
      exact hg (σ h, (P, P)) hf rfl
  rw [hpre]
  have hproj := ((Appendix.lemmaA8_borel_projection hF).2 ((i11Law p).map σ)
    inferInstance).2
  exact hproj.preimage (hσ.quasiMeasurePreserving (i11Law p))

/-! ### The sandwich -/

/-- **Actual attachment**: every finite arm of the band `I ⊂ O` attaches to `v` inside `W` at cost
`≤ C·len`. -/
def T08GAActualAttach (D : ExtMetric (Space d)) (I O : RationalCube d) (W : Set (Space d))
    (v : Space d) (C0 : ℝ≥0) : Prop :=
  ∀ (P : ℝ → Space d) (a b : ℝ), S11.B_IsArm D I O P a b →
    ∃ s ∈ Icc a b, ∃ γ : Path (D.pt (P s)) (D.pt v),
      (∀ u, D.val (γ u) ∈ W) ∧ pathLength γ ≤ (C0 : ℝ≥0∞) * D.len P a b

/-- **Actual attachment gives the code event.** -/
theorem t08ga_codeGoodV_of_attach (D : ExtMetric (Space d)) {Kp W : Set (Space d)}
    {I O : RationalCube d} {C : ℝ≥0} {v : Space d} (h : T08GAActualAttach D I O W v C) :
    CodeGoodV (fun u v => D (u, v)) Kp W I O C v := by
  rintro P ⟨hPa, t₀, ht, htW⟩
  have harm : S11.B_IsArm D I O (IccExtend zero_le_one P) 0 1 ∧
      D.len (IccExtend zero_le_one P) 0 1 ≤ lenC (gIn (fun u v => D (u, v)) Kp) P := by
    obtain ⟨hb, he, hu, hl⟩ := hPa
    have hlen : D.len (IccExtend zero_le_one P) 0 1 ≤ lenC (gIn (fun u v => D (u, v)) Kp) P := by
      rw [← e24_curveLengthWith_eq_len]
      exact HigherDimLQGMetric.curveLengthWith_mono fun u v _ _ _ => t12ls_le_gIn D Kp _ _
    refine ⟨⟨⟨zero_le_one, ?_⟩, hlen.trans_lt hl, fun x _ => hb _, he⟩, hlen⟩
    exact ((t12ls_continuous_of_uCode D (t12ls_le_gIn D Kp) hu).comp
      continuous_projIcc).continuousOn
  obtain ⟨hParm, hPlen⟩ := harm
  obtain ⟨σ, -, γ, hγW, hγlen⟩ := h _ 0 1 hParm
  have h1 : gIn (fun u v => D (u, v)) W (IccExtend zero_le_one P σ) v ≤
      LQGMetric.MetricGeometry.pathLength γ := by
    rw [t12ls_gIn_eq]
    exact internalEDist_le_pathLength γ fun u => ⟨D.val (γ u), hγW u, rfl⟩
  have h2 : LQGMetric.MetricGeometry.pathLength γ ≤
      (C : ℝ≥0∞) * lenC (gIn (fun u v => D (u, v)) Kp) P :=
    hγlen.trans (by gcongr)
  have h3 := htW (projIcc 0 1 zero_le_one σ)
  exact absurd ((h3.trans_le (h1.trans h2)).trans ht) (lt_irrefl _)

/-- **The vertex code event gives the vertex attachment with constant `2C`.** -/
theorem t08ga_vattach_of_codeGoodV (D : ExtMetric (Space d)) {W hole outer K : Set (Space d)}
    {I O : RationalCube d} {C : ℝ≥0} {v : Space d} (hC : 0 < C)
    (hIO : closure I.openSet ⊆ O.openSet) (hband : S11.B_band I O ⊆ W) (hWK : W ⊆ K)
    (hhole : hole ⊆ I.openSet) (houter : O.openSet ⊆ outer) (hvW : v ∈ W)
    (hG : CodeGoodV (fun u v => D (u, v)) W W I O C v) :
    S08GAVertexAttach D hole outer K v (2 * (C : ℝ)) := by
  refine ⟨hWK hvW, fun P a b hP hPc hPf _ hPa hPb => ?_⟩
  obtain ⟨s, t, has, hst, htb, hParm⟩ := S11.B_extract_arm D hP hPc hPf I O hIO
    (left_mem_Icc.2 hP.1) (right_mem_Icc.2 hP.1) (hhole hPa) (fun h => hPb (houter h))
  have hPc' : ContinuousOn P (Icc s t) := hPc.mono (Icc_subset_Icc has htb)
  obtain ⟨hPcode, hPlen⟩ := t12ls_codeArm_affCode D hband hPc' hst hParm
  have hpos : 0 < D.len P a b := by
    refine lt_of_lt_of_le ?_ (D.le_len P hP.1)
    refine pos_iff_ne_zero.2 fun h0 => ?_
    rw [D.eq_zero_iff] at h0
    exact hPb (houter (h0 ▸ hIO (subset_closure (hhole hPa))))
  set S := D.len P a b with hS
  have hS0 : S ≠ 0 := pos_iff_ne_zero.1 hpos
  have hStop : S ≠ ∞ := hPf.ne
  have hcode_le : lenC (gIn (fun u v => D (u, v)) W) (affCode P s t hPc' hst) ≤ S :=
    hPlen.trans (curveLength_mono _ has htb)
  have hC0 : (C : ℝ≥0∞) ≠ 0 := by exact_mod_cast hC.ne'
  have hCS : (C : ℝ≥0∞) * S < 2 * (C : ℝ≥0∞) * S := by
    rw [two_mul, add_mul]
    exact ENNReal.lt_add_right (ENNReal.mul_ne_top ENNReal.coe_ne_top hStop)
      (mul_ne_zero hC0 hS0)
  obtain ⟨t₀, ht₀, ht₀'⟩ := exists_between
    ((by gcongr : (C : ℝ≥0∞) * lenC (gIn (fun u v => D (u, v)) W) (affCode P s t hPc' hst) ≤
      (C : ℝ≥0∞) * S).trans_lt hCS)
  have hnot : ¬ ∀ u : Icc (0 : ℝ) 1, t₀ < gIn (fun u v => D (u, v)) W
      (affCode P s t hPc' hst u) v := fun hall => hG _ ⟨hPcode, t₀, ht₀, hall⟩
  simp only [not_forall, not_lt] at hnot
  obtain ⟨u, hu⟩ := hnot
  have hσ := t12ls_aff_mem hst u
  have hPW : P (s + (t - s) * (u : ℝ)) ∈ W := hband (hParm.2.2.1 hσ)
  have hB : D.internal W (⟨_, hPW⟩, ⟨v, hvW⟩) < ENNReal.ofReal (2 * (C : ℝ)) * S := by
    have e : ENNReal.ofReal (2 * (C : ℝ)) = 2 * (C : ℝ≥0∞) := by
      rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat, ENNReal.ofReal_coe_nnreal]
    rw [e]
    refine lt_of_le_of_lt ?_ ht₀'
    refine le_trans (le_of_eq ?_) hu
    rw [affCode_apply, t12ls_gIn_eq]
    rfl
  obtain ⟨γ, e₁, f₁, hγ, hγW, hγ1, hγ2, hγlen⟩ := exists_constrained_curve_lt D W _ hB
  exact ⟨_, Icc_subset_Icc has htb hσ, γ, e₁, f₁, hγ, fun x hx => hWK (hγW hx), hγ1, hγ2,
    hγlen.le⟩

/-! ### The limit argument for the attachment event -/

/-- **Lemma 12.9's limit argument for the prelimit attachment event with a one-point menu**
(`S11.retained_success_actual_connector` with the second arm replaced by the menu point). -/
theorem t08ga_retained_attach (D : LSCMetric (Space d)) (Dn : ℕ → ExtMetric (Space d))
    (hD : SupercriticalLQGUniqueness.LSCTendsto
      (fun n p => (Dn n p : EReal)) (fun p => (D p : EReal)))
    (hval : ∀ n, Continuous (Dn n).val)
    (hbounded : ∀ x : Space d, Bornology.IsBounded {y : Space d | D (y, x) ≤ 1})
    (hrec : S11.B_FinitePathRecoveryInput D.toExtMetric Dn)
    (inner0 outer0 inner1 outer1 : RationalCube d) (work : Set (Space d)) (q₀ : Fin d → ℚ)
    (C0 : ℝ≥0) (hwork : IsCompact work)
    (h10 : closure inner1.openSet ⊆ inner0.openSet)
    (h00 : closure inner0.openSet ⊆ outer0.openSet)
    (h01 : closure outer0.openSet ⊆ outer1.openSet)
    (hAtt : ∀ᶠ n in atTop, S11PrelimitAttachmentEvent (Dn n) inner0 outer0 work {q₀} C0) :
    T08GAActualAttach D.toExtMetric inner1 outer1 work (HigherDimLFPP.ratPt q₀) C0 := by
  classical
  intro P a b hPa
  obtain ⟨uP, huP, vP, hvP, hPu, hPv⟩ := hPa.exists_ends
  have hPe : ContinuousOn P (Icc a b) := D.finite_path_euclidean_continuous hbounded hPa.1
  obtain ⟨Pn, hPall, hPunif, hPlen, -, -⟩ := hrec P a b hPa.1 hPa.2.1 univ isOpen_univ
    (mapsTo_univ _ _)
  have hin (z : Space d) (hz : z ∈ frontier inner1.openSet) : z ∈ inner0.openSet :=
    h10 (frontier_subset_closure hz)
  have hout (z : Space d) (hz : z ∈ frontier outer1.openSet) :
      z ∉ closure outer0.openSet := fun h => by
    have hz' := hz
    rw [outer1.isOpen.frontier_eq] at hz'
    exact hz'.2 (h01 h)
  have hev : ∀ᶠ n in atTop, Pn n uP ∈ inner0.openSet ∧
      Pn n vP ∉ closure outer0.openSet ∧
      S11PrelimitAttachmentEvent (Dn n) inner0 outer0 work {q₀} C0 := by
    filter_upwards [(hPunif.tendsto_at huP).eventually (inner0.isOpen.mem_nhds (hin _ hPu)),
      (hPunif.tendsto_at hvP).eventually (isClosed_closure.isOpen_compl.mem_nhds (hout _ hPv)),
      hAtt] with n h1 h2 h5
    exact ⟨h1, h2, h5⟩
  let cn : ℕ → ℝ≥0∞ := fun n => (C0 : ℝ≥0∞) * (Dn n).len (Pn n) a b +
    ENNReal.ofReal (1 / ((n : ℝ) + 1))
  let cl : ℝ≥0∞ := (C0 : ℝ≥0∞) * D.toExtMetric.len P a b
  have hzero : Tendsto (fun n : ℕ => ENNReal.ofReal (1 / ((n : ℝ) + 1))) atTop (𝓝 0) := by
    rw [← ENNReal.ofReal_zero]
    exact ENNReal.tendsto_ofReal tendsto_one_div_add_atTop_nhds_zero_nat
  have hcn : Tendsto cn atTop (𝓝 (cl + 0)) :=
    (ENNReal.Tendsto.const_mul hPlen (Or.inr ENNReal.coe_ne_top)).add hzero
  rw [add_zero] at hcn
  have hclfin : cl ≠ ∞ := ENNReal.mul_ne_top ENNReal.coe_ne_top hPa.2.1.ne
  let Cb : ℝ≥0 := (cl + 1).toNNReal
  have hcnb : ∀ᶠ n in atTop, cn n ≤ Cb := by
    filter_upwards [hcn.eventually (gt_mem_nhds (ENNReal.lt_add_right hclfin one_ne_zero))]
      with n hn
    rw [ENNReal.coe_toNNReal (ENNReal.add_ne_top.mpr ⟨hclfin, ENNReal.one_ne_top⟩)]
    exact hn.le
  have hstep : ∀ᶠ n in atTop, cn n ≤ Cb ∧ ∃ σ ∈ Icc a b,
      S11.NetworkConnection (Dn n) work (Pn n σ) (HigherDimLFPP.ratPt q₀) (cn n) := by
    filter_upwards [hev, hcnb] with n hn hb
    refine ⟨hb, ?_⟩
    obtain ⟨h1, h2, h5⟩ := hn
    obtain ⟨hPc, hPf, -⟩ := hPall n
    obtain ⟨s, t, has, hst, htb, harmP⟩ := S11.B_extract_arm (Dn n) hPc
      ((hval n).comp_continuousOn hPc.2) hPf inner0 outer0 h00 huP hvP h1
      (fun h => h2 (subset_closure h))
    obtain ⟨σ, hσ, q, hq, γ, hγK, hγ⟩ := h5 (Pn n) s t harmP _
      (by positivity : (0 : ℝ) < 1 / ((n : ℝ) + 1))
    rw [Finset.mem_singleton] at hq
    subst hq
    refine ⟨σ, ⟨has.trans hσ.1, hσ.2.trans htb⟩, γ, hγK, hγ.trans ?_⟩
    show _ ≤ (C0 : ℝ≥0∞) * (Dn n).len (Pn n) a b + ENNReal.ofReal (1 / ((n : ℝ) + 1))
    gcongr
    exact curveLength_mono _ has htb
  obtain ⟨N0, hN0⟩ := eventually_atTop.mp hstep
  choose hbound σ hσ hnet using fun k => hN0 (k + N0) (Nat.le_add_left _ _)
  obtain ⟨σs, hσs, ψ, hψ, hconv⟩ := isCompact_Icc.tendsto_subseq (x := fun k => σ k)
    (fun k => hσ k)
  let m : ℕ → ℕ := fun k => ψ k + N0
  have hm : StrictMono m := fun i j hij => Nat.add_lt_add_right (hψ hij) N0
  have hPm : TendstoUniformlyOn (fun k => Pn (m k)) P atTop (Icc a b) := fun u hu =>
    hm.tendsto_atTop.eventually (hPunif u hu)
  have hx : Tendsto (fun k => Pn (m k) (σ (ψ k))) atTop (𝓝 (P σs)) :=
    hPm.tendsto_comp (hPe σs hσs)
      (tendsto_nhdsWithin_iff.mpr ⟨hconv, Eventually.of_forall fun k => hσ (ψ k)⟩)
  obtain ⟨γ, hγK, hγlen⟩ := S11.B_networkConnection_limit D (fun k => Dn (m k))
    (hD.comp_strictMono hm) (fun k => hval (m k)) hwork hx
    (tendsto_const_nhds (x := HigherDimLFPP.ratPt q₀))
    (hcn.comp hm.tendsto_atTop) Cb (fun k => hbound (ψ k)) (fun k => hnet (ψ k))
  exact ⟨σs, hσs, γ, hγK, hγlen⟩

end PositiveQMetric

#print axioms PositiveQMetric.t08ga_nullMeasurable_codeGoodV
#print axioms PositiveQMetric.t08ga_codeGoodV_of_attach
#print axioms PositiveQMetric.t08ga_vattach_of_codeGoodV
#print axioms PositiveQMetric.t08ga_retained_attach
