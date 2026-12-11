import PositiveQMetric.Prelim.E24CappedMeasurable
import PositiveQMetric.S21.T21R2
import PositiveQMetric.S15.BridgedShellDensity

/-!
# T12-LS (1/4): a code-level all-arm event, its measurability, locality and scale invariance

Packet T12-LS (target `S15.I11LocalShellInput`, Lemma 12.9 in PR-SV-15's local form).

The literal all-arm event `S15.zShell` quantifies over all curves, so its measurability and its
locality are not visible. We sandwich it by a **code-level** event `CodeGood` about two distance
codes only:
* `gK = gIn f Kp`, the internal distance code of `f` on a compact set `Kp` (A.2's constrained speed
  infimum), which governs the arms (their uniform continuity `UCode` and their length `lenC`);
* `gW = gIn f W`, the internal distance code on the compact working set `W`, which governs the
  connections.

An arm is a curve code `P : C([0,1], Space d)` in the closed band `B_band I O` from `∂I` to `∂O`,
uniformly `gK`-continuous with finite `gK`-length. `CodeFail` asks for two arms and a level `t`
strictly between `C·(len P + len Q)` and every connection cost `gW (P u) (Q v)`.

* `t12ls_measurableSet_codeFail`: the failure set is Borel in (A.4 epigraph code, two curve codes).
* `t12ls_nullMeasurable_codeGood`: for a Borel rule, `{h | CodeGood (E h)}` is null-measurable (its
  complement is the preimage of an analytic projection; Lemma A.8).
* `t12ls_codeGood_congr`: `CodeGood` depends on `f` only through `gIn f Kp` and `gIn f W`.
* `t12ls_codeGoodG_scale`: multiplying both codes by `0 < c < ∞` does not change `CodeGood`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory LQGMetric.MetricGeometry
open scoped ENNReal NNReal

namespace PositiveQMetric.T12LS

open Assembly Interfaces

attribute [local instance] epigraphBorel

variable {d : ℕ}

/-- The internal distance code of `f` on `K` (A.2's constrained speed infimum). -/
def gIn (f : Space d → Space d → ℝ≥0∞) (K : Set (Space d)) : Space d → Space d → ℝ≥0∞ :=
  fun x y => Appendix.constrainedSpeedInf f K x y

theorem gIn_def (f : Space d → Space d → ℝ≥0∞) (K : Set (Space d)) (x y : Space d) :
    gIn f K x y = Appendix.constrainedSpeedInf f K x y := rfl

attribute [irreducible] gIn

/-- Uniform continuity of a curve code for a distance code, in countable form. -/
def UCode (g : Space d → Space d → ℝ≥0∞) (P : E24Curve d) : Prop :=
  ∀ k : ℕ, ∃ m : ℕ, ∀ τ τ' : Icc (0 : ℝ) 1, dist τ τ' ≤ ((m : ℝ) + 1)⁻¹ →
    g (P τ) (P τ') ≤ ((k : ℝ≥0∞) + 1)⁻¹

/-- The `g`-length of a curve code. -/
def lenC (g : Space d → Space d → ℝ≥0∞) (P : E24Curve d) : ℝ≥0∞ :=
  HigherDimLQGMetric.curveLengthWith g (IccExtend zero_le_one P) 0 1

/-- A code arm of the band `I ⊂ O`: in the closed band, from `∂I` to `∂O`, uniformly
`g`-continuous, of finite `g`-length. -/
def CodeArm (g : Space d → Space d → ℝ≥0∞) (I O : RationalCube d) (P : E24Curve d) : Prop :=
  (∀ τ, P τ ∈ S11.B_band I O) ∧
    ((P (e24p01 0) ∈ frontier I.openSet ∧ P (e24p01 1) ∈ frontier O.openSet) ∨
      (P (e24p01 1) ∈ frontier I.openSet ∧ P (e24p01 0) ∈ frontier O.openSet)) ∧
    UCode g P ∧ lenC g P < ∞

/-- A failing pair of code arms, for an arm code `gK` and a connection code `gW`. -/
def CodeFailG (gK gW : Space d → Space d → ℝ≥0∞) (I O : RationalCube d) (C : ℝ≥0)
    (P Q : E24Curve d) : Prop :=
  CodeArm gK I O P ∧ CodeArm gK I O Q ∧
    ∃ t : ℝ≥0∞, (C : ℝ≥0∞) * (lenC gK P + lenC gK Q) < t ∧
      ∀ u v : Icc (0 : ℝ) 1, t < gW (P u) (Q v)

/-- The code-level all-arm event for the codes `gK, gW`. -/
def CodeGoodG (gK gW : Space d → Space d → ℝ≥0∞) (I O : RationalCube d) (C : ℝ≥0) : Prop :=
  ∀ P Q : E24Curve d, ¬ CodeFailG gK gW I O C P Q

/-- The code-level all-arm event of a distance code `f`. -/
def CodeGood (f : Space d → Space d → ℝ≥0∞) (Kp W : Set (Space d)) (I O : RationalCube d)
    (C : ℝ≥0) : Prop :=
  CodeGoodG (gIn f Kp) (gIn f W) I O C

/-! ## Congruence and scale invariance -/

theorem t12ls_codeGood_congr {f f' : Space d → Space d → ℝ≥0∞} {Kp W : Set (Space d)}
    {I O : RationalCube d} {C : ℝ≥0} (hK : gIn f Kp = gIn f' Kp) (hW : gIn f W = gIn f' W) :
    CodeGood f Kp W I O C ↔ CodeGood f' Kp W I O C := by
  unfold CodeGood
  rw [hK, hW]

/-- `UCode` survives domination by a finite multiple. -/
theorem t12ls_uCode_of_le {g g' : Space d → Space d → ℝ≥0∞} {P : E24Curve d} {c : ℝ≥0∞}
    (hc : c ≠ ∞) (hle : ∀ x y, g' x y ≤ c * g x y) (hP : UCode g P) : UCode g' P := by
  intro k
  -- choose `k'` with `c * (k'+1)⁻¹ ≤ (k+1)⁻¹`
  have hpos : (0 : ℝ≥0∞) < ((k : ℝ≥0∞) + 1)⁻¹ := ENNReal.inv_pos.2 (by finiteness)
  obtain ⟨k', hk'⟩ : ∃ k' : ℕ, c * ((k' : ℝ≥0∞) + 1)⁻¹ ≤ ((k : ℝ≥0∞) + 1)⁻¹ := by
    by_cases hc0 : c = 0
    · exact ⟨0, by simp [hc0]⟩
    obtain ⟨n, hn⟩ := ENNReal.exists_inv_nat_lt (a := ((k : ℝ≥0∞) + 1)⁻¹ / c)
      (ENNReal.div_pos_iff.2 ⟨hpos.ne', hc⟩).ne'
    refine ⟨n, ?_⟩
    have h1 : ((n : ℝ≥0∞) + 1)⁻¹ ≤ (n : ℝ≥0∞)⁻¹ := ENNReal.inv_le_inv.2 le_self_add
    calc c * ((n : ℝ≥0∞) + 1)⁻¹ ≤ c * (((k : ℝ≥0∞) + 1)⁻¹ / c) := by
          gcongr; exact h1.trans hn.le
      _ = _ := ENNReal.mul_div_cancel hc0 hc
  obtain ⟨m, hm⟩ := hP k'
  exact ⟨m, fun τ τ' h => (hle _ _).trans ((by gcongr; exact hm τ τ' h :
    c * g (P τ) (P τ') ≤ c * ((k' : ℝ≥0∞) + 1)⁻¹).trans hk')⟩

/-- Scaling both codes by `0 < c < ∞` does not change `CodeGoodG`. -/
theorem t12ls_codeFailG_scale {gK gW : Space d → Space d → ℝ≥0∞} {I O : RationalCube d}
    {C : ℝ≥0} {c : ℝ≥0∞} (hc0 : c ≠ 0) (hc : c ≠ ∞) {P Q : E24Curve d}
    (h : CodeFailG gK gW I O C P Q) :
    CodeFailG (fun x y => c * gK x y) (fun x y => c * gW x y) I O C P Q := by
  obtain ⟨⟨hP1, hP2, hP4, hP5⟩, ⟨hQ1, hQ2, hQ4, hQ5⟩, t, ht, htW⟩ := h
  have hlen : ∀ R : E24Curve d, lenC (fun x y => c * gK x y) R = c * lenC gK R := fun R =>
    HigherDimLQGMetric.curveLengthWith_const_mul c
  have hU : ∀ R, UCode gK R → UCode (fun x y => c * gK x y) R := fun R hR =>
    t12ls_uCode_of_le hc (fun _ _ => le_rfl) hR
  refine ⟨⟨hP1, hP2, hU P hP4, by rw [hlen]; exact ENNReal.mul_lt_top hc.lt_top hP5⟩,
    ⟨hQ1, hQ2, hU Q hQ4, by rw [hlen]; exact ENNReal.mul_lt_top hc.lt_top hQ5⟩,
    c * t, ?_, fun u v => ENNReal.mul_lt_mul_right hc0 hc (htW u v)⟩
  rw [hlen, hlen, ← mul_add, mul_left_comm]
  exact ENNReal.mul_lt_mul_right hc0 hc ht

theorem t12ls_codeGoodG_scale {gK gW : Space d → Space d → ℝ≥0∞} {I O : RationalCube d}
    {C : ℝ≥0} {c : ℝ≥0∞} (hc0 : c ≠ 0) (hc : c ≠ ∞) :
    CodeGoodG (fun x y => c * gK x y) (fun x y => c * gW x y) I O C ↔ CodeGoodG gK gW I O C := by
  constructor
  · intro h P Q hf
    exact h P Q (t12ls_codeFailG_scale hc0 hc hf)
  · intro h P Q hf
    have hc0' : c⁻¹ ≠ 0 := ENNReal.inv_ne_zero.2 hc
    have hc' : c⁻¹ ≠ ∞ := ENNReal.inv_ne_top.2 hc0
    have h2 := t12ls_codeFailG_scale hc0' hc' hf
    have e : ∀ g : Space d → Space d → ℝ≥0∞, (fun x y => c⁻¹ * (c * g x y)) = g := by
      intro g; funext x y; rw [← mul_assoc, ENNReal.inv_mul_cancel hc0 hc, one_mul]
    rw [e gK, e gW] at h2
    exact h P Q h2

/-! ## Measurability -/

local instance t12lsCurveMeas : MeasurableSpace (E24Curve d) := borel _
local instance t12lsCurveBorel : BorelSpace (E24Curve d) := ⟨rfl⟩

/-- Code space: an A.4 epigraph code. -/
abbrev Code (d : ℕ) := Appendix.EpigraphFun (Space d × Space d)

/-- Two curve codes. -/
abbrev Data (d : ℕ) := E24Curve d × E24Curve d

theorem t12ls_isClosed_band (I O : RationalCube d) : IsClosed (S11.B_band I O) :=
  O.isCompact_closedSet.isClosed.sdiff I.isOpen

/-- The internal code of an A.4 code on a compact set is jointly lower semicontinuous. -/
theorem t12ls_lsc_gIn {K : Set (Space d)} (hK : IsCompact K) :
    LowerSemicontinuous (fun w : Code d × (Space d × Space d) =>
      gIn (fun u v => w.1 (u, v)) K w.2.1 w.2.2) := by
  have hev : LowerSemicontinuous (fun w : Code d × (Space d × Space d) => w.1 (w.2.1, w.2.2)) := by
    have hc : Continuous (fun w : Code d × (Space d × Space d) => (w.1, (w.2.1, w.2.2))) :=
      continuous_fst.prodMk ((continuous_fst.comp continuous_snd).prodMk
        (continuous_snd.comp continuous_snd))
    exact Appendix.EpigraphFun.lowerSemicontinuous_eval.comp hc
  have h := Appendix.lowerSemicontinuous_constrainedSpeedInf (fun (s : Code d) u v => s (u, v))
    hev hK
  simp only [gIn_def]
  exact h

/-- Composition form of `t12ls_lsc_gIn`. -/
theorem t12ls_lsc_gIn_comp {X : Type*} [TopologicalSpace X] {K : Set (Space d)}
    (hK : IsCompact K) {F : X → Code d} {A B : X → Space d} (hF : Continuous F)
    (hA : Continuous A) (hB : Continuous B) :
    LowerSemicontinuous (fun x => gIn (fun u v => F x (u, v)) K (A x) (B x)) :=
  (t12ls_lsc_gIn hK).comp (hF.prodMk (hA.prodMk hB))

/-- The `UCode` set is Borel. -/
theorem t12ls_measurableSet_uCode {K : Set (Space d)} (hK : IsCompact K)
    (sel : Data d → E24Curve d) (hsel : Continuous sel) :
    MeasurableSet {x : Code d × Data d | UCode (gIn (fun u v => x.1 (u, v)) K) (sel x.2)} := by
  have hset : {x : Code d × Data d | UCode (gIn (fun u v => x.1 (u, v)) K) (sel x.2)} =
      ⋂ k : ℕ, ⋃ m : ℕ, ⋂ τ : Icc (0 : ℝ) 1, ⋂ τ' : Icc (0 : ℝ) 1,
        {x : Code d × Data d | dist τ τ' ≤ ((m : ℝ) + 1)⁻¹ →
          gIn (fun u v => x.1 (u, v)) K (sel x.2 τ) (sel x.2 τ') ≤ ((k : ℝ≥0∞) + 1)⁻¹} := by
    ext x
    simp only [UCode, mem_ofPred_eq, mem_iInter, mem_iUnion]
  rw [hset]
  refine MeasurableSet.iInter fun k => MeasurableSet.iUnion fun m => ?_
  refine (isClosed_iInter fun τ => isClosed_iInter fun τ' => ?_).measurableSet
  by_cases hd : dist τ τ' ≤ ((m : ℝ) + 1)⁻¹
  · have hl : LowerSemicontinuous (fun x : Code d × Data d =>
        gIn (fun u v => x.1 (u, v)) K (sel x.2 τ) (sel x.2 τ')) :=
      t12ls_lsc_gIn_comp hK continuous_fst ((continuous_eval_const τ).comp (hsel.comp continuous_snd))
        ((continuous_eval_const τ').comp (hsel.comp continuous_snd))
    have hcl := e24_isClosed_lsc_le hl (continuous_const (y := ((k : ℝ≥0∞) + 1)⁻¹))
    convert hcl using 1
    ext x
    simp only [mem_ofPred_eq, hd, true_implies]
  · have he : {x : Code d × Data d | dist τ τ' ≤ ((m : ℝ) + 1)⁻¹ →
        gIn (fun u v => x.1 (u, v)) K (sel x.2 τ) (sel x.2 τ') ≤ ((k : ℝ≥0∞) + 1)⁻¹} = univ := by
      ext x; simp only [mem_ofPred_eq, hd, false_implies, mem_univ]
    rw [he]
    exact isClosed_univ

/-- The `lenC` map is measurable. -/
theorem t12ls_measurable_lenC {K : Set (Space d)} (hK : IsCompact K)
    (sel : Data d → E24Curve d) (hsel : Continuous sel) :
    Measurable (fun x : Code d × Data d => lenC (gIn (fun u v => x.1 (u, v)) K) (sel x.2)) := by
  have hL := t12ls_lsc_gIn hK
  have hDt : ∀ x : Code d × Data d, LowerSemicontinuous
      (fun xy : Space d × Space d => gIn (fun u v => x.1 (u, v)) K xy.1 xy.2) := fun x =>
    hL.comp (continuous_const.prodMk continuous_id)
  have hDm : Appendix.DistanceEvaluationMeasurable
      (fun x : Code d × Data d => gIn (fun u v => x.1 (u, v)) K) := by
    unfold Appendix.DistanceEvaluationMeasurable
    exact hL.measurable.comp (measurable_fst.fst.prodMk measurable_snd)
  exact Appendix.measurable_curveCode_length zero_le_one
    (fun x : Code d × Data d => gIn (fun u v => x.1 (u, v)) K) (fun x => sel x.2) hDt hDm
    (fun t => ((continuous_eval_const t).comp (hsel.comp continuous_snd)).measurable)

/-- **The failure set is Borel.** -/
theorem t12ls_measurableSet_codeFail {Kp W : Set (Space d)} (hKp : IsCompact Kp)
    (hW : IsCompact W) (I O : RationalCube d) (C : ℝ≥0) :
    MeasurableSet {x : Code d × Data d |
      CodeFailG (gIn (fun u v => x.1 (u, v)) Kp) (gIn (fun u v => x.1 (u, v)) W) I O C
        x.2.1 x.2.2} := by
  have hP : Continuous (fun y : Data d => y.1) := continuous_fst
  have hQ : Continuous (fun y : Data d => y.2) := continuous_snd
  have harm : ∀ (sel : Data d → E24Curve d), Continuous sel →
      MeasurableSet {x : Code d × Data d |
        CodeArm (gIn (fun u v => x.1 (u, v)) Kp) I O (sel x.2)} := by
    intro sel hsel
    have hs : Continuous (fun x : Code d × Data d => sel x.2) := hsel.comp continuous_snd
    simp only [CodeArm, ofPred_and]
    have hfr : ∀ τ : Icc (0 : ℝ) 1, ∀ R : RationalCube d,
        IsClosed {x : Code d × Data d | sel x.2 τ ∈ frontier R.openSet} := fun τ R =>
      isClosed_frontier.preimage ((continuous_eval_const τ).comp hs)
    refine MeasurableSet.inter ?_ (MeasurableSet.inter ?_
      (MeasurableSet.inter (t12ls_measurableSet_uCode hKp sel hsel) ?_))
    · simp only [ofPred_forall]
      exact (isClosed_iInter fun τ => (t12ls_isClosed_band I O).preimage
        ((continuous_eval_const τ).comp hs)).measurableSet
    · simp only [ofPred_or, ofPred_and]
      exact (((hfr _ I).inter (hfr _ O)).union ((hfr _ I).inter (hfr _ O))).measurableSet
    · exact measurableSet_lt (t12ls_measurable_lenC hKp sel hsel) measurable_const
  -- the level part, through rational levels
  have hlev : {x : Code d × Data d | ∃ t : ℝ≥0∞,
      (C : ℝ≥0∞) * (lenC (gIn (fun u v => x.1 (u, v)) Kp) x.2.1 +
        lenC (gIn (fun u v => x.1 (u, v)) Kp) x.2.2) < t ∧
      ∀ u v : Icc (0 : ℝ) 1, t < gIn (fun u v => x.1 (u, v)) W (x.2.1 u) (x.2.2 v)} =
      ⋃ q : ℚ, ({x : Code d × Data d |
        (C : ℝ≥0∞) * (lenC (gIn (fun u v => x.1 (u, v)) Kp) x.2.1 +
          lenC (gIn (fun u v => x.1 (u, v)) Kp) x.2.2) < ENNReal.ofReal q} ∩
        {x | ∀ uv ∈ (univ : Set (Icc (0 : ℝ) 1 × Icc (0 : ℝ) 1)),
          ENNReal.ofReal q < gIn (fun u v => x.1 (u, v)) W (x.2.1 uv.1) (x.2.2 uv.2)}) := by
    ext x
    simp only [mem_ofPred_eq, mem_iUnion, mem_inter_iff, mem_univ, true_implies, Prod.forall]
    constructor
    · rintro ⟨t, ht, htW⟩
      obtain ⟨q, -, hq1, hq2⟩ := ENNReal.lt_iff_exists_rat_btwn.1 ht
      refine ⟨q, ?_, fun u v => ?_⟩
      · rwa [ENNReal.ofReal]
      · exact (by rw [ENNReal.ofReal]; exact hq2.le : ENNReal.ofReal q ≤ t).trans_lt (htW u v)
    · rintro ⟨q, h1, h2⟩
      exact ⟨ENNReal.ofReal q, h1, h2⟩
  simp only [CodeFailG, ofPred_and]
  refine (harm _ hP).inter ((harm _ hQ).inter ?_)
  rw [hlev]
  refine MeasurableSet.iUnion fun q => MeasurableSet.inter ?_ ?_
  · exact measurableSet_lt (measurable_const.mul
      ((t12ls_measurable_lenC hKp _ hP).add (t12ls_measurable_lenC hKp _ hQ)))
      (measurable_const : Measurable fun _ : Code d × Data d => ENNReal.ofReal q)
  · have hLW := t12ls_lsc_gIn hW
    let O' := {w : (Code d × Data d) × (Icc (0 : ℝ) 1 × Icc (0 : ℝ) 1) |
      ENNReal.ofReal q < gIn (fun u v => w.1.1 (u, v)) W (w.1.2.1 w.2.1) (w.1.2.2 w.2.2)}
    have hO' : IsOpen O' := by
      have hc : Continuous (fun w : (Code d × Data d) × (Icc (0 : ℝ) 1 × Icc (0 : ℝ) 1) =>
          (w.1.1, (w.1.2.1 w.2.1, w.1.2.2 w.2.2))) :=
        (continuous_fst.comp continuous_fst).prodMk
          ((continuous_eval.comp ((continuous_fst.comp (continuous_snd.comp continuous_fst)).prodMk
            (continuous_fst.comp continuous_snd))).prodMk
          (continuous_eval.comp ((continuous_snd.comp (continuous_snd.comp continuous_fst)).prodMk
            (continuous_snd.comp continuous_snd))))
      have h := (e24_isClosed_lsc_le (hLW.comp hc) (continuous_const (y := ENNReal.ofReal q)))
      have h2 := h.isOpen_compl
      convert h2 using 1
      ext w
      simp only [O', mem_ofPred_eq, mem_compl_iff, not_le, Function.comp_apply]
    exact (t21r2_isOpen_forall_mem hO' isCompact_univ).measurableSet

/-- **The code-level all-arm event of a Borel rule is null-measurable** (Lemma A.8). -/
theorem t12ls_nullMeasurable_codeGood (p : Parameters) {E : Rule p} (hE : BorelRule E)
    {Kp W : Set (Space p.d)} (hKp : IsCompact Kp) (hW : IsCompact W) (I O : RationalCube p.d)
    (C : ℝ≥0) :
    NullMeasurableSet {h | CodeGood (fun x y => (E h).toExtMetric (x, y)) Kp W I O C}
      (i11Law p) := by
  let σ : Distribution p.d → Code p.d := fun h => epi (E h)
  have hσ : Measurable σ := hE
  set F := {x : Code p.d × Data p.d |
      CodeFailG (gIn (fun u v => x.1 (u, v)) Kp) (gIn (fun u v => x.1 (u, v)) W) I O C
        x.2.1 x.2.2} with hFdef
  have hF : MeasurableSet F := t12ls_measurableSet_codeFail hKp hW I O C
  have hpre : {h | CodeGood (fun x y => (E h).toExtMetric (x, y)) Kp W I O C} =
      σ ⁻¹' (Prod.fst '' F)ᶜ := by
    ext h
    simp only [mem_ofPred_eq, mem_preimage, mem_compl_iff, mem_image, hFdef, CodeGood,
      CodeGoodG, not_exists, not_and]
    constructor
    · rintro hg ⟨x, PQ⟩ hx hxh
      simp only at hxh
      subst hxh
      exact hg PQ.1 PQ.2 hx
    · intro hg P Q hf
      exact hg (σ h, (P, Q)) hf rfl
  rw [hpre]
  have hproj := ((Appendix.lemmaA8_borel_projection hF).2 ((i11Law p).map σ)
    inferInstance).2
  exact hproj.preimage (hσ.quasiMeasurePreserving (i11Law p))

end PositiveQMetric.T12LS

#print axioms PositiveQMetric.T12LS.t12ls_codeGoodG_scale
#print axioms PositiveQMetric.T12LS.t12ls_measurableSet_codeFail
#print axioms PositiveQMetric.T12LS.t12ls_nullMeasurable_codeGood
