import PositiveQMetric.S20.S20CoreCatalog
import PositiveQMetric.S20.S20cBallMarksSel
import PositiveQMetric.S20.S20cBallMarksRel

/-!
# S20c-BallMarks (3/3): protected marks in prescribed balls as local Borel choices

Target: `S20cBallMarksInput p` (`S20/S20CoreCatalog.lean`), the residual of piece 2 of Lemma
13.39's construction core (S20-CoreSplit). Paper: Lemma 13.39's proof, text 4747–4750 ("Amplify
local marked configurations in every catalog box as in Lemma 13.28, with total failure as small as
desired") and 4770–4772 ("Mark curves can be retained by a universally measurable selector … take
a Borel version of this selector").

**Verdict: PROVED** (`s20cBallMarksInput_holds`), standard axioms only.

Route:
1. For each prescribed ball choose a rational centre and a scale cap so that the transported
   template's buffer at every trial scale, and the catalog ball of the amplification, lie in the
   ball (`s20cb_buffer_subset_ball`, `s20cb_catalogBall_subset`).
2. Amplification: route A's `s20l_marks_catalog` gives finitely many trials `i ≤ I` and one event
   of the field modulo constants on the union of catalog balls, of failure `≤ ε`, on which every
   ball has a template success; it is completed-local at `ann 0 a' b'` with `V = Ω`
   (`t20b_fiber_const_of_restrictionSigma`).
3. Slots: (ball, trial). For each slot the Borel relation `S20cbRel` is selected on the
   recentred local field `DistOn Ω` (`s20cb_local_selection`), over a Borel conull set `G'` of
   fields on which the unit sphere average vanishes, both rules satisfy their locality identity on
   `Ω`, and the competitor is a length metric with ambient-continuous points.
4. `ok g j` := the recentred local field lies in the selector's domain `P j`, and the selected code
   is a protected mark for `g`. On `G'` the second clause follows from the first
   (`s20cb_isMark_of_rel`, transfer from a field of the same fibre), so `ok` is local; the marks
   are functions of the recentred local field by construction; Borel versions come from the Borel
   version of the selector and of `P j`.
5. On the amplification event and `G'`, a template success at slot `j` gives an admissible code
   (`s20cb_rel_nonempty`), hence `ok g j`; the selected curve lies in the slot's buffer, inside the
   ball.

See `planning/reports/S20c-BallMarks.md`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal NNReal
open LQGMetric.MetricGeometry

namespace PositiveQMetric

open Assembly Interfaces HigherDimLQGMetric

variable {p : Parameters}

attribute [local instance] s20cbLSCSC s20cbMS s20cbBS s20cbPS

/-! ### Geometry of the slots -/

theorem s20cb_scale_le (L m i : ℕ) : (s20lScale L m i).1 ≤ 1 / ((m : ℝ) + 1) := by
  change 1 / ((m : ℝ) + 1) * (1 / 2 : ℝ) ^ (L * i) ≤ 1 / ((m : ℝ) + 1)
  have h1 : (1 / 2 : ℝ) ^ (L * i) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have h2 : (0 : ℝ) ≤ 1 / ((m : ℝ) + 1) := by positivity
  nlinarith

theorem s20cb_exists_rat_scale {d : ℕ} (x : Space d) {ρ : ℝ} (hρ : 0 < ρ) (M : ℝ) :
    ∃ (y : Fin d → ℚ) (m : ℕ), dist (HigherDimLFPP.ratPt y) x < ρ / 2 ∧
      M / ((m : ℝ) + 1) < ρ / 2 := by
  obtain ⟨y, hy⟩ : ∃ y, HigherDimLFPP.ratPt y ∈ Metric.ball x (ρ / 2) :=
    HigherDimLFPP.denseRange_ratPt.exists_mem_open Metric.isOpen_ball
      ⟨x, Metric.mem_ball_self (by linarith)⟩
  obtain ⟨m, hm⟩ := exists_nat_gt (2 * |M| / ρ)
  refine ⟨y, m, hy, ?_⟩
  have hm1 : (0 : ℝ) < m + 1 := by positivity
  rw [div_lt_iff₀ hm1]
  have h2 : 2 * |M| / ρ < m + 1 := by linarith
  rw [div_lt_iff₀ hρ] at h2
  nlinarith [le_abs_self M]

/-- The buffer of the template transported to a catalog scale lies in the prescribed ball. -/
theorem s20cb_buffer_subset_ball {d : ℕ} {x c x₀ : Space d} {ρ ρin ρout b₀ : ℝ}
    (hρout : 0 ≤ ρout) (hb₀ : 0 ≤ b₀) (y : Fin d → ℚ) (m L i : ℕ)
    (hy : dist (HigherDimLFPP.ratPt y) x < ρ / 2)
    (hm : (2 * Real.sqrt d * ρout + ‖c - x₀‖ + b₀) / ((m : ℝ) + 1) < ρ / 2) :
    s21Ann (s21Dilation (s20lScale L m i) (HigherDimLFPP.ratPt y - (s20lScale L m i).1 • x₀) c)
        ((s20lScale L m i).1 * ρin / 2) (2 * ((s20lScale L m i).1 * ρout)) ⊆
      Metric.ball x ρ := by
  intro w hw
  set r := (s20lScale L m i).1 with hr
  have hr0 : 0 < r := (s20lScale L m i).2
  have hrle : r ≤ 1 / ((m : ℝ) + 1) := s20cb_scale_le L m i
  set C := s21Dilation (s20lScale L m i) (HigherDimLFPP.ratPt y - r • x₀) c with hC
  have hCeq : C - HigherDimLFPP.ratPt y = r • (c - x₀) := by
    rw [hC]; simp only [s21Dilation, Equiv.coe_fn_mk, smul_sub]; abel
  have h1 : ‖w - C‖ ≤ Real.sqrt d * (2 * (r * ρout)) :=
    (norm_le_sqrt_mul_cubicalRadius _).trans
      (mul_le_mul_of_nonneg_left hw.2 (Real.sqrt_nonneg _))
  have h2 : ‖C - HigherDimLFPP.ratPt y‖ = r * ‖c - x₀‖ := by
    rw [hCeq, norm_smul, Real.norm_eq_abs, abs_of_pos hr0]
  have hM0 : 0 ≤ 2 * Real.sqrt d * ρout + ‖c - x₀‖ := by positivity
  have h3 : r * (2 * Real.sqrt d * ρout + ‖c - x₀‖) ≤
      (2 * Real.sqrt d * ρout + ‖c - x₀‖ + b₀) / ((m : ℝ) + 1) := by
    rw [le_div_iff₀ (by positivity)]
    have h4 : r * ((m : ℝ) + 1) ≤ 1 := by
      rw [le_div_iff₀ (by positivity)] at hrle; linarith
    nlinarith
  rw [Metric.mem_ball]
  calc dist w x ≤ dist w C + dist C (HigherDimLFPP.ratPt y) + dist (HigherDimLFPP.ratPt y) x :=
        dist_triangle4 _ _ _ _
    _ = ‖w - C‖ + ‖C - HigherDimLFPP.ratPt y‖ + dist (HigherDimLFPP.ratPt y) x := by
        rw [dist_eq_norm, dist_eq_norm]
    _ < ρ := by rw [h2]; nlinarith

/-- The catalog ball of the amplification lies in the prescribed ball. -/
theorem s20cb_catalogBall_subset {d : ℕ} {x c x₀ : Space d} {ρ ρout b₀ : ℝ}
    (hρout : 0 ≤ ρout) (y : Fin d → ℚ) (m : ℕ)
    (hy : dist (HigherDimLFPP.ratPt y) x < ρ / 2)
    (hm : (2 * Real.sqrt d * ρout + ‖c - x₀‖ + b₀) / ((m : ℝ) + 1) < ρ / 2) :
    Metric.ball (HigherDimLFPP.ratPt y) (b₀ / ((m : ℝ) + 1)) ⊆ Metric.ball x ρ := by
  intro w hw
  have hM0 : 0 ≤ 2 * Real.sqrt d * ρout + ‖c - x₀‖ := by positivity
  have h1 : b₀ / ((m : ℝ) + 1) ≤ (2 * Real.sqrt d * ρout + ‖c - x₀‖ + b₀) / ((m : ℝ) + 1) :=
    div_le_div_of_nonneg_right (by linarith) (by positivity)
  rw [Metric.mem_ball] at hw ⊢
  calc dist w x ≤ dist w (HigherDimLFPP.ratPt y) + dist (HigherDimLFPP.ratPt y) x :=
        dist_triangle _ _ _
    _ < ρ := by linarith

theorem s20cb_dilation_openAnn {d : ℕ} (r : Scale) (z : Space d) {q c : Space d} {ρin ρout : ℝ}
    (hq : q ∈ s21OpenAnn c ρin ρout) :
    s21Dilation r z q ∈ s21OpenAnn (s21Dilation r z c) (r.1 * ρin) (r.1 * ρout) := by
  have h := s21_dilation_sub r z q c
  simp only [s21OpenAnn, mem_ofPred_eq] at hq ⊢
  rw [h, s21_cubicalRadius_smul r.2]
  exact ⟨mul_lt_mul_of_pos_left hq.1 r.2, mul_lt_mul_of_pos_left hq.2 r.2⟩

/-! ### The assembly -/

/-- **S20c-BallMarks: protected marks in prescribed balls, as local Borel choices (PROVED).** -/
theorem s20cBallMarksInput_holds (p : Parameters) : S20cBallMarksInput p := by
  intro Ecan hCan hE hNorm Dcomp hD q₁ q₂ c c'' a ρin ρout x₀ a₀ b₀ L hM c₀ hc₀ a' b' Ω hΩ
    hΩann S hS ε hε
  classical
  have hd2 : 2 ≤ p.d := le_trans (by norm_num) p.dimension
  obtain ⟨hprob, hnorm, hplus⟩ := s21_normLGFLaw_isLGFPlusCont hd2
  have := hprob
  set μ := normLGFLaw p.d with hμ
  let V : TopologicalSpace.Opens (Space p.d) := ⟨Ω, hΩ⟩
  have hρout : 0 ≤ ρout := (hM.ρin_pos.trans hM.ρ_lt).le
  have hb₀ : 0 ≤ b₀ := (hM.a₀_pos.trans hM.a₀_lt).le
  -- rational centres and scale caps inside the prescribed balls
  set M₀ : ℝ := 2 * Real.sqrt p.d * ρout + ‖c - x₀‖ + b₀ with hM₀
  have hgeo : ∀ q : Space p.d × ℝ, ∃ y : (Fin p.d → ℚ) × ℕ, q ∈ S →
      dist (HigherDimLFPP.ratPt y.1) q.1 < q.2 / 2 ∧ M₀ / ((y.2 : ℝ) + 1) < q.2 / 2 := by
    intro q
    by_cases hq : q ∈ S
    · obtain ⟨y, m, h1, h2⟩ := s20cb_exists_rat_scale q.1 (hS q hq).1 M₀
      exact ⟨(y, m), fun _ => ⟨h1, h2⟩⟩
    · exact ⟨(0, 0), fun h => absurd h hq⟩
  choose κ hκ using hgeo
  -- amplification (route A)
  obtain ⟨I, F, hFm, hFε, hFae⟩ := s20l_marks_catalog hM (S.image κ) hε
  -- the slots
  let ι := {q // q ∈ S} × Fin (I + 1)
  let rr : ι → Scale := fun j => s20lScale L (κ j.1.1).2 j.2
  let zz : ι → Space p.d := fun j => HigherDimLFPP.ratPt (κ j.1.1).1 - (rr j).1 • x₀
  let Q1 : ι → Space p.d := fun j => s21Dilation (rr j) (zz j) q₁
  let Q2 : ι → Space p.d := fun j => s21Dilation (rr j) (zz j) q₂
  let CC : ι → Space p.d := fun j => s21Dilation (rr j) (zz j) c
  let R : ι → Set (Distribution p.d × (C(unitInterval, Space p.d) × ℝ × ℝ × ℝ)) := fun j =>
    S20cbRel Ecan Dcomp (Q1 j) (Q2 j) (CC j) ((rr j).1 * ρin) ((rr j).1 * ρout) c₀
  have hKball : ∀ j : ι, s21Ann (CC j) ((rr j).1 * ρin / 2) (2 * ((rr j).1 * ρout)) ⊆
      Metric.closedBall j.1.1.1 j.1.1.2 := fun j =>
    (s20cb_buffer_subset_ball hρout hb₀ (κ j.1.1).1 (κ j.1.1).2 L j.2 (hκ j.1.1 j.1.2).1
      (hκ j.1.1 j.1.2).2).trans Metric.ball_subset_closedBall
  have hKΩ : ∀ j : ι, s21Ann (CC j) ((rr j).1 * ρin / 2) (2 * ((rr j).1 * ρout)) ⊆ Ω :=
    fun j => (hKball j).trans (hS j.1.1 j.1.2).2
  have hρj : ∀ j : ι, 0 < (rr j).1 * ρin := fun j => mul_pos (rr j).2 hM.ρin_pos
  -- the good fields
  obtain ⟨FE, -, hFE⟩ := hE.2.1.locality μ id hplus V
  obtain ⟨FD, -, hFD⟩ := hD.2.1.locality μ id hplus V
  have hlenD := hD.2.1.length μ id hplus
  have hvalD := s21_continuous_val_ae p Dcomp hD μ id hnorm
  let Good0 : Distribution p.d → Prop := fun g => sphereAvg g 1 0 = 0 ∧
    (∀ z : V × V, internal (Ecan g) V z.1 z.2 = FE (restrictTo V g) z) ∧
    (∀ z : V × V, internal (Dcomp g) V z.1 z.2 = FD (restrictTo V g) z) ∧
    (Dcomp g).toExtMetric.IsLength ∧ Continuous (Dcomp g).toExtMetric.val
  have hGood0 : ∀ᵐ g ∂μ, Good0 g := by
    filter_upwards [hnorm.2, hFE, hFD, hlenD, hvalD] with g h1 h2 h3 h4 h5
    exact ⟨h1, h2, h3, h4, h5⟩
  set G' : Set (Distribution p.d) := (toMeasurable μ {g | ¬ Good0 g})ᶜ with hG'
  have hG'm : MeasurableSet G' := (measurableSet_toMeasurable _ _).compl
  have hG'sub : ∀ g ∈ G', Good0 g := fun g hg => by
    by_contra hc
    exact hg (subset_toMeasurable _ _ hc)
  have hG'ae : ∀ᵐ g ∂μ, g ∈ G' := by
    have h0 : μ {g | ¬ Good0 g} = 0 := ae_iff.mp hGood0
    rw [ae_iff]
    have : {g | ¬ g ∈ G'} = toMeasurable μ {g | ¬ Good0 g} := by
      ext g; simp [hG']
    rw [this, measure_toMeasurable, h0]
  have hsame : ∀ g g', g ∈ G' → g' ∈ G' → e24Recentered V 0 1 g = e24Recentered V 0 1 g' →
      E24SameInternal (Ecan g').toExtMetric (Ecan g).toExtMetric V ∧
        E24SameInternal (Dcomp g').toExtMetric (Dcomp g).toExtMetric V := by
    intro g g' hg hg' hrec
    have hres : restrictTo V g' = restrictTo V g := by
      have h0 := hrec.symm
      simp only [e24Recentered, (hG'sub g hg).1, (hG'sub g' hg').1, neg_zero,
        addConst_zero] at h0
      exact h0
    exact ⟨s20l_sameInternal p Ecan V FE (hG'sub g' hg').2.1 (hG'sub g hg).2.1 hres,
      s20l_sameInternal p Dcomp V FD (hG'sub g' hg').2.2.1 (hG'sub g hg).2.2.1 hres⟩
  -- the local A.8 selections, one per slot
  have hsel := fun j : ι => s20cb_local_selection V
    (s20cb_measurableSet_rel hE.2.1.borel hD.2.1.borel (Q1 j) (Q2 j) (CC j) ((rr j).1 * ρin)
      ((rr j).1 * ρout) c₀) hG'm
  choose f f' P B hf' hB hP1 hP2 hae using hsel
  have hvalid : ∀ (j : ι) (g : Distribution p.d), g ∈ G' → e24Recentered V 0 1 g ∈ P j →
      S20cIsMark (Ecan g).toExtMetric (Dcomp g).toExtMetric c₀ Ω
        (s20cbCurve (f j (e24Recentered V 0 1 g)).1) (f j (e24Recentered V 0 1 g)).2.1
        (f j (e24Recentered V 0 1 g)).2.2.1 (f j (e24Recentered V 0 1 g)).2.2.2 := by
    intro j g hg hφ
    obtain ⟨g'', hg'', hrec, hR⟩ := hP2 j _ hφ
    obtain ⟨hsE, hsD⟩ := hsame g g'' hg hg'' hrec.symm
    exact s20cb_isMark_of_rel (hρj j) (hKΩ j) (hKΩ j) hR hsE hsD (hG'sub g hg).2.2.2.1
      (hG'sub g hg).2.2.2.2
  -- the mark system
  let Mk : S20cMarkSys p Ecan Dcomp c₀ Ω :=
    { ι := ι
      ok := fun g j => e24Recentered V 0 1 g ∈ P j ∧
        S20cIsMark (Ecan g).toExtMetric (Dcomp g).toExtMetric c₀ Ω
          (s20cbCurve (f j (e24Recentered V 0 1 g)).1) (f j (e24Recentered V 0 1 g)).2.1
          (f j (e24Recentered V 0 1 g)).2.2.1 (f j (e24Recentered V 0 1 g)).2.2.2
      m := fun g j => s20cbCurve (f j (e24Recentered V 0 1 g)).1
      u := fun g j => (f j (e24Recentered V 0 1 g)).2.1
      v := fun g j => (f j (e24Recentered V 0 1 g)).2.2.1
      a := fun g j => (f j (e24Recentered V 0 1 g)).2.2.2
      valid := fun g j h => h.2 }
  have hok : ∀ j g, g ∈ G' → (Mk.ok g j ↔ e24Recentered V 0 1 g ∈ P j) := fun j g hg =>
    ⟨And.left, fun hφ => ⟨hφ, hvalid j g hg hφ⟩⟩
  have he := s20cb_measurable_e24Recentered (p := p) V
  refine ⟨Mk, ⟨⟨V, fun g => g ∈ G', hΩann, hG'ae, fun h h' hh hh' hrec j => ?_⟩, ?_⟩,
    F, ?_, hFε, ?_⟩
  · -- locality of the slots
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · rw [hok j h hh, hok j h' hh', hrec]
    · show s20cbCurve (f j (e24Recentered V 0 1 h)).1 = s20cbCurve (f j (e24Recentered V 0 1 h')).1
      rw [hrec]
    · show (f j (e24Recentered V 0 1 h)).2.1 = (f j (e24Recentered V 0 1 h')).2.1
      rw [hrec]
    · show (f j (e24Recentered V 0 1 h)).2.2.1 = (f j (e24Recentered V 0 1 h')).2.2.1
      rw [hrec]
    · show (f j (e24Recentered V 0 1 h)).2.2.2 = (f j (e24Recentered V 0 1 h')).2.2.2
      rw [hrec]
  · -- Borel versions
    refine ⟨fun g j => e24Recentered V 0 1 g ∈ B j,
      fun g j t => s20cbCurve (f' j (e24Recentered V 0 1 g)).1 t,
      fun g j => (f' j (e24Recentered V 0 1 g)).2.1,
      fun g j => (f' j (e24Recentered V 0 1 g)).2.2.1,
      fun g j => (f' j (e24Recentered V 0 1 g)).2.2.2,
      fun j => he (hB j), fun j => ?_, fun j => ?_, fun j => ?_, fun j => ?_, ?_⟩
    · exact s20cb_continuous_eval.measurable.comp
        ((measurable_fst.comp ((hf' j).comp (he.comp measurable_fst))).prodMk measurable_snd)
    · exact measurable_fst.comp (measurable_snd.comp ((hf' j).comp he))
    · exact measurable_fst.comp (measurable_snd.comp (measurable_snd.comp ((hf' j).comp he)))
    · exact measurable_snd.comp (measurable_snd.comp (measurable_snd.comp ((hf' j).comp he)))
    · rw [ae_all_iff]
      intro j
      filter_upwards [hae j, hG'ae] with g ⟨hff, hPB⟩ hg
      refine ⟨(hok j g hg).trans hPB, ?_, ?_, ?_, ?_⟩
      · show s20cbCurve (f j (e24Recentered V 0 1 g)).1 = s20cbCurve (f' j (e24Recentered V 0 1 g)).1
        rw [hff]
      · show (f j (e24Recentered V 0 1 g)).2.1 = (f' j (e24Recentered V 0 1 g)).2.1
        rw [hff]
      · show (f j (e24Recentered V 0 1 g)).2.2.1 = (f' j (e24Recentered V 0 1 g)).2.2.1
        rw [hff]
      · show (f j (e24Recentered V 0 1 g)).2.2.2 = (f' j (e24Recentered V 0 1 g)).2.2.2
        rw [hff]
  · -- the amplification event is completed-local
    have hU : (⋃ y ∈ S.image κ, Metric.ball (HigherDimLFPP.ratPt y.1) (b₀ / ((y.2 : ℝ) + 1))) ⊆
        (V : Set (Space p.d)) := by
      intro w hw
      simp only [mem_iUnion] at hw
      obtain ⟨y, hy, hwy⟩ := hw
      obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hy
      exact (hS q hq).2 (Metric.ball_subset_closedBall
        (s20cb_catalogBall_subset hρout (κ q).1 (κ q).2 (hκ q hq).1 (hκ q hq).2 hwy))
    have hFV := restrictionSigma_mono id hU F hFm
    refine ⟨V, fun _ => True, hΩann, ?_, ae_of_all _ (fun _ => trivial),
      fun h h' _ _ heq => t20b_fiber_const_of_restrictionSigma (V := V) hFV 0 1 heq⟩
    exact (restrictionSigma_le_ambient measurable_id _ F hFm).nullMeasurableSet
  · -- on the event, every ball carries a filled mark
    filter_upwards [hFae, hG'ae] with g hgF hgG' hgFF q hq
    obtain ⟨i, hiI, hT⟩ := hgF hgFF (κ q) (Finset.mem_image_of_mem κ hq)
    let j : ι := (⟨q, hq⟩, ⟨i, Nat.lt_succ_of_le hiI⟩)
    have hA : 0 < ((rr j).1 ^ (p.ξ.1 * Q p) *
        Real.exp (p.ξ.1 * sphereAvg g (rr j).1 (zz j))) * a :=
      mul_pos (mul_pos (Real.rpow_pos_of_pos (rr j).2 _) (Real.exp_pos _)) hM.a_pos
    obtain ⟨τ, hτ⟩ := s20cb_rel_nonempty (E := Ecan) (D := Dcomp) hA hc₀ (hρj j)
      (s20cb_dilation_openAnn (rr j) (zz j) hM.q₁_mem)
      (s20cb_dilation_openAnn (rr j) (zz j) hM.q₂_mem) hT
    have hφ := hP1 j g hgG' τ hτ
    refine ⟨j, ⟨hφ, hvalid j g hgG' hφ⟩, ?_⟩
    obtain ⟨g'', -, -, hR⟩ := hP2 j _ hφ
    rintro _ ⟨t, ht, rfl⟩
    have hK := hR.2.2.2.2.1.2.2.2.1 ⟨t, ht⟩
    show s20cbCurve (f j (e24Recentered V 0 1 g)).1 t ∈ Metric.closedBall q.1 q.2
    rw [s20cb_curve_mem _ ht]
    exact hKball j hK


end PositiveQMetric

#print axioms PositiveQMetric.s20cBallMarksInput_holds
