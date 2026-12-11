import PositiveQMetric.Prelim.E24LabelLocality
import PositiveQMetric.Prelim.E24CrossingInternal
import PositiveQMetric.Interfaces.TransferInputs
import PositiveQMetric.S12.OriginalSpaceEvent

/-!
# E-24 round 4: locality of the middle-shell lower-crossing event (ASM-5 field 6)

For a canonical `PreStrong` rule `A` (XFER-1's bundle supplying bounded metric balls, so that
metric curves are Euclidean continuous) and any profile `c`, the lower-crossing failure event
at `(z, 64^j)` in the raw unit is a.e. equal to an event of the field restricted to the annulus
`ann z (64^j/8) ((4√d+1) 64^j)` modulo constants.

* `e24_crossingEvent_measurable`: Borel (A.4's miss sets on the compact set of boundary pairs);
* `e24_crossingEvent_iff_recentered`: constant-shift Weyl scaling;
* `e24_crossing_iff_internal` (previous file): the crossing is an internal crossing of the
  annulus for the recentred metric;
* PreStrong locality and `e24_localVersion_of_fiber`.
-/

set_option autoImplicit false
noncomputable section
open Set MeasureTheory Filter
open scoped ENNReal

namespace PositiveQMetric

open Assembly Interfaces

attribute [local instance] epigraphBorel

theorem e24_middleShell_subset_ann {d : ℕ} (z : Space d) {R : ℝ} (hR : 0 < R) :
    e24MiddleShell z R ⊆ (e24Ann d z R : Set (Space d)) := by
  intro x hx
  exact e24_capped_subset_ann z hR ⟨by linarith [hx.1], by linarith [hx.2]⟩

theorem e24_isCompact_boundaryPairs {d : ℕ} (z : Space d) (R : ℝ) :
    IsCompact {k : Space d × Space d |
      cubicalRadius (k.1 - z) = R ∧ cubicalRadius (k.2 - z) = 2 * R} := by
  have hc : Continuous (fun x : Space d => cubicalRadius (x - z)) :=
    i11_cubicalRadius_continuous.comp (continuous_id.sub continuous_const)
  have hcl : IsClosed {k : Space d × Space d |
      cubicalRadius (k.1 - z) = R ∧ cubicalRadius (k.2 - z) = 2 * R} :=
    (isClosed_eq (hc.comp continuous_fst) continuous_const).inter
      (isClosed_eq (hc.comp continuous_snd) continuous_const)
  refine ((isCompact_closedBall z (Real.sqrt d * |R|)).prod
    (isCompact_closedBall z (Real.sqrt d * |2 * R|))).of_isClosed_subset hcl ?_
  rintro ⟨x, y⟩ ⟨hx, hy⟩
  have hs : 0 ≤ Real.sqrt d := Real.sqrt_nonneg _
  refine ⟨?_, ?_⟩
  · rw [Metric.mem_closedBall, dist_eq_norm]
    exact (norm_le_sqrt_mul_cubicalRadius _).trans
      (mul_le_mul_of_nonneg_left (by rw [hx]; exact le_abs_self R) hs)
  · rw [Metric.mem_closedBall, dist_eq_norm]
    exact (norm_le_sqrt_mul_cubicalRadius _).trans
      (mul_le_mul_of_nonneg_left (by rw [hy]; exact le_abs_self _) hs)

/-- **The lower-crossing failure event is a Borel set of fields** (Borel rule). -/
theorem e24_crossingEvent_measurable (p : Parameters) {A : Rule p} (hB : BorelRule A)
    (c : ℝ → ℝ) (z : Space p.d) (R m : ℝ) : MeasurableSet (e24CrossingEvent p A c z R m) := by
  set T := {k : Space p.d × Space p.d |
    cubicalRadius (k.1 - z) = R ∧ cubicalRadius (k.2 - z) = 2 * R} with hT
  have hTc : IsCompact T := e24_isCompact_boundaryPairs z R
  have hs : Measurable (fun h : Distribution p.d => i11RawUnit p c R z h) :=
    measurable_const.mul (Real.measurable_exp.comp
      (measurable_const.mul (HigherDimLQGMetric.measurable_sphereAvg_left R z)))
  have heq : e24CrossingEvent p A c z R m = ⋃ q : ℚ,
      ((fun h => epi (A h)) ⁻¹' (Appendix.EpigraphFun.miss T (ENNReal.ofReal q))ᶜ) ∩
        {h | ENNReal.ofReal q < ENNReal.ofReal (m * i11RawUnit p c R z h)} := by
    ext h
    simp only [e24CrossingEvent, MiddleShellLowerCrossing, mem_ofPred_eq, mem_iUnion,
      mem_inter_iff, mem_preimage, mem_compl_iff, Appendix.EpigraphFun.miss, not_forall,
      not_le, not_lt]
    constructor
    · rintro ⟨x, y, hx, hy, hlt⟩
      obtain ⟨q, -, hq1, hq2⟩ := ENNReal.lt_iff_exists_rat_btwn.1 hlt
      exact ⟨q, ⟨(x, y), ⟨hx, hy⟩, hq1.le⟩, hq2⟩
    · rintro ⟨q, ⟨k, ⟨hk1, hk2⟩, hkq⟩, hq⟩
      exact ⟨k.1, k.2, hk1, hk2, lt_of_le_of_lt hkq hq⟩
  rw [heq]
  refine MeasurableSet.iUnion fun q => ?_
  exact (hB (Appendix.EpigraphFun.isOpen_miss hTc _).measurableSet).compl.inter
    (measurableSet_lt measurable_const (ENNReal.measurable_ofReal.comp (measurable_const.mul hs)))

/-- **The crossing event in terms of the recentred field.** -/
theorem e24_crossingEvent_iff_recentered (p : Parameters) (A : Rule p) (c : ℝ → ℝ)
    (z : Space p.d) (R m : ℝ) (h : Distribution p.d)
    (hAs : ∀ κ : ℝ, (A (HigherDimLQGMetric.addConst h κ)).toExtMetric =
      (A h).toExtMetric.scale (Real.exp (p.ξ.1 * κ)) (Real.exp_pos _)) :
    h ∈ e24CrossingEvent p A c z R m ↔
      ¬ MiddleShellLowerCrossing
        (i11Metric A (HigherDimLQGMetric.addConst h (-HigherDimLQGMetric.sphereAvg h R z)))
        z R (m * c R) := by
  set κ := HigherDimLQGMetric.sphereAvg h R z with hκ
  set g := HigherDimLQGMetric.addConst h (-κ) with hg
  set l := Real.exp (p.ξ.1 * κ) with hl
  have hl0 : 0 < l := Real.exp_pos _
  have hinv : l⁻¹ = Real.exp (p.ξ.1 * -κ) := by rw [hl, ← Real.exp_neg]; ring_nf
  have hAh : ∀ x y, i11Metric A h (x, y) = ENNReal.ofReal l * i11Metric A g (x, y) := by
    intro x y
    have := congrArg (fun e : ExtMetric (Space p.d) => e (x, y)) (hAs (-κ))
    simp only [ExtMetric.scale_apply] at this
    change i11Metric A g (x, y) = ENNReal.ofReal (Real.exp (p.ξ.1 * -κ)) * i11Metric A h (x, y)
      at this
    rw [this, ← hinv, ← mul_assoc, ← ENNReal.ofReal_mul hl0.le, mul_inv_cancel₀ hl0.ne',
      ENNReal.ofReal_one, one_mul]
  have hunit : i11RawUnit p c R z h = l * c R := by simp only [i11RawUnit, hl, hκ]; ring
  have hl0' : ENNReal.ofReal l ≠ 0 := by simpa using hl0
  simp only [e24CrossingEvent, mem_ofPred_eq, hunit]
  apply not_congr
  refine forall_congr' fun x => forall_congr' fun y => imp_congr_right fun _ =>
    imp_congr_right fun _ => ?_
  rw [hAh, show m * (l * c R) = l * (m * c R) by ring, ENNReal.ofReal_mul hl0.le]
  exact ENNReal.mul_le_mul_iff_right hl0' ENNReal.ofReal_ne_top

/-- **Locality of the lower-crossing event** for a canonical `PreStrong` rule, given only that
canonical rules have Euclidean-bounded metric balls a.s. (`I13CanonicalBoundedBallsInput`; both
`XferS11Inputs` and A112's `XferS11InputsA` supply it). -/
theorem e24_crossingEventLocal_bb (p : Parameters) (hBB : I13CanonicalBoundedBallsInput p)
    {A : Rule p}
    (hA : Canonical p A) (hApre : PreStrong p A) (c : ℝ → ℝ) :
    E24CrossingEventLocalInput p A c (1 / 8) (4 * Real.sqrt p.d + 1) := by
  intro m z j
  set R : ℝ := (64 : ℝ) ^ j with hRdef
  have hR : 0 < R := zpow_pos (by norm_num) j
  set J := e24Ann p.d z R with hJ
  let gf : Distribution p.d → Distribution p.d := fun ω =>
    HigherDimLQGMetric.addConst ω (-HigherDimLQGMetric.sphereAvg ω R z)
  have hid := (i11_isNormalizedLGF_id p).1
  have hgf : HigherDimLQGMetric.IsWholeSpaceLGF gf (i11Law p) :=
    hid.addConst (HigherDimLQGMetric.measurable_sphereAvg_left R z).neg
  obtain ⟨FA, -, hFA⟩ := hApre.locality (i11Law p) gf hgf.isLGFPlusCont J
  have hscale : ∀ᵐ h ∂i11Law p, ∀ κ : ℝ, (A (HigherDimLQGMetric.addConst h κ)).toExtMetric =
      (A h).toExtMetric.scale (Real.exp (p.ξ.1 * κ)) (Real.exp_pos _) := by
    filter_upwards [hApre.weyl (i11Law p) id hid.isLGFPlusCont,
      hApre.length (i11Law p) id hid.isLGFPlusCont] with h hW hL κ
    exact s18b2_addConst_eq_scale (fun g => (A g).toExtMetric) h (fun f x y => hW f x y) hL κ
  let Good : Distribution p.d → Prop := fun h =>
    (∀ κ : ℝ, (A (HigherDimLQGMetric.addConst h κ)).toExtMetric =
        (A h).toExtMetric.scale (Real.exp (p.ξ.1 * κ)) (Real.exp_pos _)) ∧
    (∀ q : J × J, internal (A (gf h)) J q.1 q.2 = FA (HigherDimLQGMetric.restrictTo J (gf h)) q) ∧
    (A (gf h)).toExtMetric.IsLength ∧ MetricBallsBoundedInput (A h).toExtMetric
  have hGood : ∀ᵐ h ∂i11Law p, Good h := by
    filter_upwards [hscale, hFA, hApre.length (i11Law p) gf hgf.isLGFPlusCont,
      hBB A hA] with h h1 h2 h3 h4
    exact ⟨h1, h2, h3, h4⟩
  -- the recentred metric's topology is finer than the Euclidean one
  have hval : ∀ h, Good h → Continuous (A (gf h)).toExtMetric.val := by
    intro h hg
    set κ := HigherDimLQGMetric.sphereAvg h R z
    set l := Real.exp (p.ξ.1 * κ)
    have hl0 : 0 < l := Real.exp_pos _
    apply LSCMetric.continuous_val_of_bounded_balls
    intro x
    refine (hg.2.2.2 x (ENNReal.ofReal l) ENNReal.ofReal_lt_top).subset ?_
    intro y hy
    simp only [mem_ofPred_eq] at hy ⊢
    have hsc := congrArg (fun e : ExtMetric (Space p.d) => e (y, x)) (hg.1 (-κ))
    simp only [ExtMetric.scale_apply] at hsc
    have hsc' : (A (gf h)) (y, x) =
        ENNReal.ofReal l⁻¹ * (A h).toExtMetric (y, x) := by
      rw [show l⁻¹ = Real.exp (p.ξ.1 * -κ) by
        simp only [l]; rw [← Real.exp_neg]; ring_nf]
      exact hsc
    rw [hsc'] at hy
    rw [(A h).toExtMetric.comm]
    have hprod : ENNReal.ofReal l * (ENNReal.ofReal l⁻¹ * (A h).toExtMetric (y, x)) =
        (A h).toExtMetric (y, x) := by
      rw [← mul_assoc, ← ENNReal.ofReal_mul hl0.le, mul_inv_cancel₀ hl0.ne', ENNReal.ofReal_one,
        one_mul]
    calc (A h).toExtMetric (y, x) = ENNReal.ofReal l * (ENNReal.ofReal l⁻¹ *
          (A h).toExtMetric (y, x)) := hprod.symm
      _ ≤ ENNReal.ofReal l * 1 := mul_le_mul' le_rfl hy
      _ = ENNReal.ofReal l := mul_one _
  refine e24_localVersion_of_fiber p (V := J) le_rfl z hR
    (e24_sphere_subset_ann (by have := p.dimension; omega) z hR) _
    (e24_crossingEvent_measurable p hApre.borel c z R m).nullMeasurableSet Good hGood ?_
  intro h h' hg hg' hrec
  rw [e24_crossingEvent_iff_recentered p A c z R m h hg.1,
    e24_crossingEvent_iff_recentered p A c z R m h' hg'.1]
  change ¬ MiddleShellLowerCrossing (i11Metric A (gf h)) z R (m * c R) ↔
    ¬ MiddleShellLowerCrossing (i11Metric A (gf h')) z R (m * c R)
  apply not_congr
  have k1 := e24_crossing_iff_internal (i11Metric A (gf h)) hg.2.2.1 (hval h hg) z hR
    (e24_middleShell_subset_ann z hR) (m * c R)
  have k2 := e24_crossing_iff_internal (i11Metric A (gf h')) hg'.2.2.1 (hval h' hg') z hR
    (e24_middleShell_subset_ann z hR) (m * c R)
  rw [k1, k2]
  have hrec' : HigherDimLQGMetric.restrictTo J (gf h) = HigherDimLQGMetric.restrictTo J (gf h') :=
    hrec
  refine forall_congr' fun x => forall_congr' fun y => imp_congr_right fun hx =>
    imp_congr_right fun hy => ?_
  have hxJ : x ∈ (J : Set (Space p.d)) :=
    e24_middleShell_subset_ann z hR ⟨by rw [hx], by rw [hx]; linarith⟩
  have hyJ : y ∈ (J : Set (Space p.d)) :=
    e24_middleShell_subset_ann z hR ⟨by rw [hy]; linarith, by rw [hy]⟩
  have e1 := hg.2.1 (⟨x, hxJ⟩, ⟨y, hyJ⟩)
  have e2 := hg'.2.1 (⟨x, hxJ⟩, ⟨y, hyJ⟩)
  rw [hrec'] at e1
  have : internal (A (gf h)) J x y = internal (A (gf h')) J x y := e1.trans e2.symm
  change ENNReal.ofReal (m * c R) ≤ internal (A (gf h)) J x y ↔
    ENNReal.ofReal (m * c R) ≤ internal (A (gf h')) J x y
  rw [this]

/-- The crossing-event locality from `XferS11Inputs` (which yields bounded balls). -/
theorem e24_crossingEventLocal (p : Parameters) (H : XferS11Inputs p) {A : Rule p}
    (hA : Canonical p A) (hApre : PreStrong p A) (c : ℝ → ℝ) :
    E24CrossingEventLocalInput p A c (1 / 8) (4 * Real.sqrt p.d + 1) :=
  e24_crossingEventLocal_bb p (I13CanonicalBoundedBallsInput_holds H) hA hApre c

end PositiveQMetric
