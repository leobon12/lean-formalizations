import PositiveQMetric.Prelim.E24CappedMeasurable
import PositiveQMetric.Prelim.E24CrossingLocality
import PositiveQMetric.Prelim.E24CappedLabels
import PositiveQMetric.S19.Translation
import PositiveQMetric.S19.Rescaling
import PositiveQMetric.Interfaces.I12ExactCovariance
import PositiveQMetric.S14.B_Scaling

/-!
# E-24 round 5: Lemma 13.29's dense labels for a strong (not necessarily canonical) rule

IF-15's input R3 asks E-24's dense label concentration for the pair (strong competitor `A`,
canonical `B`) in the literal unit `s_r(z) = |r|^{ξQ} e^{ξ h_r(z)}`. Round 3's
`e24_denseLabels_of_locality` assumed both rules canonical in three places; each is replaced:

* **translation** (`e24_strong_shift`, `e24_cappedEvent_translate_eq_strong`,
  `e24_crossingEvent_translate_eq_strong`): exact covariance at `r = 1` plus the constant Weyl
  rule, instead of the coupled LFPP limit;
* **locality of the crossing event** (`e24_crossingEventLocal_of_balls`): round 4's proof needs only
  Euclidean-bounded metric balls of `A`, a.s. For the competitor these follow from the comparison
  `B ≤ C A` (Corollary 13.9, part of the optimal-constant hypothesis) and the canonical rule's
  bounded balls (`e24_balls_of_le`); this is the paper's remark in Lemma 13.43 ("endpoint distances
  along `P` are continuous because `E ≤ CD`");
* **SV-13.3's crossing quantile** (`e24_middleCrossing_strong`): proved for every strong rule in
  the power unit. The radius-one crossing is positive for every field (lower semicontinuity on the
  compact set of boundary pairs), so its small quantiles vanish; exact covariance and the
  invariance of the pinned law under `T_R h = h(R·) − h_R(0)` move it to every radius.

The capped-event locality is round 4's (no input). Main theorem: `e24_denseLabels_strongPair`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Topology
open scoped ENNReal

namespace PositiveQMetric

open Assembly Interfaces

/-- The power profile `r ↦ |r|^{ξQ}`; `i11RawUnit p (e24PowerProfile p)` is §13's unit
`s_r(z) = |r|^{ξQ} e^{ξ h_r(z)}`. -/
def e24PowerProfile (p : Parameters) : ℝ → ℝ := fun r => |r| ^ (p.ξ.1 * Q p)

theorem e24PowerProfile_nonneg (p : Parameters) (r : ℝ) : 0 ≤ e24PowerProfile p r :=
  Real.rpow_nonneg (abs_nonneg r) _

/-! ## Translation for strong rules -/

/-- Exact covariance at `r = 1` and the constant Weyl rule: a.s. on all pairs,
`D_h(x+v, y+v) = e^{ξ h_1(v)} D_{T^v h}(x, y)`, `T^v h = h(·+v) − h_1(v)`. -/
theorem e24_strong_shift (p : Parameters) {D : Rule p} (hD : Strong p D) (v : Space p.d) :
    ∀ᵐ h ∂HigherDimLQGMetric.normLGFLaw p.d, ∀ x y : Space p.d,
      D h (x + v, y + v) =
        ENNReal.ofReal (Real.exp (p.ξ.1 * HigherDimLQGMetric.sphereAvg h 1 v)) *
          D (tlShift v h) (x, y) := by
  have := s19_normLGFLaw_prob p
  have hid := s19_isLGFPlusCont_id p
  have htr : HigherDimLQGMetric.IsLGFPlusCont
      (fun h : Distribution p.d => HigherDimLQGMetric.affineComp 1 v h)
      (HigherDimLQGMetric.normLGFLaw p.d) :=
    MinkowskiContent.Field.isLGFPlusCont_affineComp hid one_pos v
  have hT : HigherDimLQGMetric.IsLGFPlusCont (tlShift v)
      (HigherDimLQGMetric.normLGFLaw p.d) :=
    htr.addConst (HigherDimLQGMetric.measurable_sphereAvg_left 1 v).neg
  filter_upwards [hD.2.2 (HigherDimLQGMetric.normLGFLaw p.d) id hid ⟨1, one_pos⟩ v,
    i12_constant_weyl p D hD.2.1 _ _ hT] with g h1 h2 x y
  have hback : HigherDimLQGMetric.addConst (tlShift v g)
      (HigherDimLQGMetric.sphereAvg g 1 v) = HigherDimLQGMetric.affineComp 1 v g := by
    rw [tlShift, HigherDimLQGMetric.addConst_addConst, neg_add_cancel,
      HigherDimLQGMetric.addConst_zero]
  have e1 := h1 x y
  simp only [one_smul, Real.log_one, mul_zero, HigherDimLQGMetric.addConst_zero, id] at e1
  have e2 := h2 (HigherDimLQGMetric.sphereAvg g 1 v) x y
  rw [hback] at e2
  rw [e1, e2]

/-- **One translation step for capped events** (strong pairs, `R > 0`). -/
theorem e24_cappedEvent_le_strong (p : Parameters) {D E : Rule p} (hD : Strong p D)
    (hE : Strong p E) (c : ℝ → ℝ) {w w' v : Space p.d} (hw : w' + v = w) {R : ℝ}
    (hR : 0 < R) (cc AH : ℝ) :
    i11Law p (s18CappedEvent p D E c w R cc AH) ≤ i11Law p (s18CappedEvent p D E c w' R cc AH) := by
  have hsub : ∀ᵐ h ∂i11Law p, h ∈ s18CappedEvent p D E c w R cc AH →
      h ∈ tlShift v ⁻¹' s18CappedEvent p D E c w' R cc AH := by
    filter_upwards [e24_strong_shift p hD v, e24_strong_shift p hE v,
      tl_ae_sphereAvg_shift p v w hR] with h hDh hEh hu hW
    have hw' : w - v = w' := by rw [← hw, add_sub_cancel_right]
    have hunit : i11RawUnit p c R w h =
        Real.exp (p.ξ.1 * HigherDimLQGMetric.sphereAvg h 1 v) *
          i11RawUnit p c R w' (tlShift v h) := by
      unfold i11RawUnit
      rw [hu, hw', mul_add, Real.exp_add]
      ring
    change CappedWitness (i11Metric D h) (i11Metric E h) w R cc (i11RawUnit p c R w h) AH at hW
    rw [hunit, ← hw] at hW
    exact s18_cappedWitness_translate (i11Metric D h) (i11Metric E h)
      (i11Metric D (tlShift v h)) (i11Metric E (tlShift v h)) v w' (Real.exp_pos _)
      (fun x y => hDh x y) (fun x y => hEh x y) hW
  calc i11Law p (s18CappedEvent p D E c w R cc AH)
      ≤ i11Law p (tlShift v ⁻¹' s18CappedEvent p D E c w' R cc AH) := measure_mono_ae hsub
    _ ≤ (i11Law p).map (tlShift v) (s18CappedEvent p D E c w' R cc AH) :=
        Measure.le_map_apply (tl_measurable_shift v).aemeasurable _
    _ = i11Law p (s18CappedEvent p D E c w' R cc AH) := by rw [tl_map_shift p v]

theorem e24_cappedEvent_translate_eq_strong (p : Parameters) {D E : Rule p} (hD : Strong p D)
    (hE : Strong p E) (c : ℝ → ℝ) (z : Space p.d) {R : ℝ} (hR : 0 < R) (cc AH : ℝ) :
    i11Law p (s18CappedEvent p D E c z R cc AH) = i11Law p (s18CappedEvent p D E c 0 R cc AH) :=
  le_antisymm (e24_cappedEvent_le_strong p hD hE c (zero_add z) hR cc AH)
    (e24_cappedEvent_le_strong p hD hE c (add_neg_cancel z) hR cc AH)

/-- **One translation step for crossing events** (strong rule, `R > 0`). -/
theorem e24_crossingEvent_le_strong (p : Parameters) {A : Rule p} (hA : Strong p A)
    (c : ℝ → ℝ) {w w' v : Space p.d} (hw : w' + v = w) {R : ℝ} (hR : 0 < R) (m : ℝ) :
    i11Law p (e24CrossingEvent p A c w R m) ≤ i11Law p (e24CrossingEvent p A c w' R m) := by
  have hsub : ∀ᵐ h ∂i11Law p, h ∈ e24CrossingEvent p A c w R m →
      h ∈ tlShift v ⁻¹' e24CrossingEvent p A c w' R m := by
    filter_upwards [e24_strong_shift p hA v, tl_ae_sphereAvg_shift p v w hR] with h hAh hu hW
    have hw' : w - v = w' := by rw [← hw, add_sub_cancel_right]
    set l := Real.exp (p.ξ.1 * HigherDimLQGMetric.sphereAvg h 1 v) with hl
    have hl0 : 0 < l := Real.exp_pos _
    have hunit : i11RawUnit p c R w h = l * i11RawUnit p c R w' (tlShift v h) := by
      unfold i11RawUnit
      rw [hu, hw', mul_add, Real.exp_add]
      ring
    simp only [e24CrossingEvent, mem_preimage, mem_ofPred_eq] at hW ⊢
    intro hcross
    apply hW
    intro x y hx hy
    have hx' : cubicalRadius ((x - v) - w') = R := by
      rw [← hw', sub_sub_sub_cancel_right]; exact hx
    have hy' : cubicalRadius ((y - v) - w') = 2 * R := by
      rw [← hw', sub_sub_sub_cancel_right]; exact hy
    have h1 := hcross (x - v) (y - v) hx' hy'
    have hAxy := hAh (x - v) (y - v)
    rw [sub_add_cancel, sub_add_cancel] at hAxy
    change ENNReal.ofReal (m * i11RawUnit p c R w h) ≤ A h (x, y)
    rw [hAxy, hunit, show m * (l * i11RawUnit p c R w' (tlShift v h)) =
      l * (m * i11RawUnit p c R w' (tlShift v h)) by ring, ENNReal.ofReal_mul hl0.le]
    gcongr
    exact h1
  calc i11Law p (e24CrossingEvent p A c w R m)
      ≤ i11Law p (tlShift v ⁻¹' e24CrossingEvent p A c w' R m) := measure_mono_ae hsub
    _ ≤ (i11Law p).map (tlShift v) (e24CrossingEvent p A c w' R m) :=
        Measure.le_map_apply (tl_measurable_shift v).aemeasurable _
    _ = i11Law p (e24CrossingEvent p A c w' R m) := by rw [tl_map_shift p v]

theorem e24_crossingEvent_translate_eq_strong (p : Parameters) {A : Rule p} (hA : Strong p A)
    (c : ℝ → ℝ) (z : Space p.d) {R : ℝ} (hR : 0 < R) (m : ℝ) :
    i11Law p (e24CrossingEvent p A c z R m) = i11Law p (e24CrossingEvent p A c 0 R m) :=
  le_antisymm (e24_crossingEvent_le_strong p hA c (zero_add z) hR m)
    (e24_crossingEvent_le_strong p hA c (add_neg_cancel z) hR m)

/-! ## Bounded balls for the competitor -/

/-- Metric balls of `D` lie in metric balls of `E` when `E ≤ C D`. -/
theorem e24_balls_of_le {α : Type*} [PseudoMetricSpace α] {D E : ExtMetric α} {C : ℝ}
    (hle : ∀ x y, E (x, y) ≤ ENNReal.ofReal C * D (x, y)) (hE : MetricBallsBoundedInput E) :
    MetricBallsBoundedInput D := by
  intro x R hR
  refine (hE x (ENNReal.ofReal C * R) (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hR)).subset ?_
  intro y hy
  exact (hle x y).trans (mul_le_mul' le_rfl hy)

/-! ## Locality of the crossing event from bounded balls -/

attribute [local instance] epigraphBorel in
/-- **Locality of the lower-crossing event** for a `PreStrong` rule whose metric balls are
Euclidean-bounded a.s. (round 4's proof; canonicity was used only for bounded balls). -/
theorem e24_crossingEventLocal_of_balls (p : Parameters) {A : Rule p} (hApre : PreStrong p A)
    (hballs : ∀ᵐ h ∂i11Law p, MetricBallsBoundedInput (A h).toExtMetric) (c : ℝ → ℝ) :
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
      hballs] with h h1 h2 h3 h4
    exact ⟨h1, h2, h3, h4⟩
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

/-! ## SV-13.3's crossing quantile for a strong rule -/

attribute [local instance] epigraphBorel in
/-- **SV-13.3 for every strong rule, in the power unit**: for every failure level `q` there is
`aH > 0` with `P(no lower middle crossing at radius R above aH s_R(0)) ≤ q/8` for all `R > 0`. -/
theorem e24_middleCrossing_strong (p : Parameters) {A : Rule p} (hA : Strong p A) :
    S18MiddleCrossingQuantileInput (i11Law p) (i11Metric A) (i11RawUnit p (e24PowerProfile p)) := by
  have hd2 : 2 ≤ p.d := le_trans (by norm_num) p.dimension
  obtain ⟨hprob, hnorm, -⟩ := HigherDimLQGMetric.normLGFLaw_spec_holds p.d hd2
  have := hprob
  intro q hq
  -- radius-one failure events with the unit `e^{ξ h_1(0)}`
  set G : ℕ → Set (Distribution p.d) := fun n =>
    e24CrossingEvent p A (fun _ => 1) 0 1 (1 / ((n : ℝ) + 1)) with hGdef
  have hGm : ∀ n, MeasurableSet (G n) := fun n =>
    e24_crossingEvent_measurable p hA.2.1.borel _ 0 1 _
  have hanti : Antitone G := by
    intro n k hnk
    refine e24_crossingEvent_mono p A (fun _ => zero_le_one) 0 1 ?_
    have : (n : ℝ) + 1 ≤ (k : ℝ) + 1 := by exact_mod_cast Nat.add_le_add_right hnk 1
    exact one_div_le_one_div_of_le (by positivity) this
  have hempty : ⋂ n, G n = ∅ := by
    ext h
    simp only [mem_iInter, mem_empty_iff_false, iff_false, not_forall]
    set T := {k : Space p.d × Space p.d |
      cubicalRadius (k.1 - 0) = 1 ∧ cubicalRadius (k.2 - 0) = 2 * 1} with hT
    by_cases hne : T.Nonempty
    · obtain ⟨k, hk, hmin⟩ := LowerSemicontinuousOn.exists_isMinOn hne
        (e24_isCompact_boundaryPairs (0 : Space p.d) 1) ((A h).2.2.lowerSemicontinuousOn _)
      have hkne : k.1 ≠ k.2 := by
        intro heq
        have h1 := hk.1
        have h2 := hk.2
        rw [heq] at h1
        rw [h1] at h2
        norm_num at h2
      have hm : 0 < (A h).1 k := by
        refine pos_iff_ne_zero.2 fun h0 => hkne ?_
        exact ((A h).toExtMetric.eq_zero_iff k.1 k.2).mp h0
      set s := Real.exp (p.ξ.1 * HigherDimLQGMetric.sphereAvg h 1 0) with hs
      have hs0 : 0 < s := Real.exp_pos _
      obtain ⟨b, hb0, hbm⟩ := exists_between hm
      have hbtop : b ≠ ⊤ := ne_top_of_lt hbm
      have hbr : 0 < b.toReal := ENNReal.toReal_pos hb0.ne' hbtop
      obtain ⟨n, hn⟩ := exists_nat_gt (s / b.toReal)
      refine ⟨n, ?_⟩
      simp only [hGdef, e24CrossingEvent, mem_ofPred_eq, not_not]
      intro x y hx hy
      have hthr : 1 / ((n : ℝ) + 1) * i11RawUnit p (fun _ => 1) 1 0 h < b.toReal := by
        simp only [i11RawUnit, one_mul]
        rw [← hs, div_mul_eq_mul_div, one_mul, div_lt_iff₀ (by positivity)]
        have := (div_lt_iff₀ hbr).1 hn
        nlinarith
      calc ENNReal.ofReal (1 / ((n : ℝ) + 1) * i11RawUnit p (fun _ => 1) 1 0 h)
          ≤ ENNReal.ofReal b.toReal := ENNReal.ofReal_le_ofReal hthr.le
        _ = b := ENNReal.ofReal_toReal hbtop
        _ ≤ (A h).1 k := hbm.le
        _ ≤ (A h).1 (x, y) := isMinOn_iff.mp hmin (x, y) ⟨hx, hy⟩
    · refine ⟨0, ?_⟩
      simp only [hGdef, e24CrossingEvent, mem_ofPred_eq, not_not]
      intro x y hx hy
      exact absurd ⟨(x, y), hx, hy⟩ hne
  have htend := tendsto_measure_iInter_atTop (μ := i11Law p) (fun n => (hGm n).nullMeasurableSet)
    hanti ⟨0, measure_ne_top _ _⟩
  rw [hempty, measure_empty] at htend
  have hq8 : (0 : ℝ≥0∞) < ENNReal.ofReal (q / 8) := ENNReal.ofReal_pos.2 (by positivity)
  obtain ⟨n, hn⟩ := (htend.eventually (gt_mem_nhds hq8)).exists
  refine ⟨1 / ((n : ℝ) + 1), by positivity, fun R hR => ?_⟩
  set a : ℝ := 1 / ((n : ℝ) + 1) with ha
  set T := s19NormalizedDilation p R with hTdef
  have hT : Measurable T := s19_measurable_normalizedDilation p R
  have hmap : (i11Law p).map T = i11Law p := s19_map_normalizedDilation p hR
  have hsc := S14.ae_metric_rescaling_of_exact_covariance p A hA.2.1 hA.2.2 (i11Law p) id hnorm
    ⟨R, hR⟩
  set F : Set (Distribution p.d) :=
    {h | ¬ MiddleShellLowerCrossing (i11Metric A h) 0 1 a} with hFdef
  have hsub : ∀ᵐ h ∂i11Law p, h ∈ {ω | ¬ MiddleShellLowerCrossing (i11Metric A ω) 0 R
      (a * i11RawUnit p (e24PowerProfile p) R 0 ω)} → h ∈ T ⁻¹' F := by
    filter_upwards [hsc] with h hh hW
    simp only [mem_ofPred_eq, mem_preimage, hFdef] at hW ⊢
    intro hcross
    apply hW
    intro x y hx hy
    set u := R ^ (p.ξ.1 * Q p) * Real.exp (p.ξ.1 * HigherDimLQGMetric.sphereAvg h R 0) with hu
    have hu0 : 0 < u := mul_pos (Real.rpow_pos_of_pos hR _) (Real.exp_pos _)
    have hRinv : |R⁻¹| = R⁻¹ := abs_of_pos (inv_pos.2 hR)
    have hx' : cubicalRadius (R⁻¹ • x - 0) = 1 := by
      rw [sub_zero] at hx ⊢
      rw [i11_cubicalRadius_smul, hRinv, hx, inv_mul_cancel₀ hR.ne']
    have hy' : cubicalRadius (R⁻¹ • y - 0) = 2 * 1 := by
      rw [sub_zero] at hy ⊢
      rw [i11_cubicalRadius_smul, hRinv, hy]
      field_simp
    have h1 := hcross _ _ hx' hy'
    have h2 := hh (R⁻¹ • x) (R⁻¹ • y)
    rw [smul_inv_smul₀ hR.ne', smul_inv_smul₀ hR.ne'] at h2
    have hunit : i11RawUnit p (e24PowerProfile p) R 0 h = u := by
      simp only [i11RawUnit, e24PowerProfile, abs_of_pos hR, hu]
    have h2' : i11Metric A h (x, y) =
        ENNReal.ofReal u * i11Metric A (T h) (R⁻¹ • x, R⁻¹ • y) := h2
    have h1' : ENNReal.ofReal a ≤ i11Metric A (T h) (R⁻¹ • x, R⁻¹ • y) := h1
    rw [hunit, h2', mul_comm a u, ENNReal.ofReal_mul hu0.le]
    exact mul_le_mul' le_rfl h1'
  have hFG : ∀ᵐ h ∂i11Law p, h ∈ F → h ∈ G n := by
    filter_upwards [hnorm.2] with h hh hF
    simp only [hGdef, e24CrossingEvent, mem_ofPred_eq, i11RawUnit]
    have h0 : HigherDimLQGMetric.sphereAvg h 1 0 = 0 := hh
    rw [h0, mul_zero, Real.exp_zero, mul_one, mul_one]
    exact hF
  calc i11Law p {ω | ¬ MiddleShellLowerCrossing (i11Metric A ω) 0 R
        (a * i11RawUnit p (e24PowerProfile p) R 0 ω)}
      ≤ i11Law p (T ⁻¹' F) := measure_mono_ae hsub
    _ ≤ (i11Law p).map T F := Measure.le_map_apply hT.aemeasurable F
    _ = i11Law p F := by rw [hmap]
    _ ≤ i11Law p (G n) := measure_mono_ae hFG
    _ ≤ ENNReal.ofReal (q / 8) := hn.le

/-! ## The dense labels for a strong pair -/

/-- **Round 3's dense label theorem for strong rules.** Given the locality of the label events
and SV-13.3's quantile for `A`, there are `aH₀, p₀ > 0` such that the dense input holds for
every `aH ∈ (0, aH₀]`, every `p* ≤ p₀`, every comparison constant `C₀` and every cap `AH`. -/
theorem e24_denseLabels_of_locality_strong (p : Parameters) {A B : Rule p} (hA : Strong p A)
    (hB : Strong p B) {c : ℝ → ℝ} (hc : ∀ r, 0 ≤ c r) {a b : ℝ} (ha : 0 < a) (hab : a < b)
    (hloc : E24CappedLabelLocalityInput p A B c a b)
    (hcross : S18MiddleCrossingQuantileInput (i11Law p) (i11Metric A) (i11RawUnit p c)) :
    ∃ aH₀ pS₀ : ℝ, 0 < aH₀ ∧ 0 < pS₀ ∧ ∀ aH pStar C₀ AH : ℝ, 0 < aH → aH ≤ aH₀ →
      pStar ≤ pS₀ →
      E24DenseLabelConcentrationInput (i11Law p) (i11Metric A) (i11Metric B) (i11RawUnit p c)
        C₀ aH AH pStar := by
  have hd : 1 ≤ p.d := by have := p.dimension; omega
  obtain ⟨q₀, hq₀, -, Cc, -, hconc⟩ := e24_dense_label_concentration hd ha hab
  obtain ⟨aH₀, haH₀, hcr⟩ := hcross (4 * q₀) (by positivity)
  refine ⟨aH₀, q₀ / 2, haH₀, by positivity, fun aH pStar C₀ AH _ haHle hpS => ?_⟩
  intro cc _ _
  refine ⟨Cc, 1, one_pos, fun R hR ε hε hε64 J hJW hJcard hJbad => ?_⟩
  let bad : Space p.d → ℤ → Set (Distribution p.d) := fun z j =>
    s18CappedEvent p A B c z ((64 : ℝ) ^ j) cc AH ∪ e24CrossingEvent p A c z ((64 : ℝ) ^ j) aH
  have hlocbad : ∀ z j, ∃ F : Set (Distribution p.d),
      MeasurableSet[restrictionSigma (id : Distribution p.d → Distribution p.d)
        (HigherDimLQGMetric.ann z (a * (64 : ℝ) ^ j) (b * (64 : ℝ) ^ j))] F ∧
      bad z j =ᵐ[i11Law p] F := by
    intro z j
    obtain ⟨F₁, hF₁, he₁⟩ := hloc.1 cc AH z j
    obtain ⟨F₂, hF₂, he₂⟩ := hloc.2 aH z j
    exact ⟨F₁ ∪ F₂, hF₁.union hF₂, he₁.union he₂⟩
  have hmarg : ∀ z, ∀ j ∈ J, i11Law p (bad z j) ≤ ENNReal.ofReal q₀ := by
    intro z j hj
    have h64 : (0 : ℝ) < (64 : ℝ) ^ j := zpow_pos (by norm_num) j
    have hcap : i11Law p (s18CappedEvent p A B c 0 ((64 : ℝ) ^ j) cc AH) ≤
        ENNReal.ofReal (q₀ / 2) :=
      (hJbad j hj).le.trans (ENNReal.ofReal_le_ofReal hpS)
    have hcr0 : i11Law p (e24CrossingEvent p A c 0 ((64 : ℝ) ^ j) aH) ≤
        ENNReal.ofReal (q₀ / 2) := by
      refine (measure_mono (e24_crossingEvent_mono p A hc 0 _ haHle)).trans ?_
      refine (hcr _ h64).trans (le_of_eq ?_)
      congr 1
      ring
    calc i11Law p (bad z j)
        ≤ i11Law p (s18CappedEvent p A B c z ((64 : ℝ) ^ j) cc AH) +
            i11Law p (e24CrossingEvent p A c z ((64 : ℝ) ^ j) aH) := measure_union_le _ _
      _ = i11Law p (s18CappedEvent p A B c 0 ((64 : ℝ) ^ j) cc AH) +
            i11Law p (e24CrossingEvent p A c 0 ((64 : ℝ) ^ j) aH) := by
          rw [e24_cappedEvent_translate_eq_strong p hA hB c z h64 cc AH,
            e24_crossingEvent_translate_eq_strong p hA c z h64 aH]
      _ ≤ ENNReal.ofReal (q₀ / 2) + ENNReal.ofReal (q₀ / 2) := add_le_add hcap hcr0
      _ = ENNReal.ofReal q₀ := by
          rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
          ring_nf
  have hmain := hconc (i11Law p) id (i11_isNormalizedLGF_id p).1 bad hlocbad R hR ε hε hε64
    J hJW hJcard hmarg
  refine (measure_mono ?_).trans (hmain.trans (le_of_eq ?_))
  · intro h hh hall
    apply hh
    intro x hx
    refine (hall x hx).trans (Nat.mul_le_mul_left 2 (Set.ncard_le_ncard ?_ ?_))
    · intro j hj
      obtain ⟨hjJ, z, hz, hzb⟩ := hj
      refine ⟨hjJ, z, hz, ?_, ?_⟩
      · exact fun hw => hzb (Or.inl hw)
      · by_contra hnc
        exact hzb (Or.inr hnc)
    · exact ((HigherDimLQGMetric.s4c_scaleWin_finite hε hR).subset hJW).subset fun j hj => hj.1
  · congr 1
    ring_nf

/-- **R3 for a strong pair (the competitor's dense labels).** Let `A` (the competitor) and `B`
be strong, `B`'s metric balls Euclidean-bounded a.s., and `B ≤ C A` a.s. on all pairs. Then
there are `aH₀, p₀ > 0` such that E-24's dense label concentration holds for `(A, B)` in §13's
unit `|r|^{ξQ} e^{ξ h_r(z)}`, for every `aH ∈ (0, aH₀]`, every `p* ≤ p₀`, every comparison
constant `C₀` and every cap `AH`. -/
theorem e24_denseLabels_strongPair (p : Parameters) {A B : Rule p} (hA : Strong p A)
    (hB : Strong p B) (hballsB : ∀ᵐ h ∂i11Law p, MetricBallsBoundedInput (B h).toExtMetric)
    {C : ℝ} (hcomp : ∀ᵐ h ∂i11Law p, ∀ x y,
      (B h).toExtMetric (x, y) ≤ ENNReal.ofReal C * (A h).toExtMetric (x, y)) :
    ∃ aH₀ pS₀ : ℝ, 0 < aH₀ ∧ 0 < pS₀ ∧ ∀ aH pStar C₀ AH : ℝ, 0 < aH → aH ≤ aH₀ →
      pStar ≤ pS₀ →
      E24DenseLabelConcentrationInput (i11Law p) (i11Metric A) (i11Metric B)
        (i11RawUnit p (e24PowerProfile p)) C₀ aH AH pStar := by
  have hballsA : ∀ᵐ h ∂i11Law p, MetricBallsBoundedInput (A h).toExtMetric := by
    filter_upwards [hballsB, hcomp] with h hb hc
    exact e24_balls_of_le hc hb
  have hsq := Real.sqrt_nonneg (p.d : ℝ)
  have hloc : E24CappedLabelLocalityInput p A B (e24PowerProfile p) (1 / 8)
      (4 * Real.sqrt p.d + 1) :=
    ⟨e24_cappedEventLocal_of_meas p hA.2.1 hB.2.1 _ (fun cc AH z _ =>
        e24_nullMeasurable_cappedEvent p hA.2.1.borel hB.2.1.borel _ z _ cc AH),
      e24_crossingEventLocal_of_balls p hA.2.1 hballsA _⟩
  exact e24_denseLabels_of_locality_strong p hA hB (e24PowerProfile_nonneg p) (by norm_num)
    (by linarith) hloc (e24_middleCrossing_strong p hA)

end PositiveQMetric
