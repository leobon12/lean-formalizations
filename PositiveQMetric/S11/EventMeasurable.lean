import PositiveQMetric.S11.E24SourceUnitAll
import PositiveQMetric.S11.EventTransfer
import PositiveQMetric.S12.RationalCube

/-!
# Measurability of S11's event sets

Packet PR-SV-11 round 8. S11's attachment and connector events for the normalized prelimit metric
at a cutoff `s` (`S11EventsAt p s h …`) form a measurable set of distributions `h`, whenever the
band and the working set lie in a compact set. This discharges the field `measurable_events` of
`S11UnitProp112`: `S11UnitProp112.mkOfFields` builds that structure without it.

Proof (a `G_δ` argument through the measurable map `h ↦ h ∗ ρ_s`):

* `contExtMetric_prelimit_diff` (prelimit Weyl identity for two distributions): the normalized
  prelimit metric of `h'` is the `e^{ξ (h' ∗ ρ_s - h ∗ ρ_s)}`-weighting of that of `h`;
* `s11_events_diff`: so if `h' ∗ ρ_s - h ∗ ρ_s` lies in `[lo, lo + M]` on the band and the working
  set, the events for `h` with constant `C₀` give those for `h'` with constant `e^{ξ M} C₀`;
* `s11_events_of_slack`: the events with constants arbitrarily close to `C₀` above give the events
  with `C₀` (arms have finite length);
* the set of `h'` with `|h' ∗ ρ_s - h ∗ ρ_s| < 1/(j+1)` on a compact set is the preimage of an
  open set of `C(Space, ℝ)` (compact-open topology, Borel σ-algebra); so the event set is the
  countable intersection over `j` of preimages of open sets (`measurableSet_s11EventsAt`).
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal NNReal
open HigherDimLQGMetric (addFun ofCont)
open HigherDimLFPP (Rd ratPt)
open LQGMetric.MetricGeometry

namespace PositiveQMetric

section Weyl

open HigherDimLQGMetric

/-- **Prelimit Weyl identity for two distributions.** The intrinsic distance in an open `V` of
the `e^{ξ (h' ∗ ρ_ε - h ∗ ρ_ε)}`-weighting of the global LFPP metric of `h` is the constrained
LFPP distance of `h'`. -/
theorem approximation_weighted_internal_eq_lfppDistanceIn_diff {d : ℕ} (ξ : ℝ)
    (ρ : Mollifier d) (ε : Scale) (h h' : Distribution d)
    {V : Set (Space d)} (hV : IsOpen V) (x y : V) :
    ((approximationLSCMetric ξ ρ ε h).toExtMetric.weighted
        (fun z => Real.exp (ξ * (mollifiedField ρ ε h' - mollifiedField ρ ε h) z))
        (continuous_approximation_weight ξ ρ ε h _
          (Real.continuous_exp.comp (continuous_const.mul
            (mollifiedField ρ ε h' - mollifiedField ρ ε h).continuous)))
        (fun _ => Real.exp_pos _)).internal V (x, y) =
      lfppDistanceIn ξ ρ ε h' V x y := by
  let E := (approximationLSCMetric ξ ρ ε h).toExtMetric
  let L := lfppMetric ξ ρ ε h
  let ψ := mollifiedField ρ ε h' - mollifiedField ρ ε h
  rw [ExtMetric.internal_weighted]
  let e : E.Space ≃ L.Space :=
    { toFun := fun a => L.pt (E.val a)
      invFun := fun b => E.pt (L.unpt b)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have he : ∀ a b, edist (e a) (e b) = edist a b := by
    intro a b
    exact lfppMetric_edist ξ ρ ε h (E.val a) (E.val b)
  have hstep1 : E.weightedDistOn (fun z => Real.exp (ξ * ψ z)) V (x, y) =
      weylDistOn (L.weylWeight ξ ψ) (L.pt '' V) (L.pt x) (L.pt y) := by
    unfold ExtMetric.weightedDistOn
    have h1 := weylDistOn_image_isometry e he (L.weylWeight ξ ψ) (E.pt '' V)
      (E.pt (x, y).1) (E.pt (x, y).2)
    have himg : e '' (E.pt '' V) = L.pt '' V := by
      ext z
      constructor
      · rintro ⟨_, ⟨u, hu, rfl⟩, rfl⟩
        exact ⟨u, hu, rfl⟩
      · rintro ⟨u, hu, rfl⟩
        exact ⟨E.pt u, ⟨u, hu, rfl⟩, rfl⟩
    rw [himg] at h1
    exact h1.symm
  have hL : L.IsLength := lfppMetric_isLength ξ ρ ε h
  have hstep2 : weylDistOn (L.weylWeight ξ ψ) (L.pt '' V) (L.pt x) (L.pt y) =
      (fieldLfppMetric ξ (mollifiedField ρ ε h')).internal V x y := by
    rw [← weylMetric_internal_eq_weylDistOn hL hV]
    rw [l8_fieldLfppMetric_eq_weyl ξ (mollifiedField ρ ε h) (mollifiedField ρ ε h')]
    rfl
  rw [hstep1, hstep2, ← weightedDistanceIn_eq_internal ξ _ hV]
  rfl

/-- **Normalized prelimit Weyl identity for two distributions.** -/
theorem normalizedApproximation_weighted_internal_diff {d : ℕ} (ξ : ℝ)
    (ρ : Mollifier d) (ε c : Scale) (h h' : Distribution d)
    {V : Set (Space d)} (hV : IsOpen V) (x y : V) :
    ((normalizedApproximation ξ ρ ε c h).weighted
        (fun z => Real.exp (ξ * (mollifiedField ρ ε h' - mollifiedField ρ ε h) z))
        ((Real.continuous_exp.comp (continuous_const.mul
            (mollifiedField ρ ε h' - mollifiedField ρ ε h).continuous)).comp
          (continuous_normalizedApproximation_val ξ ρ ε c h))
        (fun _ => Real.exp_pos _)).internal V (x, y) =
      ENNReal.ofReal c.1⁻¹ * lfppDistanceIn ξ ρ ε h' V x y := by
  let E := (approximationLSCMetric ξ ρ ε h).toExtMetric
  let w : Space d → ℝ := fun z =>
    Real.exp (ξ * (mollifiedField ρ ε h' - mollifiedField ρ ε h) z)
  have hwc : Continuous w := Real.continuous_exp.comp (continuous_const.mul
    (mollifiedField ρ ε h' - mollifiedField ρ ε h).continuous)
  have hcpos : 0 < c.1⁻¹ := inv_pos.mpr c.2
  have hcomp1 := E.weighted_comp (fun _ => c.1⁻¹) w continuous_const
    (continuous_approximation_weight ξ ρ ε h w hwc) (fun _ => hcpos) (fun _ => Real.exp_pos _)
  have hcomp2 := E.weighted_comp w (fun _ => c.1⁻¹)
    (continuous_approximation_weight ξ ρ ε h w hwc) continuous_const
    (fun _ => Real.exp_pos _) (fun _ => hcpos)
  have hfun : (fun z => w z * c.1⁻¹) = (fun z => c.1⁻¹ * w z) := funext fun z => mul_comm _ _
  change ((E.weighted (fun _ => c.1⁻¹) continuous_const (fun _ => hcpos)).weighted w _ _).internal
    V (x, y) = _
  rw [hcomp1, E.weighted_congr hfun _ ((continuous_const).mul
      (continuous_approximation_weight ξ ρ ε h w hwc))
      _ (fun z => mul_pos hcpos (Real.exp_pos _)), ← hcomp2,
    ExtMetric.internal_weighted_const _ hcpos,
    approximation_weighted_internal_eq_lfppDistanceIn_diff ξ ρ ε h h' hV x y]

/-- The normalized approximation of `h'` is a weighting of that of `h`. -/
theorem normalizedApproximation_diff {d : ℕ} (ξ : ℝ) (ρ : Mollifier d) (ε c : Scale)
    (h h' : Distribution d)
    (hw : Continuous ((fun z => Real.exp (ξ * (mollifiedField ρ ε h' - mollifiedField ρ ε h) z)) ∘
      (normalizedApproximation ξ ρ ε c h).val))
    (hpos : ∀ z, 0 < Real.exp (ξ * (mollifiedField ρ ε h' - mollifiedField ρ ε h) z)) :
    normalizedApproximation ξ ρ ε c h' =
      (normalizedApproximation ξ ρ ε c h).weighted
        (fun z => Real.exp (ξ * (mollifiedField ρ ε h' - mollifiedField ρ ε h) z)) hw hpos := by
  ext z
  have hW := (normalizedApproximation ξ ρ ε c h).weighted_isLength
    (fun z => Real.exp (ξ * (mollifiedField ρ ε h' - mollifiedField ρ ε h) z)) hw hpos
  rw [← ExtMetric.internal_univ _ hW z.1 z.2,
    normalizedApproximation_weighted_internal_diff ξ ρ ε c h h' isOpen_univ,
    normalizedApproximation_apply]
  rfl

end Weyl

end PositiveQMetric

namespace PositiveQMetric.S11

open Assembly

/-- **The normalized prelimit metric of `h'` is the `e^{ξ (h' ∗ ρ_ε - h ∗ ρ_ε)}`-weighting of that
of `h`.** -/
theorem contExtMetric_prelimit_diff (p : Parameters) (ε : Scale) (h h' : Distribution p.d)
    (hw : Continuous ((fun z => Real.exp (p.ξ.1 *
      (mollifiedField p.ρ ε h' - mollifiedField p.ρ ε h) z)) ∘
      (contExtMetric (prelimitMetric p ε h)).val))
    (hpos : ∀ z, 0 < Real.exp (p.ξ.1 * (mollifiedField p.ρ ε h' - mollifiedField p.ρ ε h) z)) :
    contExtMetric (prelimitMetric p ε h') =
      (contExtMetric (prelimitMetric p ε h)).weighted
        (fun z => Real.exp (p.ξ.1 * (mollifiedField p.ρ ε h' - mollifiedField p.ρ ε h) z))
        hw hpos := by
  have hw' : Continuous ((fun z => Real.exp (p.ξ.1 *
      (mollifiedField p.ρ ε h' - mollifiedField p.ρ ε h) z)) ∘
      (normalizedApproximation p.ξ.1 p.ρ ε ⟨a p ε, a_pos p ε⟩ h).val) := by
    rw [← contExtMetric_prelimit_eq_normalized]; exact hw
  ext z
  rw [ExtMetric.weighted_apply, contExtMetric_prelimit_eq_normalized p ε h,
    contExtMetric_prelimit_eq_normalized p ε h',
    normalizedApproximation_diff p.ξ.1 p.ρ ε _ h h' hw' hpos, ExtMetric.weighted_apply]

/-- **Transfer of S11's events between two distributions.** If `h' ∗ ρ_ε - h ∗ ρ_ε` lies in
`[lo, lo + M]` on the band and on the working set, S11's events for `h` with constant `C₀` give
those for `h'` with constant `e^{ξ M} C₀`. -/
theorem s11_events_diff (p : Parameters) (ε : Scale) (h h' : Distribution p.d)
    {inner outer : RationalCube p.d} {K : Set (Space p.d)}
    {F : Finset (Fin p.d → ℚ)} {C0 : ℝ≥0} {lo M : ℝ}
    (hlo : ∀ x ∈ B_band inner outer,
      lo ≤ (mollifiedField p.ρ ε h' - mollifiedField p.ρ ε h) x)
    (hhi : ∀ x ∈ K, (mollifiedField p.ρ ε h' - mollifiedField p.ρ ε h) x ≤ lo + M)
    (hev : S11EventsAt p ε h inner outer K F C0) :
    S11EventsAt p ε h' inner outer K F (Real.toNNReal (Real.exp (p.ξ.1 * M)) * C0) := by
  set D := contExtMetric (prelimitMetric p ε h) with hDdef
  have hDlen : D.IsLength := contExtMetric_isLength _ (prelimitMetric_isLength p ε h)
  let ψ := mollifiedField p.ρ ε h' - mollifiedField p.ρ ε h
  let w : Space p.d → ℝ := fun z => Real.exp (p.ξ.1 * ψ z)
  have hw : Continuous (w ∘ D.val) :=
    (Real.continuous_exp.comp (continuous_const.mul ψ.continuous)).comp
      (continuous_contExtMetric_val _)
  have hpos : ∀ z, 0 < w z := fun z => Real.exp_pos _
  have hξ : 0 ≤ p.ξ.1 := p.ξ.2.le
  have hwlo : ∀ x ∈ B_band inner outer, Real.exp (p.ξ.1 * lo) ≤ w x := fun x hx =>
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (hlo x hx) hξ)
  have hwhi : ∀ x ∈ K, w x ≤ Real.exp (p.ξ.1 * (lo + M)) := fun x hx =>
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (hhi x hx) hξ)
  have hratio : Real.exp (p.ξ.1 * (lo + M)) / Real.exp (p.ξ.1 * lo) =
      Real.exp (p.ξ.1 * M) := by
    rw [← Real.exp_sub]; congr 1; ring
  have heq := contExtMetric_prelimit_diff p ε h h' hw hpos
  unfold S11EventsAt
  rw [heq]
  have h1 := s11_attachment_weighted D hDlen w hw hpos (Real.exp_pos _) hwlo hwhi hev.1
  have h2 := s11_connector_weighted D hDlen w hw hpos (Real.exp_pos _) hwlo hwhi hev.2
  rw [hratio] at h1 h2
  exact ⟨h1, h2⟩

/-- The real inequality behind the slack lemmas. -/
theorem slack_ennreal_le {C C0 : ℝ≥0} {L : ℝ≥0∞} (hL : L ≠ ∞) {η : ℝ} (hη : 0 < η)
    (hC : (C : ℝ) ≤ C0 + η / (2 * (L.toReal + 1))) :
    (C : ℝ≥0∞) * L + ENNReal.ofReal (η / 2) ≤ (C0 : ℝ≥0∞) * L + ENNReal.ofReal η := by
  set Lr := L.toReal with hLr
  have hL0 : 0 ≤ Lr := ENNReal.toReal_nonneg
  have hLe : L = ENNReal.ofReal Lr := (ENNReal.ofReal_toReal hL).symm
  rw [hLe, ← ENNReal.ofReal_coe_nnreal (p := C), ← ENNReal.ofReal_coe_nnreal (p := C0),
    ← ENNReal.ofReal_mul (NNReal.coe_nonneg C), ← ENNReal.ofReal_mul (NNReal.coe_nonneg C0),
    ← ENNReal.ofReal_add (mul_nonneg (NNReal.coe_nonneg C) hL0) (by positivity),
    ← ENNReal.ofReal_add (mul_nonneg (NNReal.coe_nonneg C0) hL0) hη.le]
  apply ENNReal.ofReal_le_ofReal
  have h1 : (C : ℝ) * Lr ≤ (C0 + η / (2 * (Lr + 1))) * Lr := mul_le_mul_of_nonneg_right hC hL0
  have h2 : η / (2 * (Lr + 1)) * Lr ≤ η / 2 := by
    rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  nlinarith

/-- **Slack for the attachment event.** -/
theorem attachment_of_slack {d : ℕ} (D : ExtMetric (Space d)) {inner outer : RationalCube d}
    {K : Set (Space d)} {F : Finset (Fin d → ℚ)} {C0 : ℝ≥0}
    (hs : ∀ δ : ℝ, 0 < δ → ∃ C : ℝ≥0, (C : ℝ) ≤ C0 + δ ∧
      S11PrelimitAttachmentEvent D inner outer K F C) :
    S11PrelimitAttachmentEvent D inner outer K F C0 := by
  intro P a b hP η hη
  have hL : D.len P a b ≠ ∞ := hP.2.1.ne
  obtain ⟨C, hC, hA⟩ := hs (η / (2 * ((D.len P a b).toReal + 1))) (by positivity)
  obtain ⟨t, ht, q, hq, γ, hγK, hγ⟩ := hA P a b hP (η / 2) (by positivity)
  exact ⟨t, ht, q, hq, γ, hγK, hγ.trans (slack_ennreal_le hL hη hC)⟩

/-- **Slack for the connector event.** -/
theorem connector_of_slack {d : ℕ} (D : ExtMetric (Space d)) {inner outer : RationalCube d}
    {K : Set (Space d)} {C0 : ℝ≥0}
    (hs : ∀ δ : ℝ, 0 < δ → ∃ C : ℝ≥0, (C : ℝ) ≤ C0 + δ ∧
      S11PrelimitConnectorEvent D inner outer K C) :
    S11PrelimitConnectorEvent D inner outer K C0 := by
  intro P R a b c e hP hR η hη
  have hL : D.len P a b + D.len R c e ≠ ∞ := ENNReal.add_ne_top.2 ⟨hP.2.1.ne, hR.2.1.ne⟩
  obtain ⟨C, hC, hA⟩ := hs (η / (2 * ((D.len P a b + D.len R c e).toReal + 1))) (by positivity)
  obtain ⟨s, hs', t, ht, γ, hγK, hγ⟩ := hA P R a b c e hP hR (η / 2) (by positivity)
  exact ⟨s, hs', t, ht, γ, hγK, hγ.trans (slack_ennreal_le hL hη hC)⟩

/-- **Slack for S11's events.** -/
theorem s11_events_of_slack (p : Parameters) (ε : Scale) (h : Distribution p.d)
    {inner outer : RationalCube p.d} {K : Set (Space p.d)} {F : Finset (Fin p.d → ℚ)}
    {C0 : ℝ≥0}
    (hs : ∀ δ : ℝ, 0 < δ → ∃ C : ℝ≥0, (C : ℝ) ≤ C0 + δ ∧
      S11EventsAt p ε h inner outer K F C) :
    S11EventsAt p ε h inner outer K F C0 :=
  ⟨attachment_of_slack _ fun δ hδ => (hs δ hδ).imp fun _ hC => ⟨hC.1, hC.2.1⟩,
    connector_of_slack _ fun δ hδ => (hs δ hδ).imp fun _ hC => ⟨hC.1, hC.2.2⟩⟩

/-- The constants `e^{2ξ/(j+1)} C₀` come arbitrarily close to `C₀` from above. -/
theorem exists_exp_const_le (ξ : ℝ) (C0 : ℝ≥0) {δ : ℝ} (hδ : 0 < δ) :
    ∃ j : ℕ, ((Real.toNNReal (Real.exp (ξ * (2 * (1 / ((j : ℝ) + 1))))) * C0 : ℝ≥0) : ℝ) ≤
      C0 + δ := by
  have ht : Tendsto (fun j : ℕ => Real.exp (ξ * (2 * (1 / ((j : ℝ) + 1)))) * (C0 : ℝ)) atTop
      (𝓝 (Real.exp (ξ * (2 * 0)) * (C0 : ℝ))) :=
    ((Real.continuous_exp.tendsto _).comp
      ((tendsto_one_div_add_atTop_nhds_zero_nat.const_mul 2).const_mul ξ)).mul_const _
  rw [mul_zero, mul_zero, Real.exp_zero, one_mul] at ht
  obtain ⟨j, hj⟩ := ((tendsto_order.1 ht).2 (C0 + δ) (by linarith)).exists
  refine ⟨j, ?_⟩
  rw [NNReal.coe_mul, Real.coe_toNNReal _ (Real.exp_pos _).le]
  exact hj.le

/-- **S11's event sets are measurable.** If the band and the working set lie in a compact set,
the set of distributions `h` for which the normalized prelimit metric at cutoff `ε` satisfies
S11's attachment and connector events is measurable. -/
theorem measurableSet_s11EventsAt (p : Parameters) (ε : Scale) (inner outer : RationalCube p.d)
    (K : Set (Space p.d)) (F : Finset (Fin p.d → ℚ)) (C0 : ℝ≥0) {K' : Set (Space p.d)}
    (hK' : IsCompact K') (hband : B_band inner outer ⊆ K') (hK : K ⊆ K') :
    MeasurableSet {h : Distribution p.d | S11EventsAt p ε h inner outer K F C0} := by
  set E := {h : Distribution p.d | S11EventsAt p ε h inner outer K F C0} with hEdef
  let φ := mollifiedField p.ρ ε
  let η : ℕ → ℝ := fun j => 1 / ((j : ℝ) + 1)
  have hη : ∀ j, 0 < η j := fun j => by positivity
  let O : ℕ → C(Space p.d, ℝ) → Set C(Space p.d, ℝ) := fun j f =>
    (fun g => g - f) ⁻¹' {g : C(Space p.d, ℝ) | MapsTo g K' (Metric.ball 0 (η j))}
  have hO : ∀ j f, IsOpen (O j f) := fun j f =>
    (ContinuousMap.isOpen_setOfPred_mapsTo hK' Metric.isOpen_ball).preimage
      (continuous_sub_right f)
  let Uj : ℕ → Set (Distribution p.d) := fun j => φ ⁻¹' (⋃ h ∈ E, O j (φ h))
  have hUj : ∀ j, MeasurableSet (Uj j) := fun j =>
    measurable_mollifiedField p.ρ ε (isOpen_biUnion fun h _ => hO j _).measurableSet
  have hEq : E = ⋂ j, Uj j := by
    ext h'
    constructor
    · intro hh'
      refine mem_iInter.2 fun j => mem_preimage.2 (mem_biUnion hh' ?_)
      intro x _
      simp only [sub_self, ContinuousMap.zero_apply]
      exact Metric.mem_ball_self (hη j)
    · intro hh'
      refine s11_events_of_slack p ε h' fun δ hδ => ?_
      obtain ⟨j, hj⟩ := exists_exp_const_le p.ξ.1 C0 hδ
      refine ⟨_, hj, ?_⟩
      have hj' := mem_iInter.1 hh' j
      simp only [Uj, mem_preimage, mem_iUnion] at hj'
      obtain ⟨h, hhE, hmaps⟩ := hj'
      have hbd : ∀ x ∈ K', |(mollifiedField p.ρ ε h' - mollifiedField p.ρ ε h) x| < η j := by
        intro x hx
        have := hmaps hx
        rwa [mem_ball_zero_iff, Real.norm_eq_abs] at this
      refine s11_events_diff p ε h h' (lo := -η j) (M := 2 * η j) (fun x hx => ?_)
        (fun x hx => ?_) hhE
      · have := hbd x (hband hx)
        linarith [neg_abs_le ((mollifiedField p.ρ ε h' - mollifiedField p.ρ ε h) x)]
      · have := hbd x (hK hx)
        linarith [le_abs_self ((mollifiedField p.ρ ε h' - mollifiedField p.ρ ε h) x)]
  rw [hEq]
  exact MeasurableSet.iInter hUj

end PositiveQMetric.S11

#print axioms PositiveQMetric.approximation_weighted_internal_eq_lfppDistanceIn_diff
#print axioms PositiveQMetric.S11.contExtMetric_prelimit_diff
#print axioms PositiveQMetric.S11.s11_events_diff
#print axioms PositiveQMetric.S11.s11_events_of_slack
#print axioms PositiveQMetric.S11.measurableSet_s11EventsAt

namespace PositiveQMetric.S11

open Assembly

/-- **The template's event sets are measurable** (the field `measurable_events` of
`S11UnitProp112`): the band and the working set lie in the closed outer cubes. -/
theorem s11_template_events_measurable (p : Parameters) (a1 a0 b0 b1 : {r : ℚ // 0 < r})
    (menu : (Fin p.d → ℚ) → ℕ → Finset (Fin p.d → ℚ)) (s : Scale) (m : ℕ)
    (q : Fin p.d → ℚ) (C : ℝ≥0) :
    MeasurableSet {h : Distribution p.d | S11EventsAt p s h
      (s11AnnularInner a0 (s11DyadicAnnulus q m)) (s11AnnularOuter b0 (s11DyadicAnnulus q m))
      (B_band (s11AnnularInner a1 (s11DyadicAnnulus q m))
        (s11AnnularOuter b1 (s11DyadicAnnulus q m))) (menu q m) C} :=
  measurableSet_s11EventsAt p s _ _ _ _ C
    ((RationalCube.isCompact_closedSet _).union (RationalCube.isCompact_closedSet _))
    (fun _ hx => Or.inl hx.1) (fun _ hx => Or.inr hx.1)

/-- **`S11UnitProp112` without the field `measurable_events`** (proved:
`s11_template_events_measurable`). The named inputs are `unit_small` (Proposition 11.2 at unit
scale for the fine field) and `permitted` (Lemma 2.9's locality at allowed cutoffs). -/
structure S11UnitProp112Core (p : Parameters) where
  a1 : {r : ℚ // 0 < r}
  a0 : {r : ℚ // 0 < r}
  b0 : {r : ℚ // 0 < r}
  b1 : {r : ℚ // 0 < r}
  lt10 : a1.1 < a0.1
  lt00 : a0.1 < b0.1
  lt01 : b0.1 < b1.1
  menu : (Fin p.d → ℚ) → ℕ → Finset (Fin p.d → ℚ)
  Θ₀ : Type
  C0 : Θ₀ → ℝ≥0
  /-- Lemma 2.9's split factor `γ` (split scale `γ r`). -/
  γ : Scale
  /-- The allowed cutoff ratio: cutoffs `s ≤ s₀ r` at radius `r`. -/
  s₀ : ℝ
  hs₀ : 0 < s₀
  menuSize : ℕ
  menu_card : ∀ z m, (menu z m).card ≤ menuSize
  menuRadius : ℝ
  menu_close : ∀ z m, ∀ v ∈ menu z m,
    dist (ratPt v) (ratPt z) ≤ menuRadius * (1 / 2 : ℝ) ^ m
  /-- Covariant menus: the menu at `(q, m)` contains the scaled, translated unit menu. -/
  menu_covariant : ∀ q m, ∀ v ∈ menu 0 0, ∃ w ∈ menu q m,
    (dyScale m).1 • ratPt v + ratPt q = ratPt w
  la : ℝ
  lb : ℝ
  δ : ℝ
  hla : 0 < la
  hlab : la < lb
  hδ : 0 ≤ δ
  hδsmall : δ < la / 8
  U : Set (Rd p.d)
  hU : ∀ u ∈ U, la < ‖WithLp.ofLp u‖ ∧ ‖WithLp.ofLp u‖ < lb
  /-- Named input: **Proposition 11.2 at unit scale** for the fine field below `γ`, uniformly
  over the cutoffs `s ≤ s₀`. -/
  unit_small : ∀ qq : ℝ, 0 < qq → ∃ θ : Θ₀, ∀ s : Scale, s.1 ≤ s₀ →
    srcP.real {ω | srcFineAt p.d γ ω ∉ {h : Distribution p.d | S11EventsAt p s h
      (s11AnnularInner a0 (s11DyadicAnnulus 0 0)) (s11AnnularOuter b0 (s11DyadicAnnulus 0 0))
      (B_band (s11AnnularInner a1 (s11DyadicAnnulus 0 0))
        (s11AnnularOuter b1 (s11DyadicAnnulus 0 0))) (menu 0 0) (C0 θ)}} ≤ qq
  /-- Named input: **Lemma 2.9's locality** of the fine-failure labels at allowed cutoffs. A
  label is given by a radius `r`, a centre `z` and an optional cutoff `o` (`none`: the empty
  label). At a template pair `(r, z) = (2^{-m}, q)` with an allowed cutoff `s ≤ s₀ 2^{-m}`, the
  label is the failure of S11's events at cutoff `s` for the fine field below `γ 2^{-m}`, with
  the constant `e^{2ξθ₂} C0(θ₁)`; otherwise it is empty. -/
  permitted : ∀ (θ : Θ₀ × ℕ) {N : ℕ} (r : Fin N → Scale) (z : Fin N → Rd p.d)
    (o : Fin N → Option Scale),
    (∀ i s, o i = some s → ∀ m q, srcDecode (r i) (z i) = some (m, q) →
      s.1 ≤ s₀ * (dyScale m).1) →
    Pairwise (fun i j => Disjoint (e24Footprint U δ (z i) (r i))
      (e24Footprint U δ (z j) (r j))) →
    E24PermittedLabels srcP (srcW p.d) (fun i => e24Footprint U δ (z i) (r i))
      (fun i => e24SplitScale γ (r i))
      (fun i => match o i, srcDecode (r i) (z i) with
        | some s, some (m, q) =>
          {ω | srcFineAt p.d (e24SplitScale γ (dyScale m)) ω ∉
            {h : Distribution p.d | S11EventsAt p s h
              (s11AnnularInner a0 (s11DyadicAnnulus q m))
              (s11AnnularOuter b0 (s11DyadicAnnulus q m))
              (B_band (s11AnnularInner a1 (s11DyadicAnnulus q m))
                (s11AnnularOuter b1 (s11DyadicAnnulus q m))) (menu q m)
              (Real.toNNReal (Real.exp (p.ξ.1 * (2 * (θ.2 : ℝ)))) * C0 θ.1)}}
        | _, _ => ∅)

/-- The cutoff-free unit-scale input, with the measurability field filled by
`s11_template_events_measurable`. -/
def S11UnitProp112Core.toUnit {p : Parameters} (U : S11UnitProp112Core p) : S11UnitProp112 p :=
  { U with
    measurable_events := fun s m q C =>
      s11_template_events_measurable p U.a1 U.a0 U.b0 U.b1 U.menu s m q C }

/-- **`S11Prop112A` along every cutoff sequence** from `S11UnitProp112Core`. -/
theorem s11Prop112A_of_unitCore {p : Parameters} (U : S11UnitProp112Core p)
    {ε : ℕ → Scale} (hε : Tendsto ε atTop smallScales) : Nonempty (S11Prop112A p ε) :=
  s11Prop112A_of_unit U.toUnit ε hε

end PositiveQMetric.S11

#print axioms PositiveQMetric.S11.s11_template_events_measurable
#print axioms PositiveQMetric.S11.S11UnitProp112Core.toUnit
#print axioms PositiveQMetric.S11.s11Prop112A_of_unitCore
