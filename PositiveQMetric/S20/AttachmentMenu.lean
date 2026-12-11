import PositiveQMetric.S20.Anchors
import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
import Mathlib.Topology.ContinuousMap.Compact
import LQGMetric.Metric.CurveNatural

/-!
# A finite rational menu for actual crossing arms

SV-20.14, Proposition 13.42, paper pp. 92–93, text lines 4878–4885.
The closed crossing condition retains both opposite endpoints. Its compact
superspace includes limits touching the boundary of the attachment band;
the germ charts and all selected access paths remain inside the open band.
The only inputs are intrinsic rational density (SV-11.16) and bounded-path
germ access (SV-11.23 / Lemma 13.12), both from `S12.Inputs`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology BoundedContinuousFunction
open scoped ENNReal NNReal
open LQGMetric.MetricGeometry
open HigherDimLFPP.DGZ (obox)

namespace PositiveQMetric

/-- Closed opposite-endpoint arm codes, parametrized on the unit interval.
The speed bound is in the actual extended metric, not the ambient metric. -/
def attachmentArmFamily {d : ℕ} (E : ExtMetric (Space d)) (M : ℝ≥0)
    (K F₀ F₁ : Set (Space d)) : Set (unitInterval →ᵇ Space d) :=
  {P | (∀ t, P t ∈ K) ∧ LipschitzWith M (E.pt ∘ P) ∧ P 0 ∈ F₀ ∧ P 1 ∈ F₁}

/-- Compact lower barriers give equicontinuity, and lower semicontinuity
closes the speed inequalities. Opposite endpoint pieces are retained. -/
theorem isCompact_attachmentArmFamily {d : ℕ} (E : LSCMetric (Space d))
    (M : ℝ≥0) {K F₀ F₁ : Set (Space d)} (hK : IsCompact K)
    (hF₀ : IsClosed F₀) (hF₁ : IsClosed F₁) :
    IsCompact (attachmentArmFamily E.toExtMetric M K F₀ F₁) := by
  classical
  let A := attachmentArmFamily E.toExtMetric M K F₀ F₁
  have hclosed : IsClosed A := by
    have hspeed : IsClosed {P : unitInterval →ᵇ Space d |
        LipschitzWith M (E.toExtMetric.pt ∘ P)} := by
      have heq : {P : unitInterval →ᵇ Space d |
          LipschitzWith M (E.toExtMetric.pt ∘ P)} =
          ⋂ s : unitInterval, ⋂ t : unitInterval,
            {P | E (P s, P t) ≤ (M : ℝ≥0∞) * edist s t} := by
        ext P
        simp only [mem_ofPred_eq, mem_iInter]
        rfl
      rw [heq]
      exact isClosed_iInter fun s => isClosed_iInter fun t =>
        (E.lowerSemicontinuous.comp
          ((continuous_eval_const s).prodMk (continuous_eval_const t))).isClosed_preimage
            _
    have hrange : IsClosed {P : unitInterval →ᵇ Space d | ∀ t, P t ∈ K} := by
      simp only [ofPred_forall]
      exact isClosed_iInter fun t => hK.isClosed.preimage (continuous_eval_const t)
    exact hrange.inter (hspeed.inter
      ((hF₀.preimage (continuous_eval_const 0)).inter
        (hF₁.preimage (continuous_eval_const 1))))
  have hequi : Equicontinuous ((↑) : A → unitInterval → Space d) := by
    intro s
    rw [Metric.equicontinuousAt_iff]
    intro ε hε
    obtain ⟨b, hb, hcontrol⟩ := E.compact_metric_controls_ambient hK hε
    refine ⟨b / ((M : ℝ) + 1), div_pos hb (by positivity), ?_⟩
    intro t ht P
    apply hcontrol _ (P.2.1 s) _ (P.2.1 t)
    have htime : dist s t < b / ((M : ℝ) + 1) := by
      simpa only [dist_comm] using ht
    have hprod := (lt_div_iff₀' (by positivity : (0 : ℝ) < (M : ℝ) + 1)).mp htime
    have hsmall : ENNReal.ofReal ((M : ℝ) * dist s t) < ENNReal.ofReal b := by
      apply (ENNReal.ofReal_lt_ofReal_iff hb).mpr
      nlinarith [M.property, dist_nonneg (x := s) (y := t)]
    apply (P.2.2.1 s t).trans_lt
    simpa only [edist_dist, ENNReal.ofReal_mul (show 0 ≤ (M : ℝ) from M.property),
      ENNReal.ofReal_coe_nnreal] using hsmall
  exact arzela_ascoli₂ K hK A hclosed (fun P t hP => hP.1 t) hequi

/-- A finite-distance access preserves nonsingularity, including when the
rational point coincides with the anchor. -/
private theorem nonsingular_of_access {d : ℕ} (E : ExtMetric (Space d))
    {U : Set (Space d)} {x q : U} (hx : E.Nonsingular x)
    (haccess : E.internal U (x, q) < ∞) : E.Nonsingular q := by
  by_cases heq : (q : Space d) = x
  · exact heq ▸ hx
  · refine ⟨x, Ne.symm heq, ?_⟩
    rw [ExtMetric.FiniteDist, E.comm]
    exact (E.le_internal U (x, q)).trans_lt haccess

/-- One crossing arm has an open neighborhood of arm codes sharing a fixed
rational port. Germ access selects a point of the tested arm itself. -/
theorem attachmentArm_local_port {d : ℕ} (E : LSCMetric (Space d))
    (hdensity : LocalIntrinsicRationalDensityInput E.toExtMetric)
    (hgerm : BoundedPathGermAccessInput E.toExtMetric)
    (M : ℝ≥0) {K U F₀ F₁ : Set (Space d)} (hU : IsOpen U)
    (hF₀U : F₀ ⊆ U) (hdisj : Disjoint F₀ F₁)
    {η : ℝ} (hη : 0 < η) (P : unitInterval →ᵇ Space d)
    (hP : P ∈ attachmentArmFamily E.toExtMetric M K F₀ F₁) :
    ∃ q : Fin d → ℚ, ∃ hq : HigherDimLFPP.ratPt q ∈ U,
      E.toExtMetric.Nonsingular (HigherDimLFPP.ratPt q) ∧
      ∃ V : Set (unitInterval →ᵇ Space d), IsOpen V ∧ P ∈ V ∧
        ∀ Q ∈ attachmentArmFamily E.toExtMetric M K F₀ F₁, Q ∈ V →
          ∃ t : unitInterval, ∃ ht : Q t ∈ U,
            E.toExtMetric.internal U
              (⟨Q t, ht⟩, ⟨HigherDimLFPP.ratPt q, hq⟩) < ENNReal.ofReal η := by
  have hneq : P 1 ≠ P 0 := by
    intro heq
    exact Set.disjoint_left.mp hdisj hP.2.2.1 (heq ▸ hP.2.2.2)
  have hns : E.toExtMetric.Nonsingular (P 0) := by
    refine ⟨P 1, hneq, ?_⟩
    exact (hP.2.1 0 1).trans_lt (ENNReal.mul_lt_top ENNReal.coe_lt_top (edist_lt_top _ _))
  have hxU : P 0 ∈ U := hF₀U hP.2.2.1
  obtain ⟨q, hq, hqaccess⟩ := hdensity U hU (P 0) hxU hns (η / 2) (by positivity)
  have hqns : E.toExtMetric.Nonsingular (HigherDimLFPP.ratPt q) :=
    nonsingular_of_access E.toExtMetric hns (hqaccess.trans ENNReal.ofReal_lt_top)
  let O := U \ {P 1}
  have hO : IsOpen O := hU.sdiff isClosed_singleton
  have hxO : P 0 ∈ O := ⟨hxU, fun he => hneq (mem_singleton_iff.mp he).symm⟩
  obtain ⟨ρ, R, hρ, _, _, hRO, hgate⟩ :=
    germAccessInput_of_boundedPathGermAccess E.toExtMetric hgerm
      (P 0) hns O hO hxO M (η / 2) (by positivity)
  let V : Set (unitInterval →ᵇ Space d) :=
    {Q | Q 0 ∈ obox (P 0) ρ} ∩ {Q | Q 1 ∉ closure (obox (P 0) R)}
  have hV : IsOpen V :=
    ((HigherDimLFPP.DGZ.isOpen_obox _ _).preimage (continuous_eval_const 0)).inter
      (isClosed_closure.isOpen_compl.preimage (continuous_eval_const 1))
  have hPV : P ∈ V := by
    refine ⟨HigherDimLFPP.DGZ.mem_obox_self _ hρ, fun he => ?_⟩
    exact (hRO he).2 (mem_singleton _)
  refine ⟨q, hq, hqns, V, hV, hPV, ?_⟩
  intro Q hQ hQV
  let γ : Path (E.toExtMetric.pt (Q 0)) (E.toExtMetric.pt (Q 1)) :=
    ⟨⟨E.toExtMetric.pt ∘ Q, hQ.2.1.continuous⟩, rfl, rfl⟩
  let RQ : ℝ → Space d := E.toExtMetric.val ∘ γ.extend
  have hRQ : E.toExtMetric.IsCurve RQ 0 1 :=
    ⟨zero_le_one, γ.continuous_extend.continuousOn⟩
  have hLip : LipschitzOnWith M (E.toExtMetric.pt ∘ RQ) (Icc (0 : ℝ) 1) := by
    intro s hs t ht
    change edist (γ.extend s) (γ.extend t) ≤ M * edist s t
    rw [γ.extend_apply hs, γ.extend_apply ht]
    exact hQ.2.1 ⟨s, hs⟩ ⟨t, ht⟩
  have hlen : E.toExtMetric.len RQ 0 1 ≤ ENNReal.ofReal M := by
    simpa only [sub_zero, mul_one] using s20_len_le_of_lipschitz E.toExtMetric hLip
  have hcont : ContinuousOn RQ (Icc 0 1) := by
    change ContinuousOn (IccExtend zero_le_one Q) (Icc 0 1)
    exact Q.continuous.Icc_extend'.continuousOn
  obtain ⟨t, ht, hRt, hacc⟩ := hgate RQ 0 1 hRQ hcont hlen
    ⟨0, ⟨le_rfl, zero_le_one⟩, by simpa [RQ] using hQV.1⟩
    ⟨1, ⟨zero_le_one, le_rfl⟩, by simpa [RQ] using (fun he => hQV.2 (subset_closure he))⟩
  have hQt : RQ t = Q ⟨t, ht⟩ := by
    dsimp [RQ]
    rw [γ.extend_apply ht]
    rfl
  have hQtU : Q ⟨t, ht⟩ ∈ U := hQt ▸ hRt.1
  refine ⟨⟨t, ht⟩, hQtU, ?_⟩
  have haccU : E.toExtMetric.internal U (⟨Q ⟨t, ht⟩, hQtU⟩, ⟨P 0, hxU⟩) <
      ENNReal.ofReal (η / 2) := by
    have h := (E.toExtMetric.internal_anti (show O ⊆ U from sdiff_subset)
      ⟨RQ t, hRt⟩ ⟨P 0, hxO⟩).trans_lt hacc
    simpa only [hQt] using h
  apply (E.toExtMetric.internal_triangle U _ ⟨P 0, hxU⟩ _).trans_lt
  have hsum := ENNReal.add_lt_add haccU hqaccess
  simpa only [← ENNReal.ofReal_add (by positivity : 0 ≤ η / 2)
    (by positivity : 0 ≤ η / 2), add_halves] using hsum

/-- The finite subcover supplies one menu for every bounded-speed arm.
No intrinsic covering assertion is made about all ambient band points. -/
theorem exists_rational_menu_for_speed_bounded_arms {d : ℕ}
    (E : LSCMetric (Space d))
    (hdensity : LocalIntrinsicRationalDensityInput E.toExtMetric)
    (hgerm : BoundedPathGermAccessInput E.toExtMetric)
    (M : ℝ≥0) {K U F₀ F₁ : Set (Space d)}
    (hK : IsCompact K) (hU : IsOpen U)
    (hF₀ : IsClosed F₀) (hF₁ : IsClosed F₁)
    (hF₀U : F₀ ⊆ U) (hdisj : Disjoint F₀ F₁)
    {η : ℝ} (hη : 0 < η) :
    ∃ ports : Finset (Fin d → ℚ),
      (∀ q ∈ ports, HigherDimLFPP.ratPt q ∈ U ∧
        E.toExtMetric.Nonsingular (HigherDimLFPP.ratPt q)) ∧
      ∀ P ∈ attachmentArmFamily E.toExtMetric M K F₀ F₁,
        ∃ t : unitInterval, ∃ q ∈ ports, ∃ ht : P t ∈ U,
          ∃ hq : HigherDimLFPP.ratPt q ∈ U,
            E.toExtMetric.internal U
              (⟨P t, ht⟩, ⟨HigherDimLFPP.ratPt q, hq⟩) < ENNReal.ofReal η := by
  classical
  let A := attachmentArmFamily E.toExtMetric M K F₀ F₁
  have hlocal := fun P : A => attachmentArm_local_port E hdensity hgerm M
    hU hF₀U hdisj hη P P.2
  choose q hq hns V hVo hPV hworks using hlocal
  obtain ⟨s, hs⟩ := (isCompact_attachmentArmFamily E M hK hF₀ hF₁).elim_finite_subcover
    V hVo (fun P hP => mem_iUnion.mpr ⟨⟨P, hP⟩, hPV ⟨P, hP⟩⟩)
  refine ⟨s.image q, ?_, ?_⟩
  · intro r hr
    obtain ⟨P, _, rfl⟩ := Finset.mem_image.mp hr
    exact ⟨hq P, hns P⟩
  · intro P hP
    obtain ⟨Q, hQs, hPQ⟩ := mem_iUnion₂.mp (hs hP)
    obtain ⟨t, ht, hacc⟩ := hworks Q P hP hPQ
    exact ⟨t, q Q, Finset.mem_image.mpr ⟨Q, hQs, rfl⟩, ht, hq Q, hacc⟩

/-- SV-20.14 for actual finite arms, before specializing the geometric band.
Natural parametrization preserves the original image, so the selected
contact is recovered on the original arm, not just on an auxiliary curve. -/
theorem exists_rational_menu_for_finite_arms {d : ℕ}
    (E : LSCMetric (Space d))
    (hdensity : LocalIntrinsicRationalDensityInput E.toExtMetric)
    (hgerm : BoundedPathGermAccessInput E.toExtMetric)
    (M : ℝ≥0) {K U F₀ F₁ : Set (Space d)}
    (hK : IsCompact K) (hU : IsOpen U)
    (hF₀ : IsClosed F₀) (hF₁ : IsClosed F₁)
    (hF₀U : F₀ ⊆ U) (hdisj : Disjoint F₀ F₁)
    {η : ℝ} (hη : 0 < η) :
    ∃ ports : Finset (Fin d → ℚ),
      (∀ q ∈ ports, HigherDimLFPP.ratPt q ∈ U ∧
        E.toExtMetric.Nonsingular (HigherDimLFPP.ratPt q)) ∧
      ∀ (x y : E.toExtMetric.Space) (γ : Path x y),
        E.toExtMetric.val x ∈ F₀ → E.toExtMetric.val y ∈ F₁ →
        (∀ t, E.toExtMetric.val (γ t) ∈ K) →
        pathLength γ ≤ (M : ℝ≥0∞) →
        ∃ t : unitInterval, ∃ q ∈ ports,
          ∃ ht : E.toExtMetric.val (γ t) ∈ U,
          ∃ hq : HigherDimLFPP.ratPt q ∈ U,
            E.toExtMetric.internal U
              (⟨E.toExtMetric.val (γ t), ht⟩,
                ⟨HigherDimLFPP.ratPt q, hq⟩) < ENNReal.ofReal η := by
  obtain ⟨ports, hports, hmenu⟩ := exists_rational_menu_for_speed_bounded_arms
    E hdensity hgerm M hK hU hF₀ hF₁ hF₀U hdisj hη
  refine ⟨ports, hports, ?_⟩
  intro x y γ hx hy hγK hlen
  obtain ⟨δ, _hδlen, hδrange, hδlip⟩ := exists_lipschitz_path γ
    (ne_of_lt (hlen.trans_lt ENNReal.coe_lt_top))
  have hδK : ∀ t, E.toExtMetric.val (δ t) ∈ K := by
    intro t
    obtain ⟨u, he⟩ := hδrange (mem_range_self t)
    exact he ▸ hγK u
  have hcont : Continuous (E.toExtMetric.val ∘ δ) :=
    (E.uniformContinuousOn_val_compact hK).continuousOn.comp_continuous δ.continuous
      (fun t => ⟨E.toExtMetric.val (δ t), hδK t, rfl⟩)
  let P : unitInterval →ᵇ Space d := mkOfCompact ⟨E.toExtMetric.val ∘ δ, hcont⟩
  have hP : P ∈ attachmentArmFamily E.toExtMetric M K F₀ F₁ := by
    refine ⟨hδK, ?_, ?_, ?_⟩
    · exact hδlip.weaken (by simpa using ENNReal.toNNReal_mono ENNReal.coe_ne_top hlen)
    · simpa [P] using hx
    · simpa [P] using hy
  obtain ⟨t, q, hqports, ht, hq, hacc⟩ := hmenu P hP
  obtain ⟨u, hu⟩ := hδrange (mem_range_self t)
  have hval : E.toExtMetric.val (γ u) = P t := congrArg E.toExtMetric.val hu
  refine ⟨u, q, hqports, hval.symm ▸ ht, hq, ?_⟩
  simpa only [hval] using hacc

/-- The literal open sup-norm attachment band used in Proposition 13.42. -/
def attachmentBand (d : ℕ) : Set (Space d) :=
  {x | (13 : ℝ) / 5 < ‖WithLp.ofLp x‖ ∧ ‖WithLp.ofLp x‖ < (14 : ℝ) / 5}

theorem isOpen_attachmentBand (d : ℕ) : IsOpen (attachmentBand d) :=
  (isOpen_lt continuous_const (PiLp.continuous_ofLp _ _).norm).inter
    (isOpen_lt (PiLp.continuous_ofLp _ _).norm continuous_const)

/-- SV-20.14: one finite rational nonsingular menu works for every actual
canonical crossing arm of length at most `M` in the attachment band.
The two radii specify the fixed closed subband before any arm is tested.
In fact the conclusion holds for every metric-continuous finite arm. -/
theorem exists_attachment_menu {d : ℕ} (E : LSCMetric (Space d))
    (hdensity : LocalIntrinsicRationalDensityInput E.toExtMetric)
    (hgerm : BoundedPathGermAccessInput E.toExtMetric)
    (M : ℝ≥0) {η r₀ r₁ : ℝ} (hη : 0 < η)
    (hr₀ : (13 : ℝ) / 5 < r₀) (hr₀₁ : r₀ < r₁)
    (hr₁ : r₁ < (14 : ℝ) / 5) :
    ∃ ports : Finset (Fin d → ℚ),
      (∀ q ∈ ports, HigherDimLFPP.ratPt q ∈ attachmentBand d ∧
        E.toExtMetric.Nonsingular (HigherDimLFPP.ratPt q)) ∧
      ∀ (x y : E.toExtMetric.Space) (γ : Path x y),
        ‖WithLp.ofLp (E.toExtMetric.val x)‖ = r₀ →
        ‖WithLp.ofLp (E.toExtMetric.val y)‖ = r₁ →
        (∀ t, E.toExtMetric.val (γ t) ∈ attachmentBand d) →
        pathLength γ ≤ (M : ℝ≥0∞) →
        ∃ t : unitInterval, ∃ q ∈ ports,
          ∃ ht : E.toExtMetric.val (γ t) ∈ attachmentBand d,
          ∃ hq : HigherDimLFPP.ratPt q ∈ attachmentBand d,
            E.toExtMetric.internal (attachmentBand d)
              (⟨E.toExtMetric.val (γ t), ht⟩,
                ⟨HigherDimLFPP.ratPt q, hq⟩) < ENNReal.ofReal η := by
  let K : Set (Space d) := {x | ‖WithLp.ofLp x‖ ≤ (14 : ℝ) / 5}
  have hK : IsCompact K := by
    have heq : K = WithLp.toLp 2 ''
        Metric.closedBall (0 : Fin d → ℝ) ((14 : ℝ) / 5) := by
      ext x
      constructor
      · intro hx
        exact ⟨WithLp.ofLp x, by
          simpa [K, Metric.mem_closedBall, dist_zero_right] using hx,
          WithLp.toLp_ofLp 2 x⟩
      · rintro ⟨y, hy, rfl⟩
        simpa [K, Metric.mem_closedBall, dist_zero_right] using hy
    rw [heq]
    exact (isCompact_closedBall (0 : Fin d → ℝ) ((14 : ℝ) / 5)).image
      (PiLp.continuous_toLp _ _)
  let F₀ : Set (Space d) := {x | ‖WithLp.ofLp x‖ = r₀}
  let F₁ : Set (Space d) := {x | ‖WithLp.ofLp x‖ = r₁}
  have hF₀ : IsClosed F₀ := isClosed_eq (PiLp.continuous_ofLp _ _).norm continuous_const
  have hF₁ : IsClosed F₁ := isClosed_eq (PiLp.continuous_ofLp _ _).norm continuous_const
  have hF₀U : F₀ ⊆ attachmentBand d := by
    intro x hx
    change ‖WithLp.ofLp x‖ = r₀ at hx
    change (13 : ℝ) / 5 < ‖WithLp.ofLp x‖ ∧ ‖WithLp.ofLp x‖ < (14 : ℝ) / 5
    rw [hx]
    exact ⟨hr₀, hr₀₁.trans hr₁⟩
  have hdisj : Disjoint F₀ F₁ := by
    apply Set.disjoint_left.mpr
    intro x hx₀ hx₁
    exact hr₀₁.ne (hx₀.symm.trans hx₁)
  obtain ⟨ports, hports, hmenu⟩ := exists_rational_menu_for_finite_arms E hdensity hgerm M
    hK (isOpen_attachmentBand d) hF₀ hF₁ hF₀U hdisj hη
  refine ⟨ports, hports, ?_⟩
  intro x y γ hx hy hγ hlen
  exact hmenu x y γ hx hy (fun t => (hγ t).2.le) hlen

/-- The original-arm formulation of SV-20.14. A crossing may occur on any
subinterval of the arm, in either direction. The cap is its original `E` length,
and the selected parameter belongs to that same original parameter interval. -/
theorem exists_attachment_menu_for_crossing_curves {d : ℕ}
    (E : LSCMetric (Space d))
    (hdensity : LocalIntrinsicRationalDensityInput E.toExtMetric)
    (hgerm : BoundedPathGermAccessInput E.toExtMetric)
    (M : ℝ≥0) {η r₀ r₁ : ℝ} (hη : 0 < η)
    (hr₀ : (13 : ℝ) / 5 < r₀) (hr₀₁ : r₀ < r₁)
    (hr₁ : r₁ < (14 : ℝ) / 5) :
    ∃ ports : Finset (Fin d → ℚ),
      (∀ q ∈ ports, HigherDimLFPP.ratPt q ∈ attachmentBand d ∧
        E.toExtMetric.Nonsingular (HigherDimLFPP.ratPt q)) ∧
      ∀ (P : ℝ → Space d) (a b : ℝ), E.toExtMetric.IsCurve P a b →
        MapsTo P (Icc a b) (attachmentBand d) →
        E.toExtMetric.len P a b ≤ (M : ℝ≥0∞) →
        (∃ s ∈ Icc a b, ∃ t ∈ Icc a b,
          ‖WithLp.ofLp (P s)‖ = r₀ ∧ ‖WithLp.ofLp (P t)‖ = r₁) →
        ∃ u ∈ Icc a b, ∃ q ∈ ports, ∃ hu : P u ∈ attachmentBand d,
          ∃ hq : HigherDimLFPP.ratPt q ∈ attachmentBand d,
            E.toExtMetric.internal (attachmentBand d)
              (⟨P u, hu⟩, ⟨HigherDimLFPP.ratPt q, hq⟩) < ENNReal.ofReal η := by
  obtain ⟨ports, hports, hmenu⟩ := exists_attachment_menu E hdensity hgerm M
    hη hr₀ hr₀₁ hr₁
  refine ⟨ports, hports, ?_⟩
  intro P a b hP hPU hlen hcross
  obtain ⟨s, hs, t, ht, hsr₀, htr₁⟩ := hcross
  have hexists : ∃ γ : Path (E.toExtMetric.pt (P s)) (E.toExtMetric.pt (P t)),
      pathLength γ ≤ (M : ℝ≥0∞) ∧ Set.range γ ⊆ (E.toExtMetric.pt ∘ P) '' Icc a b := by
    rcases le_total s t with hst | hts
    · have hsub : Icc s t ⊆ Icc a b := Icc_subset_Icc hs.1 ht.2
      obtain ⟨γ, hγlen, hγrange⟩ := exists_path_of_curve hst (hP.2.mono hsub)
      refine ⟨γ, ?_, hγrange.trans (image_mono hsub)⟩
      rw [hγlen]
      exact (curveLength_mono (E.toExtMetric.pt ∘ P) hs.1 ht.2).trans hlen
    · have hsub : Icc t s ⊆ Icc a b := Icc_subset_Icc ht.1 hs.2
      obtain ⟨γ, hγlen, hγrange⟩ := exists_path_of_curve hts (hP.2.mono hsub)
      refine ⟨γ.symm, ?_, ?_⟩
      · rw [pathLength_symm, hγlen]
        exact (curveLength_mono (E.toExtMetric.pt ∘ P) ht.1 hs.2).trans hlen
      · rw [γ.symm_range]
        exact hγrange.trans (image_mono hsub)
  obtain ⟨γ, hγbound, hγrange⟩ := hexists
  have hγU : ∀ v, E.toExtMetric.val (γ v) ∈ attachmentBand d := by
    intro v
    obtain ⟨u, hu, heu⟩ := hγrange (mem_range_self v)
    exact (congrArg E.toExtMetric.val heu) ▸ hPU hu
  obtain ⟨v, q, hqports, hv, hq, hacc⟩ :=
    hmenu (E.toExtMetric.pt (P s)) (E.toExtMetric.pt (P t)) γ
      hsr₀ htr₁ hγU hγbound
  obtain ⟨u, hu, heu⟩ := hγrange (mem_range_self v)
  have heval : P u = E.toExtMetric.val (γ v) := congrArg E.toExtMetric.val heu
  refine ⟨u, hu, q, hqports, hPU hu, hq, ?_⟩
  simpa only [heval] using hacc

#print axioms isCompact_attachmentArmFamily
#print axioms attachmentArm_local_port
#print axioms exists_rational_menu_for_speed_bounded_arms
#print axioms exists_rational_menu_for_finite_arms
#print axioms exists_attachment_menu
#print axioms exists_attachment_menu_for_crossing_curves

end PositiveQMetric
