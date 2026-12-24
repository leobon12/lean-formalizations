import ChargeContinuity.B11Det
import ChargeContinuity.B11Cl
import ChargeContinuity.A7Skel
import StrongConfluence.NoiCanon

/-!
# `StB11`: the family is a family of exponential metrics

`main`: `Skel.StB11` from the statements `Skel.StA4u` (units), `Skel.StB2` (exits) and `Skel.StB6` (thin points have finite distance).

The clauses of `IsExponentialMetric` except `component` are the ones of Definition 1.1 for a field which is pinned by `ρ` (`B11Cl`). `component`:
1. `ae_component_X`: for `X`. After a change of units (`StA4u`) the exits from every point cost at least `e^{-εk}u_k` for all large `k` (`StB2`(a), Borel–Cantelli), so every path of finite length with two different ends meets a thin point (`B11Det`); all thin points have finite distances (`StB6`).
2. `component_pinned`: the pinned field has the law of `X + f`, `f` continuous, and `D^{X+f} = e^{tf}·D^X` has the finite distances of `D^X`.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory TopologicalSpace Set Filter Topology
open PositiveQMetric StrongConfluence
open NonposCharge (Setup intDist weylMet)
open AllChargeCovariance (IsAdmissible IsWholeSpaceField)
open ChargeContinuity.Skel
open scoped Distributions ENNReal NNReal

namespace ChargeContinuity.B11

variable {d : ℕ} [NeZero d] {K : NoiseKernel d}

/-! ### One finite component for `X` -/

omit [NeZero d] in
/-- in a locally regular metric for which every path with two different ends meets the set `T`, and all points of `T` have finite distances, any two points of `𝒞` have a finite distance -/
theorem finite_of_thin {D : ExtMetric (Space d)} (hD : Tkt.Reg D) {T : Set (Space d)} (hT : ∀ x ∈ T, ∀ y ∈ T, D (x, y) < ∞)
    (hmeet : ∀ (P : ℝ → Space d) (u v : ℝ), IsPath D P u v → P u ≠ P v → ∃ s ∈ Icc u v, P s ∈ T) : ∀ x ∈ finitePoints D, ∀ y ∈ finitePoints D, D (x, y) < ∞ := by
  have key : ∀ x ∈ finitePoints D, ∃ p ∈ T, D (x, p) < ∞ := fun x ⟨x', hne, hx⟩ => by
    rw [← Tkt.intDist_univ hD.isLength] at hx
    obtain ⟨P, L, hP, h0, h1, -⟩ := Tkt.exists_arc_lt hx
    have hp : IsPath D P 0 L := A7.isPath_of_arc hP
    obtain ⟨s, hs, hsT⟩ := hmeet P 0 L hp (by rw [h0, h1]; exact hne.symm)
    refine ⟨P s, hsT, ?_⟩
    rw [← Tkt.intDist_univ hD.isLength, ← h0]
    exact (Tkt.intDist_le_len' hp.curve (mapsTo_univ _ _) le_rfl hs.1 hs.2).trans_lt ((eVariationOn.mono _ (Icc_subset_Icc le_rfl hs.2)).trans_lt hp.finite.lt_top)
  intro x hx y hy
  obtain ⟨p, hp, h1⟩ := key x hx
  obtain ⟨q, hq, h2⟩ := key y hy
  have h3 : D (q, y) < ∞ := by rw [D.comm]; exact h2
  exact (D.triangle x p y).trans_lt (ENNReal.add_lt_top.2 ⟨h1, (D.triangle p q y).trans_lt (ENNReal.add_lt_top.2 ⟨hT p hp q hq, h3⟩)⟩)

/-- Borel–Cantelli for events in the form `Off`; measurability is not needed -/
theorem ae_eventually_of_off {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {A : ℕ → Ω → Prop} {p : ℕ → ℝ} (hs : Summable p) (hp : ∀ k, 0 ≤ p k) {k₀ : ℕ} (h : ∀ k, k₀ ≤ k → Off P (p k) (A k)) :
    ∀ᵐ ω ∂P, ∀ᶠ k in atTop, A k ω := by
  have h1 : ∑' k, P {ω | k₀ ≤ k ∧ ¬ A k ω} ≠ ∞ := by
    refine ne_top_of_le_ne_top (b := ∑' k, ENNReal.ofReal (p k)) (by rw [← ENNReal.ofReal_tsum_of_nonneg hp hs]; exact ENNReal.ofReal_ne_top) (ENNReal.tsum_le_tsum fun k => ?_)
    by_cases hk : k₀ ≤ k
    · exact (measure_mono fun ω hω => hω.2).trans (h k hk)
    · simp [hk]
  filter_upwards [ae_eventually_notMem h1] with ω hω
  filter_upwards [hω, eventually_ge_atTop k₀] with k h2 h3
  by_contra h4; exact h2 ⟨h3, h4⟩

/-- **One finite component for `X`**, if (low) holds with `θ = 1` at the parameter `t` for the allowance of `StB2`. -/
theorem ae_component_of_low (hd : 2 ≤ d) (hB2 : StB2 d K) (hB6 : StB6 d K) : ∃ pm : ℝ, 0 < pm ∧ ∀ (χ : ℝ → ℝ) (D : ℝ → Distr d → LSCMetric (Space d)), IsFam K χ D → ∀ t : ℝ, 0 < t → Low K D {t} 1 pm →
    ∀ {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} (S : Setup K P), ∀ᵐ ω ∂P, OneFiniteComponent (D t (S.Hfine ω)).toExtMetric := by
  obtain ⟨pm, hpm, H2⟩ := hB2 hd
  obtain ⟨⟨p₁, hp₁, H6⟩, H6'⟩ := hB6 hd
  refine ⟨pm, hpm, fun χ D hF t ht hlow Ω _ P S => ?_⟩
  have := S.isProbabilityMeasure
  obtain ⟨β, hβ0, hβ1, hβ⟩ := (H6' χ D t hF ht).1
  have hthin := H6 χ D t β hF ht hβ0 hβ1 (hβ p₁ hp₁) S
  have hl : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hl1 : Real.log 2 / 4 ≤ 1 := by linarith [Real.log_two_lt_d9]
  have hpar : IsPar K χ D t |χ t| {t} := ⟨hF, countable_singleton t, by rintro _ rfl; exact ht, by rintro _ rfl; exact le_rfl, by rintro _ rfl; exact le_rfl⟩
  -- exits from all points of the ball of radius `n`
  have hex : ∀ᵐ ω ∂P, ∀ n : ℕ, ∀ᶠ k : ℕ in atTop, ∀ x ∈ Metric.closedBall (0 : Space d) n, ∀ (Q : ℝ → Space d) (v v' : ℝ), IsPath (D t (S.Hfine ω)).toExtMetric Q v v' → Q v = x → msh k ≤ ‖Q v' - x‖ →
      ENNReal.ofReal (Real.exp (-(Real.log 2 / 4) * k) * uk S χ k t x ω) ≤ (D t (S.Hfine ω)).toExtMetric.len Q v v' := ae_all_iff.2 fun n => by
    obtain ⟨c, C, Φ, hc, hC, -, H⟩ := (H2 t |χ t|).1 (Metric.closedBall 0 n) Metric.isBounded_closedBall
    obtain ⟨k₀, hk₀⟩ := exists_nat_ge (Φ (1 / (Real.log 2 / 4)))
    filter_upwards [ae_eventually_of_off (summable_rate (C := C) hc (by positivity : 0 < Real.log 2 / 4)) (fun k => by positivity)
      fun k hk => H χ D {t} 1 hpar one_pos le_rfl hlow S S.Hfine (Or.inl rfl) (Real.log 2 / 4) k (by positivity) hl1 (hk₀.trans (Nat.cast_le.2 hk))] with ω hω
    filter_upwards [hω] with k h x hx Q v v' h1 h2 h3
    simpa only [one_mul] using h t rfl x hx Q v v' h1 h2 h3
  filter_upwards [hthin, hex, A7.ae_reg (hF t ht) P _ (ST.isAdmissible_X S), ae_nonempty (hF t ht) P _ (ST.isAdmissible_X S)] with ω h1 h2 hR h3
  refine ⟨h3, finite_of_thin hR (T := {x | IsThin (fun k => S.H 0 k x ω) (chg χ t)}) (fun x hx y hy => ?_) fun Q u v hQ hne => ?_⟩
  · rw [← Tkt.intDist_univ hR.isLength]
    exact h1 univ isOpen_univ isConnected_univ x (mem_univ _) y (mem_univ _) hx hy
  · have hQc : ContinuousOn Q (Icc u v) := NonposCharge.Proofs.isCurve_continuousOn hR hQ.curve
    obtain ⟨R, hRb⟩ := (isCompact_Icc.image_of_continuousOn hQc).isBounded.subset_closedBall (0 : Space d)
    obtain ⟨n, hn⟩ := exists_nat_ge R
    obtain ⟨M₀, hM₀⟩ := eventually_atTop.1 (h2 n)
    obtain ⟨s, hs, M, hM, hb⟩ := exists_bound hR hQ hne (ε := Real.log 2 / 4) (by positivity) (a := fun k x => uk S χ k t x ω) (M₀ := M₀) fun k hk s hs s' hs' h =>
      hM₀ k hk (Q s) (Metric.closedBall_subset_closedBall hn (hRb (mem_image_of_mem _ hs))) Q s s' (A7.isPath_sub hQ hs.1 hs'.1 hs'.2) rfl h
    exact ⟨s, hs, isThin_of_bound ht hM hb⟩

omit [NeZero d] in
/-- a deterministic unit does not change the component -/
theorem component_unsmul {c : ℝ} (hc : 0 < c) (M : LSCMetric (Space d)) (h : OneFiniteComponent (ST.smul c hc M).toExtMetric) : OneFiniteComponent M.toExtMetric := by
  refine Can.finitePoints_smul (inv_pos.2 hc) (fun x y => ?_) h
  have e : (ST.smul c hc M).toExtMetric (x, y) = ENNReal.ofReal c * M (x, y) := ST.smul_apply c hc M (x, y)
  rw [e, ← mul_assoc, ← ENNReal.ofReal_mul (inv_pos.2 hc).le, inv_mul_cancel₀ hc.ne', ENNReal.ofReal_one, one_mul]; rfl

/-- **One finite component for `X`**, at every parameter. -/
theorem ae_component_X (hd : 2 ≤ d) (hA4u : StA4u d K) (hB2 : StB2 d K) (hB6 : StB6 d K) {χ : ℝ → ℝ} {D : ℝ → Distr d → LSCMetric (Space d)} (hF : IsFam K χ D) {t : ℝ} (ht : 0 < t)
    {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} (S : Setup K P) : ∀ᵐ ω ∂P, OneFiniteComponent (D t (S.Hfine ω)).toExtMetric := by
  obtain ⟨pm, hpm, H⟩ := ae_component_of_low hd hB2 hB6
  obtain ⟨κ, hκ, hF', hU⟩ := (hA4u hd).2 χ D hF (min pm (1 / 2)) (lt_min hpm one_half_pos) ((min_le_right _ _).trans_lt one_half_lt_one)
  have hlow : Low K (fun t g => ST.smul (κ t) (hκ t) (D t g)) {t} 1 pm := fun S => (hU.low t ht S).le (min_le_left _ _)
  have h1 := H χ (fun t g => ST.smul (κ t) (hκ t) (D t g)) hF' t ht hlow S
  exact h1.mono fun ω h => component_unsmul (hκ t) _ h

/-! ### The pinned field, the theorem -/

/-- **The clause `component`**, for every pin and every probability space. -/
theorem component_pinned (hd : 2 ≤ d) (hA4u : StA4u d K) (hB2 : StB2 d K) (hB6 : StB6 d K) {χ : ℝ → ℝ} {D : ℝ → Distr d → LSCMetric (Space d)} (hF : IsFam K χ D) {t : ℝ} (ht : 0 < t)
    (ρ : PinDensity (Space d)) {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (h : Ω → Distr d) (hh : IsPinnedField ρ h P) : ∀ᵐ ω ∂P, OneFiniteComponent (D t (h ω)).toExtMetric := by
  let S := Noi.canon K
  have hp := Noi.isPinnedField S ρ
  have h1 : ∀ᵐ ω ∂(Noi.P₀ d), OneFiniteComponent (D t (Noi.pinned S ρ ω)).toExtMetric := by
    filter_upwards [ae_component_add (hF t ht) (Noi.P₀ d) _ (ST.isAdmissible_X S) (fun ω => S.g ω + ContinuousMap.const _ (-(Noi.field S ω ρ.toFun))) (ae_component_X hd hA4u hB2 hB6 hF ht S)] with ω hω
    have e : Noi.pinned S ρ ω = addF (S.Hfine ω) ⇑(S.g ω + ContinuousMap.const (Space d) (-(Noi.field S ω ρ.toFun))) := by
      change S.Hfine ω + HigherDimLQGMetric.ofCont (S.g ω) + HigherDimLQGMetric.ofCont (ContinuousMap.const (Space d) (-(Noi.field S ω ρ.toFun))) = S.Hfine ω + HigherDimLQGMetric.ofCont _
      rw [HigherDimLQGMetric.ofCont_add, add_assoc]
    rw [e]; exact hω
  have hm : Measurable (Noi.pinned S ρ) := hp.field.measurable
  have h2 := Lfp.ae_map_of_metric hm (hF t ht).measurable.aemeasurable (p := fun D => OneFiniteComponent D.toExtMetric) (fun μ _ => Lfp.nullMeasurableSet_oneFiniteComponent μ) h1
  rw [Pin.law_unique ρ hp hh] at h2
  exact ae_of_ae_map hh.field.measurable.aemeasurable h2

/-- **`StB11`.** For every `ψ > 0` and every pin `ρ` the metric at `ψ` is an exponential metric with the charge `q(ψ) = χ(ψ)/ψ`. -/
theorem main (hA4u : StA4u d K) (hB2 : StB2 d K) (hB6 : StB6 d K) : StB11 d K := fun hd χ D hF ψ hψ ρ => by
  have hD := hF ψ hψ
  have adm : ∀ {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {h : Ω → Distr d}, IsPinnedField ρ h P → IsAdmissible h P := fun hh => ST.isAdmissible_of_field hh.field
  exact {
    measurable := fun P _ h hh => (hD.measurable.comp hh.field.measurable).aemeasurable
    length := fun P _ h hh => hD.length P h (adm hh)
    curves := fun P _ h hh => hD.curves P h (adm hh)
    component := fun P _ h hh => component_pinned hd hA4u hB2 hB6 hF hψ ρ P h hh
    add_const := fun P _ h hh c => (ae_add_const hD P h (adm hh)).mono fun _ hω => hω c
    add_smooth := fun P _ h hh f => (hD.weyl P h (adm hh)).mono fun _ hω => hω ⟨f, f.continuous⟩
    scaling := fun P _ h hh z r hr => ae_scaling hψ hD ρ P h hh.field z hr }

end ChargeContinuity.B11
