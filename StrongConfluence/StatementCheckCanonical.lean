import StrongConfluence.StatementAssignment
import AllChargeCovariance.StatementCheckMetric
import NonposCharge.Proofs.S16Cmp

/-!
# The canonical metric for `d ≥ 3`: every strong metric at its set charge satisfies (M1) to (M3)

`isExponentialMetric`: all clauses, for every `ξ > 0`, every sign of the charge and every pin. So `IsExponentialMetric` is not void: `exists_isExponentialMetric`.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory TopologicalSpace Set Filter Topology
open PositiveQMetric AllChargeCovariance
open HigherDimLQGMetric (IsLGFPlusCont IsWholeSpaceLGF IsNormalizedLGF addFun affineComp ofCont)
open scoped Distributions ENNReal

namespace StrongConfluence.Can

variable {d : ℕ}

theorem addF_eq (h : Dist (Space d)) (f : C(Space d, ℝ)) : addF h f = addFun h f := rfl

theorem addF_const (h : Dist (Space d)) (c : ℝ) : (addF h fun _ => c) = HigherDimLQGMetric.addConst h c := rfl

/-- `h(z + r·)` is the library's `affineComp r z h`. -/
theorem similar_eq (hd : 0 < d) {r : ℝ} (hr : 0 < r) (z : Space d) (h : Dist (Space d)) : similar hr z h = affineComp r z h := by
  have h1 := ST.confPull_sim hd 0 hr z h
  have h2 : (fun x => (0 : ℝ) * Real.log ((ST.simDiffeo hr z).lam x)) = (0 : Space d → ℝ) := funext fun x => zero_mul _
  rw [confPull, h2, Distribution.ofFun_zero, add_zero, zero_mul] at h1
  rw [similar, h1]
  change _ + Distribution.ofFun ⊤ (0 : Space d → ℝ) volume ⊤ = _
  rw [Distribution.ofFun_zero, add_zero]

theorem isLGFPlusCont {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {h : Ω → Dist (Space d)} (hh : IsWholeSpaceLGF h P) : IsLGFPlusCont h P := by
  refine ⟨hh.measurable, 0, measurable_const, ?_⟩
  have h0 : (fun ω => h ω - ofCont ((0 : Ω → C(Space d, ℝ)) ω)) = h := funext fun ω => by
    change h ω - Distribution.ofFun ⊤ (0 : Space d → ℝ) volume ⊤ = h ω
    rw [Distribution.ofFun_zero, sub_zero]
  rw [h0]; exact hh

theorem finitePoints_smul {α : Type*} {D D' : ExtMetric α} {c : ℝ} (hc : 0 < c) (h : ∀ x y, D' (x, y) = ENNReal.ofReal c * D (x, y)) : OneFiniteComponent D → OneFiniteComponent D' := by
  have h1 : ∀ x y, D' (x, y) < ∞ ↔ D (x, y) < ∞ := fun x y => by
    rw [h, ENNReal.mul_lt_top_iff]
    have := (ENNReal.ofReal_pos.2 hc).ne'
    constructor
    · rintro (h | h | h)
      · exact h.2
      · exact absurd h this
      · rw [h]; exact ENNReal.zero_lt_top
    · exact fun h => Or.inl ⟨ENNReal.ofReal_lt_top, h⟩
  have h2 : finitePoints D' = finitePoints D := by ext x; simp only [finitePoints, mem_ofPred_eq, h1]
  rintro ⟨hn, hf⟩
  exact ⟨h2 ▸ hn, fun x hx y hy => (h1 x y).2 (hf x (h2 ▸ hx) y (h2 ▸ hy))⟩

/-- One finite component, for the whole-space field with any additive constant. -/
theorem component (hd : 3 ≤ d) (K : NoiseKernel d) {ξ : ℝ} (hξ : 0 < ξ) {D : Dist (Space d) → LSCMetric (Space d)} (hD : IsStrongMetric ξ (setCharge K ξ) D)
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] {h : Ω → Dist (Space d)} (hh : IsWholeSpaceLGF h P) : ∀ᵐ ω ∂P, OneFiniteComponent (D (h ω)).toExtMetric := by
  have hne : NeZero d := ⟨by omega⟩
  rcases le_or_gt (setCharge K ξ) 0 with hq | hq
  · filter_upwards [NonposCharge.Proofs.component hd hξ hq hD.strong P h (isLGFPlusCont hh)] with ω hω
    have he : finitePoints (D (h ω)).toExtMetric = NonposCharge.nonsing (D (h ω)).toExtMetric := by
      ext x; exact NonposCharge.mem_nonsing_iff.symm
    exact ⟨he ▸ hω.dense.nonempty, fun x hx y hy => hω.finite x (he ▸ hx) y (he ▸ hy)⟩
  · let p : Assembly.Parameters := ⟨d, hd, ⟨ξ, hξ⟩, s07Mollifier d⟩
    have hQ : setCharge K ξ = Assembly.Q p := ST.setCharge_eq_Q p K hq
    have hU : 0 < STMTREC.upperExponent p := by
      have h : STMTREC.upperExponent p = ((Assembly.Q p : ℝ) : EReal) := StatementProvider.upperExponentBody_eq p
      rw [h]; exact_mod_cast hQ ▸ hq
    obtain ⟨q, hqe, -, -, D₀, -, -, -, -, -, hun, hG⟩ := STMTREC.theorem12 p hU
    have hqQ : q.1 = Assembly.Q p := EReal.coe_injective (hqe.symm.trans (StatementProvider.upperExponentBody_eq p))
    have hS : STMTREC.IsStrongAssignment p q D := by
      have h := (S01.strong_iff_isStrongAssignment p D).2 (hQ ▸ (ST.isStrongMetric_iff_of_pos hd K hξ hq D).1 hD)
      exact ⟨h.2.1, by rw [hqQ]; exact h.2.2⟩
    obtain ⟨⟨c, hc, hw⟩, -⟩ := hun D hS
    have hn := hh.isNormalizedLGF_normalize (by omega) (hh.ae_exists_tendsto_sphereAvgSeq (by omega) zero_lt_one 0)
    set h' : Ω → Dist (Space d) := fun ω => HigherDimLQGMetric.addConst (h ω) (-HigherDimLQGMetric.sphereAvg (h ω) 1 0) with hh'
    filter_upwards [hw P h' hn, (hG P h' hn).1, hD.strong.addConst P h (isLGFPlusCont hh)] with ω h1 h2 h3
    have h4 : OneFiniteComponent (D₀ (h' ω)).toExtMetric := ⟨h2.1.1, fun x hx y hy => (h2.1.2.2 x hx y hy).1⟩
    have h5 : OneFiniteComponent (D (h' ω)).toExtMetric := finitePoints_smul hc (fun x y => by
      have h6 := h1 0 x y
      have h7 : addFun (h' ω) 0 = h' ω := by
        change h' ω + Distribution.ofFun ⊤ (0 : Space d → ℝ) volume ⊤ = h' ω
        rw [Distribution.ofFun_zero, add_zero]
      rwa [h7] at h6) h4
    refine finitePoints_smul (Real.exp_pos (-(ξ * -HigherDimLQGMetric.sphereAvg (h ω) 1 0))) (fun x y => ?_) h5
    change D (h ω) (x, y) = _ * D (h' ω) (x, y)
    rw [h3 _ x y, ← mul_assoc, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add, neg_add_cancel, Real.exp_zero, ENNReal.ofReal_one, one_mul]

/-- **The canonical metric for `d ≥ 3`**, in the words of `Proofs.canonical_isExponentialMetric`. -/
theorem isExponentialMetric (hd : 3 ≤ d) (K : NoiseKernel d) {ξ : ℝ} (hξ : 0 < ξ) {D : Dist (Space d) → LSCMetric (Space d)}
    (hD : IsStrongMetric ξ (setCharge K ξ) D) (ρ : PinDensity (Space d)) : IsExponentialMetric ξ (setCharge K ξ) ρ D := by
  have hL : ∀ {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {h : Ω → Dist (Space d)}, IsPinnedField ρ h P → IsWholeSpaceLGF h P :=
    fun hh => (ST.isWholeSpaceField_iff_LGF _ _).1 hh.field
  have hne : NeZero d := ⟨by omega⟩
  refine ⟨fun P _ h hh => (hD.strong.measurable.comp (hL hh).measurable).aemeasurable, fun P _ h hh => hD.strong.length P h (isLGFPlusCont (hL hh)), fun P _ h hh => ?_,
    fun P _ h hh => component hd K hξ hD P (hL hh), fun P _ h hh c => ?_, fun P _ h hh f => ?_, fun P _ h hh z r hr => ?_⟩
  · filter_upwards [NonposCharge.Proofs.axioms_locallyRegular hd hξ hD.strong P h (isLGFPlusCont (hL hh))] with ω hω γ a b hγ _
    exact hω.continuous_val.comp_continuousOn hγ.2
  · filter_upwards [hD.strong.addConst P h (isLGFPlusCont (hL hh))] with ω hω x y using hω c x y
  · filter_upwards [hD.strong.weyl P h (isLGFPlusCont (hL hh))] with ω hω x y using hω ⟨f, f.contDiff.continuous⟩ x y
  · have hk := (hL hh).affineComp hr z
    have hm : Measurable fun ω => affineComp r z (h ω) ρ.toFun := (HigherDimLQGMetric.measurable_distOn_apply ρ.toFun).comp hk.measurable
    have hk' := hk.addConst hm.neg
    filter_upwards [hD.strong.covariance P h (isLGFPlusCont (hL hh)) r hr z, hD.strong.addConst P _ (isLGFPlusCont hk')] with ω h1 h2 u v
    rw [similar_eq (by omega), add_comm z, add_comm z, h1 u v, addF_const]
    set k := affineComp r z (h ω)
    have h3 := h2 (k ρ.toFun + setCharge K ξ * Real.log r) u v
    have h4 : ∀ (g : Dist (Space d)) (a b : ℝ), HigherDimLQGMetric.addConst (HigherDimLQGMetric.addConst g a) b = HigherDimLQGMetric.addConst g (a + b) := fun g a b => by
      change g + ofCont _ + ofCont _ = g + ofCont _
      rw [add_assoc, ← HigherDimLQGMetric.ofCont_add]; rfl
    change D (HigherDimLQGMetric.addConst (HigherDimLQGMetric.addConst k (-(k ρ.toFun))) _) (u, v) = _ at h3
    rw [h4, neg_add_cancel_left] at h3
    rw [h3]
    congr 2
    rw [Real.rpow_def_of_pos hr, ← Real.exp_add]; congr 1; ring

/-- (M1) to (M3) can be satisfied, for every `d ≥ 3`, `ξ > 0`, at the set charge. -/
theorem exists_isExponentialMetric (hd : 3 ≤ d) (K : NoiseKernel d) {ξ : ℝ} (hξ : 0 < ξ) : ∃ D : Dist (Space d) → LSCMetric (Space d), ∀ ρ, IsExponentialMetric ξ (setCharge K ξ) ρ D := by
  obtain ⟨D, hD⟩ := ST.exists_isStrongMetric hd K hξ
  exact ⟨D, fun ρ => isExponentialMetric hd K hξ hD ρ⟩

end StrongConfluence.Can
