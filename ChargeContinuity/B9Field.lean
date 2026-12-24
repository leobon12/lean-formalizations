import ChargeContinuity.B9Def
import ChargeContinuity.B9Meas
import ChargeContinuity.B9Geo
import ChargeContinuity.A4Pin
import ChargeContinuity.A2Avg
import ChargeContinuity.B5Fld

/-!
# `StB9`, part 6: the field pinned at `(z,r)`

`pinF_addF`: `g + f` pinned is `g` pinned plus `f(z + r·) - ∫ f(z + r·)η`. `ae_weylMet`: the clause `weyl` for all `t` of a countable set. `ae_unit`: `D_t^g(z + rx, z + ry) = s_t D_t(x,y)` for the pinned field. `transfer`: the probability of `Good` for the pinned whole-space field
does not depend on the field nor on `(z,r)`. `good_local`: `Good` for the pinned field is an event of `g|_{z+rV}` modulo constants.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory TopologicalSpace Set Filter Topology
open PositiveQMetric StrongConfluence
open AllChargeCovariance (IsAdmissible IsWholeSpaceField)
open NonposCharge (Setup intDist weylMet LSCOn)
open HigherDimLQGMetric (affineComp)
open StrongConfluence.Tkt (Reg)
open ChargeContinuity.Skel
open scoped Distributions ENNReal NNReal

namespace ChargeContinuity.B9

variable {d : ℕ}

/-! ### Identities -/

theorem pinF_def (η : PinDensity (Space d)) (g : Distr d) (z : Space d) (r : ℝ) : pinF η g z r = addF (affineComp r z g) (ContinuousMap.const (Space d) (-pinM η g z r)) := rfl

/-- `f(z + r·) - ∫ f(z + r·)η` -/
def wt (η : PinDensity (Space d)) (f : C(Space d, ℝ)) (z : Space d) (r : ℝ) : C(Space d, ℝ) :=
  (⟨fun x => f (z + r • x), by fun_prop⟩ : C(Space d, ℝ)) + ContinuousMap.const (Space d) (-∫ y, f (z + r • y) * η.toFun y)

theorem wt_apply (η : PinDensity (Space d)) (f : C(Space d, ℝ)) (z : Space d) (r : ℝ) (x : Space d) : wt η f z r x = f (z + r • x) - ∫ y, f (z + r • y) * η.toFun y := rfl

theorem pinF_addF (η : PinDensity (Space d)) (g : Distr d) (f : C(Space d, ℝ)) (z : Space d) {r : ℝ} (hr : 0 < r) : pinF η (addF g f) z r = addF (pinF η g z r) (wt η f z r) := by
  let f' : C(Space d, ℝ) := ⟨fun x => f (z + r • x), by fun_prop⟩
  have h1 : affineComp r z (addF g f) = addF (affineComp r z g) f' := Nrm.affineComp_addF hr z g f
  have h2 : pinM η (addF g f) z r = pinM η g z r + ∫ y, f (z + r • y) * η.toFun y := by
    rw [pinM, h1]; exact Rec.addF_apply _ f' _
  rw [pinF_def, pinF_def, h1, h2, B5.addF_addF, B5.addF_addF]
  congr 1
  ext x
  change f (z + r • x) + -(pinM η g z r + ∫ y, f (z + r • y) * η.toFun y) = -pinM η g z r + (f (z + r • x) + -∫ y, f (z + r • y) * η.toFun y)
  ring

theorem abs_wt_le {η : PinDensity (Space d)} {f : C(Space d, ℝ)} {z : Space d} {r M : ℝ} {F : Set (Space d)} (hF : ∀ x ∈ F, |f (z + r • x)| ≤ M) (hη : ∀ x ∈ tsupport η.toFun, |f (z + r • x)| ≤ M) : ∀ x ∈ F, |wt η f z r x| ≤ 2 * M := fun x hx => by
  have hi : Integrable (fun y => η.toFun y) := η.toFun.contDiff.continuous.integrable_of_hasCompactSupport η.toFun.hasCompactSupport
  have h1 : |∫ y, f (z + r • y) * η.toFun y| ≤ M := by
    have h2 : ‖∫ y, f (z + r • y) * η.toFun y‖ ≤ ∫ y, M * η.toFun y := by
      refine norm_integral_le_of_norm_le (hi.const_mul M) (Eventually.of_forall fun y => ?_)
      rw [norm_mul, Real.norm_eq_abs, Real.norm_of_nonneg (η.nonneg y)]
      by_cases hy : y ∈ tsupport η.toFun
      · exact mul_le_mul_of_nonneg_right (hη y hy) (η.nonneg y)
      · rw [image_eq_zero_of_notMem_tsupport hy, mul_zero, mul_zero]
    rwa [integral_const_mul, η.mass, mul_one, Real.norm_eq_abs] at h2
  rw [wt_apply]
  have := abs_sub (f (z + r • x)) (∫ y, f (z + r • y) * η.toFun y)
  linarith [hF x hx]

/-- the unit ball coordinates: `X(z + ·)` pinned at `(0,r)` is `X` pinned at `(z,r)` -/
theorem pinF_shift (η : PinDensity (Space d)) (g : Distr d) (z : Space d) (r : ℝ) : pinF η (affineComp 1 z g) 0 r = pinF η g z r := by
  have h : affineComp r 0 (affineComp 1 z g) = affineComp r z g := by
    rw [HigherDimLQGMetric.affineComp_affineComp, one_mul, one_smul, zero_add]
  rw [pinF, pinF, h]

variable [NeZero d]

theorem map_pinF (η : PinDensity (Space d)) {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {g : Ω → Distr d} (hg : IsWholeSpaceField g P) (z : Space d) {r : ℝ} (hr : 0 < r) :
    P.map (fun ω => pinF η (g ω) z r) = Nrm.law η := by
  have hd : 1 ≤ d := NeZero.pos d
  have h := (A2.isPinnedField_pinO hd η hg hr (LinearIsometryEquiv.refl ℝ _) z).2
  have e : (fun ω => A2.pinO η hr (LinearIsometryEquiv.refl ℝ _) z (g ω)) = fun ω => pinF η (g ω) z r := funext fun ω => by
    rw [A2.pinO, A2.similarO_refl, Can.similar_eq hd]; rfl
  rwa [e] at h

/-! ### The clauses of a metric assignment for countably many `t` -/

variable {K : NoiseKernel d} {χ : ℝ → ℝ} {D : ℝ → Distr d → LSCMetric (Space d)} {T T' : Set ℝ} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {g : Ω → Distr d}

theorem ae_weylMet (hD : IsFam K χ D) (hT : T.Countable) (h0 : ∀ t ∈ T, 0 < t) (hg : IsAdmissible g P) : ∀ᵐ ω ∂P, ∀ t ∈ T, Reg (D t (g ω)).toExtMetric ∧
    ∀ f : C(Space d, ℝ), (D t (addF (g ω) f)).toExtMetric = weylMet (D t (g ω)).toExtMetric fun x => Real.exp (t * f x) := by
  refine (ae_ball_iff hT).2 fun t ht => ?_
  filter_upwards [A7.ae_reg (hD t (h0 t ht)) P g hg, (hD t (h0 t ht)).weyl P g hg] with ω h hw
  refine ⟨h, fun f => ExtMetric.ext fun p => (hw f p.1 p.2).trans ?_⟩
  exact (Tkt.weylMet_val h (Real.continuous_exp.comp (f.continuous.const_mul t)) (fun _ => Real.exp_pos _) p).symm

omit [NeZero d] [IsProbabilityMeasure P] in
theorem isAdmissible_affine (z : Space d) {r : ℝ} (hr : 0 < r) (hg : IsAdmissible g P) : IsAdmissible (fun ω => affineComp r z (g ω)) P := by
  refine (AllChargeCovariance.ST.isAdmissible_iff_LGF _ P).2 ?_
  have h2 := ((AllChargeCovariance.ST.isAdmissible_iff_LGF _ P).1 hg).affine hr z 0
  simpa only [HigherDimLQGMetric.addConst_zero] using h2

theorem ae_unit (hD : IsFam K χ D) (hT : T.Countable) (h0 : ∀ t ∈ T, 0 < t) (hg : IsAdmissible g P) (η : PinDensity (Space d)) (z : Space d) {r : ℝ} (hr : 0 < r) :
    ∀ᵐ ω ∂P, ∀ t ∈ T, ∀ x y : Space d, (D t (g ω)).toExtMetric (z + r • x, z + r • y) = ENNReal.ofReal (unitS η χ t (g ω) z r) * (D t (pinF η (g ω) z r)).toExtMetric (x, y) := by
  refine (ae_ball_iff hT).2 fun t ht => ?_
  have ha := isAdmissible_affine z hr hg
  filter_upwards [(hD t (h0 t ht)).similarity P g hg z r hr (LinearIsometryEquiv.refl ℝ _), A7.ae_reg (hD t (h0 t ht)) P _ ha, (hD t (h0 t ht)).weyl P _ ha] with ω h1 h2 h3 x y
  have e1 := h1 x y
  rw [A2.similarO_refl, Can.similar_eq (NeZero.pos d)] at e1
  have e2 : (D t (pinF η (g ω) z r)) (x, y) = ENNReal.ofReal (Real.exp (-(t * pinM η (g ω) z r))) * (D t (affineComp r z (g ω))) (x, y) := by
    rw [pinF_def]
    refine (h3 (ContinuousMap.const (Space d) (-pinM η (g ω) z r)) x y).trans ?_
    have e3 : (fun z' : Space d => Real.exp (t * ContinuousMap.const (Space d) (-pinM η (g ω) z r) z')) = fun _ => Real.exp (-(t * pinM η (g ω) z r)) := funext fun _ => by
      rw [ContinuousMap.const_apply, mul_neg]
    rw [e3]; exact NonposCharge.weyl_const _ h2.isLength (Real.exp_pos _) x y
  refine e1.trans ?_
  change _ = _ * (D t (pinF η (g ω) z r)) (x, y)
  rw [e2, ← mul_assoc, ← ENNReal.ofReal_mul (unitS_pos η χ t (g ω) z hr).le, unitS, mul_assoc (r ^ χ t), ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]

/-! ### The event `Good` -/

variable {σ : Sh} {b₁ b₂ cI ζ B b₀ R' : ℝ} {F : Closeds (Space d)}

/-- **The law transfer.** -/
theorem transfer (hD : IsFam K χ D) (hT : T.Countable) (hT' : T'.Countable) (h0 : ∀ t ∈ T ∪ T', 0 < t) (hF : IsCompact (F : Set (Space d))) (hb : cband σ 0 1 b₁ b₂ ⊆ (F : Set (Space d))) (η : PinDensity (Space d))
    {Ω₀ : Type} [MeasurableSpace Ω₀] {P₀ : Measure Ω₀} [IsProbabilityMeasure P₀] {g₀ : Ω₀ → Distr d} (hg₀ : IsWholeSpaceField g₀ P₀) (hg : IsWholeSpaceField g P) (z₀ z : Space d) {r₀ r q : ℝ} (hr₀ : 0 < r₀) (hr : 0 < r)
    (h : Off P₀ q fun ω => Good (fun t => (D t (pinF η (g₀ ω) z₀ r₀)).toExtMetric) T T' cI ζ B b₀ R' σ b₁ b₂ F) :
    Off P q fun ω => Good (fun t => (D t (pinF η (g ω) z r)).toExtMetric) T T' cI ζ B b₀ R' σ b₁ b₂ F := by
  have hd : 1 ≤ d := NeZero.pos d
  have := Nrm.isProb_law hd η
  have hid : IsAdmissible (id : Distr d → Distr d) (Nrm.law η) := ST.isAdmissible_of_field (Nrm.pinned_law hd η).field
  obtain ⟨A, hA, hGA⟩ := exists_event (F := F) (σ := σ) (b₁ := b₁) (b₂ := b₂) (P := Nrm.law η) (E := fun t (g' : Distr d) => (D t g').toExtMetric) le_rfl hT hT' (fun t ht => A7.ae_reg (hD t (h0 t ht)) _ _ hid) hb
    (fun t ht => ⟨fun g' => Lem.wcode F (D t g', 0), (Lem.measurable_wcode hF).comp ((hD t (h0 t ht)).measurable.prodMk measurable_const), by
      filter_upwards [A7.ae_reg (hD t (h0 t ht)) _ _ hid] with g' hg₁ p
      have hg' : Reg (D t g').toExtMetric := hg₁
      change (Lem.wcode F (D t g', 0)) p = _
      rw [← A4.code_eq_wcode hg']; exact A4.code_apply hF hg' p⟩) cI ζ B b₀ R'
  have key : ∀ {Ω₁ : Type} [MeasurableSpace Ω₁] {P₁ : Measure Ω₁} [IsProbabilityMeasure P₁] {g₁ : Ω₁ → Distr d}, IsWholeSpaceField g₁ P₁ → ∀ (z₁ : Space d) {r₁ : ℝ}, 0 < r₁ →
      P₁ {ω | ¬ Good (fun t => (D t (pinF η (g₁ ω) z₁ r₁)).toExtMetric) T T' cI ζ B b₀ R' σ b₁ b₂ F} = Nrm.law η Aᶜ := fun {Ω₁ _ P₁ _ g₁} hg₁ z₁ {r₁} hr₁ => by
    have hm : Measurable fun ω => pinF η (g₁ ω) z₁ r₁ := (A4.isAdmissible_pinF η z₁ hr₁ (ST.isAdmissible_of_field hg₁)).1
    have hl := map_pinF η hg₁ z₁ hr₁
    have h1 : ∀ᵐ ω ∂P₁, Good (fun t => (D t (pinF η (g₁ ω) z₁ r₁)).toExtMetric) T T' cI ζ B b₀ R' σ b₁ b₂ F ↔ pinF η (g₁ ω) z₁ r₁ ∈ A := ae_of_ae_map hm.aemeasurable (by rw [hl]; exact hGA)
    rw [← hl, Measure.map_apply hm hA.compl]
    exact measure_congr (eventuallyEqSet_iff.2 (h1.mono fun ω hω => not_congr hω))
  rw [Off, key hg z hr, ← key hg₀ z₀ hr₀]
  exact h

/-- **The local event.** -/
theorem good_local (hD : IsFam K χ D) (hT : T.Countable) (hT' : T'.Countable) (h0 : ∀ t ∈ T ∪ T', 0 < t) (hF : IsCompact (F : Set (Space d))) (hb : cband σ 0 1 b₁ b₂ ⊆ (F : Set (Space d))) {η : PinDensity (Space d)} {V : Set (Space d)} (hV : IsOpen V)
    (hFV : (F : Set (Space d)) ⊆ V) (hη : tsupport η.toFun ⊆ V) (hg : IsAdmissible g P) (z : Space d) {r : ℝ} (hr : 0 < r) :
    Sep.Loc P (restrictionSigma g (mv z r V)) {ω | Good (fun t => (D t (pinF η (g ω) z r)).toExtMetric) T T' cI ζ B b₀ R' σ b₁ b₂ F} := by
  have hp := A4.isAdmissible_pinF η z hr hg
  obtain ⟨A, hA, hGA⟩ := exists_event (F := F) (σ := σ) (b₁ := b₁) (b₂ := b₂) (P := P) (E := fun t ω => (D t (pinF η (g ω) z r)).toExtMetric) (restrictionSigma_le_ambient hg.1 (mv z r V)) hT hT'
    (fun t ht => A7.ae_reg (hD t (h0 t ht)) P _ hp) hb
    (fun t ht => by
      obtain ⟨e, h1, h2⟩ := A4.pinF_local (hD t (h0 t ht)) P hg hF (V := ⟨V, hV⟩) hFV (z := z) hr hη (U := mv z r V) subset_rfl
      refine ⟨e, h1, ?_⟩
      filter_upwards [h2, A7.ae_reg (hD t (h0 t ht)) P _ hp] with ω h3 h4 p
      rw [← h3]; exact A4.code_apply hF h4 p) cI ζ B b₀ R'
  exact ⟨A, hA, eventuallyEqSet_iff.2 hGA⟩

/-- **The Weyl step.** `g' = g + f` with `|f| ≤ M` on `F` off probability `q'` -/
theorem weyl_step (hD : IsFam K χ D) (hT : T.Countable) (hT' : T'.Countable) {b M q q' : ℝ} (h0 : ∀ t ∈ T ∪ T', 0 < t ∧ t ≤ b) (hb : cband σ 0 1 b₁ b₂ ⊆ (F : Set (Space d))) (hg : IsAdmissible g P) (hM : 0 ≤ M) (hq : 0 ≤ q) (hq' : 0 ≤ q') {f : Ω → C(Space d, ℝ)}
    {g' : Ω → Distr d} (e : ∀ ω, g' ω = addF (g ω) (f ω)) (hf : Off P q' fun ω => ∀ x ∈ (F : Set (Space d)), |f ω x| ≤ M) (h : Off P q fun ω => Good (fun t => (D t (g ω)).toExtMetric) T T' cI ζ B b₀ R' σ b₁ b₂ F) :
    Off P (q + q') fun ω => Good (fun t => (D t (g' ω)).toExtMetric) T T' cI (Real.exp (b * M) ^ 2 * ζ) (Real.exp (b * M) * B) ((Real.exp (b * M))⁻¹ * b₀) R' σ b₁ b₂ F := by
  refine (h.and hf hq hq').of_ae ?_
  filter_upwards [ae_weylMet hD (hT.union hT') (fun t ht => (h0 t ht).1) hg] with ω h1 h2
  exact h2.1.weyl (fun t ht => (h1 t ht).1) h0 hM hb h2.2 fun t ht => by rw [e]; exact (h1 t ht).2 _

omit [NeZero d] [IsProbabilityMeasure P] in
/-- one random variable is tight -/
theorem exists_tight [IsFiniteMeasure P] {X : Ω → ℝ} (hX : Measurable X) {q : ℝ} (hq : 0 < q) : ∃ M : ℝ, 0 ≤ M ∧ Off P q fun ω => |X ω| ≤ M := by
  have h1 : Tendsto (fun n : ℕ => P {ω | (n : ℝ) < |X ω|}) atTop (𝓝 0) := by
    have h2 := tendsto_measure_iInter_atTop (μ := P) (s := fun n : ℕ => {ω | (n : ℝ) < |X ω|}) (fun n => (measurableSet_lt measurable_const hX.abs).nullMeasurableSet)
      (fun m n hmn ω (hω : (n : ℝ) < _) => lt_of_le_of_lt (by exact_mod_cast hmn) hω) ⟨0, measure_ne_top _ _⟩
    have h3 : ⋂ n : ℕ, {ω | (n : ℝ) < |X ω|} = ∅ := eq_empty_iff_forall_notMem.2 fun ω hω => by
      obtain ⟨n, hn⟩ := exists_nat_gt |X ω|
      exact lt_asymm hn (mem_iInter.1 hω n)
    rwa [h3, measure_empty] at h2
  obtain ⟨n, hn⟩ := (h1.eventually_lt_const (ENNReal.ofReal_pos.2 hq)).exists
  exact ⟨n, n.cast_nonneg, by simpa only [Off, not_le] using hn.le⟩

end ChargeContinuity.B9
