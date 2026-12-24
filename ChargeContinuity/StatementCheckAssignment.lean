import ChargeContinuity.StatementCanonical
import AllChargeCovariance.RotFinal
import StrongConfluence.NoiLaw

/-!
# Tests of `StatementAssignment.lean`: the field, `X`, the chaos, and Definition 1.1 for the canonical metrics

* The field: `isSpherePinnedField_iff` (the notion of the libraries), `exists_isSpherePinnedField`, `spherePinned_law_unique`, `ae_tendsto_sphereAvg` (the pin is a limit which exists).
* `isAdmissible_X`: the stationary field is admissible, so clauses (i), (ii) of Definition 1.1 speak about it.
* `similarO_eq`: `g(z + rO·)` is the composition with the map `x ↦ r O x + z`.
* `chaos_zero`: at `β = 0` the chaos is Lebesgue measure. `ae_cond_prod_iff`: for finite masses, "almost every pair of samples from the normalized restrictions" is "`μ ⊗ μ`-almost every pair in `B₁ × B₂`".
* `isMetricAssignment_of_strong`: for `d ≥ 3` and every sign of the charge the strong metrics of the libraries satisfy every clause of Definition 1.1 except perhaps (iii). So clauses (i), (ii) are consistent, and only (iii) is left to prove for `canonical_isMetricAssignment`, `d ≥ 3`.
* `upperThickness_addConst`: `ᾱ` does not see additive constants, so it does not depend on the pin.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory TopologicalSpace Set Filter Topology
open PositiveQMetric AllChargeCovariance StrongConfluence
open NonposCharge (Setup)
open HigherDimLQGMetric (IsNormalizedLGF IsLGFPlusCont affineComp ofCont)
open scoped Distributions ENNReal

namespace ChargeContinuity.ST

variable {d : ℕ}

/-! ### The field -/

theorem isSpherePinnedField_iff {Ω : Type*} [MeasurableSpace Ω] {h : Ω → Distr d} {P : Measure Ω} : IsSpherePinnedField h P ↔ IsNormalizedLGF h P :=
  ⟨fun ⟨a, b⟩ => ⟨(ST.isWholeSpaceField_iff_LGF _ _).1 a, b⟩, fun ⟨a, b⟩ => ⟨(ST.isWholeSpaceField_iff_LGF _ _).2 a, b⟩⟩

theorem exists_isSpherePinnedField (hd : 2 ≤ d) : ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P) (h : Ω → Distr d), IsSpherePinnedField h P := by
  obtain ⟨Ω, _, P, h, hP, hh⟩ := HigherDimLQGMetric.exists_isWholeSpaceLGF (d := d) (by omega)
  exact ⟨Ω, _, P, hP, _, isSpherePinnedField_iff.2 (hh.isNormalizedLGF_normalize (by omega) (hh.ae_exists_tendsto_sphereAvgSeq hd zero_lt_one 0))⟩

/-- `h` is an admissible field. -/
theorem isAdmissible_of_field {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {h : Ω → Distr d} (hh : IsWholeSpaceField h P) : IsAdmissible (E := Space d) h P :=
  (ST.isAdmissible_iff_LGF _ _).2 (Can.isLGFPlusCont ((ST.isWholeSpaceField_iff_LGF _ _).1 hh))

/-- The limit which defines the average over the unit sphere exists almost surely, for every `d ≥ 2`. -/
theorem ae_tendsto_sphereAvg (hd : 2 ≤ d) {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (h : Ω → Distr d) (hh : IsWholeSpaceField h P) :
    ∀ᵐ ω ∂P, Tendsto (fun n : ℕ => ∫ u, h ω (HigherDimLQGMetric.bumpTest n (0 + (1 : ℝ) • u)) ∂(HigherDimLQGMetric.unitSphereProb d)) atTop (𝓝 (HigherDimLQGMetric.sphereAvg (h ω) 1 0)) :=
  HigherDimLQGMetric.sphereAvg_spec d hd P h ((ST.isAdmissible_iff_LGF _ _).1 (isAdmissible_of_field hh)) 1 one_pos 0

/-- The law of the field pinned on the unit sphere is unique, `d ≥ 2`. -/
theorem spherePinned_law_unique (hd : 2 ≤ d) {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω'] {P : Measure Ω} {P' : Measure Ω'} {h : Ω → Distr d} {h' : Ω' → Distr d}
    (hh : IsSpherePinnedField h P) (hh' : IsSpherePinnedField h' P') : P.map h = P'.map h' := by
  have a := isSpherePinnedField_iff.1 hh
  have b := isSpherePinnedField_iff.1 hh'
  exact a.map_eq (by omega) b (a.1.ae_exists_tendsto_sphereAvgSeq hd zero_lt_one 0) (b.1.ae_exists_tendsto_sphereAvgSeq hd zero_lt_one 0)

/-- **`X` is an admissible field**: it is the whole-space field minus a random continuous function. -/
theorem isAdmissible_X [NeZero d] {K : NoiseKernel d} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} (S : Setup K P) : IsAdmissible (E := Space d) S.Hfine P := by
  refine ⟨S.fine.measurable, fun ω => -S.g ω, ?_, ?_⟩
  · exact ContinuousMap.measurable_iff_eval.2 fun x => ((ContinuousMap.measurable_iff_eval.1 S.measurable_g) x).neg
  · have h : (fun ω => S.Hfine ω - Distribution.ofFun ⊤ (⇑(-S.g ω)) volume ⊤) = Noi.field S := funext fun ω => by
      have h1 := HigherDimLQGMetric.ofCont_add (S.g ω) (-S.g ω)
      have h2 : ofCont (S.g ω + -S.g ω) = 0 := by
        rw [add_neg_cancel]; exact Distribution.ofFun_zero
      rw [h2] at h1
      change S.Hfine ω - ofCont (-S.g ω) = S.Hfine ω + ofCont (S.g ω)
      rw [sub_eq_add_neg, neg_eq_of_add_eq_zero_left h1.symm]
    rw [h]; exact Noi.isWholeSpaceField S

theorem similarO_eq {r : ℝ} (hr : 0 < r) (hd : 0 < d) (O : Space d ≃ₗᵢ[ℝ] Space d) (z : Space d) (g : Distr d) : similarO hr O z g = compDist (Rot.simDiffeo hr O z) g := by
  rw [Rot.compDist_simDiffeo, similarO, Can.similar_eq hd]

/-! ### The chaos -/

section Chaos
variable [NeZero d] {K : NoiseKernel d} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

theorem chaosApprox_zero (S : Setup K P) (n : ℕ) (ω : Ω) : chaosApprox S 0 n ω = volume := by simp [chaosApprox]

/-- **"The value `0` means Lebesgue measure."** -/
theorem chaos_zero (S : Setup K P) (ω : Ω) : chaos S 0 ω = volume := by
  refine LBMHigherDim.vagueLim_eq ⟨inferInstance, fun f _ _ => ?_⟩
  simp only [chaosApprox_zero]; exact tendsto_const_nhds

/-- The chaos is locally finite for every `ω`. -/
theorem chaos_ball_lt_top (S : Setup K P) (β : ℝ) (ω : Ω) (z : Space d) (r : ℝ) : chaos S β ω (Metric.closedBall z r) < ∞ := by
  have : IsLocallyFiniteMeasure (chaos S β ω) := LBMHigherDim.isLocallyFiniteMeasure_vagueLim _
  exact (isCompact_closedBall z r).measure_lt_top

end Chaos

/-- For finite masses the normalization does not matter for "almost every pair". (If a mass is `0`, both sides hold trivially; the masses of the chaos are positive, page 7.) -/
theorem ae_cond_prod_iff {μ ν : Measure (Space d)} [SFinite μ] [SFinite ν] {A B : Set (Space d)} (hA' : μ A ≠ ∞) (hB' : ν B ≠ ∞) (p : Space d × Space d → Prop) :
    (∀ᵐ x ∂(μ[|A]).prod (ν[|B]), p x) ↔ ∀ᵐ x ∂(μ.restrict A).prod (ν.restrict B), p x := by
  rw [ProbabilityTheory.cond, ProbabilityTheory.cond, Measure.prod_smul_left, Measure.prod_smul_right, smul_smul, ae_iff, ae_iff, Measure.smul_apply, smul_eq_mul, mul_eq_zero, or_iff_right]
  exact mul_ne_zero (ENNReal.inv_ne_zero.2 hA') (ENNReal.inv_ne_zero.2 hB')

/-! ### Definition 1.1 for the strong metrics, `d ≥ 3` -/

/-- **`d ≥ 3`, every sign of the charge: a strong metric at its set charge satisfies Definition 1.1 with `χ = ψ q`, as soon as it satisfies (iii).** -/
theorem isMetricAssignment_of_strong [NeZero d] (hd : 3 ≤ d) (K : NoiseKernel d) {ψ : ℝ} (hψ : 0 < ψ) {D : Distr d → LSCMetric (Space d)} (hD : IsStrongMetric ψ (setCharge K ψ) D)
    (hs : ∃ β : ℝ, 0 ≤ β ∧ β < √(2 * d) ∧ ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (S : Setup K P) (U : Opens (Space d)) (z₁ z₂ : Space d) (r₁ r₂ : ℝ), BallPair U z₁ z₂ r₁ r₂ →
      ∀ᵐ ω ∂P, ∀ᵐ p ∂((chaos S β ω)[|Metric.closedBall z₁ r₁]).prod ((chaos S β ω)[|Metric.closedBall z₂ r₂]), intDist (D (S.Hfine ω)).toExtMetric U p.1 p.2 < ∞) :
    IsMetricAssignment K ψ (ψ * setCharge K ψ) D := by
  have hL : ∀ {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {g : Ω → Distr d}, IsAdmissible (E := Space d) g P → IsLGFPlusCont g P := fun hg => (ST.isAdmissible_iff_LGF _ _).1 hg
  refine ⟨hD.strong.measurable, fun P _ g hg => hD.strong.length P g (hL hg), fun P _ g hg => ?_, fun P _ g hg U z₁ z₂ r₁ r₂ hb => ?_, fun P _ g hg U => ?_, fun P _ g hg => hD.strong.weyl P g (hL hg),
    fun P _ g hg z r hr O => ?_, hs⟩
  · filter_upwards [NonposCharge.Proofs.axioms_locallyRegular hd hψ hD.strong P g (hL hg)] with ω hω γ a b hγ _
    exact hω.continuous_val.comp_continuousOn hγ.2
  · exact hD.strong.ball_finite P g (hL hg) U hb.connected z₁ z₂ r₁ r₂ hb.pos₁ hb.pos₂ hb.subset₁ hb.subset₂ hb.disjoint
  · obtain ⟨F, hF, h⟩ := hD.strong.locality P g (hL hg) U
    refine ⟨F, hF, ?_⟩
    filter_upwards [h] with ω hω x y using hω (x, y)
  · have h0 : ∀ k : Distr d, HigherDimLQGMetric.addConst k 0 = k := fun k => by
      change k + Distribution.ofFun ⊤ (0 : Space d → ℝ) volume ⊤ = k
      rw [Distribution.ofFun_zero, add_zero]
    have hk : IsLGFPlusCont (fun ω => affineComp r z (g ω)) P := by simpa only [h0] using (hL hg).affine hr z 0
    filter_upwards [hD.strong.covariance P g (hL hg) r hr z, hD.strong.addConst P _ hk, Rot.orthogonal_covariance hd K hψ hD O P _ ((ST.isAdmissible_iff_LGF _ _).2 hk)] with ω h1 h2 h3 x y
    rw [add_comm z, add_comm z, h1, h2, similarO, Can.similar_eq (by omega), h3, Real.rpow_def_of_pos hr]
    congr 3; ring

/-! ### The upper thickness -/

theorem smoothAvg_addConst (hd : 0 < d) (φ : PinDensity (Space d)) (h : Distr d) (c : ℝ) (k : ℕ) (x : Space d) : smoothAvg φ (addF h fun _ => c) k x = smoothAvg φ h k x + c := by
  have hr : (0 : ℝ) < 2⁻¹ ^ k := by positivity
  rw [smoothAvg, smoothAvg, Can.similar_eq hd, Can.similar_eq hd]
  have h1 : affineComp ((2 : ℝ)⁻¹ ^ k) x (addF h fun _ => c) = addF (affineComp ((2 : ℝ)⁻¹ ^ k) x h) fun _ => c := by
    change affineComp _ x (h + ofCont (ContinuousMap.const _ c)) = affineComp _ x h + ofCont (ContinuousMap.const _ c)
    have h2 := HigherDimLQGMetric.affineComp_sub ((2 : ℝ)⁻¹ ^ k) x (h + ofCont (ContinuousMap.const _ c)) (ofCont (ContinuousMap.const _ c))
    rw [add_sub_cancel_right, HigherDimLQGMetric.affineComp_ofCont hr] at h2
    rw [h2]; exact (sub_add_cancel _ _).symm
  rw [h1, Pin.addF_const_apply]

/-- If two real sequences differ by a null sequence, the upper limits in `[-∞,∞]` satisfy `limsup u ≤ limsup v`. -/
theorem limsup_le_of_sub {u v : ℕ → ℝ} (h : Tendsto (fun k => u k - v k) atTop (𝓝 0)) : limsup (fun k => (u k : EReal)) atTop ≤ limsup (fun k => (v k : EReal)) atTop := by
  have h0 : limsup (fun k => ((u k - v k : ℝ) : EReal)) atTop = 0 := ((continuous_coe_real_ereal.tendsto 0).comp h).limsup_eq
  have h1 := EReal.limsup_add_le (u := fun k => ((u k - v k : ℝ) : EReal)) (v := fun k => (v k : EReal)) (f := atTop) (Or.inl (by rw [h0]; simp)) (Or.inl (by rw [h0]; simp))
  rw [h0, zero_add] at h1
  refine le_trans (le_of_eq ?_) h1
  congr 1; funext k
  simp only [Pi.add_apply, ← EReal.coe_add, sub_add_cancel]

/-- **`ᾱ_{h+c} = ᾱ_h`**. -/
theorem upperThickness_addConst (hd : 0 < d) (φ : PinDensity (Space d)) (h : Distr d) (c : ℝ) (x : Space d) : upperThickness φ (addF h fun _ => c) x = upperThickness φ h x := by
  have hl : Tendsto (fun k : ℕ => c / ((k : ℝ) * Real.log 2)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_mul_const (Real.log_pos one_lt_two))
  refine le_antisymm (limsup_le_of_sub (hl.congr fun k => ?_)) (limsup_le_of_sub ((neg_zero (G := ℝ) ▸ hl.neg).congr fun k => ?_)) <;> rw [smoothAvg_addConst hd] <;> ring

end ChargeContinuity.ST
