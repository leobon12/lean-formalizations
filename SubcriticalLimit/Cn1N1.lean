import SubcriticalLimit.Cn1Incl

/-!
# The subcritical metrics of `HigherDimLQGMetric` are the metrics of the statements

For `0 < ζ < c` a strong exponential metric `E` with values in `ContMetric d` and median one gives, by the inclusion `ofCont`, a metric with `IsMedianMetric d ζ`. One lemma for each clause:
`ofCont_locality`, `ofCont_weyl_law`, `ofCont_covariance`, `ofCont_ball_finite`, `ofCont_continuum_finite`, `ofCont_medianOne`. The median: the library has "1 is a median"; the lower median is 1 because the law of
the unit distance has no gap (`HigherDimLQGMetric.lemma103_not_halves`).
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory TopologicalSpace Set Filter Topology
open PositiveQMetric AllChargeCovariance LQGMetric.MetricGeometry
open HigherDimLQGMetric (ContMetric normLGFLaw IsLGFPlusCont IsStrongExpMetric restrictTo addFun addConst affineComp DistOn)
open HigherDimLFPP (e₁)
open scoped ENNReal

namespace SubcriticalLimit.Cn1

variable {d : ℕ} {ζ q : ℝ} {E : Distribution d → ContMetric d}

section Clauses
variable {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (η : Ω → Distribution d) (hη : IsLGFPlusCont η P)
include hη

/-- (A2) -/
theorem ofCont_locality (hE : IsStrongExpMetric d ζ q E) (U : Opens (Space d)) : ∃ F : DistOn U → (U × U → ℝ≥0∞), Measurable F ∧
    ∀ᵐ ω ∂P, ∀ p : U × U, (ofCont (E (η ω))).toExtMetric.internal U p = F (restrictTo U (η ω)) p := by
  obtain ⟨F, hF, h⟩ := hE.locality P η hη U
  refine ⟨fun g p => F g p.1 p.2, ?_, ?_⟩
  · exact Measurable.of_eval fun p : U × U => (measurable_pi_apply (p.2 : Space d)).comp ((measurable_pi_apply (p.1 : Space d)).comp hF)
  filter_upwards [h] with ω hω p
  exact (ofCont_internal _ _ _ _).trans (hω p.1 p.1.2 p.2 p.2.2)

/-- (A3) -/
theorem ofCont_weyl_law (hE : IsStrongExpMetric d ζ q E) : ∀ᵐ ω ∂P, ∀ f : C(Space d, ℝ), ∀ x y : Space d,
    ofCont (E (addFun (η ω) f)) (x, y) = NonposCharge.weyl (ofCont (E (η ω))).toExtMetric (fun z => Real.exp (ζ * f z)) (x, y) := by
  filter_upwards [hE.weyl P η hη] with ω hω f x y
  rw [ofCont_weyl, hω f x y]; rfl

/-- (A4) -/
theorem ofCont_covariance (hE : IsStrongExpMetric d ζ q E) (r : ℝ) (hr : 0 < r) (z : Space d) : ∀ᵐ ω ∂P, ∀ u v : Space d,
    ofCont (E (η ω)) (r • u + z, r • v + z) = ofCont (E (addConst (affineComp r z (η ω)) (q * Real.log r))) (u, v) := by
  filter_upwards [hE.coord P η hη r hr z] with ω hω u v
  exact congrArg ENNReal.ofReal (hω u v)

/-- Internal distances between nonempty subsets of a connected open set are finite. -/
theorem ofCont_set_finite (hE : IsStrongExpMetric d ζ q E) (U : Opens (Space d)) (hU : IsConnected (U : Set (Space d))) {A B : Set (Space d)} (hA : A.Nonempty) (hB : B.Nonempty) (hAU : A ⊆ U) (hBU : B ⊆ U) :
    ∀ᵐ ω ∂P, (⨅ x ∈ A, ⨅ y ∈ B, internalEDist ((ofCont (E (η ω))).toExtMetric.pt '' (U : Set (Space d))) ((ofCont (E (η ω))).toExtMetric.pt x) ((ofCont (E (η ω))).toExtMetric.pt y)) < ∞ := by
  obtain ⟨x, hx⟩ := hA
  obtain ⟨y, hy⟩ := hB
  filter_upwards [hE.length P η hη] with ω hω
  exact (iInf₂_le_of_le x hx (iInf₂_le y hy)).trans_lt (ofCont_internal_lt_top hω U.isOpen hU.isPreconnected (hAU hx) (hBU hy))

end Clauses

/-- **The strong axioms.** No sign or size of `q` is needed. -/
theorem ofCont_strong (hE : IsStrongExpMetric d ζ q E) : IsStrongMetric ζ q fun g => ofCont (E g) where
  strong :=
    { measurable := measurable_ofCont.comp hE.measurable
      length := fun P _ η hη => (hE.length P η hη).mono fun _ h => ofCont_isLength h
      locality := fun P _ η hη U => ofCont_locality P η hη hE U
      weyl := fun P _ η hη => ofCont_weyl_law P η hη hE
      covariance := fun P _ η hη r hr z => ofCont_covariance P η hη hE r hr z
      ball_finite := fun P _ η hη U hU _ _ _ _ h₁ h₂ hB₁ hB₂ _ =>
        ofCont_set_finite P η hη hE U hU (Metric.nonempty_closedBall.2 h₁.le) (Metric.nonempty_closedBall.2 h₂.le) hB₁ hB₂ }
  continuum_finite := fun _ _ _ P _ η hη U hU _ _ _ _ h₁ h₂ _ _ hK₁ hK₂ _ => ofCont_set_finite P η hη hE U hU h₁.nonempty h₂.nonempty hK₁ hK₂

/-- **The median**: if 1 is a median of the unit distance, it is the lower median. -/
theorem ofCont_medianOne (hd : 2 ≤ d) (hζ : 0 < ζ) (hE : IsStrongExpMetric d ζ q E) (hm : HigherDimLQGContinuity.IsMedianOne d E) : MedianOne fun g => ofCont (E g) := by
  have := ST.isProbabilityMeasure_law hd
  refine le_antisymm (sInf_le ?_) (le_sInf fun m (hm1 : 2⁻¹ ≤ normLGFLaw d {g | ofCont (E g) (0, e₁ d) ≤ m}) => ?_)
  · change 2⁻¹ ≤ normLGFLaw d {g | ENNReal.ofReal ((E g).1 (0, e₁ d)) ≤ 1}
    simpa only [ENNReal.ofReal_le_one] using hm.1
  · by_contra hlt
    have hlt := not_le.1 hlt
    have ht : m ≠ ∞ := (hlt.trans ENNReal.one_lt_top).ne
    refine HigherDimLQGMetric.lemma103_not_halves hd hζ (HigherDimLQGMetric.lemma101 hd hζ hE) (normLGFLaw d) id (ST.isNormalizedLGF_law hd) (m₁ := m.toReal) (m₂ := 1) ?_ ⟨?_, hm.2⟩
    · exact ENNReal.toReal_lt_of_lt_ofReal (by rwa [ENNReal.ofReal_one])
    · refine hm1.trans (measure_mono fun g hg => ?_)
      exact (ENNReal.ofReal_le_iff_le_toReal ht).1 hg

end SubcriticalLimit.Cn1

namespace SubcriticalLimit

/-- The subcritical metrics of `HigherDimLQGMetric` are the median-one metrics of the main theorems. -/
theorem N1 {d : ℕ} (hd : 3 ≤ d) {ζ : ℝ} (hζ : ζ ∈ Ioo 0 (zetaC d)) {E : Distribution d → ContMetric d} (hE : HigherDimLQGMetric.IsStrongExpMetric d ζ (Q d ζ) E) (hm : HigherDimLQGContinuity.IsMedianOne d E) :
    ∃ D : Distribution d → LSCMetric (Space d), IsMedianMetric d ζ D ∧ ∀ g x y, D g (x, y) = ENNReal.ofReal ((E g).1 (x, y)) :=
  ⟨fun g => Cn1.ofCont (E g), ⟨Cn1.ofCont_strong hE, Cn1.ofCont_medianOne (by omega) hζ.1 hE hm⟩, fun _ _ _ => rfl⟩

end SubcriticalLimit
