import PositiveQMetric.S21.EndpointProblems
import PositiveQMetric.Assembly.Vocab
import PositiveQMetric.S13.Lemma13_1
import HigherDimLQGMetric.Field.Basic
import HigherDimLQGMetric.Field.SphereAvgBasic

/-!
# SV-21.7 / SV-21.14: invariance of the endpoint data under counting shifts

Theorem 13.46, paper p. 96–97, text lines 5108–5110 (SV-21.14) and Lemma 13.45
(SV-21.7): in the shifted event `B_Z(h) = A_Z(h + f_Z)` the discounted
competitor is `D_{(h+f_Z)-f_Z} = D_h`, the endpoint sets `K_i` and the macro unit
`S` are unchanged because `f_Z` vanishes on the buffers `U_i` and on the macro
averaging sphere. Hence any selector that is a function of
`(D/S, K₁, K₂)` returns the same curve for every shifted output.

* `s21_shift_discount_cancel`: `D (h + f - f) = D h` (field identity).
* `s21_endpointSet_weyl_invariant`: deterministic, on the Weyl identity
  `E' = w·E` with `w = exp(ξ f)`, `f = 0` on `U`: `K_i(E') = K_i(E)`.
* `s21_continuous_val_ae`: for a strong assignment, a.s. the identity from the
  metric topology to the Euclidean one is continuous (bounded balls, Lemma 13.1).
* `s21_endpointSet_shift_ae`: for a strong canonical assignment, on one
  almost-sure event, for **every** continuous `f` vanishing on `U`, the endpoint
  sets of `h + f` and `h` coincide.
* `s21_unit_shift_invariant`: `(h + f)_r(z) = h_r(z)` when `f` vanishes on the
  averaging sphere (wherever the defining limit of `h_r(z)` exists).
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Topology
open scoped ENNReal

namespace PositiveQMetric

/-- The shifted discounted competitor is the base competitor. -/
theorem s21_shift_discount_cancel {d : ℕ} {Y : Type*} (D : Distribution d → Y)
    (h : Distribution d) (f : C(Space d, ℝ)) :
    D (HigherDimLQGMetric.addFun (HigherDimLQGMetric.addFun h f) (-f)) = D h := by
  rw [HigherDimLQGMetric.addFun_neg]

/-- **Endpoint sets are invariant** under a Weyl perturbation vanishing on the
buffer `U ⊇ V`, `q ∈ U`. -/
theorem s21_endpointSet_weyl_invariant {d : ℕ} (E E' : LSCMetric (Space d))
    (hval : Continuous E.toExtMetric.val) (ξ : ℝ) (f : C(Space d, ℝ))
    (hweyl : ∀ x y, E' (x, y) =
      E.toExtMetric.weightedDistOn (fun z => Real.exp (ξ * f z)) univ (x, y))
    {V U : Set (Space d)} (hVU : V ⊆ U) {q : Space d} (hq : q ∈ U)
    (hf0 : ∀ x ∈ U, f x = 0) (r : ℝ) :
    s21EndpointSet E'.toExtMetric V U q r = s21EndpointSet E.toExtMetric V U q r := by
  set w : Space d → ℝ := fun z => Real.exp (ξ * f z) with hwdef
  have hw : Continuous (w ∘ E.toExtMetric.val) :=
    (Real.continuous_exp.comp (continuous_const.mul f.continuous)).comp hval
  have hpos : ∀ x, 0 < w x := fun x => Real.exp_pos _
  have hE' : E'.toExtMetric = E.toExtMetric.weighted w hw hpos :=
    ExtMetric.ext fun p => hweyl p.1 p.2
  apply s21EndpointSet_congr
  intro x hx
  change E'.toExtMetric.internal U (⟨x, hVU hx⟩, ⟨q, hq⟩) =
    E.toExtMetric.internal U (⟨x, hVU hx⟩, ⟨q, hq⟩)
  rw [hE']
  exact s21_internal_weyl_eq_of_one_on E.toExtMetric w hw hpos U
    (fun z hz => by simp [hwdef, hf0 z hz]) _ _

/-- For a strong assignment, almost surely the metric topology controls the
Euclidean one (metric-bounded sets are Euclidean bounded, Lemma 13.1). -/
theorem s21_continuous_val_ae (p : Assembly.Parameters) (E : Assembly.Rule p)
    (hE : Assembly.Strong p E) {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (h : Ω → Distribution p.d)
    (hh : HigherDimLQGMetric.IsNormalizedLGF h P) :
    ∀ᵐ ω ∂P, Continuous (E (h ω)).toExtMetric.val := by
  filter_upwards [(S13.lemma13_1 p E hE.2.1 hE.1 hE.2.2 P h hh).1] with ω hω
  apply LSCMetric.continuous_val_of_bounded_balls
  intro x
  apply hω.2.1
  refine ⟨2, by norm_num, fun y hy z hz => ?_⟩
  calc E (h ω) (y, z) ≤ E (h ω) (y, x) + E (h ω) (x, z) := (E (h ω)).toExtMetric.triangle _ _ _
    _ ≤ 1 + 1 := by
        refine add_le_add hy ?_
        have : (E (h ω)).toExtMetric (x, z) = (E (h ω)).toExtMetric (z, x) :=
          (E (h ω)).toExtMetric.comm x z
        change (E (h ω)).toExtMetric (x, z) ≤ 1
        rw [this]; exact hz
    _ = 2 := by norm_num

/-- **SV-21.14, invariant endpoint sets on one event.** For a strong
assignment `E`, almost surely, for every continuous `f` vanishing on the
buffer `U ⊇ V` (with `q ∈ U`), the endpoint sets of `h + f` and `h` coincide. -/
theorem s21_endpointSet_shift_ae (p : Assembly.Parameters) (E : Assembly.Rule p)
    (hE : Assembly.Strong p E) {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (h : Ω → Distribution p.d)
    (hh : HigherDimLQGMetric.IsNormalizedLGF h P) :
    ∀ᵐ ω ∂P, ∀ (f : C(Space p.d, ℝ)) (V U : Set (Space p.d)) (q : Space p.d) (r : ℝ),
      V ⊆ U → q ∈ U → (∀ x ∈ U, f x = 0) →
      s21EndpointSet (E (HigherDimLQGMetric.addFun (h ω) f)).toExtMetric V U q r =
        s21EndpointSet (E (h ω)).toExtMetric V U q r := by
  filter_upwards [hE.2.1.weyl P h hh.1.isLGFPlusCont, s21_continuous_val_ae p E hE P h hh]
    with ω hw hval f V U q r hVU hq hf0
  exact s21_endpointSet_weyl_invariant (E (h ω)) (E (HigherDimLQGMetric.addFun (h ω) f)) hval
    p.ξ.1 f (hw f) hVU hq hf0 r

/-- **SV-21.14, invariant unit.** Wherever the defining limit of `h_r(z)`
exists, a perturbation vanishing (a.e. for the sphere law) on the averaging
sphere does not change the spherical average, hence not the unit
`S = R^{ξQ} exp(ξ h_r(z))`. -/
theorem s21_unit_shift_invariant {d : ℕ} {h : Distribution d} {r : ℝ} {z : Space d} {a : ℝ}
    (ha : Tendsto (HigherDimLQGMetric.sphereAvgSeq h r z) atTop (𝓝 a)) (f : C(Space d, ℝ))
    (hf : ∀ᵐ u ∂(HigherDimLQGMetric.unitSphereProb d), f (z + r • u) = 0) :
    HigherDimLQGMetric.sphereAvg (HigherDimLQGMetric.addFun h f) r z =
      HigherDimLQGMetric.sphereAvg h r z := by
  rw [HigherDimLQGMetric.sphereAvg_addFun_of_tendsto ha f, integral_eq_zero_of_ae hf, add_zero]

end PositiveQMetric

#print axioms PositiveQMetric.s21_shift_discount_cancel
#print axioms PositiveQMetric.s21_endpointSet_weyl_invariant
#print axioms PositiveQMetric.s21_continuous_val_ae
#print axioms PositiveQMetric.s21_endpointSet_shift_ae
#print axioms PositiveQMetric.s21_unit_shift_invariant
