import AllChargeCovariance.ChaDefs
import AllChargeCovariance.GluDef
import AllChargeCovariance.PlaneCopy
import AllChargeCovariance.PlaneInternal
import NonposCharge.Defs.S09

/-!
# The pulled-back metric : definitions and the list of its properties

`D` is the whole-space metric, `φ : U → V` conformal (for example the chart `Cha.chart hp`, `U = ℝ^d \ {p}`), `W ⊆ U` compact, `η` an admissible field.

**The deterministic object.** `pull φ W X : ExtMetric (Space d)` for a metric `X` on `ℝ^d`: `X(φ x, φ y; φ(W))` for `x, y ∈ W`; `0` for `x = y`; `∞` for the other pairs. So the metric for the chart `ψ_p` on `F` is
`pull (psi p) F (D g')`, and no metric "without `F`" is needed: a smaller `F` is a larger metric (`pull` is antitone in `W`), and the internal distance of
`pull φ W X` in `S ⊆ W` is `intDist X (φ '' S) (φ x) (φ y)`.

**The field.** `IsRep q φ N P η P' π g'`: `(Ω', P', π)` is an extension of `(Ω, P)`, `g'` is admissible on it, and `g' = η^φ` on `φ(N)`.

**The random object.** `IsPullMet D q φ W P η M`: `M ω` is `pull φ W (D g')` for every such `g'` with `W ⊆ N`. It is a property of `(η, M)`; an `M` with this property is given by `functional`.

**The theorems** are the fields of `PullTheory ψ q D`, (a)-(e) and two more. `Pul.pullTheory` (file `PulFinal.lean`) proves `PullTheory` for `3 ≤ d` and every strong metric at the charge
`setCharge K ψ`. Several files take `(T : Pul.PullTheory ψ q D)` as an argument.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory TopologicalSpace Set
open PositiveQMetric NonposCharge HigherDimLQGMetric LQGMetric.MetricGeometry
open scoped Distributions ENNReal

namespace AllChargeCovariance.Pul

attribute [local instance] cylinder

variable {d : ℕ}

open Classical in
/-- `X(φ x, φ y; φ(W))` for `x, y ∈ W`, `0` on the diagonal, `∞` for the other pairs. (If `φ` is not injective on `W`, the value is `∞` off the diagonal; this case does not occur.) -/
def pullFun (φ : Space d → Space d) (W : Set (Space d)) (X : ExtMetric (Space d)) (p : Space d × Space d) : ℝ≥0∞ :=
  if p.1 = p.2 then 0 else if InjOn φ W ∧ p.1 ∈ W ∧ p.2 ∈ W then AllChargeCovariance.intDist X (φ '' W) (φ p.1) (φ p.2) else ∞

/-- **The pulled-back metric**, deterministic. -/
def pull (φ : Space d → Space d) (W : Set (Space d)) (X : ExtMetric (Space d)) : ExtMetric (Space d) where
  dist := pullFun φ W X
  isExtMetric := by
    refine ⟨fun x => by simp [pullFun], fun x y h => ?_, fun x y => ?_, fun x y z => ?_⟩
    · by_contra hne
      rw [pullFun, ite_eq_right hne] at h
      split_ifs at h with h1
      · refine hne (h1.1 h1.2.1 h1.2.2 ?_)
        have h2 := Plane.le_intDist_self X (φ '' W) (φ x) (φ y)
        exact (X.eq_zero_iff _ _).1 (le_antisymm (h2.trans h.le) bot_le)
      · exact absurd h ENNReal.top_ne_zero
    · by_cases h : x = y
      · rw [h]
      · simp only [pullFun, ite_eq_right h, ite_eq_right (Ne.symm h)]
        by_cases hW : InjOn φ W ∧ x ∈ W ∧ y ∈ W
        · rw [ite_eq_left hW, ite_eq_left ⟨hW.1, hW.2.2, hW.2.1⟩]
          exact internalEDist_comm _ _ _
        · rw [ite_eq_right hW, ite_eq_right fun h' => hW ⟨h'.1, h'.2.2, h'.2.1⟩]
    · by_cases h1 : x = y
      · subst h1; simp [pullFun]
      by_cases h2 : y = z
      · subst h2; simp [pullFun]
      by_cases h3 : x = z
      · rw [h3]; simp [pullFun]
      simp only [pullFun, ite_eq_right h1, ite_eq_right h2, ite_eq_right h3]
      by_cases hW : InjOn φ W ∧ x ∈ W ∧ y ∈ W
      · by_cases hW' : InjOn φ W ∧ y ∈ W ∧ z ∈ W
        · rw [ite_eq_left hW, ite_eq_left hW', ite_eq_left ⟨hW.1, hW.2.1, hW'.2.2⟩]
          exact internalEDist_triangle _ _ _ _
        · rw [ite_eq_right hW', add_top]; exact le_top
      · rw [ite_eq_right hW, top_add]; exact le_top

theorem pull_apply (φ : Space d → Space d) (W : Set (Space d)) (X : ExtMetric (Space d)) (p : Space d × Space d) : pull φ W X p = pullFun φ W X p := rfl

section Fields
variable {U V : Opens (Space d)} {Ω : Type} [MeasurableSpace Ω]

/-- **`g'` represents `η^φ` on `φ(N)`**: on an extension `(Ω', P', π)` of `(Ω, P)`, `g'` is admissible and `g'|_{φ(N)} = (η|_U)^φ|_{φ(N)}` almost surely. (`Glu.img φ N` is the open set `φ(N)`.) -/
structure IsRep (q : ℝ) (φ : ConformalDiffeo U V) (N : Opens (Space d)) (P : Measure Ω) (η : Ω → Distribution d) {Ω' : Type} [MeasurableSpace Ω'] (P' : Measure Ω') (π : Ω' → Ω)
    (g' : Ω' → Distribution d) : Prop where
  mp : MeasurePreserving π P' P
  adm : IsAdmissible (E := Space d) g' P'
  eq : ∀ᵐ ω' ∂P', restr (Glu.img φ N) (g' ω') = restr (Glu.img φ N) (confPush q φ (restr U (η (π ω'))))

/-- **`M` is the metric `D_{η^φ}` pulled back by `φ` to `W`**: `M (π ω') = pull φ W (D (g' ω'))` almost surely, for every `g'` which represents `η^φ` on a neighbourhood of `φ(W)`. -/
def IsPullMet (D : Distribution d → LSCMetric (Space d)) (q : ℝ) (φ : ConformalDiffeo U V) (W : Set (Space d)) (P : Measure Ω) (η : Ω → Distribution d)
    (M : Ω → ExtMetric (Space d)) : Prop :=
  ∀ N : Opens (Space d), W ⊆ N → N ≤ U → ∀ {Ω' : Type} [MeasurableSpace Ω'] (P' : Measure Ω') (π : Ω' → Ω) (g' : Ω' → Distribution d), IsRep q φ N P η P' π g' →
    ∀ᵐ ω' ∂P', M (π ω') = pull φ.toFun W (D (g' ω')).toExtMetric

end Fields

/-- **The properties of the pulled-back metric.** `D` a whole-space metric with parameters `(ψ, q)`. All maps `φ` are conformal, on arbitrary open sets, unless connectedness is written. -/
structure PullTheory (ψ q : ℝ) (D : Distribution d → LSCMetric (Space d)) : Prop where
  /-- Fields which represent `η^φ` exist near every compact subset of a connected `U`, on `Ω × 𝓓'(ℝ^d)`. Almost sure statements about `ω` come back from there (`Descends`). Moreover `g' = G + f` with a whole-space
  field `G` (the second coordinate). -/
  exists_rep : ∀ {U V : Opens (Space d)} (φ : ConformalDiffeo U V), IsPreconnected (U : Set (Space d)) → ∀ {W : Set (Space d)}, IsCompact W → W ⊆ U →
    ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (η : Ω → Distribution d), IsAdmissible (E := Space d) η P →
      ∃ N : Opens (Space d), W ⊆ N ∧ N ≤ U ∧ ∃ (Q : Measure (Ω × Distribution d)) (f : Ω × Distribution d → C(Space d, ℝ)), IsProbabilityMeasure Q ∧ Plane.Descends P Q Prod.fst ∧
        IsWholeSpaceField (E := Space d) Prod.snd Q ∧ Measurable f ∧ IsRep q φ N P η Q Prod.fst fun ω => ω.2 + Distribution.ofFun ⊤ (f ω) volume ⊤
  /-- If `η` is itself a whole-space field, then `f` is a random CONSTANT `c` plus a deterministic function `q·u`, and `u = log λ_{φ⁻¹}` on `φ(N)`. -/
  exists_rep_whole : ∀ {U V : Opens (Space d)} (φ : ConformalDiffeo U V), IsPreconnected (U : Set (Space d)) → ∀ {W : Set (Space d)}, IsCompact W → W ⊆ U →
    ∃ (N : Opens (Space d)) (u : C(Space d, ℝ)), W ⊆ N ∧ N ≤ U ∧ (∀ y ∈ Glu.img φ N, u y = Real.log (φ.symm.lam y)) ∧
      ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (η : Ω → Distribution d), IsWholeSpaceField (E := Space d) η P →
        ∃ (Q : Measure (Ω × Distribution d)) (c : Ω × Distribution d → ℝ), IsProbabilityMeasure Q ∧ Plane.Descends P Q Prod.fst ∧ IsWholeSpaceField (E := Space d) Prod.snd Q ∧ Measurable c ∧
          IsRep q φ N P η Q Prod.fst fun ω => ω.2 + Distribution.ofFun ⊤ (fun y => c ω + q * u y) volume ⊤
  /-- (a), uniqueness -/
  unique : ∀ {U V : Opens (Space d)} (φ : ConformalDiffeo U V), IsPreconnected (U : Set (Space d)) → ∀ {W : Set (Space d)}, IsCompact W → W ⊆ U →
    ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (η : Ω → Distribution d), IsAdmissible (E := Space d) η P →
      ∀ M M' : Ω → ExtMetric (Space d), IsPullMet D q φ W P η M → IsPullMet D q φ W P η M' → ∀ᵐ ω ∂P, M ω = M' ω
  /-- (a) existence and measurability, (b) regularity, (d) locality: one Borel function `Φ` of the field on `U`, with locally regular values, for countably many input laws. For the dependence on the field in a smaller open
  `O ⊇ W` apply this to `Glu.res φ O` and use `mono`. -/
  functional : ∀ {U V : Opens (Space d)} (φ : ConformalDiffeo U V), IsPreconnected (U : Set (Space d)) → ∀ {W : Set (Space d)}, IsCompact W → W ⊆ U →
    ∀ {ι : Type} [Countable ι] {Ω : ι → Type} [∀ i, MeasurableSpace (Ω i)] (P : ∀ i, Measure (Ω i)) [∀ i, IsProbabilityMeasure (P i)] (η : ∀ i, Ω i → Distribution d),
      (∀ i, IsAdmissible (E := Space d) (η i) (P i)) → ∃ Φ : 𝓓'(U, ℝ) → ExtMetric (Space d), Measurable Φ ∧ (∀ T, IsLocallyRegular (Φ T)) ∧
        ∀ i, IsPullMet D q φ W (P i) (η i) fun ω => Φ (restr U (η i ω))
  /-- (b) -/
  regular : ∀ {U V : Opens (Space d)} (φ : ConformalDiffeo U V), IsPreconnected (U : Set (Space d)) → ∀ {W : Set (Space d)}, IsCompact W → W ⊆ U →
    ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (η : Ω → Distribution d), IsAdmissible (E := Space d) η P →
      ∀ M : Ω → ExtMetric (Space d), IsPullMet D q φ W P η M → ∀ᵐ ω ∂P, IsLocallyRegular (M ω)
  /-- (d) Smaller sets: from `(U, W)` to `(O, F)`, `F ⊆ W`, `F ⊆ O ≤ U`. -/
  mono : ∀ {U V : Opens (Space d)} (φ : ConformalDiffeo U V), IsPreconnected (U : Set (Space d)) → ∀ {W : Set (Space d)}, IsCompact W → W ⊆ U →
    ∀ (O : Opens (Space d)) (hO : O ≤ U) {F : Set (Space d)}, IsCompact F → F ⊆ W → F ⊆ O →
      ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (η : Ω → Distribution d), IsAdmissible (E := Space d) η P →
        ∀ M : Ω → ExtMetric (Space d), IsPullMet D q φ W P η M → IsPullMet D q (Glu.res φ O hO) F P η fun ω => pull id F (M ω)
  /-- (c) Weyl, for random continuous `f` on the same space. -/
  weyl : ∀ {U V : Opens (Space d)} (φ : ConformalDiffeo U V), IsPreconnected (U : Set (Space d)) → ∀ {W : Set (Space d)}, IsCompact W → W ⊆ U →
    ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (η : Ω → Distribution d), IsAdmissible (E := Space d) η P →
      ∀ f : Ω → C(Space d, ℝ), Measurable f → ∀ M : Ω → ExtMetric (Space d), IsPullMet D q φ W P η M →
        IsPullMet D q φ W P (fun ω => addFun (η ω) (f ω)) fun ω => weylMet (M ω) fun x => Real.exp (ψ * f ω x)
  /-- (e) **Zoom**, for any two conformal maps with `φ(z + r x) = b + s O φ'(x)` on `U'`, `O` a linear isometry; the new field is `η(z + r·) + q log r`, the one of axiom (A4), and the new metric
  is `(x, y) ↦ M(z + r x, z + r y)`. -/
  zoom : ∀ {U V U' V' : Opens (Space d)} (φ : ConformalDiffeo U V) (φ' : ConformalDiffeo U' V') (z b : Space d) (r s : PosReal) (O : Space d ≃ₗᵢ[ℝ] Space d),
    IsPreconnected (U : Set (Space d)) → (∀ x ∈ U', z + (r : ℝ) • x ∈ U ∧ φ.toFun (z + (r : ℝ) • x) = b + (s : ℝ) • O (φ'.toFun x)) →
      ∀ {W : Set (Space d)}, IsCompact W → W ⊆ U → (fun x => z + (r : ℝ) • x) ⁻¹' W ⊆ U' →
        ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (η : Ω → Distribution d), IsAdmissible (E := Space d) η P →
          ∀ M : Ω → ExtMetric (Space d), IsPullMet D q φ W P η M →
            IsPullMet D q φ' ((fun x => z + (r : ℝ) • x) ⁻¹' W) P
              (fun ω => addConst (affineComp (r : ℝ) z (η ω)) (q * Real.log r)) fun ω => affMet 1 r z (M ω)
  /-- **Swap**: if `g'` represents `η^φ` near `φ(W)`, then `η` represents `g'^{φ⁻¹}` near `W`, and the metric of `g'` pulled back by `φ⁻¹` to `φ(W)` is `D_η(φ⁻¹x, φ⁻¹y; W)`. -/
  swap : ∀ {U V : Opens (Space d)} (φ : ConformalDiffeo U V), IsPreconnected (U : Set (Space d)) → ∀ {W : Set (Space d)}, IsCompact W → W ⊆ U →
    ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (η : Ω → Distribution d), IsAdmissible (E := Space d) η P →
      ∀ (N : Opens (Space d)) (hN : N ≤ U), W ⊆ N → ∀ {Ω' : Type} [MeasurableSpace Ω'] (P' : Measure Ω') (π : Ω' → Ω) (g' : Ω' → Distribution d), IsRep q φ N P η P' π g' →
        IsPullMet D q (Glu.res φ N hN).symm (φ.toFun '' W) P' g' fun ω' => pull φ.invFun (φ.toFun '' W) (D (η (π ω'))).toExtMetric

end AllChargeCovariance.Pul
