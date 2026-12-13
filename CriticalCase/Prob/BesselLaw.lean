import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
import Mathlib.MeasureTheory.Constructions.Cylinders
import Mathlib.MeasureTheory.Measure.Typeclasses.Finite
import BouRabeeGwynne.BrownianContinuousLaw

/-!
# P-QL: the barrier law `Q_L` as a predicate (reduced P-QL)

Packet P-CD-P-QL of `planning/PACKETS-CD.md` (blueprint CHAOS §4.13, reduced by PACKETS-CD §6 D5). Source: CD l. 1062–1079
(Lemma 7.1: `Q_L` is the law of `L − R`, `R` a three-dimensional Bessel process started from `L`).

`Q_L` is characterized through its Doob-transform prefixes: for every time `t` and every measurable `Φ ≥ 0` that only sees
the path on `[0, t]`,
`∫ Φ dQ_L = ∫ Φ(b) · (L − b_t)/L · 1{b_s < L, s ≤ t} dW(b)` with `W` the Wiener law (`BouRabeeGwynne.realWienerLaw`).

* `IsQL` — the predicate (verbatim from `planning/drafts/PLAN-CD/ProbeC.lean` l. 188–194).
* `IsQL.unique` — **headline**: two such measures are equal (π-λ over the finite-time cylinder sets, which generate the
  Borel σ-algebra of `C(ℝ≥0, ℝ)` by Mathlib `ContinuousMap.borel_eq_iSup_comap_eval`).
* `IsQL.iff_eq`, `IsQL.congr` — consumer forms of uniqueness.
* Prefix consistency: `IsQL.lintegral_eq_of_le` (the identity at a prefix `t` also holds at every later time `t' ≥ t`) and
  `IsQL.rhs_eq_of_le` (the Doob-transform right-hand sides at `t ≤ t'` agree on `[0, t]`-functionals whenever some `Q_L`
  exists).

Existence of `Q_L` is not part of this packet (R3d, `cd.lem.7.1#construction-of-N`).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory Set
open scoped ENNReal NNReal

namespace CriticalCase.Prob

open Classical in
/-- `Q` is the law of `L − R` (`R` = BES³ from `L`), characterized by its Doob-transform prefixes (CHAOS §4.13;
CD l. 1062–1079). -/
def IsQL (L : ℝ) (Q : Measure C(ℝ≥0, ℝ)) : Prop :=
  IsProbabilityMeasure Q ∧ ∀ (t : ℝ≥0) (Φ : C(ℝ≥0, ℝ) → ℝ≥0∞), Measurable Φ →
    (∀ b b' : C(ℝ≥0, ℝ), (∀ s ≤ t, b s = b' s) → Φ b = Φ b') →
    ∫⁻ b, Φ b ∂Q = ∫⁻ b, Φ b * ENNReal.ofReal ((L - b t) / L) *
      (if ∀ s ≤ t, b s < L then 1 else 0) ∂BouRabeeGwynne.realWienerLaw

/-- The Borel σ-algebra of `C(ℝ≥0, ℝ)` is the pull-back of the product σ-algebra of `ℝ≥0 → ℝ` under the coercion
(Mathlib `ContinuousMap.borel_eq_iSup_comap_eval`). -/
theorem contMap_measurableSpace_eq_comap_pi :
    (inferInstance : MeasurableSpace C(ℝ≥0, ℝ)) =
      MeasurableSpace.comap (fun b : C(ℝ≥0, ℝ) => (b : ℝ≥0 → ℝ)) MeasurableSpace.pi := by
  have h1 : (inferInstance : MeasurableSpace C(ℝ≥0, ℝ)) = borel C(ℝ≥0, ℝ) := BorelSpace.measurable_eq
  rw [h1, ContinuousMap.borel_eq_iSup_comap_eval, MeasurableSpace.pi, MeasurableSpace.comap_iSup]
  refine iSup_congr fun s => ?_
  rw [MeasurableSpace.comap_comp, ← BorelSpace.measurable_eq]
  rfl

/-- The finite-time cylinder sets of `C(ℝ≥0, ℝ)`: preimages of the measurable cylinders of `ℝ≥0 → ℝ`. -/
def contCylinders : Set (Set C(ℝ≥0, ℝ)) :=
  {A | ∃ C ∈ measurableCylinders (fun _ : ℝ≥0 => ℝ), (fun b : C(ℝ≥0, ℝ) => (b : ℝ≥0 → ℝ)) ⁻¹' C = A}

theorem isPiSystem_contCylinders : IsPiSystem contCylinders :=
  isPiSystem_measurableCylinders.comap _

theorem generateFrom_contCylinders :
    (inferInstance : MeasurableSpace C(ℝ≥0, ℝ)) = MeasurableSpace.generateFrom contCylinders := by
  rw [contMap_measurableSpace_eq_comap_pi, ← generateFrom_measurableCylinders, MeasurableSpace.comap_generateFrom]
  rfl

/-- A cylinder set over the finite index set `I` is measurable and only depends on the path on `[0, I.sup id]`. -/
theorem contCylinders_mem {A : Set C(ℝ≥0, ℝ)} (hA : A ∈ contCylinders) :
    ∃ t : ℝ≥0, MeasurableSet A ∧ ∀ b b' : C(ℝ≥0, ℝ), (∀ s ≤ t, b s = b' s) → (b ∈ A ↔ b' ∈ A) := by
  obtain ⟨C, hC, rfl⟩ := hA
  obtain ⟨I, S, hS, rfl⟩ := (mem_measurableCylinders C).1 hC
  refine ⟨I.sup id, ?_, ?_⟩
  · have hc : Measurable (fun b : C(ℝ≥0, ℝ) => (b : ℝ≥0 → ℝ)) :=
      measurable_pi_iff.2 fun s => (continuous_eval_const s).measurable
    exact hc (hS.cylinder)
  · intro b b' hbb'
    have hr : I.restrict (b : ℝ≥0 → ℝ) = I.restrict (b' : ℝ≥0 → ℝ) := by
      funext i
      exact hbb' i (Finset.le_sup (f := id) i.2)
    simp only [mem_preimage, mem_cylinder, hr]

/-- Two `IsQL L` measures agree on every finite-time cylinder set (both equal the Doob-transform integral of its
indicator). -/
theorem IsQL.measure_contCylinder {L : ℝ} {Q Q' : Measure C(ℝ≥0, ℝ)} (h : IsQL L Q) (h' : IsQL L Q')
    {A : Set C(ℝ≥0, ℝ)} (hA : A ∈ contCylinders) : Q A = Q' A := by
  obtain ⟨t, hAm, hdep⟩ := contCylinders_mem hA
  have hΦm : Measurable (A.indicator (1 : C(ℝ≥0, ℝ) → ℝ≥0∞)) := measurable_one.indicator hAm
  have hΦd : ∀ b b' : C(ℝ≥0, ℝ), (∀ s ≤ t, b s = b' s) →
      A.indicator (1 : C(ℝ≥0, ℝ) → ℝ≥0∞) b = A.indicator 1 b' := by
    intro b b' hbb'
    by_cases hb : b ∈ A
    · rw [indicator_of_mem hb, indicator_of_mem ((hdep b b' hbb').1 hb)]; rfl
    · rw [indicator_of_notMem hb, indicator_of_notMem (fun hb' => hb ((hdep b b' hbb').2 hb'))]
  have e := h.2 t _ hΦm hΦd
  have e' := h'.2 t _ hΦm hΦd
  rw [lintegral_indicator_one hAm] at e e'
  rw [e, e']

/-- **P-QL headline.** The predicate `IsQL L` determines the measure (CHAOS §4.13, CD l. 1062–1079): the finite-time
cylinder sets form a π-system generating the Borel σ-algebra, and on each of them both measures equal the Doob-transform
integral of the indicator. -/
theorem IsQL.unique {L : ℝ} {Q Q' : Measure C(ℝ≥0, ℝ)} (h : IsQL L Q) (h' : IsQL L Q') : Q = Q' := by
  have := h.1
  have := h'.1
  refine ext_of_generate_finite contCylinders generateFrom_contCylinders isPiSystem_contCylinders
    (fun A hA => h.measure_contCylinder h' hA) ?_
  rw [measure_univ, measure_univ]

/-- `IsQL` is invariant under equality of measures. -/
theorem IsQL.congr {L : ℝ} {Q Q' : Measure C(ℝ≥0, ℝ)} (h : IsQL L Q) (hQ : Q = Q') : IsQL L Q' := hQ ▸ h

/-- Consumer form of uniqueness: once some `Q_L` exists, `IsQL L` holds exactly for that measure. -/
theorem IsQL.iff_eq {L : ℝ} {Q Q' : Measure C(ℝ≥0, ℝ)} (h : IsQL L Q) : IsQL L Q' ↔ Q' = Q :=
  ⟨fun h' => h'.unique h, fun hQ => h.congr hQ.symm⟩

open Classical in
/-- **Prefix consistency (1).** A functional of the path on `[0, t]` is also a functional of the path on `[0, t']` for
`t ≤ t'`, so the `IsQL` identity at `t` can be read at any later time `t'`. -/
theorem IsQL.lintegral_eq_of_le {L : ℝ} {Q : Measure C(ℝ≥0, ℝ)} (h : IsQL L Q) {t t' : ℝ≥0} (htt' : t ≤ t')
    {Φ : C(ℝ≥0, ℝ) → ℝ≥0∞} (hΦ : Measurable Φ)
    (hdep : ∀ b b' : C(ℝ≥0, ℝ), (∀ s ≤ t, b s = b' s) → Φ b = Φ b') :
    ∫⁻ b, Φ b ∂Q = ∫⁻ b, Φ b * ENNReal.ofReal ((L - b t') / L) *
      (if ∀ s ≤ t', b s < L then 1 else 0) ∂BouRabeeGwynne.realWienerLaw := by
  exact h.2 t' Φ hΦ fun b b' hbb' => hdep b b' fun s hs => hbb' s (hs.trans htt')

open Classical in
/-- **Prefix consistency (2).** If some `Q_L` exists, the Doob-transform right-hand sides at times `t ≤ t'` agree on
every measurable functional of the path on `[0, t]` (the optional-stopping identity for `L − b_{t ∧ τ_L}` under the
Wiener law, read off from `Q_L`). -/
theorem IsQL.rhs_eq_of_le {L : ℝ} {Q : Measure C(ℝ≥0, ℝ)} (h : IsQL L Q) {t t' : ℝ≥0} (htt' : t ≤ t')
    {Φ : C(ℝ≥0, ℝ) → ℝ≥0∞} (hΦ : Measurable Φ)
    (hdep : ∀ b b' : C(ℝ≥0, ℝ), (∀ s ≤ t, b s = b' s) → Φ b = Φ b') :
    ∫⁻ b, Φ b * ENNReal.ofReal ((L - b t) / L) *
        (if ∀ s ≤ t, b s < L then 1 else 0) ∂BouRabeeGwynne.realWienerLaw =
      ∫⁻ b, Φ b * ENNReal.ofReal ((L - b t') / L) *
        (if ∀ s ≤ t', b s < L then 1 else 0) ∂BouRabeeGwynne.realWienerLaw := by
  rw [← h.2 t Φ hΦ hdep]
  exact h.lintegral_eq_of_le htt' hΦ hdep

end CriticalCase.Prob
