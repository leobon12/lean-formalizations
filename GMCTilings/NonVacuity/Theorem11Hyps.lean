import GMCTilings.NonVacuity.Witness

/-!
# Non-vacuity, part 2: the hypothesis set of `Theorem11Statement` is satisfiable (worker GST-NV)

`Theorem11Hyps d γ Ω P h pts` bundles the binders of `Theorem11Statement` (`Prototype/Statement.lean`, ruling G20) after the
quantified objects: `InRange d γ`, `IsProbabilityMeasure P`, the cone, and the Cox family. `Theorem11Concl` copies the conclusion
verbatim, and `theorem11Statement_iff` checks, by `Iff.rfl` up to the instance argument, that the bundle is exactly the hypothesis set of
the statement: no binder is missing and none is added.

`theorem11_hypotheses_satisfiable` gives one witness at `d = 3` (with `γ = 1/12`), and
`theorem11_hypotheses_satisfiable_of_inRange` one for every admissible `(d, γ)`, so for every `d ≥ 3`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal

namespace GMCTilings.NV

open BouRabeeGwynne ParameterizedWalk HigherDimLQGMetric

/-- The hypotheses of `Theorem11Statement` on the quantified objects `(d, γ, Ω, P, h, pts)`. -/
structure Theorem11Hyps (d : ℕ) (γ : ℝ) (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) (h : Ω → DistRd d)
    (pts : ℝ → Ω → Config (Euc d)) : Prop where
  inRange : InRange d γ
  prob : IsProbabilityMeasure P
  cone : IsAlphaQuantumCone d (alpha d γ) (kappa d γ) h P
  cox : ∀ ε, 0 < ε → IsCoxGiven h (pts ε) (poissonIntensity γ ε) P

/-- The conclusion of `Theorem11Statement`, copied verbatim. It does not use the instance `IsProbabilityMeasure P`. -/
def Theorem11Concl (d : ℕ) (γ : ℝ) (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) (h : Ω → DistRd d)
    (pts : ℝ → Ω → Config (Euc d)) : Prop :=
  let Z := normalizer d γ (P.map h)
  let K : Ω → Measure (PathSpace d) := fun ω => lbmLaw (gmc (alpha d γ) (h ω))
  (0 < Z ∧ Z < ⊤) ∧
  TendstoZeroInProb P (fun ε ω =>
    PathSpace.prokhorovDist (interpWalkLaw (nuclei (pts ε ω)) (stepTime d γ Z ε)) (K ω)) ∧
  TendstoZeroInProb P (fun ε ω =>
    PathSpace.prokhorovDist (annealedWalkLaw (poissonIntensity γ ε (h ω)) (stepTime d γ Z ε)) (K ω)) ∧
  TendstoZeroInProb P (fun ε ω =>
    levyProkhorovEDist (stepWalkLaw (nuclei (pts ε ω)) (stepTime d γ Z ε)) ((K ω).map toCadlag)) ∧
  TendstoZeroInProb P (fun ε ω =>
    levyProkhorovEDist (annealedStepLaw (poissonIntensity γ ε (h ω)) (stepTime d γ Z ε)) ((K ω).map toCadlag))

/-- **Faithfulness of the bundle.** `Theorem11Statement` says exactly: the hypotheses `Theorem11Hyps` imply the conclusion. -/
theorem theorem11Statement_iff : Theorem11Statement ↔
    ∀ (d : ℕ) (γ : ℝ) (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) (h : Ω → DistRd d) (pts : ℝ → Ω → Config (Euc d)),
      Theorem11Hyps d γ Ω P h pts → Theorem11Concl d γ Ω P h pts := by
  constructor
  · intro T d γ Ω _ P h pts H
    have := H.prob
    exact T d γ H.inRange Ω P h H.cone pts H.cox
  · intro T d γ hγ Ω _ P _ h hcone pts hcox
    exact T d γ Ω P h pts ⟨hγ, inferInstance, hcone, hcox⟩

/-- Every admissible `(d, γ)` carries a witness of the full hypothesis set. -/
theorem theorem11_hypotheses_satisfiable_of_inRange {d : ℕ} {γ : ℝ} (hγ : InRange d γ) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (h : Ω → DistRd d) (pts : ℝ → Ω → Config (Euc d)),
      Theorem11Hyps d γ Ω P h pts := by
  obtain ⟨Ω, _, P, hP, h, pts, hcone, hcox⟩ := exists_cone_cox hγ
  exact ⟨Ω, _, P, h, pts, ⟨hγ, hP, hcone, hcox⟩⟩

/-- **Non-vacuity of Theorem 1.1 at `d = 3`**: with `γ = 1/12`, a probability space carrying an `α`-quantum cone and a family of
Cox processes of intensity `ε⁻¹ M_h` for every `ε > 0`. -/
theorem theorem11_hypotheses_satisfiable :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (h : Ω → DistRd 3) (pts : ℝ → Ω → Config (Euc 3)),
      Theorem11Hyps 3 (1 / 12) Ω P h pts :=
  theorem11_hypotheses_satisfiable_of_inRange inRange_three

/-- Non-vacuity in every dimension `d ≥ 3`, with `γ = 1/(4d)`. -/
theorem theorem11_hypotheses_satisfiable_of_le {d : ℕ} (hd : 3 ≤ d) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (h : Ω → DistRd d) (pts : ℝ → Ω → Config (Euc d)),
      Theorem11Hyps d (1 / (4 * d)) Ω P h pts :=
  theorem11_hypotheses_satisfiable_of_inRange (inRange_inv_four_mul hd)

end GMCTilings.NV
