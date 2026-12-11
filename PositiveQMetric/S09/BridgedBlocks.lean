import PositiveQMetric.S09.BridgedBernstein

/-!
# Fine block coordinates with independent copies (SV-09.1, the structural part of
`S09BlockPresentation`)

Blueprint step SV-09.1 ("the fine noise coordinates are mutually independent … In the final proof
the product space is enlarged with an independent second fine sample; `f^S` replaces coordinate `S`
only"), and the structural clauses of `S09BlockPresentation`.

For finitely many blocks `ι` with laws `ν i` on `E i`, the fine law is the product
`μF = Measure.pi ν`. The copy space is `Π_{s : ι ⊕ ι} E (σ s)` with the product law; the original
coordinates are `Z i = ω (inl i)`, the copies `Z' i = ω (inr i)`. Proved here:

* `copySpace_iIndep`: the `2|ι|` coordinate σ-algebras `esCopySigma Z Z'` are independent;
* `copySpace_law`: `Z' i` and `Z i` have the same law `ν i`;
* `copySpace_fst_measurePreserving`: `ω ↦ (Z i ω)_i` maps the copy law onto `μF`;
* `blockPresentation_of_product`: for the fine law `μF = Measure.pi ν` and the literal coarse
  average `g = coarseAverage stdP Ys`, `S09BlockPresentation` follows from its **analytic** clauses
  alone (stated on the concrete copy space), the structural ones being proved.
-/

noncomputable section

open MeasureTheory ProbabilityTheory
open GaussianLQG GaussianLQG.GaussLp

namespace PositiveQMetric

variable {ι : Type} [Fintype ι] {E : ι → Type} [∀ i, MeasurableSpace (E i)]

/-- The block index of a slot of the copy space. -/
abbrev copySlot (s : ι ⊕ ι) : ι := Sum.elim id id s

/-- The copy space: one original and one copy of every block coordinate. -/
abbrev CopySpace (E : ι → Type) : Type := ∀ s : ι ⊕ ι, E (copySlot s)

/-- The product law of the copy space. -/
abbrev copyLaw (ν : ∀ i, Measure (E i)) : Measure (CopySpace E) :=
  Measure.pi fun s => ν (copySlot s)

/-- Original block coordinates. -/
abbrev copyZ (i : ι) (ω : CopySpace E) : E i := ω (Sum.inl i)

/-- Independent copies of the block coordinates. -/
abbrev copyZ' (i : ι) (ω : CopySpace E) : E i := ω (Sum.inr i)

/-- The original block sample. -/
abbrev copyFst (ω : CopySpace E) : ∀ i, E i := fun i => copyZ i ω

omit [Fintype ι] in
theorem measurable_copyZ (i : ι) : Measurable (copyZ (E := E) i) := measurable_pi_apply _

omit [Fintype ι] in
theorem measurable_copyZ' (i : ι) : Measurable (copyZ' (E := E) i) := measurable_pi_apply _

omit [Fintype ι] in
theorem measurable_copyFst : Measurable (copyFst (E := E)) :=
  measurable_pi_iff.mpr fun i => measurable_copyZ i

/-- **The `2|ι|` coordinates of the copy space are independent.** -/
theorem copySpace_iIndep [DecidableEq ι] (ν : ∀ i, Measure (E i))
    [∀ i, IsProbabilityMeasure (ν i)] :
    iIndep (LQGMetric.esCopySigma (copyZ (E := E)) (copyZ' (E := E))) (copyLaw ν) := by
  have h := iIndepFun_pi (μ := fun s : ι ⊕ ι => ν (copySlot s))
    (X := fun s (x : E (copySlot s)) => x) (fun s => measurable_id.aemeasurable)
  have heq : LQGMetric.esCopySigma (copyZ (E := E)) (copyZ' (E := E)) =
      fun s : ι ⊕ ι => MeasurableSpace.comap (fun ω : CopySpace E => ω s) inferInstance := by
    funext s
    cases s <;> rfl
  rw [heq]
  exact h

/-- Every copy has the law of its original. -/
theorem copySpace_law (ν : ∀ i, Measure (E i)) [∀ i, IsProbabilityMeasure (ν i)] (i : ι) :
    (copyLaw ν).map (copyZ' i) = (copyLaw ν).map (copyZ i) := by
  have h1 : (copyLaw ν).map (copyZ' i) = ν i :=
    (measurePreserving_eval (fun s : ι ⊕ ι => ν (copySlot s)) (Sum.inr i)).map_eq
  have h2 : (copyLaw ν).map (copyZ i) = ν i :=
    (measurePreserving_eval (fun s : ι ⊕ ι => ν (copySlot s)) (Sum.inl i)).map_eq
  rw [h1, h2]

/-- The original sample has the product law. -/
theorem copySpace_fst_measurePreserving (ν : ∀ i, Measure (E i))
    [∀ i, IsProbabilityMeasure (ν i)] :
    MeasurePreserving (copyFst (E := E)) (copyLaw ν) (Measure.pi ν) := by
  have h := measurePreserving_sumPiEquivProdPi (fun s : ι ⊕ ι => ν (copySlot s))
  have h2 := (measurePreserving_fst (μ := Measure.pi fun i : ι => ν (copySlot (Sum.inl i)))
    (ν := Measure.pi fun i : ι => ν (copySlot (Sum.inr i)))).comp h
  exact h2

/-- **The analytic clauses of `S09BlockPresentation`** for the product fine law
`μF = Measure.pi ν` and the block functional `Ys : Coord × (Π E) → ℝ`, stated on the concrete copy
space (original coordinates `copyZ`, copies `copyZ'`). -/
def S09BlockAnalytic [DecidableEq ι] [Nonempty ι] (ν : ∀ i, Measure (E i))
    (Ys : Coord × (∀ i, E i) → ℝ) (R s lam : ℝ) (m K L : ℕ)
    (Cn C H₀ aT ξ k N gc Eexp Θ carm Dδ Bx Cent Aco : ℝ) (q : ℕ) : Prop :=
  ∃ (G : Coord → ℝ) (X : ι → Coord → ℝ) (Fx : ι → CopySpace E → ℝ)
    (Pc : Fin 2 → ι → Coord × CopySpace E → ℝ) (M : Coord × CopySpace E → ℝ),
    Measurable Ys ∧
    MemLp (fun p : Coord × CopySpace E => Ys (p.1, fun i => copyZ i p.2)) 2
      (stdP.prod (copyLaw ν)) ∧
    (∀ x, Integrable (fun h => Ys (h, x)) stdP) ∧
    Measurable G ∧ (∀ S, HasLaw (X S) (gaussianReal 0 ((K : ℝ) * Real.log 2).toNNReal) stdP) ∧
    Integrable (fun h => Real.exp (C * G h)) stdP ∧
    (∫ h, Real.exp (C * G h) ∂stdP) ≤ H₀ * Real.exp (H₀ * Real.sqrt K) ∧
    Integrable (fun h => Real.exp (2 * C * G h)) stdP ∧
    (∫ h, Real.exp (2 * C * G h) ∂stdP) ≤ H₀ * Real.exp (H₀ * Real.sqrt K) ∧
    (∀ S, Measurable (Fx S)) ∧ (∀ ω S, 0 ≤ Fx S ω) ∧
    (∀ S, Integrable (fun ω => Fx S ω ^ (2 * q)) (copyLaw ν)) ∧
    (Fintype.card ι : ℝ) ≤ N * Real.exp (gc * K) ∧
    (∀ S, (∫ ω, Fx S ω ^ (2 * q) ∂(copyLaw ν)) ≤ Real.exp (Eexp * L)) ∧
    Integrable (fun p => M p ^ 2) (stdP.prod (copyLaw ν)) ∧
    (∫ p, M p ^ 2 ∂(stdP.prod (copyLaw ν))) ≤ (Aco * ((K : ℝ) + s + L + 1)) ^ 2 ∧
    (∀ p i S, 1 ≤ Pc i S p) ∧ (∀ p i S, Pc i S p ≤ M p) ∧
    ∀ ε : ℝ, 0 < ε → ε ≤ 2 * Cn →
      ∃ (u θ : ι → Coord × CopySpace E → ℝ) (xf d : Fin 2 → ι → Coord × CopySpace E → ℝ),
        (∀ S, Measurable (u S)) ∧ (∀ S p, 0 ≤ u S p) ∧
        (∀ S h ω, u S (h, ω) ≤ (k * R * Fx S ω) *
          (Real.exp (C * G h) * min 1 ((2 : ℝ) ^ (-aT * (K : ℝ)) * Real.exp (ξ * X S h)))) ∧
        (∀ h ω, ∑ S, u S (h, ω) ≤
          k * R * (Finset.univ.sup' Finset.univ_nonempty fun T => Fx T ω) *
            Real.exp (C * G h)) ∧
        (∀ S, Measurable (θ S)) ∧ (∀ p S, 0 ≤ θ S p) ∧ (∀ p, ∑ S, θ S p ≤ Θ) ∧
        (∀ i S, Measurable (d i S)) ∧
        (∀ S ω, Integrable (fun h => d 0 S (h, ω) + d 1 S (h, ω)) stdP) ∧
        (∀ p i S, 0 ≤ xf i S p) ∧ (∀ p i S, xf i S p ≤ Dδ * (2 : ℝ) ^ ((m : ℝ) - K)) ∧
        (∀ p i, ∑ S, xf i S p ≤ Bx) ∧ (∀ p i S, 0 ≤ d i S p) ∧
        (∀ p i S, xf i S p = 0 → d i S p = 0) ∧
        (∀ p i S, 0 < xf i S p → d i S p ≤ Cent * xf i S p *
          (Pc i S p + Real.log (Dδ * (2 : ℝ) ^ ((m : ℝ) - K) / xf i S p))) ∧
        (∀ S h ω, max (Ys (h, Function.update (fun j => copyZ j ω) S (copyZ' S ω)) -
          Ys (h, fun j => copyZ j ω)) 0 ≤
            u S (h, ω) + (R * (2 : ℝ) ^ (-carm * L)) * Real.exp (C * G h) * θ S (h, ω) +
              lam * (d 0 S (h, ω) + d 1 S (h, ω)) + Real.log (1 + ε / (2 * Cn)))

/-- **`S09BlockPresentation` for a product fine law from its analytic clauses.** The structural
clauses (independent block coordinates and copies, equal laws, the measure-preserving projection,
the factorization of the literal coarse average, the mean) are proved. -/
theorem blockPresentation_of_product [DecidableEq ι] [Nonempty ι] (ν : ∀ i, Measure (E i))
    [∀ i, IsProbabilityMeasure (ν i)] {Ys : Coord × (∀ i, E i) → ℝ} {R s lam : ℝ} {m K L : ℕ}
    {Cn C H₀ aT ξ k N gc Eexp Θ carm Dδ Bx Cent Aco : ℝ} {q : ℕ}
    (h : S09BlockAnalytic ν Ys R s lam m K L Cn C H₀ aT ξ k N gc Eexp Θ carm Dδ Bx Cent Aco q) :
    S09BlockPresentation (Measure.pi ν) (coarseAverage stdP Ys)
      (∫ p, Ys (p.1, fun i => copyZ i p.2) ∂(stdP.prod (copyLaw ν))) R s lam m K L Cn C H₀ aT ξ
      k N gc Eexp Θ carm Dδ Bx Cent Aco q := by
  obtain ⟨G, X, Fx, Pc, M, hYm, hY, hsec, hG, hX, hG1, hosc1, hG2, hosc2, hFm, hF0, hFq, hcard,
    hmoment, hM2, hMmom, hP1, hPM, hstruct⟩ := h
  refine ⟨measurable_coarseAverage stdP hYm, CopySpace E, inferInstance, copyLaw ν, inferInstance,
    ι, inferInstance, inferInstance, inferInstance, E, inferInstance, copyZ, copyZ', copyFst, Ys,
    G, X, Fx, Pc, M, measurable_copyZ, measurable_copyZ', copySpace_iIndep ν, copySpace_law ν,
    copySpace_fst_measurePreserving ν, fun ω => rfl, rfl, hYm, hY, hsec, hG, hX, hG1, hosc1, hG2,
    hosc2, hFm, hF0, hFq, hcard, hmoment, hM2, hMmom, hP1, hPM, hstruct⟩

end PositiveQMetric
#print axioms PositiveQMetric.copySpace_iIndep
#print axioms PositiveQMetric.copySpace_law
#print axioms PositiveQMetric.copySpace_fst_measurePreserving
#print axioms PositiveQMetric.blockPresentation_of_product
