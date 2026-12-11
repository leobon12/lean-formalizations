import PositiveQMetric.S21.LabelShell
import PositiveQMetric.Appendix.A34
import HigherDimLQGMetric.Field.StandardBorel
import Mathlib.MeasureTheory.Constructions.Polish.Basic

/-!
# S19-U3: §19's input U3 (local reconstruction) for every Borel rule

Target: `S19.U3LocalReconstructionInput` (`S19/B_Inputs.lean:240`) for the canonical rule, exactly as
the first conjunct of `T4ShellInputsAt` (`S21/LabelShell.lean`) asks for it:

  `∃ (L : Type) (_ : TopologicalSpace L) (_ : PolishSpace L) (_ : MeasurableSpace L)
     (_ : BorelSpace L) (loc : Distribution p.d → L) (Rl : L → ExtMetric (Space p.d)),
     S19.U3LocalReconstructionInput loc Rl (fun g => (Ecan g).toExtMetric)`.

The conjunct does not mention the centre, the scale or the shell family, so one proof serves every
configuration (in particular centre `0`, scale `1`, radii in `(r₀, 15/4)`).

**Route.** The coordinate is the field itself, `loc = id`, with a finer Polish topology:
1. the field space `Distribution p.d = 𝒟'(ℝ^d)` with its cylinder σ-algebra is standard Borel
   (`HigherDimLQGMetric.standardBorelSpace_distOn`), so it carries a Polish topology `t` whose Borel
   sets are the cylinder sets;
2. the rule is Borel into the epigraph space of Lemma A.4 (`BorelRule`, part of `Canonical` and of
   `Strong`), which is second countable, so Mathlib's `Measurable.exists_continuous` refines `t` to a
   Polish topology `t' ≤ t` in which `g ↦ epi (Ecan g)` is continuous;
3. `t'` has the same Borel sets as `t` (`MeasureTheory.borel_eq_borel_of_le`), so `loc = id` is
   measurable and the σ-algebra is Borel for `t'`;
4. joint lower semicontinuity is the joint lower semicontinuity of evaluation in the epigraph
   topology (Lemma A.4, `Appendix.EpigraphFun.lowerSemicontinuous_eval`) composed with the continuous
   map `(g, x, y) ↦ (epi (Ecan g), (x, y))`;
5. `Rl = fun g => (Ecan g).toExtMetric`, so `E ω = Rl (loc ω)` holds at every outcome, by `rfl`.

Neither `0 < Q p`, nor locality, nor any law of the field is used: only the Borel measurability of the
rule. Standard axioms only.
-/

set_option autoImplicit false

noncomputable section

open Set MeasureTheory TopologicalSpace
open scoped ENNReal

namespace PositiveQMetric

open Assembly

section General

/-- **A finer Polish topology making a Borel map continuous, on a standard Borel space**, with the
same Borel sets as the given σ-algebra. (Mathlib's `Measurable.exists_continuous` and
`borel_eq_borel_of_le`, after choosing a compatible Polish topology.) -/
theorem s19u3_exists_polish_continuous {Ω : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω]
    {β : Type*} [tβ : TopologicalSpace β] [SecondCountableTopology β] [MeasurableSpace β]
    [OpensMeasurableSpace β] {f : Ω → β} (hf : Measurable f) :
    ∃ t' : TopologicalSpace Ω, @PolishSpace Ω t' ∧ @BorelSpace Ω t' _ ∧
      @Continuous Ω β t' tβ f := by
  obtain ⟨t, hB, hP⟩ := StandardBorelSpace.polish (α := Ω)
  obtain ⟨t', ht't, hcont, hP'⟩ := @Measurable.exists_continuous Ω β t hP _ hB tβ _ _ f _ hf
  refine ⟨t', hP', ⟨?_⟩, hcont⟩
  rw [hB.measurable_eq]
  exact (borel_eq_borel_of_le hP' hP ht't).symm

/-- A separating LSC metric read as a point of the epigraph space of Lemma A.4 (the same map as
`Assembly.epi`, for a general carrier). -/
def s19u3Epi {X : Type} [TopologicalSpace X] (D : LSCMetric X) : Appendix.EpigraphFun (X × X) :=
  ⟨D.1, D.2.2⟩

/-- **U3 for any Borel family of separating LSC metrics on a standard Borel space.** If
`ω ↦ E ω` is Borel into the epigraph space of Lemma A.4 (`X × X` locally compact and second
countable), then `E` is a jointly lower semicontinuous function of a measurable coordinate with values
in a Polish space: the coordinate is `ω` itself, in a finer Polish topology with the same Borel
sets. -/
theorem s19u3_of_measurable_epi {Ω : Type} [MeasurableSpace Ω] [StandardBorelSpace Ω]
    {X : Type} [TopologicalSpace X] [LocallyCompactSpace X] [SecondCountableTopology X]
    (E : Ω → LSCMetric X)
    (hE : @Measurable Ω (Appendix.EpigraphFun (X × X)) _ (borel _) (fun ω => s19u3Epi (E ω))) :
    ∃ (L : Type) (_ : TopologicalSpace L) (_ : PolishSpace L) (_ : MeasurableSpace L)
      (_ : BorelSpace L) (loc : Ω → L) (Rl : L → ExtMetric X),
      S19.U3LocalReconstructionInput loc Rl (fun ω => (E ω).toExtMetric) := by
  let _ : MeasurableSpace (Appendix.EpigraphFun (X × X)) := borel _
  have : BorelSpace (Appendix.EpigraphFun (X × X)) := ⟨rfl⟩
  obtain ⟨t', hP', hB', hcont⟩ := s19u3_exists_polish_continuous hE
  refine ⟨Ω, t', hP', ‹MeasurableSpace Ω›, hB', id, fun ω => (E ω).toExtMetric,
    measurable_id, ?_, fun ω => rfl⟩
  let _ : TopologicalSpace Ω := t'
  have hev := Appendix.EpigraphFun.lowerSemicontinuous_eval (X := X × X)
  have hmap : Continuous (fun q : Ω × (X × X) => (s19u3Epi (E q.1), q.2)) :=
    (hcont.comp continuous_fst).prodMk continuous_snd
  exact hev.comp hmap

end General

/-- **S19-U3, Borel form.** For every Borel rule (`BorelRule`, the first clause of `Canonical` and of
`PreStrong`), §19's input U3 holds exactly as the first conjunct of `T4ShellInputsAt` asks for it. -/
theorem s19_u3_of_borelRule {p : Parameters} {Ecan : Rule p} (hB : BorelRule Ecan) :
    ∃ (L : Type) (_ : TopologicalSpace L) (_ : PolishSpace L) (_ : MeasurableSpace L)
      (_ : BorelSpace L) (loc : Distribution p.d → L) (Rl : L → ExtMetric (Space p.d)),
      S19.U3LocalReconstructionInput loc Rl (fun g => (Ecan g).toExtMetric) :=
  s19u3_of_measurable_epi (fun g => Ecan g) hB

/-- **S19-U3 (target).** For the canonical rule `Ecan`, strong at `Q(ξ)` (so `0 < Q p`), §19's input
U3 (`S19.U3LocalReconstructionInput`) holds, in exactly the form of the first conjunct of
`T4ShellInputsAt p Ecan r n₀ hr0 hmono hgap hn₀ z hρ` (for every family, centre and scale, in
particular centre `0`, scale `1`). Only the Borel clause of `Strong` is used. -/
theorem s19_u3_holds {p : Parameters} {Ecan : Rule p} (hE : Strong p Ecan) :
    ∃ (L : Type) (_ : TopologicalSpace L) (_ : PolishSpace L) (_ : MeasurableSpace L)
      (_ : BorelSpace L) (loc : Distribution p.d → L) (Rl : L → ExtMetric (Space p.d)),
      S19.U3LocalReconstructionInput loc Rl (fun g => (Ecan g).toExtMetric) :=
  s19_u3_of_borelRule hE.2.1.borel

/-- **S19-U3 for a canonical rule** (`Canonical` contains `BorelRule`). -/
theorem s19_u3_holds_of_canonical {p : Parameters} {Ecan : Rule p} (hC : Canonical p Ecan) :
    ∃ (L : Type) (_ : TopologicalSpace L) (_ : PolishSpace L) (_ : MeasurableSpace L)
      (_ : BorelSpace L) (loc : Distribution p.d → L) (Rl : L → ExtMetric (Space p.d)),
      S19.U3LocalReconstructionInput loc Rl (fun g => (Ecan g).toExtMetric) :=
  s19_u3_of_borelRule hC.1

/-- **The consumer's form.** For a strong `Ecan`, `T4ShellInputsAt` (every configuration, in
particular centre `0`, scale `1`) is equivalent to its two remaining inputs, (13.1) on the patch
templates (SV-13.2) and the deterministic-point moment (SV-13.3): U3 is discharged. -/
theorem s19_u3_t4ShellInputsAt_iff {p : Parameters} {Ecan : Rule p} (hE : Strong p Ecan)
    (r : ℕ → ℝ) {a : ℝ} (n₀ : ℕ)
    (hr0 : 0 < r 0) (hmono : Monotone r) (hgap : ∀ j, a * (1 / 2 : ℝ) ^ j ≤ r (j + 1) - r j)
    (hn₀ : 16 * (1 / 2 : ℝ) ^ n₀ ≤ a) (z : Space p.d) {ρ : ℝ} (hρ : 0 < ρ) :
    T4ShellInputsAt p Ecan r n₀ hr0 hmono hgap hn₀ z hρ ↔
  ∃ Y : ℕ × (Fin p.d → ℤ) → ℝ → Distribution p.d → ℝ≥0∞,
    S19.SV13_2CoreConnectionInput (HigherDimLQGMetric.normLGFLaw p.d)
      (fun g => (Ecan g).toExtMetric)
      (s19FamV (d := p.d) (s19FamilyMesh r n₀ hr0 hmono hgap hn₀))
      (fun j v => s19Aff z hρ.ne' '' s19FamBuf (s19FamilyMesh r n₀ hr0 hmono hgap hn₀) j v)
      (fun j v => S19.codeArm (s19PatchCodes z hρ (s19FamilyMesh r n₀ hr0 hmono hgap hn₀) j v))
      (fun j v g => S19.fieldUnit p.ξ.1 (Q p) g
        (ρ * s19FamDelta (d := p.d) r n₀ hr0 hmono hgap hn₀ j (Sum.inl v))
        (s19Centers z hρ.ne' (s19FamilyMesh r n₀ hr0 hmono hgap hn₀) j (Sum.inl v))) Y ∧
    S19.SV13_3PointMomentInput (HigherDimLQGMetric.normLGFLaw p.d)
      (fun g => (Ecan g).toExtMetric)
      (s19FamV (d := p.d) (s19FamilyMesh r n₀ hr0 hmono hgap hn₀))
      (s19FamEd (d := p.d) (s19FamilyMesh r n₀ hr0 hmono hgap hn₀))
      (fun j v => s19Aff z hρ.ne' '' s19FamBuf (s19FamilyMesh r n₀ hr0 hmono hgap hn₀) j v)
      (fun j v => s19Aff z hρ.ne' (s19FamU (s19FamilyMesh r n₀ hr0 hmono hgap hn₀) j v))
      (fun j v => s19Aff z hρ.ne' (s19FamU' (s19FamilyMesh r n₀ hr0 hmono hgap hn₀) j v))
      (fun j e => s19Aff z hρ.ne' '' s19FamBox (s19FamilyMesh r n₀ hr0 hmono hgap hn₀) j e)
      (fun j v g => S19.fieldUnit p.ξ.1 (Q p) g
        (ρ * s19FamDelta (d := p.d) r n₀ hr0 hmono hgap hn₀ j (Sum.inl v))
        (s19Centers z hρ.ne' (s19FamilyMesh r n₀ hr0 hmono hgap hn₀) j (Sum.inl v)))
      (fun j e g => S19.fieldUnit p.ξ.1 (Q p) g
        (ρ * s19FamDelta (d := p.d) r n₀ hr0 hmono hgap hn₀ j (Sum.inr e))
        (s19Centers z hρ.ne' (s19FamilyMesh r n₀ hr0 hmono hgap hn₀) j (Sum.inr e))) := by
  unfold T4ShellInputsAt
  exact and_iff_right (s19_u3_holds hE)

end PositiveQMetric

#print axioms PositiveQMetric.s19u3_exists_polish_continuous
#print axioms PositiveQMetric.s19u3_of_measurable_epi
#print axioms PositiveQMetric.s19_u3_of_borelRule
#print axioms PositiveQMetric.s19_u3_holds
#print axioms PositiveQMetric.s19_u3_holds_of_canonical
#print axioms PositiveQMetric.s19_u3_t4ShellInputsAt_iff
