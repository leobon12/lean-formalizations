/-
Copyright (c) 2026 InteractingSLE contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import InteractingSLE.WangWu.Locality
import InteractingSLE.Spec.Sec7.Lemma71GLoc
import InteractingSLE.Spec.Sec7.TwoForceMainDetermine

/-!
# Aux. lemma 125: the kernel `Q_Θ`, the determination `X_C = F(Θ, H_C)` and the pair product law

Packet PROVE-STRIPSYS11. Specification §7.4, Aux. lemma 125 (`source/spec/p385-432.md#aux-125`, statement p. 395,
proof pp. 396–398).

> Then, conditionally on `ℰ`, their full joint law is one kernel `Q_Θ` depending only on `Θ`. […] Moreover `X_C` is
> measurable from `(Θ, H_C)`.

> *Full field–curve law.* […] The entire conditional law of `H_C` given its relative history through `n` is therefore
> the canonical Brownian-integral mean plus the raw-range Green kernel. It depends only on `Θ` and that relative
> history. […] Hence the full joint law of `(H_C, X_C|_{[0,n]})` given `ℰ` depends only on `Θ`. These consistent
> finite-prefix laws retain the entire field. The countable sequence of prefixes determines the complete curve and
> yields the claimed full kernel `Q_Θ`.

> *Recovering the local curve from its local field.* […] thus makes `X_C` measurable from `(ℰ, H_C)`. But its joint
> conditional law with `H_C` given `ℰ` is `Q_Θ`. […] `F(X_C) = E[F(X_C) | ℰ, H_C] = ∫ F(x) Q_Θ(dx | H_C)
> = E[F(X_C) | Θ, H_C]`.  (ER3)

> Finally condition on the complete initial marked `A`. Its zero-boundary component fields are independent. In each
> selected pocket the normalized curve is now a function only of that component field and its `A`-measurable initial
> datum. The component field–path pairs are consequently independent, including their independence from all other
> component fields. […] If the normalized datum is fixed, the common pair law is independent of `A` as well. […] when
> the charts and initial data use only the unmarked path labels, every factor in the conditional product kernel is
> already a function of those labels. Taking conditional expectation forgets the initial germ and proves the stated
> unmarked version.

"The joint conditional law of a variable `Y` given `ℰ` is one kernel depending only on `Θ`" (`Θ` an `ℰ`-measurable
datum) is the conditional independence `Y ⟂ ℰ | Θ` (`LQGMetric.CondIndepEv (σ Θ) (σ Y) ℰ`): equivalently
`P[Y ∈ S | ℰ] = P[Y ∈ S | Θ]` for every Borel `S` (`condExp_eq_of_condIndepEv`, `condIndepEv_of_condExp_eq`); the
kernel is then `Q_Θ = condDistrib Y Θ P`.

## Main results

* `condIndepEv_sup_left_iff`, `CondIndepEv.contraction`, `condIndepEv_of_layers` (**the kernel `Q_Θ`**): if the
  relative histories through `n` have a conditional law given `ℰ` depending only on `Θ` (the canonical integrated
  driving law), and the field has a conditional law given the `ℰ`-enlarged relative history through `n` depending only
  on `Θ` and that history (Aux. lemma 50), then the joint law of `(field, complete curve)` given `ℰ` depends only on
  `Θ`;
* `isAEDeterminedBy_of_condIndepEv` (**(ER3)**): if `X_C` is a Borel function of `(E, H_C)` with `E` an
  `ℰ`-measurable record, and the joint law of `(X_C, H_C)` given `ℰ` depends only on `Θ`, then `X_C = F(Θ, H_C)`;
  `isAEDeterminedBy_of_indep` for fixed `Θ` (`X_C = F(H_C)`);
* `aeDeterminedSigma_sup`, `aeDeterminedSigma_iSup`, `CondIndepEv.of_aeDeterminedSigma_left/right`,
  `condIndepEv_pair_of_field`, `condIndepEv_pairs_of_fields` (**the product law for field–path pairs**): if the
  component fields are conditionally independent given `𝒜` and each curve is a Borel function of its field and an
  `𝒜`-measurable datum, then each field–path pair is conditionally independent of all other pairs and of the
  residual fields;
* `condIndepEv_of_le_of_condIndepEv` (**the unmarked version**) and `indep_of_condIndepEv_comap_const` (**fixed
  datum**: the pair is independent of `ℰ`).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal

namespace InteractingSLE
namespace Sec7
namespace Aux125Kernel

open LQGMetric (CondIndepEv AEDeterminedSigma)

/-! ### Algebra of the conditional-independence form of "a law depending only on `Θ`" -/

section Algebra

variable {Ω : Type*} {G A B X Y 𝓔 𝓗 : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
  [IsProbabilityMeasure P]

/-- Conditional independence given `G` is unchanged when `G` is added to one side. -/
theorem condIndepEv_sup_left_iff (hG : G ≤ mΩ) (hA : A ≤ mΩ) (hB : B ≤ mΩ) :
    CondIndepEv G (A ⊔ G) B P ↔ CondIndepEv G A B P := by
  refine ⟨fun h => h.mono le_sup_left le_rfl, fun h => ?_⟩
  refine (LQGMetric.condIndepEv_of_condExp_sup_eq hG hB (sup_le hA hG) fun b hb => ?_).symm
  rw [sup_assoc, sup_idem]
  exact LQGMetric.condExp_sup_eq_of_condIndepEv hG hA hB h hb

/-- **The Markov form for a conditioning σ-algebra below `ℰ`.** If `G ≤ ℰ` and `A ⟂ ℰ | G`, then
`P[a | ℰ] = P[a | G]` for every `a ∈ A`: the conditional law of `A` given `ℰ` depends only on `G`. -/
theorem condExp_eq_of_condIndepEv (hG : G ≤ mΩ) (hA : A ≤ mΩ) (h𝓔 : 𝓔 ≤ mΩ) (hG𝓔 : G ≤ 𝓔)
    (h : CondIndepEv G A 𝓔 P) {a : Set Ω} (ha : MeasurableSet[A] a) : P⟦a | 𝓔⟧ =ᵐ[P] P⟦a | G⟧ := by
  have e := LQGMetric.condExp_sup_eq_of_condIndepEv hG h𝓔 hA h.symm ha
  rwa [sup_of_le_left hG𝓔] at e

/-- Conversely, `P[a | ℰ] = P[a | G]` for every `a ∈ A` (with `G ≤ ℰ`) gives `A ⟂ ℰ | G`. -/
theorem condIndepEv_of_condExp_eq (hG : G ≤ mΩ) (hA : A ≤ mΩ) (h𝓔 : 𝓔 ≤ mΩ) (hG𝓔 : G ≤ 𝓔)
    (h : ∀ a, MeasurableSet[A] a → P⟦a | 𝓔⟧ =ᵐ[P] P⟦a | G⟧) : CondIndepEv G A 𝓔 P := by
  refine LQGMetric.condIndepEv_of_condExp_sup_eq hG hA h𝓔 fun a ha => ?_
  rw [sup_of_le_left hG𝓔]
  exact h a ha

/-- **Contraction.** If `X ⟂ B | G` and `Y ⟂ B | X ∨ G`, then `X ∨ Y ⟂ B | G`. (The law of `X` given `B ∨ G` depends
only on `G`; the law of `Y` given `X ∨ B ∨ G` depends only on `X ∨ G`; hence the joint law of `(X, Y)` given `B ∨ G`
depends only on `G`.) -/
theorem CondIndepEv.contraction (hG : G ≤ mΩ) (hX : X ≤ mΩ) (hY : Y ≤ mΩ) (hB : B ≤ mΩ)
    (h₁ : CondIndepEv G X B P) (h₂ : CondIndepEv (X ⊔ G) Y B P) : CondIndepEv G (X ⊔ Y) B P := by
  refine (LQGMetric.condIndepEv_of_condExp_sup_eq hG hB (sup_le hX hY) fun b hb => ?_).symm
  have e₂ := LQGMetric.condExp_sup_eq_of_condIndepEv (sup_le hX hG) hY hB h₂ hb
  have e₁ := LQGMetric.condExp_sup_eq_of_condIndepEv hG hX hB h₁ hb
  have hs : X ⊔ Y ⊔ G = Y ⊔ (X ⊔ G) := by
    rw [sup_comm X Y, sup_assoc]
  rw [hs]
  exact e₂.trans e₁

/-- **The kernel `Q_Θ` from the finite-prefix layers** (Aux. lemma 125, "Full field–curve law", pp. 397–398).
Let `𝒳 n` be the relative histories through `n` (increasing), `𝓗` the σ-algebra of the field `H_C`, `G = σ(Θ) ≤ ℰ`,
and `𝓖 n ≥ ℰ` the relative filtration at `n` enlarged by `ℰ`. If

* the conditional law of the relative history through `n` given `ℰ` depends only on `Θ` (`𝒳 n ⟂ ℰ | G`: "the common
  conditional driving law is the full integrated SLE law specified by `Θ`"), and
* the conditional law of the field given `𝓖 n` depends only on `Θ` and the relative history through `n`
  (`𝓗 ⟂ 𝓖 n | 𝒳 n ∨ G`: Aux. lemma 50 under the conditional law),

then the joint law of the field and of every `X ≤ ⨆ n, 𝒳 n` (the complete curve, determined by its countable
sequence of prefixes) given `ℰ` depends only on `Θ`: `X ∨ 𝓗 ⟂ ℰ | G`. -/
theorem condIndepEv_of_layers {𝒳 𝓖 : ℕ → MeasurableSpace Ω} (hG : G ≤ mΩ)
    (h𝓔 : 𝓔 ≤ mΩ) (h𝒳 : ∀ n, 𝒳 n ≤ mΩ) (h𝒳m : Monotone 𝒳) (h𝓗 : 𝓗 ≤ mΩ)
    (h𝓔𝓖 : ∀ n, 𝓔 ≤ 𝓖 n) (hdrv : ∀ n, CondIndepEv G (𝒳 n) 𝓔 P)
    (hfield : ∀ n, CondIndepEv (𝒳 n ⊔ G) 𝓗 (𝓖 n) P) (hX : X ≤ ⨆ n, 𝒳 n) :
    CondIndepEv G (X ⊔ 𝓗) 𝓔 P := by
  have hn : ∀ n, CondIndepEv G (𝒳 n ⊔ 𝓗) 𝓔 P := fun n =>
    CondIndepEv.contraction hG (h𝒳 n) h𝓗 h𝓔 (hdrv n) ((hfield n).mono le_rfl (h𝓔𝓖 n))
  refine Lemma71G.condIndepEv_of_le_iSup hG h𝓔 (fun i j hij => sup_le_sup_right (h𝒳m hij) 𝓗)
    (fun n => sup_le (h𝒳 n) h𝓗) hn ?_
  refine sup_le (hX.trans (iSup_mono fun n => le_sup_left)) ?_
  exact le_iSup_of_le 0 le_sup_right

end Algebra

/-! ### Almost-sure determination of σ-algebras -/

section AEDet

variable {Ω : Type*} {G G' A A₁ A₂ B B' 𝒜 R : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] {P : Measure Ω}

/-- The events that agree almost surely with an event of `G` form a σ-algebra. -/
@[instance_reducible]
def aeClosure (G : MeasurableSpace Ω) (P : Measure[mΩ] Ω) : MeasurableSpace Ω where
  MeasurableSet' s := ∃ t, MeasurableSet[G] t ∧ s =ᵐ[P] t
  measurableSet_empty := ⟨∅, @MeasurableSet.empty Ω G, EventuallyEq.rfl⟩
  measurableSet_compl _ := fun ⟨t, ht, hst⟩ => ⟨tᶜ, ht.compl, hst.compl⟩
  measurableSet_iUnion f hf := by
    choose t ht hft using hf
    exact ⟨⋃ i, t i, MeasurableSet.iUnion ht, EventuallyEqSet.countable_iUnion hft⟩

theorem aeDeterminedSigma_iff_le_aeClosure : AEDeterminedSigma A G P ↔ A ≤ aeClosure G P :=
  Iff.rfl

theorem aeDeterminedSigma_of_le (h : A ≤ G) : AEDeterminedSigma A G P :=
  fun s hs => ⟨s, h s hs, EventuallyEq.rfl⟩

theorem AEDeterminedSigma.mono_right (h : AEDeterminedSigma A G P) (hG : G ≤ G') :
    AEDeterminedSigma A G' P := fun s hs => by
  obtain ⟨t, ht, hst⟩ := h s hs
  exact ⟨t, hG t ht, hst⟩

/-- A join of two a.s. determined σ-algebras is a.s. determined. -/
theorem aeDeterminedSigma_sup (h₁ : AEDeterminedSigma A₁ G P) (h₂ : AEDeterminedSigma A₂ G P) :
    AEDeterminedSigma (A₁ ⊔ A₂) G P :=
  (aeDeterminedSigma_iff_le_aeClosure).2 (sup_le h₁ h₂)

/-- A countable join of a.s. determined σ-algebras is a.s. determined. -/
theorem aeDeterminedSigma_iSup {ι : Sort*} {A : ι → MeasurableSpace Ω}
    (h : ∀ i, AEDeterminedSigma (A i) G P) : AEDeterminedSigma (⨆ i, A i) G P :=
  (aeDeterminedSigma_iff_le_aeClosure).2 (iSup_le h)

/-- A variable that is almost surely a Borel function of `W` generates a σ-algebra a.s. determined by `σ(W)`. -/
theorem aeDeterminedSigma_comap_of_isAEDeterminedBy {β γ : Type*} [mβ : MeasurableSpace β]
    [mγ : MeasurableSpace γ] {W : Ω → γ} {Y : Ω → β} (hdet : IsAEDeterminedBy P W Y) :
    AEDeterminedSigma (mβ.comap Y) (mγ.comap W) P := by
  rintro _ ⟨S, hS, rfl⟩
  obtain ⟨g, hg, hYg⟩ := hdet
  refine ⟨W ⁻¹' (g ⁻¹' S), ⟨g ⁻¹' S, hg hS, rfl⟩, ?_⟩
  filter_upwards [hYg] with ω hω
  simp only [mem_preimage, hω]

variable [IsProbabilityMeasure P]

/-- **Conditional independence passes to an a.s. determined σ-algebra** (left side): if `A ⟂ B | G` and every event
of `A'` agrees a.s. with an event of `A ∨ G`, then `A' ⟂ B | G`. -/
theorem CondIndepEv.of_aeDeterminedSigma_left (hG : G ≤ mΩ) (hA : A ≤ mΩ) (hB : B ≤ mΩ)
    (h : CondIndepEv G A B P) (hA' : AEDeterminedSigma A₁ (A ⊔ G) P) : CondIndepEv G A₁ B P := by
  intro a b ha hb
  obtain ⟨t, ht, hat⟩ := hA' a ha
  have key := (condIndepEv_sup_left_iff hG hA hB).2 h t b ht hb
  have e1 : P⟦a ∩ b | G⟧ =ᵐ[P] P⟦t ∩ b | G⟧ :=
    condExp_congr_ae (LQGMetric.indOne_ae_eq_of_ae_eq (hat.inter EventuallyEq.rfl))
  have e3 : P⟦a | G⟧ =ᵐ[P] P⟦t | G⟧ := condExp_congr_ae (LQGMetric.indOne_ae_eq_of_ae_eq hat)
  filter_upwards [e1, key, e3] with ω h1 h2 h3
  rw [h1, h2, Pi.mul_apply, Pi.mul_apply, h3]

/-- **Conditional independence passes to an a.s. determined σ-algebra** (right side). -/
theorem CondIndepEv.of_aeDeterminedSigma_right (hG : G ≤ mΩ) (hA : A ≤ mΩ) (hB : B ≤ mΩ)
    (h : CondIndepEv G A B P) (hB' : AEDeterminedSigma B' (B ⊔ G) P) : CondIndepEv G A B' P :=
  (CondIndepEv.of_aeDeterminedSigma_left hG hB hA h.symm hB').symm

end AEDet

/-! ### (ER3): the local curve is a Borel function of `(Θ, H_C)` -/

section ER3

variable {Ω : Type*} {𝓔 : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {β γ τ ε : Type*} [mβ : MeasurableSpace β] [mγ : MeasurableSpace γ] [mτ : MeasurableSpace τ]
  [mε : MeasurableSpace ε]

/-- **(ER3), Aux. lemma 125** (p. 398). Let `Y = X_C` (standard Borel), `Z = H_C`, `E` an `ℰ`-measurable record
and `Θ` an `ℰ`-measurable datum. If `Y` is a Borel function of `(E, Z)` ("the already established global field
determination, followed by the measurable selected-pocket erasure, thus makes `X_C` measurable from `(ℰ, H_C)`") and
the joint conditional law of `(Y, Z)` given `ℰ` depends only on `Θ` ("its joint conditional law with `H_C` given `ℰ`
is `Q_Θ`"), then `Y` is a Borel function of `(Θ, Z)`: `F(X_C) = E[F(X_C) | ℰ, H_C] = E[F(X_C) | Θ, H_C]`. -/
theorem isAEDeterminedBy_of_condIndepEv [StandardBorelSpace β] [Nonempty β] {Y : Ω → β} {Z : Ω → γ}
    {Θ : Ω → τ} {E : Ω → ε} (h𝓔 : 𝓔 ≤ mΩ) (hY : Measurable Y) (hZ : Measurable Z) (hΘ : Measurable Θ)
    (hE𝓔 : mε.comap E ≤ 𝓔) (hdet : IsAEDeterminedBy P (fun ω => (E ω, Z ω)) Y)
    (hlaw : CondIndepEv (mτ.comap Θ) (mβ.comap Y ⊔ mγ.comap Z) 𝓔 P) :
    IsAEDeterminedBy P (fun ω => (Θ ω, Z ω)) Y := by
  have hind : CondIndepEv (mγ.comap Z ⊔ mτ.comap Θ) (mβ.comap Y) 𝓔 P :=
    WangWu.CondIndepEv.weakUnion hΘ.comap_le hY.comap_le h𝓔 hZ.comap_le hlaw
  have hdet' : AEDeterminedSigma (mβ.comap Y) ((mγ.comap Z ⊔ mτ.comap Θ) ⊔ 𝓔) P := by
    refine AEDeterminedSigma.mono_right (aeDeterminedSigma_comap_of_isAEDeterminedBy hdet) ?_
    refine (MeasurableSpace.comap_prodMk E Z).le.trans ?_
    exact sup_le (hE𝓔.trans le_sup_right) (le_sup_left.trans le_sup_left)
  have h2 := WangWu.aeDeterminedSigma_of_condIndepEv_of_sup hY.comap_le
    (sup_le hZ.comap_le hΘ.comap_le) h𝓔 hdet' hind
  have h3 : AEDeterminedSigma (mβ.comap Y) ((mτ.prod mγ).comap fun ω => (Θ ω, Z ω)) P := by
    refine AEDeterminedSigma.mono_right h2 ?_
    refine le_trans ?_ (MeasurableSpace.comap_prodMk Θ Z).ge
    rw [sup_comm]
  obtain ⟨F, hF, hYF⟩ := LQGMetric.aeDeterminedBy_of_aeDeterminedSigma h3
  exact ⟨F, hF, hYF⟩

/-- **(ER3) for a fixed datum** (Aux. lemma 125: "If `Θ` is fixed by the construction, […] its curve is determined
by `H_C` alone"). If `Y` is a Borel function of `(E, Z)` with `E` `ℰ`-measurable and `(Y, Z)` is independent of
`ℰ`, then `Y` is a Borel function of `Z`. -/
theorem isAEDeterminedBy_of_indep [StandardBorelSpace β] [Nonempty β] {Y : Ω → β} {Z : Ω → γ} {E : Ω → ε}
    (h𝓔 : 𝓔 ≤ mΩ) (hY : Measurable Y) (hZ : Measurable Z) (hE𝓔 : mε.comap E ≤ 𝓔)
    (hdet : IsAEDeterminedBy P (fun ω => (E ω, Z ω)) Y) (hind : Indep (mβ.comap Y ⊔ mγ.comap Z) 𝓔 P) :
    IsAEDeterminedBy P Z Y := by
  have hdet' : AEDeterminedSigma (mβ.comap Y) (mγ.comap Z ⊔ 𝓔) P := by
    refine AEDeterminedSigma.mono_right (aeDeterminedSigma_comap_of_isAEDeterminedBy hdet) ?_
    refine (MeasurableSpace.comap_prodMk E Z).le.trans ?_
    exact sup_le (hE𝓔.trans le_sup_right) le_sup_left
  have h2 := WangWu.aeDeterminedSigma_of_indep_sup hY.comap_le hZ.comap_le h𝓔 hind hdet'
  obtain ⟨F, hF, hYF⟩ := LQGMetric.aeDeterminedBy_of_aeDeterminedSigma h2
  exact ⟨F, hF, hYF⟩

end ER3

/-! ### The product law for field–path pairs -/

section Product

variable {Ω : Type*} {𝒜 R 𝓛 U V : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
  [IsProbabilityMeasure P]

/-- **The product law for one field–path pair** (Aux. lemma 125, p. 398). Conditionally on `𝒜` (the complete initial
marked `A`), let the component field `Z` be conditionally independent of `R` (the residual fields in the other
components). If the normalized curve `Yc` is almost surely a Borel function of `(Θ, Z)` with `Θ` `𝒜`-measurable ("in
each selected pocket the normalized curve is now a function only of that component field and its `A`-measurable
initial datum"), then the pair `(Yc, Z)` is conditionally independent of `R` given `𝒜`. -/
theorem condIndepEv_pair_of_field {β γ τ : Type*} [mβ : MeasurableSpace β] [mγ : MeasurableSpace γ]
    [mτ : MeasurableSpace τ] {Z : Ω → γ} {Yc : Ω → β} {Θ : Ω → τ} (h𝒜 : 𝒜 ≤ mΩ) (hR : R ≤ mΩ)
    (hZ : Measurable Z) (hΘ : mτ.comap Θ ≤ 𝒜) (hfield : CondIndepEv 𝒜 (mγ.comap Z) R P)
    (hdet : IsAEDeterminedBy P (fun ω => (Θ ω, Z ω)) Yc) :
    CondIndepEv 𝒜 (mβ.comap Yc ⊔ mγ.comap Z) R P := by
  refine CondIndepEv.of_aeDeterminedSigma_left h𝒜 hZ.comap_le hR hfield ?_
  refine aeDeterminedSigma_sup ?_ (aeDeterminedSigma_of_le le_sup_left)
  refine AEDeterminedSigma.mono_right (aeDeterminedSigma_comap_of_isAEDeterminedBy hdet) ?_
  refine (MeasurableSpace.comap_prodMk Θ Z).le.trans ?_
  exact sup_le (hΘ.trans le_sup_right) le_sup_left

/-- **The product law for a countable family of field–path pairs** (Aux. lemma 125, p. 398: "The component
field–path pairs are consequently independent, including their independence from all other component fields").
Conditionally on `𝒜`, if each component field `Z i` is independent of the other component fields and of the
residual fields `R`, and each curve `Yc i` is a Borel function of `(Θ i, Z i)` with `Θ i` `𝒜`-measurable, then each
pair `(Yc i, Z i)` is conditionally independent of all the other pairs and of `R`. -/
theorem condIndepEv_pairs_of_fields {ι : Type*} [Countable ι] {β γ τ : ι → Type*}
    [mβ : ∀ i, MeasurableSpace (β i)] [mγ : ∀ i, MeasurableSpace (γ i)] [mτ : ∀ i, MeasurableSpace (τ i)]
    {Z : ∀ i, Ω → γ i} {Yc : ∀ i, Ω → β i} {Θ : ∀ i, Ω → τ i} (h𝒜 : 𝒜 ≤ mΩ) (hR : R ≤ mΩ)
    (hZ : ∀ i, Measurable (Z i)) (hΘ : ∀ i, (mτ i).comap (Θ i) ≤ 𝒜)
    (hfield : ∀ i, CondIndepEv 𝒜 ((mγ i).comap (Z i)) ((⨆ (j) (_ : j ≠ i), (mγ j).comap (Z j)) ⊔ R) P)
    (hYc : ∀ i, Measurable (Yc i)) (hdet : ∀ i, IsAEDeterminedBy P (fun ω => (Θ i ω, Z i ω)) (Yc i))
    (i : ι) :
    CondIndepEv 𝒜 ((mβ i).comap (Yc i) ⊔ (mγ i).comap (Z i))
      ((⨆ (j) (_ : j ≠ i), ((mβ j).comap (Yc j) ⊔ (mγ j).comap (Z j))) ⊔ R) P := by
  have hpair : ∀ j, AEDeterminedSigma ((mβ j).comap (Yc j) ⊔ (mγ j).comap (Z j)) ((mγ j).comap (Z j) ⊔ 𝒜) P := by
    intro j
    refine aeDeterminedSigma_sup ?_ (aeDeterminedSigma_of_le le_sup_left)
    refine AEDeterminedSigma.mono_right (aeDeterminedSigma_comap_of_isAEDeterminedBy (hdet j)) ?_
    refine (MeasurableSpace.comap_prodMk (Θ j) (Z j)).le.trans ?_
    exact sup_le ((hΘ j).trans le_sup_right) le_sup_left
  have hrestm : (⨆ (j) (_ : j ≠ i), (mγ j).comap (Z j)) ⊔ R ≤ mΩ :=
    sup_le (iSup₂_le fun j _ => (hZ j).comap_le) hR
  have h1 := condIndepEv_pair_of_field h𝒜 hrestm (hZ i) (hΘ i) (hfield i) (hdet i)
  refine CondIndepEv.of_aeDeterminedSigma_right h𝒜 (sup_le ?_ (hZ i).comap_le) hrestm h1 ?_
  · exact (hYc i).comap_le
  · refine aeDeterminedSigma_sup (aeDeterminedSigma_iSup fun j => aeDeterminedSigma_iSup fun hj => ?_)
      (aeDeterminedSigma_of_le (le_sup_right.trans le_sup_left))
    refine AEDeterminedSigma.mono_right (hpair j) (sup_le_sup_right ?_ 𝒜)
    exact (le_iSup₂_of_le (f := fun j (_ : j ≠ i) => (mγ j).comap (Z j)) j hj le_rfl).trans le_sup_left

/-- **The unmarked version** (Aux. lemma 125, p. 398: "when the charts and initial data use only the unmarked path
labels, every factor in the conditional product kernel is already a function of those labels. Taking conditional
expectation forgets the initial germ"). If `U ⟂ V | 𝒜` and the conditional laws of `U` and of `V` given `𝒜` depend
only on `𝓛 ≤ 𝒜`, then `U ⟂ V | 𝓛`. -/
theorem condIndepEv_of_le_of_condIndepEv (h𝓛 : 𝓛 ≤ mΩ) (h𝒜 : 𝒜 ≤ mΩ) (hU : U ≤ mΩ) (hV : V ≤ mΩ)
    (h𝓛𝒜 : 𝓛 ≤ 𝒜) (h : CondIndepEv 𝒜 U V P) (hU𝓛 : CondIndepEv 𝓛 U 𝒜 P) (hV𝓛 : CondIndepEv 𝓛 V 𝒜 P) :
    CondIndepEv 𝓛 U V P := by
  intro u v hu hv
  have hu0 := hU u hu
  have hv0 := hV v hv
  have eu := condExp_eq_of_condIndepEv h𝓛 hU h𝒜 h𝓛𝒜 hU𝓛 hu
  have ev := condExp_eq_of_condIndepEv h𝓛 hV h𝒜 h𝓛𝒜 hV𝓛 hv
  have hint : Integrable (fun ω => (P⟦u | 𝓛⟧) ω * (P⟦v | 𝓛⟧) ω) P :=
    Integrable.bdd_mul (integrable_condExp (m := 𝓛) (f := v.indicator fun _ => (1 : ℝ)))
      ((stronglyMeasurable_condExp (m := 𝓛) (f := u.indicator fun _ => (1 : ℝ)) (μ := P)).mono
        h𝓛).aestronglyMeasurable (LQGMetric.norm_condExp_indOne_le h𝓛 hu0)
  have hsm : StronglyMeasurable[𝓛] (fun ω => (P⟦u | 𝓛⟧) ω * (P⟦v | 𝓛⟧) ω) :=
    stronglyMeasurable_condExp.mul stronglyMeasurable_condExp
  calc P⟦u ∩ v | 𝓛⟧ =ᵐ[P] P[P⟦u ∩ v | 𝒜⟧ | 𝓛] := (condExp_condExp_of_le h𝓛𝒜 h𝒜).symm
    _ =ᵐ[P] P[P⟦u | 𝒜⟧ * P⟦v | 𝒜⟧ | 𝓛] := condExp_congr_ae (h u v hu hv)
    _ =ᵐ[P] P[fun ω => (P⟦u | 𝓛⟧) ω * (P⟦v | 𝓛⟧) ω | 𝓛] := by
        refine condExp_congr_ae ?_
        filter_upwards [eu, ev] with ω h1 h2
        rw [Pi.mul_apply, h1, h2]
    _ = fun ω => (P⟦u | 𝓛⟧) ω * (P⟦v | 𝓛⟧) ω := condExp_of_stronglyMeasurable h𝓛 hsm hint
    _ = P⟦u | 𝓛⟧ * P⟦v | 𝓛⟧ := rfl

/-- **A fixed datum** (Aux. lemma 125: "If the normalized datum is fixed, the common pair law is independent of `A`
as well"). Conditional independence given the σ-algebra of a constant datum is independence. -/
theorem indep_of_condIndepEv_comap_const {τ : Type*} [mτ : MeasurableSpace τ] (θ : τ) (hU : U ≤ mΩ) (hV : V ≤ mΩ)
    (h : CondIndepEv (mτ.comap fun _ : Ω => θ) U V P) : Indep U V P := by
  rw [Indep_iff]
  intro u v hu hv
  have hbot : mτ.comap (fun _ : Ω => θ) = ⊥ := MeasurableSpace.comap_const θ
  rw [hbot] at h
  have hu0 := hU u hu
  have hv0 := hV v hv
  obtain ⟨ω, hω⟩ := (h u v hu hv).exists
  simp only [condExp_bot, Pi.mul_apply, integral_indicator (hu0.inter hv0), integral_indicator hu0,
    integral_indicator hv0, setIntegral_const, smul_eq_mul, mul_one] at hω
  rw [← ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _)
    (ENNReal.mul_ne_top (measure_ne_top _ _) (measure_ne_top _ _)), ENNReal.toReal_mul]
  exact hω

end Product

end Aux125Kernel
end Sec7
end InteractingSLE
