import Mathlib.Analysis.InnerProductSpace.GramSchmidtOrtho
import Mathlib.Analysis.InnerProductSpace.l2Space

/-!
# `StC8`, part 3a: a complete orthonormal sequence in a dense subspace (Gram–Schmidt)
-/

set_option autoImplicit false
noncomputable section
open Set TopologicalSpace InnerProductSpace
open scoped RealInnerProductSpace

namespace ChargeContinuity.C8

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- the closure of the span of a dense sequence of `U` contains `U` -/
theorem le_closure_span (U : Submodule ℝ E) [SeparableSpace U] : U ≤ (Submodule.span ℝ (range fun n => (denseSeq U n : E))).topologicalClosure := fun v hv => by
  have h1 : (⟨v, hv⟩ : U) ∈ closure (range (denseSeq U)) := denseRange_denseSeq U _
  have h2 := image_closure_subset_closure_image (continuous_subtype_val (p := fun x => x ∈ U)) (mem_image_of_mem _ h1)
  refine closure_mono ?_ h2
  rintro _ ⟨_, ⟨n, rfl⟩, rfl⟩
  exact Submodule.subset_span (mem_range_self n)

/-- the vectors which are not zero have the same span -/
theorem span_nonzero (g : ℕ → E) : Submodule.span ℝ (range fun i : {i | g i ≠ 0} => g i) = Submodule.span ℝ (range g) := by
  refine le_antisymm (Submodule.span_mono (by rintro _ ⟨i, rfl⟩; exact mem_range_self _)) (Submodule.span_le.2 ?_)
  rintro _ ⟨i, rfl⟩
  by_cases h : g i = 0
  · rw [h]; exact Submodule.zero_mem _
  · exact Submodule.subset_span ⟨⟨i, h⟩, rfl⟩

/-- a family with dense span in a space of infinite dimension is infinite -/
theorem infinite_of_dense {J : Type*} {g : J → E} (hd : (Submodule.span ℝ (range g)).topologicalClosure = ⊤) {c : ℕ → E} (hc : Orthonormal ℝ c) : Infinite J := by
  by_contra hfin
  rw [not_infinite_iff_finite] at hfin
  have h1 : FiniteDimensional ℝ (Submodule.span ℝ (range g)) := FiniteDimensional.span_of_finite ℝ (finite_range _)
  rw [(Submodule.closed_of_finiteDimensional _).submodule_topologicalClosure_eq] at hd
  rw [hd] at h1
  have h2 : FiniteDimensional ℝ E := Module.Finite.of_surjective (⊤ : Submodule ℝ E).subtype (fun x => ⟨⟨x, trivial⟩, rfl⟩)
  have h3 := hc.linearIndependent.finite
  exact not_finite ℕ

/-- **A complete orthonormal sequence in a dense subspace.** -/
theorem exists_seq [CompleteSpace E] (U : Submodule ℝ E) [SeparableSpace U] (hU : U.topologicalClosure = ⊤) {c : ℕ → E} (hc : Orthonormal ℝ c) :
    ∃ b : ℕ → E, Orthonormal ℝ b ∧ (∀ x : E, HasSum (fun i => ⟪x, b i⟫ • b i) x) ∧ ∀ i, b i ∈ U := by
  obtain ⟨f, hf⟩ : ∃ f : ℕ → E, f = fun n => (denseSeq U n : E) := ⟨_, rfl⟩
  obtain ⟨g, hg'⟩ : ∃ g : ℕ → E, g = gramSchmidtNormed ℝ f := ⟨_, rfl⟩
  have hg : Orthonormal ℝ fun i : {i | g i ≠ 0} => g i := by rw [hg']; exact gramSchmidtNormed_orthonormal' f
  have hs : Submodule.span ℝ (range g) = Submodule.span ℝ (range f) := by rw [hg']; exact (span_gramSchmidtNormed_range f).trans (span_gramSchmidt ℝ f)
  have hgU : ∀ i, g i ∈ U := fun i => by
    have h1 : Submodule.span ℝ (range f) ≤ U := Submodule.span_le.2 (by rintro _ ⟨n, rfl⟩; rw [hf]; exact (denseSeq U n).2)
    exact h1 (hs ▸ Submodule.subset_span (mem_range_self i))
  have hd : (Submodule.span ℝ (range fun i : {i | g i ≠ 0} => g i)).topologicalClosure = ⊤ := by
    rw [span_nonzero, hs, eq_top_iff, ← hU, hf]
    exact Submodule.topologicalClosure_minimal _ (le_closure_span U) (Submodule.isClosed_topologicalClosure _)
  have hinf := infinite_of_dense hd hc
  obtain ⟨hden⟩ := nonempty_denumerable {i | g i ≠ 0}
  let e : {i | g i ≠ 0} ≃ ℕ := Denumerable.eqv _
  refine ⟨fun i => g (e.symm i), hg.comp _ e.symm.injective, fun x => ?_, fun i => hgU _⟩
  have h := (e.symm.hasSum_iff (f := fun i => (HilbertBasis.mk hg hd.ge).repr x i • (HilbertBasis.mk hg hd.ge) i)).2 ((HilbertBasis.mk hg hd.ge).hasSum_repr x)
  simp only [Function.comp_def, HilbertBasis.repr_apply_apply, HilbertBasis.coe_mk] at h
  simpa only [real_inner_comm] using h

end ChargeContinuity.C8
