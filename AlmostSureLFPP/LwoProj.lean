import PositiveQMetric.Appendix.A78

/-!
# Step C10b, part 1: projections of measurable sets over an arbitrary measurable space

`An S`: `S` is the projection of a measurable subset of `A × ℕ^ℕ`; `A` is any measurable space (for us the distributions, which carry only a `σ`-algebra). These sets are closed under countable unions and intersections, preimages, and projections along Polish spaces, and they are
null-measurable for every finite measure (`An.nullMeasurableSet`): a measurable subset of `A × T` is the preimage of a measurable subset of `ℕ^ℕ × T` under a measurable map of the first factor (`exists_code`), and in `ℕ^ℕ × T` this is Lusin's theorem.
-/

set_option autoImplicit false
open MeasureTheory Set TopologicalSpace

namespace AlmostSureLFPP.Lwo

variable {A B T : Type*} [MeasurableSpace A] [MeasurableSpace B] [MeasurableSpace T]

/-- a measurable set in a product depends on the first factor through countably many events -/
theorem exists_code {S : Set (A × T)} (hS : MeasurableSet S) : ∃ f : A → (ℕ → ℕ), Measurable f ∧ ∃ S' : Set ((ℕ → ℕ) × T), MeasurableSet S' ∧ S = (fun p => (f p.1, p.2)) ⁻¹' S' := by
  classical
  rw [← generateFrom_prod] at hS
  induction S, hS using MeasurableSpace.generateFrom_induction with
  | hC S hS _ =>
    obtain ⟨s, hs, t, ht, rfl⟩ := hS
    refine ⟨fun a _ => if a ∈ s then 1 else 0, measurable_pi_iff.2 fun _ => Measurable.ite hs measurable_const measurable_const, {x | x 0 = 1} ×ˢ t, (measurableSet_eq_fun (measurable_pi_apply 0) measurable_const).prod ht, ?_⟩
    ext p; simp
  | empty => exact ⟨fun _ _ => 0, measurable_const, ∅, .empty, rfl⟩
  | compl S _ h =>
    obtain ⟨f, hf, S', hS', rfl⟩ := h
    exact ⟨f, hf, S'ᶜ, hS'.compl, rfl⟩
  | iUnion s _ h =>
    choose f hf S' hS' e using h
    refine ⟨fun a n => f n.unpair.1 a n.unpair.2, measurable_pi_iff.2 fun n => (measurable_pi_apply _).comp (hf _), ⋃ n, (fun p : (ℕ → ℕ) × T => ((fun k => p.1 (Nat.pair n k)), p.2)) ⁻¹' S' n, .iUnion fun n => hS' n |>.preimage ?_, ?_⟩
    · exact (measurable_pi_iff.2 fun k => (measurable_pi_apply _).comp measurable_fst).prodMk measurable_snd
    · rw [preimage_iUnion]
      refine iUnion_congr fun n => (e n).trans ?_
      ext p; simp

/-- the projection of a measurable subset of `A × ℕ^ℕ` -/
def An (S : Set A) : Prop := ∃ T : Set (A × (ℕ → ℕ)), MeasurableSet T ∧ S = {a | ∃ t, (a, t) ∈ T}

theorem An.nullMeasurableSet {S : Set A} (h : An S) (μ : Measure A) [IsFiniteMeasure μ] : NullMeasurableSet S μ := by
  obtain ⟨T, hT, rfl⟩ := h
  obtain ⟨f, hf, T', hT', rfl⟩ := exists_code hT
  have := Measure.isFiniteMeasure_map μ f
  have h1 := ((PositiveQMetric.Appendix.lemmaA8_borel_projection hT').2 (μ.map f) inferInstance).1
  convert h1.preimage ⟨hf, Measure.AbsolutelyContinuous.rfl⟩ using 1
  ext a
  exact ⟨fun ⟨t, h⟩ => ⟨(f a, t), h, rfl⟩, fun ⟨⟨x, t⟩, h, e⟩ => ⟨t, by simp only at e; subst e; exact h⟩⟩

theorem An.of_meas {S : Set A} (h : MeasurableSet S) : An S := ⟨S ×ˢ univ, h.prod .univ, by ext a; simp⟩

theorem An.preimage {S : Set A} (h : An S) {f : B → A} (hf : Measurable f) : An (f ⁻¹' S) := by
  obtain ⟨T, hT, rfl⟩ := h
  exact ⟨(fun p => (f p.1, p.2)) ⁻¹' T, hT.preimage ((hf.comp measurable_fst).prodMk measurable_snd), rfl⟩

/-- projection along a Polish space -/
theorem An.proj [TopologicalSpace T] [PolishSpace T] [BorelSpace T] {S : Set (A × T)} (h : An S) : An {a | ∃ t, (a, t) ∈ S} := by
  rcases isEmpty_or_nonempty T with hT | hT
  · convert An.of_meas (A := A) .empty using 1; ext a; simp
  obtain ⟨R, hR, rfl⟩ := h
  obtain ⟨e, he, hs⟩ := PolishSpace.exists_nat_nat_continuous_surjective (T × (ℕ → ℕ))
  have hm : Measurable e := he.measurable
  refine ⟨(fun p => ((p.1, (e p.2).1), (e p.2).2)) ⁻¹' R, hR.preimage ?_, ?_⟩
  · exact (measurable_fst.prodMk (measurable_fst.comp (hm.comp measurable_snd))).prodMk (measurable_snd.comp (hm.comp measurable_snd))
  · ext a
    constructor
    · rintro ⟨t, u, h⟩
      obtain ⟨x, hx⟩ := hs (t, u)
      exact ⟨x, by simpa [hx] using h⟩
    · rintro ⟨x, h⟩; exact ⟨_, _, h⟩

theorem An.iUnion {ι : Type*} [Countable ι] {S : ι → Set A} (h : ∀ i, An (S i)) : An (⋃ i, S i) := by
  rcases isEmpty_or_nonempty ι with hι | hι
  · rw [iUnion_of_empty]; exact .of_meas .empty
  obtain ⟨n, hn⟩ := exists_surjective_nat ι
  choose T hT e using h
  have key : An {p : A × ℕ | p.1 ∈ S (n p.2)} := by
    refine ⟨⋃ k : ℕ, {q | q.1.2 = k} ∩ (fun q => (q.1.1, q.2)) ⁻¹' T (n k), .iUnion fun k => ?_, ?_⟩
    · exact (measurableSet_eq_fun (measurable_snd.comp measurable_fst) measurable_const).inter ((hT _).preimage ((measurable_fst.comp measurable_fst).prodMk measurable_snd))
    · ext ⟨a, k⟩
      rw [mem_ofPred_eq, e (n k)]
      simp
  convert key.proj using 1
  ext a
  rw [mem_iUnion]
  exact ⟨fun ⟨i, h⟩ => by obtain ⟨k, rfl⟩ := hn i; exact ⟨k, h⟩, fun ⟨k, h⟩ => ⟨_, h⟩⟩

theorem An.iInter {ι : Type*} [Countable ι] {S : ι → Set A} (h : ∀ i, An (S i)) : An (⋂ i, S i) := by
  choose T hT e using h
  obtain ⟨g, hg, hs⟩ := PolishSpace.exists_nat_nat_continuous_surjective (ι → ℕ → ℕ)
  refine ⟨⋂ i, (fun p => (p.1, g p.2 i)) ⁻¹' T i, .iInter fun i => (hT i).preimage (measurable_fst.prodMk ((measurable_pi_apply i).comp (hg.measurable.comp measurable_snd))), ?_⟩
  ext a
  simp only [mem_iInter, mem_ofPred_eq, mem_preimage]
  constructor
  · intro h
    have h1 : ∀ i, ∃ t, (a, t) ∈ T i := fun i => by have := h i; rwa [e i] at this
    choose t ht using h1
    obtain ⟨x, hx⟩ := hs t
    exact ⟨x, fun i => by rw [hx]; exact ht i⟩
  · rintro ⟨x, h⟩ i
    rw [e i]; exact ⟨_, h i⟩

theorem An.union {S S' : Set A} (h : An S) (h' : An S') : An (S ∪ S') := by
  rw [union_eq_iUnion]; exact An.iUnion fun b => by cases b <;> assumption

theorem An.inter {S S' : Set A} (h : An S) (h' : An S') : An (S ∩ S') := by
  rw [inter_eq_iInter]; exact An.iInter fun b => by cases b <;> assumption

end AlmostSureLFPP.Lwo
