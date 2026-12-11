import PositiveQMetric.S08.B_Assembly
import LQGMetric.Gaussian.SupTailField
import Mathlib.MeasureTheory.Function.StronglyMeasurable.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order

/-!
# SV-08.12: Borel construction and unchanged-noise locality (backward prover PR-SV-08-B)

Proposition 8.2, paper text lines 1685–1690 ("If `V` lies outside the spatial influence of a
resampled fine-noise block, the construction and `Y_{N,L}` use only unchanged noise") and
1747–1754; blueprint step SV-08.12: "Enumerate that family once, and select the first path costing
less than twice the positive good-edge threshold. Its least successful index is Borel. ... Select each
eligible vertex by the first satisfactory vertex in a finite local enumeration ... All choices are
therefore Borel and deterministic functions of the permitted input data. ... Suprema/infima of the
continuous cutoff fields on fixed compact buffers are Borel (evaluate on a fixed countable dense
subset). Hence the fallback integer `J` is Borel. Its possible values are countable, and at each value
the finite fallback graph is deterministic ... Finally every operation reads only its named
determining data, so two outcomes agreeing there produce identical labels, paths, depth, graph and
budget."

* `countable_polygonalOn` — finite polygonal graphs with all vertices in a fixed countable set
  (e.g. rational points: dyadic lattice vertices, rational polygon perturbations) form a countable
  family: this is the "countable coding of finite polygonal graphs".
* `exists_countablyBorel_selection` — the *first valid code* in a fixed enumeration is a countably
  Borel choice, valid whenever a valid code exists, and identical on two outcomes whose validity
  tests agree (the unchanged-data identity of the very same choice).
* `CountablyBorel.comp_nat` — a deterministic graph indexed by a Borel integer (the fallback `J`).
* `measurable_sSup_image`, `measurable_sInf_image`, `sSup_image_congr` — Borel and local extrema of a
  continuous random field on a fixed compact buffer, via a dense sequence.
* `measurable_mass_field` — for a fixed polygonal graph, `ω ↦ mass_{e^{ξ f_ω}}(G)` is Borel, so the
  mass clause of a core is a Borel validity test.
* `armFirstGoodDepth_congr` — the first good depth reads only the record memberships.
* `s08_borel_good_cores` — the existential good cores of SV-08.7 (with rational vertices) are replaced
  by a countably Borel, local choice; with `s08_commonCore_countablyBorel` and `s08_commonCore_congr`
  the assembled core of SV-08.13 is countably Borel and local.

No measurability in the arm is asserted: the core is constructed first.
-/

noncomputable section
open Set MeasureTheory
open scoped ENNReal

namespace PositiveQMetric

variable {Ω : Type*}

/-! ### Countable coding of polygonal graphs -/

/-- Finite polygonal presentations with every vertex in `Q`. -/
def polygonalOn {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (Q : Set E) :
    Set (PolygonalTrace E) :=
  {A | ∀ i, A.start i ∈ Q ∧ A.finish i ∈ Q}

/-- **Countable coding.** If `Q` is countable, so is the family of polygonal graphs with vertices
in `Q`. -/
theorem countable_polygonalOn {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {Q : Set E}
    (hQ : Q.Countable) : (polygonalOn Q).Countable := by
  classical
  have : Countable Q := hQ.to_subtype
  let g : (Σ n : ℕ, Fin n → Q × Q) → PolygonalTrace E := fun s =>
    if h : ∀ i, ((s.2 i).1 : E) ≠ (s.2 i).2 then
      { edgeCount := s.1, start := fun i => (s.2 i).1, finish := fun i => (s.2 i).2,
        nondegenerate := h }
    else PolygonalTrace.s08Empty
  refine (countable_range g).mono ?_
  intro A hA
  refine ⟨⟨A.edgeCount, fun i => (⟨A.start i, (hA i).1⟩, ⟨A.finish i, (hA i).2⟩)⟩, ?_⟩
  simp only [g, dif_pos (fun i => A.nondegenerate i)]

theorem empty_mem_polygonalOn {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (Q : Set E) :
    (PolygonalTrace.s08Empty : PolygonalTrace E) ∈ polygonalOn Q := fun i => Fin.elim0 i

/-! ### First valid code -/

/-- **SV-08.12, first valid code.** In a countable family `S` (containing a default `a₀`), select the
first member, in a fixed enumeration, passing a validity test whose outcome sets are measurable. The
choice is countably Borel, lies in `S`, is valid whenever some member of `S` is valid, and is the
same on two outcomes whose validity tests agree on `S`. -/
theorem exists_countablyBorel_selection [MeasurableSpace Ω] {α : Type*} {S : Set α}
    (hS : S.Countable) {a₀ : α} (ha₀ : a₀ ∈ S) (Valid : Ω → α → Prop)
    (hValid : ∀ a ∈ S, MeasurableSet {ω | Valid ω a}) :
    ∃ sel : Ω → α, CountablyBorel sel ∧ (∀ ω, sel ω ∈ S) ∧
      (∀ ω, (∃ a ∈ S, Valid ω a) → Valid ω (sel ω)) ∧
      (∀ ω ω', (∀ a ∈ S, Valid ω a ↔ Valid ω' a) → sel ω = sel ω') := by
  classical
  obtain ⟨e, he⟩ := hS.exists_eq_range ⟨a₀, ha₀⟩
  have heS : ∀ n, e n ∈ S := fun n => he ▸ mem_range_self n
  let p : Ω → ℕ → Prop := fun ω n => Valid ω (e n) ∨ ¬ ∃ k, Valid ω (e k)
  have hp : ∀ ω, ∃ n, p ω n := by
    intro ω
    by_cases h : ∃ k, Valid ω (e k)
    · obtain ⟨k, hk⟩ := h; exact ⟨k, Or.inl hk⟩
    · exact ⟨0, Or.inr h⟩
  have hpm : ∀ n, MeasurableSet {ω | p ω n} := by
    intro n
    have hex : MeasurableSet {ω | ∃ k, Valid ω (e k)} := by
      have : {ω | ∃ k, Valid ω (e k)} = ⋃ k, {ω | Valid ω (e k)} := by ext; simp
      rw [this]; exact MeasurableSet.iUnion fun k => hValid _ (heS k)
    exact (hValid _ (heS n)).union hex.compl
  let idx : Ω → ℕ := fun ω => Nat.find (hp ω)
  have hidx : Measurable idx := measurable_find hp hpm
  refine ⟨fun ω => e (idx ω), ⟨?_, fun a => ?_⟩, fun ω => heS _, fun ω hω => ?_, ?_⟩
  · exact (countable_range e).mono (range_comp_subset_range idx e)
  · have : (fun ω => e (idx ω)) ⁻¹' {a} = idx ⁻¹' {n | e n = a} := by ext; simp
    rw [this]
    exact hidx (MeasurableSet.of_discrete)
  · obtain ⟨a, haS, hva⟩ := hω
    rw [he] at haS
    obtain ⟨k, rfl⟩ := haS
    have hspec := Nat.find_spec (hp ω)
    rcases hspec with h | h
    · exact h
    · exact absurd ⟨k, hva⟩ h
  · intro ω ω' hagree
    show e (Nat.find (hp ω)) = e (Nat.find (hp ω'))
    congr 1
    apply Nat.find_congr'
    intro n
    have h1 : Valid ω (e n) ↔ Valid ω' (e n) := hagree _ (heS n)
    have h2 : (∃ k, Valid ω (e k)) ↔ ∃ k, Valid ω' (e k) :=
      exists_congr fun k => hagree _ (heS k)
    simp only [p, h1, h2]

/-- A deterministic family indexed by a Borel integer (e.g. the fallback lattice at `h = 2^{-J}`) is
countably Borel. -/
theorem CountablyBorel.comp_nat [MeasurableSpace Ω] {α : Type*} (G : ℕ → α) {J : Ω → ℕ}
    (hJ : Measurable J) : CountablyBorel (fun ω => G (J ω)) := by
  refine ⟨(countable_range G).mono (range_comp_subset_range J G), fun a => ?_⟩
  have : (fun ω => G (J ω)) ⁻¹' {a} = J ⁻¹' {n | G n = a} := by ext; simp
  rw [this]
  exact hJ MeasurableSet.of_discrete

/-! ### Extrema of continuous fields on compact buffers -/

variable {d : ℕ}

/-- The supremum of a continuous function over a nonempty compact set, along a dense sequence. -/
theorem sSup_image_eq_iSup_denseSeq {K : Set (Space d)} (hK : IsCompact K) [Nonempty K]
    (f : C(Space d, ℝ)) :
    sSup (f '' K) = ⨆ n, f (TopologicalSpace.denseSeq K n) := by
  rw [sSup_image']
  exact LQGMetric.SupTail.iSup_eq_iSup_denseSeq (f := fun x : K => f x)
    (f.continuous.comp continuous_subtype_val) (TopologicalSpace.denseRange_denseSeq K)
    (by
      have := (hK.image f.continuous).bddAbove
      obtain ⟨M, hM⟩ := this
      exact ⟨M, by rintro _ ⟨x, rfl⟩; exact hM ⟨x, x.2, rfl⟩⟩)

/-- **Borel suprema.** If every point evaluation of the random continuous field is measurable, its
supremum over a fixed compact buffer is a measurable function of the outcome. -/
theorem measurable_sSup_image [MeasurableSpace Ω] {K : Set (Space d)} (hK : IsCompact K)
    {f : Ω → C(Space d, ℝ)} (hf : ∀ x, Measurable fun ω => f ω x) :
    Measurable fun ω => sSup (f ω '' K) := by
  rcases K.eq_empty_or_nonempty with hK0 | hKne
  · simp only [hK0, image_empty, Real.sSup_empty]; exact measurable_const
  · have hne : Nonempty K := hKne.to_subtype
    have : (fun ω => sSup (f ω '' K)) = fun ω => ⨆ n, f ω (TopologicalSpace.denseSeq K n) :=
      funext fun ω => sSup_image_eq_iSup_denseSeq hK (f ω)
    rw [this]
    exact Measurable.iSup fun n => hf _

/-- **Borel infima** on a fixed compact buffer. -/
theorem measurable_sInf_image [MeasurableSpace Ω] {K : Set (Space d)} (hK : IsCompact K)
    {f : Ω → C(Space d, ℝ)} (hf : ∀ x, Measurable fun ω => f ω x) :
    Measurable fun ω => sInf (f ω '' K) := by
  have hneg : ∀ ω, sInf (f ω '' K) = -sSup ((-f ω) '' K) := by
    intro ω
    rw [show ((-f ω : C(Space d, ℝ)) : Space d → ℝ) '' K = -(f ω '' K) by
      ext y; simp [Set.mem_neg, neg_eq_iff_eq_neg], Real.sSup_neg, neg_neg]
  simp_rw [hneg]
  exact (measurable_sSup_image hK (f := fun ω => -f ω) fun x => (hf x).neg).neg

/-- **Locality of extrema.** The extrema over a buffer read only the field on that buffer. -/
theorem sSup_image_congr {K : Set (Space d)} {f g : C(Space d, ℝ)} (h : ∀ x ∈ K, f x = g x) :
    sSup (f '' K) = sSup (g '' K) ∧ sInf (f '' K) = sInf (g '' K) := by
  have : f '' K = g '' K := image_congr h
  rw [this]; exact ⟨rfl, rfl⟩

/-! ### Borel mass of a fixed graph -/

theorem hausdorff_trace_lt_top (A : PolygonalTrace (Space d)) :
    Measure.hausdorffMeasure 1 A.trace < ⊤ := by
  have h := A.mass_le_sum (fun _ => 1)
  have hmass : A.mass (fun _ => 1) = Measure.hausdorffMeasure 1 A.trace := by
    rw [PolygonalTrace.mass, setLIntegral_const, one_mul]
  rw [hmass] at h
  refine h.trans_lt (ENNReal.sum_lt_top.mpr fun i _ => ?_)
  rw [setLIntegral_const, one_mul, hausdorffMeasure_segment]
  exact edist_lt_top _ _

/-- **Borel mass.** For a fixed polygonal graph `G` and a random continuous field with measurable
point evaluations, `ω ↦ ∫_G e^{ξ f_ω} dH¹` is measurable. -/
theorem measurable_mass_field [MeasurableSpace Ω] (A : PolygonalTrace (Space d)) (ξ : ℝ)
    {f : Ω → C(Space d, ℝ)} (hf : ∀ x, Measurable fun ω => f ω x) :
    Measurable fun ω => A.mass (fun x => ENNReal.ofReal (Real.exp (ξ * f ω x))) := by
  have : IsFiniteMeasure ((Measure.hausdorffMeasure 1).restrict A.trace) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hausdorff_trace_lt_top A⟩
  have hjoint : Measurable fun p : Ω × Space d => f p.1 p.2 := by
    have h := measurable_uncurry_of_continuous_of_measurable (u := fun (x : Space d) ω => f ω x)
      (fun ω => (f ω).continuous) hf
    exact h.comp measurable_swap
  have hint : Measurable fun p : Ω × Space d => ENNReal.ofReal (Real.exp (ξ * f p.1 p.2)) :=
    ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp (measurable_const.mul hjoint))
  exact hint.lintegral_prod_right'

/-! ### The first good depth reads only the records -/

/-- **Locality of the depth.** Two outcomes with the same record memberships have the same first
good depth. -/
theorem armFirstGoodDepth_congr {N L : ℕ} {E : ℕ → Set Ω} {ω ω' : Ω}
    (h : ∀ ℓ ∈ Finset.Icc L N, ω ∈ E ℓ ↔ ω' ∈ E ℓ) :
    armFirstGoodDepth N L E ω = armFirstGoodDepth N L E ω' := by
  have hrec : ∀ k, L ≤ k → (ω ∈ simultaneousArmRecords N E k ↔
      ω' ∈ simultaneousArmRecords N E k) := by
    intro k hk
    simp only [simultaneousArmRecords, mem_ofPred_eq]
    exact forall₂_congr fun ℓ hℓ => h ℓ (Finset.mem_Icc.mpr
      ⟨hk.trans (Finset.mem_Icc.mp hℓ).1, (Finset.mem_Icc.mp hℓ).2⟩)
  have hj : ∀ j, armFirstGoodDepth N L E ω ≤ j ↔ armFirstGoodDepth N L E ω' ≤ j := by
    intro j
    unfold armFirstGoodDepth
    rw [firstGoodDepth_le_iff, firstGoodDepth_le_iff]
    refine or_congr Iff.rfl (exists_congr fun k => ?_)
    constructor
    · rintro ⟨h1, h2, h3, h4⟩; exact ⟨h1, h2, h3, (hrec k h1).mp h4⟩
    · rintro ⟨h1, h2, h3, h4⟩; exact ⟨h1, h2, h3, (hrec k h1).mpr h4⟩
  exact le_antisymm ((hj _).mpr le_rfl) ((hj _).mp le_rfl)

/-! ### Borel, local good cores and the assembled core -/

/-- **SV-08.12 for the good cores.** Suppose the validity of a candidate core `A` at `(N, m, ω)` (its
SV-08.7 clauses) is a measurable event for every candidate with vertices in a fixed countable set `Q`,
and that on the record outcomes some valid candidate with vertices in `Q` exists. Then the first valid
candidate is a countably Borel choice `good N m`, valid on the record outcomes, and identical on two
outcomes whose validity tests agree. -/
theorem s08_borel_good_cores [MeasurableSpace Ω] {Q : Set (Space d)} (hQ : Q.Countable)
    (Valid : ℕ → ℕ → Ω → PolygonalTrace (Space d) → Prop)
    (hValid : ∀ N m A, A ∈ polygonalOn Q → MeasurableSet {ω | Valid N m ω A})
    (Rec : ℕ → ℕ → Set Ω)
    (hex : ∀ N m, ∀ ω ∈ Rec N m, ∃ A ∈ polygonalOn Q, Valid N m ω A) :
    ∃ good : ℕ → ℕ → Ω → PolygonalTrace (Space d),
      (∀ N m, CountablyBorel (good N m)) ∧
      (∀ N m ω, good N m ω ∈ polygonalOn Q) ∧
      (∀ N m, ∀ ω ∈ Rec N m, Valid N m ω (good N m ω)) ∧
      (∀ N m ω ω', (∀ A ∈ polygonalOn Q, Valid N m ω A ↔ Valid N m ω' A) →
        good N m ω = good N m ω') := by
  have hsel := fun N m => exists_countablyBorel_selection (countable_polygonalOn hQ)
    (empty_mem_polygonalOn Q) (Valid N m) (hValid N m)
  choose good hB hS hV hL using hsel
  exact ⟨good, hB, hS, fun N m ω hω => hV N m ω (hex N m ω hω), hL⟩

/-- **SV-08.12 → SV-08.13.** With Borel records, countably Borel good cores (at every depth) and a
countably Borel fallback core, the assembled core `𝒦_{N,L}` is countably Borel; and it is the same on
two outcomes with the same record memberships, good cores and fallback core. -/
theorem s08_assembled_core_borel_local [MeasurableSpace Ω] {E : ℕ → ℕ → Set Ω}
    (hE : ∀ N ℓ, MeasurableSet (E N ℓ)) {good : ℕ → ℕ → Ω → PolygonalTrace (Space d)}
    {fb : ℕ → ℕ → Ω → PolygonalTrace (Space d)} (hgood : ∀ N m, CountablyBorel (good N m))
    (hfb : ∀ N L, CountablyBorel (fb N L)) (N L : ℕ) :
    CountablyBorel (s08CommonCore N L (armFirstGoodDepth N L (E N)) (good N) (fb N L)) ∧
    ∀ ω ω', (∀ ℓ, ω ∈ E N ℓ ↔ ω' ∈ E N ℓ) → (∀ m, good N m ω = good N m ω') →
      fb N L ω = fb N L ω' →
      s08CommonCore N L (armFirstGoodDepth N L (E N)) (good N) (fb N L) ω =
        s08CommonCore N L (armFirstGoodDepth N L (E N)) (good N) (fb N L) ω' := by
  refine ⟨s08_commonCore_countablyBorel (measurable_armFirstGoodDepth N L (hE N))
    (fun m _ => hgood N m) (hfb N L), fun ω ω' hrec hg hf => ?_⟩
  have hM := armFirstGoodDepth_congr (N := N) (L := L) (E := E N) (fun ℓ _ => hrec ℓ)
  exact (s08_commonCore_congr (Z := fun _ _ => (0 : ℝ≥0∞)) (F := fun _ => 0) hM
    (fun m _ => hg m) hf (fun _ _ => rfl) rfl).1

end PositiveQMetric

#print axioms PositiveQMetric.countable_polygonalOn
#print axioms PositiveQMetric.exists_countablyBorel_selection
#print axioms PositiveQMetric.CountablyBorel.comp_nat
#print axioms PositiveQMetric.measurable_sSup_image
#print axioms PositiveQMetric.measurable_sInf_image
#print axioms PositiveQMetric.measurable_mass_field
#print axioms PositiveQMetric.armFirstGoodDepth_congr
#print axioms PositiveQMetric.s08_borel_good_cores
#print axioms PositiveQMetric.s08_assembled_core_borel_local
