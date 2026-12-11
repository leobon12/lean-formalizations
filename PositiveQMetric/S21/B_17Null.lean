import PositiveQMetric.S21.Counting

/-!
# SV-21.17: completed-measurable output events and the unpinned shifted count

Theorem 13.46, paper p. 97, text lines 5124–5132 (SV-21.17 of the blueprint, second paragraph):
"The local contracts may initially be only completed measurable. Choose Borel representatives
under the normalized field law; absolute continuity from R10 transfers the null modifications to
the shifted law." and "Pinning inserts a constant Weyl factor, but every event has normalized
distances/units and SV-21.7's scalar-invariant selector, so it is unchanged."

The forward prover's `s21_gaussian_output_moment` needs Borel events and the shifted count in the
pinned representation `shiftNorm`. Here:

* `s21B_base_ae_eq`, `s21B_shift_ae_eq`: a `P.map h`-null-measurable event agrees `P`-a.s.
  with its Borel representative `toMeasurable (P.map h) A`, both at `h` and at every
  Cameron–Martin shift `shiftNorm h F` (mutual absolute continuity
  `HigherDimLQGMetric.map_shiftNorm_ac`, the library's R10);
* `s21B_gaussian_output_moment_nullMeasurable`: the SV-21.17 moment bound for events that are
  only null-measurable for the field law;
* `s21B_gaussian_output_moment_unpinned`: the same with the shifted count bound stated for the
  **unpinned** shifts `h + f_Z` (`addFun`), for events invariant under adding constants to the
  field (normalized distances and units).
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal

namespace PositiveQMetric

open HigherDimLQGMetric

/-- Null modifications under the field law are null under every Cameron–Martin shift. -/
theorem s21B_shift_ae_eq {d : ℕ} (hd : 2 ≤ d) {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (h : Ω → DistRd d) (hh : IsNormalizedLGF h P) (F : C(Space d, ℝ))
    {M : ℝ} (hF : IsCMBounded F M) {A A' : Set (DistRd d)} (hAA : A' =ᵐ[P.map h] A) :
    {ω | shiftNorm (h ω) F ∈ A'} =ᵐ[P] {ω | shiftNorm (h ω) F ∈ A} := by
  have hmShift : Measurable (fun ω => shiftNorm (h ω) F) :=
    (measurable_addConst_left _).comp ((measurable_addFun_left F).comp hh.1.measurable)
  have hac := (map_shiftNorm_ac hd hh F hF).1
  exact ae_eq_comp (μ := P) (f := fun ω => shiftNorm (h ω) F) (g := fun x => x ∈ A')
    (g' := fun x => x ∈ A) hmShift.aemeasurable (hac.ae_eq hAA)

/-- The unshifted version: preimages of a.e.-equal events agree a.s. -/
theorem s21B_base_ae_eq {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (h : Ω → DistRd d) (hmeas : Measurable h) {A A' : Set (DistRd d)}
    (hAA : A' =ᵐ[P.map h] A) :
    {ω | h ω ∈ A'} =ᵐ[P] {ω | h ω ∈ A} :=
  ae_eq_comp (μ := P) (f := h) (g := fun x => x ∈ A') (g' := fun x => x ∈ A)
    hmeas.aemeasurable hAA

open Classical in
/-- Finite counts of a.s.-equal events agree a.s. -/
theorem s21B_count_ae_eq {Ω ι : Type*} [MeasurableSpace Ω] (P : Measure Ω) (S : Finset ι)
    (B B' : ι → Set Ω) (hB : ∀ i ∈ S, B' i =ᵐ[P] B i) :
    (fun ω => ((S.filter (fun i => ω ∈ B' i)).card : ℝ)) =ᵐ[P]
      (fun ω => ((S.filter (fun i => ω ∈ B i)).card : ℝ)) := by
  have hall : ∀ᵐ ω ∂P, ∀ i ∈ S, (ω ∈ B' i ↔ ω ∈ B i) := by
    rw [eventually_all_finset]
    intro i hi
    filter_upwards [hB i hi] with ω hω
    exact Iff.of_eq hω
  filter_upwards [hall] with ω hω
  congr 2
  exact Finset.filter_congr fun i hi => hω i hi

open Classical in
/-- **SV-21.17 for completed-measurable events.** The moment bound of
`s21_gaussian_output_moment` holds for output events that are only null-measurable for the
normalized field law; the shifted count bound is required for the events themselves. -/
theorem s21B_gaussian_output_moment_nullMeasurable {d : ℕ} (hd : 2 ≤ d)
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (h : Ω → DistRd d) (hh : IsNormalizedLGF h P)
    {ι : Type*} (S : Finset ι) (A : ι → Set (DistRd d))
    (hA : ∀ i, NullMeasurableSet (A i) (P.map h)) (F : ι → C(Space d, ℝ))
    {M α H K q ε κ₂ θ₀ : ℝ} {m k : ℕ}
    (hF : ∀ i, IsCMBounded (F i) M)
    (hα0 : 0 < α) (hα1 : α < 1) (hH : 1 ≤ H) (hK : 0 ≤ K)
    (hq : 0 < q) (hq1 : q ≤ 1) (hε : 0 < ε)
    (hκ : 0 ≤ κ₂) (hθ : 0 ≤ θ₀) (hmk : m ≤ k) (hunit : q ≤ ε ^ θ₀)
    (hcard : (S.card : ℝ) ≤ (H * ε ^ (-2 * (d : ℝ))) ^ m)
    (hshift : ∀ᵐ ω ∂P,
      ((S.filter (fun i => shiftNorm (h ω) (F i) ∈ A i)).card : ℝ) ≤
        K * q ^ (-((m : ℝ) - ⌈κ₂ * m⌉₊))) :
    Integrable (fun ω => ((S.filter (fun i => h ω ∈ A i)).card : ℝ)) P ∧
      q ^ m * (∫ ω, ((S.filter (fun i => h ω ∈ A i)).card : ℝ) ∂P) ≤
        (Real.exp (α / (2 * (1 - α)) * M ^ 2) *
          H ^ ((k : ℝ) * (1 - α)) * K ^ α) *
          ε ^ ((α * κ₂ * θ₀ - 2 * (d : ℝ) * (1 - α)) * (m : ℝ)) := by
  set A' : ι → Set (DistRd d) := fun i => toMeasurable (P.map h) (A i) with hA'_def
  have hA'm : ∀ i, MeasurableSet (A' i) := fun i => measurableSet_toMeasurable _ _
  have hAA : ∀ i, A' i =ᵐ[P.map h] A i := fun i => (hA i).toMeasurable_ae_eq
  have hbase := s21B_count_ae_eq P S (fun i => {ω | h ω ∈ A i}) (fun i => {ω | h ω ∈ A' i})
    (fun i _ => s21B_base_ae_eq P h hh.1.measurable (hAA i))
  have hshiftc := s21B_count_ae_eq P S (fun i => {ω | shiftNorm (h ω) (F i) ∈ A i})
    (fun i => {ω | shiftNorm (h ω) (F i) ∈ A' i})
    (fun i _ => s21B_shift_ae_eq hd P h hh (F i) (hF i) (hAA i))
  have hshift' : ∀ᵐ ω ∂P,
      ((S.filter (fun i => shiftNorm (h ω) (F i) ∈ A' i)).card : ℝ) ≤
        K * q ^ (-((m : ℝ) - ⌈κ₂ * m⌉₊)) := by
    filter_upwards [hshift, hshiftc] with ω hω hc
    exact hc.le.trans hω
  obtain ⟨hint, hbound⟩ := s21_gaussian_output_moment hd P h hh S A' hA'm F hF hα0 hα1 hH hK
    hq hq1 hε hκ hθ hmk hunit hcard hshift'
  have hbase' : (fun ω => ((S.filter (fun i => h ω ∈ A' i)).card : ℝ)) =ᵐ[P]
      (fun ω => ((S.filter (fun i => h ω ∈ A i)).card : ℝ)) := by
    filter_upwards [hbase] with ω hω
    exact hω
  refine ⟨hint.congr hbase', ?_⟩
  rw [← integral_congr_ae hbase']
  exact hbound

open Classical in
/-- **SV-21.17, unpinned form.** For output events invariant under adding constants to the field
(normalized distances and units; pinning inserts only a constant Weyl factor), the shifted count
bound may be stated for the unpinned shifts `h + f_Z`. -/
theorem s21B_gaussian_output_moment_unpinned {d : ℕ} (hd : 2 ≤ d)
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (h : Ω → DistRd d) (hh : IsNormalizedLGF h P)
    {ι : Type*} (S : Finset ι) (A : ι → Set (DistRd d))
    (hA : ∀ i, NullMeasurableSet (A i) (P.map h))
    (hinv : ∀ i (g : DistRd d) (c : ℝ), addConst g c ∈ A i ↔ g ∈ A i)
    (F : ι → C(Space d, ℝ))
    {M α H K q ε κ₂ θ₀ : ℝ} {m k : ℕ}
    (hF : ∀ i, IsCMBounded (F i) M)
    (hα0 : 0 < α) (hα1 : α < 1) (hH : 1 ≤ H) (hK : 0 ≤ K)
    (hq : 0 < q) (hq1 : q ≤ 1) (hε : 0 < ε)
    (hκ : 0 ≤ κ₂) (hθ : 0 ≤ θ₀) (hmk : m ≤ k) (hunit : q ≤ ε ^ θ₀)
    (hcard : (S.card : ℝ) ≤ (H * ε ^ (-2 * (d : ℝ))) ^ m)
    (hshift : ∀ᵐ ω ∂P,
      ((S.filter (fun i => addFun (h ω) (F i) ∈ A i)).card : ℝ) ≤
        K * q ^ (-((m : ℝ) - ⌈κ₂ * m⌉₊))) :
    Integrable (fun ω => ((S.filter (fun i => h ω ∈ A i)).card : ℝ)) P ∧
      q ^ m * (∫ ω, ((S.filter (fun i => h ω ∈ A i)).card : ℝ) ∂P) ≤
        (Real.exp (α / (2 * (1 - α)) * M ^ 2) *
          H ^ ((k : ℝ) * (1 - α)) * K ^ α) *
          ε ^ ((α * κ₂ * θ₀ - 2 * (d : ℝ) * (1 - α)) * (m : ℝ)) := by
  refine s21B_gaussian_output_moment_nullMeasurable hd P h hh S A hA F hF hα0 hα1 hH hK hq
    hq1 hε hκ hθ hmk hunit hcard ?_
  filter_upwards [hshift] with ω hω
  have hfilt : S.filter (fun i => shiftNorm (h ω) (F i) ∈ A i) =
      S.filter (fun i => addFun (h ω) (F i) ∈ A i) :=
    Finset.filter_congr fun i _ => hinv i _ _
  rw [hfilt]
  exact hω

end PositiveQMetric

#print axioms PositiveQMetric.s21B_shift_ae_eq
#print axioms PositiveQMetric.s21B_base_ae_eq
#print axioms PositiveQMetric.s21B_count_ae_eq
#print axioms PositiveQMetric.s21B_gaussian_output_moment_nullMeasurable
#print axioms PositiveQMetric.s21B_gaussian_output_moment_unpinned
