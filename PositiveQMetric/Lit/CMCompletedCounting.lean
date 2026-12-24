import PositiveQMetric.Lit.CMCounting

/-!
# Gaussian counting for events in the completed field sigma-algebra

The universally measurable working events in Lemma 13.26 are admissible in
the counting arguments of Propositions 13.31 and 13.45.
-/

set_option autoImplicit false

noncomputable section

open MeasureTheory
open HigherDimLFPP (Rd)
open HigherDimLQGMetric

namespace PositiveQMetric.Lit

open Classical in
/-- The finite-class CM bound also holds for completed events. A common Borel
version for each event works under its original and shifted law. -/
theorem cameronMartin_completed_counting_of_bound {d : ℕ} (hd : 2 ≤ d)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {h : Ω → DistRd d} (hh : IsNormalizedLGF h P)
    {ι : Type*} (S : Finset ι) (A : ι → Set (DistRd d))
    (hA : ∀ i, NullMeasurableSet (A i) (P.map h)) (F : ι → C(Rd d, ℝ))
    {C : ℝ} (hF : ∀ i, IsCMBounded (F i) C)
    {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) {K : ℝ} (hK : 0 ≤ K)
    (hcount : ∀ᵐ ω ∂P,
      ((S.filter (fun i => shiftNorm (h ω) (F i) ∈ A i)).card : ℝ) ≤ K) :
    ∑ i ∈ S, P.real {ω | h ω ∈ A i} ≤
      Real.exp (α * C ^ 2 / (2 * (1 - α))) *
        (S.card : ℝ) ^ (1 - α) * K ^ α := by
  classical
  let B : ι → Set (DistRd d) := fun i => toMeasurable (P.map h) (A i)
  have hB : ∀ i, MeasurableSet (B i) := fun _ => measurableSet_toMeasurable _ _
  have heq (i : ι) : A i =ᵐ[P.map h] B i := (hA i).toMeasurable_ae_eq.symm
  have hbase (i : ι) : P.real {ω | h ω ∈ A i} = P.real {ω | h ω ∈ B i} := by
    unfold Measure.real
    congr 1
    change P (h ⁻¹' A i) = P (h ⁻¹' B i)
    rw [← Measure.map_apply₀ hh.1.measurable.aemeasurable (hA i),
      ← Measure.map_apply hh.1.measurable (hB i)]
    exact measure_congr (heq i)
  have hshift (i : ι) : ∀ᵐ ω ∂P,
      (shiftNorm (h ω) (F i) ∈ A i ↔ shiftNorm (h ω) (F i) ∈ B i) := by
    have hac := (map_shiftNorm_ac hd hh (F i) (hF i)).1
    have hmShift : Measurable (fun ω => shiftNorm (h ω) (F i)) :=
      (measurable_addConst_left _).comp
        ((measurable_addFun_left (F i)).comp hh.1.measurable)
    have he := ae_of_ae_map hmShift.aemeasurable (hac.ae_eq (heq i))
    filter_upwards [he] with ω hω
    exact iff_of_eq hω
  have hall : ∀ᵐ ω ∂P, ∀ i ∈ S,
      (shiftNorm (h ω) (F i) ∈ A i ↔ shiftNorm (h ω) (F i) ∈ B i) :=
    (ae_ball_iff S.countable_toSet).2 (fun i _ => hshift i)
  have hcountB : ∀ᵐ ω ∂P,
      ((S.filter (fun i => shiftNorm (h ω) (F i) ∈ B i)).card : ℝ) ≤ K := by
    filter_upwards [hall, hcount] with ω hω hc
    have hfilter : S.filter (fun i => shiftNorm (h ω) (F i) ∈ B i) =
        S.filter (fun i => shiftNorm (h ω) (F i) ∈ A i) :=
      Finset.filter_congr (fun i hi => (hω i hi).symm)
    rwa [hfilter]
  calc
    ∑ i ∈ S, P.real {ω | h ω ∈ A i} = ∑ i ∈ S, P.real {ω | h ω ∈ B i} :=
      Finset.sum_congr rfl (fun i _ => hbase i)
    _ ≤ _ := cameronMartin_counting_of_bound hd hh S B hB F hF hα0 hα1 hK hcountB

end PositiveQMetric.Lit
