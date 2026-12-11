import PositiveQMetric.S08.Arclength
import PositiveQMetric.S08.Charging
import PositiveQMetric.Field.WhiteNoise
import HigherDimLQGMetric.DGZ.Crossing

/-!
# Charge actual metric lengths of completed shell subpaths

SV-08.2, Lemma 8.1, paper text lines 1665–1672.
The generic bounded-overlap integral is instantiated with the constructed
arclength measure of the original arm. A single selected piece per cell
counts repeated traversals correctly. First exit and last entry into
cubical shells are reused from the library.
-/

noncomputable section
open Set MeasureTheory
open HigherDimLFPP.DGZ HigherDimLQGMetric.DGZ
open scoped ENNReal

namespace PositiveQMetric

/-- The exact metric-length version of the charging API. -/
theorem sum_completedShellCharges_metric_le {X ι : Type*} [Fintype ι]
    (D : ExtMetric X) (P : ℝ → X) {a b : ℝ} (hP : D.IsCurve P a b)
    (hL : D.len P a b ≠ ⊤) (s t : ι → ℝ)
    (hs : ∀ i, s i ∈ Icc a b) (ht : ∀ i, t i ∈ Icc a b)
    (hst : ∀ i, s i ≤ t i) (support : ι → Set X)
    (hpiece : ∀ i, MapsTo P (Ioc (s i) (t i)) (support i))
    (charge : ι → ℝ≥0∞) (hcharge : ∀ i, charge i ≤ D.len P (s i) (t i))
    (J : ℕ) (hmult : ∀ x, (∑ i, (support i).indicator (fun _ => (1 : ℝ≥0∞)) x) ≤ J) :
    ∑ i, charge i ≤ (J : ℝ≥0∞) * D.len P a b := by
  let arclength := curveArclengthMeasure (D.pt ∘ P) hP.1 hP.2 hL
  have hp (i : ι) : arclength (Ioc (s i) (t i)) = D.len P (s i) (t i) :=
    curveArclengthMeasure_Ioc (D.pt ∘ P) hP.1 hP.2 hL (hs i) (ht i) (hst i)
  have htot : arclength univ = D.len P a b :=
    curveArclengthMeasure_univ (D.pt ∘ P) hP.1 hP.2 hL
  have hbound := sum_completedShellCharges_le_of_support arclength P
    (fun i => Ioc (s i) (t i)) support (fun _ => measurableSet_Ioc)
    charge J (fun i => by rw [hp]; exact hcharge i) hpiece hmult
  rw [htot] at hbound
  exact hbound

/-- Starting from one witnessing contact per visited cell, construct completed
shell pieces and charge their actual lengths. All supports are the original
spatial cubes, so this is a universal deterministic statement about the arm. -/
theorem sum_shellCharges_of_contacts_le {d : ℕ} {ι : Type*} [Fintype ι]
    (D : ExtMetric (Space d)) (P : ℝ → Space d)
    (hmetric : D.IsCurve P 0 1) (hL : D.len P 0 1 ≠ ⊤)
    (hP : ContinuousOn P (Icc 0 1))
    (center : ι → Space d) (inner outer contact : ι → ℝ)
    (hr : ∀ i, inner i < outer i)
    (hcontactTime : ∀ i, contact i ∈ Icc (0 : ℝ) 1)
    (hcontact : ∀ i, P (contact i) ∈ cbox (center i) (inner i))
    (hend : ∀ i, P 1 ∉ obox (center i) (outer i))
    (charge : ι → ℝ≥0∞)
    (hlower : ∀ i s t, 0 ≤ s → s < t → t ≤ 1 →
      P s ∈ cbox (center i) (inner i) \ obox (center i) (inner i) →
      P t ∈ cbox (center i) (outer i) \ obox (center i) (outer i) →
      (∀ u ∈ Icc s t,
        P u ∈ cbox (center i) (outer i) \ obox (center i) (inner i)) →
      charge i ≤ D.len P s t)
    (J : ℕ) (hmult : ∀ x,
      (∑ i, (cbox (center i) (outer i)).indicator (fun _ => (1 : ℝ≥0∞)) x) ≤ J) :
    ∑ i, charge i ≤ (J : ℝ≥0∞) * D.len P 0 1 := by
  have hex (i : ι) := (isShellPair_box (center i) (hr i)).exists_crossing_of_le
    (hcontactTime i).2
    (hP.mono (Icc_subset_Icc (hcontactTime i).1 le_rfl)) (hcontact i) (hend i)
  choose s t h using hex
  have hs0 (i : ι) : 0 ≤ s i := (hcontactTime i).1.trans (h i).1
  have hst (i : ι) : s i < t i := (h i).2.1
  have ht1 (i : ι) : t i ≤ 1 := (h i).2.2.1
  apply sum_completedShellCharges_metric_le D P hmetric hL s t
    (fun i => ⟨hs0 i, (hst i).le.trans (ht1 i)⟩)
    (fun i => ⟨(hs0 i).trans (hst i).le, ht1 i⟩) (fun i => (hst i).le)
    (fun i => cbox (center i) (outer i))
    (fun i u hu => ((h i).2.2.2.2.2.1 u (Ioc_subset_Icc_self hu)).1)
    charge (fun i => ?_) J hmult
  exact hlower i (s i) (t i) (hs0 i) (hst i) (ht1 i)
    (h i).2.2.2.1 (h i).2.2.2.2.1 (h i).2.2.2.2.2.1

end PositiveQMetric

#print axioms PositiveQMetric.sum_completedShellCharges_metric_le
#print axioms PositiveQMetric.sum_shellCharges_of_contacts_le
