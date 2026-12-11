import PositiveQMetric.S13.B_Inputs
import PositiveQMetric.S13.B_14
import PositiveQMetric.S13.B_15
import PositiveQMetric.S13.B_16
import PositiveQMetric.S13.Lemma13_1

/-!
# SV-13.17: conditional final assembly of Lemmas 13.1 and 13.2

Paper text lines 2787–2853 (PDF pp. 52–53). This backwards assembly retains
all unfinished predecessor statements explicitly. It is not a proof that an
arbitrary strong assignment satisfies these inputs.
-/

set_option autoImplicit false
noncomputable section
open Set MeasureTheory
open scoped ENNReal

namespace PositiveQMetric.S13

/-- SV-13.17: retain all geometry and both moment families, with the same
positive deterministic Hölder exponent and a simultaneous compact-set event. -/
theorem lemmas13_1_13_2_of_inputs {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (D : Distribution d → LSCMetric (Space d))
    (h : Ω → Distribution d) (fine : Scale → Ω → Distribution d)
    (ξ Q a b : ℝ)
    (h11 : SV13_11Input P (fun ω => D (h ω)) h)
    (h15 : SV13_15Input P D h fine ξ Q a b)
    (h16 : SV13_16Input P (fun ω => D (h ω))) :
    SV13_11Input P (fun ω => D (h ω)) h ∧
    (∀ p : ℝ, 0 < p → ∃ C : ℝ≥0∞, C < ⊤ ∧
      ∀ r : Scale, ∀ z : Space d,
        ∫⁻ ω, (ENNReal.ofReal (crossingUnit ξ Q (h ω) r z) /
          cross (D (h ω)).toExtMetric z (a * r.1) (b * r.1)) ^ p ∂P ≤ C) ∧
    (∀ p : ℝ, 0 < p → ∃ C : ℝ≥0∞, C < ⊤ ∧
      ∀ s : Scale, ∀ z : Space d,
        ∫⁻ ω, (ENNReal.ofReal (s.1 ^ (ξ * Q)) /
          cross (D (fine s ω)).toExtMetric z (a * s.1) (b * s.1)) ^ p ∂P ≤ C) ∧
    ∃ α : ℝ, 0 < α ∧ ∀ᵐ ω ∂P, ∀ K : Set (Space d), IsCompact K →
      ∃ C : ℝ, 0 < C ∧ ∀ x ∈ K, ∀ y ∈ K,
        ENNReal.ofReal ‖x - y‖ ≤ ENNReal.ofReal C * D (h ω) (x, y) ^ α :=
  ⟨h11, h15.1, h15.2, h16⟩

/-- SV-13.17: use the actual five strong clauses at arbitrary positive Q.
Lemma 13.1 and the base normalized crossing law are supplied by the forward
prover. Steps 14, 15 and 16 above are consumed inside this proof; the remaining
inputs belong to the earlier fine-field/good-shell and §2 providers. Every
annular template is included, and the Hölder conclusion has one event for all
compact sets. -/
theorem lemmas13_1_13_2_of_predecessors (p : Assembly.Parameters) (D : Assembly.Rule p)
    (hD : Assembly.PreStrong p D) {Q : ℝ} (hQ : 0 < Q)
    (hc : StrongCovarianceAt p Q D)
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (h : Ω → Distribution p.d) (hh : HigherDimLQGMetric.IsNormalizedLGF h P)
    (fine : Scale → Ω → Distribution p.d)
    (h12 : ∀ a b : ℝ, 0 < a → a < b → SV13_12LawInput P D fine p.ξ.1 Q a b)
    (h13 : ∀ a b : ℝ, 0 < a → a < b → ∃ g : ℕ → Ω → ℝ,
      SV13_13Input P (fun ω => cross (D (h ω)).toExtMetric 0 a b) p.d p.ξ.1 Q g ∧
        CoarseGaussianInput P g)
    (hsmooth : ∀ a b : ℝ, 0 < a → a < b → ∃ A : Ω → ℝ≥0∞,
      Lemma21SmoothInput P A ∧ SV13_11FineComparisonInput P D h fine A a b) :
    SV13_11Input P (fun ω => D (h ω)) h ∧
    (∀ a b : ℝ, 0 < a → a < b → SV13_15Input P D h fine p.ξ.1 Q a b) ∧
    SV13_16Input P (fun ω => D (h ω)) := by
  have h11 := lemma13_1 p D hD hQ hc P h hh
  have h6 (a b : ℝ) : SV13_6LawInput P D h p.ξ.1 Q a b := by
    intro r z
    simpa only [crossingUnit, mul_comm] using
      normalized_cross_identDistrib p D hD Q P h hh r z a b
        (hc P h hh.1.isLGFPlusCont r z)
  have h15 (a b : ℝ) (ha : 0 < a) (hab : a < b) :
      SV13_15Input P D h fine p.ξ.1 Q a b := by
    obtain ⟨g, hgood, hgauss⟩ := h13 a b ha hab
    obtain ⟨A, hA, hcomp⟩ := hsmooth a b ha hab
    exact inverseMoments_of_lowerTail_and_scale_inputs P D h fine p.ξ.1 Q a b A
      (lowerTail_of_goodShell_and_coarse_inputs P _ p.d p.ξ.1 Q p.ξ.2 hQ g hgood hgauss)
      (h6 a b) (h12 a b ha hab) hA hcomp
  have hL := hD.length P h hh.1.isLGFPlusCont
  have hm (r : Scale) (z : Space p.d) :
      AEMeasurable (fun ω => cross (D (h ω)).toExtMetric z r.1 (2 * r.1)) P :=
    ((measurable_cross_rule p D hD.borel z r.1 (2 * r.1)).comp hh.1.measurable).aemeasurable
  exact ⟨h11, h15, inverseHolder_of_moment_and_geometry_inputs p.dimension
    P D h fine p.ξ.1 Q p.ξ.2 hQ hh hL hm h11 (h15 1 2 one_pos (by norm_num))⟩

/-- SV-13.16/17, the inverse Hölder clause of Lemma 13.2 with its explicit
deterministic exponent `(ξQ + ξ² + d + 2)⁻¹`, which depends only on `d, ξ, Q`.
For an arbitrary strong assignment at positive `Q`, it needs only the
SV-13.13 good-shell bound and the coarse Gaussian tail for the unit `(1,2)`
template: no fine-field law and no smooth comparison input. -/
theorem inverseHolder_explicit_of_predecessors (p : Assembly.Parameters) (D : Assembly.Rule p)
    (hD : Assembly.PreStrong p D) {Q : ℝ} (hQ : 0 < Q)
    (hc : StrongCovarianceAt p Q D)
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (h : Ω → Distribution p.d) (hh : HigherDimLQGMetric.IsNormalizedLGF h P)
    (h13 : ∃ g : ℕ → Ω → ℝ,
      SV13_13Input P (fun ω => cross (D (h ω)).toExtMetric 0 1 2) p.d p.ξ.1 Q g ∧
        CoarseGaussianInput P g) :
    ∀ᵐ ω ∂P, ∀ K : Set (Space p.d), IsCompact K →
      ∃ C : ℝ, 0 < C ∧ ∀ x ∈ K, ∀ y ∈ K,
        ENNReal.ofReal ‖x - y‖ ≤
          ENNReal.ofReal C * D (h ω) (x, y) ^ (p.ξ.1 * Q + p.ξ.1 ^ 2 + p.d + 2)⁻¹ := by
  obtain ⟨g, hgood, hgauss⟩ := h13
  have h6 : SV13_6LawInput P D h p.ξ.1 Q 1 2 := by
    intro r z
    simpa only [crossingUnit, mul_comm] using
      normalized_cross_identDistrib p D hD Q P h hh r z 1 2
        (hc P h hh.1.isLGFPlusCont r z)
  obtain ⟨C₂, hC₂, hsecond⟩ := baseInverseMoments_of_lowerTail P D h p.ξ.1 Q 1 2
    (lowerTail_of_goodShell_and_coarse_inputs P _ p.d p.ξ.1 Q p.ξ.2 hQ g hgood hgauss)
    h6 2 (by norm_num)
  have hm (r : Scale) (z : Space p.d) :
      AEMeasurable (fun ω => cross (D (h ω)).toExtMetric z r.1 (2 * r.1)) P :=
    ((measurable_cross_rule p D hD.borel z r.1 (2 * r.1)).comp hh.1.measurable).aemeasurable
  exact inverseHolder_explicit_of_secondMoment p.dimension P D h p.ξ.1 Q p.ξ.2 hQ hh
    (hD.length P h hh.1.isLGFPlusCont) hm (lemma13_1 p D hD hQ hc P h hh) hC₂ hsecond

end PositiveQMetric.S13

#print axioms PositiveQMetric.S13.lemmas13_1_13_2_of_inputs
#print axioms PositiveQMetric.S13.lemmas13_1_13_2_of_predecessors
#print axioms PositiveQMetric.S13.inverseHolder_explicit_of_predecessors
