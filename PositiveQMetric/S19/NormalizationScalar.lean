import PositiveQMetric.S19.ReferenceLaw
import PositiveQMetric.S01.Scaling
import SupercriticalLQGUniqueness.B2.Median.MedianTransfer

/-!
# SV-19.10 (scalar part): the median-one canonical rule is unique

Theorem 13.35, paper p. 87, text lines 4590–4592: "Its prelimit median is one;
Portmanteau makes one a limiting median. Lemma 13.34 then fixes the
deterministic multiple in Proposition 13.31."

Blueprint `SV-19.10`, first paragraph: "Couple any two canonical limits on the
same pinned field using their field-measurable versions. By 13.31 they are `E`
and `kE`, `k>0` deterministic. Actual internal distances scale by `k`, and
SV-19.9 gives median one to both. The no-gap law from SV-19.8 and R10 force
`k=1`."

`s19_normalized_canonical_unique` proves exactly this in the assembly
vocabulary: two canonical `PreStrong` rules that are both median-one normalized
(the conclusion SV-19.9 supplies) and whose reference law is regular (SV-19.8)
agree almost surely on all pairs. Proposition 13.31 enters as
`CanonicalRigidityStatement`. The convergence-in-probability part of SV-19.10
(graph limit + A.7) is not proved here.
-/

set_option autoImplicit false
noncomputable section
open Set MeasureTheory
open scoped ENNReal

namespace PositiveQMetric

open Assembly

/-- Actual internal distances scale with a deterministic positive multiplier. -/
theorem s19_internal_of_scalar {p : Parameters} (D E : MetricValue p) {c : ℝ} (hc : 0 < c)
    (h : ∀ x y, E (x, y) = ENNReal.ofReal c * D (x, y)) (U : Set (Space p.d))
    (x y : Space p.d) (hx : x ∈ U) (hy : y ∈ U) :
    internal E U x y = ENNReal.ofReal c * internal D U x y := by
  have hmetric : E.toExtMetric = D.toExtMetric.scale c hc := by
    apply ExtMetric.ext; rintro ⟨a, b⟩; exact h a b
  have := D.toExtMetric.internal_scale c hc U (⟨x, hx⟩, ⟨y, hy⟩)
  unfold ExtMetric.internal at this
  unfold internal
  rw [hmetric]
  exact this

/-- **SV-19.10, scalar fixing.** Two canonical `PreStrong` rules with median-one
normalization, one of them with a regular reference law, agree a.s. on all pairs. -/
theorem s19_normalized_canonical_unique (p : Parameters)
    (rig : CanonicalRigidityStatement p) (D E : Rule p)
    (hD : Canonical p D) (hDp : PreStrong p D) (hE : Canonical p E) (hEp : PreStrong p E)
    (hDn : Normalized D) (hEn : Normalized E) (hreg : ReferenceLawRegular D) :
    ∀ᵐ h ∂HigherDimLQGMetric.normLGFLaw p.d, ∀ x y, E h (x, y) = D h (x, y) := by
  have := s19_normLGFLaw_prob p
  obtain ⟨c, hc, hcE⟩ := rig D E hD hDp hE hEp
  have hc0 : ENNReal.ofReal c ≠ 0 := (ENNReal.ofReal_pos.mpr hc).ne'
  have hc0' : (ENNReal.ofReal c)⁻¹ ≠ 0 := ENNReal.inv_ne_zero.mpr ENNReal.ofReal_ne_top
  have hctop' : (ENNReal.ofReal c)⁻¹ ≠ ∞ := ENNReal.inv_ne_top.mpr hc0
  -- reference of `E` is `c` times reference of `D`
  have href : ∀ᵐ h ∂HigherDimLQGMetric.normLGFLaw p.d,
      reference E h = ENNReal.ofReal c * reference D h := by
    filter_upwards [hcE] with h hh
    exact s19_internal_of_scalar (D h) (E h) hc hh _ _ _
      (HigherDimLFPP.zero_mem_cube p.d) (HigherDimLFPP.e₁_mem_cube p.d)
  -- `1/c` is a median of `reference D`
  have hmedE : SupercriticalLQGUniqueness.IsMedian (HigherDimLQGMetric.normLGFLaw p.d)
      (fun h => ENNReal.ofReal c * reference D h) 1 := by
    obtain ⟨hm, h1, h2⟩ := hEn
    refine ⟨hm.congr href, ?_, ?_⟩
    · have hs : {h | ENNReal.ofReal c * reference D h ≤ 1}
          =ᵐ[HigherDimLQGMetric.normLGFLaw p.d] {h | reference E h ≤ 1} :=
        href.mono fun h hh => by simp only [mem_setOf_eq, hh]
      rw [measure_congr hs]; exact h1
    · have hs : {h | 1 ≤ ENNReal.ofReal c * reference D h}
          =ᵐ[HigherDimLQGMetric.normLGFLaw p.d] {h | 1 ≤ reference E h} :=
        href.mono fun h hh => by simp only [mem_setOf_eq, hh]
      rw [measure_congr hs]; exact h2
  have hmedD := SupercriticalLQGUniqueness.B2.Median.isMedian_mul _ _ _ _ hc0' hctop' hmedE
  have hsimp : (fun h => (ENNReal.ofReal c)⁻¹ * (ENNReal.ofReal c * reference D h)) =
      reference D := by
    funext h; rw [← mul_assoc, ENNReal.inv_mul_cancel hc0 ENNReal.ofReal_ne_top, one_mul]
  rw [hsimp, mul_one] at hmedD
  obtain ⟨m, -, huniq⟩ := hreg.2.2.2
  have h1 : (ENNReal.ofReal c)⁻¹ = 1 := (huniq _ hmedD).trans (huniq _ hDn).symm
  have hc1 : ENNReal.ofReal c = 1 := by
    rw [← inv_inv (ENNReal.ofReal c), h1, inv_one]
  filter_upwards [hcE] with h hh x y
  rw [hh x y, hc1, one_mul]

end PositiveQMetric

#print axioms PositiveQMetric.s19_internal_of_scalar
#print axioms PositiveQMetric.s19_normalized_canonical_unique
