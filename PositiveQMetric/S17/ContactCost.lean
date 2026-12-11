import PositiveQMetric.S15.GermAccess

/-!
# SV-17.10: the finite annular contact-cost computation

Lemma 13.23, paper p. 72, text lines 3811–3844. The two crossing-arm masses
are charged together before applying the pigeonhole principle; the reference
contribution is not dropped. Every connection below is an actual path in the
closed exterior intersected with its open data buffer.
-/

set_option autoImplicit false
noncomputable section

open Set
open LQGMetric.MetricGeometry
open scoped ENNReal

namespace PositiveQMetric.S17

/-- SV-17.10: a finite collection of disjoint successful annuli gives an
actual exterior path of cost below `η/4` from its literal path witnesses.
`mass` is the sum of the two crossing-arm lengths for each annulus. -/
theorem finite_annular_contact_cost {X : Type*} (E : ExtMetric X)
    {N : ℕ} (hN : 0 < N) {F U : Set X} {x y : X}
    {δ C0 total η : ℝ} (hδ : 0 ≤ δ) (hC0 : 0 ≤ C0)
    (mass : Fin N → ℝ) (hmass : ∀ i, 0 ≤ mass i)
    (hsum : ∑ i, mass i ≤ total)
    (referencePoint armPoint : Fin N → X)
    (reference : ∀ i, Path (E.pt x) (E.pt (referencePoint i)))
    (connector : ∀ i, Path (E.pt (referencePoint i)) (E.pt (armPoint i)))
    (terminal : ∀ i, Path (E.pt (armPoint i)) (E.pt y))
    (href_in : ∀ i t, reference i t ∈ E.pt '' (F ∩ U))
    (hcon_in : ∀ i t, connector i t ∈ E.pt '' (F ∩ U))
    (hterm_in : ∀ i t, terminal i t ∈ E.pt '' (F ∩ U))
    (href_len : ∀ i, pathLength (reference i) ≤ ENNReal.ofReal δ)
    (hcon_len : ∀ i, pathLength (connector i) ≤ ENNReal.ofReal (C0 * mass i))
    (hterm_len : ∀ i, pathLength (terminal i) ≤ ENNReal.ofReal δ)
    (hreserve : 2 * δ + C0 * total / N < η / 4) :
    ∃ γ : Path (E.pt x) (E.pt y),
      (∀ t, γ t ∈ E.pt '' (F ∩ U)) ∧ pathLength γ < ENNReal.ofReal (η / 4) := by
  obtain ⟨i, hi⟩ := S15.exists_arm_le_average hN mass hsum
  let γ := ((reference i).trans (connector i)).trans (terminal i)
  have hfirst : ∀ t, ((reference i).trans (connector i)) t ∈ E.pt '' (F ∩ U) := by
    intro t
    rw [Path.trans_apply]
    split_ifs
    · exact href_in i _
    · exact hcon_in i _
  have hγin : ∀ t, γ t ∈ E.pt '' (F ∩ U) := by
    intro t
    change (((reference i).trans (connector i)).trans (terminal i)) t ∈ _
    rw [Path.trans_apply]
    split_ifs
    · exact hfirst _
    · exact hterm_in i _
  have htotal : 0 ≤ total := (Finset.sum_nonneg (fun i _ => hmass i)).trans hsum
  have hnum : δ + C0 * mass i + δ ≤ 2 * δ + C0 * total / N := by
    have hm := mul_le_mul_of_nonneg_left hi hC0
    rw [← mul_div_assoc] at hm
    linarith
  have hlen : pathLength γ ≤ ENNReal.ofReal (2 * δ + C0 * total / N) := by
    change pathLength (((reference i).trans (connector i)).trans (terminal i)) ≤ _
    rw [pathLength_trans, pathLength_trans]
    calc
      pathLength (reference i) + pathLength (connector i) + pathLength (terminal i)
          ≤ ENNReal.ofReal δ + ENNReal.ofReal (C0 * mass i) + ENNReal.ofReal δ :=
        add_le_add (add_le_add (href_len i) (hcon_len i)) (hterm_len i)
      _ = ENNReal.ofReal (δ + C0 * mass i + δ) := by
        rw [ENNReal.ofReal_add (add_nonneg hδ (mul_nonneg hC0 (hmass i))) hδ,
          ENNReal.ofReal_add hδ (mul_nonneg hC0 (hmass i))]
      _ ≤ ENNReal.ofReal (2 * δ + C0 * total / N) := ENNReal.ofReal_le_ofReal hnum
  have hbudget : 0 < η / 4 :=
    (show 0 ≤ 2 * δ + C0 * total / N by positivity).trans_lt hreserve
  exact ⟨γ, hγin, hlen.trans_lt ((ENNReal.ofReal_lt_ofReal_iff hbudget).mpr hreserve)⟩

end PositiveQMetric.S17

#print axioms PositiveQMetric.S17.finite_annular_contact_cost
