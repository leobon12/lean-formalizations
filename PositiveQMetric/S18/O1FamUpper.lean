import PositiveQMetric.S18.O1CertSScale
import PositiveQMetric.S01.T15ConvA15

/-!
# O1-Fam, part 2: a uniform-in-scale upper tail at fixed label points

**What this file proves (no hypothesis beyond `0 < Q p`, a canonical `E` and its rescaling profile `c`).**
For every label radius `L` and failure `q > 0` there is `M > 0` such that for every physical radius `r > 0`, every
centre `z` and every pair of label points `u, v` with `‖u‖, ‖v‖ ≤ L`, outside probability `q`,
`E(z + r u, z + r v) ≤ M · s_r(z)` (`s_r(z) = c(r) e^{ξ h_r(z)}`, `i11RawUnit`).

This is the upper half of the "uniform construction estimates" of Lemma 13.28 at fixed label points (the upper
route and network budgets `L_T` are finite sums of such distances between recorded rational points), uniform in
the level and the centre.

Route: the rescaling identity of `I11RescalingProfile` at the origin turns `E` at radius `r` into a canonical rule
`E'_r` on a field of the same law (`s19_map_normalizedDilation`); the canonical upper tail is uniform over all
canonical rules (`canonicalPointUpperTail_of_xferA15`, Theorem 11.1(3) and Fatou; `XferS11InputsA` holds under
`0 < Q p`, `s21sq_xferA_of_pos`); the translation identity of canonical rules (`tl_canonical_shift`) and the
sphere-average shift (`tl_ae_sphereAvg_shift`) move the centre.
-/

set_option autoImplicit false
noncomputable section
open Set MeasureTheory Filter Topology
open scoped ENNReal NNReal

namespace PositiveQMetric

open Assembly Interfaces HigherDimLQGMetric

/-- **The upper event at `(r, z)` for the label points `u, v`**: `E(z + r u, z + r v) ≤ M · s_r(z)`. -/
def o1famUpEvent (p : Parameters) (E : Rule p) (c : ℝ → ℝ) (M r : ℝ) (z u v : Space p.d) :
    Set (Distribution p.d) :=
  {h | i11Metric E h (z + r • u, z + r • v) ≤ ENNReal.ofReal (M * i11RawUnit p c r z h)}

/-- **At the origin**: the canonical upper tail transported by the rescaling identity. -/
theorem o1fam_upperTail_zero (p : Parameters) (hQ : 0 < Q p) {E : Rule p} {c : ℝ → ℝ}
    (hc : I11RescalingProfile p E c) (L : ℝ) {q : ℝ} (hq : 0 < q) :
    ∃ M : ℝ, 0 < M ∧ ∀ r : ℝ, 0 < r → ∀ u v : Space p.d, ‖u‖ ≤ L → ‖v‖ ≤ L →
      i11Law p (o1famUpEvent p E c M r 0 u v)ᶜ ≤ ENNReal.ofReal q := by
  obtain ⟨M, hM, hunif⟩ :=
    S15.canonicalPointUpperTail_of_xferA15 (s21sq_xferA_of_pos p hQ) L q hq
  refine ⟨M, hM, fun r hr u v hu hv => ?_⟩
  obtain ⟨hcr, E', hE'c, -, hid⟩ := hc r hr
  have hTm := s19_measurable_normalizedDilation p r
  calc i11Law p (o1famUpEvent p E c M r 0 u v)ᶜ
      ≤ i11Law p (s19NormalizedDilation p r ⁻¹' {g | ENNReal.ofReal M < E' g (u, v)}) := by
        refine measure_mono_ae (hid.mono fun h hh hbad => ?_)
        simp only [o1famUpEvent, mem_compl_iff, mem_ofPred_eq, not_le] at hbad
        simp only [mem_preimage, mem_ofPred_eq]
        have hxy := hh u v
        rw [zero_add, zero_add] at hbad
        change ENNReal.ofReal (M * i11RawUnit p c r 0 h) < E h (r • u, r • v) at hbad
        rw [hxy, i11RawUnit,
          show M * (c r * Real.exp (p.ξ.1 * HigherDimLQGMetric.sphereAvg h r 0)) =
            c r * (Real.exp (p.ξ.1 * HigherDimLQGMetric.sphereAvg h r 0) * M) by ring,
          ENNReal.ofReal_mul hcr.le, ENNReal.ofReal_mul (Real.exp_pos _).le] at hbad
        have hc0 : ENNReal.ofReal (c r) ≠ 0 := by simpa using hcr
        have he0 : ENNReal.ofReal (Real.exp (p.ξ.1 * HigherDimLQGMetric.sphereAvg h r 0)) ≠ 0 := by
          simpa using Real.exp_pos _
        have h1 := (ENNReal.mul_lt_mul_iff_right hc0 ENNReal.ofReal_ne_top).mp hbad
        exact (ENNReal.mul_lt_mul_iff_right he0 ENNReal.ofReal_ne_top).mp h1
    _ ≤ (i11Law p).map (s19NormalizedDilation p r) {g | ENNReal.ofReal M < E' g (u, v)} :=
        Measure.le_map_apply hTm.aemeasurable _
    _ = i11Law p {g | ENNReal.ofReal M < E' g (u, v)} := by
        rw [s19_map_normalizedDilation p hr]
    _ ≤ ENNReal.ofReal q := hunif E' hE'c u v hu hv

/-- **One translation step for the upper event**: its failure probability at centre `z` is at most the one at the
origin. -/
theorem o1fam_upEvent_shift (p : Parameters) {E : Rule p} (hE : Canonical p E) (c : ℝ → ℝ)
    (M : ℝ) {r : ℝ} (hr : 0 < r) (z u v : Space p.d) :
    i11Law p (o1famUpEvent p E c M r z u v)ᶜ ≤ i11Law p (o1famUpEvent p E c M r 0 u v)ᶜ := by
  have hsub : ∀ᵐ h ∂i11Law p, h ∈ (o1famUpEvent p E c M r z u v)ᶜ →
      h ∈ tlShift z ⁻¹' (o1famUpEvent p E c M r 0 u v)ᶜ := by
    filter_upwards [tl_canonical_shift p hE z, tl_ae_sphereAvg_shift p z z hr] with h hEh hu
    set l := Real.exp (p.ξ.1 * HigherDimLQGMetric.sphereAvg h 1 z) with hl
    have hl0 : 0 < l := Real.exp_pos _
    have hunit : i11RawUnit p c r z h = l * i11RawUnit p c r 0 (tlShift z h) := by
      unfold i11RawUnit
      rw [hu, sub_self, mul_add, Real.exp_add]
      ring
    simp only [o1famUpEvent, mem_compl_iff, mem_preimage, mem_ofPred_eq, not_le]
    intro hbad
    have hExy := hEh (r • u) (r • v)
    rw [show r • u + z = z + r • u by abel, show r • v + z = z + r • v by abel] at hExy
    change ENNReal.ofReal (M * i11RawUnit p c r z h) < E h (z + r • u, z + r • v) at hbad
    rw [hExy, hunit, show M * (l * i11RawUnit p c r 0 (tlShift z h)) =
      l * (M * i11RawUnit p c r 0 (tlShift z h)) by ring, ENNReal.ofReal_mul hl0.le] at hbad
    have hl0' : ENNReal.ofReal l ≠ 0 := by simpa using hl0
    have h1 := (ENNReal.mul_lt_mul_iff_right hl0' ENNReal.ofReal_ne_top).mp hbad
    change ENNReal.ofReal (M * i11RawUnit p c r 0 (tlShift z h)) < E (tlShift z h) (0 + r • u, 0 + r • v)
    rw [zero_add, zero_add]
    exact h1
  calc i11Law p (o1famUpEvent p E c M r z u v)ᶜ
      ≤ i11Law p (tlShift z ⁻¹' (o1famUpEvent p E c M r 0 u v)ᶜ) := measure_mono_ae hsub
    _ ≤ (i11Law p).map (tlShift z) (o1famUpEvent p E c M r 0 u v)ᶜ :=
        Measure.le_map_apply (tl_measurable_shift z).aemeasurable _
    _ = i11Law p (o1famUpEvent p E c M r 0 u v)ᶜ := by rw [tl_map_shift p z]

/-- **O1-Fam, uniform upper tail (the `L_T` / upper-route budget tail at fixed label points, uniform in the level
and the centre).** For every `L` and `q > 0` there is `M > 0` such that at every radius `r > 0`, every centre `z`
and all label points `‖u‖, ‖v‖ ≤ L`, outside probability `q`, `E(z + r u, z + r v) ≤ M · s_r(z)`. -/
theorem o1fam_upperTail (p : Parameters) (hQ : 0 < Q p) {E : Rule p} (hE : Canonical p E)
    {c : ℝ → ℝ} (hc : I11RescalingProfile p E c) (L : ℝ) {q : ℝ} (hq : 0 < q) :
    ∃ M : ℝ, 0 < M ∧ ∀ r : ℝ, 0 < r → ∀ z u v : Space p.d, ‖u‖ ≤ L → ‖v‖ ≤ L →
      i11Law p (o1famUpEvent p E c M r z u v)ᶜ ≤ ENNReal.ofReal q := by
  obtain ⟨M, hM, h0⟩ := o1fam_upperTail_zero p hQ hc L hq
  exact ⟨M, hM, fun r hr z u v hu hv =>
    (o1fam_upEvent_shift p hE c M hr z u v).trans (h0 r hr u v hu hv)⟩

end PositiveQMetric

#print axioms PositiveQMetric.o1fam_upperTail_zero
#print axioms PositiveQMetric.o1fam_upEvent_shift
#print axioms PositiveQMetric.o1fam_upperTail
