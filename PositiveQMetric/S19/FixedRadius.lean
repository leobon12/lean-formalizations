import PositiveQMetric.S19.CubeEquality
import PositiveQMetric.S19.Rescaling
import PositiveQMetric.S19.ReferenceMeasurable

/-!
# SV-19.3: the fixed-radius shape-law upgrade of (13.32)

Lemma 13.32, paper p. 85, text lines 4530–4533: "The event (13.32) is invariant
under multiplying the metric by a scalar. Dilation invariance makes its
probability independent of `R`, so its almost-everywhere value one is its value
at every fixed radius."

Blueprint `SV-19.3`, second half: "Multiplying by a positive finite scalar
preserves the equality event. Pulling a metric back by dilation sends the
equality event at radius `R` to the event at radius one. Invariance of the shape
law therefore makes its probability constant on `R>0`; SV-19.2 says that
constant is one. This needs no independence between the random scalar and
metric shape."

The shape-law invariance is supplied by SV-19.4's pinned identity
`E_h(sx,sy)=k(s)e^{ξh_s(0)}E_{T_sh}(x,y)` (`s19_pinned_dilation_identity`) and
the exact law of `T_sh` (Lemma 2.1). The dilation transport of actual internal
distances is `s19_internal_dilate` (reusing
`LQGMetric.MetricGeometry.internalEDist_image_of_edist_eq`). No measurability of
the equality event is needed: a null set is pulled back through the
measure-preserving map `T_s` via its measurable hull.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory
open scoped ENNReal Pointwise
open HigherDimLFPP.DGZ (obox cbox obox_subset_cbox)

namespace PositiveQMetric

open Assembly

/-- Dilation of `ℝ^d` by a nonzero scalar, as an equivalence. -/
def s19DilationEquiv (d : ℕ) {s : ℝ} (hs : s ≠ 0) : Space d ≃ Space d where
  toFun x := s • x
  invFun x := s⁻¹ • x
  left_inv x := by simp [smul_smul, inv_mul_cancel₀ hs]
  right_inv x := by simp [smul_smul, mul_inv_cancel₀ hs]

theorem s19_smul_obox {d : ℕ} {s : ℝ} (hs : 0 < s) (R : ℝ) :
    s • obox (0 : Space d) R = obox 0 (s * R) := by
  ext z
  rw [Set.mem_smul_set_iff_inv_smul_mem₀ hs.ne']
  simp only [HigherDimLFPP.DGZ.obox, mem_setOf_eq]
  refine forall_congr' fun i => ?_
  simp only [PiLp.smul_apply, smul_eq_mul, PiLp.zero_apply, sub_zero, abs_mul, abs_inv,
    abs_of_pos hs]
  rw [inv_mul_lt_iff₀ hs]

theorem s19_smul_cbox {d : ℕ} {s : ℝ} (hs : 0 < s) (R : ℝ) :
    s • cbox (0 : Space d) R = cbox 0 (s * R) := by
  ext z
  rw [Set.mem_smul_set_iff_inv_smul_mem₀ hs.ne']
  simp only [HigherDimLFPP.DGZ.cbox, mem_setOf_eq]
  refine forall_congr' fun i => ?_
  simp only [PiLp.smul_apply, smul_eq_mul, PiLp.zero_apply, sub_zero, abs_mul, abs_inv,
    abs_of_pos hs]
  rw [inv_mul_le_iff₀ hs]

/-- Dilation transport of actual internal distances: if `m(sx,sy)=c·m'(x,y)`,
then the internal distance of `m` in `sU` is `c` times that of `m'` in `U`. -/
theorem s19_internal_dilate {d : ℕ} (m m' : ExtMetric (Space d)) {s c : ℝ}
    (hs : 0 < s) (hc : 0 < c)
    (h : ∀ x y, m (s • x, s • y) = ENNReal.ofReal c * m' (x, y))
    (U : Set (Space d)) (x y : Space d) :
    LQGMetric.MetricGeometry.internalEDist (m.pt '' (s • U)) (m.pt (s • x)) (m.pt (s • y)) =
      ENNReal.ofReal c *
        LQGMetric.MetricGeometry.internalEDist (m'.pt '' U) (m'.pt x) (m'.pt y) := by
  let e : m'.Space ≃ m.Space := s19DilationEquiv d hs.ne'
  have he : ∀ a b, edist (e a) (e b) = ENNReal.ofReal c * edist a b := fun a b => h a b
  have key := LQGMetric.MetricGeometry.internalEDist_image_of_edist_eq e
    (ENNReal.ofReal_pos.mpr hc).ne' ENNReal.ofReal_ne_top he (m'.pt '' U) (m'.pt x) (m'.pt y)
  have himage : e '' (m'.pt '' U) = m.pt '' (s • U) := by
    ext z
    constructor
    · rintro ⟨_, ⟨w, hw, rfl⟩, rfl⟩
      exact ⟨s • w, Set.smul_mem_smul_set hw, rfl⟩
    · rintro ⟨_, ⟨w, hw, rfl⟩, rfl⟩
      exact ⟨w, ⟨w, hw, rfl⟩, rfl⟩
  rw [himage] at key
  exact key

/-- The equality event (13.32) is transported by dilation and positive scalars. -/
theorem s19_cubeEqualityEvent_dilate {d : ℕ} (m m' : ExtMetric (Space d)) {s c : ℝ}
    (hs : 0 < s) (hc : 0 < c)
    (h : ∀ x y, m (s • x, s • y) = ENNReal.ofReal c * m' (x, y)) {R : ℝ}
    (hR : s19_cubeEqualityEvent m' R) : s19_cubeEqualityEvent m (s * R) := by
  rintro ⟨u, hu⟩ ⟨v, hv⟩
  rw [← s19_smul_obox hs] at hu hv
  have hx : s⁻¹ • u ∈ obox (0 : Space d) R := (Set.mem_smul_set_iff_inv_smul_mem₀ hs.ne' _ _).mp hu
  have hy : s⁻¹ • v ∈ obox (0 : Space d) R := (Set.mem_smul_set_iff_inv_smul_mem₀ hs.ne' _ _).mp hv
  have hu' : u = s • (s⁻¹ • u) := (smul_inv_smul₀ hs.ne' u).symm
  have hv' : v = s • (s⁻¹ • v) := (smul_inv_smul₀ hs.ne' v).symm
  have hev := hR ⟨_, hx⟩ ⟨_, hy⟩
  unfold ExtMetric.internal at hev ⊢
  simp only at hev ⊢
  rw [← s19_smul_obox hs, ← s19_smul_cbox hs, hu', hv', s19_internal_dilate m m' hs hc h,
    s19_internal_dilate m m' hs hc h, hev]

/-- **SV-19.3, fixed radius.** For every fixed `R>0`, almost surely the open and
closed cube internal distances agree at all endpoints, given SV-19.4's
transformation identity at every scale and 12.7's intrinsic rational access. -/
theorem s19_fixed_radius_open_eq_closed (p : Parameters) (D : Rule p)
    (hPre : PreStrong p D)
    (hscale : ∀ s : ℝ, 0 < s → ∃ k : ℝ, 0 < k ∧ S19TransformIdentity p D s k)
    (haccess : ∀ᵐ h ∂HigherDimLQGMetric.normLGFLaw p.d,
      S19IntrinsicRationalAccessInput (D h).toExtMetric)
    {R : ℝ} (hR : 0 < R) :
    ∀ᵐ h ∂HigherDimLQGMetric.normLGFLaw p.d,
      s19_cubeEqualityEvent (D h).toExtMetric R := by
  have := s19_normLGFLaw_prob p
  set μ := HigherDimLQGMetric.normLGFLaw p.d
  letI : TopologicalSpace (LSCMetric (Space p.d)) := s19_metricTopology _
  letI : MeasurableSpace (LSCMetric (Space p.d)) := s19_metricMeasurableSpace _
  have hDm : Measurable D := s19_measurable_rule p D hPre.borel
  have hae := s19_ae_radius_all_endpoints_open_eq_closed μ D hDm haccess
  have hpos : (volume.restrict (Ioi (0 : ℝ))) ≠ 0 := by
    rw [Ne, Measure.restrict_eq_zero, Real.volume_Ioi]; exact ENNReal.top_ne_zero
  haveI : NeZero (volume.restrict (Ioi (0 : ℝ))) := ⟨hpos⟩
  obtain ⟨R', hR', hR'pos⟩ := (hae.and (ae_restrict_mem measurableSet_Ioi)).exists
  set s := R / R'
  have hs : 0 < s := div_pos hR hR'pos
  have hRs : R = s * R' := (div_mul_cancel₀ R (ne_of_gt (show (0:ℝ) < R' from hR'pos))).symm
  obtain ⟨k, hk, H⟩ := hscale s hs
  have hpin := s19_pinned_dilation_identity p D hPre hs H
  set B : Set (Distribution p.d) := {g | ¬ s19_cubeEqualityEvent (D g).toExtMetric R'}
  have hB : μ B = 0 := by rw [ae_iff] at hR'; exact hR'
  have hpre : μ (s19NormalizedDilation p s ⁻¹' B) = 0 := by
    apply measure_mono_null (preimage_mono (subset_toMeasurable μ B))
    rw [← Measure.map_apply (s19_measurable_normalizedDilation p s)
      (measurableSet_toMeasurable μ B), s19_map_normalizedDilation p hs,
      measure_toMeasurable, hB]
  have hgood : ∀ᵐ h ∂μ, s19_cubeEqualityEvent (D (s19NormalizedDilation p s h)).toExtMetric R' := by
    rw [ae_iff]
    simpa [B] using hpre
  filter_upwards [hpin, hgood] with h hp hev
  rw [hRs]
  have hmul : ∀ x y : Space p.d, (D h).toExtMetric (s • x, s • y) =
      ENNReal.ofReal (k * Real.exp (p.ξ.1 * HigherDimLQGMetric.sphereAvg h s 0)) *
        (D (s19NormalizedDilation p s h)).toExtMetric (x, y) := by
    intro x y
    show D h (s • x, s • y) = _
    rw [hp x y, ← mul_assoc, ← ENNReal.ofReal_mul hk.le]
    rfl
  exact s19_cubeEqualityEvent_dilate _ _ hs (mul_pos hk (Real.exp_pos _)) hmul hev

/-- SV-19.3, fixed radius, from the SV-19.4 inputs. -/
theorem s19_fixed_radius_of_inputs (p : Parameters) (hClass : S19RescaledWeakClassInput p)
    (est : UniformEstimates p) (rig : CanonicalRigidityStatement p) (D : Rule p)
    (hD : Canonical p D) (hPre : PreStrong p D)
    (haccess : ∀ᵐ h ∂HigherDimLQGMetric.normLGFLaw p.d,
      S19IntrinsicRationalAccessInput (D h).toExtMetric)
    {R : ℝ} (hR : 0 < R) :
    ∀ᵐ h ∂HigherDimLQGMetric.normLGFLaw p.d, s19_cubeEqualityEvent (D h).toExtMetric R :=
  s19_fixed_radius_open_eq_closed p D hPre
    (fun s hs => s19_exists_transform_scalar p hClass est rig D hD hPre ⟨s, hs⟩) haccess hR

end PositiveQMetric

#print axioms PositiveQMetric.s19_internal_dilate
#print axioms PositiveQMetric.s19_cubeEqualityEvent_dilate
#print axioms PositiveQMetric.s19_fixed_radius_open_eq_closed
#print axioms PositiveQMetric.s19_fixed_radius_of_inputs
