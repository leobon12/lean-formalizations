import PositiveQMetric.S09.Surgery

/-!
# Spatial and coarse restoration of the Proposition 8.2 core (SV-09.7)

Blueprint step SV-09.7, second paragraph ("Restore spatial scale `r_K` and the
coarse density `exp(ξH_K(v_S))`, allowing `exp(CG_K)` in either direction");
paper Lemma 9.2, text lines 1826–1833.

Proposition 8.2 is applied in unit geometry to the fine field. Pulling back by
the homothety `φ = homothety v r` (center `v`, ratio `r = r_K`):

* `PolygonalTrace.homothety` maps finite polygonal traces to finite polygonal
  traces, with `trace = φ '' trace`;
* `setLIntegral_homothety_image`: union mass scales exactly,
  `∫_{φ S} w dH¹ = r ∫_S w∘φ dH¹` (from Mathlib's `map_homothety_hausdorffMeasure`);
* `coreAttaches_of_unit`: if the unit-scale core data `CoreAttaches wu v ρ₀ ρ₁ Au Ku cu`
  hold and the actual density satisfies `lo · wu ≤ w∘φ ≤ hi · wu` on the unit
  working region (coarse restoration: `lo = e^{ξ(h−G)}`, `hi = e^{ξ(h+G)}`), then the
  image core attaches every crossing arm of the original band
  `cbox v (rρ₁) \ obox v (rρ₀)` with coefficient `cu · hi · lo⁻¹`, and its mass is at
  most `r · hi · mass_wu(Ku)`.

These are exactly the forms used as hypotheses `hglob`, `hmark` in
`marked_exterior_surgery`/`network_refresh_log_increment_le` and `hcore` in
`core_ratio_*`.
-/

noncomputable section

open Set MeasureTheory
open HigherDimLFPP.DGZ
open scoped ENNReal NNReal

namespace PositiveQMetric

variable {d : ℕ}

/-- The homothety of ratio `r` about `v`. -/
abbrev blockHomothety (v : Space d) (r : ℝ) : Space d →ᵃ[ℝ] Space d :=
  AffineMap.homothety v r

theorem blockHomothety_apply (v y : Space d) (r : ℝ) (i : Fin d) :
    blockHomothety v r y i = r * (y i - v i) + v i := by
  simp [blockHomothety, AffineMap.homothety_apply]

theorem blockHomothety_injective (v : Space d) {r : ℝ} (hr : r ≠ 0) :
    Function.Injective (blockHomothety v r) := by
  intro x y hxy
  ext i
  have h := congrArg (fun z : Space d => z i) hxy
  simp only [blockHomothety_apply] at h
  have : r * (x i - v i) = r * (y i - v i) := by linarith
  have := mul_left_cancel₀ hr this
  linarith

theorem blockHomothety_inv_apply (v y : Space d) {r : ℝ} (hr : r ≠ 0) :
    blockHomothety v r (blockHomothety v r⁻¹ y) = y := by
  ext i
  simp only [blockHomothety_apply]
  field_simp
  ring

/-- Boxes about the center are mapped to boxes with scaled radii. -/
theorem blockHomothety_mem_cbox_iff (v y : Space d) {r : ℝ} (hr : 0 < r) (ρ : ℝ) :
    blockHomothety v r y ∈ cbox v (r * ρ) ↔ y ∈ cbox v ρ := by
  constructor
  · intro h i
    have hi := h i
    rw [blockHomothety_apply, add_sub_cancel_right, abs_mul, abs_of_pos hr] at hi
    exact le_of_mul_le_mul_left hi hr
  · intro h i
    rw [blockHomothety_apply, add_sub_cancel_right, abs_mul, abs_of_pos hr]
    exact mul_le_mul_of_nonneg_left (h i) hr.le

theorem blockHomothety_mem_obox_iff (v y : Space d) {r : ℝ} (hr : 0 < r) (ρ : ℝ) :
    blockHomothety v r y ∈ obox v (r * ρ) ↔ y ∈ obox v ρ := by
  constructor
  · intro h i
    have hi := h i
    rw [blockHomothety_apply, add_sub_cancel_right, abs_mul, abs_of_pos hr] at hi
    exact lt_of_mul_lt_mul_left hi hr.le
  · intro h i
    rw [blockHomothety_apply, add_sub_cancel_right, abs_mul, abs_of_pos hr]
    exact mul_lt_mul_of_pos_left (h i) hr

namespace PolygonalTrace

/-- The image of a polygonal trace under a nonzero homothety. -/
def homothety (A : PolygonalTrace (Space d)) (v : Space d) {r : ℝ} (hr : r ≠ 0) :
    PolygonalTrace (Space d) where
  edgeCount := A.edgeCount
  start k := blockHomothety v r (A.start k)
  finish k := blockHomothety v r (A.finish k)
  nondegenerate k := fun h => A.nondegenerate k (blockHomothety_injective v hr h)

theorem trace_homothety (A : PolygonalTrace (Space d)) (v : Space d) {r : ℝ} (hr : r ≠ 0) :
    (A.homothety v hr).trace = blockHomothety v r '' A.trace := by
  simp only [trace, homothety, image_iUnion, image_segment]

end PolygonalTrace

/-- **Union mass under a homothety.** `∫_{φ S} w dH¹ = r ∫_S w∘φ dH¹` for `r > 0`. -/
theorem setLIntegral_homothety_image (v : Space d) {r : ℝ} (hr : 0 < r) {S : Set (Space d)}
    (hS : MeasurableSet S) (w : Space d → ℝ≥0∞) :
    (∫⁻ x in blockHomothety v r '' S, w x ∂(Measure.hausdorffMeasure 1)) =
      ENNReal.ofReal r * ∫⁻ y in S, w (blockHomothety v r y) ∂(Measure.hausdorffMeasure 1) := by
  let e : Space d ≃ᵐ Space d :=
    { toFun := blockHomothety v r
      invFun := blockHomothety v r⁻¹
      left_inv := fun y => by
        have h := blockHomothety_inv_apply v y (inv_ne_zero hr.ne')
        rwa [inv_inv] at h
      right_inv := fun y => blockHomothety_inv_apply v y hr.ne'
      measurable_toFun := (AffineMap.homothety_continuous v r).measurable
      measurable_invFun := (AffineMap.homothety_continuous v r⁻¹).measurable }
  have hecoe : ⇑e = blockHomothety v r := rfl
  have hmap : Measure.map e (Measure.hausdorffMeasure (X := Space d) 1) =
      (ENNReal.ofReal r)⁻¹ • Measure.hausdorffMeasure 1 := by
    rw [hecoe, map_homothety_hausdorffMeasure zero_le_one v hr.ne']
    ext s hs
    rw [Measure.coe_nnreal_smul_apply, Measure.smul_apply, smul_eq_mul]
    congr 1
    rw [NNReal.rpow_one, ENNReal.coe_inv (nnnorm_ne_zero_iff.mpr hr.ne'), ENNReal.ofReal,
      Real.toNNReal_of_nonneg hr.le, Real.nnnorm_of_nonneg hr.le]
  have himage : MeasurableSet (e '' S) := e.measurableSet_image.mpr hS
  have hS' : blockHomothety v r '' S = e '' S := by rw [hecoe]
  rw [hS', ← lintegral_indicator himage]
  have key : (∫⁻ x, (e '' S).indicator w x ∂(Measure.map e (Measure.hausdorffMeasure 1))) =
      ∫⁻ y, (e '' S).indicator w (e y) ∂(Measure.hausdorffMeasure 1) :=
    lintegral_map_equiv _ e
  rw [hmap, lintegral_smul_measure, smul_eq_mul] at key
  have hind : (fun y => (e '' S).indicator w (e y)) = S.indicator (fun y => w (e y)) := by
    funext y
    by_cases hy : y ∈ S
    · rw [indicator_of_mem (mem_image_of_mem e hy), indicator_of_mem hy]
    · have : e y ∉ e '' S := fun ⟨z, hz, hze⟩ => hy (e.injective hze ▸ hz)
      rw [indicator_of_notMem this, indicator_of_notMem hy]
  rw [hind, lintegral_indicator hS] at key
  have hr0 : ENNReal.ofReal r ≠ 0 := by simpa using hr
  have hrt : ENNReal.ofReal r ≠ ⊤ := ENNReal.ofReal_ne_top
  calc (∫⁻ x, (e '' S).indicator w x ∂(Measure.hausdorffMeasure 1))
      = ENNReal.ofReal r * ((ENNReal.ofReal r)⁻¹ *
          ∫⁻ x, (e '' S).indicator w x ∂(Measure.hausdorffMeasure 1)) := by
        rw [← mul_assoc, ENNReal.mul_inv_cancel hr0 hrt, one_mul]
    _ = _ := by rw [key, hecoe]

/-- Union mass of a homothetic image trace. -/
theorem PolygonalTrace.mass_homothety (A : PolygonalTrace (Space d)) (v : Space d) {r : ℝ}
    (hr : 0 < r) (w : Space d → ℝ≥0∞) :
    (A.homothety v hr.ne').mass w =
      ENNReal.ofReal r * ∫⁻ y in A.trace, w (blockHomothety v r y) ∂(Measure.hausdorffMeasure 1) := by
  rw [PolygonalTrace.mass, PolygonalTrace.trace_homothety]
  exact setLIntegral_homothety_image v hr A.measurableSet_trace w

/-- **SV-09.7, restoration of the Proposition 8.2 core.** Unit-scale core data for
the fine density `wu`, and the coarse comparison `lo · wu ≤ w∘φ ≤ hi · wu` on the
unit working region, give core data for the actual density `w` at scale `r` with
coefficient `cu · hi · lo⁻¹`, and core mass at most `r · hi · mass_wu(Ku)`. -/
theorem coreAttaches_of_unit (v : Space d) {r : ℝ} (hr : 0 < r) {ρ₀ ρ₁ : ℝ}
    {w wu : Space d → ℝ≥0∞} {Au Wu : Set (Space d)} {Ku : PolygonalTrace (Space d)}
    {cu lo hi : ℝ≥0∞} (hunit : CoreAttaches wu v ρ₀ ρ₁ Au Ku cu)
    (hAW : Au ⊆ Wu) (hbandW : cbox v ρ₁ \ obox v ρ₀ ⊆ Wu)
    (hlo : ∀ y ∈ Wu, lo * wu y ≤ w (blockHomothety v r y))
    (hhi : ∀ y ∈ Wu, w (blockHomothety v r y) ≤ hi * wu y)
    (hlo0 : lo ≠ 0) (hlot : lo ≠ ⊤) (hhit : hi ≠ ⊤) :
    CoreAttaches w v (r * ρ₀) (r * ρ₁) (blockHomothety v r '' Au) (Ku.homothety v hr.ne')
        (cu * hi * lo⁻¹) ∧
      (Ku.homothety v hr.ne').mass w ≤ ENNReal.ofReal r * (hi * Ku.mass wu) := by
  set φ := blockHomothety v r with hφ
  have hφc : Continuous φ := AffineMap.homothety_continuous v r
  have hψφ : ∀ x, φ (blockHomothety v r⁻¹ x) = x := fun x => blockHomothety_inv_apply v x hr.ne'
  have hupper : ∀ A : PolygonalTrace (Space d), A.trace ⊆ Wu →
      (A.homothety v hr.ne').mass w ≤ ENNReal.ofReal r * (hi * A.mass wu) := by
    intro A hA
    rw [PolygonalTrace.mass_homothety A v hr w]
    apply mul_le_mul_of_nonneg_left _ (zero_le)
    calc (∫⁻ y in A.trace, w (φ y) ∂(Measure.hausdorffMeasure 1))
        ≤ ∫⁻ y in A.trace, hi * wu y ∂(Measure.hausdorffMeasure 1) :=
          setLIntegral_mono' A.measurableSet_trace fun y hy => hhi y (hA hy)
      _ = hi * A.mass wu := lintegral_const_mul' hi _ hhit
  refine ⟨⟨?_, ?_, ?_⟩, hupper Ku ((hunit.2.1).trans hAW)⟩
  · rw [PolygonalTrace.trace_homothety]
    exact hunit.1.image _ hφc.continuousOn
  · rw [PolygonalTrace.trace_homothety]
    exact image_mono hunit.2.1
  · intro P hP
    obtain ⟨hPc, hPband, hPin, hPout⟩ := hP
    set Pu := P.homothety v (inv_ne_zero hr.ne') with hPu
    have hPutr : Pu.trace = blockHomothety v r⁻¹ '' P.trace := P.trace_homothety v _
    have hPback : φ '' Pu.trace = P.trace := by
      rw [hPutr, image_image]
      simp only [hψφ, image_id']
    have hmemband : ∀ y ∈ Pu.trace, y ∈ cbox v ρ₁ \ obox v ρ₀ := by
      intro y hy
      have hφy : φ y ∈ P.trace := hPback ▸ mem_image_of_mem φ hy
      have hb := hPband hφy
      exact ⟨(blockHomothety_mem_cbox_iff v y hr ρ₁).mp hb.1,
        fun h => hb.2 ((blockHomothety_mem_obox_iff v y hr ρ₀).mpr h)⟩
    have hsphere : ∀ ρ, (P.trace ∩ (cbox v (r * ρ) \ obox v (r * ρ))).Nonempty →
        (Pu.trace ∩ (cbox v ρ \ obox v ρ)).Nonempty := by
      rintro ρ ⟨x, hxP, hxc, hxo⟩
      refine ⟨blockHomothety v r⁻¹ x, hPutr ▸ mem_image_of_mem _ hxP, ?_, ?_⟩
      · rw [← blockHomothety_mem_cbox_iff v _ hr ρ, hψφ]; exact hxc
      · rw [← blockHomothety_mem_obox_iff v _ hr ρ, hψφ]; exact hxo
    have hPucross : IsBandCrossing v ρ₀ ρ₁ Pu :=
      ⟨by rw [hPutr]; exact hPc.image _ (AffineMap.homothety_continuous v r⁻¹).continuousOn,
        hmemband, hsphere ρ₀ hPin, hsphere ρ₁ hPout⟩
    obtain ⟨γu, hγc, hγA, hγP, hγK, hγm⟩ := hunit.2.2 Pu hPucross
    refine ⟨γu.homothety v hr.ne', ?_, ?_, ?_, ?_, ?_⟩
    · rw [PolygonalTrace.trace_homothety]
      exact hγc.image _ hφc.continuousOn
    · rw [PolygonalTrace.trace_homothety]
      exact image_mono hγA
    · obtain ⟨y, hyγ, hyP⟩ := hγP
      refine ⟨φ y, ?_, hPback ▸ mem_image_of_mem φ hyP⟩
      rw [PolygonalTrace.trace_homothety]
      exact mem_image_of_mem φ hyγ
    · obtain ⟨y, hyγ, hyK⟩ := hγK
      refine ⟨φ y, ?_, ?_⟩
      · rw [PolygonalTrace.trace_homothety]; exact mem_image_of_mem φ hyγ
      · rw [PolygonalTrace.trace_homothety]; exact mem_image_of_mem φ hyK
    · -- mass comparison
      have hγup := hupper γu (hγA.trans hAW)
      have hPlow : ENNReal.ofReal r * (lo * Pu.mass wu) ≤ P.mass w := by
        have heq : P.mass w = (Pu.homothety v hr.ne').mass w := by
          apply PolygonalTrace.mass_congr_trace
          rw [PolygonalTrace.trace_homothety, hPback]
        rw [heq, PolygonalTrace.mass_homothety Pu v hr w]
        apply mul_le_mul_of_nonneg_left _ zero_le
        calc lo * Pu.mass wu = ∫⁻ y in Pu.trace, lo * wu y ∂(Measure.hausdorffMeasure 1) :=
              (lintegral_const_mul' lo _ hlot).symm
          _ ≤ _ := setLIntegral_mono' Pu.measurableSet_trace fun y hy =>
              hlo y (hbandW (hmemband y hy))
      calc (γu.homothety v hr.ne').mass w
          ≤ ENNReal.ofReal r * (hi * γu.mass wu) := hγup
        _ ≤ ENNReal.ofReal r * (hi * (cu * Pu.mass wu)) := by
            apply mul_le_mul_of_nonneg_left _ zero_le
            exact mul_le_mul_of_nonneg_left hγm zero_le
        _ = cu * hi * lo⁻¹ * (ENNReal.ofReal r * (lo * Pu.mass wu)) := by
            calc ENNReal.ofReal r * (hi * (cu * Pu.mass wu))
                = ENNReal.ofReal r * (hi * (cu * Pu.mass wu)) * (lo⁻¹ * lo) := by
                  rw [ENNReal.inv_mul_cancel hlo0 hlot, mul_one]
              _ = _ := by ring
        _ ≤ cu * hi * lo⁻¹ * P.mass w := mul_le_mul_of_nonneg_left hPlow zero_le

end PositiveQMetric

#print axioms PositiveQMetric.setLIntegral_homothety_image
#print axioms PositiveQMetric.PolygonalTrace.mass_homothety
#print axioms PositiveQMetric.coreAttaches_of_unit
