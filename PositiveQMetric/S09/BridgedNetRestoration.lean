import PositiveQMetric.S09.BridgedNetSurgery
import PositiveQMetric.S09.Restoration

/-!
# Restoration of the net form of Proposition 8.2 to the scale of a cell (bridged, SV-09.7)

`netAttaches_of_unit`: round 1's `coreAttaches_of_unit` for the net form `NetAttaches`. Unit-scale net data
for the fine density `wu`, and the coarse comparison `lo · wu ≤ w∘φ ≤ hi · wu` on the unit working region
(`φ = blockHomothety v r`), give net data for the actual density `w` at scale `r`: coefficient
`cu · hi · lo⁻¹`, core budget `r · hi · Kmu`.
-/

noncomputable section

open Set MeasureTheory
open HigherDimLFPP.DGZ
open scoped ENNReal

namespace PositiveQMetric

variable {d : ℕ}

/-- A crossing arm at scale `r` pulled back to the unit scale. -/
theorem bandCrossing_homothety_inv (v : Space d) {r : ℝ} (hr : 0 < r) {ρ₀ ρ₁ : ℝ}
    {P : PolygonalTrace (Space d)} (hP : IsBandCrossing v (r * ρ₀) (r * ρ₁) P) :
    IsBandCrossing v ρ₀ ρ₁ (P.homothety v (inv_ne_zero hr.ne')) ∧
      blockHomothety v r '' (P.homothety v (inv_ne_zero hr.ne')).trace = P.trace := by
  have hψφ : ∀ x, blockHomothety v r (blockHomothety v r⁻¹ x) = x :=
    fun x => blockHomothety_inv_apply v x hr.ne'
  obtain ⟨hPc, hPband, hPin, hPout⟩ := hP
  set Pu := P.homothety v (inv_ne_zero hr.ne') with hPu
  have hPutr : Pu.trace = blockHomothety v r⁻¹ '' P.trace := P.trace_homothety v _
  have hPback : blockHomothety v r '' Pu.trace = P.trace := by
    rw [hPutr, image_image]
    simp only [hψφ, image_id']
  have hmemband : ∀ y ∈ Pu.trace, y ∈ cbox v ρ₁ \ obox v ρ₀ := by
    intro y hy
    have hφy : blockHomothety v r y ∈ P.trace := hPback ▸ mem_image_of_mem _ hy
    have hb := hPband hφy
    exact ⟨(blockHomothety_mem_cbox_iff v y hr ρ₁).mp hb.1,
      fun h => hb.2 ((blockHomothety_mem_obox_iff v y hr ρ₀).mpr h)⟩
  have hsphere : ∀ ρ, (P.trace ∩ (cbox v (r * ρ) \ obox v (r * ρ))).Nonempty →
      (Pu.trace ∩ (cbox v ρ \ obox v ρ)).Nonempty := by
    rintro ρ ⟨x, hxP, hxc, hxo⟩
    refine ⟨blockHomothety v r⁻¹ x, hPutr ▸ mem_image_of_mem _ hxP, ?_, ?_⟩
    · rw [← blockHomothety_mem_cbox_iff v _ hr ρ, hψφ]; exact hxc
    · rw [← blockHomothety_mem_obox_iff v _ hr ρ, hψφ]; exact hxo
  exact ⟨⟨by rw [hPutr]; exact hPc.image _ (AffineMap.homothety_continuous v r⁻¹).continuousOn,
    hmemband, hsphere ρ₀ hPin, hsphere ρ₁ hPout⟩, hPback⟩

/-- **SV-09.7, restoration of the Proposition 8.2 net.** -/
theorem netAttaches_of_unit (v : Space d) {r : ℝ} (hr : 0 < r) {ρ₀ ρ₁ : ℝ}
    {w wu : Space d → ℝ≥0∞} {Au Wu : Set (Space d)} {Ku : PolygonalTrace (Space d)}
    {cu Kmu lo hi : ℝ≥0∞} (hunit : NetAttaches wu v ρ₀ ρ₁ Au Ku cu Kmu)
    (hAW : Au ⊆ Wu) (hbandW : cbox v ρ₁ \ obox v ρ₀ ⊆ Wu)
    (hlo : ∀ y ∈ Wu, lo * wu y ≤ w (blockHomothety v r y))
    (hhi : ∀ y ∈ Wu, w (blockHomothety v r y) ≤ hi * wu y)
    (hlo0 : lo ≠ 0) (hlot : lo ≠ ⊤) (hhit : hi ≠ ⊤) :
    NetAttaches w v (r * ρ₀) (r * ρ₁) (blockHomothety v r '' Au) (Ku.homothety v hr.ne')
        (cu * hi * lo⁻¹) (ENNReal.ofReal r * (hi * Kmu)) ∧
      (Ku.homothety v hr.ne').mass w ≤ ENNReal.ofReal r * (hi * Ku.mass wu) := by
  set φ := blockHomothety v r with hφ
  have hφc : Continuous φ := AffineMap.homothety_continuous v r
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
  · intro k P hP
    have hPu := fun j => bandCrossing_homothety_inv v hr (hP j)
    set Pu : Fin k → PolygonalTrace (Space d) := fun j => (P j).homothety v (inv_ne_zero hr.ne')
      with hPudef
    obtain ⟨Nu, hNc, hKN, hNA, hNP, hNm⟩ := hunit.2.2 k Pu (fun j => (hPu j).1)
    have hPlow : ∀ j, ENNReal.ofReal r * (lo * (Pu j).mass wu) ≤ (P j).mass w := by
      intro j
      have heq : (P j).mass w = ((Pu j).homothety v hr.ne').mass w := by
        apply PolygonalTrace.mass_congr_trace
        rw [PolygonalTrace.trace_homothety, (hPu j).2]
      rw [heq, PolygonalTrace.mass_homothety (Pu j) v hr w]
      apply mul_le_mul_of_nonneg_left _ zero_le
      calc lo * (Pu j).mass wu = ∫⁻ y in (Pu j).trace, lo * wu y ∂(Measure.hausdorffMeasure 1) :=
            (lintegral_const_mul' lo _ hlot).symm
        _ ≤ _ := setLIntegral_mono' (Pu j).measurableSet_trace fun y hy =>
            hlo y (hbandW ((hPu j).1.2.1 hy))
    refine ⟨Nu.homothety v hr.ne', ?_, ?_, ?_, ?_, ?_⟩
    · rw [PolygonalTrace.trace_homothety]
      exact hNc.image _ hφc.continuousOn
    · rw [PolygonalTrace.trace_homothety, PolygonalTrace.trace_homothety]
      exact image_mono hKN
    · rw [PolygonalTrace.trace_homothety]
      exact image_mono hNA
    · intro j
      obtain ⟨y, hyN, hyP⟩ := hNP j
      refine ⟨φ y, ?_, (hPu j).2 ▸ mem_image_of_mem φ hyP⟩
      rw [PolygonalTrace.trace_homothety]
      exact mem_image_of_mem φ hyN
    · have hr' : ENNReal.ofReal r ≠ ⊤ := ENNReal.ofReal_ne_top
      calc (Nu.homothety v hr.ne').mass w
          ≤ ENNReal.ofReal r * (hi * Nu.mass wu) := hupper Nu (hNA.trans hAW)
        _ ≤ ENNReal.ofReal r * (hi * (cu * ∑ j, (Pu j).mass wu + Kmu)) := by
            gcongr
        _ = cu * hi * lo⁻¹ * ∑ j, ENNReal.ofReal r * (lo * (Pu j).mass wu) +
              ENNReal.ofReal r * (hi * Kmu) := by
            rw [← Finset.mul_sum, ← Finset.mul_sum]
            calc ENNReal.ofReal r * (hi * (cu * ∑ j, (Pu j).mass wu + Kmu))
                = ENNReal.ofReal r * (hi * (cu * ∑ j, (Pu j).mass wu)) * (lo⁻¹ * lo) +
                    ENNReal.ofReal r * (hi * Kmu) := by
                  rw [ENNReal.inv_mul_cancel hlo0 hlot, mul_one, mul_add, mul_add]
              _ = _ := by ring
        _ ≤ cu * hi * lo⁻¹ * ∑ j, (P j).mass w + ENNReal.ofReal r * (hi * Kmu) := by
            gcongr with j
            exact hPlow j

end PositiveQMetric

#print axioms PositiveQMetric.netAttaches_of_unit
