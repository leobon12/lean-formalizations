import PositiveQMetric.S09.BridgedNetRestoration

/-!
# Translation and affine restoration of the net form of Proposition 8.2 (bridged)

§8's net data are centred at `0` at unit scale; a cell is centred at `v` at scale `r`. This file moves
net data along `y ↦ v + r • y`:

* `PolygonalTrace.s09translate`, `trace_s09translate`, `mass_s09translate` (Hausdorff measure is
  translation invariant);
* `netAttaches_translate`: unit net data at `0` for `wu` give net data at `v` for `wu(· - v)`;
* `netAttaches_of_unit_affine`: unit net data at `0` + the coarse comparison
  `lo · wu(y) ≤ w(v + r y) ≤ hi · wu(y)` on the unit working region give net data at `v`, scale `r`:
  coefficient `cu · hi · lo⁻¹`, core budget `r · hi · Kmu`, core mass `≤ r · hi · mass_wu(core)`.
-/

noncomputable section

open Set MeasureTheory
open HigherDimLFPP.DGZ
open scoped ENNReal

namespace PositiveQMetric

variable {d : ℕ}

namespace PolygonalTrace

/-- The translate of a polygonal trace. -/
def s09translate (A : PolygonalTrace (Space d)) (v : Space d) : PolygonalTrace (Space d) where
  edgeCount := A.edgeCount
  start k := v + A.start k
  finish k := v + A.finish k
  nondegenerate k := fun h => A.nondegenerate k (add_left_cancel h)

theorem trace_s09translate (A : PolygonalTrace (Space d)) (v : Space d) :
    (A.s09translate v).trace = (fun x => v + x) '' A.trace := by
  simp only [trace, s09translate, image_iUnion, segment_translate_image]

theorem mass_s09translate (A : PolygonalTrace (Space d)) (v : Space d) (w : Space d → ℝ≥0∞) :
    (A.s09translate v).mass w =
      ∫⁻ y in A.trace, w (v + y) ∂(Measure.hausdorffMeasure 1) := by
  rw [mass, trace_s09translate]
  have hmp : MeasurePreserving (fun x : Space d => v + x) (Measure.hausdorffMeasure 1)
      (Measure.hausdorffMeasure 1) := measurePreserving_add_left _ v
  exact (hmp.setLIntegral_comp_emb (MeasurableEquiv.addLeft v).measurableEmbedding w A.trace).symm

end PolygonalTrace

theorem add_mem_cbox_iff (v y : Space d) (r : ℝ) : v + y ∈ cbox v r ↔ y ∈ cbox (0 : Space d) r := by
  simp only [cbox, Set.mem_ofPred_eq, PiLp.add_apply, PiLp.zero_apply, sub_zero, add_sub_cancel_left]

theorem add_mem_obox_iff (v y : Space d) (r : ℝ) : v + y ∈ obox v r ↔ y ∈ obox (0 : Space d) r := by
  simp only [obox, Set.mem_ofPred_eq, PiLp.add_apply, PiLp.zero_apply, sub_zero, add_sub_cancel_left]

/-- **Translation of net data.** -/
theorem netAttaches_translate {wu : Space d → ℝ≥0∞} {ρ₀ ρ₁ : ℝ} {Au : Set (Space d)}
    {Ku : PolygonalTrace (Space d)} {cu Kmu : ℝ≥0∞}
    (h : NetAttaches wu (0 : Space d) ρ₀ ρ₁ Au Ku cu Kmu) (v : Space d) :
    NetAttaches (fun x => wu (-v + x)) v ρ₀ ρ₁ ((fun x => v + x) '' Au) (Ku.s09translate v) cu
      Kmu := by
  have hc : Continuous fun x : Space d => v + x := continuous_const.add continuous_id
  have hback : ∀ x : Space d, v + (-v + x) = x := fun x => by abel
  have hmass : ∀ A : PolygonalTrace (Space d), (A.s09translate v).mass (fun x => wu (-v + x)) =
      A.mass wu := by
    intro A
    rw [PolygonalTrace.mass_s09translate, PolygonalTrace.mass]
    congr 1
    funext y
    congr 1
    abel
  refine ⟨?_, ?_, fun k P hP => ?_⟩
  · rw [PolygonalTrace.trace_s09translate]
    exact h.1.image _ hc.continuousOn
  · rw [PolygonalTrace.trace_s09translate]
    exact image_mono h.2.1
  · set Pu : Fin k → PolygonalTrace (Space d) := fun j => (P j).s09translate (-v) with hPudef
    have hPutr : ∀ j, (Pu j).trace = (fun x => -v + x) '' (P j).trace := fun j =>
      PolygonalTrace.trace_s09translate _ _
    have himg : ∀ j, (fun x => v + x) '' (Pu j).trace = (P j).trace := by
      intro j
      rw [hPutr, image_image]
      simp only [hback, image_id']
    have hmemPu : ∀ j, ∀ y ∈ (Pu j).trace, v + y ∈ (P j).trace := fun j y hy =>
      himg j ▸ mem_image_of_mem _ hy
    have hcross : ∀ j, IsBandCrossing (0 : Space d) ρ₀ ρ₁ (Pu j) := by
      intro j
      obtain ⟨hPc, hPband, ⟨a, haP, ha⟩, ⟨b, hbP, hb⟩⟩ := hP j
      have hmem : ∀ x ∈ (P j).trace, -v + x ∈ (Pu j).trace := fun x hx => by
        rw [hPutr]; exact mem_image_of_mem _ hx
      refine ⟨?_, fun y hy => ?_, ⟨-v + a, hmem a haP, ?_, ?_⟩, ⟨-v + b, hmem b hbP, ?_, ?_⟩⟩
      · rw [hPutr]
        exact hPc.image _ (continuous_const.add continuous_id).continuousOn
      · have hb' := hPband (hmemPu j y hy)
        exact ⟨(add_mem_cbox_iff v y ρ₁).1 hb'.1, fun h' => hb'.2 ((add_mem_obox_iff v y ρ₀).2 h')⟩
      · rw [← add_mem_cbox_iff v, hback]; exact ha.1
      · rw [← add_mem_obox_iff v, hback]; exact ha.2
      · rw [← add_mem_cbox_iff v, hback]; exact hb.1
      · rw [← add_mem_obox_iff v, hback]; exact hb.2
    obtain ⟨Nu, hNc, hKN, hNA, hNP, hNm⟩ := h.2.2 k Pu hcross
    refine ⟨Nu.s09translate v, ?_, ?_, ?_, fun j => ?_, ?_⟩
    · rw [PolygonalTrace.trace_s09translate]
      exact hNc.image _ hc.continuousOn
    · rw [PolygonalTrace.trace_s09translate, PolygonalTrace.trace_s09translate]
      exact image_mono hKN
    · rw [PolygonalTrace.trace_s09translate]
      exact image_mono hNA
    · obtain ⟨y, hyN, hyP⟩ := hNP j
      refine ⟨v + y, ?_, hmemPu j y hyP⟩
      rw [PolygonalTrace.trace_s09translate]
      exact mem_image_of_mem _ hyN
    · rw [hmass Nu]
      refine hNm.trans (le_of_eq ?_)
      congr 2
      refine Finset.sum_congr rfl fun j _ => ?_
      have heq : (P j).mass (fun x => wu (-v + x)) = ((Pu j).s09translate v).mass
          (fun x => wu (-v + x)) := by
        apply PolygonalTrace.mass_congr_trace
        rw [PolygonalTrace.trace_s09translate, himg]
      rw [heq, hmass]

/-- **Affine restoration of net data** along `y ↦ v + r • y`. -/
theorem netAttaches_of_unit_affine (v : Space d) {r : ℝ} (hr : 0 < r) {ρ₀ ρ₁ : ℝ}
    {w wu : Space d → ℝ≥0∞} {Au Wu : Set (Space d)} {Ku : PolygonalTrace (Space d)}
    {cu Kmu lo hi : ℝ≥0∞} (hunit : NetAttaches wu (0 : Space d) ρ₀ ρ₁ Au Ku cu Kmu)
    (hAW : Au ⊆ Wu) (hbandW : cbox (0 : Space d) ρ₁ \ obox (0 : Space d) ρ₀ ⊆ Wu)
    (hlo : ∀ y ∈ Wu, lo * wu y ≤ w (v + r • y))
    (hhi : ∀ y ∈ Wu, w (v + r • y) ≤ hi * wu y)
    (hlo0 : lo ≠ 0) (hlot : lo ≠ ⊤) (hhit : hi ≠ ⊤) :
    NetAttaches w v (r * ρ₀) (r * ρ₁)
        (blockHomothety v r '' ((fun x => v + x) '' Au)) ((Ku.s09translate v).homothety v hr.ne')
        (cu * hi * lo⁻¹) (ENNReal.ofReal r * (hi * Kmu)) ∧
      ((Ku.s09translate v).homothety v hr.ne').mass w ≤ ENNReal.ofReal r * (hi * Ku.mass wu) := by
  have ht := netAttaches_translate hunit v
  have hhom : ∀ y : Space d, blockHomothety v r (v + y) = v + r • y := by
    intro y
    simp only [blockHomothety, AffineMap.homothety_apply, vsub_eq_sub, vadd_eq_add,
      add_sub_cancel_left]
    abel
  have hback : ∀ x : Space d, v + (-v + x) = x := fun x => by abel
  have hcond : ∀ x ∈ (fun x => v + x) '' Wu, -v + x ∈ Wu ∧ blockHomothety v r x = v + r • (-v + x) := by
    rintro x ⟨y, hy, rfl⟩
    have hy' : -v + (v + y) = y := by abel
    refine ⟨by rw [hy']; exact hy, ?_⟩
    rw [hhom, hy']
  have hres := netAttaches_of_unit v hr ht (image_mono hAW) (Wu := (fun x => v + x) '' Wu)
    (by
      intro x hx
      refine ⟨-v + x, hbandW ⟨?_, ?_⟩, hback x⟩
      · rw [← add_mem_cbox_iff v, hback]; exact hx.1
      · rw [← add_mem_obox_iff v, hback]; exact hx.2)
    (fun x hx => by rw [(hcond x hx).2]; exact hlo _ (hcond x hx).1)
    (fun x hx => by rw [(hcond x hx).2]; exact hhi _ (hcond x hx).1) hlo0 hlot hhit
  refine ⟨hres.1, hres.2.trans (le_of_eq ?_)⟩
  congr 2
  rw [PolygonalTrace.mass_s09translate, PolygonalTrace.mass]
  congr 1
  funext y
  congr 1
  abel

end PositiveQMetric

#print axioms PositiveQMetric.netAttaches_translate
#print axioms PositiveQMetric.netAttaches_of_unit_affine
