import PositiveQMetric.S11.BoundaryEnvelope
import PositiveQMetric.S11.DyadicCubes
import HigherDimLQGMetric.Metric.ContMetric
import PositiveQMetric.Appendix.A34

/-!
# Identifying the retained epigraph coordinate

SV-11.7, paper Proposition 12.3 and (12.5), text lines 2243–2260.
The compact epigraph coordinate retained in SV-11.2 is identified with the
literal envelope. This gives its recovery endpoints and random-element
measurability without using point evaluations to generate the epigraph Borel
sigma-field. The compact-minimum argument below avoids a separate slow
diagonal construction of recovery endpoints.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology
open scoped ENNReal

namespace PositiveQMetric

/-- Compact minima cannot increase when passing from convergent scalar minima
to the lower epigraph limit. This argument applies to varying distances. -/
theorem exists_compact_min_le_epiLimit {X : Type*} [MetricSpace X]
    [LocallyCompactSpace X] [SecondCountableTopology X]
    (F : ℕ → Appendix.EpigraphFun X) (E : Appendix.EpigraphFun X)
    (hF : Appendix.EpigraphFun.EpiConverges F E)
    {K : Set X} (hK : IsCompact K) (hne : K.Nonempty) {b : ℝ≥0∞}
    (hb : Tendsto (fun n => ⨅ z ∈ K, F n z) atTop (𝓝 b)) :
    ∃ z ∈ K, E z ≤ b := by
  choose z hz hmin using fun n =>
    ((F n).2.lowerSemicontinuousOn K).exists_isMinOn hne hK
  have heq (n : ℕ) : F n (z n) = ⨅ w ∈ K, F n w := by
    apply le_antisymm
    · exact le_iInf fun w => le_iInf fun hw => hmin n hw
    · exact iInf_le_of_le (z n) (iInf_le_of_le (hz n) le_rfl)
  obtain ⟨w, hw, φ, hφ, hzw⟩ := hK.tendsto_subseq hz
  refine ⟨w, hw, ?_⟩
  have hlow := (hF.comp_strictMono hφ).1 (z ∘ φ) w hzw
  have hlim : Tendsto (fun n => F (φ n) (z (φ n))) atTop (𝓝 b) := by
    simpa only [heq, Function.comp_def] using hb.comp hφ.tendsto_atTop
  exact hlow.trans_eq hlim.liminf_eq

/-- Any choice from the closed canonical cubes converges to their center. -/
theorem boundaryDyadicCube_tendsto {d : ℕ} (x : Space d) (z : ℕ → Space d)
    (hz : ∀ m, z m ∈ closure (boundaryDyadicCube m x).openSet) :
    Tendsto z atTop (𝓝 x) := by
  refine tendsto_nhds.mpr fun U hU hxU => ?_
  filter_upwards [boundaryDyadicCube_eventually_subset x hU hxU] with m hm
  exact hm (hz m)

/-- Every positive-radius rational cube in positive dimension has a boundary. -/
theorem rationalCube_frontier_nonempty {d : ℕ} (hd : 0 < d) (V : RationalCube d) :
    (frontier V.openSet).Nonempty := by
  apply nonempty_frontier_iff.mpr
  refine ⟨⟨_, V.center_mem⟩, ?_⟩
  intro hV
  let i : Fin d := ⟨0, hd⟩
  let z : Space d := WithLp.toLp 2 (fun j => HigherDimLFPP.ratPt V.1 j + (V.2.1 : ℝ) + 1)
  have hz : z ∈ V.openSet := by rw [hV]; trivial
  have hi := hz i
  change |HigherDimLFPP.ratPt V.1 i + (V.2.1 : ℝ) + 1 - HigherDimLFPP.ratPt V.1 i| <
    (V.2.1 : ℝ) at hi
  have hr : 0 < (V.2.1 : ℝ) := by exact_mod_cast V.2.2
  rw [show HigherDimLFPP.ratPt V.1 i + (V.2.1 : ℝ) + 1 - HigherDimLFPP.ratPt V.1 i =
    (V.2.1 : ℝ) + 1 by ring, abs_of_pos (by linarith)] at hi
  linarith

/-- Once the lower inequality is proved for the envelope, identifying the
retained epigraph coordinate needs only compact boundary minima. -/
theorem boundaryEnvelope_eq_retainedEpi {d : ℕ} (hd : 0 < d)
    (b : RationalCube d → RationalCube d → ℝ≥0∞)
    (F : ℕ → Appendix.EpigraphFun (Space d × Space d))
    (E : Appendix.EpigraphFun (Space d × Space d))
    (hF : Appendix.EpigraphFun.EpiConverges F E)
    (hself : ∀ n x, F n (x, x) = 0)
    (hboundary : ∀ V W : RationalCube d,
      Tendsto (fun n => ⨅ u ∈ frontier V.openSet, ⨅ v ∈ frontier W.openSet,
        F n (u, v)) atTop (𝓝 (b V W)))
    (hlower : ∀ (z : ℕ → Space d × Space d) (p : Space d × Space d),
      Tendsto z atTop (𝓝 p) → boundaryEnvelope b p.1 p.2 ≤
        liminf (fun n => F n (z n)) atTop) (x y : Space d) :
    boundaryEnvelope b x y = E (x, y) := by
  apply le_antisymm
  · obtain ⟨z, hz, hrec⟩ := hF.2 (x, y)
    exact (hlower z (x, y) hz).trans_eq hrec.liminf_eq
  · by_cases hxy : x = y
    · subst y
      rw [boundaryEnvelope_self]
      have h := hF.1 (fun _ => (x, x)) (x, x) tendsto_const_nhds
      simpa only [hself, liminf_const] using h
    · have hmin (m : ℕ) : ∃ u ∈ frontier (boundaryDyadicCube m x).openSet,
          ∃ v ∈ frontier (boundaryDyadicCube m y).openSet,
            E (u, v) ≤ b (boundaryDyadicCube m x) (boundaryDyadicCube m y) := by
        let V := boundaryDyadicCube m x
        let W := boundaryDyadicCube m y
        have hV : IsCompact (frontier V.openSet) :=
          V.isCompact_closure.of_isClosed_subset isClosed_frontier frontier_subset_closure
        have hW : IsCompact (frontier W.openSet) :=
          W.isCompact_closure.of_isClosed_subset isClosed_frontier frontier_subset_closure
        have hne := (rationalCube_frontier_nonempty hd V).prod
          (rationalCube_frontier_nonempty hd W)
        have hb' : Tendsto (fun n => ⨅ z ∈ frontier V.openSet ×ˢ frontier W.openSet,
            F n z) atTop (𝓝 (b V W)) := by
          have heq (n : ℕ) : (⨅ z ∈ frontier V.openSet ×ˢ frontier W.openSet, F n z) =
              ⨅ u ∈ frontier V.openSet, ⨅ v ∈ frontier W.openSet, F n (u, v) := by
            apply le_antisymm
            · exact le_iInf fun u => le_iInf fun hu => le_iInf fun v => le_iInf fun hv =>
                iInf_le_of_le (u, v) (iInf_le_of_le ⟨hu, hv⟩ le_rfl)
            · exact le_iInf fun z => le_iInf fun hz => iInf_le_of_le z.1
                (iInf_le_of_le hz.1 (iInf_le_of_le z.2 (iInf_le_of_le hz.2 le_rfl)))
          simpa only [heq] using hboundary V W
        obtain ⟨⟨u, v⟩, huv, hcost⟩ := exists_compact_min_le_epiLimit F E hF
          (hV.prod hW) hne hb'
        exact ⟨u, huv.1, v, huv.2, hcost⟩
      choose u hu v hv hcost using hmin
      have hu' := boundaryDyadicCube_tendsto x u fun m => frontier_subset_closure (hu m)
      have hv' := boundaryDyadicCube_tendsto y v fun m => frontier_subset_closure (hv m)
      apply (E.2.isClosed_preimage (boundaryEnvelope b x y)).mem_of_tendsto
        (hu'.prodMk_nhds hv')
      obtain ⟨V, W, hxV, hyW, hVW⟩ := exists_disjoint_rationalCube_pair hxy
      filter_upwards [boundaryDyadicCube_eventually_subset x V.isOpen hxV,
        boundaryDyadicCube_eventually_subset y W.isOpen hyW] with m hm hn
      have hdis : Disjoint (boundaryDyadicCube m x).openSet
          (boundaryDyadicCube m y).openSet :=
        hVW.mono (fun z hz => subset_closure (hm (subset_closure hz)))
          (fun z hz => subset_closure (hn (subset_closure hz)))
      exact (hcost m).trans (le_boundaryEnvelope b hdis
        (boundaryDyadicCube_mem m x) (boundaryDyadicCube_mem m y))

end PositiveQMetric

#print axioms PositiveQMetric.exists_compact_min_le_epiLimit
#print axioms PositiveQMetric.boundaryEnvelope_eq_retainedEpi
