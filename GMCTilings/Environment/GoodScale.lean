import GMCTilings.Environment.Normal

/-!
# Good environments are stable under dilations about `0`

W5's `goodSet` is anchored at `0` (integer counts on balls about `0`, infinitely many points in the cones with vertex `0`, no two atoms
at the same distance from `0`, simple atoms). All four conditions are preserved by `x ↦ r⁻¹ x`, `r > 0`:

* `map_simPt_zero_mem_goodSet`, `simPair_zero_mem_goodPair`; so `nf p ∈ goodPair` for `p ∈ goodPair` (`nf_mem_goodPair`);
* `regPair_of_mem_goodPair`: good environments are regular.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped ENNReal NNReal

namespace GMCTilings.Environment

open GMCTilings GMCTilings.Voronoi GMCTilings.Poisson BouRabeeGwynne HigherDimLQGMetric

variable {d : ℕ} {N : Config (Euc d)}

/-- On `goodSet`, distinct atoms are at distinct distances from `0`. -/
lemma norm_ne_of_mem_goodSet (h : N ∈ goodSet d) {x y : Euc d} (hx : N {x} ≠ 0) (hy : N {y} ≠ 0) (hxy : x ≠ y) :
    ‖x‖ ≠ ‖y‖ := by
  intro hnorm
  obtain ⟨R, hR⟩ := exists_nat_ge ‖x‖
  have hxR : x ∈ closedBall (0 : Euc d) (R : ℝ) := by simpa using hR
  have hyR : y ∈ closedBall (0 : Euc d) (R : ℝ) := by simpa [← hnorm] using hR
  set M : Config (Euc d) := N.restrict (closedBall 0 (R : ℝ)) with hM
  have hfin : M univ ≠ ⊤ := by rw [hM, Measure.restrict_apply_univ]; exact measure_closedBall_ne_top_of_mem h R
  have htie := h.2.2.1 R
  rw [← hM, tieCount, finPart_of_ne_top hfin] at htie
  have hMx : M {x} = N {x} := by
    rw [hM, Measure.restrict_apply (measurableSet_singleton _), inter_eq_left.2 (singleton_subset_iff.2 hxR)]
  have hMy : M {y} = N {y} := by
    rw [hM, Measure.restrict_apply (measurableSet_singleton _), inter_eq_left.2 (singleton_subset_iff.2 hyR)]
  have hT : (x, y) ∈ tiePairs d := ⟨hnorm, hxy⟩
  have hg : Measurable fun p : Euc d × Euc d => (tiePairs d).indicator (1 : Euc d × Euc d → ℝ≥0∞) p :=
    measurable_one.indicator measurableSet_tiePairs
  have hpos : 0 < ∫⁻ a, ∫⁻ b, (tiePairs d).indicator 1 (a, b) ∂M ∂M := by
    calc (0 : ℝ≥0∞) < M {y} * M {x} := ENNReal.mul_pos (by rwa [hMy]) (by rwa [hMx])
      _ = ∫⁻ a in {x}, ∫⁻ b in {y}, (tiePairs d).indicator 1 (a, b) ∂M ∂M := by
          rw [lintegral_singleton, lintegral_singleton, Set.indicator_of_mem hT]
          simp
      _ ≤ ∫⁻ a in {x}, ∫⁻ b, (tiePairs d).indicator 1 (a, b) ∂M ∂M :=
          lintegral_mono fun a => setLIntegral_le_lintegral {y} _
      _ ≤ ∫⁻ a, ∫⁻ b, (tiePairs d).indicator 1 (a, b) ∂M ∂M := setLIntegral_le_lintegral {x} _
  rw [htie] at hpos
  exact lt_irrefl _ hpos

/-- **`goodSet` is stable under the dilations about `0`.** -/
theorem map_simPt_zero_mem_goodSet (hd : 1 ≤ d) (h : N ∈ goodSet d) {r : ℝ} (hr : 0 < r) :
    N.map (simPt 0 r) ∈ goodSet d := by
  classical
  have hm := measurable_simPt (d := d) 0 r
  -- masses of bounded sets are natural numbers
  have hnat : ∀ (R : ℕ) (T : Set (Euc d)), MeasurableSet T →
      ∃ k : ℕ, (N.map (simPt 0 r)).restrict (closedBall 0 (R : ℝ)) T = (k : ℝ≥0∞) := by
    intro R T hT
    rw [Measure.restrict_apply hT, Measure.map_apply hm (hT.inter measurableSet_closedBall)]
    obtain ⟨R', hR'⟩ := exists_nat_ge (r * R)
    refine exists_natCast_apply h (hm (hT.inter measurableSet_closedBall)) (R := R') ?_
    intro x hx
    have hx' : x ∈ simPt 0 r ⁻¹' closedBall (0 : Euc d) (R : ℝ) := hx.2
    rw [preimage_simPt_closedBall hr, smul_zero, zero_add] at hx'
    exact closedBall_subset_closedBall hR' hx'
  have hNG : ∀ R : ℕ, NatGood ((N.map (simPt 0 r)).restrict (closedBall 0 (R : ℝ)) : Config (Euc d)) := fun R =>
    ⟨hnat R univ MeasurableSet.univ, fun w => hnat R _ (measurableSet_cyl w)⟩
  have hsing : ∀ x, N.map (simPt 0 r) {x} ≤ 1 := fun x => by
    rw [Measure.map_apply hm (measurableSet_singleton x), preimage_simPt_singleton hr]
    exact singleton_le_one_of_mem_goodSet h _
  refine ⟨hNG, ?_, ?_, ?_⟩
  · -- cones
    intro q hq j
    rw [Measure.map_apply hm (measurableSet_dirCone _ _)]
    have e : simPt 0 r ⁻¹' dirCone q (1 / ((j : ℝ) + 1)) = dirCone q (1 / ((j : ℝ) + 1)) := by
      ext x
      simp only [mem_preimage, dirCone, mem_ofPred_eq, simPt, sub_zero]
      have hdir : dir (r⁻¹ • x) = dir x := by
        unfold dir
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hr), smul_smul, mul_inv, inv_inv]
        congr 1
        rw [mul_comm r, mul_assoc, mul_inv_cancel₀ hr.ne', mul_one]
      rw [hdir]
      constructor
      · rintro ⟨h1, h2⟩; exact ⟨fun e => h1 (by rw [e, smul_zero]), h2⟩
      · rintro ⟨h1, h2⟩; exact ⟨smul_ne_zero (inv_ne_zero hr.ne') h1, h2⟩
    rw [e]
    exact h.2.1 q hq j
  · -- no ties
    intro R
    obtain ⟨n, z, hz⟩ := isPointMeasure_of_natGood (hNG R)
    have hfin : ((N.map (simPt 0 r)).restrict (closedBall 0 (R : ℝ)) : Config (Euc d)) univ ≠ ⊤ := by
      rw [hz]; simp [Measure.finsetSum_apply]
    rw [tieCount, finPart_of_ne_top hfin, hz,
      lintegral_lintegral_sum_dirac z (measurable_one.indicator measurableSet_tiePairs)]
    refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
    refine Set.indicator_of_notMem (fun hT => ?_) _
    obtain ⟨hnorm, hne⟩ := hT
    -- `z i`, `z j` are atoms of the dilated configuration
    have hatom : ∀ k, N {r • z k} ≠ 0 := by
      intro k
      have h1 : ((N.map (simPt 0 r)).restrict (closedBall 0 (R : ℝ)) : Config (Euc d)) {z k} ≠ 0 := by
        rw [hz, Measure.finsetSum_apply]
        refine ne_of_gt (lt_of_lt_of_le ?_ (Finset.single_le_sum (fun _ _ => bot_le) (Finset.mem_univ k)))
        simp
      have h2 := ne_of_gt (lt_of_lt_of_le (pos_iff_ne_zero.2 h1) (Measure.restrict_apply_le _ _))
      rw [Measure.map_apply hm (measurableSet_singleton _), preimage_simPt_singleton hr, zero_add] at h2
      exact h2
    refine norm_ne_of_mem_goodSet h (hatom i) (hatom j) (fun e => hne ?_) ?_
    · exact smul_right_injective _ hr.ne' e
    · rw [norm_smul, norm_smul, hnorm]
  · -- simple atoms
    intro R
    rw [diagCount_eq_of_singleton_le_one (isPointMeasure_of_natGood (hNG R)) (fun x =>
      (Measure.restrict_apply_le _ _).trans (hsing x)), Measure.restrict_apply_univ]

end GMCTilings.Environment
