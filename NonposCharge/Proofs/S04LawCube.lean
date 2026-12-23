import NonposCharge.Defs.S09

/-!
# Polycubes around compact connected sets

`exists_polycube`: a nonempty compact connected subset `C` of an open set `U` is contained in the interior of a polycube `F ⊆ U`, and `F` is connected.
Used for Lemma 12.9 (`lem:sandwich`).
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology TopologicalSpace
open PositiveQMetric
open HigherDimLFPP.Perc (Zd)

namespace NonposCharge.Proofs

variable {d : ℕ}

theorem dist_le_of_mem_gridCube {s : ℝ} {v : Zd d} {x y : Space d} (hx : x ∈ gridCube s v) (hy : y ∈ gridCube s v) :
    dist x y ≤ √d * (2 : ℝ) ^ (-s) := by
  have h2 : (0 : ℝ) < (2 : ℝ) ^ (-s) := Real.rpow_pos_of_pos (by norm_num) _
  rw [EuclideanSpace.dist_eq]
  refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
  rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg d)]
  calc ∑ i, dist (x i) (y i) ^ 2 ≤ ∑ _i : Fin d, ((2 : ℝ) ^ (-s)) ^ 2 := by
        refine Finset.sum_le_sum fun i _ => pow_le_pow_left₀ dist_nonneg ?_ 2
        have h3 := hx i; have h4 := hy i
        rw [Real.dist_eq, abs_le]
        constructor <;> nlinarith
    _ = d * ((2 : ℝ) ^ (-s)) ^ 2 := by simp

theorem exists_mem_gridCube (s : ℝ) (x : Space d) : ∃ v : Zd d, x ∈ gridCube s v := by
  have h2 : (0 : ℝ) < (2 : ℝ) ^ (-s) := Real.rpow_pos_of_pos (by norm_num) _
  refine ⟨fun i => ⌊x i / (2 : ℝ) ^ (-s)⌋, fun i => ⟨?_, ?_⟩⟩
  · have h := (le_div_iff₀ h2).1 (Int.floor_le (x i / (2 : ℝ) ^ (-s))); rwa [mul_comm]
  · have h := (div_lt_iff₀ h2).1 (Int.lt_floor_add_one (x i / (2 : ℝ) ^ (-s))); rw [mul_comm]; exact h.le

theorem interior_gridCube_nonempty (s : ℝ) (v : Zd d) : (interior (gridCube s v)).Nonempty := by
  have h2 : (0 : ℝ) < (2 : ℝ) ^ (-s) := Real.rpow_pos_of_pos (by norm_num) _
  let c : Space d := WithLp.toLp 2 fun i => (2 : ℝ) ^ (-s) * (v i + 1 / 2)
  have ho : IsOpen {x : Space d | ∀ i, (2 : ℝ) ^ (-s) * v i < x i ∧ x i < (2 : ℝ) ^ (-s) * (v i + 1)} := by
    simp only [ofPred_forall]
    exact isOpen_iInter_of_finite fun i => (isOpen_lt continuous_const (EuclideanSpace.proj i).continuous).inter
      (isOpen_lt (EuclideanSpace.proj i).continuous continuous_const)
  refine ⟨c, interior_maximal (fun x hx i => ⟨(hx i).1.le, (hx i).2.le⟩) ho fun i => ?_⟩
  change (2 : ℝ) ^ (-s) * v i < (2 : ℝ) ^ (-s) * (v i + 1 / 2) ∧ (2 : ℝ) ^ (-s) * (v i + 1 / 2) < (2 : ℝ) ^ (-s) * (v i + 1)
  constructor <;> nlinarith

theorem finite_gridCube_meets (s : ℝ) {B : Set (Space d)} (hB : Bornology.IsBounded B) :
    {v : Zd d | (gridCube s v ∩ B).Nonempty}.Finite := by
  have h2 : (0 : ℝ) < (2 : ℝ) ^ (-s) := Real.rpow_pos_of_pos (by norm_num) _
  obtain ⟨M, hM⟩ := hB.exists_norm_le
  obtain ⟨N, hN⟩ := exists_nat_ge (M / (2 : ℝ) ^ (-s) + 1)
  have hN' : M + (2 : ℝ) ^ (-s) ≤ N * (2 : ℝ) ^ (-s) := by
    have h := mul_le_mul_of_nonneg_right hN h2.le
    rwa [add_mul, div_mul_cancel₀ _ h2.ne', one_mul] at h
  refine (Set.Finite.pi' fun _ : Fin d => Set.finite_Icc (-(N : ℤ)) N).subset ?_
  rintro v ⟨x, hx, hxB⟩ i
  have h3 := abs_le.1 ((PiLp.norm_apply_le x i).trans (hM x hxB))
  have h4 := hx i
  constructor
  · have : (-(N : ℝ)) ≤ v i := le_of_mul_le_mul_left (by nlinarith) h2
    exact_mod_cast this
  · have : (v i : ℝ) ≤ N := le_of_mul_le_mul_left (by nlinarith) h2
    exact_mod_cast this

/-- A compact connected set in an open set `U` is in the interior of a connected polycube in `U`. -/
theorem exists_polycube {C U : Set (Space d)} (hC : IsCompact C) (hCc : IsConnected C) (hU : IsOpen U) (hCU : C ⊆ U) :
    ∃ F : Polycube d, C ⊆ interior (F : Set (Space d)) ∧ (F : Set (Space d)) ⊆ U ∧ IsConnected (F : Set (Space d)) := by
  obtain ⟨δ, hδ, hδU⟩ := hC.exists_thickening_subset_open hU hCU
  obtain ⟨k, hk⟩ : ∃ k : ℕ, √d * (2 : ℝ) ^ (-((k : ℤ) : ℝ)) < δ / 2 := by
    have h : Tendsto (fun k : ℕ => √d * (1 / 2 : ℝ) ^ k) atTop (𝓝 (√d * 0)) :=
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).const_mul _
    rw [mul_zero] at h
    obtain ⟨k, hk⟩ := (h.eventually (gt_mem_nhds (half_pos hδ))).exists
    refine ⟨k, ?_⟩
    rwa [Int.cast_natCast, Real.rpow_neg (by norm_num), Real.rpow_natCast, ← inv_pow, ← one_div]
  set s : ℝ := ((k : ℤ) : ℝ) with hs
  set O : Set (Space d) := Metric.thickening (δ / 2) C with hO
  have hOo : IsOpen O := Metric.isOpen_thickening
  have hCO : C ⊆ O := Metric.self_subset_thickening (half_pos hδ) C
  have hfin := finite_gridCube_meets s (hC.isBounded.thickening (δ := δ / 2))
  set T : Finset (ℤ × Zd d) := hfin.toFinset.image fun v => ((k : ℤ), v) with hT
  have hmem : ∀ x, x ∈ cubeUnion T ↔ ∃ v : Zd d, (gridCube s v ∩ O).Nonempty ∧ x ∈ gridCube s v := fun x => by
    simp [cubeUnion, hT, hs, hO]
  have hOF : O ⊆ cubeUnion T := fun x hx => by
    obtain ⟨v, hv⟩ := exists_mem_gridCube s x
    exact (hmem x).2 ⟨v, ⟨x, hv, hx⟩, hv⟩
  have hOc : IsConnected O := by
    obtain ⟨c, hc⟩ := hCc.nonempty
    refine ⟨⟨c, hCO hc⟩, isPreconnected_of_forall c fun y hy => ?_⟩
    obtain ⟨z, hz, hyz⟩ := Metric.mem_thickening_iff.1 hy
    have hb : Metric.ball z (δ / 2) ⊆ O := fun w hw => Metric.mem_thickening_iff.2 ⟨z, hz, hw⟩
    exact ⟨C ∪ Metric.ball z (δ / 2), union_subset hCO hb, Or.inl hc, Or.inr hyz,
      hCc.isPreconnected.union z hz (Metric.mem_ball_self (half_pos hδ)) (convex_ball z _).isPreconnected⟩
  -- the interiors of the cubes together with `O`
  set A : Set (Space d) := O ∪ ⋃ v ∈ {v : Zd d | (gridCube s v ∩ O).Nonempty}, interior (gridCube s v) with hA
  have hcl : ∀ v : Zd d, gridCube s v ⊆ closure (interior (gridCube s v)) := fun v => by
    rw [(convex_gridCube s v).closure_interior_eq_closure_of_nonempty_interior (interior_gridCube_nonempty s v)]
    exact subset_closure
  have hAc : IsConnected A := by
    obtain ⟨c, hc⟩ := hOc.nonempty
    refine ⟨⟨c, Or.inl hc⟩, isPreconnected_of_forall c fun y hy => ?_⟩
    rcases hy with hy | hy
    · exact ⟨O, subset_union_left, hc, hy, hOc.isPreconnected⟩
    · obtain ⟨v, hv, hyv⟩ := mem_iUnion₂.1 hy
      obtain ⟨z, hzv, hz⟩ := hv
      obtain ⟨w, hwO, hw⟩ := mem_closure_iff.1 (hcl v hzv) O hOo hz
      exact ⟨O ∪ interior (gridCube s v), union_subset_union_right _ (subset_biUnion_of_mem (u := fun v => interior (gridCube s v))
        (show v ∈ {v : Zd d | (gridCube s v ∩ O).Nonempty} from ⟨z, hzv, hz⟩)), Or.inl hc, Or.inr hyv,
        hOc.isPreconnected.union w hwO hw (convex_gridCube s v).interior.isPreconnected⟩
  have hAF : A ⊆ interior (cubeUnion T) := union_subset (interior_maximal hOF hOo) (iUnion₂_subset fun v hv =>
    interior_mono fun x hx => (hmem x).2 ⟨v, hv, hx⟩)
  have hFA : cubeUnion T ⊆ closure A := fun x hx => by
    obtain ⟨v, hv, hxv⟩ := (hmem x).1 hx
    exact closure_mono (subset_union_of_subset_right (subset_biUnion_of_mem (u := fun v => interior (gridCube s v)) hv) _) (hcl v hxv)
  refine ⟨⟨⟨cubeUnion T, isClosed_cubeUnion T⟩, ⟨T, rfl⟩, hAc.subset_closure hAF (interior_subset.trans hFA)⟩,
    hCO.trans (interior_maximal hOF hOo), fun x hx => hδU ?_, hAc.subset_closure (hAF.trans interior_subset) hFA⟩
  obtain ⟨v, ⟨z, hzv, hz⟩, hxv⟩ := (hmem x).1 hx
  obtain ⟨c, hc, hzc⟩ := Metric.mem_thickening_iff.1 hz
  refine Metric.mem_thickening_iff.2 ⟨c, hc, ?_⟩
  have h1 := dist_le_of_mem_gridCube hxv hzv
  linarith [dist_triangle x z c]

end NonposCharge.Proofs
