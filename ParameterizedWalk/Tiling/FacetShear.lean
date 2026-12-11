import ParameterizedWalk.Tiling.StarVolume
import BouRabeeGwynne.Section3CylinderVolume

/-!
# The sheared cylinder over a contact

Blueprint W2 Lemma 3.3, (3.23): `Vol_d({x + t n : x ∈ H_e, t ∈ [0, A]}) = A Vol_{d-1}(H_e) |⟨n, (v-w)/‖v-w‖⟩|`.

The proof slices by the hyperplanes parallel to the contact: each slice is a translate of `H_e` or empty.
-/

open scoped BigOperators ENNReal NNReal MeasureTheory Topology
open MeasureTheory

namespace ParameterizedWalk.CellGeometry

open BouRabeeGwynne

variable {d : ℕ} {T : OrthogonalTiling d}

/-- The inner product with the unit normal is constant on a contact. -/
private lemma exists_inner_unit_eq_of_adj (hd : 1 ≤ d) {v w : T.V} (hvw : T.adj v w) :
    ∃ h₀ : ℝ, ∀ x ∈ T.facet v w, inner ℝ (T.unitEdgeDirection v w) x = h₀ := by
  obtain ⟨r, -, -, hbase⟩ := T.exists_facet_height hd hvw
  refine ⟨‖T.pos w - T.pos v‖⁻¹ * (r * inner ℝ (T.pos w - T.pos v) (T.pos w - T.pos v) +
    inner ℝ (T.pos w - T.pos v) (T.pos v)), fun x hx => ?_⟩
  have h := (mem_perpendicularSlice (T.pos v) (T.pos w - T.pos v) x r).mp (hbase hx)
  rw [inner_sub_right] at h
  rw [OrthogonalTiling.unitEdgeDirection, inner_smul_left]
  simp only [conj_trivial]
  congr 1
  linarith

/-- **Paper Lemma 3.3; blueprint W2 Lemma 3.3, (3.23)**, for every vector `n` and every `A` (both sides vanish for `A < 0`). -/
theorem volume_sheared_facet (hd : 1 ≤ d) {v w : T.V} (hvw : T.adj v w) (n : Euc d) (A : ℝ) :
    volume ((fun q : Euc d × ℝ => q.1 + q.2 • n) '' (T.facet v w ×ˢ Set.Icc 0 A)) =
      ENNReal.ofReal (A * |inner ℝ n (T.unitEdgeDirection v w)|) * T.facetVolume v w := by
  classical
  set ν := T.unitEdgeDirection v w with hν
  have hνnorm : ‖ν‖ = 1 := T.norm_unitEdgeDirection hvw
  have hν0 : ν ≠ 0 := by
    intro h
    rw [h, norm_zero] at hνnorm
    exact zero_ne_one hνnorm
  have hνν : inner ℝ ν ν = 1 := by
    rw [real_inner_self_eq_norm_sq, hνnorm]; norm_num
  obtain ⟨h₀, hh₀'⟩ := exists_inner_unit_eq_of_adj hd hvw
  have hh₀ : ∀ x ∈ T.facet v w, inner ℝ ν x = h₀ := hh₀'
  set S := (fun q : Euc d × ℝ => q.1 + q.2 • n) '' (T.facet v w ×ˢ Set.Icc 0 A) with hS
  have hScomp : IsCompact S :=
    ((T.toTilingData.facet_compact v w).prod isCompact_Icc).image (by fun_prop)
  set γ := inner ℝ ν n with hγ
  have hγcomm : inner ℝ n ν = γ := real_inner_comm _ _
  have hvolume : volume S = ∫⁻ t : ℝ, μHE[d - 1] (S ∩ perpendicularSlice 0 ν t) := by
    have h := EuclideanGeometry.euclideanHausdorffMeasure_eq_lintegral (0 : Euc d) hν0
      hScomp.measurableSet
    simp only [finrank_euclideanSpace_fin, vadd_eq_add] at h
    rw [EuclideanSpace.euclideanHausdorffMeasure_eq_volume, ← ofReal_norm, hνnorm] at h
    simpa [perpendicularSlice] using h
  have hmem (y : Euc d) (t : ℝ) : y ∈ perpendicularSlice 0 ν t ↔ inner ℝ ν y = t := by
    rw [mem_perpendicularSlice, sub_zero, hνν, mul_one]
  rw [hγcomm, hvolume]
  by_cases hγ0 : γ = 0
  · -- `S` lies in one hyperplane
    have hzero : ∀ t : ℝ, t ≠ h₀ → μHE[d - 1] (S ∩ perpendicularSlice 0 ν t) = 0 := by
      intro t ht
      convert measure_empty (μ := (μHE[d - 1] : Measure (Euc d)))
      ext y
      simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false, not_and]
      rintro ⟨⟨x, τ⟩, ⟨hx, -⟩, rfl⟩ hy
      refine ht ?_
      rw [← (hmem _ _).mp hy]
      simp only [inner_add_right, inner_smul_right, hh₀ x hx, ← hγ, hγ0, mul_zero, add_zero]
    have hae : (fun t : ℝ => μHE[d - 1] (S ∩ perpendicularSlice 0 ν t)) =ᵐ[volume] fun _ => 0 := by
      have hne : ∀ᵐ t : ℝ ∂volume, t ≠ h₀ := by
        simp [ae_iff, Set.ofPred_eq_eq_singleton]
      filter_upwards [hne] with t ht
      exact hzero t ht
    rw [lintegral_congr_ae hae]
    simp [hγ0]
  · -- each slice is a translate of the contact or empty
    let B : Set ℝ := {t | (t - h₀) / γ ∈ Set.Icc 0 A}
    have hslice (t : ℝ) : μHE[d - 1] (S ∩ perpendicularSlice 0 ν t) =
        B.indicator (fun _ => T.facetVolume v w) t := by
      by_cases ht : t ∈ B
      · rw [Set.indicator_of_mem ht]
        have hset : S ∩ perpendicularSlice 0 ν t =
            (fun x => x + ((t - h₀) / γ) • n) '' T.facet v w := by
          ext y
          constructor
          · rintro ⟨⟨⟨x, τ⟩, ⟨hx, hτ⟩, rfl⟩, hy⟩
            have h1 := (hmem _ _).mp hy
            simp only [inner_add_right, inner_smul_right, hh₀ x hx, ← hγ] at h1
            have hτeq : τ = (t - h₀) / γ := by
              field_simp
              linarith
            exact ⟨x, hx, by simp only [hτeq]⟩
          · rintro ⟨x, hx, rfl⟩
            refine ⟨⟨(x, (t - h₀) / γ), ⟨hx, ht⟩, rfl⟩, (hmem _ _).mpr ?_⟩
            simp only [inner_add_right, inner_smul_right, hh₀ x hx, ← hγ]
            field_simp
            ring
        rw [hset]
        exact (isometry_add_right _).euclideanHausdorffMeasure_image _
      · rw [Set.indicator_of_notMem ht]
        convert measure_empty (μ := (μHE[d - 1] : Measure (Euc d)))
        ext y
        simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false, not_and]
        rintro ⟨⟨x, τ⟩, ⟨hx, hτ⟩, rfl⟩ hy
        have h1 := (hmem _ _).mp hy
        simp only [inner_add_right, inner_smul_right, hh₀ x hx, ← hγ] at h1
        refine ht ?_
        change (t - h₀) / γ ∈ Set.Icc 0 A
        have hτeq : (t - h₀) / γ = τ := by
          field_simp
          linarith
        rw [hτeq]
        exact hτ
    have hBm : MeasurableSet B :=
      measurableSet_Icc.preimage ((measurable_id.sub_const _).div_const _)
    have hBvol : volume B = ENNReal.ofReal (A * |γ|) := by
      rcases lt_or_gt_of_ne hγ0 with hneg | hpos
      · have hset : B = Set.Icc (h₀ + γ * A) h₀ := by
          ext t
          simp only [B, Set.mem_ofPred_eq, Set.mem_Icc]
          rw [div_nonneg_iff, div_le_iff_of_neg hneg]
          constructor
          · rintro ⟨h1, h2⟩
            rcases h1 with h1 | h1
            · exact absurd h1.2 (not_le.mpr hneg)
            · constructor <;> linarith [h1.1]
          · rintro ⟨h1, h2⟩
            exact ⟨Or.inr ⟨by linarith, hneg.le⟩, by linarith⟩
        rw [hset, Real.volume_Icc, abs_of_neg hneg]
        congr 1
        ring
      · have hset : B = Set.Icc h₀ (h₀ + γ * A) := by
          ext t
          simp only [B, Set.mem_ofPred_eq, Set.mem_Icc]
          rw [div_nonneg_iff, div_le_iff₀ hpos]
          constructor
          · rintro ⟨h1, h2⟩
            rcases h1 with h1 | h1
            · constructor <;> linarith [h1.1]
            · exact absurd h1.2 (not_le.mpr hpos)
          · rintro ⟨h1, h2⟩
            exact ⟨Or.inl ⟨by linarith, hpos.le⟩, by linarith⟩
        rw [hset, Real.volume_Icc, abs_of_pos hpos]
        congr 1
        ring
    simp_rw [hslice]
    rw [lintegral_indicator_const hBm, hBvol, mul_comm]

end ParameterizedWalk.CellGeometry
