import NonposCharge.Defs.S12b
import NonposCharge.Checks.S11

/-!
# Checks of the definitions for Section 12

`IsFar` (`𝒩_{ε,A}`) contains the pair `(|x-y|, 4|x-y|)` and no pair `(D,D)`; the confinement event increases with `ε`; the lower limit of a constant sequence is the family itself. (`HasContactProperty` and `sandwichSet` are checked in
`Checks/S10.lean`.)
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology TopologicalSpace
open PositiveQMetric HigherDimLQGMetric LQGMetric.MetricGeometry
open HigherDimLFPP.DGZ (cbox obox)
open HigherDimLQGMetric.DGZ
open scoped NNReal ENNReal

namespace NonposCharge

variable {d : ℕ}

/-- The internal distance is at most the length of a curve in the set. -/
theorem intDist_le_len {D : ExtMetric (Space d)} {U : Set (Space d)} {P : ℝ → Space d} {a b : ℝ} (h : D.IsCurve P a b)
    (hU : MapsTo P (Icc a b) U) : intDist D U (P a) (P b) ≤ D.len P a b :=
  internalEDist_le_curveLength h.1 h.2 fun t ht => ⟨P t, hU ht, rfl⟩

theorem ringR_subset_ringU : (ringR : Set (Space d)) ⊆ ringU := fun _ hx =>
  ⟨cbox_mono 0 (by norm_num) hx.1, fun h => hx.2 fun i => (h i).trans (by norm_num)⟩

/-- `(D,D) ∉ 𝒩_{ε,A}` : a path from `∂C_4` to `∂C_8` is not cheaper than the distance. -/
theorem not_isFar_self (ε A : ℝ) (D : ExtMetric (Space d)) : ¬ IsFar ε A D D := by
  rintro ⟨Q, a, b, hQ, hR, ha, hb, hlen, h⟩
  have h1 := h a b le_rfl hQ.1 le_rfl (Or.inl ⟨cbox_mono 0 (by norm_num) ha.1, fun h' => hb.2 fun i => (h' i).trans (by norm_num)⟩)
  have h2 := intDist_le_len hQ (hR.mono_right ringR_subset_ringU)
  have h3 : D.len Q a b ≠ ∞ := (hlen.trans_lt ENNReal.ofReal_lt_top).ne
  exact absurd (h1.trans_le h2) (not_lt.2 le_self_add)

/-- `(|x-y|, 4|x-y|) ∈ 𝒩_{ε,4}` for `ε < 6`, by the segment from `4e_0` to `8e_0`. -/
theorem isFar_eucl [NeZero d] {ε : ℝ} (hε : ε < 6) : IsFar ε 4 (eucl 1 : ExtMetric (Space d)) (eucl ⟨4, four_pos⟩) := by
  have h0 : ∀ s : ℝ, 4 ≤ s → |s - 0| = s := fun s hs => by rw [sub_zero, abs_of_nonneg (by linarith)]
  refine ⟨fun s => ray (s - 0), 4, 8, isCurve_ray _ _ (by norm_num), fun s hs => ⟨ray_mem_cbox.2 ((h0 s hs.1).trans_le hs.2), fun h => ?_⟩,
    ?_, ?_, ?_, fun s s' hs hss hs' h => ?_⟩
  · exact absurd (ray_mem_obox.1 h) (by rw [h0 s hs.1]; exact not_lt.2 hs.1)
  · simpa using ray_mem_lsph (d := d) (s := 4) (by norm_num)
  · simpa using ray_mem_lsph (d := d) (s := 8) (by norm_num)
  · rw [len_ray _ _ (by norm_num)]; norm_num
  · have h2 : 2 ≤ s' - s := by
      rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · have h3 := ray_mem_cbox.1 h1
        have h4 := not_lt.1 fun h' => h2 (ray_mem_obox.2 h')
        rw [h0 _ (by linarith)] at h3 h4
        linarith
      · have h3 := ray_mem_cbox.1 h1
        have h4 := not_lt.1 fun h' => h2 (ray_mem_obox.2 h')
        rw [h0 _ (by linarith)] at h3 h4
        linarith
    refine lt_of_lt_of_le ?_ (le_intDist _ _ _ _)
    rw [len_ray _ _ hss, eucl_ray _ _ hss]
    simp only [Positive.val_one, one_mul]
    rcases le_total 0 ε with h5 | h5
    · rw [← ENNReal.ofReal_add (by linarith) h5]
      exact (ENNReal.ofReal_lt_ofReal_iff (by linarith)).2 (by linarith)
    · rw [ENNReal.ofReal_of_nonpos h5, add_zero]
      exact (ENNReal.ofReal_lt_ofReal_iff (by linarith)).2 (by linarith)

/-- `𝒢_t(R,A,ε,m)` increases with `ε`. -/
theorem Setup.confineEvent_mono [NeZero d] {K : NoiseKernel d} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} (S : Setup K P) (ξ : ℝ) (t : ℝ≥0)
    (R A : ℕ) {ε ε' : ℝ} (h : ε ≤ ε') (m : ℕ) : S.confineEvent ξ t R A ε m ⊆ S.confineEvent ξ t R A ε' m := fun _ hω x hx y hy hA =>
  (hω x hx y hy hA).trans (add_le_add le_rfl (ENNReal.ofReal_le_ofReal h))

/-- The boxes `x + (-r,r)^d` are a basis of the neighborhoods of `x`. -/
theorem exists_obox_subset {x : Space d} {U : Set (Space d)} (hU : U ∈ 𝓝 x) : ∃ r : ℝ, 0 < r ∧ obox x r ⊆ U := by
  have h : WithLp.toLp 2 ⁻¹' U ∈ 𝓝 (WithLp.ofLp x) := (PiLp.continuous_toLp 2 _).continuousAt.preimage_mem_nhds hU
  obtain ⟨r, hr, hb⟩ := Metric.mem_nhds_iff.1 h
  exact ⟨r, hr, fun z hz => hb (a := WithLp.ofLp z) ((dist_pi_lt_iff hr).2 fun i => by rw [Real.dist_eq]; exact hz i)⟩

/-- The lower limit of a constant sequence is the family itself, because its members are lsc. -/
theorem lowerLim_const (M : FamLSC d) : lowerLim (fun _ => M) = M := by
  funext F
  refine Subtype.ext (funext fun p => ?_)
  change lowerLim (fun _ => M) F p = M F p
  rw [lowerLim_apply]
  simp only [liminf_const]
  apply le_antisymm
  · refine iSup₂_le fun r hr => ?_
    exact iInf_le_of_le p (iInf_le_of_le (fun i => by simpa using hr) (iInf_le _ fun i => by simpa using hr))
  · refine le_of_forall_lt fun c hc => ?_
    obtain ⟨c', hc1, hc2⟩ := exists_between hc
    have h1 := (M F).2 p c' hc2
    rw [nhds_prod_eq, nhds_subtype_eq_comap, nhds_subtype_eq_comap] at h1
    obtain ⟨U₁, ⟨V₁, hV₁, hU₁⟩, U₂, ⟨V₂, hV₂, hU₂⟩, h2⟩ := mem_prod_iff.1 h1
    obtain ⟨r₁, hr₁, hb₁⟩ := exists_obox_subset hV₁
    obtain ⟨r₂, hr₂, hb₂⟩ := exists_obox_subset hV₂
    refine hc1.trans_le (le_iSup₂_of_le (min r₁ r₂) (lt_min hr₁ hr₂) (le_iInf fun q => le_iInf fun hq1 => le_iInf fun hq2 => ?_))
    exact (h2 ⟨hU₁ (hb₁ fun i => (hq1 i).trans_le (min_le_left _ _)), hU₂ (hb₂ fun i => (hq2 i).trans_le (min_le_right _ _))⟩ : c' < M F q).le

end NonposCharge
