import NonposCharge.Proofs.S13Gdf

/-!
# Theorem 13.8 (`thm:exist`), part B: `η ↦ D_η` is Borel, and the locality (A2)

`measurable_map`: from Lemma 13.3. `exists_local`: `inf_{F ⊂ U} M_*^F[η](x,y)` is a Borel function of `η|_U`. For `F ⊂ U` and large `n` the function `S_nη` on `F` depends on `η|_U` only; it is multiplied by a cutoff which is
`1` on `F`, and `d_n^F[η]` depends only on the values on `F` (`seqFam_congr`).
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology TopologicalSpace
open PositiveQMetric PositiveQMetric.S01 HigherDimLQGMetric
open scoped NNReal ENNReal

namespace NonposCharge.Proofs.Exi13

variable {d : ℕ}

theorem measurable_smoothC (ψ : Test d) : Measurable (smoothC ψ) :=
  ContinuousMap.measurable_iff_eval.2 fun _ => measurable_distOn_apply _

variable {K : NoiseKernel d}

/-- `η ↦ D_η` is a Borel map. -/
theorem measurable_map {ξ : ℝ} (hξ : 0 < ξ) (A : EtaData K) : Measurable (A.map ξ) := by
  obtain ⟨h1, h2⟩ := lower_limit_borel (d := d) hξ
  have h3 : @Measurable _ (LSC d) _ (borel _) fun η : Distribution d => dSharp (lowerLim (A.fam ξ η)) :=
    (h2 A.c).2.1.comp (measurable_pi_iff.2 fun n => ContinuousMap.measurable_iff_eval.2 fun x =>
      ((ContinuousMap.measurable_iff_eval.1 (measurable_smoothC (A.Ψ.cut A.θ (A.t n)))) x).add_const _)
  have h4 : MeasurableSet {η : Distribution d | SupercriticalLQGUniqueness.IsExtMetric (dSharp (lowerLim (A.fam ξ η)) : Space d × Space d → ℝ≥0∞)} := h3 h1
  refine measurable_of_isOpen fun O hO => ?_
  obtain ⟨V, hV, rfl⟩ := LSCMetric.isEmbedding_toEpigraph.isOpen_iff.1 hO
  have h5 : MeasurableSet {η : Distribution d | dSharp (lowerLim (A.fam ξ η)) ∈ V} := h3 (MeasurableSpace.measurableSet_generateFrom hV)
  have e : A.map ξ ⁻¹' (LSCMetric.toEpigraph ⁻¹' V) =
      ({η : Distribution d | SupercriticalLQGUniqueness.IsExtMetric (dSharp (lowerLim (A.fam ξ η)) : Space d × Space d → ℝ≥0∞)} ∩ {η | dSharp (lowerLim (A.fam ξ η)) ∈ V}) ∪
      ({η : Distribution d | SupercriticalLQGUniqueness.IsExtMetric (dSharp (lowerLim (A.fam ξ η)) : Space d × Space d → ℝ≥0∞)}ᶜ ∩ {_η | (euclidLSC : LSCMetric (Space d)).toEpigraph ∈ V}) := by
    ext η
    simp only [mem_preimage, mem_union, mem_inter_iff, mem_compl_iff, mem_ofPred_eq]
    by_cases h : SupercriticalLQGUniqueness.IsExtMetric (dSharp (lowerLim (A.fam ξ η)) : Space d × Space d → ℝ≥0∞)
    · have h6 : (A.map ξ η).toEpigraph = dSharp (lowerLim (A.fam ξ η)) := congrArg LSCMetric.toEpigraph (show A.map ξ η = ⟨dSharp (lowerLim (A.fam ξ η)), h, (dSharp (lowerLim (A.fam ξ η))).2⟩ from dite_eq_left h)
      simp [h, h6]
    · have h6 : A.map ξ η = euclidLSC := dite_eq_right h
      simp [h, h6]
  rw [e]
  exact (h4.inter h5).union (h4.compl.inter (MeasurableSet.const _))

/-- `D_u(·,·;F)` depends on the values of `u` on `F` only. -/
theorem seqFam_congr {ξ : ℝ} (hξ : 0 ≤ ξ) (c : ℕ → PosReal) {u v : ℕ → C(Space d, ℝ)} {n : ℕ} {F : Polycube d}
    (h : ∀ x ∈ (F : Set (Space d)), u n x = v n x) : seqFam ξ c u n F = seqFam ξ c v n F := by
  refine Appendix.EpigraphFun.ext fun p => le_antisymm ?_ ?_
  · simpa using Gdf13.seqFam_le hξ c (ε := 0) (fun x hx => by rw [h x hx, add_zero]) p
  · simpa using Gdf13.seqFam_le hξ c (u := v) (v := u) (ε := 0) (fun x hx => by rw [h x hx, add_zero]) p

theorem measurable_evalOn {F : Closeds (Space d)} (p : F × F) : Measurable fun φ : LSCOn F => φ p := by
  refine measurable_of_Ioi fun r => ?_
  convert (Appendix.EpigraphFun.isOpen_miss (isCompact_singleton (x := p)) r).measurableSet using 1
  ext f
  simp [Appendix.EpigraphFun.miss]

/-- The support of `ψ_n`. -/
theorem cut_eq_zero (Ψ : ResidKernel K) {θ : Test d} (hθ : IsCutoff θ) {t : ℝ} {x : Space d} (h : (2 : ℝ) ^ (-(t / 2)) < ‖x‖) : Ψ.cut θ t x = 0 := by
  have hp : (0 : ℝ) < (2 : ℝ) ^ (t / 2) := Real.rpow_pos_of_pos (by norm_num) _
  change θ ((2 : ℝ) ^ (t / 2) • x) * _ = 0
  rw [hθ.zero _ ?_, zero_mul]
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos hp]
  rw [Real.rpow_neg (by norm_num)] at h
  rwa [inv_lt_iff_one_lt_mul₀ hp, mul_comm] at h

/-- For `F ⊂ U`, `M_*^F[η]` is determined by the pairings of `η` with test functions supported in `U`, in a measurable way. -/
theorem measurable_lowerLim_of {α : Type*} [MeasurableSpace α] {ξ : ℝ} (hξ : 0 < ξ) (A : EtaData K) (hθ : IsCutoff A.θ) (ht : ∀ n : ℕ, (n : ℝ≥0) ≤ A.t n) (U : Opens (Space d))
    (F : Polycube d) (hFU : (F : Set (Space d)) ⊆ U) (g : α → Distribution d)
    (hg : ∀ φ : Test d, tsupport (φ : Space d → ℝ) ⊆ U → Measurable fun a => g a φ) : Measurable fun a => lowerLim (A.fam ξ (g a)) F := by
  classical
  obtain ⟨δ, hδ, h1⟩ := F.isCompact.exists_thickening_subset_open U.2 hFU
  obtain ⟨χ, hχ0, hχ1, -⟩ := exists_continuous_zero_one_of_isClosed (Metric.isOpen_thickening (δ := δ / 2) (E := (F : Set (Space d)))).isClosed_compl F.1.isClosed
    (disjoint_compl_left_iff_subset.2 (Metric.self_subset_thickening (half_pos hδ) _))
  have hlim : Tendsto (fun n : ℕ => ((1 / 2 : ℝ) ^ (1 / 2 : ℝ)) ^ n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (Real.rpow_lt_one (by norm_num) (by norm_num) (by norm_num))
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hlim.eventually (gt_mem_nhds (half_pos hδ)))
  have hsm : ∀ n, N ≤ n → (2 : ℝ) ^ (-((A.t n : ℝ) / 2)) < δ / 2 := fun n hn => by
    refine lt_of_le_of_lt ?_ (hN n hn)
    have h2 : (n : ℝ) ≤ A.t n := by exact_mod_cast ht n
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), one_div, Real.inv_rpow (by norm_num), ← Real.rpow_neg (by norm_num)]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
  let v : α → ℕ → C(Space d, ℝ) := fun a n => if N ≤ n then χ * smoothC (A.Ψ.cut A.θ (A.t n)) (g a) + A.e n else 0
  have hv : Measurable v := by
    refine Measurable.of_eval fun n => ?_
    by_cases hn : N ≤ n
    · simp only [v, hn, ite_true]
      refine ContinuousMap.measurable_iff_eval.2 fun x => ?_
      simp only [ContinuousMap.add_apply, ContinuousMap.mul_apply]
      refine Measurable.add_const ?_ _
      by_cases hx : x ∈ Metric.thickening (δ / 2) (F : Set (Space d))
      · refine Measurable.const_mul ?_ _
        have hsupp : tsupport (transTest (reflTest (A.Ψ.cut A.θ (A.t n))) x : Space d → ℝ) ⊆ U := by
          refine (closure_minimal (t := Metric.closedBall x ((2 : ℝ) ^ (-((A.t n : ℝ) / 2)))) (fun y hy => ?_) Metric.isClosed_closedBall).trans fun y hy => ?_
          · by_contra hy'
            refine hy ?_
            rw [transTest_reflTest]
            refine cut_eq_zero A.Ψ hθ ?_
            rwa [Metric.mem_closedBall, not_le, dist_comm, dist_eq_norm] at hy'
          · obtain ⟨z, hz, hxz⟩ := Metric.mem_thickening_iff.1 hx
            refine h1 (Metric.mem_thickening_iff.2 ⟨z, hz, ?_⟩)
            have := dist_triangle y x z
            linarith [Metric.mem_closedBall.1 hy, hsm n hn]
        exact hg _ hsupp
      · have h0 : χ x = 0 := hχ0 hx
        simp only [h0, zero_mul]
        exact measurable_const
    · simp only [v, hn, ite_false]
      exact measurable_const
  have h2 := (((lower_limit_borel (d := d) hξ).2 A.c).1 F).comp hv
  convert h2 using 2 with a
  refine Appendix.EpigraphFun.ext fun p => ?_
  change lowerLim (A.fam ξ (g a)) F p = lowerLim (seqFam ξ A.c (v a)) F p
  rw [lowerLim_apply, lowerLim_apply]
  refine iSup_congr fun r => iSup_congr fun _ => liminf_congr ((eventually_ge_atTop N).mono fun n hn => ?_)
  rw [EtaData.fam, seqFam_congr hξ.le A.c (v := v a) fun x hx => ?_]
  have h3 : χ x = 1 := hχ1 hx
  simp only [v, hn, ite_true, ContinuousMap.add_apply, ContinuousMap.mul_apply, h3, one_mul]

theorem measurable_lowerLim_local {ξ : ℝ} (hξ : 0 < ξ) (A : EtaData K) (hθ : IsCutoff A.θ) (ht : ∀ n : ℕ, (n : ℝ≥0) ≤ A.t n) (U : Opens (Space d))
    (F : Polycube d) (hFU : (F : Set (Space d)) ⊆ U) :
    Measurable[MeasurableSpace.comap (restrictTo U) inferInstance] fun η : Distribution d => lowerLim (A.fam ξ η) F :=
  @measurable_lowerLim_of d K _ (MeasurableSpace.comap (restrictTo U) inferInstance) ξ hξ A hθ ht U F hFU (fun η => η) fun φ h => by
    have h1 := (measurable_distOn_apply (testOnOf U φ h)).comp (comap_measurable (restrictTo U))
    have e : ∀ η : Distribution d, restrictTo U η (testOnOf U φ h) = η φ := fun η => congrArg η (testIncl_testOnOf U φ h)
    simpa only [Function.comp_def, e] using h1

/-- The function `F_U` of (A2). -/
theorem exists_local {ξ : ℝ} (hξ : 0 < ξ) (A : EtaData K) (hθ : IsCutoff A.θ) (ht : ∀ n : ℕ, (n : ℝ≥0) ≤ A.t n) (U : Opens (Space d)) :
    ∃ G : DistOn U → (U × U → ℝ≥0∞), Measurable G ∧ ∀ (η : Distribution d) (p : U × U), G (restrictTo U η) p =
      ⨅ (F : Polycube d) (_ : (F : Set (Space d)) ⊆ U) (h₁ : (p.1 : Space d) ∈ F.1) (h₂ : (p.2 : Space d) ∈ F.1), lowerLim (A.fam ξ η) F (⟨p.1, h₁⟩, ⟨p.2, h₂⟩) := by
  have key : ∀ p : U × U, ∃ G : DistOn U → ℝ≥0∞, Measurable G ∧ (fun η : Distribution d =>
      ⨅ (F : Polycube d) (_ : (F : Set (Space d)) ⊆ U) (h₁ : (p.1 : Space d) ∈ F.1) (h₂ : (p.2 : Space d) ∈ F.1), lowerLim (A.fam ξ η) F (⟨p.1, h₁⟩, ⟨p.2, h₂⟩)) =
        G ∘ restrictTo U := fun p => by
    refine Measurable.exists_eq_measurable_comp ?_
    exact Measurable.iInf fun F => Measurable.iInf fun hF => Measurable.iInf fun h₁ => Measurable.iInf fun h₂ =>
      (measurable_evalOn _).comp (measurable_lowerLim_local hξ A hθ ht U F hF)
  choose G hG hG' using key
  exact ⟨fun ζ p => G p ζ, measurable_pi_iff.2 hG, fun η p => (congrFun (hG' p) η).symm⟩

end NonposCharge.Proofs.Exi13
