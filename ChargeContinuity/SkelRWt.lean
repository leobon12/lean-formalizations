import ChargeContinuity.SkelRDef

/-!
# The weights `w₀` of Section 7 exist

`exists_wt`: for every `p ≥ 0` there is a weight on `𝒜 = {1/4 < |x| < 4}` with the exponent `p` which is `1` on the plateau `{2/5 ≤ |x| ≤ 7/2}`. So the quantifier "for all `w₀`" of `RNode` is not empty for any `b₁`.
-/

set_option autoImplicit false
noncomputable section
open TopologicalSpace Set Filter Topology
open PositiveQMetric StrongConfluence
open scoped ENNReal NNReal ContDiff

namespace ChargeContinuity.SkelR
open ChargeContinuity.Skel

variable {d : ℕ}

theorem mem_compl_annA {y : Space d} : y ∈ (annA d)ᶜ ↔ ‖y‖ ≤ 1 / 4 ∨ 4 ≤ ‖y‖ := by
  rw [mem_compl_iff, mem_annA, not_and_or, not_lt, not_lt]

theorem zero_mem_compl : (0 : Space d) ∈ (annA d)ᶜ := mem_compl_annA.2 (Or.inl (by simp))

/-- the distance from the complement is at least the distance in the radial direction -/
theorem min_le_infDist (x : Space d) : min (‖x‖ - 1 / 4) (4 - ‖x‖) ≤ Metric.infDist x (annA d)ᶜ := by
  refine (Metric.le_infDist ⟨0, zero_mem_compl⟩).2 fun y hy => ?_
  have h1 := norm_sub_norm_le x y
  have h2 := norm_sub_norm_le y x
  rw [dist_eq_norm]
  rw [norm_sub_rev] at h2
  rcases mem_compl_annA.1 hy with h | h
  · exact (min_le_left _ _).trans (by linarith)
  · exact (min_le_right _ _).trans (by linarith)

/-- moving `x` radially to the sphere of radius `R` -/
theorem infDist_le {x : Space d} (hx : 0 < ‖x‖) {R : ℝ} (hR : 0 < R) (h : R ≤ 1 / 4 ∨ 4 ≤ R) : Metric.infDist x (annA d)ᶜ ≤ |‖x‖ - R| := by
  have hn : ‖(R / ‖x‖) • x‖ = R := by rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity), div_mul_cancel₀ _ hx.ne']
  refine (Metric.infDist_le_dist_of_mem (mem_compl_annA.2 (by rwa [hn]))).trans (le_of_eq ?_)
  have h2 : x - (R / ‖x‖) • x = ((‖x‖ - R) / ‖x‖) • x := by rw [sub_div, div_self hx.ne', sub_smul, one_smul]
  rw [dist_eq_norm, h2, norm_smul, Real.norm_eq_abs, abs_div, abs_of_pos hx, div_mul_cancel₀ _ hx.ne']

/-- **The weights of Section 7 exist.** -/
theorem exists_wt {p : ℝ} (hp : 0 ≤ p) : ∃ w : Space d → ℝ, IsBdyWeight (annA d) w p (platA d) := by
  set g : Space d → ℝ := fun x => Real.smoothTransition ((‖x‖ - 7 / 2) / (1 / 4)) with hg
  set g' : Space d → ℝ := fun x => Real.smoothTransition ((2 / 5 - ‖x‖) / (1 / 10)) with hg'
  have g0 : ∀ x, ‖x‖ ≤ 7 / 2 → g x = 0 := fun x hx => Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) (by norm_num))
  have g1 : ∀ x, 15 / 4 ≤ ‖x‖ → g x = 1 := fun x hx => Real.smoothTransition.one_of_one_le ((one_le_div (by norm_num)).2 (by linarith))
  have g0' : ∀ x, 2 / 5 ≤ ‖x‖ → g' x = 0 := fun x hx => Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) (by norm_num))
  have g1' : ∀ x, ‖x‖ ≤ 3 / 10 → g' x = 1 := fun x hx => Real.smoothTransition.one_of_one_le ((one_le_div (by norm_num)).2 (by linarith))
  refine ⟨fun x => 1 + g x * ((4 - ‖x‖) ^ (-p) - 1) + g' x * ((‖x‖ - 1 / 4) ^ (-p) - 1), fun x hx => ?_, fun x hx => ?_, fun x hx => ?_, 1 / 20, by norm_num, fun x hx hd => ?_⟩
  · obtain ⟨h1, h2⟩ := mem_annA.1 hx
    have hne : x ≠ 0 := fun h => by rw [h, norm_zero] at h1; linarith
    have hn : ContDiffAt ℝ ∞ (fun x : Space d => ‖x‖) x := contDiffAt_norm ℝ hne
    refine ContDiffAt.contDiffWithinAt ((contDiffAt_const.add ?_).add ?_)
    · exact (Real.smoothTransition.contDiff.contDiffAt.comp x ((hn.sub contDiffAt_const).div_const _)).mul (((contDiffAt_const.sub hn).rpow_const_of_ne (by linarith)).sub contDiffAt_const)
    · exact (Real.smoothTransition.contDiff.contDiffAt.comp x ((contDiffAt_const.sub hn).div_const _)).mul (((hn.sub contDiffAt_const).rpow_const_of_ne (by linarith)).sub contDiffAt_const)
  · obtain ⟨h1, h2⟩ := mem_annA.1 hx
    have h3 : 0 ≤ g x * ((4 - ‖x‖) ^ (-p) - 1) := by
      rcases le_or_gt ‖x‖ (7 / 2) with h | h
      · rw [g0 x h, zero_mul]
      · exact mul_nonneg (Real.smoothTransition.nonneg _) (sub_nonneg.2 (Real.one_le_rpow_of_pos_of_le_one_of_nonpos (by linarith) (by linarith) (by linarith)))
    have h4 : 0 ≤ g' x * ((‖x‖ - 1 / 4) ^ (-p) - 1) := by
      rcases le_or_gt (2 / 5) ‖x‖ with h | h
      · rw [g0' x h, zero_mul]
      · exact mul_nonneg (Real.smoothTransition.nonneg _) (sub_nonneg.2 (Real.one_le_rpow_of_pos_of_le_one_of_nonpos (by linarith) (by linarith) (by linarith)))
    linarith
  · obtain ⟨h1, h2⟩ := mem_platA.1 hx
    simp only [g0 x h2, g0' x h1, zero_mul, add_zero]
  · obtain ⟨h1, h2⟩ := mem_annA.1 hx
    have h3 := min_le_infDist x
    have h0 : 0 < ‖x‖ := by linarith
    rcases min_lt_iff.1 (h3.trans_lt hd) with h | h
    · have h4 : Metric.infDist x (annA d)ᶜ = ‖x‖ - 1 / 4 := by
        refine le_antisymm ((infDist_le h0 (by norm_num) (Or.inl le_rfl)).trans_eq (abs_of_pos (by linarith))) ((le_min le_rfl (by linarith)).trans h3)
      simp only [g0 x (by linarith), g1' x (by linarith), h4]
      ring
    · have h4 : Metric.infDist x (annA d)ᶜ = 4 - ‖x‖ := by
        refine le_antisymm ((infDist_le h0 (by norm_num) (Or.inr le_rfl)).trans_eq ?_) ((le_min (by linarith) le_rfl).trans h3)
        rw [abs_of_neg (by linarith)]; ring
      simp only [g1 x (by linarith), g0' x (by linarith), h4]
      ring

end ChargeContinuity.SkelR
