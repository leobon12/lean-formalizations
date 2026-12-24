import ThickPoints.LaBand

/-!
# Bands of a smooth kernel: the distance of two sets has almost surely the exact exponent

`ae_tendsto_setDist`: for every convex `V` (also `V = ℝ^d`) which contains a bounded open convex set as in `StBandSets`; `ae_tendsto_setDist_univ`: for `V = ℝ^d`. The lower bound comes from finitely many shells about a cover of `A`, so it needs only (a).
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Filter Topology Set
open HigherDimLFPP HigherDimLFPP.Conc HigherDimLQGMetric.DGZ
open HigherDimLFPP.DGZ (cbox obox isOpen_obox obox_subset_cbox)
open PositiveQMetric

namespace ThickPoints.La

universe u

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {W : WhiteNoiseIndex d → Ω → ℝ} {Y : ℕ → Space d → Ω → ℝ}

/-- Finitely many small shells about points of `A`, away from `B`. -/
theorem exists_shell_cover {A B : Set (Space d)} (hA : IsCompact A) (hB : IsCompact B) (hAB : Disjoint A B) (hAn : A.Nonempty) :
    ∃ s > 0, ∃ t : Finset (Space d), t.Nonempty ∧ A ⊆ (⋃ w ∈ t, cbox w s) ∧ ∀ w ∈ t, Disjoint (cbox w (2 * s)) B := by
  obtain ⟨δ, hδ, hsep⟩ := hAB.exists_cthickenings hA hB.isClosed
  have hs : 0 < δ / (2 * (√d + 1)) := by positivity
  obtain ⟨t, htA, hcov⟩ := hA.elim_nhds_subcover (fun w => obox w (δ / (2 * (√d + 1)))) (fun w _ => (isOpen_obox w _).mem_nhds (fun i => by simp [hs]))
  refine ⟨_, hs, t, ?_, hcov.trans (iUnion₂_mono fun w _ => obox_subset_cbox w _), fun w hw => ?_⟩
  · obtain ⟨x, hx⟩ := hAn
    obtain ⟨w, hw, -⟩ := mem_iUnion₂.mp (hcov hx)
    exact ⟨w, hw⟩
  · rw [Set.disjoint_left]
    intro z hz hzB
    have h1 := HigherDimLQGMetric.DGZ.norm_sub_le_of_forall_abs_le (x := z) (y := w) (s := 2 * (δ / (2 * (√d + 1)))) (fun i => hz i)
    have h2 : √d * (2 * (δ / (2 * (√d + 1)))) ≤ δ := by
      rw [show √d * (2 * (δ / (2 * (√d + 1)))) = √d * δ / (√d + 1) by field_simp, div_le_iff₀ (by positivity)]
      nlinarith
    exact hsep.ne_of_mem (Metric.closedBall_subset_cthickening (htA w hw) δ (by rw [Metric.mem_closedBall, dist_eq_norm]; exact h1.trans h2)) (Metric.self_subset_cthickening B hzB) rfl

/-- The lower bound for the distance in all of `ℝ^d` (so in every domain). Nonempty interiors are not needed. -/
theorem ae_setDist_lower (hd : 3 ≤ d) (K : NoiseKernel d) {ξ : ℝ} (hξ : 0 < ξ) {A B : Set (Space d)} (hA : IsCompact A) (hB : IsCompact B) (hAB : Disjoint A B) (hAn : A.Nonempty) (hBn : B.Nonempty)
    (hY : IsDyadicRealization K.1 P W Y) :
    ∀ᵐ ω ∂P, ∀ ε > 0, ∀ᶠ n : ℕ in atTop, Real.exp ((-(1 - ξ * annularQ K ξ) - ε) * (n * Real.log 2)) ≤ lfppSetDist ξ (fun x => Y n x ω) univ A B := by
  have hl : 0 < Real.log 2 := Real.log_pos one_lt_two
  obtain ⟨s, hs, t, ht, hcov, hfar⟩ := exists_shell_cover hA hB hAB hAn
  filter_upwards [(ae_ball_iff t.countable_toSet).mpr fun w _ => ae_tendsto_acrossDist hd K hξ w hs hY] with ω h ε hε
  have h' : ∀ᶠ n : ℕ in atTop, ∀ w ∈ t, -(1 - ξ * annularQ K ξ) - ε < Real.log (acrossDist ξ (fun x => Y n x ω) w (2 * s) s) / (n * Real.log 2) :=
    (Filter.eventually_all_finset t).mpr fun w hw => (h w hw).eventually_const_lt (by linarith)
  filter_upwards [h', eventually_ge_atTop 1] with n hn hn1
  have htn : 0 < (n : ℝ) * Real.log 2 := mul_pos (by exact_mod_cast hn1) hl
  refine le_trans ((Finset.le_inf'_iff ht _).mpr fun w hw => ?_) (setDist_lower_cover (by omega) ((hY.band n).continuous ω) hAn hBn hs t ht hcov hfar)
  rw [← Real.le_log_iff_exp_le (acrossDist_pos (by omega) ((hY.band n).continuous ω) hs.le (by linarith))]
  exact ((lt_div_iff₀ htn).mp (hn w hw)).le

/-- **The exact exponent of the distance of two sets**, almost surely, for every convex domain `V` which contains a large bounded open convex `V₀`; `V₀` depends on `A`, `B` only. -/
theorem ae_tendsto_setDist (hd : 3 ≤ d) (K : NoiseKernel d) {ξ : ℝ} (hξ : 0 < ξ) {A B : Set (Space d)} (hA : IsCompact A) (hB : IsCompact B) (hAB : Disjoint A B)
    (hAi : (interior A).Nonempty) (hBi : (interior B).Nonempty) :
    ∃ V₀ : Set (Space d), IsOpen V₀ ∧ Convex ℝ V₀ ∧ Bornology.IsBounded V₀ ∧ A ∪ B ⊆ V₀ ∧ ∀ V : Set (Space d), Convex ℝ V → V₀ ⊆ V →
      ∀ {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω) (W : WhiteNoiseIndex d → Ω → ℝ) (Y : ℕ → Space d → Ω → ℝ), IsDyadicRealization K.1 P W Y →
        ∀ᵐ ω ∂P, Tendsto (fun n : ℕ => Real.log (lfppSetDist ξ (fun x => Y n x ω) V A B) / (n * Real.log 2)) atTop (𝓝 (-(1 - ξ * annularQ K ξ))) := by
  obtain ⟨V₀, ho, hc, hb, hs, hup⟩ := band_sets.{u} K ξ hd hξ A B hA hB hAB hAi hBi
  refine ⟨V₀, ho, hc, hb, hs, fun V hV hVV Ω _ P W Y hY => ?_⟩
  have hl : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hAn : A.Nonempty := hAi.mono interior_subset
  have hBn : B.Nonempty := hBi.mono interior_subset
  have hAV₀ : A ⊆ V₀ := subset_union_left.trans hs
  have hBV₀ : B ⊆ V₀ := subset_union_right.trans hs
  filter_upwards [hup P W Y hY, ae_setDist_lower hd K hξ hA hB hAB hAn hBn hY] with ω h1 h2
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [h1 (ε / 2) (half_pos hε), h2 (ε / 2) (half_pos hε), eventually_ge_atTop 1] with n hn1 hn2 hn
  have htn : 0 < (n : ℝ) * Real.log 2 := mul_pos (by exact_mod_cast hn) hl
  have hpos : 0 < lfppSetDist ξ (fun x => Y n x ω) V A B := setDist_pos ((hY.band n).continuous ω) hV hA hAn hB hBn hAB (hAV₀.trans hVV) (hBV₀.trans hVV)
  have hle1 : lfppSetDist ξ (fun x => Y n x ω) V A B ≤ lfppSetDist ξ (fun x => Y n x ω) V₀ A B :=
    lfppSetDist_mono_domain hAn hBn hVV fun x hx y hy => PcwJoined.of_convex hc (hAV₀ hx) (hBV₀ hy)
  have hle2 : lfppSetDist ξ (fun x => Y n x ω) univ A B ≤ lfppSetDist ξ (fun x => Y n x ω) V A B :=
    lfppSetDist_mono_domain hAn hBn (subset_univ V) fun x hx y hy => PcwJoined.of_convex hV (hVV (hAV₀ hx)) (hVV (hBV₀ hy))
  have hu := (Real.log_le_iff_le_exp hpos).mpr (hle1.trans hn1)
  have hw := (Real.le_log_iff_exp_le hpos).mpr (hn2.trans hle2)
  have hu' := (div_le_iff₀ htn).mpr hu
  have hw' := (le_div_iff₀ htn).mpr hw
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

/-- The case `V = ℝ^d`. -/
theorem ae_tendsto_setDist_univ (hd : 3 ≤ d) (K : NoiseKernel d) {ξ : ℝ} (hξ : 0 < ξ) {A B : Set (Space d)} (hA : IsCompact A) (hB : IsCompact B) (hAB : Disjoint A B)
    (hAi : (interior A).Nonempty) (hBi : (interior B).Nonempty) (hY : IsDyadicRealization K.1 P W Y) :
    ∀ᵐ ω ∂P, Tendsto (fun n : ℕ => Real.log (lfppSetDist ξ (fun x => Y n x ω) univ A B) / (n * Real.log 2)) atTop (𝓝 (-(1 - ξ * annularQ K ξ))) := by
  obtain ⟨V₀, -, -, -, -, h⟩ := ae_tendsto_setDist hd K hξ hA hB hAB hAi hBi
  exact h univ convex_univ (subset_univ _) P W Y hY

end ThickPoints.La
