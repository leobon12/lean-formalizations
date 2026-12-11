import ParameterizedWalk.Domain.P2GreenBoundary

/-!
# The harmonic extension of continuous boundary data on (EB) domains (packet PW2-P2)

Paper Lemma 9.10 (revised version, PDF p. 59) uses "the harmonic extension `h` of `g`". For a bounded open set
`U` with the uniform exterior ball condition (EB) (bounded `C²` domains have it), Kakutani's solution
`h_g(x) = E_x[g(B_T)]` (`exitExpectation U g`) is continuous on `Ū`, equals `g` on `∂U` and is harmonic in `U`.

Boundary continuity (`continuousWithinAt_exitExpectation_of_mem_frontier`) by a barrier: for `p ∈ ∂U` with exterior
ball `B_r(q)`, `q' = (p + q)/2`, the function `w(z) = F(r²/4) - F(|z - q'|²)` (`F` the decreasing Newtonian profile)
is harmonic near `Ū`, `w(p) = 0`, and on `Ū`, `|z - q'|² ≥ r²/4 + |z - p|²/2` (Apollonius, `|z - q| ≥ r`), so
`w ≥ 0` and `w ≥ c_η > 0` where `|z - p| ≥ η`. Dynkin gives `E_x[w(B_T)] = w(x)`, hence
`|h_g(x) - g(p)| ≤ ε/2 + (2M/c_η) w(x) → ε/2`.
-/

open MeasureTheory Metric Filter Set InnerProductSpace Laplacian
open scoped ENNReal NNReal Topology RealInnerProductSpace

namespace ParameterizedWalk

open BouRabeeGwynne

variable {d : ℕ}

/-- Apollonius' identity for the midpoint `q' = (p + q)/2`. -/
theorem norm_sub_half_add_sq (z p q : Euc d) :
    ‖z - (1 / 2 : ℝ) • (p + q)‖ ^ 2 = (‖z - p‖ ^ 2 + ‖z - q‖ ^ 2) / 2 - ‖p - q‖ ^ 2 / 4 := by
  have h1 : z - (1 / 2 : ℝ) • (p + q) = (1 / 2 : ℝ) • ((z - p) + (z - q)) := by
    rw [smul_add, smul_add, smul_sub, smul_sub]
    have : z = (1 / 2 : ℝ) • z + (1 / 2 : ℝ) • z := by rw [← add_smul]; norm_num
    conv_lhs => rw [this]
    abel
  have h2 : p - q = (z - q) - (z - p) := by abel
  rw [h1, h2]
  generalize z - p = a
  generalize z - q = b
  rw [norm_smul, mul_pow, norm_add_sq_real, norm_sub_sq_real, Real.norm_eq_abs,
    abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2), real_inner_comm b a]
  ring

section Barrier

variable {U : Set (Euc d)} {g : Euc d → ℝ} {M : ℝ}

/-- **Boundary continuity of Kakutani's solution** at a boundary point of an (EB) domain. -/
theorem continuousWithinAt_exitExpectation_of_mem_frontier (hd : 2 ≤ d) (hU : IsOpen U)
    (hb : Bornology.IsBounded U) {r : ℝ} (hEB : HasExteriorBalls U r) (hg : Measurable g)
    (hgb : ∀ y, |g y| ≤ M) (hgc : ContinuousOn g (frontier U)) {p : Euc d} (hp : p ∈ frontier U) :
    ContinuousWithinAt (exitExpectation U g) (closure U) p := by
  have hd1 : 1 ≤ d := by omega
  have hr : 0 < r := hEB.pos
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hgb 0)
  obtain ⟨q, hpq, hdisj⟩ := hEB.2 p hp
  rw [dist_eq_norm] at hpq
  set q' : Euc d := (1 / 2 : ℝ) • (p + q) with hq'
  set F := newtonProfile d with hF
  -- geometry on `Ū`
  have hgeom : ∀ z ∈ closure U, r ^ 2 / 4 + ‖z - p‖ ^ 2 / 2 ≤ ‖z - q'‖ ^ 2 := by
    intro z hz
    have hzq : r ≤ ‖z - q‖ := le_norm_sub_of_disjoint_ball hdisj hz
    rw [hq', norm_sub_half_add_sq, hpq]
    nlinarith [norm_nonneg (z - q)]
  have hpq' : ‖p - q'‖ ^ 2 = r ^ 2 / 4 := by
    rw [hq', norm_sub_half_add_sq, hpq, sub_self, norm_zero]
    ring
  set V : Set (Euc d) := {z | 0 < 1 * ‖z - q'‖ ^ 2 + 0} with hV
  have hVo : IsOpen V := isOpen_quad_pos 1 0 q'
  have hclV : closure U ⊆ V := by
    intro z hz
    have := hgeom z hz
    show 0 < 1 * ‖z - q'‖ ^ 2 + 0
    nlinarith [sq_nonneg ‖z - p‖, sq_nonneg r]
  set φ : Euc d → ℝ := fun z => F (1 * ‖z - q'‖ ^ 2 + 0) with hφ
  have hharm : IsHarmonicOn φ V := isHarmonicOn_newtonProfile_comp hd 1 q'
  set w : Euc d → ℝ := fun z => F (r ^ 2 / 4) - φ z with hw
  have hr4 : (0 : ℝ) < r ^ 2 / 4 := by positivity
  have hanti := strictAntiOn_newtonProfile (d := d) hd
  have hw0 : ∀ z ∈ closure U, 0 ≤ w z := by
    intro z hz
    have h1 := hgeom z hz
    have h2 : r ^ 2 / 4 ≤ 1 * ‖z - q'‖ ^ 2 + 0 := by nlinarith [sq_nonneg ‖z - p‖]
    have := hanti.antitoneOn (mem_Ioi.2 hr4) (mem_Ioi.2 (lt_of_lt_of_le hr4 h2)) h2
    simp only [hw, hφ]
    linarith
  have hwη : ∀ η : ℝ, 0 < η → ∀ z ∈ closure U, η ≤ ‖z - p‖ →
      F (r ^ 2 / 4) - F (r ^ 2 / 4 + η ^ 2 / 2) ≤ w z := by
    intro η hη z hz hzη
    have h1 := hgeom z hz
    have h2 : r ^ 2 / 4 + η ^ 2 / 2 ≤ 1 * ‖z - q'‖ ^ 2 + 0 := by nlinarith [sq_nonneg η]
    have hpos : 0 < r ^ 2 / 4 + η ^ 2 / 2 := by positivity
    have := hanti.antitoneOn (mem_Ioi.2 hpos) (mem_Ioi.2 (lt_of_lt_of_le hpos h2)) h2
    simp only [hw, hφ]
    linarith
  have hwp : w p = 0 := by
    simp only [hw, hφ, one_mul, add_zero, hpq', sub_self]
  have hpV : p ∈ V := hclV (frontier_subset_closure hp)
  have hwc : ContinuousAt w p :=
    continuousAt_const.sub (hharm.1.continuousOn.continuousAt (hVo.mem_nhds hpV))
  -- Dynkin's formula for the harmonic barrier: `E_x[w(B_T)] = w(x)`
  have hK : IsCompact (frontier U) :=
    hb.isCompact_closure.of_isClosed_subset isClosed_frontier frontier_subset_closure
  have hfrV : frontier U ⊆ V := frontier_subset_closure.trans hclV
  obtain ⟨Cφ, hCφ⟩ := hK.exists_bound_of_continuousOn (hharm.1.continuousOn.mono hfrV)
  have hφm : Measurable φ :=
    measurable_newtonProfile.comp ((measurable_const.mul
      ((continuous_norm.measurable.comp (measurable_id.sub_const q')).pow_const 2)).add_const 0)
  have hdyn : ∀ x ∈ U, ∫ ω, w (startAt x ω (pathExitTime U (startAt x ω)).toNNReal) ∂euclideanWienerLaw d =
      w x := by
    intro x hx
    have hmain := dynkin_formula_exit_top hd1 hU hb hVo hclV hharm.1 hx
    have hzero : (fun ω => timeIntegral (fun u => Δ φ (startAt x ω u))
        (pathExitTime U (startAt x ω)).toNNReal) =ᵐ[euclideanWienerLaw d] fun _ => 0 := by
      filter_upwards [ae_forall_le_exit_mem_closure hU hx, ae_pathExitTime_ne_top hd1 hb x] with ω hω hfin
      have : timeIntegral (fun u => Δ φ (startAt x ω u)) (pathExitTime U (startAt x ω)).toNNReal =
          timeIntegral (fun _ => (0 : ℝ)) (pathExitTime U (startAt x ω)).toNNReal := by
        refine timeIntegral_congr fun u hu => hharm.2 _ (hclV (hω u ?_))
        exact (ENNReal.coe_le_coe.mpr hu).trans_eq (ENNReal.coe_toNNReal hfin)
      rw [this, timeIntegral_const, zero_mul]
    rw [integral_congr_ae hzero, integral_zero, add_zero] at hmain
    have hexit := ae_startAt_exit_mem_frontier hd1 hU hb hx
    have hφi : Integrable (fun ω => φ (startAt x ω (pathExitTime U (startAt x ω)).toNNReal))
        (euclideanWienerLaw d) := by
      refine Integrable.of_bound (C := Cφ) (hφm.comp (measurable_exit_position hU x)).aestronglyMeasurable ?_
      filter_upwards [hexit] with ω hω
      exact hCφ _ hω
    simp only [hw]
    rw [integral_sub (integrable_const _) hφi, integral_const, hmain]
    simp
  -- the `ε`-argument
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  obtain ⟨η, hη, hηc⟩ := Metric.continuousWithinAt_iff.1 (hgc p hp) (ε / 2) (half_pos hε)
  set c : ℝ := F (r ^ 2 / 4) - F (r ^ 2 / 4 + η ^ 2 / 2) with hc
  have hcpos : 0 < c := by
    have hpos : r ^ 2 / 4 < r ^ 2 / 4 + η ^ 2 / 2 := by have := sq_pos_of_pos hη; linarith
    have := hanti (mem_Ioi.2 hr4) (mem_Ioi.2 (lt_trans hr4 hpos)) hpos
    rw [hc]; linarith
  obtain ⟨ζ, hζ, hζc⟩ := Metric.continuousAt_iff.1 hwc (ε * c / (2 * (2 * M + 1)))
    (by positivity)
  refine ⟨min η ζ, lt_min hη hζ, fun {x} hx hxp => ?_⟩
  have hxη : dist x p < η := lt_of_lt_of_le hxp (min_le_left _ _)
  have hxζ : dist x p < ζ := lt_of_lt_of_le hxp (min_le_right _ _)
  rw [exitExpectation_of_notMem (notMem_of_mem_frontier hU hp)]
  by_cases hxU : x ∈ U
  swap
  · have hxfr : x ∈ frontier U := ⟨hx, by rwa [hU.interior_eq]⟩
    rw [exitExpectation_of_notMem hxU]
    exact (hηc hxfr hxη).trans (half_lt_self hε)
  -- `x ∈ U`: the pointwise barrier bound along the exit position
  have hexit := ae_startAt_exit_mem_frontier hd1 hU hb hxU
  have hmexit := measurable_exit_position hU x (d := d)
  have hpt : ∀ᵐ ω ∂euclideanWienerLaw d,
      |g (startAt x ω (pathExitTime U (startAt x ω)).toNNReal) - g p| ≤
        ε / 2 + (2 * M / c) * w (startAt x ω (pathExitTime U (startAt x ω)).toNNReal) := by
    filter_upwards [hexit] with ω hω
    set z := startAt x ω (pathExitTime U (startAt x ω)).toNNReal
    have hz0 := hw0 z (frontier_subset_closure hω)
    by_cases hzη : dist z p < η
    · have h1 := hηc hω hzη
      rw [Real.dist_eq] at h1
      have : 0 ≤ (2 * M / c) * w z := mul_nonneg (div_nonneg (by linarith) hcpos.le) hz0
      linarith
    · rw [not_lt, dist_eq_norm] at hzη
      have h1 := hwη η hη z (frontier_subset_closure hω) hzη
      have h2 : |g z - g p| ≤ 2 * M := (abs_sub _ _).trans (by linarith [hgb z, hgb p])
      have h3 : 2 * M ≤ (2 * M / c) * w z := by
        rw [div_mul_eq_mul_div, le_div_iff₀ hcpos]
        exact mul_le_mul_of_nonneg_left h1 (by linarith)
      linarith
  have hgi : Integrable (fun ω => g (startAt x ω (pathExitTime U (startAt x ω)).toNNReal))
      (euclideanWienerLaw d) :=
    Integrable.of_bound (C := M) (hg.comp hmexit).aestronglyMeasurable
      (Eventually.of_forall fun ω => by rw [Real.norm_eq_abs]; exact hgb _)
  have hwm : Measurable w := measurable_const.sub hφm
  have hwi : Integrable (fun ω => w (startAt x ω (pathExitTime U (startAt x ω)).toNNReal))
      (euclideanWienerLaw d) := by
    refine Integrable.of_bound (C := |F (r ^ 2 / 4)| + Cφ) (hwm.comp hmexit).aestronglyMeasurable ?_
    filter_upwards [hexit] with ω hω
    rw [Real.norm_eq_abs]
    refine (abs_sub _ _).trans (add_le_add le_rfl ?_)
    have := hCφ _ hω
    rwa [Real.norm_eq_abs] at this
  have hdiff : exitExpectation U g x - g p =
      ∫ ω, (g (startAt x ω (pathExitTime U (startAt x ω)).toNNReal) - g p) ∂euclideanWienerLaw d := by
    rw [integral_sub hgi (integrable_const _), integral_const]
    simp [exitExpectation]
  have hI : ∫ ω, (ε / 2 + (2 * M / c) * w (startAt x ω (pathExitTime U (startAt x ω)).toNNReal))
      ∂euclideanWienerLaw d = ε / 2 + (2 * M / c) * w x := by
    rw [integral_add (integrable_const _) (hwi.const_mul _), integral_const, integral_const_mul,
      hdyn x hxU]
    simp
  have hIi : Integrable (fun ω => ε / 2 + (2 * M / c) *
      w (startAt x ω (pathExitTime U (startAt x ω)).toNNReal)) (euclideanWienerLaw d) :=
    (integrable_const _).add (hwi.const_mul _)
  have hbound : |exitExpectation U g x - g p| ≤ ε / 2 + (2 * M / c) * w x := by
    rw [hdiff, ← Real.norm_eq_abs]
    refine (norm_integral_le_of_norm_le hIi
      (by filter_upwards [hpt] with ω hω; rwa [Real.norm_eq_abs])).trans (le_of_eq hI)
  have hwx : w x < ε * c / (2 * (2 * M + 1)) := by
    have := hζc hxζ
    rw [Real.dist_eq, hwp, sub_zero] at this
    exact (le_abs_self _).trans_lt this
  have hfinal : (2 * M / c) * w x < ε / 2 := by
    have hwx0 : 0 ≤ w x := hw0 x (subset_closure hxU)
    calc (2 * M / c) * w x ≤ (2 * M / c) * (ε * c / (2 * (2 * M + 1))) :=
          mul_le_mul_of_nonneg_left hwx.le (div_nonneg (by linarith) hcpos.le)
      _ = ε / 2 * (2 * M / (2 * M + 1)) := by field_simp
      _ < ε / 2 := by
          have : 2 * M / (2 * M + 1) < 1 := by rw [div_lt_one (by linarith)]; linarith
          nlinarith
  rw [Real.dist_eq]
  linarith

/-- On `Ū`, the exit expectations of `g` and of its trace `1_{∂U} g` agree. -/
theorem exitExpectation_eq_indicator_frontier (hd : 1 ≤ d) (hU : IsOpen U) (hb : Bornology.IsBounded U)
    {x : Euc d} (hx : x ∈ closure U) :
    exitExpectation U g x = exitExpectation U ((frontier U).indicator g) x := by
  by_cases hxU : x ∈ U
  · refine integral_congr_ae ?_
    filter_upwards [ae_startAt_exit_mem_frontier hd hU hb hxU] with ω hω
    rw [indicator_of_mem hω]
  · have hxfr : x ∈ frontier U := ⟨hx, by rwa [hU.interior_eq]⟩
    rw [exitExpectation_of_notMem hxU, exitExpectation_of_notMem hxU, indicator_of_mem hxfr]

/-- **Kakutani's solution is continuous on `Ū`** for an (EB) domain and boundary data continuous on `∂U`. -/
theorem continuousOn_closure_exitExpectation (hd : 2 ≤ d) (hU : IsOpen U) (hb : Bornology.IsBounded U)
    {r : ℝ} (hEB : HasExteriorBalls U r) (hg : Measurable g) (hgb : ∀ y, |g y| ≤ M)
    (hgc : ContinuousOn g (frontier U)) :
    ContinuousOn (exitExpectation U g) (closure U) := by
  have hd1 : 1 ≤ d := by omega
  intro x hx
  by_cases hxU : x ∈ U
  · have hM0 : 0 ≤ M := (abs_nonneg _).trans (hgb 0)
    have hK : IsCompact (frontier U) :=
      hb.isCompact_closure.of_isClosed_subset isClosed_frontier frontier_subset_closure
    have hFb : ∀ y, |(frontier U).indicator g y| ≤ M := fun y => by
      by_cases hy : y ∈ frontier U
      · rw [indicator_of_mem hy]; exact hgb y
      · rw [indicator_of_notMem hy, abs_zero]; exact hM0
    have hc := continuousOn_exitExpectation hd1 hU hb (hg.indicator isClosed_frontier.measurableSet) hFb
      (hK.isBounded.subset Set.support_indicator_subset)
    have hc' : ContinuousOn (exitExpectation U g) U := hc.congr fun y hy =>
      exitExpectation_eq_indicator_frontier hd1 hU hb (subset_closure hy)
    exact (hc'.continuousAt (hU.mem_nhds hxU)).continuousWithinAt
  · exact continuousWithinAt_exitExpectation_of_mem_frontier hd hU hb hEB hg hgb hgc
      ⟨hx, by rwa [hU.interior_eq]⟩

/-- Kakutani's solution is weakly harmonic in `U`: `∫ E_·[g(B_T)] Δφ = 0` for `φ ∈ C²_c(U)`. -/
theorem integral_exitExpectation_mul_laplacian_of_bounded (hd : 2 ≤ d) (hU : IsOpen U)
    (hb : Bornology.IsBounded U) (hg : Measurable g) (hgb : ∀ y, |g y| ≤ M) {φ : Euc d → ℝ}
    (hφ : ContDiff ℝ 2 φ) (hφc : HasCompactSupport φ) (hφU : tsupport φ ⊆ U) :
    ∫ x, exitExpectation U g x * Δ φ x = 0 := by
  have hd1 : 1 ≤ d := by omega
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hgb 0)
  have hK : IsCompact (frontier U) :=
    hb.isCompact_closure.of_isClosed_subset isClosed_frontier frontier_subset_closure
  have hFb : ∀ y, |(frontier U).indicator g y| ≤ M := fun y => by
    by_cases hy : y ∈ frontier U
    · rw [indicator_of_mem hy]; exact hgb y
    · rw [indicator_of_notMem hy, abs_zero]; exact hM0
  rw [← integral_exitExpectation_mul_laplacian hd hU hb (hg.indicator isClosed_frontier.measurableSet) hFb
    (hK.isBounded.subset Set.support_indicator_subset) hφ hφc hφU]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  by_cases hx : x ∈ tsupport φ
  · simp only
    rw [exitExpectation_eq_indicator_frontier hd1 hU hb (subset_closure (hφU hx))]
  · simp [laplacian_eq_zero_of_notMem_tsupport hx]

end Barrier

end ParameterizedWalk
