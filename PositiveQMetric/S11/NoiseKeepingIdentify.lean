import PositiveQMetric.S11.NoiseKeepingCoarse
import PositiveQMetric.S12.WeightedReconstruction
import PositiveQMetric.S12.PrelimitWeyl
import PositiveQMetric.S12.BridgedRealization
import PositiveQMetric.S07.LowerEvents

/-!
# SV-12.13 on the realization: limiting intrinsic distances from weighted fine coordinates

Deterministic part of SV-12.16's identification (Proposition 12.17, paper pp. 49–50: "the actual
limiting fine coordinates, on smaller open buffers, are those of `e^{−ξ g_s}·D`"), on a
§§12.1–12.4 realization whose prelimit metrics are the normalized LFPP metrics of fields `h_k`.

* `tendstoUniformlyOn_perturbation_varying`: `f_k ∗ ρ_{ε_k} → f` uniformly on compacts when
  `f_k → f` uniformly on compacts and `ε_k → 0` (compactly supported mollifier).
* `weightedDistOn_eq_liminf_fine`: for continuous `f_k → f`, the `e^{ξ f}`-weighted intrinsic
  distance of the limit `D` in an open `U` equals `⨅_V liminf_k a_k⁻¹ D^{ε_k}_{h_k + f_k}(p, q; V)`
  over the buffered rational polycubes `V ⋐ U` (S12's `weighted_intrinsic_eq_buffered_limits` with
  the prelimit Weyl identity `normalizedApproximation_weighted_internal`).
* `tendsto_weightedDistOn_of_small`: weights `e^{ξ f_m}` with `|f_m| ≤ 1/(m+1)` on `U` recover the
  actual intrinsic distance `D^U`.
* `internal_eq_liminf_fine`: combining both,
  `D^U(p, q) = lim_m ⨅_V liminf_k a_k⁻¹ D^{ε_k}_{h_k + (𝒢_{j_m} − G_k)}(p, q; V)` where `G_k → G`
  locally uniformly and `𝒢_{j_m}` approximates `G` on `U` to within `1/(m+1)`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory Metric
open scoped ENNReal NNReal
open HigherDimLQGMetric (addFun ofCont)

namespace PositiveQMetric.S11

variable {d : ℕ}

/-- Mollification of locally uniformly convergent continuous functions with vanishing cutoffs
converges locally uniformly. -/
theorem tendstoUniformlyOn_perturbation_varying (ρ : Mollifier d) {f : ℕ → C(Space d, ℝ)}
    {f' : C(Space d, ℝ)}
    (hf : ∀ K : Set (Space d), IsCompact K →
      TendstoUniformlyOn (fun k => (f k : Space d → ℝ)) f' atTop K)
    (ε : ℕ → Scale) (hε : Tendsto (fun n => (ε n).1) atTop (𝓝 0))
    {K : Set (Space d)} (hK : IsCompact K) :
    TendstoUniformlyOn (fun k => (perturbationMollified ρ (ε k) (f k) : Space d → ℝ)) f'
      atTop K := by
  obtain ⟨Rρ, hRρpos, hRbound⟩ := ρ.1.hasCompactSupport.isCompact.isBounded.exists_pos_norm_le
  have hSupport : ∀ z, Rρ + 1 ≤ ‖z‖ → ρ.1 z = 0 := by
    intro z hz
    by_contra hne
    have := hRbound z (subset_tsupport _ hne)
    linarith
  let K' := cthickening 1 K
  have hK' : IsCompact K' := hK.cthickening
  have huc : UniformContinuousOn f' K' :=
    hK'.uniformContinuousOn_of_continuous f'.continuous.continuousOn
  rw [Metric.tendstoUniformlyOn_iff]
  intro η hη
  obtain ⟨δ, hδ, hδf⟩ := Metric.uniformContinuousOn_iff.mp huc (η / 4) (by positivity)
  have hevent : ∀ᶠ n in atTop, (Rρ + 1) * (ε n).1 < min δ 1 := by
    have hlim : Tendsto (fun n => (Rρ + 1) * (ε n).1) atTop (𝓝 0) := by
      simpa only [mul_zero] using hε.const_mul (Rρ + 1)
    exact hlim.eventually (gt_mem_nhds (lt_min hδ one_pos))
  have hunif := Metric.tendstoUniformlyOn_iff.mp (hf K' hK') (η / 4) (by positivity)
  filter_upwards [hevent, hunif] with n hn hu x hx
  have hxK' : x ∈ K' := self_subset_cthickening K hx
  have hb : |perturbationMollified ρ (ε n) (f n) x - f n x| ≤ 3 * (η / 4) := by
    apply S07.mollified_ofCont_deviation_le ρ (ε n) (f n) x
    intro y hy
    have hxy := S07.norm_sub_lt_of_mollifierTest_ne_zero ρ (ε n) hSupport hy
    have hdist : dist x y < min δ 1 := by
      rw [dist_eq_norm]; exact hxy.trans hn
    have hyK' : y ∈ K' := by
      apply mem_cthickening_of_dist_le y x 1 K hx
      rw [dist_comm]
      exact (hdist.trans_le (min_le_right _ _)).le
    have h1 := hδf y hyK' x hxK' (by rw [dist_comm]; exact hdist.trans_le (min_le_left _ _))
    have h2 := hu y hyK'
    have h3 := hu x hxK'
    rw [Real.dist_eq] at h1 h2 h3
    rw [abs_lt] at h1 h2 h3
    rw [abs_le]
    constructor <;> linarith [h1.1, h1.2, h2.1, h2.2, h3.1, h3.2]
  have h4 := hu x hxK'
  rw [Real.dist_eq] at h4 ⊢
  rw [abs_lt] at h4 ⊢
  rw [abs_le] at hb
  constructor <;> linarith [h4.1, h4.2, hb.1, hb.2]

/-- `exp (ξ · u_k) → exp (ξ · u)` uniformly on a compact set when `u_k → u` uniformly there. -/
theorem tendstoUniformlyOn_exp_mul {u : ℕ → Space d → ℝ} {u' : Space d → ℝ} (ξ : ℝ)
    {K : Set (Space d)} (hK : IsCompact K) (hu' : ContinuousOn u' K)
    (h : TendstoUniformlyOn u u' atTop K) :
    TendstoUniformlyOn (fun k z => Real.exp (ξ * u k z)) (fun z => Real.exp (ξ * u' z)) atTop K := by
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn hu'
  have hs : IsCompact (Icc (-(M + 1)) (M + 1)) := isCompact_Icc
  have hg : UniformContinuousOn (fun t : ℝ => Real.exp (ξ * t)) (Icc (-(M + 1)) (M + 1)) :=
    hs.uniformContinuousOn_of_continuous (by fun_prop)
  have hin : ∀ z ∈ K, u' z ∈ Icc (-(M + 1)) (M + 1) := by
    intro z hz
    have := hM z hz
    rw [Real.norm_eq_abs, abs_le] at this
    exact ⟨by linarith [this.1], by linarith [this.2]⟩
  have hev : ∀ᶠ k in atTop, ∀ z ∈ K, u k z ∈ Icc (-(M + 1)) (M + 1) := by
    filter_upwards [Metric.tendstoUniformlyOn_iff.mp h 1 one_pos] with k hk z hz
    have h1 := hk z hz
    have h2 := hM z hz
    rw [Real.dist_eq, abs_lt] at h1
    rw [Real.norm_eq_abs, abs_le] at h2
    exact ⟨by linarith [h1.2, h2.1], by linarith [h1.1, h2.2]⟩
  exact hg.comp_tendstoUniformlyOn_eventually hev hin h

/-- **SV-12.13 + prelimit Weyl identity on a realization.** The `e^{ξ f}`-weighted intrinsic
distance of the limit equals the buffered liminf of the normalized LFPP intrinsic distances of the
perturbed fields `h_k + f_k`. -/
theorem weightedDistOn_eq_liminf_fine (ρr : S11Realization d) (hd : 0 < d)
    (ξ : ℝ) (ρ : Mollifier d) (ε : ℕ → Scale) (hε : Tendsto (fun k => (ε k).1) atTop (𝓝 0))
    (c : ℕ → Scale) (h : ℕ → Distribution d)
    (hDn : ∀ k, ρr.Dext k = normalizedApproximation ξ ρ (ε k) (c k) (h k))
    (f : ℕ → C(Space d, ℝ)) (f' : C(Space d, ℝ))
    (hf : ∀ K : Set (Space d), IsCompact K →
      TendstoUniformlyOn (fun k => (f k : Space d → ℝ)) f' atTop K)
    {U : Set (Space d)} (hU : IsOpen U) (p q : Fin d → ℚ)
    (hp : HigherDimLFPP.ratPt p ∈ U) (hq : HigherDimLFPP.ratPt q ∈ U) :
    (ρr.limit hd).weightedDistOn (fun z => Real.exp (ξ * f' z)) U
        (HigherDimLFPP.ratPt p, HigherDimLFPP.ratPt q) =
      ⨅ V : BufferPolycube U (HigherDimLFPP.ratPt p) (HigherDimLFPP.ratPt q),
        liminf (fun k => ENNReal.ofReal (c k).1⁻¹ * lfppDistanceIn ξ ρ (ε k) (addFun (h k) (f k))
          V.1.openSet (HigherDimLFPP.ratPt p) (HigherDimLFPP.ratPt q)) atTop := by
  have hb := ρr.metricBallsBoundedInput hd
  have hw : Continuous fun z => Real.exp (ξ * f' z) := by fun_prop
  have hwn : ∀ k, Continuous fun z => Real.exp (ξ * perturbationMollified ρ (ε k) (f k) z) :=
    fun k => by fun_prop
  have hlimw : ∀ K : Set (Space d), IsCompact K →
      TendstoUniformlyOn (fun k z => Real.exp (ξ * perturbationMollified ρ (ε k) (f k) z))
        (fun z => Real.exp (ξ * f' z)) atTop K := fun K hK =>
    tendstoUniformlyOn_exp_mul ξ hK f'.continuous.continuousOn
      (tendstoUniformlyOn_perturbation_varying ρ hf ε hε hK)
  have key := (weighted_intrinsic_eq_buffered_limits (ρr.metric hd) ρr.Dext
    (ρr.lengthMetricInput hd) hb ρr.continuous_Dext_val ρr.Dext_isLength
    (ρr.epigraphConvergenceInput hd) (ρr.compactPathExtractionInput hd)
    (ρr.finitePathRecoveryInput hd) (fun z => Real.exp (ξ * f' z))
    (fun k z => Real.exp (ξ * perturbationMollified ρ (ε k) (f k) z)) hw hwn
    (fun _ => Real.exp_pos _) (fun _ _ => Real.exp_pos _) hlimw hU p q hp hq).1
  rw [ExtMetric.internal_weighted] at key
  refine key.trans ?_
  refine iInf_congr fun V => ?_
  congr 1
  funext k
  unfold bufferedIntrinsicCoordinate
  rw [ExtMetric.internal_weighted, hDn k, ← ExtMetric.internal_weighted
    (normalizedApproximation ξ ρ (ε k) (c k) (h k)) _
    ((hwn k).comp (continuous_normalizedApproximation_val ξ ρ (ε k) (c k) (h k)))
    (fun _ => Real.exp_pos _)]
  exact normalizedApproximation_weighted_internal ξ ρ (ε k) (c k) (h k) (f k) V.1.isOpen _ _

/-- Small exponential weights recover the actual intrinsic distance. -/
theorem tendsto_weightedDistOn_of_small {α : Type*} (D : ExtMetric α) (ξ : ℝ) (U : Set α)
    (x y : U) (f : ℕ → α → ℝ) (hf : ∀ m, ∀ z ∈ U, |f m z| ≤ 1 / ((m : ℝ) + 1)) :
    Tendsto (fun m => D.weightedDistOn (fun z => Real.exp (ξ * f m z)) U (x, y)) atTop
      (𝓝 (D.internal U (x, y))) := by
  have hbnd : ∀ m : ℕ, ENNReal.ofReal (Real.exp (-(|ξ| * (1 / ((m : ℝ) + 1))))) * D.internal U (x, y) ≤
        D.weightedDistOn (fun z => Real.exp (ξ * f m z)) U (x, y) ∧
      D.weightedDistOn (fun z => Real.exp (ξ * f m z)) U (x, y) ≤
        ENNReal.ofReal (Real.exp (|ξ| * (1 / ((m : ℝ) + 1)))) * D.internal U (x, y) := by
    intro m
    refine D.weightedDistOn_exp_bounds ξ (f m) U (fun z hz => ?_) (fun z hz => ?_) x y
    · have h1 : |ξ * f m z| ≤ |ξ| * (1 / ((m : ℝ) + 1)) := by
        rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hf m z hz) (abs_nonneg ξ)
      exact (abs_le.mp h1).1
    · have h1 : |ξ * f m z| ≤ |ξ| * (1 / ((m : ℝ) + 1)) := by
        rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hf m z hz) (abs_nonneg ξ)
      exact (abs_le.mp h1).2
  have hsmall : Tendsto (fun m : ℕ => |ξ| * (1 / ((m : ℝ) + 1))) atTop (𝓝 0) := by
    have := tendsto_one_div_add_atTop_nhds_zero_nat.const_mul |ξ|
    simpa only [mul_zero] using this
  have hlo : Tendsto (fun m : ℕ => ENNReal.ofReal (Real.exp (-(|ξ| * (1 / ((m : ℝ) + 1)))))) atTop
      (𝓝 1) := by
    have := (ENNReal.continuous_ofReal.tendsto _).comp
      ((Real.continuous_exp.tendsto _).comp hsmall.neg)
    simpa [Function.comp_def] using this
  have hhi : Tendsto (fun m : ℕ => ENNReal.ofReal (Real.exp (|ξ| * (1 / ((m : ℝ) + 1))))) atTop
      (𝓝 1) := by
    have := (ENNReal.continuous_ofReal.tendsto _).comp ((Real.continuous_exp.tendsto _).comp hsmall)
    simpa [Function.comp_def] using this
  have h1 := ENNReal.Tendsto.mul_const hlo (Or.inl one_ne_zero) (b := D.internal U (x, y))
  have h2 := ENNReal.Tendsto.mul_const hhi (Or.inl one_ne_zero) (b := D.internal U (x, y))
  rw [one_mul] at h1 h2
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le h1 h2 (fun m => (hbnd m).1) (fun m => (hbnd m).2)

/-- **The limiting intrinsic distance from the weighted fine coordinates.** Suppose the coarse
corrections `G_k → G` locally uniformly and `U` lies in the ball of radius `N`. Let
`j_m = coarseIdx G N m` select dense-family functions within `1/(m+1)` of `G` on that ball. Then the
intrinsic distance of the limit in `U` is the limit over `m` of the buffered liminfs of the
normalized LFPP intrinsic distances of `h_k + (𝒢_{j_m} − G_k)`. -/
theorem internal_eq_lim_fine (ρr : S11Realization d) (hd : 0 < d)
    (ξ : ℝ) (ρ : Mollifier d) (ε : ℕ → Scale) (hε : Tendsto (fun k => (ε k).1) atTop (𝓝 0))
    (c : ℕ → Scale) (h : ℕ → Distribution d)
    (hDn : ∀ k, ρr.Dext k = normalizedApproximation ξ ρ (ε k) (c k) (h k))
    (G : ℕ → C(Space d, ℝ)) (G' : C(Space d, ℝ))
    (hG : ∀ K : Set (Space d), IsCompact K →
      TendstoUniformlyOn (fun k => (G k : Space d → ℝ)) G' atTop K)
    {U : Set (Space d)} (hU : IsOpen U) {N : ℕ} (hUN : ∀ x ∈ U, ‖x‖ < N) (p q : Fin d → ℚ)
    (hp : HigherDimLFPP.ratPt p ∈ U) (hq : HigherDimLFPP.ratPt q ∈ U) :
    Tendsto (fun m : ℕ => ⨅ V : BufferPolycube U (HigherDimLFPP.ratPt p) (HigherDimLFPP.ratPt q),
        liminf (fun k => ENNReal.ofReal (c k).1⁻¹ * lfppDistanceIn ξ ρ (ε k)
          (addFun (h k) (coarseDense d (coarseIdx G' N m) - G k))
          V.1.openSet (HigherDimLFPP.ratPt p) (HigherDimLFPP.ratPt q)) atTop) atTop
      (𝓝 ((ρr.limit hd).internal U (⟨HigherDimLFPP.ratPt p, hp⟩, ⟨HigherDimLFPP.ratPt q, hq⟩))) := by
  have heq : ∀ m : ℕ, (⨅ V : BufferPolycube U (HigherDimLFPP.ratPt p) (HigherDimLFPP.ratPt q),
      liminf (fun k => ENNReal.ofReal (c k).1⁻¹ * lfppDistanceIn ξ ρ (ε k)
        (addFun (h k) (coarseDense d (coarseIdx G' N m) - G k))
        V.1.openSet (HigherDimLFPP.ratPt p) (HigherDimLFPP.ratPt q)) atTop) =
      (ρr.limit hd).weightedDistOn
        (fun z => Real.exp (ξ * (coarseDense d (coarseIdx G' N m) - G') z)) U
        (HigherDimLFPP.ratPt p, HigherDimLFPP.ratPt q) := by
    intro m
    refine (weightedDistOn_eq_liminf_fine ρr hd ξ ρ ε hε c h hDn
      (fun k => coarseDense d (coarseIdx G' N m) - G k) (coarseDense d (coarseIdx G' N m) - G')
      (fun K hK => ?_) hU p q hp hq).symm
    have := (hG K hK)
    rw [Metric.tendstoUniformlyOn_iff] at this ⊢
    intro η hη
    filter_upwards [this η hη] with k hk x hx
    have := hk x hx
    simp only [ContinuousMap.sub_apply]
    rw [Real.dist_eq] at this ⊢
    rw [show coarseDense d (coarseIdx G' N m) x - G' x -
        (coarseDense d (coarseIdx G' N m) x - G k x) = G k x - G' x by ring, abs_sub_comm]
    exact this
  have hsmall : ∀ (m : ℕ), ∀ z ∈ U,
      |(coarseDense d (coarseIdx G' N m) - G') z| ≤ 1 / ((m : ℝ) + 1) := by
    intro m z hz
    have h1 := abs_sub_le_coarseDist G' (coarseDense d (coarseIdx G' N m)) (hUN z hz)
    have h2 := coarseIdx_spec G' N m
    simp only [ContinuousMap.sub_apply]
    rw [abs_sub_comm]
    exact h1.trans h2.le
  have hlim := tendsto_weightedDistOn_of_small (ρr.limit hd) ξ U
    (⟨HigherDimLFPP.ratPt p, hp⟩ : U) (⟨HigherDimLFPP.ratPt q, hq⟩ : U)
    (fun m z => (coarseDense d (coarseIdx G' N m) - G') z) hsmall
  exact hlim.congr fun m => (heq m).symm

end PositiveQMetric.S11

#print axioms PositiveQMetric.S11.tendstoUniformlyOn_perturbation_varying
#print axioms PositiveQMetric.S11.weightedDistOn_eq_liminf_fine
#print axioms PositiveQMetric.S11.tendsto_weightedDistOn_of_small
#print axioms PositiveQMetric.S11.internal_eq_lim_fine
