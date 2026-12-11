import ParameterizedWalk.Tiling.NoFlux
import ParameterizedWalk.Tiling.DecayMeasure
import ParameterizedWalk.Prototype.PDE
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.Analysis.Calculus.ContDiff.Convolution

/-!
# The flux identity

Blueprint W3 Lemma 4.B (requests Q12, Q18; Lemma 9.8 with `σ = ν - u_C μ`, for a tile): if `u ∈ C¹(D)` solves
`-Δu + uμ = ν₁ - ν₂` weakly in `D`, and `P_v ⊆ D` is an essentially covered cell with `μ(∂P_v) = ν_j(∂P_v) = 0`, then
`∑_{w ∼ v} ∫_{H_{v,w}} ∇u · (w-v)/‖w-v‖ dH^{d-1} = ∫_{P_v} u dμ - ν₁(P_v) + ν₂(P_v)`.

Instead of mollifying `u` (blueprint), we test the weak form with the mollified indicator `g_b = 1_{P_v} * ρ_b`: its
gradient at `y` is `-∑_w ν_w ∫_{H_w} ρ_b(y - x) dH(x)`, by the divergence theorem in the cell for `x ↦ ρ_b(y - x)`; so
`∫ ∇u · ∇g_b → -∑_w ∫_{H_w} ∇u · ν_w`, while `∫ u g_b dμ → ∫_{P_v} u dμ` and `∫ g_b dν_j → ν_j(P_v)` by dominated
convergence. No second derivative of `u` and no cutoff of `u` is needed.
-/

open scoped BigOperators ENNReal NNReal MeasureTheory Topology ContDiff Convolution Pointwise
open MeasureTheory Filter

namespace ParameterizedWalk.CellGeometry

open BouRabeeGwynne

variable {m : ℕ}

/-- The mollified indicator `g_b = 1_P * ρ_b`. -/
noncomputable def cellBump (P : Set (Euc m)) (b : ContDiffBump (0 : Euc m)) (y : Euc m) : ℝ :=
  ∫ x in P, b.normed volume (y - x)

section CellBump

variable {P : Set (Euc m)} (b : ContDiffBump (0 : Euc m))

private lemma cellBump_eq_convolution (hP : IsCompact P) :
    cellBump P b = (P.indicator fun _ => (1 : ℝ)) ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume]
      b.normed volume := by
  funext y
  rw [cellBump, convolution_def, ← integral_indicator hP.measurableSet]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  by_cases hx : x ∈ P <;> simp [hx]

private lemma locallyIntegrable_indicator (hP : IsCompact P) :
    LocallyIntegrable (P.indicator fun _ => (1 : ℝ)) volume := by
  refine ((integrable_indicator_iff hP.measurableSet).mpr ?_).locallyIntegrable
  exact integrableOn_const hP.measure_lt_top.ne

/-- `g_b` is smooth. -/
theorem contDiff_cellBump (hP : IsCompact P) : ContDiff ℝ ∞ (cellBump P b) := by
  rw [cellBump_eq_convolution b hP]
  exact b.hasCompactSupport_normed.contDiff_convolution_right _ (locallyIntegrable_indicator hP)
    b.contDiff_normed

/-- The derivative of `g_b` falls on the mollifier. -/
theorem fderiv_cellBump (hP : IsCompact P) (y e : Euc m) :
    fderiv ℝ (cellBump P b) y e = ∫ x in P, fderiv ℝ (b.normed volume) (y - x) e := by
  have hρ : ContDiff ℝ 1 (b.normed volume) := b.contDiff_normed
  have hf := b.hasCompactSupport_normed.hasFDerivAt_convolution_right
    (ContinuousLinearMap.lsmul ℝ ℝ) (locallyIntegrable_indicator hP) hρ y
  rw [← cellBump_eq_convolution b hP] at hf
  rw [hf.fderiv, convolution_def]
  have hint := (b.hasCompactSupport_normed.fderiv (𝕜 := ℝ)).convolutionExists_right
    ((ContinuousLinearMap.lsmul ℝ ℝ).precompR (Euc m)) (locallyIntegrable_indicator hP)
    (hρ.continuous_fderiv one_ne_zero) y
  rw [ContinuousLinearMap.integral_apply hint, ← integral_indicator hP.measurableSet]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  by_cases hx : x ∈ P <;> simp [hx]

private lemma normed_eq_zero_of_le {x y : Euc m} (h : b.rOut ≤ dist y x) : b.normed volume (y - x) = 0 := by
  by_contra hne
  have hmem : y - x ∈ Function.support (b.normed volume) := hne
  rw [b.support_normed_eq, Metric.mem_ball, dist_zero_right, ← dist_eq_norm] at hmem
  exact absurd hmem (not_lt.mpr h)

/-- `g_b` vanishes outside the `rOut`-thickening of `P`. -/
theorem cellBump_eq_zero {y : Euc m} (hy : y ∉ Metric.cthickening b.rOut P) :
    cellBump P b y = 0 := by
  refine setIntegral_eq_zero_of_forall_eq_zero fun x hx => normed_eq_zero_of_le b ?_
  by_contra hlt
  exact hy (Metric.mem_cthickening_of_dist_le y x _ _ hx (not_le.mp hlt).le)

theorem tsupport_cellBump_subset :
    tsupport (cellBump P b) ⊆ Metric.cthickening b.rOut P :=
  closure_minimal (fun y hy => by
    by_contra hn
    exact hy (cellBump_eq_zero b hn)) Metric.isClosed_cthickening

theorem hasCompactSupport_cellBump (hP : IsCompact P) : HasCompactSupport (cellBump P b) :=
  HasCompactSupport.of_support_subset_isCompact hP.cthickening
    (subset_tsupport _ |>.trans (tsupport_cellBump_subset b))

theorem cellBump_nonneg (y : Euc m) : 0 ≤ cellBump P b y :=
  integral_nonneg fun _ => b.nonneg_normed _

private lemma integrable_normed_sub (y : Euc m) :
    Integrable (fun x => b.normed volume (y - x)) volume :=
  (b.integrable_normed).comp_sub_left y

private lemma integral_normed_sub (y : Euc m) : ∫ x, b.normed volume (y - x) = 1 := by
  rw [integral_sub_left_eq_self (b.normed volume) volume y, b.integral_normed]

theorem cellBump_le_one (y : Euc m) : cellBump P b y ≤ 1 := by
  rw [← integral_normed_sub b y]
  exact setIntegral_le_integral (integrable_normed_sub b y)
    (Eventually.of_forall fun x => b.nonneg_normed _)

/-- `g_b = 1` at the points whose `rOut`-ball lies in `P`. -/
theorem cellBump_eq_one {y : Euc m} (hy : Metric.ball y b.rOut ⊆ P) :
    cellBump P b y = 1 := by
  rw [← integral_normed_sub b y]
  refine setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => normed_eq_zero_of_le b ?_
  by_contra hlt
  exact hx (hy (Metric.mem_ball'.mpr (not_le.mp hlt)))

/-- As `rOut → 0`, `∫ f g_b dm → ∫_P f dm`, if `m` does not charge `∂P`. -/
theorem tendsto_integral_mul_cellBump (hP : IsCompact P) {K : Set (Euc m)} (hK : IsCompact K) (hPK : P ⊆ K)
    (μ : Measure (Euc m)) (hμK : μ K ≠ ⊤) (hbd : μ (frontier P) = 0) {f : Euc m → ℝ}
    (hf : ContinuousOn f K) (b : ℕ → ContDiffBump (0 : Euc m))
    (hsupp : ∀ k, Metric.cthickening (b k).rOut P ⊆ K)
    (hb : Tendsto (fun k => (b k).rOut) atTop (𝓝 0)) :
    Tendsto (fun k => ∫ y, f y * cellBump P (b k) y ∂μ) atTop (𝓝 (∫ y in P, f y ∂μ)) := by
  classical
  let F : Euc m → ℝ := K.indicator f
  have hFint : Integrable F μ := (integrable_indicator_iff hK.measurableSet).mpr
    (hf.integrableOn_of_subset_isCompact hK hK.measurableSet Set.Subset.rfl hμK)
  have hFm : AEStronglyMeasurable F μ := hFint.aestronglyMeasurable
  have hcongr (k : ℕ) : ∫ y, f y * cellBump P (b k) y ∂μ = ∫ y, F y * cellBump P (b k) y ∂μ := by
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    by_cases hy : y ∈ K
    · simp only [F, Set.indicator_of_mem hy]
    · have hg : cellBump P (b k) y = 0 := cellBump_eq_zero (b k) fun h => hy (hsupp k h)
      simp [hg]
  have hlimit : ∫ y in P, f y ∂μ = ∫ y, F y * P.indicator (fun _ => (1 : ℝ)) y ∂μ := by
    rw [← integral_indicator hP.measurableSet]
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    by_cases hy : y ∈ P
    · simp [F, Set.indicator_of_mem hy, Set.indicator_of_mem (hPK hy)]
    · simp [Set.indicator_of_notMem hy]
  simp_rw [hcongr]
  rw [hlimit]
  refine tendsto_integral_of_dominated_convergence (fun y => ‖F y‖) (fun k => ?_) hFint.norm
    (fun k => Eventually.of_forall fun y => ?_) ?_
  · exact hFm.mul (contDiff_cellBump (b k) hP).continuous.aestronglyMeasurable
  · rw [norm_mul, Real.norm_of_nonneg (cellBump_nonneg (b k) y)]
    exact mul_le_of_le_one_right (norm_nonneg _) (cellBump_le_one (b k) y)
  · have hae : ∀ᵐ y ∂μ, y ∉ frontier P := measure_eq_zero_iff_ae_notMem.mp hbd
    filter_upwards [hae] with y hy
    refine Tendsto.const_mul _ ?_
    by_cases hint : y ∈ interior P
    · obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp isOpen_interior y hint
      rw [Set.indicator_of_mem (interior_subset hint)]
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [hb.eventually (gt_mem_nhds hε)] with k hk
      exact (cellBump_eq_one (b k)
        ((Metric.ball_subset_ball hk.le).trans (hball.trans interior_subset))).symm
    · have hyP : y ∉ P := by
        intro hyP
        rw [frontier, hP.isClosed.closure_eq] at hy
        exact hy ⟨hyP, hint⟩
      rw [Set.indicator_of_notMem hyP]
      obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hP.isClosed.isOpen_compl y hyP
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [hb.eventually (ge_mem_nhds hε)] with k hk
      refine (setIntegral_eq_zero_of_forall_eq_zero fun x hx =>
        normed_eq_zero_of_le (b k) (hk.trans ?_)).symm
      by_contra hlt
      exact hball (Metric.mem_ball'.mpr (not_le.mp hlt)) hx

end CellBump

section Tiling

variable {n : ℕ} {T : OrthogonalTiling (n + 1)}

/-- `y ↦ ∫_{H_{v,w}} ρ_b(y - x) dH^{d-1}(x)`. -/
noncomputable def facetMollifier (T : OrthogonalTiling (n + 1)) (b : ContDiffBump (0 : Euc (n + 1)))
    (v w : T.V) (y : Euc (n + 1)) : ℝ :=
  ∫ x in T.facet v w, b.normed volume (y - x) ∂μHE[n]

private lemma fderiv_normed_sub (b : ContDiffBump (0 : Euc (n + 1))) (y x e : Euc (n + 1)) :
    fderiv ℝ (fun x => b.normed volume (y - x)) x e = -fderiv ℝ (b.normed volume) (y - x) e := by
  have hρ : ContDiff ℝ 1 (b.normed volume) := b.contDiff_normed
  have h1 : HasFDerivAt (b.normed volume) (fderiv ℝ (b.normed volume) (y - x)) (y - x) :=
    (hρ.differentiable one_ne_zero (y - x)).hasFDerivAt
  have h2 : HasFDerivAt (fun x : Euc (n + 1) => y - x)
      (-ContinuousLinearMap.id ℝ (Euc (n + 1))) x := (hasFDerivAt_id x).const_sub y
  have h3 := h1.comp x h2
  rw [show (fun x => b.normed volume (y - x)) = b.normed volume ∘ fun x => y - x from rfl, h3.fderiv]
  simp

/-- The gradient of the mollified indicator of a cell, by the divergence theorem in the cell. -/
theorem fderiv_cellBump_eq_sum {v : T.V} (hv : EssentiallyCovered T v) (hfin : (T.neighbors v).Finite)
    (b : ContDiffBump (0 : Euc (n + 1))) (i : Fin (n + 1)) (y : Euc (n + 1)) :
    fderiv ℝ (cellBump (T.cell v).carrier b) y (coordinateAxis i) =
      -∑ w ∈ T.neighborFinset v hfin, ((T.pos w - T.pos v) i / ‖T.pos w - T.pos v‖) *
        facetMollifier T b v w y := by
  have hρ : ContDiff ℝ 1 (b.normed volume) := b.contDiff_normed
  have hf : ContDiff ℝ 1 (fun x => b.normed volume (y - x)) := hρ.comp (contDiff_const.sub contDiff_id)
  have h := sum_coordinate_contact_integral_eq_integral_fderiv i hv hfin isOpen_univ
    (Set.subset_univ _) hf.contDiffOn
  simp only [fderiv_normed_sub, integral_const_mul] at h
  rw [integral_neg] at h
  rw [fderiv_cellBump b (T.cell v).compact]
  simp only [facetMollifier]
  rw [h, neg_neg]

/-- The inner product of two gradients in coordinates. -/
theorem inner_gradient_eq_sum (u φ : Euc (n + 1) → ℝ) (y : Euc (n + 1)) :
    inner ℝ (gradient u y) (gradient φ y) =
      ∑ i, fderiv ℝ u y (coordinateAxis i) * fderiv ℝ φ y (coordinateAxis i) := by
  rw [← (EuclideanSpace.basisFun (Fin (n + 1)) ℝ).sum_inner_mul_inner]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h1 : inner ℝ (gradient u y) (EuclideanSpace.basisFun (Fin (n + 1)) ℝ i) =
      fderiv ℝ u y (coordinateAxis i) := by
    rw [gradient, InnerProductSpace.toDual_symm_apply]
    rfl
  have h2 : inner ℝ (EuclideanSpace.basisFun (Fin (n + 1)) ℝ i) (gradient φ y) =
      fderiv ℝ φ y (coordinateAxis i) := by
    rw [real_inner_comm, gradient, InnerProductSpace.toDual_symm_apply]
    rfl
  rw [h1, h2]

private lemma isFiniteMeasure_restrict_facet {v w : T.V} (hvw : T.adj v w) :
    IsFiniteMeasure ((μHE[n] : Measure (Euc (n + 1))).restrict (T.facet v w)) :=
  ⟨by
    rw [Measure.restrict_apply_univ]
    exact (T.toTilingData.facetVolume_ne_top hvw).lt_top⟩

private lemma integrable_prod_mollifier {K : Set (Euc (n + 1))} (hK : IsCompact K)
    {F : Euc (n + 1) → ℝ} (hF : ContinuousOn F K) (b : ContDiffBump (0 : Euc (n + 1)))
    {v w : T.V} (hvw : T.adj v w) :
    Integrable (fun q : Euc (n + 1) × Euc (n + 1) => F q.1 * b.normed volume (q.1 - q.2))
      ((volume.restrict K).prod ((μHE[n]).restrict (T.facet v w))) := by
  have : IsFiniteMeasure (volume.restrict K) :=
    ⟨by simpa using hK.measure_lt_top⟩
  have := isFiniteMeasure_restrict_facet hvw
  obtain ⟨C₁, hC₁⟩ := hK.exists_bound_of_continuousOn hF
  have hρc : Continuous (b.normed volume) := b.contDiff_normed.continuous (n := 1)
  obtain ⟨C₂, hC₂⟩ := hρc.bounded_above_of_compact_support b.hasCompactSupport_normed
  have hm : AEStronglyMeasurable (fun q : Euc (n + 1) × Euc (n + 1) =>
      F q.1 * b.normed volume (q.1 - q.2))
      ((volume.restrict K).prod ((μHE[n]).restrict (T.facet v w))) := by
    refine AEStronglyMeasurable.mul ?_ (by fun_prop : Continuous fun q : Euc (n + 1) × Euc (n + 1) =>
      b.normed volume (q.1 - q.2)).aestronglyMeasurable
    exact (hF.aestronglyMeasurable hK.measurableSet).comp_fst
  refine Integrable.of_bound hm (C₁ * C₂) ?_
  have hae : ∀ᵐ q : Euc (n + 1) × Euc (n + 1) ∂((volume.restrict K).prod
      ((μHE[n]).restrict (T.facet v w))), q.1 ∈ K :=
    Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem hK.measurableSet)
  filter_upwards [hae] with q hq
  rw [norm_mul]
  exact mul_le_mul (hC₁ _ hq) (hC₂ _) (norm_nonneg _) ((norm_nonneg _).trans (hC₁ _ hq))

/-- A mollified average is close to the value of a continuous function. -/
private lemma abs_integral_mollifier_sub_le {K : Set (Euc (n + 1))} (hK : IsCompact K)
    {F : Euc (n + 1) → ℝ} (hF : ContinuousOn F K) {ε : ℝ} (b : ContDiffBump (0 : Euc (n + 1)))
    {x : Euc (n + 1)} (hx : x ∈ K) (hball : Metric.ball x b.rOut ⊆ K)
    (hε : ∀ y ∈ K, dist y x < b.rOut → |F y - F x| ≤ ε) :
    |(∫ y in K, F y * b.normed volume (y - x)) - F x| ≤ ε := by
  have hρc : Continuous (b.normed volume) := b.contDiff_normed.continuous (n := 1)
  have hint₁ : Integrable (fun y => b.normed volume (y - x)) volume :=
    b.integrable_normed.comp_sub_right x
  have hone : ∫ y in K, b.normed volume (y - x) = 1 := by
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero]
    · rw [integral_sub_right_eq_self (b.normed volume) x, b.integral_normed]
    · intro y hy
      refine normed_eq_zero_of_le b ?_
      by_contra hlt
      exact hy (hball (Metric.mem_ball.mpr (not_le.mp hlt)))
  have hint₂ : IntegrableOn (fun y => F y * b.normed volume (y - x)) K :=
    (hF.mul (by fun_prop : Continuous fun y => b.normed volume (y - x)).continuousOn).integrableOn_compact hK
  have hdiff : (∫ y in K, F y * b.normed volume (y - x)) - F x =
      ∫ y in K, (F y - F x) * b.normed volume (y - x) := by
    have h3 : F x = ∫ y in K, F x * b.normed volume (y - x) := by
      rw [integral_const_mul, hone, mul_one]
    rw [h3, ← integral_sub hint₂ (hint₁.integrableOn.const_mul _)]
    · refine integral_congr_ae (Eventually.of_forall fun y => ?_)
      simp only [sub_mul, h3.symm]
  rw [hdiff]
  have hε0 : (0 : ℝ) ≤ ε := by
    have := hε x hx (by simpa using b.rOut_pos)
    simpa using this
  have hle := norm_integral_le_of_norm_le (μ := volume.restrict K)
    (f := fun y => (F y - F x) * b.normed volume (y - x))
    (g := fun y => ε * b.normed volume (y - x)) (hint₁.integrableOn.const_mul _) ?_
  · rw [integral_const_mul, hone, mul_one, Real.norm_eq_abs] at hle
    exact hle
  · filter_upwards [ae_restrict_mem hK.measurableSet] with y hy
    rw [norm_mul, Real.norm_of_nonneg (b.nonneg_normed _), Real.norm_eq_abs]
    by_cases hd : dist y x < b.rOut
    · exact mul_le_mul_of_nonneg_right (hε y hy hd) (b.nonneg_normed _)
    · rw [normed_eq_zero_of_le b (not_lt.mp hd)]
      simp

/-- Limit of the integrals of `F · ∫_H ρ_b(y - x) dH(x)`, as the mollifier concentrates, for `F` continuous on a
compact neighbourhood of the contact `H`. -/
private lemma tendsto_integral_mul_facetMollifier {v w : T.V} (hvw : T.adj v w)
    {K : Set (Euc (n + 1))} (hK : IsCompact K) {F : Euc (n + 1) → ℝ} (hF : ContinuousOn F K)
    (b : ℕ → ContDiffBump (0 : Euc (n + 1)))
    (hball : ∀ k, ∀ x ∈ T.facet v w, Metric.ball x (b k).rOut ⊆ K) (hHK : T.facet v w ⊆ K)
    (hb : Tendsto (fun k => (b k).rOut) atTop (𝓝 0)) :
    Tendsto (fun k => ∫ y in K, F y * facetMollifier T (b k) v w y) atTop
      (𝓝 (∫ x in T.facet v w, F x ∂μHE[n])) := by
  have := isFiniteMeasure_restrict_facet hvw
  have hswap (k : ℕ) : ∫ y in K, F y * facetMollifier T (b k) v w y =
      ∫ x in T.facet v w, ∫ y in K, F y * (b k).normed volume (y - x) ∂volume ∂μHE[n] := by
    simp only [facetMollifier, ← integral_const_mul]
    exact integral_integral_swap (f := fun y x => F y * (b k).normed volume (y - x))
      (integrable_prod_mollifier hK hF (b k) hvw)
  have hFH : IntegrableOn F (T.facet v w) (μHE[n]) :=
    (hF.mono hHK).integrableOn_of_subset_isCompact (T.toTilingData.facet_compact v w)
      (T.toTilingData.facet_compact v w).measurableSet Set.Subset.rfl
      (T.toTilingData.facetVolume_ne_top hvw)
  have hunif := hK.uniformContinuousOn_of_continuous hF
  rw [Metric.tendsto_atTop]
  intro ε hε
  set V : ℝ := (T.facetVolume v w).toReal with hV
  have hV0 : 0 ≤ V := ENNReal.toReal_nonneg
  have hε' : 0 < ε / (2 * (V + 1)) := by positivity
  obtain ⟨δ, hδ, hδF⟩ := Metric.uniformContinuousOn_iff.mp hunif _ hε'
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hb δ hδ
  refine ⟨N, fun k hk => ?_⟩
  have hk' : (b k).rOut < δ := by
    have := hN k hk
    rw [Real.dist_eq, sub_zero, abs_of_pos (b k).rOut_pos] at this
    exact this
  rw [hswap, Real.dist_eq, ← integral_sub
    ((integrable_prod_mollifier hK hF (b k) hvw).integral_prod_right) hFH, ← Real.norm_eq_abs]
  refine (norm_setIntegral_le_of_norm_le_const (C := ε / (2 * (V + 1)))
    (T.toTilingData.facetVolume_ne_top hvw).lt_top fun x hx => ?_).trans_lt ?_
  · rw [Real.norm_eq_abs]
    refine abs_integral_mollifier_sub_le hK hF (b k) (hHK hx) (hball k x hx) fun y hy hd => ?_
    exact (Real.dist_eq _ _ ▸ (hδF y hy x (hHK hx) (hd.trans hk')).le)
  · change ε / (2 * (V + 1)) * (T.facetVolume v w).toReal < ε
    rw [← hV, div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
    nlinarith

/-- The flux through a contact of a `C¹` function, in coordinates. -/
private lemma surfaceFlux_eq_sum {v w : T.V} (hvw : T.adj v w) {D : Set (Euc (n + 1))}
    (hD : IsOpen D) (hHD : T.facet v w ⊆ D) {u : Euc (n + 1) → ℝ} (hu : ContDiffOn ℝ 1 u D) :
    T.surfaceFlux u v w = ∑ i : Fin (n + 1), ((T.pos w - T.pos v) i / ‖T.pos w - T.pos v‖) *
      ∫ x in T.facet v w, fderiv ℝ u x (coordinateAxis i) ∂μHE[n] := by
  have hint (i : Fin (n + 1)) : IntegrableOn (fun x => fderiv ℝ u x (coordinateAxis i))
      (T.facet v w) (μHE[n]) :=
    (((hu.continuousOn_fderiv_of_isOpen hD le_rfl).clm_apply continuousOn_const).mono
      hHD).integrableOn_of_subset_isCompact (T.toTilingData.facet_compact v w)
      (T.toTilingData.facet_compact v w).measurableSet Set.Subset.rfl
      (T.toTilingData.facetVolume_ne_top hvw)
  simp only [← integral_const_mul]
  rw [← integral_finsetSum _ fun i _ => (hint i).const_mul _]
  unfold OrthogonalTiling.surfaceFlux
  simp only [Nat.add_sub_cancel]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  dsimp only
  rw [continuousLinearMap_apply_eq_sum_coordinates]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [OrthogonalTiling.unitEdgeDirection, PiLp.smul_apply, smul_eq_mul, coordinateAxis,
    div_eq_mul_inv, mul_comm (‖T.pos w - T.pos v‖⁻¹)]

private theorem sum_surfaceFlux_eq_measure_succ {v : T.V} (hv : EssentiallyCovered T v)
    (hfin : (T.neighbors v).Finite) {D : Set (Euc (n + 1))} (hD : IsOpen D)
    (hPD : (T.cell v).carrier ⊆ D) {μ ν₁ ν₂ : Measure (Euc (n + 1))}
    (hμK : ∀ K, IsCompact K → K ⊆ D → μ K ≠ ⊤) (hν₁K : ∀ K, IsCompact K → K ⊆ D → ν₁ K ≠ ⊤)
    (hν₂K : ∀ K, IsCompact K → K ⊆ D → ν₂ K ≠ ⊤)
    (hμ : μ (frontier (T.cell v).carrier) = 0) (hν₁ : ν₁ (frontier (T.cell v).carrier) = 0)
    (hν₂ : ν₂ (frontier (T.cell v).carrier) = 0) {u : Euc (n + 1) → ℝ} (hu : ContDiffOn ℝ 1 u D)
    (hweak : IsWeakSolution D μ ν₁ ν₂ u) :
    ∑ w ∈ T.neighborFinset v hfin, T.surfaceFlux u v w =
      (∫ y in (T.cell v).carrier, u y ∂μ) - (ν₁ (T.cell v).carrier).toReal +
        (ν₂ (T.cell v).carrier).toReal := by
  classical
  set P := (T.cell v).carrier with hPdef
  have hP : IsCompact P := (T.cell v).compact
  obtain ⟨r₀, hr₀, hr₀D⟩ := hP.exists_cthickening_subset_open hD hPD
  set K := Metric.cthickening r₀ P with hKdef
  have hK : IsCompact K := hP.cthickening
  have hPK : P ⊆ K := Metric.self_subset_cthickening P
  have hrpos (k : ℕ) : 0 < r₀ / ((k : ℝ) + 1) := by positivity
  let b : ℕ → ContDiffBump (0 : Euc (n + 1)) := fun k =>
    ⟨r₀ / ((k : ℝ) + 1) / 2, r₀ / ((k : ℝ) + 1), half_pos (hrpos k), half_lt_self (hrpos k)⟩
  have hrle (k : ℕ) : (b k).rOut ≤ r₀ := by
    change r₀ / ((k : ℝ) + 1) ≤ r₀
    refine div_le_self hr₀.le ?_
    have : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    linarith
  have hb : Tendsto (fun k => (b k).rOut) atTop (𝓝 0) := by
    have h := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul r₀
    rw [mul_zero] at h
    refine h.congr fun k => ?_
    change r₀ * (1 / ((k : ℝ) + 1)) = r₀ / ((k : ℝ) + 1)
    ring
  have hsupp (k : ℕ) : Metric.cthickening (b k).rOut P ⊆ K := Metric.cthickening_mono (hrle k) P
  have hballK (k : ℕ) (x : Euc (n + 1)) (hx : x ∈ P) : Metric.ball x (b k).rOut ⊆ K :=
    fun y hy => hsupp k (Metric.mem_cthickening_of_dist_le y x _ _ hx (Metric.mem_ball.mp hy).le)
  let F (i : Fin (n + 1)) : Euc (n + 1) → ℝ := fun y => fderiv ℝ u y (coordinateAxis i)
  have hFD (i : Fin (n + 1)) : ContinuousOn (F i) D :=
    (hu.continuousOn_fderiv_of_isOpen hD le_rfl).clm_apply continuousOn_const
  have hFK (i : Fin (n + 1)) : ContinuousOn (F i) K := (hFD i).mono hr₀D
  let N := T.neighborFinset v hfin
  let c (w : T.V) (i : Fin (n + 1)) : ℝ := (T.pos w - T.pos v) i / ‖T.pos w - T.pos v‖
  have hNadj {w : T.V} (hw : w ∈ N) : T.adj v w := (T.mem_neighborFinset hfin).mp hw
  -- the first term of the weak form
  have hfirst (k : ℕ) : ∫ y in D, inner ℝ (gradient u y) (gradient (cellBump P (b k)) y) =
      -∑ i, ∑ w ∈ N, c w i * ∫ y in K, F i y * facetMollifier T (b k) v w y := by
    have hzero : ∀ y ∈ D \ K, inner ℝ (gradient u y) (gradient (cellBump P (b k)) y) = 0 := by
      intro y hy
      rw [inner_gradient_eq_sum]
      refine Finset.sum_eq_zero fun i _ => ?_
      have hy' : y ∉ tsupport (cellBump P (b k)) :=
        fun h => hy.2 (hsupp k (tsupport_cellBump_subset (b k) h))
      rw [fderiv_of_notMem_tsupport ℝ hy']
      simp
    rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hD.measurableSet hr₀D hzero]
    have hint (i : Fin (n + 1)) (w : T.V) (hw : w ∈ N) :
        IntegrableOn (fun y => F i y * facetMollifier T (b k) v w y) K := by
      have := isFiniteMeasure_restrict_facet (hNadj hw)
      have := (integrable_prod_mollifier hK (hFK i) (b k) (hNadj hw)).integral_prod_left
      simpa only [integral_const_mul, facetMollifier, IntegrableOn] using this
    have hpoint : ∀ y, inner ℝ (gradient u y) (gradient (cellBump P (b k)) y) =
        -∑ i, ∑ w ∈ N, c w i * (F i y * facetMollifier T (b k) v w y) := by
      intro y
      rw [inner_gradient_eq_sum, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [fderiv_cellBump_eq_sum hv hfin (b k) i y, mul_neg, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun w _ => ?_
      simp only [c, F]
      ring
    simp only [hpoint]
    rw [integral_neg, integral_finsetSum _ fun i _ => integrable_finsetSum _ fun w hw =>
      (hint i w hw).const_mul _]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [integral_finsetSum _ fun w hw => (hint i w hw).const_mul _]
    exact Finset.sum_congr rfl fun w _ => integral_const_mul _ _
  have hfirstlim : Tendsto (fun k => ∫ y in D, inner ℝ (gradient u y) (gradient (cellBump P (b k)) y))
      atTop (𝓝 (-∑ w ∈ N, T.surfaceFlux u v w)) := by
    simp only [hfirst]
    have hflux : ∑ w ∈ N, T.surfaceFlux u v w =
        ∑ i, ∑ w ∈ N, c w i * ∫ x in T.facet v w, F i x ∂μHE[n] := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun w hw => ?_
      exact surfaceFlux_eq_sum (hNadj hw) hD (fun x hx => hPD hx.1) hu
    rw [hflux]
    refine (tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun w hw => ?_).neg
    refine (tendsto_integral_mul_facetMollifier (hNadj hw) hK (hFK i) b ?_ ?_ hb).const_mul _
    · exact fun k x hx => hballK k x hx.1
    · exact fun x hx => hPK hx.1
  -- the remaining terms
  have hμlim := tendsto_integral_mul_cellBump hP hK hPK μ (hμK K hK hr₀D) hμ
    (hu.continuousOn.mono hr₀D) b hsupp hb
  have hνlim {ν : Measure (Euc (n + 1))} (hνK : ν K ≠ ⊤) (hνb : ν (frontier P) = 0) :
      Tendsto (fun k => ∫ y, cellBump P (b k) y ∂ν) atTop (𝓝 (ν P).toReal) := by
    have h := tendsto_integral_mul_cellBump (f := fun _ => (1 : ℝ)) hP hK hPK ν hνK hνb
      continuousOn_const b hsupp hb
    simpa [Measure.real] using h
  have hid (k : ℕ) := hweak (cellBump P (b k)) (contDiff_cellBump (b k) hP)
    (hasCompactSupport_cellBump (b k) hP)
    ((tsupport_cellBump_subset (b k)).trans ((hsupp k).trans hr₀D))
  have hL := hfirstlim.add hμlim
  have hR := (hνlim (hν₁K K hK hr₀D) hν₁).sub (hνlim (hν₂K K hK hr₀D) hν₂)
  have hu2 := tendsto_nhds_unique (hL.congr hid) hR
  linarith

end Tiling

/-- **Blueprint W3 Lemma 4.B, (4.B1)** (flux identity; requests Q12, Q18): let `u ∈ C¹(D)` solve `-Δu + uμ = ν₁ - ν₂`
weakly in the open set `D`, with `μ, ν₁, ν₂` finite on compact subsets of `D`, and let `P_v ⊆ D` be an essentially covered
cell of finite degree whose boundary is not charged by `μ, ν₁, ν₂`. Then
`∑_{w ∼ v} θ(w, v) = ∫_{P_v} u dμ - ν₁(P_v) + ν₂(P_v)`, with `θ(w, v) = ∫_{H_{v,w}} ∇u · (w - v)/‖w - v‖ dH^{d-1}`
(BRG's `surfaceFlux u v w`). -/
theorem sum_surfaceFlux_eq_measure (hd : 1 ≤ m) {T : OrthogonalTiling m} {v : T.V}
    (hv : EssentiallyCovered T v) (hfin : (T.neighbors v).Finite) {D : Set (Euc m)} (hD : IsOpen D)
    (hPD : (T.cell v).carrier ⊆ D) {μ ν₁ ν₂ : Measure (Euc m)}
    (hμK : ∀ K, IsCompact K → K ⊆ D → μ K ≠ ⊤) (hν₁K : ∀ K, IsCompact K → K ⊆ D → ν₁ K ≠ ⊤)
    (hν₂K : ∀ K, IsCompact K → K ⊆ D → ν₂ K ≠ ⊤)
    (hμ : μ (frontier (T.cell v).carrier) = 0) (hν₁ : ν₁ (frontier (T.cell v).carrier) = 0)
    (hν₂ : ν₂ (frontier (T.cell v).carrier) = 0) {u : Euc m → ℝ} (hu : ContDiffOn ℝ 1 u D)
    (hweak : IsWeakSolution D μ ν₁ ν₂ u) :
    ∑ w ∈ T.neighborFinset v hfin, T.surfaceFlux u v w =
      (∫ y in (T.cell v).carrier, u y ∂μ) - (ν₁ (T.cell v).carrier).toReal +
        (ν₂ (T.cell v).carrier).toReal := by
  cases m with
  | zero => omega
  | succ n =>
    exact sum_surfaceFlux_eq_measure_succ hv hfin hD hPD hμK hν₁K hν₂K hμ hν₁ hν₂ hu hweak


/-- **Blueprint W3 Lemma 4.B under Setup (S)**: for a tiling with `T.domain = D \ X` and zero perimeter at `∞`, `D` open
and bounded, and `μ, ν₁, ν₂` with the decay condition (1.14) on `D`, the flux identity holds on every cell of finite
degree inside `D`. In the notation of W3, (4.2): `div θ(v) = ∫_{P_v} u dμ - ν₁(P_v) + ν₂(P_v)` for
`θ(w, v) = T.surfaceFlux u v w`; see also `edgeDiv_surfaceFlux`. -/
theorem sum_surfaceFlux_eq_measure_of_decayCondition (hd : 2 ≤ m) {T : OrthogonalTiling m}
    (hz : ZeroPerimeterAtInfinity T) {D : Set (Euc m)} (hD : IsOpen D) (hDb : Bornology.IsBounded D)
    (hdom : T.domain = D \ singularSet T) {v : T.V} (hfin : (T.neighbors v).Finite)
    (hPD : (T.cell v).carrier ⊆ D) {μ ν₁ ν₂ : Measure (Euc m)} {δ δ₁ δ₂ C C₁ C₂ : ℝ}
    (hμ : DecayCondition D μ δ C) (hν₁ : DecayCondition D ν₁ δ₁ C₁) (hν₂ : DecayCondition D ν₂ δ₂ C₂)
    {u : Euc m → ℝ} (hu : ContDiffOn ℝ 1 u D) (hweak : IsWeakSolution D μ ν₁ ν₂ u) :
    ∑ w ∈ T.neighborFinset v hfin, T.surfaceFlux u v w =
      (∫ y in (T.cell v).carrier, u y ∂μ) - (ν₁ (T.cell v).carrier).toReal +
        (ν₂ (T.cell v).carrier).toReal := by
  have hd1 : 1 ≤ m := by omega
  have hK {κ : Measure (Euc m)} {a c : ℝ} (hκ : DecayCondition D κ a c) :
      ∀ K, IsCompact K → K ⊆ D → κ K ≠ ⊤ := fun K _ hKD =>
    (lt_of_le_of_lt (measure_mono hKD) (measure_lt_top_of_isBounded hκ hDb)).ne
  have hbd {κ : Measure (Euc m)} {a c : ℝ} (hκ : DecayCondition D κ a c) :
      κ (frontier (T.cell v).carrier) = 0 := by
    have h := measure_frontier_inter_eq_zero hκ hd1 (T.cell v)
    rwa [Set.inter_eq_left.mpr ((T.cell v).compact.isClosed.frontier_subset.trans hPD)] at h
  exact sum_surfaceFlux_eq_measure hd1 (essentiallyCovered_of_zeroPerimeter hd hz hD hdom hPD) hfin hD hPD
    (hK hμ) (hK hν₁) (hK hν₂) (hbd hμ) (hbd hν₁) (hbd hν₂) hu hweak

/-- With `θ(w, v) = T.surfaceFlux u v w` as in W3 (4.2), `div θ(v) = ∑_{w ∼ v} θ(w, v)`. -/
theorem edgeDiv_surfaceFlux {T : OrthogonalTiling m} (u : Euc m → ℝ) {v : T.V}
    (hfin : (T.neighbors v).Finite) :
    edgeDiv T (fun w v => T.surfaceFlux u v w) v =
      ∑ w ∈ T.neighborFinset v hfin, T.surfaceFlux u v w :=
  edgeDiv_eq_sum _ hfin

end ParameterizedWalk.CellGeometry
