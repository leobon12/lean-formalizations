import ParameterizedWalk.Domain.P2Polytope
import ParameterizedWalk.Tiling.FluxIdentity
import ParameterizedWalk.Analysis.GreenIdentity

/-!
# The flux identity on convex polytopes (Paper Lemma 9.8, packet PW2-P2)

For `u ∈ C¹(O)` with `-Δu = σ₁ - σ₂` in `𝒟'(O)` (`σ_i` finite on compacts of `O`, not charging `∂P`) and a closed
convex polytope `P ⊆ O`:

`σ₁(P) - σ₂(P) = -∫_{∂P} ∇u · n dH^{d-1}` (`measure_sub_eq_neg_integral_frontier`).

Proof (the method of `CellGeometry.sum_surfaceFlux_eq_measure` for tiles, blueprint W3 Lemma 4.B): test the weak form with
the mollified indicator `g_b = 1_P * ρ_b`; its gradient is `-∑_u u ∫_{F_u} ρ_b(y - x) dH(x)` by the polytope Gauss–Green
formula (`fderiv_cellBump_eq_sum_facetPlanes`); as `b → 0`, `∫ ∇u·∇g_b → -∑_u ∫_{F_u} ∇u·u` and `∫ g_b dσ_i → σ_i(P)`.
-/

open MeasureTheory Filter Set InnerProductSpace Laplacian
open scoped ENNReal NNReal Topology ContDiff RealInnerProductSpace Convolution

namespace ParameterizedWalk

open BouRabeeGwynne CellGeometry

variable {n : ℕ}

/-! ### Mollified surface measures -/

section Mollifier

/-- `y ↦ ∫_S ρ_b(y - x) dH^{d-1}(x)`. -/
noncomputable def surfaceMollifier (S : Set (Euc (n + 1))) (b : ContDiffBump (0 : Euc (n + 1)))
    (y : Euc (n + 1)) : ℝ :=
  ∫ x in S, b.normed volume (y - x) ∂μHE[n]

lemma normed_eq_zero_of_le' (b : ContDiffBump (0 : Euc (n + 1))) {x y : Euc (n + 1)} (h : b.rOut ≤ dist y x) :
    b.normed volume (y - x) = 0 := by
  by_contra hne
  have hmem : y - x ∈ Function.support (b.normed volume) := hne
  rw [b.support_normed_eq, Metric.mem_ball, dist_zero_right, ← dist_eq_norm] at hmem
  exact absurd hmem (not_lt.mpr h)

lemma integrable_prod_surfaceMollifier {S : Set (Euc (n + 1))} (hSfin : μHE[n] S ≠ ⊤) {K : Set (Euc (n + 1))}
    (hK : IsCompact K) {F : Euc (n + 1) → ℝ} (hF : ContinuousOn F K) (b : ContDiffBump (0 : Euc (n + 1))) :
    Integrable (fun q : Euc (n + 1) × Euc (n + 1) => F q.1 * b.normed volume (q.1 - q.2))
      ((volume.restrict K).prod ((μHE[n]).restrict S)) := by
  have : IsFiniteMeasure (volume.restrict K) := ⟨by simpa using hK.measure_lt_top⟩
  have : IsFiniteMeasure ((μHE[n] : Measure (Euc (n + 1))).restrict S) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hSfin.lt_top⟩
  obtain ⟨C₁, hC₁⟩ := hK.exists_bound_of_continuousOn hF
  have hρc : Continuous (b.normed volume) := b.contDiff_normed.continuous (n := 1)
  obtain ⟨C₂, hC₂⟩ := hρc.bounded_above_of_compact_support b.hasCompactSupport_normed
  have hm : AEStronglyMeasurable (fun q : Euc (n + 1) × Euc (n + 1) => F q.1 * b.normed volume (q.1 - q.2))
      ((volume.restrict K).prod ((μHE[n]).restrict S)) := by
    refine AEStronglyMeasurable.mul ?_ (by fun_prop : Continuous fun q : Euc (n + 1) × Euc (n + 1) =>
      b.normed volume (q.1 - q.2)).aestronglyMeasurable
    exact (hF.aestronglyMeasurable hK.measurableSet).comp_fst
  refine Integrable.of_bound hm (C₁ * C₂) ?_
  have hae : ∀ᵐ q : Euc (n + 1) × Euc (n + 1) ∂((volume.restrict K).prod ((μHE[n]).restrict S)), q.1 ∈ K :=
    Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem hK.measurableSet)
  filter_upwards [hae] with q hq
  rw [norm_mul]
  exact mul_le_mul (hC₁ _ hq) (hC₂ _) (norm_nonneg _) ((norm_nonneg _).trans (hC₁ _ hq))

/-- A mollified average is close to the value of a continuous function. -/
lemma abs_integral_mollifier_sub_le' {K : Set (Euc (n + 1))} (hK : IsCompact K)
    {F : Euc (n + 1) → ℝ} (hF : ContinuousOn F K) {ε : ℝ} (b : ContDiffBump (0 : Euc (n + 1)))
    {x : Euc (n + 1)} (hball : Metric.ball x b.rOut ⊆ K)
    (hε : ∀ y ∈ K, dist y x < b.rOut → |F y - F x| ≤ ε) :
    |(∫ y in K, F y * b.normed volume (y - x)) - F x| ≤ ε := by
  have hρc : Continuous (b.normed volume) := b.contDiff_normed.continuous (n := 1)
  have hint₁ : Integrable (fun y => b.normed volume (y - x)) volume :=
    b.integrable_normed.comp_sub_right x
  have hone : ∫ y in K, b.normed volume (y - x) = 1 := by
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero]
    · rw [integral_sub_right_eq_self (b.normed volume) x, b.integral_normed]
    · intro y hy
      refine normed_eq_zero_of_le' b ?_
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
  have hle := norm_integral_le_of_norm_le (μ := volume.restrict K)
    (f := fun y => (F y - F x) * b.normed volume (y - x))
    (g := fun y => ε * b.normed volume (y - x)) (hint₁.integrableOn.const_mul _) ?_
  · rw [integral_const_mul, hone, mul_one, Real.norm_eq_abs] at hle
    exact hle
  · filter_upwards [ae_restrict_mem hK.measurableSet] with y hy
    rw [norm_mul, Real.norm_of_nonneg (b.nonneg_normed _), Real.norm_eq_abs]
    by_cases hd : dist y x < b.rOut
    · exact mul_le_mul_of_nonneg_right (hε y hy hd) (b.nonneg_normed _)
    · rw [normed_eq_zero_of_le' b (not_lt.mp hd)]
      simp

/-- Limit of `∫_K F(y) ∫_S ρ_b(y - x) dH(x) dy` as the mollifier concentrates: `∫_S F dH`. -/
theorem tendsto_integral_mul_surfaceMollifier {S : Set (Euc (n + 1))} (hS : IsCompact S)
    (hSfin : μHE[n] S ≠ ⊤) {K : Set (Euc (n + 1))} (hK : IsCompact K) {F : Euc (n + 1) → ℝ}
    (hF : ContinuousOn F K) (b : ℕ → ContDiffBump (0 : Euc (n + 1)))
    (hball : ∀ k, ∀ x ∈ S, Metric.ball x (b k).rOut ⊆ K) (hSK : S ⊆ K)
    (hb : Tendsto (fun k => (b k).rOut) atTop (𝓝 0)) :
    Tendsto (fun k => ∫ y in K, F y * surfaceMollifier S (b k) y) atTop (𝓝 (∫ x in S, F x ∂μHE[n])) := by
  have : IsFiniteMeasure ((μHE[n] : Measure (Euc (n + 1))).restrict S) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hSfin.lt_top⟩
  have hswap (k : ℕ) : ∫ y in K, F y * surfaceMollifier S (b k) y =
      ∫ x in S, ∫ y in K, F y * (b k).normed volume (y - x) ∂volume ∂μHE[n] := by
    simp only [surfaceMollifier, ← integral_const_mul]
    exact integral_integral_swap (f := fun y x => F y * (b k).normed volume (y - x))
      (integrable_prod_surfaceMollifier hSfin hK hF (b k))
  have hFS : IntegrableOn F S (μHE[n]) :=
    (hF.mono hSK).integrableOn_of_subset_isCompact hS hS.measurableSet Set.Subset.rfl hSfin
  have hunif := hK.uniformContinuousOn_of_continuous hF
  rw [Metric.tendsto_atTop]
  intro ε hε
  set V : ℝ := (μHE[n] S).toReal with hV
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
    ((integrable_prod_surfaceMollifier hSfin hK hF (b k)).integral_prod_right) hFS, ← Real.norm_eq_abs]
  refine (norm_setIntegral_le_of_norm_le_const (C := ε / (2 * (V + 1))) hSfin.lt_top fun x hx => ?_).trans_lt ?_
  · rw [Real.norm_eq_abs]
    refine abs_integral_mollifier_sub_le' hK hF (b k) (hball k x hx) fun y hy hd => ?_
    exact (Real.dist_eq _ _ ▸ (hδF y hy x (hSK hx) (hd.trans hk')).le)
  · change ε / (2 * (V + 1)) * (μHE[n] S).toReal < ε
    rw [← hV, div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
    nlinarith

end Mollifier

/-! ### The gradient of the mollified indicator and the flux identity -/

section Flux

lemma fderiv_normed_sub' (b : ContDiffBump (0 : Euc (n + 1))) (y x e : Euc (n + 1)) :
    fderiv ℝ (fun x => b.normed volume (y - x)) x e = -fderiv ℝ (b.normed volume) (y - x) e := by
  have hρ : ContDiff ℝ 1 (b.normed volume) := b.contDiff_normed
  have h1 : HasFDerivAt (b.normed volume) (fderiv ℝ (b.normed volume) (y - x)) (y - x) :=
    (hρ.differentiable one_ne_zero (y - x)).hasFDerivAt
  have h2 : HasFDerivAt (fun x : Euc (n + 1) => y - x) (-ContinuousLinearMap.id ℝ (Euc (n + 1))) x :=
    (hasFDerivAt_id x).const_sub y
  have h3 := h1.comp x h2
  rw [show (fun x => b.normed volume (y - x)) = b.normed volume ∘ fun x => y - x from rfl, h3.fderiv]
  simp

/-- **The gradient of the mollified indicator of a polytope** (polytope Gauss–Green for `x ↦ ρ_b(y - x)`):
`∂_i (1_P * ρ_b)(y) = -∑_u (u.1)_i ∫_{F_u} ρ_b(y - x) dH^{d-1}(x)`. -/
theorem fderiv_cellBump_eq_sum_facetPlanes (P : ConvexPolytope (n + 1)) (b : ContDiffBump (0 : Euc (n + 1)))
    (i : Fin (n + 1)) (y : Euc (n + 1)) :
    fderiv ℝ (cellBump P.carrier b) y (coordinateAxis i) =
      -∑ u ∈ polytopeFacetPlanes P, u.1 i * surfaceMollifier (P.supportFace u) b y := by
  have hρ : ContDiff ℝ 1 (b.normed volume) := b.contDiff_normed
  have hf : ContDiff ℝ 1 (fun x => b.normed volume (y - x)) := hρ.comp (contDiff_const.sub contDiff_id)
  have h := integral_fderiv_eq_sum_facetPlanes P i isOpen_univ (subset_univ _) hf.contDiffOn
  simp only [fderiv_normed_sub', integral_neg] at h
  rw [fderiv_cellBump b P.compact]
  simp only [surfaceMollifier]
  linarith

lemma inner_gradient_eq_sum_coordinates (u : Euc (n + 1) → ℝ) (x w : Euc (n + 1)) :
    ⟪gradient u x, w⟫ = ∑ i, w i * fderiv ℝ u x (coordinateAxis i) := by
  rw [gradient, InnerProductSpace.toDual_symm_apply, continuousLinearMap_apply_eq_sum_coordinates]
  rfl

/-- **The flux identity on a convex polytope** (Lemma 9.8, facet form): for `u ∈ C¹(O)` with `-Δu = σ₁ - σ₂` in
`𝒟'(O)`, `σ_i` finite on compacts of `O` and not charging `∂P`, and `P ⊆ O`,
`σ₁(P) - σ₂(P) = -∑_u ∫_{F_u} ∇u · u.1 dH^{d-1}`. -/
theorem measure_sub_eq_neg_sum_facetPlanes (P : ConvexPolytope (n + 1)) {O : Set (Euc (n + 1))} (hO : IsOpen O)
    (hPO : P.carrier ⊆ O) {σ₁ σ₂ : Measure (Euc (n + 1))}
    (hσ₁K : ∀ K, IsCompact K → K ⊆ O → σ₁ K ≠ ⊤) (hσ₂K : ∀ K, IsCompact K → K ⊆ O → σ₂ K ≠ ⊤)
    (hσ₁ : σ₁ (frontier P.carrier) = 0) (hσ₂ : σ₂ (frontier P.carrier) = 0) {u : Euc (n + 1) → ℝ}
    (hu : ContDiffOn ℝ 1 u O)
    (hweak : ∀ φ : Euc (n + 1) → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ O →
      ∫ x, u x * -Δ φ x = (∫ x, φ x ∂σ₁) - ∫ x, φ x ∂σ₂) :
    (σ₁ P.carrier).toReal - (σ₂ P.carrier).toReal =
      -∑ v ∈ polytopeFacetPlanes P, ∫ x in P.supportFace v, ⟪gradient u x, v.1⟫ ∂μHE[n] := by
  classical
  have hd1 : 1 ≤ n + 1 := by omega
  have hP : IsCompact P.carrier := P.compact
  obtain ⟨r₀, hr₀, hr₀O⟩ := hP.exists_cthickening_subset_open hO hPO
  set K := Metric.cthickening r₀ P.carrier with hKdef
  have hK : IsCompact K := hP.cthickening
  have hPK : P.carrier ⊆ K := Metric.self_subset_cthickening P.carrier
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
  have hsupp (k : ℕ) : Metric.cthickening (b k).rOut P.carrier ⊆ K := Metric.cthickening_mono (hrle k) P.carrier
  have hballK (k : ℕ) (x : Euc (n + 1)) (hx : x ∈ P.carrier) : Metric.ball x (b k).rOut ⊆ K :=
    fun y hy => hsupp k (Metric.mem_cthickening_of_dist_le y x _ _ hx (Metric.mem_ball.mp hy).le)
  let F (i : Fin (n + 1)) : Euc (n + 1) → ℝ := fun y => fderiv ℝ u y (coordinateAxis i)
  have hFO (i : Fin (n + 1)) : ContinuousOn (F i) O :=
    (hu.continuousOn_fderiv_of_isOpen hO le_rfl).clm_apply continuousOn_const
  have hFK (i : Fin (n + 1)) : ContinuousOn (F i) K := (hFO i).mono hr₀O
  set N := polytopeFacetPlanes P with hN
  have hfaceP {v : Euc (n + 1) × ℝ} : P.supportFace v ⊆ P.carrier := fun x hx => hx.1
  have hfin {v : Euc (n + 1) × ℝ} (hv : v ∈ N) : μHE[n] (P.supportFace v) ≠ ⊤ := by
    have := measure_supportFace_lt_top P hd1 hv
    simpa using this.ne
  -- the gradient term
  have hgrad (k : ℕ) : ∫ y, ⟪gradient u y, gradient (cellBump P.carrier (b k)) y⟫ =
      -∑ i, ∑ v ∈ N, v.1 i * ∫ y in K, F i y * surfaceMollifier (P.supportFace v) (b k) y := by
    have hzero : ∀ y ∉ K, ⟪gradient u y, gradient (cellBump P.carrier (b k)) y⟫ = 0 := by
      intro y hy
      have hy' : y ∉ tsupport (cellBump P.carrier (b k)) :=
        fun h => hy (hsupp k (tsupport_cellBump_subset (b k) h))
      rw [gradient_eq_zero_of_notMem_tsupport hy', inner_zero_right]
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hzero]
    have hint (i : Fin (n + 1)) (v : Euc (n + 1) × ℝ) (hv : v ∈ N) :
        IntegrableOn (fun y => F i y * surfaceMollifier (P.supportFace v) (b k) y) K := by
      have hfm : IsFiniteMeasure ((μHE[n] : Measure (Euc (n + 1))).restrict (P.supportFace v)) :=
        ⟨by rw [Measure.restrict_apply_univ]; exact (hfin hv).lt_top⟩
      have := (integrable_prod_surfaceMollifier (hfin hv) hK (hFK i) (b k)).integral_prod_left
      simpa only [integral_const_mul, surfaceMollifier, IntegrableOn] using this
    have hpoint : ∀ y, ⟪gradient u y, gradient (cellBump P.carrier (b k)) y⟫ =
        -∑ i, ∑ v ∈ N, v.1 i * (F i y * surfaceMollifier (P.supportFace v) (b k) y) := by
      intro y
      rw [CellGeometry.inner_gradient_eq_sum, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [fderiv_cellBump_eq_sum_facetPlanes P (b k) i y, mul_neg, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun v _ => ?_
      simp only [F]
      ring
    simp only [hpoint]
    rw [integral_neg, integral_finsetSum _ fun i _ => integrable_finsetSum _ fun v hv =>
      (hint i v hv).const_mul _]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [integral_finsetSum _ fun v hv => (hint i v hv).const_mul _]
    exact Finset.sum_congr rfl fun v _ => integral_const_mul _ _
  have hgradlim : Tendsto (fun k => ∫ y, ⟪gradient u y, gradient (cellBump P.carrier (b k)) y⟫) atTop
      (𝓝 (-∑ v ∈ N, ∫ x in P.supportFace v, ⟪gradient u x, v.1⟫ ∂μHE[n])) := by
    simp only [hgrad]
    have hflux : ∑ v ∈ N, ∫ x in P.supportFace v, ⟪gradient u x, v.1⟫ ∂μHE[n] =
        ∑ i, ∑ v ∈ N, v.1 i * ∫ x in P.supportFace v, F i x ∂μHE[n] := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun v hv => ?_
      have hi (i : Fin (n + 1)) : IntegrableOn (F i) (P.supportFace v) (μHE[n]) :=
        ((hFO i).mono (hfaceP.trans hPO)).integrableOn_of_subset_isCompact (P.isCompact_supportFace v)
          (P.isCompact_supportFace v).measurableSet Set.Subset.rfl (hfin hv)
      simp only [inner_gradient_eq_sum_coordinates]
      rw [integral_finsetSum _ fun i _ => (hi i).const_mul _]
      exact Finset.sum_congr rfl fun i _ => integral_const_mul _ _
    rw [hflux]
    refine (tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun v hv => ?_).neg
    refine (tendsto_integral_mul_surfaceMollifier (P.isCompact_supportFace v) (hfin hv) hK (hFK i) b ?_ ?_
      hb).const_mul _
    · exact fun k x hx => hballK k x (hfaceP hx)
    · exact fun x hx => hPK (hfaceP hx)
  -- the measure terms
  have hνlim {ν : Measure (Euc (n + 1))} (hνK : ν K ≠ ⊤) (hνb : ν (frontier P.carrier) = 0) :
      Tendsto (fun k => ∫ y, cellBump P.carrier (b k) y ∂ν) atTop (𝓝 (ν P.carrier).toReal) := by
    have h := tendsto_integral_mul_cellBump (f := fun _ => (1 : ℝ)) hP hK hPK ν hνK hνb
      continuousOn_const b hsupp hb
    simpa [Measure.real] using h
  have hid (k : ℕ) : ∫ y, ⟪gradient u y, gradient (cellBump P.carrier (b k)) y⟫ =
      (∫ y, cellBump P.carrier (b k) y ∂σ₁) - ∫ y, cellBump P.carrier (b k) y ∂σ₂ := by
    have hg := contDiff_cellBump (b k) hP
    have hgc := hasCompactSupport_cellBump (b k) hP
    have hgO : tsupport (cellBump P.carrier (b k)) ⊆ O := (tsupport_cellBump_subset (b k)).trans ((hsupp k).trans hr₀O)
    have h1 := hweak _ hg hgc hgO
    have h2 := integral_mul_laplacian_eq_neg_integral_inner hO hu (hg.of_le (by simp)) hgc hgO
    simp only [mul_neg, integral_neg] at h1
    linarith
  have hlim := tendsto_nhds_unique (hgradlim.congr hid)
    ((hνlim (hσ₁K K hK hr₀O) hσ₁).sub (hνlim (hσ₂K K hK hr₀O) hσ₂))
  linarith

/-- **The flux identity on convex polytopes**: for `u ∈ C¹(O)` with `-Δu = σ₁ - σ₂` in `𝒟'(O)` and a convex polytope
`P ⊆ O` whose boundary `σ₁`, `σ₂` do not charge, `σ₁(P) - σ₂(P) = -∫_{∂P} ∇u · n dH^{d-1}` with `n` the outward unit
normal (`polytopeOutwardNormal`). -/
theorem measure_sub_eq_neg_integral_frontier (P : ConvexPolytope (n + 1)) {O : Set (Euc (n + 1))} (hO : IsOpen O)
    (hPO : P.carrier ⊆ O) {σ₁ σ₂ : Measure (Euc (n + 1))}
    (hσ₁K : ∀ K, IsCompact K → K ⊆ O → σ₁ K ≠ ⊤) (hσ₂K : ∀ K, IsCompact K → K ⊆ O → σ₂ K ≠ ⊤)
    (hσ₁ : σ₁ (frontier P.carrier) = 0) (hσ₂ : σ₂ (frontier P.carrier) = 0) {u : Euc (n + 1) → ℝ}
    (hu : ContDiffOn ℝ 1 u O)
    (hweak : ∀ φ : Euc (n + 1) → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ O →
      ∫ x, u x * -Δ φ x = (∫ x, φ x ∂σ₁) - ∫ x, φ x ∂σ₂) :
    (σ₁ P.carrier).toReal - (σ₂ P.carrier).toReal =
      -∫ x in frontier P.carrier, ⟪gradient u x, polytopeOutwardNormal P x⟫ ∂μHE[n] := by
  have hgc : ContinuousOn (gradient u) P.carrier :=
    ((toDual ℝ (Euc (n + 1))).symm.continuous.comp_continuousOn
      (hu.continuousOn_fderiv_of_isOpen hO le_rfl)).mono hPO
  have h := integral_frontier_eq_sum_supportFace P (by omega : 1 ≤ n + 1) hgc
  simp only [Nat.add_sub_cancel] at h
  rw [h]
  exact measure_sub_eq_neg_sum_facetPlanes P hO hPO hσ₁K hσ₂K hσ₁ hσ₂ hu hweak

end Flux

end ParameterizedWalk
