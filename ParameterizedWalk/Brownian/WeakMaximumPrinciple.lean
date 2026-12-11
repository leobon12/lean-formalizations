import ParameterizedWalk.LInfty.Mollifier
import ParameterizedWalk.Analysis.MaximumPrinciple
import ParameterizedWalk.Analysis.LaplacianProduct
import ParameterizedWalk.Analysis.RadialIntegral

/-!
# The weak maximum principle for `-Δu + uμ = 0` (Paper Cor 9.11)

Blueprint W5, Corollary 9.11 (elementary proof, no regularity of `∂U`). For a bounded open set `U`, a measure
`μ ≥ 0` and `u ∈ C(Ū)` with `-Δu + uμ = 0` in `𝒟'(U)`, i.e. `∫ u Δφ dx = ∫ u φ dμ` for `φ ∈ C_c^∞(U)`:

`sup_U |u| = sup_{∂U} |u|`.

The proof follows the blueprint: where `u` is positive, `u` is weakly subharmonic; a weakly subharmonic continuous
function satisfies the weak maximum principle, by mollification and the classical principle for `C²` functions
(`le_of_laplacian_nonneg`). No finiteness of `μ` is needed: only the sign of `∫ u φ dμ` enters.

* `laplacian_comp_sub_const`, `laplacian_comp_neg`, `laplacian_comp_const_sub`: `Δ` commutes with translations and
  with the reflection `y ↦ -y`;
* `laplacian_moll_left`: `Δ(ρ ⋆ g)(x) = ∫ Δρ(t) g(x - t) dt` for `ρ ∈ C_c^∞` and continuous `g`;
* `le_of_forall_integral_mul_laplacian_nonneg`: the weak maximum principle for continuous weakly subharmonic functions;
* `le_of_integral_mul_laplacian_eq` (**Paper Cor 9.11**, one-sided), `abs_le_of_integral_mul_laplacian_eq` ((9.28));
* `le_of_integral_mul_laplacian_eq_of_le`, `eqOn_of_integral_mul_laplacian_eq`: comparison and uniqueness for
  `-Δu + uμ = ν` with the same right-hand side (Paper Lemma 9.10, Step 1).
-/

open MeasureTheory Set Filter Topology Metric InnerProductSpace
open scoped Convolution Laplacian ContDiff

namespace ParameterizedWalk

open BouRabeeGwynne

variable {d : ℕ}

/-! ### The Laplacian under translations and reflections -/

/-- `Δ` commutes with translations. -/
theorem laplacian_comp_sub_const {f : Euc d → ℝ} (hf : ContDiff ℝ 2 f) (a x : Euc d) :
    Δ (fun y => f (y - a)) x = Δ f (x - a) := by
  have hf' : ContDiff ℝ 2 (fun y => f (y - a)) := hf.comp (contDiff_id.sub contDiff_const)
  rw [laplacian_eq_sum_coordinate_second isOpen_univ hf'.contDiffOn (mem_univ x),
    laplacian_eq_sum_coordinate_second isOpen_univ hf.contDiffOn (mem_univ (x - a))]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h1 : (fun y => fderiv ℝ (fun y => f (y - a)) y (EuclideanSpace.basisFun (Fin d) ℝ i)) =
      fun y => (fun z => fderiv ℝ f z (EuclideanSpace.basisFun (Fin d) ℝ i)) (y - a) := by
    funext y
    rw [fderiv_comp_sub]
  rw [h1]
  exact congrArg (fun L => L (EuclideanSpace.basisFun (Fin d) ℝ i))
    (fderiv_comp_sub (𝕜 := ℝ) (f := fun z => fderiv ℝ f z (EuclideanSpace.basisFun (Fin d) ℝ i)) (x := x) a)

/-- The derivative of `y ↦ f(-y)`. -/
lemma fderiv_comp_neg_apply {f : Euc d → ℝ} (hf : Differentiable ℝ f) (x v : Euc d) :
    fderiv ℝ (fun y => f (-y)) x v = -fderiv ℝ f (-x) v := by
  have h2 : HasFDerivAt (fun y : Euc d => -y) (-ContinuousLinearMap.id ℝ (Euc d)) x := (hasFDerivAt_id x).neg
  have h : HasFDerivAt (fun y => f (-y)) ((fderiv ℝ f (-x)).comp (-ContinuousLinearMap.id ℝ (Euc d))) x :=
    (hf (-x)).hasFDerivAt.comp x h2
  rw [h.fderiv]
  simp

/-- `Δ` commutes with the reflection `y ↦ -y`. -/
theorem laplacian_comp_neg {f : Euc d → ℝ} (hf : ContDiff ℝ 2 f) (x : Euc d) :
    Δ (fun y => f (-y)) x = Δ f (-x) := by
  have hf' : ContDiff ℝ 2 (fun y => f (-y)) := hf.comp contDiff_neg
  rw [laplacian_eq_sum_coordinate_second isOpen_univ hf'.contDiffOn (mem_univ x),
    laplacian_eq_sum_coordinate_second isOpen_univ hf.contDiffOn (mem_univ (-x))]
  refine Finset.sum_congr rfl fun i _ => ?_
  set e := EuclideanSpace.basisFun (Fin d) ℝ i
  have hd1 : Differentiable ℝ f := hf.differentiable (by norm_num)
  have hg : Differentiable ℝ (fun z => fderiv ℝ f z e) :=
    ((hf.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const).differentiable (by norm_num)
  have h1 : (fun y => fderiv ℝ (fun y => f (-y)) y e) = fun y => -(fun z => fderiv ℝ f z e) (-y) := by
    funext y
    exact fderiv_comp_neg_apply hd1 y e
  rw [h1, fderiv_fun_neg, neg_apply, fderiv_comp_neg_apply hg x e, neg_neg]

/-- `Δ_y f(a - y) = (Δf)(a - y)`. -/
theorem laplacian_comp_const_sub {f : Euc d → ℝ} (hf : ContDiff ℝ 2 f) (a x : Euc d) :
    Δ (fun y => f (a - y)) x = Δ f (a - x) := by
  have h : (fun y => f (a - y)) = fun y => (fun z => f (-z)) (y - a) := by
    funext y
    simp
  have hneg : ContDiff ℝ 2 (fun z => f (-z)) := hf.comp contDiff_neg
  rw [h, laplacian_comp_sub_const hneg a x, laplacian_comp_neg hf]
  simp

/-! ### The Laplacian of a mollified continuous function -/

/-- `Δ(ρ ⋆ g)(x) = ∫ Δρ(t) g(x - t) dt`, for `ρ ∈ C_c^∞` and continuous `g`. -/
theorem laplacian_moll_left {ρ g : Euc d → ℝ} (hρc : HasCompactSupport ρ) (hρ : ContDiff ℝ ∞ ρ)
    (hg : Continuous g) (x : Euc d) :
    Δ (moll ρ g) x = ∫ t, Δ ρ t * g (x - t) := by
  have hρ1 : ContDiff ℝ 1 ρ := hρ.of_le (by simp)
  have hρ2 : ContDiff ℝ 2 ρ := hρ.of_le (by simp)
  have hsmooth : ContDiff ℝ 2 (moll ρ g) := (contDiff_moll hρc hρ hg).of_le (by simp)
  set e := EuclideanSpace.basisFun (Fin d) ℝ with he
  have hρi : ∀ i, ContDiff ℝ 1 (fun t => fderiv ℝ ρ t (e i)) := fun i =>
    (hρ2.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const
  have hρic : ∀ i, HasCompactSupport (fun t => fderiv ℝ ρ t (e i)) := fun i =>
    (hρc.fderiv ℝ).comp_left (g := fun L : Euc d →L[ℝ] ℝ => L (e i)) (by simp)
  have h1 : ∀ i, (fun y => fderiv ℝ (moll ρ g) y (e i)) = moll (fun t => fderiv ℝ ρ t (e i)) g := by
    intro i
    funext y
    rw [fderiv_moll_left_apply hρc hρ1 hg y (e i)]
    rfl
  have hint : ∀ i, Integrable fun t => fderiv ℝ (fun t => fderiv ℝ ρ t (e i)) t (e i) * g (x - t) := by
    intro i
    have hc : Continuous fun t => fderiv ℝ (fun t => fderiv ℝ ρ t (e i)) t (e i) * g (x - t) :=
      (((hρi i).continuous_fderiv one_ne_zero).clm_apply continuous_const).mul
        (hg.comp (continuous_const.sub continuous_id))
    refine hc.integrable_of_hasCompactSupport ?_
    exact (((hρic i).fderiv ℝ).comp_left (g := fun L : Euc d →L[ℝ] ℝ => L (e i)) (by simp)).mul_right
  rw [laplacian_eq_sum_coordinate_second isOpen_univ hsmooth.contDiffOn (mem_univ x), ← he]
  simp_rw [h1]
  rw [Finset.sum_congr rfl fun i _ => fderiv_moll_left_apply (hρic i) (hρi i) hg x (e i),
    ← integral_finsetSum _ fun i _ => hint i]
  refine integral_congr_ae (Eventually.of_forall fun t => ?_)
  change ∑ i, fderiv ℝ (fun t => fderiv ℝ ρ t (e i)) t (e i) * g (x - t) = Δ ρ t * g (x - t)
  rw [← Finset.sum_mul, laplacian_eq_sum_coordinate_second isOpen_univ hρ2.contDiffOn (mem_univ t), ← he]

/-! ### The weak maximum principle for weakly subharmonic functions -/

/-- **The weak maximum principle for continuous weakly subharmonic functions.** Let `V` be a bounded open set with
`V̄ ⊆ O`, `O` open, and let `w` be continuous on `O` with `∫ w Δφ ≥ 0` for every `0 ≤ φ ∈ C_c^∞(O)`. If `w ≤ M` on
`∂V`, then `w ≤ M` on `V̄`. (Mollify `w`; the mollified functions are `C^∞` and subharmonic near `V̄`, and converge
uniformly.) -/
theorem le_of_forall_integral_mul_laplacian_nonneg (hd : 1 ≤ d) {V O : Set (Euc d)} (hV : IsOpen V)
    (hVb : Bornology.IsBounded V) (hO : IsOpen O) (hVO : closure V ⊆ O) {w : Euc d → ℝ} (hw : ContinuousOn w O)
    (hsub : ∀ φ : Euc d → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ O → (∀ x, 0 ≤ φ x) →
      0 ≤ ∫ x, w x * Δ φ x)
    {M : ℝ} (hM : ∀ x ∈ frontier V, w x ≤ M) : ∀ x ∈ closure V, w x ≤ M := by
  have hK : IsCompact (closure V) := hVb.isCompact_closure
  obtain ⟨χ, V', hχ, hχc, hχO, hV'o, hKV', hχ1⟩ := exists_cutoff_eq_one hK hO hVO
  obtain ⟨δ, hδ, hδK⟩ := hK.exists_thickening_subset_open hV'o hKV'
  have hV'O : V' ⊆ O := fun y hy =>
    hχO (subset_tsupport χ (by rw [Function.mem_support, hχ1 hy]; norm_num))
  set w' : Euc d → ℝ := fun y => w y * χ y with hw'
  have hw'c : Continuous w' := continuous_mul_of_continuousOn hO hw hχ.continuous hχO
  have hw'cs : HasCompactSupport w' := hχc.mul_left
  have hw'eq : ∀ y ∈ V', w' y = w y := fun y hy => by simp [hw', hχ1 hy]
  have hunif := hw'cs.uniformContinuous_of_continuous hw'c
  intro x hx
  refine le_of_forall_pos_le_add fun η' hη' => ?_
  set η := η' / 2 with hη
  have hηpos : 0 < η := by positivity
  obtain ⟨r, hr, hrw⟩ := Metric.uniformContinuous_iff.1 hunif η hηpos
  set ε := min (r / 2) (δ / 2) with hε
  have hεpos : 0 < ε := lt_min (by positivity) (by positivity)
  have hεδ : ε < δ := (min_le_right _ _).trans_lt (by linarith)
  have hεr : ε < r := (min_le_left _ _).trans_lt (by linarith)
  let φ : ContDiffBump (0 : Euc d) := ⟨ε / 2, ε, by positivity, by linarith⟩
  set ρ : Euc d → ℝ := φ.normed volume with hρ
  have hρs : ContDiff ℝ ∞ ρ := φ.contDiff_normed (n := ⊤)
  have hρc : HasCompactSupport ρ := φ.hasCompactSupport_normed
  set wε : Euc d → ℝ := moll ρ w' with hwε
  have hwεs : ContDiff ℝ ∞ wε := contDiff_moll hρc hρs hw'c
  -- uniform approximation
  have happrox : ∀ y, |wε y - w' y| ≤ η := by
    intro y
    have h := φ.dist_normed_convolution_le (μ := volume) (x₀ := y) hw'c.aestronglyMeasurable
      (fun z hz => (hrw (lt_of_lt_of_le (mem_ball.1 hz) hεr.le)).le)
    rwa [Real.dist_eq] at h
  -- the mollified function is subharmonic on `V`
  have hΔ : ∀ y ∈ V, 0 ≤ Δ wε y := by
    intro y hy
    have hyK : y ∈ closure V := subset_closure hy
    have hball : closedBall y ε ⊆ V' := fun z hz =>
      hδK (ball_subset_thickening hyK δ (closedBall_subset_ball hεδ hz))
    set ψ : Euc d → ℝ := fun z => ρ (y - z) with hψ
    have hψs : ContDiff ℝ ∞ ψ := hρs.comp (contDiff_const.sub contDiff_id)
    have hψsupp : ∀ z, z ∉ closedBall y ε → ψ z = 0 := by
      intro z hz
      have hz' : y - z ∉ Function.support ρ := by
        rw [hρ, φ.support_normed_eq, mem_ball, dist_zero_right, norm_sub_rev, ← dist_eq_norm]
        intro h
        exact hz (mem_closedBall.2 h.le)
      simpa [ψ] using Function.notMem_support.1 hz'
    have hψt : tsupport ψ ⊆ closedBall y ε :=
      closure_minimal (fun z hz => by_contra fun h => hz (hψsupp z h)) isClosed_closedBall
    have hψc : HasCompactSupport ψ := HasCompactSupport.intro (isCompact_closedBall y ε) hψsupp
    have hψ0 : ∀ z, 0 ≤ ψ z := fun z => φ.nonneg_normed _
    have hsub' := hsub ψ hψs hψc (hψt.trans (hball.trans hV'O)) hψ0
    have hchange : ∫ t, Δ ρ t * w' (y - t) = ∫ z, Δ ρ (y - z) * w' z := by
      have := integral_sub_left_eq_self (fun z => Δ ρ (y - z) * w' z) volume y
      simp only [sub_sub_cancel] at this
      exact this
    have hlap : Δ wε y = ∫ z, w z * Δ ψ z := by
      rw [hwε, laplacian_moll_left hρc hρs hw'c y, hchange]
      refine integral_congr_ae (Eventually.of_forall fun z => ?_)
      change Δ ρ (y - z) * w' z = w z * Δ (fun z => ρ (y - z)) z
      rw [laplacian_comp_const_sub (hρs.of_le (by simp)) y z]
      by_cases hz : z ∈ V'
      · rw [hw'eq _ hz, mul_comm]
      · have hnot : y - z ∉ tsupport ρ := by
          rw [hρ, φ.tsupport_normed_eq]
          intro hzb
          refine hz (hball ?_)
          rw [mem_closedBall, dist_eq_norm, ← norm_neg, neg_sub]
          simpa using hzb
        rw [laplacian_eq_zero_of_notMem_tsupport hnot]
        ring
    rw [hlap]
    exact hsub'
  have hfront : ∀ z ∈ frontier V, wε z ≤ M + η := by
    intro z hz
    have hzV' : z ∈ V' := hKV' (frontier_subset_closure hz)
    have h1 := (abs_le.1 (happrox z)).2
    rw [hw'eq z hzV'] at h1
    linarith [hM z hz]
  have hmax := le_of_laplacian_nonneg hd hV hVb (hwεs.of_le (by simp)).contDiffOn
    hwεs.continuous.continuousOn hΔ hfront x hx
  have h2 := (abs_le.1 (happrox x)).1
  rw [hw'eq x (hKV' hx)] at h2
  linarith

/-! ### Paper Cor 9.11 -/

/-- **Paper Cor 9.11** (one-sided form). Let `U` be a bounded open set, `μ` a measure and `u ∈ C(Ū)` with
`-Δu + uμ = 0` in `𝒟'(U)`, i.e. `∫ u Δφ dx = ∫ u φ dμ` for `φ ∈ C_c^∞(U)`. If `u ≤ M` on `∂U` with `M ≥ 0`, then
`u ≤ M` on `Ū`. -/
theorem le_of_integral_mul_laplacian_eq (hd : 1 ≤ d) {U : Set (Euc d)} (hU : IsOpen U)
    (hUb : Bornology.IsBounded U) {μ : Measure (Euc d)} {u : Euc d → ℝ} (hu : ContinuousOn u (closure U))
    (heq : ∀ φ : Euc d → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ U →
      ∫ x, u x * Δ φ x = ∫ x, u x * φ x ∂μ)
    {M : ℝ} (hM0 : 0 ≤ M) (hM : ∀ x ∈ frontier U, u x ≤ M) : ∀ x ∈ closure U, u x ≤ M := by
  intro x₀ hx₀
  by_contra hlt
  rw [not_le] at hlt
  -- points of `Ū` where `u > M` lie in `U`
  have hin : ∀ z ∈ closure U, M < u z → z ∈ U := by
    intro z hz hMz
    by_contra hzU
    have : z ∈ frontier U := by
      rw [frontier, hU.interior_eq]
      exact ⟨hz, hzU⟩
    exact absurd (hM z this) (not_le.2 hMz)
  set c := (M + u x₀) / 2 with hc
  set c' := (M + c) / 2 with hc'
  have hMc' : M < c' := by rw [hc', hc]; linarith
  have hc'c : c' < c := by rw [hc', hc]; linarith
  have hcu : c < u x₀ := by rw [hc]; linarith
  set V₁ : Set (Euc d) := U ∩ u ⁻¹' Ioi c' with hV₁
  set V : Set (Euc d) := U ∩ u ⁻¹' Ioi c with hV
  have huU : ContinuousOn u U := hu.mono subset_closure
  have hV₁o : IsOpen V₁ := huU.isOpen_inter_preimage hU isOpen_Ioi
  have hVo : IsOpen V := huU.isOpen_inter_preimage hU isOpen_Ioi
  have hVb : Bornology.IsBounded V := hUb.subset inter_subset_left
  have hS : IsClosed (closure U ∩ u ⁻¹' Ici c) := hu.preimage_isClosed_of_isClosed isClosed_closure isClosed_Ici
  have hVS : closure V ⊆ closure U ∩ u ⁻¹' Ici c :=
    closure_minimal (fun z hz => ⟨subset_closure hz.1, (show c ≤ u z from le_of_lt hz.2)⟩) hS
  have hVV₁ : closure V ⊆ V₁ := by
    intro z hz
    obtain ⟨hzU, hzc⟩ := hVS hz
    have hzc' : c ≤ u z := hzc
    exact ⟨hin z hzU (by linarith), show c' < u z by linarith⟩
  have hsub : ∀ φ : Euc d → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ V₁ → (∀ x, 0 ≤ φ x) →
      0 ≤ ∫ x, u x * Δ φ x := by
    intro φ hφ hφc hφV hφ0
    rw [heq φ hφ hφc (hφV.trans inter_subset_left)]
    refine integral_nonneg fun z => ?_
    show (0 : ℝ) ≤ u z * φ z
    by_cases hz : z ∈ V₁
    · have : c' < u z := hz.2
      exact mul_nonneg (by linarith) (hφ0 z)
    · rw [image_eq_zero_of_notMem_tsupport fun h => hz (hφV h), mul_zero]
  have hfront : ∀ z ∈ frontier V, u z ≤ c := by
    intro z hz
    have hzV₁ : z ∈ V₁ := hVV₁ (frontier_subset_closure hz)
    by_contra hzc
    rw [not_le] at hzc
    have hzV : z ∈ V := ⟨hzV₁.1, hzc⟩
    rw [frontier, hVo.interior_eq] at hz
    exact hz.2 hzV
  have hx₀V : x₀ ∈ V := ⟨hin x₀ hx₀ (by linarith), hcu⟩
  have := le_of_forall_integral_mul_laplacian_nonneg hd hVo hVb hV₁o hVV₁ (huU.mono inter_subset_left) hsub
    hfront x₀ (subset_closure hx₀V)
  linarith

/-- A bounded open set of `ℝ^d`, `d ≥ 1`, with empty frontier is empty. -/
lemma eq_empty_of_frontier_eq_empty (hd : 1 ≤ d) {U : Set (Euc d)} (hUb : Bornology.IsBounded U)
    (hfr : frontier U = ∅) : U = ∅ := by
  have := nontrivial_euc (d := d) hd
  rcases isClopen_iff.1 (isClopen_iff_frontier_eq_empty.2 hfr) with h | h
  · exact h
  · exact absurd (h ▸ hUb) (NormedSpace.unbounded_univ ℝ (Euc d))

/-- **Paper Cor 9.11**, (9.28): `sup_U |u| = sup_{∂U} |u|` for `u ∈ C(Ū)` with `-Δu + uμ = 0` in `𝒟'(U)`. -/
theorem abs_le_of_integral_mul_laplacian_eq (hd : 1 ≤ d) {U : Set (Euc d)} (hU : IsOpen U)
    (hUb : Bornology.IsBounded U) {μ : Measure (Euc d)} {u : Euc d → ℝ} (hu : ContinuousOn u (closure U))
    (heq : ∀ φ : Euc d → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ U →
      ∫ x, u x * Δ φ x = ∫ x, u x * φ x ∂μ)
    {M : ℝ} (hM : ∀ x ∈ frontier U, |u x| ≤ M) : ∀ x ∈ closure U, |u x| ≤ M := by
  intro x hx
  rcases (frontier U).eq_empty_or_nonempty with hfr | ⟨y, hy⟩
  · rw [eq_empty_of_frontier_eq_empty hd hUb hfr, closure_empty] at hx
    exact absurd hx (notMem_empty x)
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM y hy)
  have h₁ := le_of_integral_mul_laplacian_eq hd hU hUb hu heq hM0 (fun z hz => (abs_le.1 (hM z hz)).2) x hx
  have heq' : ∀ φ : Euc d → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ U →
      ∫ x, (-u) x * Δ φ x = ∫ x, (-u) x * φ x ∂μ := by
    intro φ hφ hφc hφU
    simp only [Pi.neg_apply, neg_mul, integral_neg, heq φ hφ hφc hφU]
  have h₂ := le_of_integral_mul_laplacian_eq hd hU hUb hu.neg heq' hM0
    (fun z hz => by have := (abs_le.1 (hM z hz)).1; simp only [Pi.neg_apply]; linarith) x hx
  simp only [Pi.neg_apply] at h₂
  exact abs_le.2 ⟨by linarith, h₁⟩

/-! ### Comparison and uniqueness (Paper Lemma 9.10, Step 1) -/

/-- The difference of two continuous solutions of `-Δu + uμ = ν` (with the same right-hand side) solves the homogeneous
equation. -/
lemma integral_sub_mul_laplacian_eq {U : Set (Euc d)} (hU : IsOpen U) {μ : Measure (Euc d)}
    [IsFiniteMeasureOnCompacts μ] {u₁ u₂ : Euc d → ℝ} (hu₁ : ContinuousOn u₁ U) (hu₂ : ContinuousOn u₂ U)
    {φ : Euc d → ℝ} (hφ : ContDiff ℝ ∞ φ) (hφc : HasCompactSupport φ) (hφU : tsupport φ ⊆ U)
    (heq : (∫ x, u₁ x * Δ φ x) - ∫ x, u₁ x * φ x ∂μ = (∫ x, u₂ x * Δ φ x) - ∫ x, u₂ x * φ x ∂μ) :
    ∫ x, (u₁ - u₂) x * Δ φ x = ∫ x, (u₁ - u₂) x * φ x ∂μ := by
  have hφ2 : ContDiff ℝ 2 φ := hφ.of_le (by simp)
  have hΔc := continuous_laplacian hφ2
  have hΔcs := hasCompactSupport_laplacian (φ := φ) hφc
  have hΔU : tsupport (Δ φ) ⊆ U := (tsupport_laplacian_subset φ).trans hφU
  have hi₁ := integrable_mul_of_continuousOn hU hu₁ hΔc hΔcs hΔU
  have hi₂ := integrable_mul_of_continuousOn hU hu₂ hΔc hΔcs hΔU
  have hj₁ : Integrable (fun x => u₁ x * φ x) μ :=
    (continuous_mul_of_continuousOn hU hu₁ hφ.continuous hφU).integrable_of_hasCompactSupport hφc.mul_left
  have hj₂ : Integrable (fun x => u₂ x * φ x) μ :=
    (continuous_mul_of_continuousOn hU hu₂ hφ.continuous hφU).integrable_of_hasCompactSupport hφc.mul_left
  simp only [Pi.sub_apply, sub_mul]
  rw [integral_sub hi₁ hi₂, integral_sub hj₁ hj₂]
  exact sub_eq_sub_iff_sub_eq_sub.2 heq

/-- **Comparison** (Paper Lemma 9.10, Step 1; Paper Cor 9.11): two solutions `u₁, u₂ ∈ C(Ū)` of `-Δu + uμ = ν` with
the same right-hand side, `u₁ ≤ u₂` on `∂U`, satisfy `u₁ ≤ u₂` on `Ū`. -/
theorem le_of_integral_mul_laplacian_eq_of_le (hd : 1 ≤ d) {U : Set (Euc d)} (hU : IsOpen U)
    (hUb : Bornology.IsBounded U) {μ : Measure (Euc d)} [IsFiniteMeasureOnCompacts μ] {u₁ u₂ : Euc d → ℝ}
    (hu₁ : ContinuousOn u₁ (closure U)) (hu₂ : ContinuousOn u₂ (closure U))
    (heq : ∀ φ : Euc d → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ U →
      (∫ x, u₁ x * Δ φ x) - ∫ x, u₁ x * φ x ∂μ = (∫ x, u₂ x * Δ φ x) - ∫ x, u₂ x * φ x ∂μ)
    (hle : ∀ x ∈ frontier U, u₁ x ≤ u₂ x) : ∀ x ∈ closure U, u₁ x ≤ u₂ x := by
  intro x hx
  have h := le_of_integral_mul_laplacian_eq hd hU hUb (μ := μ) (u := u₁ - u₂) (hu₁.sub hu₂)
    (fun φ hφ hφc hφU => integral_sub_mul_laplacian_eq hU (hu₁.mono subset_closure) (hu₂.mono subset_closure)
      hφ hφc hφU (heq φ hφ hφc hφU)) le_rfl (fun z hz => by simpa using hle z hz) x hx
  simp only [Pi.sub_apply] at h
  linarith

/-- **Uniqueness** (Paper Lemma 9.10, Step 1): two solutions `u₁, u₂ ∈ C(Ū)` of `-Δu + uμ = ν` with the same
right-hand side and the same boundary values agree on `Ū`. -/
theorem eqOn_of_integral_mul_laplacian_eq (hd : 1 ≤ d) {U : Set (Euc d)} (hU : IsOpen U)
    (hUb : Bornology.IsBounded U) {μ : Measure (Euc d)} [IsFiniteMeasureOnCompacts μ] {u₁ u₂ : Euc d → ℝ}
    (hu₁ : ContinuousOn u₁ (closure U)) (hu₂ : ContinuousOn u₂ (closure U))
    (heq : ∀ φ : Euc d → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ U →
      (∫ x, u₁ x * Δ φ x) - ∫ x, u₁ x * φ x ∂μ = (∫ x, u₂ x * Δ φ x) - ∫ x, u₂ x * φ x ∂μ)
    (hbd : ∀ x ∈ frontier U, u₁ x = u₂ x) : EqOn u₁ u₂ (closure U) := fun x hx =>
  le_antisymm (le_of_integral_mul_laplacian_eq_of_le hd hU hUb hu₁ hu₂ heq (fun z hz => (hbd z hz).le) x hx)
    (le_of_integral_mul_laplacian_eq_of_le hd hU hUb hu₂ hu₁ (fun φ hφ hφc hφU => (heq φ hφ hφc hφU).symm)
      (fun z hz => (hbd z hz).ge) x hx)

end ParameterizedWalk
