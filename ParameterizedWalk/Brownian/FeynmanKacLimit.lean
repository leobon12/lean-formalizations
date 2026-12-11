import ParameterizedWalk.Brownian.FeynmanKacBall
import ParameterizedWalk.Brownian.GreenWeakConvergence

/-!
# Feynman–Kac on balls: the limit

Blueprint W5, Lemma 9.10 with `ν = 0`, `g ∈ C²_c`; input (C1) of W4. For `u(x) = E_x[g(B_T) e^{-c A_T}]`, `T = τ_B`, `B̄ ⊆ D`:

* `exists_abs_fkValue_sub_le`: the mollified solutions converge to `u`, uniformly on `D`;
* `continuousOn_feynmanKacValue`, `continuous_feynmanKacValue`: continuity (on `B̄`; on `ℝ^d` for the mollifier limit);
* `integral_feynmanKacValue_mul_neg_laplacian`: `∫ u(-Δφ) + c ∫ uφ dμ = 0` for `φ ∈ C²_c(B)`;
* `feynmanKacValue_add_eq`: `u + c G_B[uμ] = E_·[g(B_T)]`, (9.26–27);
* `isC1HolderOn_feynmanKacValue`: `u ∈ C^{1,1-δ}_loc(B)`.
-/

open MeasureTheory ProbabilityTheory Filter Set InnerProductSpace Laplacian Metric
open scoped ENNReal NNReal Topology RealInnerProductSpace

namespace ParameterizedWalk

open BouRabeeGwynne

variable {d : ℕ}

/-- `u(x) = E_x[g(B_τ) e^{-c A_τ}]`, `τ = τ_W` (Paper Lemma 9.10, (9.24) with `ν = 0`). -/
noncomputable def feynmanKacValue (A : BrownianPath d → ℝ≥0 → ℝ≥0) (c : ℝ) (g : Euc d → ℝ) (W : Set (Euc d))
    (x : Euc d) : ℝ :=
  ∫ ω, g (startAt x ω (pathExitTime W (startAt x ω)).toNNReal) *
    Real.exp (-(c * (A (startAt x ω) (pathExitTime W (startAt x ω)).toNNReal : ℝ))) ∂euclideanWienerLaw d

/-- `|e^{-s} - e^{-t}| ≤ |s - t|` for `s, t ≥ 0`. -/
lemma abs_exp_neg_sub_exp_neg_le {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    |Real.exp (-s) - Real.exp (-t)| ≤ |s - t| := by
  wlog hst : s ≤ t generalizing s t
  · rw [abs_sub_comm, abs_sub_comm s t]
    exact this ht hs (le_of_not_ge hst)
  have h1 : Real.exp (-t) ≤ Real.exp (-s) := Real.exp_le_exp.2 (by linarith)
  rw [abs_of_nonneg (by linarith), abs_of_nonpos (by linarith)]
  have h2 : 1 - (t - s) ≤ Real.exp (-(t - s)) := by
    have := Real.add_one_le_exp (-(t - s))
    linarith
  have h3 : Real.exp (-t) = Real.exp (-s) * Real.exp (-(t - s)) := by
    rw [← Real.exp_add]
    congr 1
    ring
  have h4 : Real.exp (-s) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
  have h5 : 0 < Real.exp (-s) := Real.exp_pos _
  rw [h3]
  have ht' : 0 ≤ t - s := by linarith
  nlinarith

@[simp] lemma measurePCAF_zero (μ : Measure (Euc d)) (D : Set (Euc d)) (f : BrownianPath d) :
    measurePCAF μ D f 0 = 0 := by
  simp [measurePCAF, pcafApprox_zero 0 rfl]

section Limit

variable {D : Set (Euc d)} {μ : Measure (Euc d)} {δ C c R : ℝ} {g : Euc d → ℝ} {q x : Euc d} {W : Set (Euc d)}

/-- The potentials of the mollified problem. -/
noncomputable def fkPotential (μ : Measure (Euc d)) (c : ℝ) (k : ℕ) (y : Euc d) : ℝ :=
  c * measureDensity μ (dyadicScale k) y

lemma continuous_fkPotential (hd : 1 ≤ d) [IsFiniteMeasure μ] (k : ℕ) : Continuous (fkPotential μ c k) :=
  continuous_const.mul (continuous_measureDensity hd (dyadicScale_ne_zero k))

lemma fkPotential_nonneg (hd : 1 ≤ d) (hc : 0 ≤ c) (k : ℕ) (y : Euc d) : 0 ≤ fkPotential μ c k y :=
  mul_nonneg hc (measureDensity_nonneg hd (dyadicScale_ne_zero k) y)

lemma fkPotential_le (hd : 1 ≤ d) [IsFiniteMeasure μ] (hc : 0 ≤ c) (k : ℕ) (y : Euc d) :
    fkPotential μ c k y ≤ c * (regularizedLaplacian d (dyadicScale k) 0 * μ.real univ) :=
  mul_le_mul_of_nonneg_left (measureDensity_le hd (dyadicScale_ne_zero k) y) hc

/-- **The mollified solutions converge uniformly**: `sup_{x ∈ D} |u_k(x) - u(x)| → 0`, for `W ⊆ D` open and bounded. -/
theorem exists_abs_fkValue_sub_le (hd : 2 ≤ d) (hD : IsOpen D) (hDb : Bornology.IsBounded D) (hμ : μ Dᶜ = 0)
    (h : DecayCondition D μ δ C) (hc : 0 ≤ c) {M : ℝ} (hgm : Measurable g) (hM : ∀ y, |g y| ≤ M) (hW : IsOpen W)
    (hWD : W ⊆ D) : ∃ e : ℕ → ℝ, Tendsto e atTop (𝓝 0) ∧ ∀ k, ∀ x ∈ D,
      |fkValue (fkPotential μ c k) g W x - feynmanKacValue (measurePCAF μ D) c g W x| ≤ e k := by
  have hd1 : 1 ≤ d := by omega
  obtain ⟨hfin, R', A, hA, hR', hρ, hglobal⟩ := h.setup hd1 hDb hμ
  obtain ⟨b, hb0, hbnn, hb⟩ := exists_lintegral_abs_measurePCAF_sub_le hd hρ hA.le h.1 h.2.1 hglobal hD hR'
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM 0)
  have hWb : Bornology.IsBounded W := hDb.subset hWD
  refine ⟨fun k => M * c * b k, by simpa using hb0.const_mul (M * c), fun k x hx => ?_⟩
  obtain ⟨U, hUm, hUi, hUb⟩ := hb x hx k
  have hpw := measurePCAF_pathwise hd hρ hA.le h.1 h.2.1 hglobal hD hR' x hx
  have hcA : ∀ᵐ ω ∂euclideanWienerLaw d, Continuous (measurePCAF μ D (startAt x ω)) := by
    filter_upwards [hpw] with ω hω using hω.2.2.1
  have hτm := (isStoppingTime_pathExitTime hW x).measurable'
  have hAm : AEMeasurable (fun ω => measurePCAF μ D (startAt x ω) (pathExitTime W (startAt x ω)).toNNReal)
      (euclideanWienerLaw d) :=
    aemeasurable_comp_time (measurable_measurePCAF hd1 hD) hcA hτm.ennreal_toNNReal
  have hgm' : Measurable fun ω => g (startAt x ω (pathExitTime W (startAt x ω)).toNNReal) :=
    hgm.comp (measurable_exit_position hW x)
  set F : BrownianPath d → ℝ := fun ω => g (startAt x ω (pathExitTime W (startAt x ω)).toNNReal) *
    Real.exp (-(c * (measurePCAF μ D (startAt x ω) (pathExitTime W (startAt x ω)).toNNReal : ℝ))) with hF
  have hFbd : ∀ ω, |F ω| ≤ M := fun ω => by
    rw [hF, abs_mul, abs_of_pos (Real.exp_pos _)]
    have h0 : 0 ≤ c * (measurePCAF μ D (startAt x ω) (pathExitTime W (startAt x ω)).toNNReal : ℝ) :=
      mul_nonneg hc (NNReal.coe_nonneg _)
    exact (mul_le_of_le_one_right (abs_nonneg _) (Real.exp_le_one_iff.2 (by linarith))).trans (hM _)
  have hFi : Integrable F (euclideanWienerLaw d) := by
    refine Integrable.of_bound (C := M) ?_ (Eventually.of_forall fun ω => by rw [Real.norm_eq_abs]; exact hFbd ω)
    exact (hgm'.aemeasurable.mul (Real.measurable_exp.comp_aemeasurable
      ((hAm.coe_nnreal_real.const_mul c).neg))).aestronglyMeasurable
  have hΦm := measurable_fkFunctional (V := fkPotential μ c k) (continuous_fkPotential hd1 k) hgm hW
  have hΦi : Integrable (fun ω => fkFunctional (fkPotential μ c k) g W (startAt x ω)) (euclideanWienerLaw d) := by
    refine Integrable.of_bound (C := M) (hΦm.comp (measurable_startAt x)).aestronglyMeasurable
      (Eventually.of_forall fun ω => ?_)
    rw [Real.norm_eq_abs]
    exact abs_fkFunctional_le (fkPotential_nonneg hd1 hc k) hM _
  rw [fkValue, feynmanKacValue, ← integral_sub hΦi hFi, ← Real.norm_eq_abs]
  refine (norm_integral_le_lintegral_norm _).trans ?_
  have hbound : ∀ᵐ ω ∂euclideanWienerLaw d,
      ENNReal.ofReal ‖fkFunctional (fkPotential μ c k) g W (startAt x ω) - F ω‖ ≤
        ENNReal.ofReal (M * c) * U ω := by
    filter_upwards [hUb, ae_pathExitTime_ne_top hd1 hWb x] with ω hω hfin
    set τ := (pathExitTime W (startAt x ω)).toNNReal with hτ
    have hstop : stopTimeAt (pathExitTime D) τ (startAt x ω) = τ := by
      rw [← ENNReal.coe_inj, coe_stopTimeAt, hτ, ENNReal.coe_toNNReal hfin]
      exact min_eq_right (pathExitTime_le_of_subset hWD _)
    have hint : timeIntegral (fun u => fkPotential μ c k (startAt x ω u)) τ =
        c * pcafApprox μ (dyadicScale k) D (startAt x ω) τ := by
      rw [pcafApprox, hstop]
      exact timeIntegral_const_mul c τ
    have ha0 : 0 ≤ pcafApprox μ (dyadicScale k) D (startAt x ω) τ :=
      pcafApprox_nonneg hd1 (dyadicScale_ne_zero k) _ _
    have hdiff : ‖fkFunctional (fkPotential μ c k) g W (startAt x ω) - F ω‖ ≤
        M * c * |(measurePCAF μ D (startAt x ω) τ : ℝ) - pcafApprox μ (dyadicScale k) D (startAt x ω) τ| := by
      rw [Real.norm_eq_abs, fkFunctional, hF]
      simp only
      rw [← hτ, hint, ← mul_sub, abs_mul]
      have h1 := abs_exp_neg_sub_exp_neg_le (mul_nonneg hc ha0)
        (mul_nonneg hc (NNReal.coe_nonneg (measurePCAF μ D (startAt x ω) τ)))
      rw [← mul_sub, abs_mul, abs_of_nonneg hc, abs_sub_comm (pcafApprox μ (dyadicScale k) D (startAt x ω) τ)] at h1
      calc _ ≤ M * (c * |(measurePCAF μ D (startAt x ω) τ : ℝ) - pcafApprox μ (dyadicScale k) D (startAt x ω) τ|) :=
            mul_le_mul (hM _) h1 (abs_nonneg _) hM0
        _ = _ := by ring
    calc _ ≤ ENNReal.ofReal (M * c * |(measurePCAF μ D (startAt x ω) τ : ℝ) -
          pcafApprox μ (dyadicScale k) D (startAt x ω) τ|) := ENNReal.ofReal_le_ofReal hdiff
      _ = ENNReal.ofReal (M * c) * ENNReal.ofReal |(measurePCAF μ D (startAt x ω) τ : ℝ) -
          pcafApprox μ (dyadicScale k) D (startAt x ω) τ| := ENNReal.ofReal_mul (by positivity)
      _ ≤ _ := mul_le_mul_right (hω τ) _
  have htotal : ∫⁻ ω, ENNReal.ofReal ‖fkFunctional (fkPotential μ c k) g W (startAt x ω) - F ω‖
      ∂euclideanWienerLaw d ≤ ENNReal.ofReal (M * c * b k) := by
    calc _ ≤ ∫⁻ ω, ENNReal.ofReal (M * c) * U ω ∂euclideanWienerLaw d := lintegral_mono_ae hbound
      _ = ENNReal.ofReal (M * c) * ∫⁻ ω, U ω ∂euclideanWienerLaw d := lintegral_const_mul _ hUm
      _ ≤ ENNReal.ofReal (M * c) * ENNReal.ofReal (b k) := mul_le_mul_right hUi _
      _ = _ := (ENNReal.ofReal_mul (by positivity)).symm
  exact ENNReal.toReal_le_of_le_ofReal (mul_nonneg (mul_nonneg hM0 hc) (hbnn k)) htotal

section Ball

variable (hd : 2 ≤ d) (hD : IsOpen D) (hDb : Bornology.IsBounded D) (hμ : μ Dᶜ = 0) (h : DecayCondition D μ δ C)
  (hc : 0 ≤ c) (hR : 0 < R) (hBD : closedBall q R ⊆ D) (hg : ContDiff ℝ 2 g) (hgc : HasCompactSupport g)
include hd hD hDb hμ h hc hR hBD hg hgc

/-- **`u` is continuous on the closed ball** (Paper Lemma 9.10). -/
theorem continuousOn_feynmanKacValue :
    ContinuousOn (feynmanKacValue (measurePCAF μ D) c g (ball q R)) (closedBall q R) := by
  have hd1 : 1 ≤ d := by omega
  obtain ⟨hfin, -⟩ := h.setup hd1 hDb hμ
  obtain ⟨M, hM⟩ : ∃ M, ∀ y, |g y| ≤ M := by
    obtain ⟨M, hM⟩ := hg.continuous.bounded_above_of_compact_support hgc
    exact ⟨M, fun y => by simpa using hM y⟩
  obtain ⟨e, he0, he⟩ := exists_abs_fkValue_sub_le hd hD hDb hμ h hc hg.continuous.measurable hM isOpen_ball
    (ball_subset_closedBall.trans hBD)
  have hunif : TendstoUniformlyOn (fun k => fkValue (fkPotential μ c k) g (ball q R))
      (feynmanKacValue (measurePCAF μ D) c g (ball q R)) atTop (closedBall q R) := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    filter_upwards [he0.eventually_lt_const hε] with k hk y hy
    rw [Real.dist_eq, abs_sub_comm]
    exact (he k y (hBD hy)).trans_lt hk
  refine hunif.continuousOn (Frequently.of_forall fun k => ?_)
  exact continuousOn_fkValue_ball hd hR (continuous_fkPotential hd1 k) (fkPotential_nonneg hd1 hc k)
    (fkPotential_le hd1 hc k) hg hgc

omit hd hD hDb hμ h hc hR hBD hg hgc in
/-- Off the ball, `u = g`. -/
theorem feynmanKacValue_eq_of_notMem (hx : x ∉ ball q R) :
    feynmanKacValue (measurePCAF μ D) c g (ball q R) x = g x := by
  have hae : (fun ω => g (startAt x ω (pathExitTime (ball q R) (startAt x ω)).toNNReal) *
      Real.exp (-(c * (measurePCAF μ D (startAt x ω) (pathExitTime (ball q R) (startAt x ω)).toNNReal : ℝ))))
      =ᵐ[euclideanWienerLaw d] fun _ => g x := by
    filter_upwards [ae_startAt_zero x] with ω h0
    have hτ : pathExitTime (ball q R) (startAt x ω) = 0 :=
      pathExitTime_eq_zero_of_notMem (by rw [h0]; exact hx)
    simp [hτ, h0]
  rw [feynmanKacValue, integral_congr_ae hae]
  simp

/-- `u` is continuous on `ℝ^d`, and bounded by the bound of `g`. -/
theorem continuous_feynmanKacValue : Continuous (feynmanKacValue (measurePCAF μ D) c g (ball q R)) := by
  have hcl := continuousOn_feynmanKacValue hd hD hDb hμ h hc hR hBD hg hgc
  have hout : ContinuousOn (feynmanKacValue (measurePCAF μ D) c g (ball q R)) (ball q R)ᶜ :=
    hg.continuous.continuousOn.congr fun y hy => feynmanKacValue_eq_of_notMem hy
  have hun : closedBall q R ∪ (ball q R)ᶜ = univ := by
    rw [eq_univ_iff_forall]
    intro y
    by_cases hy : y ∈ ball q R
    · exact Or.inl (ball_subset_closedBall hy)
    · exact Or.inr hy
  have := hcl.union_of_isClosed hout isClosed_closedBall isOpen_ball.isClosed_compl
  rw [hun] at this
  exact continuousOn_univ.1 this

omit hd hD hDb hμ h hc hR hBD hg hgc in
/-- `|u| ≤ sup |g|`. -/
theorem abs_feynmanKacValue_le (hc : 0 ≤ c) {M : ℝ} (hM : ∀ y, |g y| ≤ M) (x : Euc d) :
    |feynmanKacValue (measurePCAF μ D) c g (ball q R) x| ≤ M := by
  have := norm_integral_le_of_norm_le_const (μ := euclideanWienerLaw d)
    (f := fun ω => g (startAt x ω (pathExitTime (ball q R) (startAt x ω)).toNNReal) *
      Real.exp (-(c * (measurePCAF μ D (startAt x ω) (pathExitTime (ball q R) (startAt x ω)).toNNReal : ℝ))))
    (C := M) (Eventually.of_forall fun ω => by
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
      have h0 : 0 ≤ c * (measurePCAF μ D (startAt x ω) (pathExitTime (ball q R) (startAt x ω)).toNNReal : ℝ) :=
        mul_nonneg hc (NNReal.coe_nonneg _)
      exact (mul_le_of_le_one_right (abs_nonneg _) (Real.exp_le_one_iff.2 (by linarith))).trans (hM _))
  simpa [feynmanKacValue, probReal_univ] using this

/-- **The weak equation** (Paper (9.25)): `∫ u(-Δφ) + c ∫ uφ dμ = 0` for `φ ∈ C²_c(B)`. -/
theorem integral_feynmanKacValue_mul_neg_laplacian {φ : Euc d → ℝ} (hφ : ContDiff ℝ 2 φ) (hφc : HasCompactSupport φ)
    (hφB : tsupport φ ⊆ ball q R) :
    (∫ y, feynmanKacValue (measurePCAF μ D) c g (ball q R) y * -Δ φ y) +
      c * ∫ y, feynmanKacValue (measurePCAF μ D) c g (ball q R) y * φ y ∂μ = 0 := by
  have hd1 : 1 ≤ d := by omega
  obtain ⟨hfin, -⟩ := h.setup hd1 hDb hμ
  obtain ⟨M, hM⟩ : ∃ M, ∀ y, |g y| ≤ M := by
    obtain ⟨M, hM⟩ := hg.continuous.bounded_above_of_compact_support hgc
    exact ⟨M, fun y => by simpa using hM y⟩
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM 0)
  obtain ⟨e, he0, he⟩ := exists_abs_fkValue_sub_le hd hD hDb hμ h hc hg.continuous.measurable hM isOpen_ball
    (ball_subset_closedBall.trans hBD)
  set u := feynmanKacValue (measurePCAF μ D) c g (ball q R) with hu
  have huc : Continuous u := continuous_feynmanKacValue hd hD hDb hμ h hc hR hBD hg hgc
  set uk : ℕ → Euc d → ℝ := fun k => fkValue (fkPotential μ c k) g (ball q R) with huk
  have hukc : ∀ k, ContinuousOn (uk k) (closedBall q R) := fun k =>
    continuousOn_fkValue_ball hd hR (continuous_fkPotential hd1 k) (fkPotential_nonneg hd1 hc k)
      (fkPotential_le hd1 hc k) hg hgc
  have hdiff : ∀ k y, y ∈ ball q R → |uk k y - u y| ≤ e k := fun k y hy => he k y (hBD (ball_subset_closedBall hy))
  have heq : ∀ k, ∫ y, uk k y * -Δ φ y =
      -(c * ∫ y, uk k y * φ y * measureDensity μ (dyadicScale k) y) := by
    intro k
    rw [integral_fkValue_mul_neg_laplacian hd hR (continuous_fkPotential hd1 k) (fkPotential_nonneg hd1 hc k)
      (fkPotential_le hd1 hc k) hg hgc hφ hφc hφB, ← integral_const_mul]
    congr 2
    funext y
    simp only [fkPotential]
    ring
  have hΔc := continuous_laplacian hφ
  have hΔs := hasCompactSupport_laplacian hφc
  have hΔB : tsupport (Δ φ) ⊆ ball q R := (tsupport_laplacian_subset φ).trans hφB
  have hψ : Continuous fun y => -Δ φ y := hΔc.neg
  have hψc : HasCompactSupport fun y => -Δ φ y := hΔs.neg
  have hψB : tsupport (fun y => -Δ φ y) ⊆ ball q R := by
    refine (closure_mono ?_).trans hΔB
    intro y hy hzero
    exact hy (by simp [show Δ φ y = 0 from hzero])
  -- the left side
  have hL : Tendsto (fun k => ∫ y, uk k y * -Δ φ y) atTop (𝓝 (∫ y, u y * -Δ φ y)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hb : Tendsto (fun k => e k * ∫ y, |Δ φ y|) atTop (𝓝 0) := by
      simpa using he0.mul_const (∫ y, |Δ φ y|)
    refine squeeze_zero (fun _ => norm_nonneg _) (fun k => ?_) hb
    have i1 := integrable_mul_of_continuousOn_closedBall (hukc k) hψ hψc hψB
    have i2 : Integrable fun y => u y * -Δ φ y := (huc.mul hψ).integrable_of_hasCompactSupport hψc.mul_left
    rw [← integral_sub i1 i2]
    have hi : Integrable fun y => e k * |Δ φ y| :=
      (hΔc.abs.integrable_of_hasCompactSupport hΔs.norm).const_mul (e k)
    refine (norm_integral_le_of_norm_le hi (Eventually.of_forall fun y => ?_)).trans (le_of_eq ?_)
    · by_cases hy : y ∈ ball q R
      · rw [← sub_mul, norm_mul, norm_neg, Real.norm_eq_abs, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_right (hdiff k y hy) (abs_nonneg _)
      · have : Δ φ y = 0 := image_eq_zero_of_notMem_tsupport fun h => hy (hΔB h)
        have hek : 0 ≤ e k := by
          have hxB : q ∈ ball q R := mem_ball_self hR
          exact (abs_nonneg _).trans (hdiff k q hxB)
        simp [this]
    · rw [integral_const_mul]
  -- the right side
  have hφcont : Continuous φ := hφ.continuous
  have hR1 : Tendsto (fun k => ∫ y, u y * φ y * measureDensity μ (dyadicScale k) y) atTop (𝓝 (∫ y, u y * φ y ∂μ)) :=
    (tendsto_integral_measureDensity_mul (μ := μ) hd1 (huc.mul hφcont) hφc.mul_left).comp tendsto_dyadicScale
  have hR2 : Tendsto (fun k => ∫ y, |φ y| * measureDensity μ (dyadicScale k) y) atTop (𝓝 (∫ y, |φ y| ∂μ)) :=
    (tendsto_integral_measureDensity_mul (μ := μ) hd1 hφcont.abs hφc.norm).comp tendsto_dyadicScale
  have hR3 : Tendsto (fun k => ∫ y, uk k y * φ y * measureDensity μ (dyadicScale k) y) atTop
      (𝓝 (∫ y, u y * φ y ∂μ)) := by
    have hdiffint : Tendsto (fun k => (∫ y, uk k y * φ y * measureDensity μ (dyadicScale k) y) -
        ∫ y, u y * φ y * measureDensity μ (dyadicScale k) y) atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      have hb : Tendsto (fun k => e k * ∫ y, |φ y| * measureDensity μ (dyadicScale k) y) atTop (𝓝 0) := by
        simpa using he0.mul hR2
      refine squeeze_zero (fun _ => norm_nonneg _) (fun k => ?_) hb
      have hdens := continuous_measureDensity (μ := μ) hd1 (dyadicScale_ne_zero k)
      have i1 : Integrable fun y => uk k y * φ y * measureDensity μ (dyadicScale k) y := by
        have := integrable_mul_of_continuousOn_closedBall (hukc k) (hφcont.mul hdens) hφc.mul_right
          ((tsupport_mul_subset_left (f := φ)).trans hφB)
        exact this.congr (Eventually.of_forall fun y => by simp only [Pi.mul_apply]; ring)
      have i2 : Integrable fun y => u y * φ y * measureDensity μ (dyadicScale k) y :=
        ((huc.mul hφcont).mul hdens).integrable_of_hasCompactSupport hφc.mul_left.mul_right
      rw [← integral_sub i1 i2]
      have hi : Integrable fun y => e k * (|φ y| * measureDensity μ (dyadicScale k) y) :=
        ((hφcont.abs.mul hdens).integrable_of_hasCompactSupport hφc.norm.mul_right).const_mul (e k)
      refine (norm_integral_le_of_norm_le hi (Eventually.of_forall fun y => ?_)).trans (le_of_eq ?_)
      · have hd0 := measureDensity_nonneg (μ := μ) hd1 (dyadicScale_ne_zero k) y
        by_cases hy : y ∈ ball q R
        · have e1 : uk k y * φ y * measureDensity μ (dyadicScale k) y -
              u y * φ y * measureDensity μ (dyadicScale k) y =
              (uk k y - u y) * (φ y * measureDensity μ (dyadicScale k) y) := by ring
          rw [e1, norm_mul, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hd0]
          exact mul_le_mul_of_nonneg_right (hdiff k y hy) (by positivity)
        · have : φ y = 0 := image_eq_zero_of_notMem_tsupport fun h => hy (hφB h)
          have hek : 0 ≤ e k := (abs_nonneg _).trans (hdiff k q (mem_ball_self hR))
          simp [this]
      · rw [integral_const_mul]
    simpa using hdiffint.add hR1
  have hlim := tendsto_nhds_unique (hL.congr heq) (hR3.const_mul c).neg
  rw [hlim]
  ring

/-- **The integral equation** (Paper (9.26–27)): `u(x) + c ∫_B G_B(x,y) u(y) μ(dy) = E_x[g(B_T)]`, for `x ∈ B`. -/
theorem feynmanKacValue_add_eq (hx : x ∈ ball q R) :
    feynmanKacValue (measurePCAF μ D) c g (ball q R) x +
        c * ∫ y in ball q R, ballGreen d q R x y * feynmanKacValue (measurePCAF μ D) c g (ball q R) y ∂μ =
      ∫ ω, g (startAt x ω (pathExitTime (ball q R) (startAt x ω)).toNNReal) ∂euclideanWienerLaw d := by
  have hd1 : 1 ≤ d := by omega
  obtain ⟨hfin, -⟩ := h.setup hd1 hDb hμ
  obtain ⟨M, hM⟩ : ∃ M, ∀ y, |g y| ≤ M := by
    obtain ⟨M, hM⟩ := hg.continuous.bounded_above_of_compact_support hgc
    exact ⟨M, fun y => by simpa using hM y⟩
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM 0)
  have hBsub : ball q R ⊆ D := ball_subset_closedBall.trans hBD
  obtain ⟨e, he0, he⟩ := exists_abs_fkValue_sub_le hd hD hDb hμ h hc hg.continuous.measurable hM isOpen_ball hBsub
  set u := feynmanKacValue (measurePCAF μ D) c g (ball q R) with hu
  have huc : Continuous u := continuous_feynmanKacValue hd hD hDb hμ h hc hR hBD hg hgc
  have hub : ∀ y, |u y| ≤ M := abs_feynmanKacValue_le hc hM
  set uk : ℕ → Euc d → ℝ := fun k => fkValue (fkPotential μ c k) g (ball q R) with huk
  set m := occupationMeasure (ball q R) x with hm
  have hmfin : IsFiniteMeasure m := isFiniteMeasure_occupationMeasure hd1 isOpen_ball isBounded_ball x
  have hmW : ∀ᵐ y ∂m, y ∈ ball q R := by
    rw [ae_iff]
    exact occupationMeasure_compl isOpen_ball x
  have hdens : ∀ k, Continuous (measureDensity μ (dyadicScale k)) := fun k =>
    continuous_measureDensity hd1 (dyadicScale_ne_zero k)
  have hdbd : ∀ k y, |measureDensity μ (dyadicScale k) y| ≤ regularizedLaplacian d (dyadicScale k) 0 * μ.real univ :=
    fun k y => by
      rw [abs_of_nonneg (measureDensity_nonneg hd1 (dyadicScale_ne_zero k) y)]
      exact measureDensity_le hd1 (dyadicScale_ne_zero k) y
  have hdi : ∀ k, Integrable (measureDensity μ (dyadicScale k)) m := fun k =>
    Integrable.of_bound (C := regularizedLaplacian d (dyadicScale k) 0 * μ.real univ)
      (hdens k).aestronglyMeasurable (Eventually.of_forall fun y => by
        rw [Real.norm_eq_abs]
        exact hdbd k y)
  have hukm : ∀ k, Measurable (uk k) := fun k =>
    measurable_fkValue (continuous_fkPotential hd1 k) hg.continuous.measurable isOpen_ball
  have hukb : ∀ k y, |uk k y| ≤ M := fun k y => abs_fkValue_le (fkPotential_nonneg hd1 hc k) hM y
  have hi₁ : ∀ k, Integrable (fun y => uk k y * measureDensity μ (dyadicScale k) y) m := fun k => by
    refine (hdi k).bdd_mul (c := M) (hukm k).aestronglyMeasurable (Eventually.of_forall fun y => ?_)
    rw [Real.norm_eq_abs]
    exact hukb k y
  have hi₂ : ∀ k, Integrable (fun y => u y * measureDensity μ (dyadicScale k) y) m := fun k => by
    refine (hdi k).bdd_mul (c := M) huc.aestronglyMeasurable (Eventually.of_forall fun y => ?_)
    rw [Real.norm_eq_abs]
    exact hub y
  have heq : ∀ k, uk k x = (∫ ω, g (startAt x ω (pathExitTime (ball q R) (startAt x ω)).toNNReal)
      ∂euclideanWienerLaw d) - c * ∫ y, uk k y * measureDensity μ (dyadicScale k) y ∂m := by
    intro k
    rw [huk]
    simp only
    rw [fkValue_eq_sub hd1 (continuous_fkPotential hd1 k) (fkPotential_nonneg hd1 hc k)
      (fkPotential_le hd1 hc k) hg.continuous.measurable hM isOpen_ball isBounded_ball x, ← integral_const_mul]
    congr 2
    funext y
    simp only [fkPotential]
    ring
  have hLeft : Tendsto (fun k => uk k x) atTop (𝓝 (u x)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _ => norm_nonneg _) (fun k => ?_) he0
    rw [Real.norm_eq_abs]
    exact he k x (hBsub hx)
  have hT1 : Tendsto (fun k => ∫ y, u y * measureDensity μ (dyadicScale k) y ∂m) atTop
      (𝓝 (∫ y in ball q R, domainGreen (ball q R) x y * u y ∂μ)) :=
    tendsto_integral_mul_density_occupationMeasure hd hD hDb hμ h isOpen_ball hBsub hx huc hub
  have hT2 : Tendsto (fun k => ∫ y, measureDensity μ (dyadicScale k) y ∂m) atTop
      (𝓝 (∫ y in ball q R, domainGreen (ball q R) x y * 1 ∂μ)) := by
    have := tendsto_integral_mul_density_occupationMeasure hd hD hDb hμ h isOpen_ball hBsub hx
      (ψ := fun _ => (1 : ℝ)) continuous_const (M := 1) (by simp)
    simpa using this
  have hT3 : Tendsto (fun k => ∫ y, uk k y * measureDensity μ (dyadicScale k) y ∂m) atTop
      (𝓝 (∫ y in ball q R, domainGreen (ball q R) x y * u y ∂μ)) := by
    have hdiffint : Tendsto (fun k => (∫ y, uk k y * measureDensity μ (dyadicScale k) y ∂m) -
        ∫ y, u y * measureDensity μ (dyadicScale k) y ∂m) atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      have hb : Tendsto (fun k => e k * ∫ y, measureDensity μ (dyadicScale k) y ∂m) atTop (𝓝 0) := by
        simpa using he0.mul hT2
      refine squeeze_zero (fun _ => norm_nonneg _) (fun k => ?_) hb
      rw [← integral_sub (hi₁ k) (hi₂ k)]
      refine (norm_integral_le_of_norm_le ((hdi k).const_mul (e k)) ?_).trans (le_of_eq (integral_const_mul _ _))
      filter_upwards [hmW] with y hy
      have hd0 := measureDensity_nonneg (μ := μ) hd1 (dyadicScale_ne_zero k) y
      rw [← sub_mul, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hd0]
      exact mul_le_mul_of_nonneg_right (he k y (hBsub hy)) hd0
    simpa using hdiffint.add hT1
  have hRight := (tendsto_const_nhds (x := ∫ ω, g (startAt x ω (pathExitTime (ball q R) (startAt x ω)).toNNReal)
      ∂euclideanWienerLaw d)).sub (hT3.const_mul c)
  have hlim := tendsto_nhds_unique (hLeft.congr heq) hRight
  have hgreen : ∫ y in ball q R, domainGreen (ball q R) x y * u y ∂μ =
      ∫ y in ball q R, ballGreen d q R x y * u y ∂μ := by
    refine setIntegral_congr_fun measurableSet_ball fun y hy => ?_
    simp only [domainGreen, exitPotential, integral_fundamentalSolution_exit_ball hd hR hx hy, ballGreen]
  rw [hlim, hgreen]
  ring

omit hD hDb hμ hR hg hgc in
/-- The measure `c μ` has the decay condition on the ball, for every larger exponent `δ'`. -/
theorem decayCondition_smul_ball {δ' : ℝ} (hδδ' : δ ≤ δ') (hδ'1 : δ' < 1) :
    DecayCondition (ball q R) (ENNReal.ofReal c • μ) δ' ((c + 1) * C) := by
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast (show 1 ≤ d by omega)
  have hC : 0 < C := h.2.2.1
  refine ⟨h.1.trans hδδ', hδ'1, by positivity, fun z hz r hr0 hr1 => ?_⟩
  have h1 := h.2.2.2 z (hBD (ball_subset_closedBall hz)) r hr0 hr1
  rw [Measure.smul_apply, smul_eq_mul]
  refine (mul_le_mul_right h1 _).trans ?_
  rw [← ENNReal.ofReal_mul hc]
  refine ENNReal.ofReal_le_ofReal ?_
  have hpow : r ^ ((d : ℝ) - δ) ≤ r ^ ((d : ℝ) - δ') :=
    Real.rpow_le_rpow_of_exponent_ge' hr0 hr1.le (by linarith) (by linarith)
  have hr' : 0 ≤ r ^ ((d : ℝ) - δ') := Real.rpow_nonneg hr0 _
  calc c * (C * r ^ ((d : ℝ) - δ)) ≤ c * (C * r ^ ((d : ℝ) - δ')) := by gcongr
    _ ≤ (c + 1) * C * r ^ ((d : ℝ) - δ') := by nlinarith [mul_nonneg hC.le hr']

/-- **Regularity** (Paper Lemma 9.10, Step 3): `u ∈ C^{1,1-δ'}_loc(B)`, for `δ ≤ δ'`, `0 < δ' < 1`. -/
theorem isC1HolderOn_feynmanKacValue {δ' : ℝ} (hδ'0 : 0 < δ') (hδ'1 : δ' < 1) (hδδ' : δ ≤ δ') :
    IsC1HolderOn (feynmanKacValue (measurePCAF μ D) c g (ball q R)) (ball q R) (1 - δ').toNNReal := by
  have hd1 : 1 ≤ d := by omega
  obtain ⟨hfin, -⟩ := h.setup hd1 hDb hμ
  have huc := continuous_feynmanKacValue hd hD hDb hμ h hc hR hBD hg hgc
  have hzero : HasLocalDecayBound (0 : Measure (Euc d)) (ball q R) δ' := fun K _ _ =>
    ⟨0, fun z r _ => by simp⟩
  refine isC1HolderOn_of_integral_eq_potential hd isOpen_ball huc.continuousOn (μ := ENNReal.ofReal c • μ)
    (ν₁ := 0) (ν₂ := 0) hδ'0 hδ'1
    (hasLocalDecayBound_of_decayCondition (decayCondition_smul_ball hd h hc hBD hδδ' hδ'1) hd1)
    hzero hzero fun φ hφ hφc hφB => ?_
  have hφ2 : ContDiff ℝ 2 φ := hφ.of_le (by simp)
  have := integral_feynmanKacValue_mul_neg_laplacian hd hD hDb hμ h hc hR hBD hg hgc hφ2 hφc hφB
  simp only [integral_zero_measure, sub_self]
  rw [integral_smul_measure, ENNReal.toReal_ofReal hc, smul_eq_mul]
  exact this

/-- **The weak form** in the sense of the frozen `IsWeakSolution`: `-Δu + c u μ = 0` in `B` (input (C1) of W4). -/
theorem isWeakSolution_feynmanKacValue :
    IsWeakSolution (ball q R) (ENNReal.ofReal c • μ) 0 0 (feynmanKacValue (measurePCAF μ D) c g (ball q R)) := by
  have hreg := isC1HolderOn_feynmanKacValue hd hD hDb hμ h hc hR hBD hg hgc (δ' := max δ (1 / 2))
    (lt_max_of_lt_right (by norm_num)) (max_lt h.2.1 (by norm_num)) (le_max_left _ _)
  intro φ hφ hφc hφB
  have hφ2 : ContDiff ℝ 2 φ := hφ.of_le (by simp)
  have hweak := integral_feynmanKacValue_mul_neg_laplacian hd hD hDb hμ h hc hR hBD hg hgc hφ2 hφc hφB
  have hparts := integral_mul_laplacian_eq_neg_integral_inner isOpen_ball hreg.1 hφ2 hφc hφB
  have hset : ∫ x in ball q R, inner ℝ (gradient (feynmanKacValue (measurePCAF μ D) c g (ball q R)) x) (gradient φ x) =
      ∫ x, inner ℝ (gradient (feynmanKacValue (measurePCAF μ D) c g (ball q R)) x) (gradient φ x) := by
    refine setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy => ?_
    rw [gradient_eq_zero_of_notMem_tsupport fun hmem => hy (hφB hmem), inner_zero_right]
  have hneg : ∫ y, feynmanKacValue (measurePCAF μ D) c g (ball q R) y * -Δ φ y =
      -∫ y, feynmanKacValue (measurePCAF μ D) c g (ball q R) y * Δ φ y := by
    simp only [mul_neg, integral_neg]
  rw [hset, integral_smul_measure, ENNReal.toReal_ofReal hc, smul_eq_mul]
  simp only [integral_zero_measure, sub_self]
  rw [hneg, hparts, neg_neg] at hweak
  exact hweak

end Ball

/-- The value `u` does not depend on the PCAF: for any PCAF `A` of `μ` on `D` and `x ∈ D`, `u_A(x) = u(x)`. -/
theorem feynmanKacValue_eq_of_isRevuzPCAF {A : BrownianPath d → ℝ≥0 → ℝ≥0} (hd : 2 ≤ d) (hD : IsOpen D)
    (hDb : Bornology.IsBounded D) (hμ : μ Dᶜ = 0) (h : DecayCondition D μ δ C) (hA : IsRevuzPCAF D μ A)
    (hx : x ∈ D) :
    feynmanKacValue A c g W x = feynmanKacValue (measurePCAF μ D) c g W x := by
  refine integral_congr_ae ?_
  filter_upwards [hA.ae_eq_measurePCAF hd hD hDb hμ h hx] with ω hω
  rw [hω]

end Limit

end ParameterizedWalk
