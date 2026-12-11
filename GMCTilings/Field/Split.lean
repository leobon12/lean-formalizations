import GMCTilings.Field.ConeInput
import GMCTilings.Cone.Spherical
import GMCTilings.GMC.Cov
import HigherDimLQGMetric.Sphere.PotCov

/-!
# The radial-spherical split (T1, Definition 1.C and Lemma 1.D)

Under the normalized LGF `μ = normLGFLaw d`, the radial path `t ↦ h_{e^{-t}}(0)` and the spherical part `sphericalPart h = h - radialPart h` are **independent**.
(`Cone/Spherical.lean` has the other parts of Lemma 1.D: the spherical law is a probability, its centred sphere averages vanish, and its dilation invariance;
`GMC/Cov.lean` has the covariance of `h` on all test functions, T3 Definition 4.A.)

The proof: everything lies in one Gaussian space. `h(φ) - ∫ φ(x) h_{|x|}(0) dx` is an a.s. limit of `h(φ) - Σ_j w_j h_{τ_j}(0)` (`tendsto_sum_gridCell`), so the pair of families is
jointly Gaussian; and `Cov(h_r(0), h(φ)) = ∫ φ A_r` with `A_r` radial, `Cov(h_r(0), h_ρ(0)) = A_r(ρ e)`, so the covariance vanishes.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal

namespace GMCTilings

open HigherDimLQGMetric
open HigherDimLFPP (Rd)

variable {d : ℕ}

/-- `h_{e^{-t}}(0) - h_1(0)`. -/
noncomputable def radV (t : ℝ) (f : DistRd d) : ℝ := sphereAvg f (Real.exp (-t)) 0 - sphereAvg f 1 0

/-- The joint family: the centred sphere averages and the pairings with all test functions. -/
noncomputable def baseProc : ℝ ⊕ TestRd d → DistRd d → ℝ := Sum.elim radV fun φ f => f φ

lemma measurable_sphereAvg_left' (r : ℝ) (z : Rd d) : Measurable fun f : DistRd d => sphereAvg f r z :=
  measurable_sphereAvg_left r z

lemma measurable_radV (t : ℝ) : Measurable (radV t : DistRd d → ℝ) :=
  (measurable_sphereAvg_left' _ _).sub (measurable_sphereAvg_left' _ _)

lemma measurable_baseProc (i : ℝ ⊕ TestRd d) : Measurable (baseProc i : DistRd d → ℝ) := by
  rcases i with t | φ
  · exact measurable_radV t
  · exact measurable_distOn_apply φ

/-- The index of the sphere difference. -/
noncomputable def spPair (t : ℝ) : SphPair d := ⟨((Real.exp (-t), 0), (1, 0)), Real.exp_pos _, one_pos⟩

section Base

variable (hd : 2 ≤ d)
include hd

lemma lgf_id : IsWholeSpaceLGF (id : DistRd d → DistRd d) (normLGFLaw d) := (normLGFLaw_spec d hd).2.1.1

lemma ae_sphereAvg_one : ∀ᵐ f ∂(normLGFLaw d), sphereAvg (f : DistRd d) 1 0 = 0 := (normLGFLaw_spec d hd).2.1.2

/-- The mean-zero approximation of the joint family. -/
private noncomputable def baseIdx (n : ℕ) : ℝ ⊕ TestRd d → SphPair d ⊕ TestRd0 d :=
  Sum.elim (fun t => Sum.inl (spPair t)) (fun φ => Sum.inr (covApprox (by omega) n φ))

/-- The approximating Gaussian process. -/
private noncomputable def baseApprox (n : ℕ) (i : ℝ ⊕ TestRd d) (f : DistRd d) : ℝ :=
  (Sum.elim (fun (q : SphPair d) (f : DistRd d) => sphereAvg f q.1.1.1 q.1.1.2 - sphereAvg f q.1.2.1 q.1.2.2)
    (fun (φ : TestRd0 d) (f : DistRd d) => f φ.1)) (baseIdx hd n i) f

private lemma isGaussianProcess_baseApprox (n : ℕ) :
    IsGaussianProcess (baseApprox hd n : ℝ ⊕ TestRd d → DistRd d → ℝ) (normLGFLaw d) :=
  ((lgf_id hd).isGaussianProcess_sphereAvg_sub hd).comp_right (baseIdx hd n)

private lemma integral_baseApprox (n : ℕ) (i : ℝ ⊕ TestRd d) :
    (normLGFLaw d)[baseApprox hd n i] = 0 := by
  rcases i with t | φ
  · exact ((lgf_id hd).hasGaussianLaw_sphereAvg_sub hd (Real.exp_pos _) one_pos 0 0).2
  · exact (lgf_id hd).centered _

private lemma tendsto_baseApprox (i : ℝ ⊕ TestRd d) :
    ∀ᵐ f ∂(normLGFLaw d), Tendsto (fun n => baseApprox hd n i f) atTop (𝓝 (baseProc i f)) := by
  rcases i with t | φ
  · exact ae_of_all _ fun f => tendsto_const_nhds
  · filter_upwards [(lgf_id hd).ae_tendsto_sphProc hd le_rfl one_pos (0 : Rd d), ae_sphereAvg_one hd] with f h1 h2
    simp only [id] at h1
    rw [sphProc_zero, h2] at h1
    have h3 := (tendsto_const_nhds (x := f φ)).sub (h1.const_mul (∫ x, φ x))
    simp only [mul_zero, sub_zero] at h3
    refine h3.congr fun n => ?_
    show f φ - (∫ x, φ x) * f (sphMol (approxScale n 0) 0 1) = f (φ - (∫ x, φ x) • covTau d n)
    simp only [map_sub, map_smul, smul_eq_mul]
    rfl

/-- **The joint family is a Gaussian process.** -/
theorem isGaussianProcess_baseProc : IsGaussianProcess (baseProc : ℝ ⊕ TestRd d → DistRd d → ℝ) (normLGFLaw d) :=
  have := (normLGFLaw_spec d hd).1
  LQGMetric.CircleAvgIndep.isGaussianProcess_of_ae_tendsto (Yn := baseApprox hd)
    (isGaussianProcess_baseApprox hd) (integral_baseApprox hd) measurable_baseProc (tendsto_baseApprox hd)

/-- The joint family is centered. -/
theorem integral_baseProc (i : ℝ ⊕ TestRd d) : ∫ f, baseProc i f ∂(normLGFLaw d) = 0 := by
  have := (normLGFLaw_spec d hd).1
  exact (LQGMetric.CircleAvgIndep.gaussian_of_ae_tendsto
    (Y := fun n => baseApprox hd n i) (fun n => (isGaussianProcess_baseApprox hd n).hasGaussianLaw_eval i)
    (fun n => integral_baseApprox hd n i) (measurable_baseProc i).aemeasurable (tendsto_baseApprox hd i)).2.1

lemma memLp_baseProc (i : ℝ ⊕ TestRd d) : MemLp (baseProc i : DistRd d → ℝ) 2 (normLGFLaw d) :=
  ((isGaussianProcess_baseProc hd).hasGaussianLaw_eval i).memLp_two

end Base

/-! ### The radial potentials -/

/-- `F_R(y) = ∫ -log|y - x| dσ_R(x)`. -/
noncomputable abbrev radF (R : ℝ) (y : Rd d) : ℝ := logPotM (sphMeas R 0) y

lemma radF_eq (hd : 2 ≤ d) {R : ℝ} (hR : 0 < R) (y : Rd d) : radF R y = -Real.log R + sphPot d (R⁻¹ • y) := by
  rw [radF, logPotM_sphMeas hd hR, sub_zero]

/-- `F_R` is radial. -/
lemma radF_eq_of_norm_eq (hd : 2 ≤ d) {R : ℝ} (hR : 0 < R) {y y' : Rd d} (h : ‖y‖ = ‖y'‖) :
    radF R y = radF R y' := by
  rw [radF_eq hd hR, radF_eq hd hR, sphPot_eq_of_norm_eq (by omega)]
  rw [norm_smul, norm_smul, h]

/-- The mutual energy of two centered spheres, as a value of the potential. -/
lemma logEnergy_sphMeas_eq_radF (hd : 2 ≤ d) (i : Fin d) {r R : ℝ} (hr : 0 < r) (hR : 0 < R) :
    logEnergy (sphMeas r (0 : Rd d)) (sphMeas R 0) = radF R (r • coordE i) := by
  have := isProbabilityMeasure_unitSphereProb (show 1 ≤ d by omega)
  rw [logEnergy_sphMeas hd hr hR, radF_eq hd hR]
  congr 1
  have : ∀ᵐ u ∂(unitSphereProb d), sphPot d (R⁻¹ • ((0 : Rd d) + r • u - 0)) = sphPot d (R⁻¹ • r • coordE i) := by
    filter_upwards [ae_unitSphereProb_norm_eq_one d] with u hu
    refine sphPot_eq_of_norm_eq (by omega) ?_
    simp only [zero_add, sub_zero, norm_smul, hu, norm_coordE]
  rw [integral_congr_ae this, integral_const, probReal_univ, one_smul]

/-- **`A_r(y)`**: the covariance kernel of `h_r(0) - h_1(0)`, with `e` the unit vector. -/
noncomputable def covKer (i : Fin d) (r : ℝ) (y : Rd d) : ℝ :=
  radF r y - radF 1 y - radF r (coordE i) + radF 1 (coordE i)

lemma covKer_eq_of_norm_eq (hd : 2 ≤ d) (i : Fin d) {r : ℝ} (hr : 0 < r) {y y' : Rd d} (h : ‖y‖ = ‖y'‖) :
    covKer i r y = covKer i r y' := by
  unfold covKer
  rw [radF_eq_of_norm_eq hd hr h, radF_eq_of_norm_eq hd one_pos h]

lemma continuous_covKer (hd : 2 ≤ d) (i : Fin d) {r : ℝ} (hr : 0 < r) : Continuous (covKer (d := d) i r) := by
  unfold covKer
  exact (((continuous_logPotM_sphMeas hd hr 0).sub (continuous_logPotM_sphMeas hd one_pos 0)).sub
    continuous_const).add continuous_const

/-- `Cov(h_r(0) - h_1(0), h_ρ(0) - h_1(0)) = A_r(ρ e)`. -/
theorem covariance_radV_radV (hd : 2 ≤ d) (i : Fin d) (t s : ℝ) :
    cov[radV t, radV s; normLGFLaw d] = covKer i (Real.exp (-t)) (Real.exp (-s) • coordE i) := by
  have h := (lgf_id hd).covariance_sphereAvg_sub hd (Real.exp_pos (-t)) one_pos (Real.exp_pos (-s)) one_pos
    (0 : Rd d) 0 0 0
  have hfin : ∀ r : ℝ, SFinite (sphMeas r (0 : Rd d)) := fun r => inferInstance
  simp only [id] at h
  have e : cov[radV t, radV s; normLGFLaw d] = HigherDimLFPP.logCov (sphMeas (Real.exp (-t)) (0 : Rd d))
      (sphMeas 1 0) (sphMeas (Real.exp (-s)) 0) (sphMeas 1 0) := h
  rw [e, logCov_eq_logEnergy]
  have e1 : ∀ {a b : ℝ}, 0 < a → 0 < b → logEnergy (sphMeas a (0 : Rd d)) (sphMeas b 0) = radF a (b • coordE i) := by
    intro a b ha hb
    rw [logEnergy_comm]
    exact logEnergy_sphMeas_eq_radF hd i hb ha
  rw [e1 (Real.exp_pos _) (Real.exp_pos _), e1 (Real.exp_pos _) one_pos, e1 one_pos (Real.exp_pos _),
    e1 one_pos one_pos, one_smul]
  unfold covKer
  ring

/-- `Cov(h_r(0) - h_1(0), h(ψ)) = ∫ ψ A_r`, for every test function `ψ`. -/
theorem covariance_radV_pair (hd : 2 ≤ d) (i : Fin d) (t : ℝ) (ψ : TestRd d) :
    cov[radV t, fun f : DistRd d => f ψ; normLGFLaw d] = ∫ y, ψ y * covKer i (Real.exp (-t)) y := by
  have hd1 : 1 ≤ d := by omega
  have := (normLGFLaw_spec d hd).1
  have hσ := isProbabilityMeasure_unitSphereProb hd1
  set r := Real.exp (-t) with hr
  have hr0 : 0 < r := Real.exp_pos _
  -- the limit of the covariances
  have hlim := LQGMetric.CircleAvgIndep.tendsto_covariance_of_ae_tendsto (Yn := baseApprox hd)
    (isGaussianProcess_baseApprox hd) (integral_baseApprox hd) measurable_baseProc (tendsto_baseApprox hd)
    (Sum.inl t) (Sum.inr ψ)
  have hDc : Continuous fun y : Rd d => radF r y - radF 1 y :=
    (continuous_logPotM_sphMeas hd hr0 0).sub (continuous_logPotM_sphMeas hd one_pos 0)
  -- the value of the approximating covariance
  have hval : ∀ n, cov[baseApprox hd n (Sum.inl t), baseApprox hd n (Sum.inr ψ); normLGFLaw d] =
      (∫ y, ψ y * (radF r y - radF 1 y)) -
        (∫ x, ψ x) * ∫ y, (radF r y - radF 1 y) * covTau d n y := fun n => by
    have h := (lgf_id hd).covariance_sphereAvg_sub_apply_eq_integral hd hr0 one_pos 0 0 (covApprox hd1 n ψ)
    refine h.trans ?_
    have hi1 := integrable_testOn_mul ψ hDc
    have hi2 := integrable_testOn_mul (covTau d n) hDc
    have : ∀ y, ((covApprox hd1 n ψ).1 : Rd d → ℝ) y * (logPotM (sphMeas r 0) y - logPotM (sphMeas 1 0) y) =
        ψ y * (radF r y - radF 1 y) - (∫ x, ψ x) * ((radF r y - radF 1 y) * covTau d n y) := fun y => by
      show (ψ - (∫ x, ψ x) • covTau d n) y * _ = _
      have e : (ψ - (∫ x, ψ x) • covTau d n) y = ψ y - (∫ x, ψ x) * covTau d n y := by simp [smul_eq_mul]
      rw [e]
      ring
    simp_rw [this]
    rw [integral_sub hi1 ((hi2.congr (ae_of_all _ fun y => mul_comm _ _)).const_mul _), integral_const_mul]
  -- the limit of the sphere mollifiers
  have hmol : Tendsto (fun n => ∫ y, (radF r y - radF 1 y) * covTau d n y) atTop
      (𝓝 (∫ u, (radF r u - radF 1 u) ∂(unitSphereProb d))) := by
    have := tendsto_integral_sphLaw hd1 hDc tendsto_covEps
    refine this.congr fun n => ?_
    rw [integral_mul_eq_integral_posM (covTau d n) (covTau_nonneg n), posM_covTau hd1]
  have hκ : ∫ u, (radF r u - radF 1 u) ∂(unitSphereProb d) = radF r (coordE i) - radF 1 (coordE i) := by
    have : ∀ᵐ u ∂(unitSphereProb d), radF r u - radF 1 u = radF r (coordE i) - radF 1 (coordE i) := by
      filter_upwards [ae_unitSphereProb_norm_eq_one d] with u hu
      have h1 : ‖u‖ = ‖coordE i‖ := by rw [hu, norm_coordE]
      rw [radF_eq_of_norm_eq hd hr0 h1, radF_eq_of_norm_eq hd one_pos h1]
    rw [integral_congr_ae this, integral_const, probReal_univ, one_smul]
  have hlim2 : Tendsto (fun n => cov[baseApprox hd n (Sum.inl t), baseApprox hd n (Sum.inr ψ); normLGFLaw d]) atTop
      (𝓝 ((∫ y, ψ y * (radF r y - radF 1 y)) - (∫ x, ψ x) * (radF r (coordE i) - radF 1 (coordE i)))) := by
    simp_rw [hval]
    rw [← hκ]
    exact tendsto_const_nhds.sub (hmol.const_mul _)
  have huniq := tendsto_nhds_unique hlim hlim2
  have e0 : cov[radV t, fun f : DistRd d => f ψ; normLGFLaw d] =
      cov[baseProc (Sum.inl t), baseProc (Sum.inr ψ); normLGFLaw d] := rfl
  rw [e0, huniq]
  have hi1 := integrable_testOn_mul ψ hDc
  have hi2 := integrable_testOn ψ
  have : ∀ y, ψ y * covKer i r y = ψ y * (radF r y - radF 1 y) -
      ψ y * (radF r (coordE i) - radF 1 (coordE i)) := fun y => by
    unfold covKer
    ring
  simp_rw [this]
  rw [integral_sub hi1 (hi2.mul_const _), integral_mul_const]

/-! ### The discretization of the radial part -/

/-- The weight of a shell. -/
noncomputable def spWeight (φ : TestRd d) (n j : ℕ) : ℝ := ∫ x in (fun x : Rd d => ‖x‖) ⁻¹' gridCell n j, φ x

/-- The time of a grid radius. -/
noncomputable def gridTime (n j : ℕ) : ℝ := -Real.log (gridPt n j)

lemma gridPt_pos (n j : ℕ) : 0 < gridPt n j := by
  unfold gridPt; positivity

lemma exp_neg_gridTime (n j : ℕ) : Real.exp (-gridTime n j) = gridPt n j := by
  rw [gridTime, neg_neg, Real.exp_log (gridPt_pos n j)]

/-- The approximation of `(radV, sphericalPart)`. -/
noncomputable def sphApprox (n : ℕ) : ℝ ⊕ TestRd d → DistRd d → ℝ :=
  Sum.elim radV fun φ f => f φ - ∑ j ∈ Finset.range ((n + 1) ^ 2), spWeight φ n j * radV (gridTime n j) f

/-- The limit family. -/
noncomputable def sphProc : ℝ ⊕ TestRd d → DistRd d → ℝ :=
  Sum.elim radV fun φ f => sphericalPart f φ

lemma measurable_sphProc (i : ℝ ⊕ TestRd d) : Measurable (sphProc i : DistRd d → ℝ) := by
  rcases i with t | φ
  · exact measurable_radV t
  · exact (measurable_distOn_apply φ).comp Cone.measurable_sphericalPart

lemma isGaussianProcess_sphApprox (hd : 2 ≤ d) (n : ℕ) :
    IsGaussianProcess (sphApprox n : ℝ ⊕ TestRd d → DistRd d → ℝ) (normLGFLaw d) := by
  let c : ℝ ⊕ TestRd d → ℕ → ℝ := fun a k => Sum.elim (fun _ => 1)
    (fun φ => Nat.casesOn k 1 (fun j => -spWeight φ n j)) a
  let g : ℝ ⊕ TestRd d → ℕ → ℝ ⊕ TestRd d := fun a k => Sum.elim (fun t => Sum.inl t)
    (fun φ => Nat.casesOn k (Sum.inr φ) (fun j => Sum.inl (gridTime n j))) a
  let s : ℝ ⊕ TestRd d → Finset ℕ := fun a => Sum.elim (fun _ => Finset.range 1)
    (fun _ => Finset.range ((n + 1) ^ 2 + 1)) a
  refine isGaussianProcess_finsetSum (isGaussianProcess_baseProc hd) s c g fun a f => ?_
  rcases a with t | φ
  · simp [s, c, g, sphApprox, baseProc]
  · show f φ - ∑ j ∈ Finset.range ((n + 1) ^ 2), spWeight φ n j * radV (gridTime n j) f =
      ∑ k ∈ Finset.range ((n + 1) ^ 2 + 1), c (Sum.inr φ) k * baseProc (g (Sum.inr φ) k) f
    rw [Finset.sum_range_succ']
    have e0 : c (Sum.inr φ) 0 * baseProc (g (Sum.inr φ) 0) f = f φ := by
      show (1 : ℝ) * f φ = f φ
      rw [one_mul]
    have e2 : ∑ j ∈ Finset.range ((n + 1) ^ 2), c (Sum.inr φ) (j + 1) * baseProc (g (Sum.inr φ) (j + 1)) f =
        -∑ j ∈ Finset.range ((n + 1) ^ 2), spWeight φ n j * radV (gridTime n j) f := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      show -spWeight φ n j * radV (gridTime n j) f = _
      ring
    rw [e2, e0]
    ring

lemma integral_sphApprox (hd : 2 ≤ d) (n : ℕ) (i : ℝ ⊕ TestRd d) : (normLGFLaw d)[sphApprox n i] = 0 := by
  have := (normLGFLaw_spec d hd).1
  have hL := memLp_baseProc (d := d) hd
  rcases i with t | φ
  · exact integral_baseProc hd (Sum.inl t)
  · show ∫ f : DistRd d, (f φ - ∑ j ∈ Finset.range ((n + 1) ^ 2), spWeight φ n j * radV (gridTime n j) f)
      ∂(normLGFLaw d) = 0
    have i1 : Integrable (fun f : DistRd d => f φ) (normLGFLaw d) := (hL (Sum.inr φ)).integrable one_le_two
    have i2 : ∀ j, Integrable (fun f : DistRd d => spWeight φ n j * radV (gridTime n j) f) (normLGFLaw d) :=
      fun j => ((hL (Sum.inl _)).integrable one_le_two).const_mul _
    rw [integral_sub i1 (integrable_finsetSum _ fun j _ => i2 j), integral_finsetSum _ fun j _ => i2 j]
    have e1 : ∫ f : DistRd d, f φ ∂(normLGFLaw d) = 0 := integral_baseProc hd (Sum.inr φ)
    have e2 : ∀ j, ∫ f : DistRd d, spWeight φ n j * radV (gridTime n j) f ∂(normLGFLaw d) = 0 := fun j => by
      rw [integral_const_mul]
      have : ∫ f : DistRd d, radV (gridTime n j) f ∂(normLGFLaw d) = 0 := integral_baseProc hd (Sum.inl _)
      rw [this, mul_zero]
    simp [e1, e2]

/-- `|log τ| ≤ |log s| + s`, for `0 < s ≤ τ ≤ s + 1`. -/
lemma abs_log_le_of_le {s τ : ℝ} (hs : 0 < s) (h1 : s ≤ τ) (h2 : τ ≤ s + 1) : |Real.log τ| ≤ |Real.log s| + s := by
  have hτ : 0 < τ := by linarith
  rcases le_total τ 1 with h | h
  · rw [abs_of_nonpos (Real.log_nonpos hτ.le h)]
    have h3 : Real.log s ≤ Real.log τ := Real.log_le_log hs h1
    have h4 := neg_le_abs (Real.log s)
    linarith
  · rw [abs_of_nonneg (Real.log_nonneg h)]
    have := Real.log_le_sub_one_of_pos hτ
    have h4 := abs_nonneg (Real.log s)
    linarith

/-- The pathwise limit, for a regular field with sublinear radial path. -/
theorem tendsto_sphApprox_path (hd : 2 ≤ d) (φ : TestRd d) {f : DistRd d} (hreg : Cone.IsRegularField f)
    (h1 : sphereAvg f 1 0 = 0) (hsub : Cone.IsSublinear (radialPath f)) :
    Tendsto (fun n => f φ - ∑ j ∈ Finset.range ((n + 1) ^ 2), spWeight φ n j * radV (gridTime n j) f) atTop
      (𝓝 (sphericalPart f φ)) := by
  have hd1 : 1 ≤ d := by omega
  have : Nonempty (Fin d) := ⟨⟨0, hd1⟩⟩
  set S := radialPath f with hS
  have hSe : ∀ {s : ℝ}, 0 < s → S (-Real.log s) = sphereAvg f s 0 := fun {s} hs => by
    rw [hS, Cone.radialPath_apply hreg.continuous, radialProfile, neg_neg, Real.exp_log hs]
  -- the radial part
  have hLoc : LocallyIntegrable (fun x : Rd d => sphereAvg f ‖x‖ 0) volume := by
    refine (Cone.locallyIntegrable_radialFun hd1 0 hsub).congr ?_
    filter_upwards [Measure.ae_ne (volume : Measure (Rd d)) 0] with x hx
    have hpos : 0 < ‖x‖ := norm_pos_iff.2 hx
    simp only [Cone.radialValue, zero_mul, sub_zero]
    exact hSe hpos
  have hrad : radialPart f φ = ∫ x, φ x * sphereAvg f ‖x‖ 0 := by
    rw [radialPart, Distribution.ofFun_apply (Cone.locallyIntegrableOn_top_iff.2 hLoc)]
    rfl
  have hsph : sphericalPart f φ = f φ - ∫ x, φ x * sphereAvg f ‖x‖ 0 := by
    rw [sphericalPart, ← hrad]
    rfl
  rw [hsph]
  refine tendsto_const_nhds.sub ?_
  -- the discretization
  obtain ⟨M, D, hφ⟩ := exists_isBddSupp_testOn φ
  obtain ⟨C, hC⟩ := hsub 1 one_pos
  have hlog := markov_locallyIntegrable_log_norm (d := d) hd1
  have hG : Integrable (fun x : Rd d => φ x * (|Real.log ‖x‖| + (D + |C|))) := by
    have hlogabs : LocallyIntegrable (fun x : Rd d => |Real.log ‖x‖|) volume :=
      (locallyIntegrable_iff).2 fun K hK => (hlog.integrableOn_isCompact hK).abs
    have i1 : Integrable (fun x : Rd d => φ x • |Real.log ‖x‖|) :=
      LocallyIntegrable.integrable_smul_left_of_hasCompactSupport hlogabs φ.continuous φ.hasCompactSupport
    have i2 := (integrable_testOn φ).mul_const (D + |C|)
    refine (i1.add i2).congr (ae_of_all _ fun x => ?_)
    simp only [Pi.add_apply, smul_eq_mul]
    ring
  have hFc : ContinuousOn (fun s => sphereAvg f s 0) (Ioi 0) := by
    have hlogc : ContinuousOn (fun s : ℝ => -Real.log s) (Ioi 0) :=
      (Real.continuousOn_log.mono fun _ hs => ne_of_gt hs).neg
    refine (S.continuous.comp_continuousOn hlogc).congr fun s hs => ?_
    exact (hSe hs).symm
  have key := tendsto_sum_gridCell (μ := (volume : Measure (Rd d))) (w := fun x => φ x) (r := fun x => ‖x‖)
    (G := fun x => |Real.log ‖x‖| + (D + |C|)) (F := fun s => sphereAvg f s 0)
    continuous_norm.measurable
    (by filter_upwards [Measure.ae_ne (volume : Measure (Rd d)) 0] with x hx using norm_pos_iff.2 hx)
    hFc (integrable_testOn φ) hG
    (by
      filter_upwards [Measure.ae_ne (volume : Measure (Rd d)) 0] with x hx hφx τ h3 h4
      have hpos : 0 < ‖x‖ := norm_pos_iff.2 hx
      have hτ : 0 < τ := by linarith
      have hxD : ‖x‖ ≤ D := by
        by_contra hcon
        exact hφx (hφ.eq_zero x (not_le.1 hcon))
      rw [← hSe hτ]
      have h5 := hC (-Real.log τ)
      rw [abs_neg, one_mul] at h5
      have h6 := abs_log_le_of_le hpos h3 h4
      have h7 := le_abs_self C
      linarith)
  refine key.congr fun n => Finset.sum_congr rfl fun j _ => ?_
  show _ = spWeight φ n j * (sphereAvg f (Real.exp (-gridTime n j)) 0 - sphereAvg f 1 0)
  rw [exp_neg_gridTime, h1, sub_zero]
  rfl

/-- The almost sure good event. -/
theorem ae_good (hd : 3 ≤ d) : ∀ᵐ f ∂(normLGFLaw d),
    Cone.IsRegularField (f : DistRd d) ∧ sphereAvg f 1 0 = 0 ∧ Cone.IsSublinear (radialPath f) := by
  have h3 : ∀ᵐ f ∂(normLGFLaw d), Cone.IsSublinear (radialPath (f : DistRd d)) :=
    ae_of_ae_map (Cone.aemeasurable_radialPath (by omega)) (radialInput_lgfRadialLaw hd).sublinear
  filter_upwards [Cone.ae_isRegularField_normLGFLaw (d := d) (by omega), ae_sphereAvg_one (d := d) (by omega), h3]
    with f a b c using ⟨a, b, c⟩

theorem ae_tendsto_sphApprox (hd : 3 ≤ d) (i : ℝ ⊕ TestRd d) :
    ∀ᵐ f ∂(normLGFLaw d), Tendsto (fun n => sphApprox n i f) atTop (𝓝 (sphProc i f)) := by
  rcases i with t | φ
  · exact ae_of_all _ fun f => tendsto_const_nhds
  · filter_upwards [ae_good hd] with f ⟨a, b, c⟩ using tendsto_sphApprox_path (by omega) φ a b c

/-- **`H_sph(φ) = H(φ) - ∫ φ(x) H_{|x|}(0) dx`**, for all `φ`, on the almost sure good event (T1 Lemma 1.D, first assertion, with `H(φ̄)` written as the radial integral). -/
theorem ae_sphericalPart_apply (hd : 3 ≤ d) : ∀ᵐ f ∂(normLGFLaw d), ∀ φ : TestRd d,
    sphericalPart (f : DistRd d) φ = f φ - ∫ x, φ x * sphereAvg f ‖x‖ 0 := by
  have hd1 : 1 ≤ d := by omega
  have : Nonempty (Fin d) := ⟨⟨0, hd1⟩⟩
  filter_upwards [ae_good hd] with f hgood φ
  obtain ⟨a, -, c⟩ := hgood
  set S := radialPath f with hS
  have hSe : ∀ {s : ℝ}, 0 < s → S (-Real.log s) = sphereAvg f s 0 := fun {s} hs => by
    rw [hS, Cone.radialPath_apply a.continuous, radialProfile, neg_neg, Real.exp_log hs]
  have hLoc : LocallyIntegrable (fun x : Rd d => sphereAvg f ‖x‖ 0) volume := by
    refine (Cone.locallyIntegrable_radialFun hd1 0 c).congr ?_
    filter_upwards [Measure.ae_ne (volume : Measure (Rd d)) 0] with x hx
    have hpos : 0 < ‖x‖ := norm_pos_iff.2 hx
    simp only [Cone.radialValue, zero_mul, sub_zero]
    exact hSe hpos
  have hrad : radialPart f φ = ∫ x, φ x * sphereAvg f ‖x‖ 0 := by
    rw [radialPart, Distribution.ofFun_apply (Cone.locallyIntegrableOn_top_iff.2 hLoc)]
    rfl
  rw [sphericalPart, ← hrad]
  rfl

/-- **`(radV, sphericalPart)` is a Gaussian process.** -/
theorem isGaussianProcess_sphProc (hd : 3 ≤ d) :
    IsGaussianProcess (sphProc : ℝ ⊕ TestRd d → DistRd d → ℝ) (normLGFLaw d) :=
  have := (normLGFLaw_spec d (by omega)).1
  LQGMetric.CircleAvgIndep.isGaussianProcess_of_ae_tendsto (Yn := sphApprox)
    (isGaussianProcess_sphApprox (by omega)) (integral_sphApprox (by omega)) measurable_sphProc
    (ae_tendsto_sphApprox hd)

/-- The spherical part is a Gaussian process (T1 Definition 1.C(d)). -/
theorem isGaussianProcess_sphericalPart (hd : 3 ≤ d) :
    IsGaussianProcess (fun (φ : TestRd d) (f : DistRd d) => sphericalPart f φ) (normLGFLaw d) :=
  (isGaussianProcess_sphProc hd).comp_right Sum.inr

/-- The spherical part is centered (T1 Definition 1.C(d)). -/
theorem integral_sphericalPart (hd : 3 ≤ d) (φ : TestRd d) : ∫ f, sphericalPart (f : DistRd d) φ ∂(normLGFLaw d) = 0 := by
  have hd2 : 2 ≤ d := by omega
  have := (normLGFLaw_spec d hd2).1
  exact (LQGMetric.CircleAvgIndep.gaussian_of_ae_tendsto (Y := fun n => sphApprox n (Sum.inr φ))
    (fun n => (isGaussianProcess_sphApprox hd2 n).hasGaussianLaw_eval _) (fun n => integral_sphApprox hd2 n _)
    (measurable_sphProc (Sum.inr φ)).aemeasurable (ae_tendsto_sphApprox hd (Sum.inr φ))).2.1

/-- **The cross covariances vanish.** -/
theorem covariance_radV_sphericalPart (hd : 3 ≤ d) (t : ℝ) (φ : TestRd d) :
    cov[radV t, fun f : DistRd d => sphericalPart f φ; normLGFLaw d] = 0 := by
  have hd2 : 2 ≤ d := by omega
  have hd1 : 1 ≤ d := by omega
  have := (normLGFLaw_spec d hd2).1
  have : Nonempty (Fin d) := ⟨⟨0, hd1⟩⟩
  let i : Fin d := ⟨0, hd1⟩
  set r := Real.exp (-t) with hr
  have hr0 : 0 < r := Real.exp_pos _
  have hL := memLp_baseProc (d := d) hd2
  have hlim := LQGMetric.CircleAvgIndep.tendsto_covariance_of_ae_tendsto (Yn := sphApprox)
    (isGaussianProcess_sphApprox hd2) (integral_sphApprox hd2) measurable_sphProc (ae_tendsto_sphApprox hd)
    (Sum.inl t) (Sum.inr φ)
  -- the value of the approximating covariance
  have hval : ∀ n, cov[sphApprox n (Sum.inl t), sphApprox n (Sum.inr φ); normLGFLaw d] =
      (∫ y, φ y * covKer i r y) - ∑ j ∈ Finset.range ((n + 1) ^ 2), spWeight φ n j * covKer i r (gridPt n j • coordE i) := fun n => by
    show cov[radV t, fun f : DistRd d => f φ - ∑ j ∈ Finset.range ((n + 1) ^ 2), spWeight φ n j * radV (gridTime n j) f;
      normLGFLaw d] = _
    have hX : ∀ j ∈ Finset.range ((n + 1) ^ 2), MemLp (fun f : DistRd d => spWeight φ n j * radV (gridTime n j) f) 2
        (normLGFLaw d) := fun j _ => (hL (Sum.inl _)).const_mul _
    have hsumL : MemLp (fun f : DistRd d => ∑ j ∈ Finset.range ((n + 1) ^ 2), spWeight φ n j * radV (gridTime n j) f) 2
        (normLGFLaw d) := by
      have e : (fun f : DistRd d => ∑ j ∈ Finset.range ((n + 1) ^ 2), spWeight φ n j * radV (gridTime n j) f) =
          ∑ j ∈ Finset.range ((n + 1) ^ 2), fun f : DistRd d => spWeight φ n j * radV (gridTime n j) f := by
        funext f
        simp [Finset.sum_apply]
      rw [e]
      exact memLp_finsetSum' _ hX
    have h1 : MemLp (radV t : DistRd d → ℝ) 2 (normLGFLaw d) := hL (Sum.inl t)
    have h2 : MemLp (fun f : DistRd d => f φ) 2 (normLGFLaw d) := hL (Sum.inr φ)
    rw [covariance_fun_sub_right h1 h2 hsumL, covariance_radV_pair hd2 i t φ,
      covariance_fun_sum_right' hX h1]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [covariance_const_mul_right, covariance_radV_radV hd2 i, exp_neg_gridTime]
  -- the limit of the sum
  obtain ⟨M, D, hφ⟩ := exists_isBddSupp_testOn φ
  have hFc : Continuous fun s : ℝ => covKer i r (s • coordE i) :=
    (continuous_covKer hd2 i hr0).comp (by fun_prop)
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc (0 : ℝ) (D + 1)) hFc.continuousOn
  have key := tendsto_sum_gridCell (μ := (volume : Measure (Rd d))) (w := fun x => φ x) (r := fun x => ‖x‖)
    (G := fun _ => C) (F := fun s => covKer i r (s • coordE i)) continuous_norm.measurable
    (by filter_upwards [Measure.ae_ne (volume : Measure (Rd d)) 0] with x hx using norm_pos_iff.2 hx)
    hFc.continuousOn (integrable_testOn φ) ((integrable_testOn φ).mul_const C)
    (ae_of_all _ fun x hφx τ h3 h4 => by
      have hxD : ‖x‖ ≤ D := by
        by_contra hcon
        exact hφx (hφ.eq_zero x (not_le.1 hcon))
      have := hC τ ⟨(norm_nonneg x).trans h3, by linarith⟩
      rwa [Real.norm_eq_abs] at this)
  have hinteg : ∫ x, φ x * covKer i r (‖x‖ • coordE i) = ∫ y, φ y * covKer i r y := by
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    show φ x * _ = _
    rw [covKer_eq_of_norm_eq hd2 i hr0 (y := ‖x‖ • coordE i) (y' := x)
      (by rw [norm_smul_coordE (norm_nonneg x)])]
  rw [hinteg] at key
  have hlim2 : Tendsto (fun n => cov[sphApprox n (Sum.inl t), sphApprox n (Sum.inr φ); normLGFLaw d]) atTop (𝓝 0) := by
    simp_rw [hval]
    have := (tendsto_const_nhds (x := ∫ y, φ y * covKer i r y)).sub key
    rw [sub_self] at this
    refine this.congr fun n => ?_
    congr 1
  have e0 : cov[radV t, fun f : DistRd d => sphericalPart f φ; normLGFLaw d] =
      cov[sphProc (Sum.inl t), sphProc (Sum.inr φ); normLGFLaw d] := rfl
  rw [e0]
  exact tendsto_nhds_unique hlim hlim2

/-- **T1 Lemma 1.D, independence**: the radial path and the spherical part of the normalized LGF are independent. -/
theorem indepFun_radialPath_sphericalPart (hd : 3 ≤ d) :
    IndepFun (radialPath : DistRd d → C(ℝ, ℝ)) (sphericalPart : DistRd d → DistRd d) (normLGFLaw d) := by
  have hd2 : 2 ≤ d := by omega
  -- the independence of the two families of coordinates
  have hG := isGaussianProcess_sphProc (d := d) hd
  have hind : IndepFun (fun (f : DistRd d) (t : ℝ) => radV t f)
      (fun (f : DistRd d) (φ : TestRd d) => sphericalPart f φ) (normLGFLaw d) :=
    IsGaussianProcess.indepFun_of_covariance_eq_zero (X := fun t f => radV t f)
      (Y := fun (φ : TestRd d) f => sphericalPart f φ) hG
      (fun t => (measurable_radV t).aemeasurable)
      (fun φ => ((measurable_distOn_apply φ).comp Cone.measurable_sphericalPart).aemeasurable)
      (fun t φ => covariance_radV_sphericalPart hd t φ)
  -- the measurable version of the radial path
  obtain ⟨Y, hYm, hY⟩ := lgf_exists_radial_version (d := d) hd2 (lgf_id hd2)
  have hYcoord : (fun (f : DistRd d) (t : ℝ) => radV t f) =ᵐ[normLGFLaw d] fun f t => Y f t := by
    filter_upwards [hY, ae_sphereAvg_one (d := d) hd2] with f hf h1
    funext t
    have h1' : sphereAvg f 1 0 = 0 := h1
    show sphereAvg f (Real.exp (-t)) 0 - sphereAvg f 1 0 = Y f t
    rw [h1', sub_zero]
    exact (hf.1 t).symm
  have hind2 := hind.congr hYcoord (Filter.EventuallyEq.refl _ _)
  -- from coordinates to the two spaces
  have hle1 : MeasurableSpace.comap Y inferInstance ≤
      MeasurableSpace.comap (fun (f : DistRd d) (t : ℝ) => Y f t) MeasurableSpace.pi := by
    have hmeas : (ContinuousMap.measurableSpace : MeasurableSpace C(ℝ, ℝ)) ≤
        MeasurableSpace.comap (fun (g : C(ℝ, ℝ)) (t : ℝ) => g t) MeasurableSpace.pi := by
      show borel C(ℝ, ℝ) ≤ _
      rw [ContinuousMap.borel_eq_iSup_comap_eval]
      refine iSup_le fun t => ?_
      rw [← BorelSpace.measurable_eq (α := ℝ), ← measurable_iff_comap_le]
      exact (measurable_pi_apply t).comp (comap_measurable _)
    calc MeasurableSpace.comap Y inferInstance
        ≤ MeasurableSpace.comap Y (MeasurableSpace.comap (fun (g : C(ℝ, ℝ)) (t : ℝ) => g t) MeasurableSpace.pi) :=
          MeasurableSpace.comap_mono hmeas
      _ = _ := by rw [MeasurableSpace.comap_comp]; rfl
  have hle2 : MeasurableSpace.comap (sphericalPart : DistRd d → DistRd d) inferInstance ≤
      MeasurableSpace.comap (fun (f : DistRd d) (φ : TestRd d) => sphericalPart f φ) MeasurableSpace.pi := by
    show MeasurableSpace.comap sphericalPart (MeasurableSpace.comap _ MeasurableSpace.pi) ≤ _
    rw [MeasurableSpace.comap_comp]
    exact le_rfl
  have hind3 : IndepFun Y sphericalPart (normLGFLaw d) :=
    indep_of_indep_of_le_left (indep_of_indep_of_le_right hind2 hle2) hle1
  exact hind3.congr (by filter_upwards [hY] with f hf using hf.2.symm) (Filter.EventuallyEq.refl _ _)

/-- **T1 Lemma 1.D, the vanishing of the sphere averages** of the spherical part around `0`, at every radius at once, almost surely. -/
theorem ae_tendsto_sphereAvgSeq_sphericalPart (hd : 3 ≤ d) :
    ∀ᵐ f ∂(normLGFLaw d), ∀ r : ℝ, 0 < r → Tendsto (sphereAvgSeq (sphericalPart (f : DistRd d)) r 0) atTop (𝓝 0) := by
  filter_upwards [ae_good hd] with f hgood r hr
  exact Cone.tendsto_sphereAvgSeq_sphericalPart (by omega) hgood.1 hgood.2.2 hr

/-- **T1 Lemma 1.D**: `(H_sph)_s(0) = 0` for every `s > 0` at once, almost surely. -/
theorem ae_sphereAvg_sphericalPart (hd : 3 ≤ d) :
    ∀ᵐ f ∂(normLGFLaw d), ∀ s : ℝ, 0 < s → sphereAvg (sphericalPart (f : DistRd d)) s 0 = 0 := by
  filter_upwards [ae_tendsto_sphereAvgSeq_sphericalPart hd] with f hf s hs
  exact sphereAvg_eq_of_tendsto (hf s hs)

/-- **T1 Lemma 1.D, the dilation invariance** of the spherical law, for every `r > 0`. -/
theorem map_affineComp_sphericalLaw_field (hd : 3 ≤ d) {r : ℝ} (hr : 0 < r) :
    (sphericalLaw d).map (affineComp r 0) = sphericalLaw d :=
  Cone.map_affineComp_sphericalLaw (by omega) (radialInput_lgfRadialLaw hd).sublinear hr

/-- **T1 (1.a)**: `Var H_r(z) = log(1/r) + 2 c_d - 2 ∫ F₁(z + r u) dσ(u)`, i.e. `log(1/r) + 2 ℓ_r(z) - 2 c₀`, with `ℓ = -F₁`, `c₀ = -c_d`. -/
theorem variance_sphereAvg_normLGF (hd : 2 ≤ d) {r : ℝ} (hr : 0 < r) (z : Rd d) :
    Var[fun f : DistRd d => sphereAvg f r z; normLGFLaw d] =
      Real.log (1 / r) + 2 * sphEnergy d - 2 * ∫ u, sphPot d (z + r • u) ∂(unitSphereProb d) := by
  have h := (lgf_id hd).variance_sphereAvg_sub_eq hd hr one_pos z 0
  simp only [id, inv_one, one_smul, sub_zero] at h
  rw [← h]
  refine variance_congr ?_
  filter_upwards [ae_sphereAvg_one hd] with f hf
  have hf' : sphereAvg f 1 0 = 0 := hf
  rw [hf', sub_zero]

/-- The law of the pair: the product of `lgfRadialLaw d` and `sphericalLaw d` (T1 Lemma 1.D). -/
theorem map_radialPath_sphericalPart_eq_prod (hd : 3 ≤ d) :
    (normLGFLaw d).map (fun f : DistRd d => (radialPath f, sphericalPart f)) =
      (lgfRadialLaw d).prod (sphericalLaw d) := by
  have := (normLGFLaw_spec d (by omega)).1
  exact (indepFun_iff_map_prod_eq_prod_map_map (Cone.aemeasurable_radialPath (by omega))
    Cone.measurable_sphericalPart.aemeasurable).1 (indepFun_radialPath_sphericalPart hd)

end GMCTilings
