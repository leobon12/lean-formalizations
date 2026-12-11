import LBMHigherDim.Cone.RadialTwo
import GMCTilings.Field.Split
import Mathlib

/-!
# The radial-spherical split for every `d ≥ 2` (blueprint L5, Lemma L5.15(b), Remark L4.2; GMCTilings T1 Lemma 1.D)

GMCTilings proves that the radial path and the spherical part of the normalized LGF are independent for `d ≥ 3`
(`indepFun_radialPath_sphericalPart`). Its proof uses `3 ≤ d` only through the sublinearity of the radial path
(`radialInput_lgfRadialLaw`); with `radialInput_lgfRadialLaw'` (every `d ≥ 2`) the same proof runs for `d = 2`. The proofs below are
GMCTilings' (Field/Split.lean, `ae_good` … `map_radialPath_sphericalPart_eq_prod`), replayed with `2 ≤ d`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal

namespace LBMHigherDim

open GMCTilings HigherDimLQGMetric
open HigherDimLFPP (Rd)

variable {d : ℕ}

/-- The almost sure good event (GMCTilings `ae_good`, every `d ≥ 2`). -/
theorem ae_good_two_le (hd : 2 ≤ d) : ∀ᵐ f ∂(normLGFLaw d),
    Cone.IsRegularField (f : DistRd d) ∧ sphereAvg f 1 0 = 0 ∧ Cone.IsSublinear (radialPath f) := by
  have h3 : ∀ᵐ f ∂(normLGFLaw d), Cone.IsSublinear (radialPath (f : DistRd d)) :=
    ae_of_ae_map (Cone.aemeasurable_radialPath hd) (radialInput_lgfRadialLaw' hd).sublinear
  filter_upwards [Cone.ae_isRegularField_normLGFLaw (d := d) hd, ae_sphereAvg_one (d := d) hd, h3]
    with f a b c using ⟨a, b, c⟩

theorem ae_tendsto_sphApprox_two_le (hd : 2 ≤ d) (i : ℝ ⊕ TestRd d) :
    ∀ᵐ f ∂(normLGFLaw d), Tendsto (fun n => sphApprox n i f) atTop (𝓝 (sphProc i f)) := by
  rcases i with t | φ
  · exact ae_of_all _ fun f => tendsto_const_nhds
  · filter_upwards [ae_good_two_le hd] with f ⟨a, b, c⟩ using tendsto_sphApprox_path hd φ a b c

/-- `(radV, sphericalPart)` is a Gaussian process (every `d ≥ 2`). -/
theorem isGaussianProcess_sphProc_two_le (hd : 2 ≤ d) :
    IsGaussianProcess (sphProc : ℝ ⊕ TestRd d → DistRd d → ℝ) (normLGFLaw d) :=
  have := (normLGFLaw_spec d hd).1
  LQGMetric.CircleAvgIndep.isGaussianProcess_of_ae_tendsto (Yn := sphApprox)
    (isGaussianProcess_sphApprox hd) (integral_sphApprox hd) measurable_sphProc
    (ae_tendsto_sphApprox_two_le hd)

/-- **The cross covariances vanish.** -/
theorem covariance_radV_sphericalPart_two_le (hd : 2 ≤ d) (t : ℝ) (φ : TestRd d) :
    cov[radV t, fun f : DistRd d => sphericalPart f φ; normLGFLaw d] = 0 := by
  have hd2 : 2 ≤ d := hd
  have hd1 : 1 ≤ d := by omega
  have := (normLGFLaw_spec d hd2).1
  have : Nonempty (Fin d) := ⟨⟨0, hd1⟩⟩
  let i : Fin d := ⟨0, hd1⟩
  set r := Real.exp (-t) with hr
  have hr0 : 0 < r := Real.exp_pos _
  have hL := memLp_baseProc (d := d) hd2
  have hlim := LQGMetric.CircleAvgIndep.tendsto_covariance_of_ae_tendsto (Yn := sphApprox)
    (isGaussianProcess_sphApprox hd2) (integral_sphApprox hd2) measurable_sphProc (ae_tendsto_sphApprox_two_le hd)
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
theorem indepFun_radialPath_sphericalPart_two_le (hd : 2 ≤ d) :
    IndepFun (radialPath : DistRd d → C(ℝ, ℝ)) (sphericalPart : DistRd d → DistRd d) (normLGFLaw d) := by
  have hd2 : 2 ≤ d := hd
  -- the independence of the two families of coordinates
  have hG := isGaussianProcess_sphProc_two_le (d := d) hd
  have hind : IndepFun (fun (f : DistRd d) (t : ℝ) => radV t f)
      (fun (f : DistRd d) (φ : TestRd d) => sphericalPart f φ) (normLGFLaw d) :=
    IsGaussianProcess.indepFun_of_covariance_eq_zero (X := fun t f => radV t f)
      (Y := fun (φ : TestRd d) f => sphericalPart f φ) hG
      (fun t => (measurable_radV t).aemeasurable)
      (fun φ => ((measurable_distOn_apply φ).comp Cone.measurable_sphericalPart).aemeasurable)
      (fun t φ => covariance_radV_sphericalPart_two_le hd t φ)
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


/-- The law of the pair (radial path, spherical part) of the normalized LGF: the product `lgfRadialLaw d ⊗ sphericalLaw d`
(GMCTilings `map_radialPath_sphericalPart_eq_prod`, every `d ≥ 2`). -/
theorem map_radialPath_sphericalPart_eq_prod_two_le (hd : 2 ≤ d) :
    (normLGFLaw d).map (fun f : DistRd d => (radialPath f, sphericalPart f)) =
      (lgfRadialLaw d).prod (sphericalLaw d) := by
  have := (normLGFLaw_spec d hd).1
  exact (indepFun_iff_map_prod_eq_prod_map_map (Cone.aemeasurable_radialPath hd)
    Cone.measurable_sphericalPart.aemeasurable).1 (indepFun_radialPath_sphericalPart_two_le hd)

end LBMHigherDim
