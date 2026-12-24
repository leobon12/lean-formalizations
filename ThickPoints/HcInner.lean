import ThickPoints.HcDefs

/-!
# Inner products of the band vectors `1_{a<u<b} u^r φ((x-y)/u)`

* `inner_bandLp`: two vectors of the same band at the same point, `∫_a^b u^{r+s+d} du ∫ φψ`
* `inner_bandLp_shift`: stationarity, for any two bands
* `inner_bandLp_disjoint`: disjoint bands are orthogonal
* `bandVec_eq_bandLp`, `gradVec_eq_bandLp`: the vectors of step H2 are of this form; `gradVec_eq_fderiv`: `κ` is the derivative of `k`
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter
open HigherDimLFPP (Rd WN IsLFPPKernel bandVec)
open NonposCharge.Proofs
open scoped RealInnerProductSpace

namespace ThickPoints.Hc

variable {d : ℕ} {a b r a' b' s : ℝ} {φ ψ : Rd d → ℝ} {K : Rd d → ℝ}

theorem isBump (hK : IsLFPPKernel K) : IsBump K := ⟨hK.contDiff, hK.hasCompactSupport⟩

theorem bandVec_eq_bandLp (hK : IsLFPPKernel K) (ha : 0 < a) (b : ℝ) :
    bandVec K a b = bandLp ha b (-((d : ℝ) + 1) / 2) (isBump hK) := by
  funext x
  rw [HigherDimLFPP.bandVec_eq_toLp hK ha]
  rfl

theorem contDiff_bandVec (hK : IsLFPPKernel K) (ha : 0 < a) (b : ℝ) : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (bandVec K a b) := by
  rw [bandVec_eq_bandLp hK ha]; exact contDiff_bandLp _ _ _ _

/-- The class of `gradKernel` is the vector `1_{a<u<b} u^{r-1} (∂_t K)((x-y)/u)`, `r = -(d+1)/2`. -/
theorem gradKernel_eq (K : Rd d → ℝ) (ha : 0 < a) (b : ℝ) (x t : Rd d) :
    gradKernel K a b x t = bandFun a b (-((d : ℝ) + 1) / 2 - 1) (fun y => fderiv ℝ K y t) x := by
  funext p
  by_cases hp : p.1 ∈ Ioo a b
  · rw [gradKernel, bandFun, indicator_of_mem hp, indicator_of_mem hp, HigherDimLFPP.scaleKernel, Real.rpow_sub_one (ha.trans hp.1).ne', Hb.dK]
    ring
  · rw [gradKernel, bandFun, indicator_of_notMem hp, indicator_of_notMem hp]

theorem gradVec_eq_bandLp (hK : IsLFPPKernel K) (ha : 0 < a) (b : ℝ) (x t : Rd d) :
    gradVec K a b x t = bandLp ha b (-((d : ℝ) + 1) / 2 - 1) ((isBump hK).dir t) x := by
  have h : MemLp (gradKernel K a b x t) 2 volume := by
    rw [gradKernel_eq K ha]; exact memLp_bandFun ha b _ ((isBump hK).dir t) x
  rw [gradVec, dif_pos h, bandLp]
  exact (MemLp.toLp_eq_toLp_iff _ _).2 (Eventually.of_forall fun p => congrFun (gradKernel_eq K ha b x t) p)

/-- **`gradVec` is the derivative of `x ↦ bandVec K a b x`.** -/
theorem gradVec_eq_fderiv (hK : IsLFPPKernel K) (ha : 0 < a) (b : ℝ) (x t : Rd d) :
    gradVec K a b x t = fderiv ℝ (bandVec K a b) x t := by
  rw [gradVec_eq_bandLp hK ha, bandVec_eq_bandLp hK ha, ← fderiv_bandLp ha b _ (isBump hK) t]

theorem coeFn_gradVec (hK : IsLFPPKernel K) (ha : 0 < a) (b : ℝ) (x t : Rd d) :
    (gradVec K a b x t : ℝ × Rd d → ℝ) =ᵐ[volume] gradKernel K a b x t := by
  rw [gradVec_eq_bandLp hK ha, gradKernel_eq K ha]; exact coeFn_bandLp ha b _ _ x

theorem inner_bandLp_eq (ha : 0 < a) (ha' : 0 < a') (hφ : IsBump φ) (hψ : IsBump ψ) (x x' : Rd d) :
    ⟪bandLp ha b r hφ x, bandLp ha' b' s hψ x'⟫ = ∫ p, bandFun a b r φ x p * bandFun a' b' s ψ x' p := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_bandLp ha b r hφ x, coeFn_bandLp ha' b' s hψ x'] with p h1 h2
  rw [h1, h2]
  exact mul_comm _ _

/-- **Stationarity.** -/
theorem inner_bandLp_shift (ha : 0 < a) (ha' : 0 < a') (hφ : IsBump φ) (hψ : IsBump ψ) (x x' y : Rd d) :
    ⟪bandLp ha b r hφ (x + y), bandLp ha' b' s hψ (x' + y)⟫ = ⟪bandLp ha b r hφ x, bandLp ha' b' s hψ x'⟫ := by
  have : (volume : Measure (ℝ × Rd d)).IsAddRightInvariant := inferInstanceAs ((volume : Measure ℝ).prod (volume : Measure (Rd d))).IsAddRightInvariant
  rw [inner_bandLp_eq, inner_bandLp_eq,
    ← integral_add_right_eq_self (μ := (volume : Measure (ℝ × Rd d))) (fun p => bandFun a b r φ (x + y) p * bandFun a' b' s ψ (x' + y) p)
      ((0 : ℝ), y)]
  refine integral_congr_ae (Eventually.of_forall fun p => ?_)
  simp only [bandFun, Prod.fst_add, Prod.snd_add, add_zero, add_sub_add_right_eq_sub]

/-- **Disjoint bands are orthogonal.** -/
theorem inner_bandLp_disjoint (ha : 0 < a) (ha' : 0 < a') (hφ : IsBump φ) (hψ : IsBump ψ) (h : Disjoint (Ioo a b) (Ioo a' b')) (x x' : Rd d) :
    ⟪bandLp ha b r hφ x, bandLp ha' b' s hψ x'⟫ = 0 := by
  rw [inner_bandLp_eq]
  refine integral_eq_zero_of_ae (Eventually.of_forall fun p => ?_)
  by_cases h1 : p.1 ∈ Ioo a b
  · simp only [bandFun, indicator_of_notMem (disjoint_left.1 h h1), mul_zero, Pi.zero_apply]
  · simp only [bandFun, indicator_of_notMem h1, zero_mul, Pi.zero_apply]

/-- **The same band and the same point.** -/
theorem inner_bandLp (ha : 0 < a) (hφ : IsBump φ) (hψ : IsBump ψ) (x : Rd d) :
    ⟪bandLp ha b r hφ x, bandLp ha b s hψ x⟫ = (∫ u in Ioo a b, u ^ (r + s + d)) * ∫ z, φ z * ψ z := by
  have hi : Integrable (fun p : ℝ × Rd d => bandFun a b r φ x p * bandFun a b s ψ x p) (volume.prod volume) :=
    (memLp_bandFun ha b r hφ x).integrable_mul (memLp_bandFun ha b s hψ x)
  rw [inner_bandLp_eq, show (volume : Measure (ℝ × Rd d)) = volume.prod volume from rfl, integral_prod _ hi, ← integral_mul_const,
    ← integral_indicator measurableSet_Ioo]
  refine integral_congr_ae (Eventually.of_forall fun u => ?_)
  by_cases hu : u ∈ Ioo a b
  · have h0 : 0 < u := ha.trans hu.1
    simp only [bandFun, indicator_of_mem hu]
    have e : ∀ y : Rd d, u ^ r * φ (u⁻¹ • (x - y)) * (u ^ s * ψ (u⁻¹ • (x - y))) =
        u ^ (r + s) * (fun z => φ (u⁻¹ • z) * ψ (u⁻¹ • z)) (x - y) := fun y => by
      rw [Real.rpow_add h0]; ring
    simp_rw [e]
    rw [integral_const_mul, integral_sub_left_eq_self (fun z => φ (u⁻¹ • z) * ψ (u⁻¹ • z)) volume x,
      Measure.integral_comp_inv_smul_of_nonneg volume (fun z => φ z * ψ z) h0.le, finrank_euclideanSpace_fin, smul_eq_mul,
      Real.rpow_add h0 (r + s), Real.rpow_natCast, mul_assoc]
  · simp only [bandFun, indicator_of_notMem hu, zero_mul, integral_zero]

theorem integral_rpow_Ioo (ha : 0 < a) (hab : a ≤ b) (n : ℕ) (hn : 0 < n) :
    ∫ u in Ioo a b, u ^ (-(n : ℝ) - 1) = ((a ^ n)⁻¹ - (b ^ n)⁻¹) / n := by
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hab,
    integral_rpow (Or.inr ⟨fun h => hn' (by linarith), fun h => ?_⟩)]
  · rw [sub_add_cancel, Real.rpow_neg ha.le, Real.rpow_neg (ha.le.trans hab), Real.rpow_natCast, Real.rpow_natCast]
    field_simp
    ring
  · rw [uIcc_of_le hab] at h; exact absurd h.1 (not_le.2 ha)

end ThickPoints.Hc
