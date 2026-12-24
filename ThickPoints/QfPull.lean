import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.Jacobian

/-!
# Weighted composition operators on `L²`

`T : X ≃ᵐ X` measurable, `w > 0` a measurable density with `T_*(w μ) = μ`. Then `f ↦ √w · f ∘ T` is a linear isometry of `L²(μ)` onto itself (`exists_pull`).
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Filter
open scoped ENNReal

namespace ThickPoints.Qf

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {w : X → ℝ}

/-- The measure `w μ`. -/
abbrev dens (μ : Measure X) (w : X → ℝ) : Measure X := μ.withDensity fun x => ENNReal.ofReal (w x)

theorem ac_dens (hw : Measurable w) (h0 : ∀ x, 0 < w x) : μ ≪ dens μ w :=
  withDensity_absolutelyContinuous' hw.ennreal_ofReal.aemeasurable (Eventually.of_forall fun x => by simpa using h0 x)

/-- `‖√w · f‖_{L²(μ)} = ‖f‖_{L²(w μ)}`. -/
theorem eLpNorm_sqrt_mul (hw : Measurable w) (h0 : ∀ x, 0 < w x) (f : X → ℝ) : eLpNorm (fun x => √(w x) * f x) 2 μ = eLpNorm f 2 (dens μ w) := by
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal two_ne_zero ENNReal.ofNat_ne_top, eLpNorm_eq_lintegral_rpow_enorm_toReal two_ne_zero ENNReal.ofNat_ne_top,
    lintegral_withDensity_eq_lintegral_mul_non_measurable _ hw.ennreal_ofReal (Eventually.of_forall fun x => ENNReal.ofReal_lt_top)]
  congr 1
  refine lintegral_congr fun x => ?_
  have e : ‖√(w x)‖ₑ ^ (2 : ℝ) = ENNReal.ofReal (w x) := by
    rw [Real.enorm_eq_ofReal (Real.sqrt_nonneg _), ENNReal.ofReal_rpow_of_nonneg (Real.sqrt_nonneg _) zero_le_two, Real.rpow_two, Real.sq_sqrt (h0 x).le]
  simp only [ENNReal.toReal_ofNat, Pi.mul_apply, enorm_mul]
  rw [ENNReal.mul_rpow_of_nonneg _ _ zero_le_two, e]

theorem memLp_sqrt_mul (hw : Measurable w) (h0 : ∀ x, 0 < w x) {f : X → ℝ} (hf : MemLp f 2 (dens μ w)) : MemLp (fun x => √(w x) * f x) 2 μ :=
  ⟨hw.sqrt.aestronglyMeasurable.mul (hf.1.mono_ac (ac_dens hw h0)), by rw [eLpNorm_sqrt_mul hw h0]; exact hf.2⟩

/-- **Multiplication by `√w`** is a linear isometry from `L²(w μ)` to `L²(μ)`. -/
def mulSqrt (hw : Measurable w) (h0 : ∀ x, 0 < w x) : Lp ℝ 2 (dens μ w) →ₗᵢ[ℝ] Lp ℝ 2 μ where
  toFun f := (memLp_sqrt_mul hw h0 (Lp.memLp f)).toLp _
  map_add' f g := by
    rw [← MemLp.toLp_add]
    refine MemLp.toLp_congr _ _ ?_
    filter_upwards [(ac_dens hw h0).ae_le (Lp.coeFn_add f g)] with x hx
    simp only [hx, Pi.add_apply, mul_add]
  map_smul' c f := by
    rw [RingHom.id_apply, ← MemLp.toLp_const_smul]
    refine MemLp.toLp_congr _ _ ?_
    filter_upwards [(ac_dens hw h0).ae_le (Lp.coeFn_smul c f)] with x hx
    simp only [hx, Pi.smul_apply, smul_eq_mul]; ring
  norm_map' f := by
    change ‖(memLp_sqrt_mul hw h0 (Lp.memLp f)).toLp _‖ = ‖f‖
    rw [Lp.norm_toLp, eLpNorm_sqrt_mul hw h0, Lp.norm_def]

theorem coeFn_mulSqrt (hw : Measurable w) (h0 : ∀ x, 0 < w x) (f : Lp ℝ 2 (dens μ w)) : (mulSqrt hw h0 f : X → ℝ) =ᵐ[μ] fun x => √(w x) * f x :=
  MemLp.coeFn_toLp (memLp_sqrt_mul hw h0 (Lp.memLp f))

theorem memLp_of_comp {ν : Measure X} (T : X ≃ᵐ X) (hT : MeasurePreserving T ν μ) {f : X → ℝ} (h : MemLp (fun x => f (T x)) 2 ν) : MemLp f 2 μ := by
  rw [← hT.map_eq]
  exact T.measurableEmbedding.memLp_map_measure_iff.2 h

/-- **Weighted composition**: if `T_*(w μ) = μ`, then `f ↦ √w · f ∘ T` is a linear isometry of `L²(μ)` onto itself. -/
theorem exists_pull (T : X ≃ᵐ X) (hw : Measurable w) (h0 : ∀ x, 0 < w x) (hT : MeasurePreserving T (dens μ w) μ) :
    ∃ U : Lp ℝ 2 μ ≃ₗᵢ[ℝ] Lp ℝ 2 μ, ∀ f, (U f : X → ℝ) =ᵐ[μ] fun x => √(w x) * f (T x) := by
  let V : Lp ℝ 2 μ →ₗᵢ[ℝ] Lp ℝ 2 μ := (mulSqrt hw h0).comp (Lp.compMeasurePreservingₗᵢ ℝ T hT)
  have hV : ∀ f, (V f : X → ℝ) =ᵐ[μ] fun x => √(w x) * f (T x) := fun f => by
    have h1 := coeFn_mulSqrt (μ := μ) hw h0 (Lp.compMeasurePreservingₗᵢ ℝ T hT f)
    have h2 := (ac_dens (μ := μ) hw h0).ae_le (Lp.coeFn_compMeasurePreserving f hT)
    filter_upwards [h1, h2] with x h1 h2
    exact h1.trans (congrArg (√(w x) * ·) h2)
  have hs : Function.Surjective V := fun g => by
    have hne : ∀ x, √(w x) ≠ 0 := fun x => (Real.sqrt_pos.2 (h0 x)).ne'
    have h1 : MemLp (fun x => (√(w x))⁻¹ * g x) 2 (dens μ w) := by
      refine ⟨(hw.sqrt.inv.aestronglyMeasurable).mul ((Lp.memLp g).1.mono_ac (withDensity_absolutelyContinuous _ _)), ?_⟩
      rw [← eLpNorm_sqrt_mul hw h0]
      simp only [mul_inv_cancel_left₀ (hne _)]
      exact (Lp.memLp g).2
    have h2 : MemLp (fun x => (√(w (T.symm x)))⁻¹ * g (T.symm x)) 2 μ := by
      refine memLp_of_comp T hT ?_
      simpa only [T.symm_apply_apply] using h1
    refine ⟨h2.toLp _, Lp.ext ?_⟩
    have h3 := (ac_dens (μ := μ) hw h0).ae_le (hT.quasiMeasurePreserving.ae h2.coeFn_toLp)
    filter_upwards [hV (h2.toLp _), h3] with x h4 h5
    rw [h4, h5, T.symm_apply_apply, mul_inv_cancel_left₀ (hne x)]
  exact ⟨LinearIsometryEquiv.ofSurjective V hs, hV⟩

end ThickPoints.Qf
