import GMCTilings.Rerooting.Assemble
import GMCTilings.Field.Moments

/-!
# The two-sided Brownian law on `C(ℝ, ℝ^d)` (block F)

`bmR d` is the product over the coordinates of W1's `twoSidedWienerLaw`. It is invariant under the recentred time shift `shiftR` (`map_shiftR_bmR`), and under the Brownian scaling `scaleR` (`map_scaleR_bmR`), and it is the image
of two independent Wiener paths under the gluing (`map_glueR_bm2`). The time shift is the only place where the increments of the two branches are mixed.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal NNReal

namespace GMCTilings
namespace Rerooting

open Cone HigherDimLQGMetric BouRabeeGwynne ParameterizedWalk
open HigherDimLFPP (Rd)

variable {d : ℕ}

/-- The path with the given coordinates. -/
noncomputable def assembleR (ω : Fin d → C(ℝ, ℝ)) : PathR d where
  toFun t := WithLp.toLp 2 fun i => ω i t
  continuous_toFun := (PiLp.continuous_toLp 2 (fun _ : Fin d => ℝ)).comp (continuous_pi fun i => (ω i).continuous)

@[simp] theorem assembleR_apply (ω : Fin d → C(ℝ, ℝ)) (t : ℝ) (i : Fin d) : assembleR ω t i = ω i t := rfl

theorem measurable_assembleR : Measurable (assembleR (d := d)) := by
  refine measurable_toPathR fun t => ?_
  exact (PiLp.continuous_toLp 2 (fun _ : Fin d => ℝ)).measurable.comp
    (measurable_pi_iff.2 fun i => (ContinuousMap.measurable_eval t).comp (measurable_pi_apply i))

/-- **The two-sided Brownian law on `C(ℝ, ℝ^d)`.** -/
noncomputable def bmR (d : ℕ) : Measure (PathR d) := (Measure.pi fun _ : Fin d => twoSidedWienerLaw).map assembleR

instance : IsProbabilityMeasure twoSidedWienerLaw := isBMPath_id.isProbabilityMeasure

instance : IsProbabilityMeasure (bmR d) := by unfold bmR; infer_instance

/-- A map acting on coordinates preserves `bmR` when it preserves `twoSidedWienerLaw`. -/
theorem map_bmR_of_coord {T : PathR d → PathR d} {T₀ : C(ℝ, ℝ) → C(ℝ, ℝ)} (hT₀ : Measurable T₀) (hT : Measurable T)
    (h₀ : twoSidedWienerLaw.map T₀ = twoSidedWienerLaw) (hc : ∀ ω : Fin d → C(ℝ, ℝ), T (assembleR ω) = assembleR fun i => T₀ (ω i)) :
    (bmR d).map T = bmR d := by
  have hpi : (Measure.pi fun _ : Fin d => twoSidedWienerLaw).map (fun ω i => T₀ (ω i)) = Measure.pi fun _ : Fin d => twoSidedWienerLaw := by
    have := Measure.pi_map_pi (μ := fun _ : Fin d => twoSidedWienerLaw) (f := fun _ => T₀) (fun _ => hT₀.aemeasurable)
    simp only [h₀] at this
    exact this
  have hmc : Measurable fun ω : Fin d → C(ℝ, ℝ) => fun i => T₀ (ω i) := measurable_pi_iff.2 fun i => hT₀.comp (measurable_pi_apply i)
  rw [bmR, Measure.map_map hT measurable_assembleR]
  have e : T ∘ assembleR = assembleR ∘ fun ω : Fin d → C(ℝ, ℝ) => fun i => T₀ (ω i) := funext hc
  rw [e, ← Measure.map_map measurable_assembleR hmc, hpi]

/-- Time shift, on `twoSidedWienerLaw`. -/
theorem map_pathShift_wiener (s : ℝ) : twoSidedWienerLaw.map (pathShift s) = twoSidedWienerLaw := by
  have h := (isBMPath_id.pathShift s).map_eq isBMPath_id
  simpa using h

/-- The recentred time shift preserves `bmR`. -/
theorem map_shiftR_bmR (s : ℝ) : (bmR d).map (shiftR s) = bmR d := by
  refine map_bmR_of_coord (T₀ := pathShift s) (measurable_pathShift s) ?_ (map_pathShift_wiener s) fun ω => ?_
  · refine measurable_toPathR fun t => ?_
    exact (measurable_evalR _).sub (measurable_evalR _)
  · ext t i
    simp [pathShift_apply]

/-- The Brownian scaling of a path. -/
noncomputable def scaleR (r : Ioi (0 : ℝ)) (w : PathR d) : PathR d :=
  ⟨fun t => ((r : ℝ)⁻¹) • w ((r : ℝ) ^ 2 * t), by fun_prop⟩

@[simp] theorem scaleR_apply (r : Ioi (0 : ℝ)) (w : PathR d) (t : ℝ) : scaleR r w t = ((r : ℝ)⁻¹) • w ((r : ℝ) ^ 2 * t) := rfl

/-- The scaling, for one coordinate. -/
noncomputable def scale₀ (r : Ioi (0 : ℝ)) (f : C(ℝ, ℝ)) : C(ℝ, ℝ) := ⟨fun t => ((r : ℝ)⁻¹) * f ((r : ℝ) ^ 2 * t), by fun_prop⟩

theorem measurable_scale₀ (r : Ioi (0 : ℝ)) : Measurable (scale₀ r) :=
  ContinuousMap.measurable_iff_eval.2 fun _ => (ContinuousMap.measurable_eval _).const_mul _

/-- Brownian scaling, for `twoSidedWienerLaw`. -/
theorem map_scale₀_wiener (r : Ioi (0 : ℝ)) : twoSidedWienerLaw.map (scale₀ r) = twoSidedWienerLaw := by
  have hB := isBMPath_id
  have hr : (0 : ℝ) < r := r.2
  have h : IsBMPath (fun ω : C(ℝ, ℝ) => scale₀ r ω) twoSidedWienerLaw := by
    refine ⟨measurable_scale₀ r, ?_, fun t => ?_, ?_, fun s t => ?_⟩
    · refine hB.gaussian.of_isGaussianProcess fun t => ?_
      let J : Finset ℝ := {(r : ℝ) ^ 2 * t}
      exact ⟨J, { toFun := fun x => ((r : ℝ)⁻¹) * x ⟨(r : ℝ) ^ 2 * t, by simp [J]⟩
                  map_add' := fun x y => by simp only [Pi.add_apply]; ring
                  map_smul' := fun c x => by
                    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring
                  cont := by fun_prop }, fun ω => rfl⟩
    · show ∫ ω : C(ℝ, ℝ), ((r : ℝ)⁻¹) * ω ((r : ℝ) ^ 2 * t) ∂twoSidedWienerLaw = 0
      rw [integral_const_mul]
      have := hB.centered ((r : ℝ) ^ 2 * t)
      simp only [id] at this
      rw [this, mul_zero]
    · filter_upwards [hB.zero] with ω hω
      show ((r : ℝ)⁻¹) * ω ((r : ℝ) ^ 2 * 0) = 0
      simp only [id] at hω
      simp [hω]
    · show cov[fun ω : C(ℝ, ℝ) => ((r : ℝ)⁻¹) * ω ((r : ℝ) ^ 2 * s), fun ω : C(ℝ, ℝ) => ((r : ℝ)⁻¹) * ω ((r : ℝ) ^ 2 * t); twoSidedWienerLaw] = _
      have hc := hB.covariance_eq ((r : ℝ) ^ 2 * s) ((r : ℝ) ^ 2 * t)
      simp only [id] at hc
      rw [covariance_const_mul_left, covariance_const_mul_right, hc]
      have hr2 : (0 : ℝ) < (r : ℝ) ^ 2 := by positivity
      rw [abs_mul, abs_mul, ← mul_sub, abs_mul, abs_of_pos hr2]
      field_simp
  have := h.map_eq hB
  simpa using this

theorem map_scaleR_bmR (r : Ioi (0 : ℝ)) : (bmR d).map (scaleR r) = bmR d := by
  refine map_bmR_of_coord (T₀ := scale₀ r) (measurable_scale₀ r) ?_ (map_scale₀_wiener r) fun ω => ?_
  · exact measurable_toPathR fun t => (measurable_evalR _).const_smul _
  · ext t i
    simp [scale₀]

/-- `bmR` with the Brownian scaling is a dilation law. -/
theorem dilationLaw_bmR : DilationLaw (bmR d) (scaleR (d := d)) := by
  refine ⟨inferInstance, ?_, map_scaleR_bmR⟩
  refine measurable_toPathR fun t => ?_
  have hc : Continuous fun p : Ioi (0 : ℝ) × PathR d => ((p.1 : ℝ)⁻¹) • p.2 ((p.1 : ℝ) ^ 2 * t) := by
    have hr : Continuous fun p : Ioi (0 : ℝ) × PathR d => (p.1 : ℝ)⁻¹ :=
      (continuous_subtype_val.comp continuous_fst).inv₀ fun p => (p.1.2 : (0 : ℝ) < p.1).ne'
    have h2 : Continuous fun p : Ioi (0 : ℝ) × PathR d => p.2 ((p.1 : ℝ) ^ 2 * t) := by
      have h3 : Continuous fun p : Ioi (0 : ℝ) × PathR d => (p.1 : ℝ) ^ 2 * t := by
        have : Continuous fun p : Ioi (0 : ℝ) × PathR d => (p.1 : ℝ) := continuous_subtype_val.comp continuous_fst
        fun_prop
      exact continuous_eval.comp (continuous_snd.prodMk h3)
    exact hr.smul h2
  exact hc.measurable

/-- The positive branch. -/
def posR (w : PathR d) : BrownianPath d := ⟨fun t => w t, by fun_prop⟩

/-- The negative branch. -/
def negR (w : PathR d) : BrownianPath d := ⟨fun t => w (-(t : ℝ)), by fun_prop⟩

/-- The two-sided path of two one-sided paths, recentred. -/
noncomputable def glueR (w : BrownianPath d × BrownianPath d) : PathR d :=
  ⟨fun t => w.1 t.toNNReal - w.1 0 + (w.2 (-t).toNNReal - w.2 0), by
    have h1 := w.1.continuous.comp continuous_real_toNNReal
    have h2 := w.2.continuous.comp (continuous_real_toNNReal.comp continuous_neg)
    exact (h1.sub continuous_const).add (h2.sub continuous_const)⟩

theorem measurable_glueR : Measurable (glueR (d := d)) := by
  refine measurable_toPathR fun t => ?_
  have h1 : ∀ s : ℝ≥0, Measurable fun w : BrownianPath d × BrownianPath d => w.1 s := fun s =>
    (continuous_eval_const s).measurable.comp measurable_fst
  have h2 : ∀ s : ℝ≥0, Measurable fun w : BrownianPath d × BrownianPath d => w.2 s := fun s =>
    (continuous_eval_const s).measurable.comp measurable_snd
  exact ((h1 _).sub (h1 _)).add ((h2 _).sub (h2 _))

theorem posR_glueR {w : BrownianPath d × BrownianPath d} (h1 : w.1 0 = 0) (h2 : w.2 0 = 0) : posR (glueR w) = w.1 := by
  ext t i
  have e1 : (-(t : ℝ)).toNNReal = 0 := Real.toNNReal_of_nonpos (by simp)
  simp [posR, glueR, e1, h1, h2]

theorem negR_glueR {w : BrownianPath d × BrownianPath d} (h1 : w.1 0 = 0) (h2 : w.2 0 = 0) : negR (glueR w) = w.2 := by
  ext t i
  have e1 : (-(t : ℝ)).toNNReal = 0 := Real.toNNReal_of_nonpos (by simp)
  simp [negR, glueR, e1, h1, h2]

theorem ae_zero_wiener : ∀ᵐ w ∂euclideanWienerLaw d, w 0 = 0 := by
  filter_upwards [ae_startAt_zero (d := d) 0] with w hw
  simpa [startAt_apply] using hw

/-- **The gluing of two Wiener paths has the two-sided law.** -/
theorem map_glueR_bm2 : (bm2 d).map glueR = bmR d := by
  set μ := BouRabeeGwynne.realWienerLaw with hμ
  have hmp := measurePreserving_arrowProdEquivProdArrow C(ℝ≥0, ℝ) C(ℝ≥0, ℝ) (Fin d) (fun _ => μ) (fun _ => μ)
  have hE : euclideanWienerLaw d = (Measure.pi fun _ : Fin d => μ).map assembleBrownianPath := rfl
  have hprod : bm2 d = ((Measure.pi fun _ : Fin d => μ).prod (Measure.pi fun _ : Fin d => μ)).map
      (Prod.map assembleBrownianPath assembleBrownianPath) := by
    rw [bm2, hE]
    exact Measure.map_prod_map _ _ measurable_assembleBrownianPath measurable_assembleBrownianPath
  have hpi : (Measure.pi fun _ : Fin d => μ.prod μ).map (fun ω i => twoSidedPath (ω i)) = Measure.pi fun _ : Fin d => twoSidedWienerLaw := by
    have := Measure.pi_map_pi (μ := fun _ : Fin d => μ.prod μ) (f := fun _ => twoSidedPath) (fun _ => measurable_twoSidedPath.aemeasurable)
    exact this
  have hm1 : Measurable (Prod.map (assembleBrownianPath (d := d)) (assembleBrownianPath (d := d))) :=
    measurable_assembleBrownianPath.prodMap measurable_assembleBrownianPath
  have hm2 : Measurable fun ω : Fin d → C(ℝ≥0, ℝ) × C(ℝ≥0, ℝ) => fun i => twoSidedPath (ω i) :=
    measurable_pi_iff.2 fun i => measurable_twoSidedPath.comp (measurable_pi_apply i)
  rw [hprod, ← hmp.map_eq, Measure.map_map hm1 hmp.measurable, Measure.map_map measurable_glueR (hm1.comp hmp.measurable), bmR, ← hpi,
    Measure.map_map measurable_assembleR hm2]
  congr 1

end Rerooting
end GMCTilings
