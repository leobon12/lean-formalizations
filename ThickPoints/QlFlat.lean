import ThickPoints.QgMain

/-! # M14, part 1: Fubini for `(u,t)` and the kernel `k(v) = ∫ K(v,t) dt` -/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Metric
open PositiveQMetric
open ThickPoints.Qg

namespace ThickPoints.Ql

variable {m : ℕ}

theorem pt_last (y : Space m) (t : ℝ) : pt y t (Fin.last m) = t := by simp [pt, incl, eT]

theorem pt_castSucc (y : Space m) (t : ℝ) (i : Fin m) : pt y t i.castSucc = y i := by simp [pt, incl, eT]

/-- `(t,y) ↦ (y,t)` as a measurable equivalence. -/
def join (m : ℕ) : ℝ × Space m ≃ᵐ Space (m + 1) :=
  ((MeasurableEquiv.refl ℝ).prodCongr (MeasurableEquiv.toLp 2 (Fin m → ℝ)).symm).trans
    ((MeasurableEquiv.piFinSuccAbove (fun _ => ℝ) (Fin.last m)).symm.trans (MeasurableEquiv.toLp 2 (Fin (m + 1) → ℝ)))

theorem join_apply (p : ℝ × Space m) : join m p = pt p.2 p.1 := by
  ext i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · rw [pt_last]; simp [join, MeasurableEquiv.piFinSuccAbove]; rfl
  · rw [pt_castSucc]; simp [join, MeasurableEquiv.piFinSuccAbove]; rfl

theorem measurePreserving_join : MeasurePreserving (join m) volume volume := by
  have h1 : MeasurePreserving (MeasurableEquiv.toLp 2 (Fin m → ℝ)).symm volume volume := EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin m)
  have h2 := (volume_preserving_piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) (Fin.last m)).symm
  have h3 := (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin (m + 1))).symm
  exact h3.comp (h2.comp ((MeasurePreserving.id volume).prod h1))

/-- Fubini on `ℝ^(m+1)`, first the last coordinate. -/
theorem integral_split {F : Space (m + 1) → ℝ} (hF : Integrable F) : ∫ z, F z = ∫ y : Space m, ∫ t : ℝ, F (pt y t) := by
  have h1 : Integrable (fun p : ℝ × Space m => F (join m p)) (volume.prod volume) := measurePreserving_join.integrable_comp_of_integrable hF
  rw [← measurePreserving_join.integral_comp (join m).measurableEmbedding F, show (volume : Measure (ℝ × Space m)) = volume.prod volume from rfl, integral_prod_symm _ h1]
  simp only [join_apply]

/-- `k(v) = ∫ K(v,t) dt`. -/
def flat (m : ℕ) (v : Space m) : ℝ := ∫ t : ℝ, kern (m + 1) (pt v t)

theorem norm_le_norm_pt (v : Space m) (t : ℝ) : ‖v‖ ≤ ‖pt v t‖ ∧ |t| ≤ ‖pt v t‖ := by
  constructor
  · rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq, Fin.sum_univ_castSucc]
    refine Real.sqrt_le_sqrt ?_
    simp only [pt_castSucc]
    exact le_add_of_nonneg_right (sq_nonneg _)
  · have h := PiLp.norm_apply_le (pt v t) (Fin.last m)
    rwa [pt_last] at h

theorem continuous_pt : Continuous fun p : Space m × ℝ => pt p.1 p.2 := by unfold pt; fun_prop

theorem kern_pt_eq_zero {v : Space m} {t : ℝ} (h : 1 ≤ ‖v‖ ∨ 1 ≤ |t|) : kern (m + 1) (pt v t) = 0 :=
  kern_eq_zero (h.elim (fun h => h.trans (norm_le_norm_pt v t).1) fun h => h.trans (norm_le_norm_pt v t).2)

theorem flat_eq (v : Space m) : flat m v = ∫ t in (-1 : ℝ)..1, kern (m + 1) (pt v t) := by
  rw [intervalIntegral.integral_of_le (by norm_num), flat, setIntegral_eq_integral_of_forall_compl_eq_zero]
  intro t ht
  refine kern_pt_eq_zero (Or.inr ?_)
  by_contra h
  rw [not_le, abs_lt] at h
  exact ht ⟨h.1, h.2.le⟩

theorem continuous_flat : Continuous (flat m) := by
  have h : Continuous (Function.uncurry fun (v : Space m) (t : ℝ) => kern (m + 1) (pt v t)) := contDiff_kern.continuous.comp continuous_pt
  rw [show flat m = fun v => ∫ t in (-1 : ℝ)..1, kern (m + 1) (pt v t) from funext flat_eq]
  exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' h _ _

theorem hasCompactSupport_flat : HasCompactSupport (flat m) :=
  HasCompactSupport.intro (isCompact_closedBall (0 : Space m) 1) fun v hv => by
    rw [mem_closedBall_zero_iff, not_le] at hv
    simp only [flat, kern_pt_eq_zero (Or.inl hv.le), integral_zero]

theorem integral_flat_pos : 0 < ∫ v, flat m v := by
  have hc : Continuous (kern (m + 1)) := contDiff_kern.continuous
  rw [show ∫ v, flat m v = ∫ z, kern (m + 1) z from (integral_split (hc.integrable_of_hasCompactSupport hasCompactSupport_kern)).symm]
  refine hc.integral_pos_of_hasCompactSupport_nonneg_nonzero hasCompactSupport_kern kern_nonneg (x := 0) ?_
  rw [kern_eq]
  simpa [profile_zero] using (cK_pos (d := m + 1)).ne'

/-- The integral over the last coordinate at the scale `s`. -/
theorem integral_kern_scale {s : ℝ} (hs : 0 < s) (x : Space m) : ∫ t : ℝ, kern (m + 1) (s⁻¹ • pt x (-t)) = s * flat m (s⁻¹ • x) := by
  have h : ∀ t : ℝ, kern (m + 1) (s⁻¹ • pt x (-t)) = kern (m + 1) (pt (s⁻¹ • x) ((-s⁻¹) * t)) := fun t => by
    congr 1; simp only [pt, smul_add, map_smul, smul_smul]; congr 2; ring
  simp only [h]
  rw [Measure.integral_comp_mul_left (fun t => kern (m + 1) (pt (s⁻¹ • x) t)) (-s⁻¹)]
  simp [flat, abs_of_pos hs]

end ThickPoints.Ql
