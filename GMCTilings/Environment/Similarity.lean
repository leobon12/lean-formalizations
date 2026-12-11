import GMCTilings.Interfaces.Inputs

/-!
# Similarity covariance of the Voronoi objects (T5 Definition 6.D, (6.C); T1 Lemma 1.M(b))

The action of `S_{z,r}` on points is `y ↦ r⁻¹(y - z)` (`simPt z r`). Exactly, with no exceptional set:

* `nuclei (N.map (simPt z r)) = simPt z r '' nuclei N`;
* `voronoiCell (T '' S) (T v) = T '' voronoiCell S v` for `T = simPt z r`;
* `voronoiCond (T '' S) (T v) (T w) = r^{2-d} · voronoiCond S v w` and the same for `voronoiPi` (`μHE[d-1]` scales by `r^{1-d}`, the
  edge length by `r⁻¹`), so the jump probabilities are invariant (`jumpProb_image_simPt`);
* with `S_{z,r} ν = r^{2-d} ν(z + r ·)` (`simMeasure`), the speed ratio `g = ν(P_v)/π(v)` is invariant (`speedRatio_simMeasure`).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory Set
open scoped ENNReal NNReal

namespace GMCTilings.Environment

open GMCTilings BouRabeeGwynne

variable {d : ℕ}

/-- The similarity `y ↦ r⁻¹ (y - z)` of `S_{z,r}`. -/
noncomputable def simPt (z : Euc d) (r : ℝ) (y : Euc d) : Euc d := r⁻¹ • (y - z)

lemma simPt_injective {z : Euc d} {r : ℝ} (hr : r ≠ 0) : Function.Injective (simPt z r) := by
  intro x y h
  simp only [simPt] at h
  have := smul_right_injective (Euc d) (inv_ne_zero hr) h
  simpa using this

lemma measurable_simPt (z : Euc d) (r : ℝ) : Measurable (simPt (d := d) z r) := by
  unfold simPt; fun_prop

lemma continuous_simPt (z : Euc d) (r : ℝ) : Continuous (simPt (d := d) z r) := by
  unfold simPt; fun_prop

lemma simPt_sub_simPt (z : Euc d) (r : ℝ) (x y : Euc d) : simPt z r x - simPt z r y = r⁻¹ • (x - y) := by
  simp only [simPt, ← smul_sub, sub_sub_sub_cancel_right]

lemma norm_simPt_sub {z : Euc d} {r : ℝ} (hr : 0 < r) (x y : Euc d) :
    ‖simPt z r x - simPt z r y‖ = r⁻¹ * ‖x - y‖ := by
  rw [simPt_sub_simPt, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hr)]

/-- The inverse similarity. -/
lemma simPt_simPt_inv {z : Euc d} {r : ℝ} (hr : r ≠ 0) (y : Euc d) : simPt z r (r • y + z) = y := by
  simp [simPt, smul_smul, inv_mul_cancel₀ hr]

lemma nuclei_map_simPt {z : Euc d} {r : ℝ} (hr : r ≠ 0) (N : Config (Euc d)) :
    nuclei (N.map (simPt z r)) = simPt z r '' nuclei N := by
  ext y
  simp only [nuclei, mem_ofPred_eq, mem_image]
  rw [Measure.map_apply (measurable_simPt z r) (measurableSet_singleton y)]
  constructor
  · intro h
    refine ⟨r • y + z, ?_, simPt_simPt_inv hr y⟩
    have hpre : simPt z r ⁻¹' {y} = {r • y + z} := by
      ext x
      simp only [mem_preimage, mem_singleton_iff]
      constructor
      · rintro rfl; simp [simPt, smul_smul, mul_inv_cancel₀ hr]
      · rintro rfl; exact simPt_simPt_inv hr y
    rwa [hpre] at h
  · rintro ⟨x, hx, rfl⟩
    have hpre : simPt z r ⁻¹' {simPt z r x} = {x} := by
      ext x'
      simp only [mem_preimage, mem_singleton_iff]
      exact (simPt_injective hr).eq_iff
    rwa [hpre]

lemma voronoiCell_image_simPt {z : Euc d} {r : ℝ} (hr : 0 < r) (S : Set (Euc d)) (v : Euc d) :
    voronoiCell (simPt z r '' S) (simPt z r v) = simPt z r '' voronoiCell S v := by
  ext x
  simp only [voronoiCell, mem_ofPred_eq, mem_image, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
  constructor
  · intro h
    refine ⟨r • x + z, fun w hw => ?_, simPt_simPt_inv hr.ne' x⟩
    have := h w hw
    rw [← simPt_simPt_inv hr.ne' x (z := z), norm_simPt_sub hr, norm_simPt_sub hr] at this
    exact le_of_mul_le_mul_left this (inv_pos.2 hr)
  · rintro ⟨y, hy, rfl⟩ w hw
    rw [norm_simPt_sub hr, norm_simPt_sub hr]
    exact mul_le_mul_of_nonneg_left (hy w hw) (inv_nonneg.2 hr.le)


lemma measurableSet_image_simPt {z : Euc d} {r : ℝ} (hr : 0 < r) (A : Set (Euc d)) :
    MeasurableSet (simPt z r '' A) ↔ MeasurableSet A := by
  have hT : simPt z r '' A = (fun y => r • y + z) ⁻¹' A := by
    ext y
    simp only [mem_image, mem_preimage]
    constructor
    · rintro ⟨x, hx, rfl⟩
      simpa [simPt, smul_smul, mul_inv_cancel₀ hr.ne'] using hx
    · intro hy
      exact ⟨r • y + z, hy, simPt_simPt_inv hr.ne' y⟩
  constructor
  · intro h
    have : A = simPt z r ⁻¹' (simPt z r '' A) := ((simPt_injective hr.ne').preimage_image A).symm
    rw [this]; exact measurable_simPt z r h
  · intro h
    rw [hT]; exact (by fun_prop : Measurable fun y : Euc d => r • y + z) h

open scoped Pointwise in
lemma image_simPt_eq (z : Euc d) (r : ℝ) (A : Set (Euc d)) :
    simPt z r '' A = r⁻¹ • ((fun y => y - z) '' A) := by
  rw [← Set.image_smul, Set.image_image]
  rfl

/-- `μHE[k]` under the similarity: the factor `r^{-k}`. -/
lemma euclideanHausdorffMeasure_image_simPt (k : ℕ) {z : Euc d} {r : ℝ} (hr : 0 < r) (A : Set (Euc d)) :
    μHE[k] (simPt z r '' A) = ENNReal.ofReal (r⁻¹ ^ k) * μHE[k] A := by
  have hiso : μHE[k] ((fun y => y - z) '' A) = μHE[k] A :=
    (IsometryEquiv.subRight z).isometry.euclideanHausdorffMeasure_image A
  rw [image_simPt_eq, Measure.euclideanHausdorffMeasure_smul₀ k (inv_ne_zero hr.ne'), hiso]
  rw [ENNReal.smul_def, smul_eq_mul]
  congr 1
  rw [← ENNReal.ofReal_coe_nnreal]
  congr 1
  simp [abs_of_pos hr]

/-- The scaling factor `r^{2-d}` of `ν`, the conductances and `π` under `S_{z,r}`. -/
noncomputable def simFactor (d : ℕ) (r : ℝ) : ℝ≥0∞ := ENNReal.ofReal (r ^ (2 - (d : ℝ)))

lemma simFactor_ne_zero {r : ℝ} (hr : 0 < r) : simFactor d r ≠ 0 := by
  simp [simFactor, Real.rpow_pos_of_pos hr]

lemma simFactor_ne_top (r : ℝ) : simFactor d r ≠ ⊤ := ENNReal.ofReal_ne_top

lemma ofReal_inv_pow_div (hd : 1 ≤ d) {r : ℝ} (hr : 0 < r) :
    ENNReal.ofReal (r⁻¹ ^ (d - 1)) / ENNReal.ofReal r⁻¹ = simFactor d r := by
  rw [← ENNReal.ofReal_div_of_pos (inv_pos.2 hr), simFactor]
  congr 1
  have e : (2 : ℝ) - d = 1 - ((d - 1 : ℕ) : ℝ) := by push_cast [Nat.cast_sub hd]; ring
  rw [e, Real.rpow_sub hr, Real.rpow_one, Real.rpow_natCast, inv_pow, div_inv_eq_mul, inv_mul_eq_div]

lemma voronoiCond_image_simPt (hd : 1 ≤ d) {z : Euc d} {r : ℝ} (hr : 0 < r) (S : Set (Euc d)) (v w : Euc d) :
    voronoiCond (simPt z r '' S) (simPt z r v) (simPt z r w) = simFactor d r * voronoiCond S v w := by
  simp only [voronoiCond]
  rw [voronoiCell_image_simPt hr, voronoiCell_image_simPt hr, ← Set.image_inter (simPt_injective hr.ne'),
    euclideanHausdorffMeasure_image_simPt _ hr, norm_simPt_sub hr, ENNReal.ofReal_mul (inv_nonneg.2 hr.le),
    ← ofReal_inv_pow_div hd hr]
  rw [div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv, ENNReal.mul_inv (Or.inr ENNReal.ofReal_ne_top)
    (Or.inl ENNReal.ofReal_ne_top)]
  ring

lemma voronoiPi_image_simPt (hd : 1 ≤ d) {z : Euc d} {r : ℝ} (hr : 0 < r) (S : Set (Euc d)) (v : Euc d) :
    voronoiPi (simPt z r '' S) (simPt z r v) = simFactor d r * voronoiPi S v := by
  classical
  simp only [voronoiPi]
  rw [tsum_image (fun w => if w = simPt z r v then 0 else voronoiCond (simPt z r '' S) (simPt z r v) w)
    (simPt_injective hr.ne').injOn, ← ENNReal.tsum_mul_left]
  refine tsum_congr fun w => ?_
  simp only [(simPt_injective hr.ne').eq_iff]
  split_ifs
  · simp
  · exact voronoiCond_image_simPt hd hr S v w

lemma jumpProb_image_simPt (hd : 1 ≤ d) {z : Euc d} {r : ℝ} (hr : 0 < r) (S : Set (Euc d)) (v w : Euc d) :
    jumpProb (simPt z r '' S) (simPt z r v) (simPt z r w) = jumpProb S v w := by
  classical
  simp only [jumpProb, (simPt_injective hr.ne').mem_set_image, (simPt_injective hr.ne').ne_iff]
  split_ifs
  · rw [voronoiCond_image_simPt hd hr, voronoiPi_image_simPt hd hr,
      ENNReal.mul_div_mul_left _ _ (simFactor_ne_zero hr) (simFactor_ne_top r)]
  · rfl

/-- `S_{z,r} ν = r^{2-d} ν(z + r ·)`, as a measure: `r^{2-d}` times the image under `simPt z r`. -/
noncomputable def simMeasure (z : Euc d) (r : ℝ) (ν : Measure (Euc d)) : Measure (Euc d) :=
  simFactor d r • ν.map (simPt z r)

lemma simMeasure_image {z : Euc d} {r : ℝ} (hr : 0 < r) (ν : Measure (Euc d)) {A : Set (Euc d)} (hA : MeasurableSet A) :
    simMeasure z r ν (simPt z r '' A) = simFactor d r * ν A := by
  rw [simMeasure, Measure.smul_apply, smul_eq_mul,
    Measure.map_apply (measurable_simPt z r) ((measurableSet_image_simPt hr A).2 hA),
    (simPt_injective hr.ne').preimage_image]

lemma speedRatio_simMeasure (hd : 1 ≤ d) {z : Euc d} {r : ℝ} (hr : 0 < r) (ν : Measure (Euc d)) (S : Set (Euc d))
    (v : Euc d) : speedRatio (simMeasure z r ν) (simPt z r '' S) (simPt z r v) = speedRatio ν S v := by
  simp only [speedRatio]
  rw [voronoiCell_image_simPt hr, simMeasure_image hr ν (isClosed_voronoiCell S v).measurableSet,
    voronoiPi_image_simPt hd hr, ENNReal.mul_div_mul_left _ _ (simFactor_ne_zero hr) (simFactor_ne_top r)]

end GMCTilings.Environment
