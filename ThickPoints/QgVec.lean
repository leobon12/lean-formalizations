import ThickPoints.QgDefs

/-!
# Step M11: vectors of the white-noise space made from one function and its dilations

`slab S A r f x (s,y) = 1_{(1/S,1)}(s) A(s) f((x-y)/r(s))` with `f` bounded, supported in the unit ball, and `0 < r ≤ 1`.
* `memLp_slab`, `coeFn_vec`: no default values;
* `inner_slab`: `⟨F_x, F'_x'⟩ = ∫_{1/S}^1 A A' r^d ∫ f(z + (x-x')/r) f'(z) dz ds`;
* `norm_vec_sub_le`: a pointwise bound of a difference gives a bound of the norm.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Filter Topology Set Metric
open PositiveQMetric
open scoped ENNReal RealInnerProductSpace

namespace ThickPoints.Qg

variable {d : ℕ}

/-! ### `vec` -/

theorem coeFn_vec {F : ℝ × Space d → ℝ} (h : MemLp F 2 volume) : (vec F : ℝ × Space d → ℝ) =ᵐ[volume] F := by
  rw [vec, dite_eq_left h]
  exact MemLp.coeFn_toLp _

theorem inner_eq_integral {k k' : WhiteNoiseIndex d} {F F' : ℝ × Space d → ℝ} (h : (k : ℝ × Space d → ℝ) =ᵐ[volume] F) (h' : (k' : ℝ × Space d → ℝ) =ᵐ[volume] F') :
    ⟪k, k'⟫ = ∫ p, F p * F' p := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [h, h'] with p h1 h2
  rw [h1, h2, real_inner_eq_re_inner, RCLike.inner_apply]
  simp only [conj_trivial, mul_comm, RCLike.re_to_real]

/-- A pointwise bound on a set of finite measure gives a bound of the norm in `L²`. -/
theorem norm_sub_le_of_ae {k k' : WhiteNoiseIndex d} {F F' : ℝ × Space d → ℝ} (h : (k : ℝ × Space d → ℝ) =ᵐ[volume] F) (h' : (k' : ℝ × Space d → ℝ) =ᵐ[volume] F')
    {T : Set (ℝ × Space d)} (hT : MeasurableSet T) (hTf : volume T ≠ ⊤) {B : ℝ} (hB : 0 ≤ B) (hb : ∀ p ∈ T, |F p - F' p| ≤ B) (h0 : ∀ p, p ∉ T → F p = 0 ∧ F' p = 0) :
    ‖k - k'‖ ≤ B * √(volume.real T) := by
  have hc : ((k - k' : WhiteNoiseIndex d) : ℝ × Space d → ℝ) =ᵐ[volume] fun p => F p - F' p := by
    filter_upwards [Lp.coeFn_sub k k', h, h'] with p h1 h2 h3
    rw [h1, Pi.sub_apply, h2, h3]
  have h1 : ‖k - k'‖ ^ 2 ≤ B ^ 2 * volume.real T := by
    rw [← real_inner_self_eq_norm_sq, inner_eq_integral hc hc]
    have hpt : ∀ p, (F p - F' p) * (F p - F' p) ≤ T.indicator (fun _ => B ^ 2) p := fun p => by
      by_cases hp : p ∈ T
      · rw [indicator_of_mem hp, ← sq, ← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hb p hp) 2
      · rw [indicator_of_notMem hp, (h0 p hp).1, (h0 p hp).2]; norm_num
    refine (integral_mono_of_nonneg (Eventually.of_forall fun p => mul_self_nonneg _) ((integrable_indicator_iff hT).2 (integrableOn_const hTf)) (Eventually.of_forall hpt)).trans_eq ?_
    rw [integral_indicator hT, setIntegral_const, smul_eq_mul, mul_comm]
  rw [← Real.sqrt_sq hB, ← Real.sqrt_mul (sq_nonneg B)]
  exact Real.le_sqrt_of_sq_le h1

/-! ### Slabs -/

/-- `(s,y) ↦ 1_{(1/S,1)}(s) A(s) f((x-y)/r(s))`. -/
def slab (S : ℝ) (A r : ℝ → ℝ) (f : Space d → ℝ) (x : Space d) : ℝ × Space d → ℝ :=
  fun p => (Ioo S⁻¹ 1).indicator (fun s => A s * f ((r s)⁻¹ • (x - p.2))) p.1

/-- The admissible data of a slab. -/
structure Adm (S : ℝ) (A r : ℝ → ℝ) (f : Space d → ℝ) : Prop where
  mA : Measurable A
  mr : Measurable r
  mf : Measurable f
  bA : ∃ B, 0 ≤ B ∧ ∀ s ∈ Ioo S⁻¹ 1, |A s| ≤ B
  hr : ∀ s ∈ Ioo S⁻¹ 1, 0 < r s ∧ r s ≤ 1
  bf : ∃ M, 0 ≤ M ∧ ∀ x, |f x| ≤ M
  f0 : ∀ x, 1 ≤ ‖x‖ → f x = 0

variable {S : ℝ} {A A' r r' : ℝ → ℝ} {f f' : Space d → ℝ}

/-- The box `(1/S,1) × B̄(x,1)`. -/
def box (S : ℝ) (x : Space d) : Set (ℝ × Space d) := Ioo S⁻¹ 1 ×ˢ closedBall x 1

theorem measurableSet_box (x : Space d) : MeasurableSet (box S x) := measurableSet_Ioo.prod measurableSet_closedBall

theorem volume_box (x : Space d) : volume (box S x) = volume (Ioo S⁻¹ (1 : ℝ)) * volume (closedBall (0 : Space d) 1) := by
  rw [box, show (volume : Measure (ℝ × Space d)) = volume.prod volume from rfl, Measure.prod_prod, Measure.addHaar_closedBall_center]

theorem volume_box_ne_top (x : Space d) : volume (box S x) ≠ ⊤ := by
  rw [volume_box]; exact ENNReal.mul_ne_top (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top) measure_closedBall_lt_top.ne

theorem volume_real_box (x : Space d) : volume.real (box S x) = volume.real (box S (0 : Space d)) := by
  rw [Measure.real, Measure.real, volume_box, volume_box]

theorem arg_norm (h : Adm S A r f) {s : ℝ} (hs : s ∈ Ioo S⁻¹ 1) {x y : Space d} (hy : y ∉ closedBall x 1) : 1 ≤ ‖(r s)⁻¹ • (x - y)‖ := by
  rw [mem_closedBall, dist_comm, dist_eq_norm, not_le] at hy
  rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 (h.hr s hs).1.le)]
  exact one_le_mul_of_one_le_of_one_le ((one_le_inv₀ (h.hr s hs).1).2 (h.hr s hs).2) hy.le

theorem slab_of_mem {x : Space d} {p : ℝ × Space d} (hp : p.1 ∈ Ioo S⁻¹ 1) : slab S A r f x p = A p.1 * f ((r p.1)⁻¹ • (x - p.2)) := indicator_of_mem hp _

theorem slab_eq_zero (h : Adm S A r f) {x : Space d} {p : ℝ × Space d} (hp : p ∉ box S x) : slab S A r f x p = 0 := by
  by_cases h1 : p.1 ∈ Ioo S⁻¹ 1
  · have h2 : p.2 ∉ closedBall x 1 := fun h2 => hp (mk_mem_prod h1 h2)
    rw [slab_of_mem h1, h.f0 _ (arg_norm h h1 h2), mul_zero]
  · exact indicator_of_notMem h1 _

theorem measurable_slab (h : Adm S A r f) (x : Space d) : Measurable (slab S A r f x) := by
  have e : slab S A r f x = (Ioo S⁻¹ 1 ×ˢ univ).indicator fun p => A p.1 * f ((r p.1)⁻¹ • (x - p.2)) := by
    funext p
    by_cases h1 : p.1 ∈ Ioo S⁻¹ 1
    · rw [slab_of_mem h1, indicator_of_mem (mk_mem_prod h1 (mem_univ _))]
    · rw [slab, indicator_of_notMem h1, indicator_of_notMem fun hp => h1 (mem_prod.1 hp).1]
  rw [e]
  refine Measurable.indicator ?_ (measurableSet_Ioo.prod MeasurableSet.univ)
  exact (h.mA.comp measurable_fst).mul (h.mf.comp ((h.mr.comp measurable_fst).inv.smul (measurable_const.sub measurable_snd)))

theorem memLp_slab (h : Adm S A r f) (x : Space d) : MemLp (slab S A r f x) 2 volume := by
  obtain ⟨B, hB0, hB⟩ := h.bA
  obtain ⟨M, hM0, hM⟩ := h.bf
  have h1 : MemLp ((box S x).indicator fun _ => B * M) 2 volume := memLp_indicator_const 2 (measurableSet_box x) (B * M) (Or.inr (volume_box_ne_top x))
  refine h1.mono (measurable_slab h x).aestronglyMeasurable (Eventually.of_forall fun p => ?_)
  by_cases hp : p ∈ box S x
  · rw [indicator_of_mem hp, slab_of_mem (mem_prod.1 hp).1, norm_mul, Real.norm_of_nonneg (mul_nonneg hB0 hM0)]
    exact mul_le_mul (hB _ (mem_prod.1 hp).1) (hM _) (norm_nonneg _) hB0
  · rw [slab_eq_zero h hp, norm_zero]; exact norm_nonneg _

theorem coeFn_slab (h : Adm S A r f) (x : Space d) : (vec (slab S A r f x) : ℝ × Space d → ℝ) =ᵐ[volume] slab S A r f x := coeFn_vec (memLp_slab h x)

theorem integral_dilate (f f' : Space d → ℝ) {t : ℝ} (ht : 0 < t) (x x' : Space d) :
    ∫ y, f (t⁻¹ • (x - y)) * f' (t⁻¹ • (x' - y)) = t ^ d * ∫ z, f (z + t⁻¹ • (x - x')) * f' z := by
  have e := integral_sub_left_eq_self (fun y => f (t⁻¹ • (y + (x - x'))) * f' (t⁻¹ • y)) volume x'
  have e2 := Measure.integral_comp_inv_smul_of_nonneg volume (fun z : Space d => f (z + t⁻¹ • (x - x')) * f' z) ht.le
  rw [finrank_euclideanSpace_fin, smul_eq_mul] at e2
  rw [← e2]
  simp only [smul_add] at e
  rw [← e]
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  simp only [← smul_add]
  congr 3; abel

/-- **The inner product of two slabs with the same scales.** -/
theorem inner_slab (h : Adm S A r f) (h' : Adm S A' r f') (x x' : Space d) :
    ⟪vec (slab S A r f x), vec (slab S A' r f' x')⟫ = ∫ s in Ioo S⁻¹ 1, A s * A' s * r s ^ d * ∫ z, f (z + (r s)⁻¹ • (x - x')) * f' z := by
  have h2 : Integrable (fun p => slab S A r f x p * slab S A' r f' x' p) (volume.prod volume) := (memLp_slab h x).integrable_mul (memLp_slab h' x')
  rw [inner_eq_integral (coeFn_slab h x) (coeFn_slab h' x'), show (volume : Measure (ℝ × Space d)) = volume.prod volume from rfl, integral_prod _ h2,
    ← integral_indicator measurableSet_Ioo]
  refine integral_congr_ae (Eventually.of_forall fun s => ?_)
  by_cases hs : s ∈ Ioo S⁻¹ 1
  · simp only [slab, indicator_of_mem hs]
    rw [mul_assoc, ← integral_dilate f f' (h.hr s hs).1, ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    simp only; ring
  · simp only [slab, indicator_of_notMem hs, zero_mul, integral_zero]

/-- Two slabs at a distance larger than `2` are orthogonal. -/
theorem inner_slab_far (h : Adm S A r f) (h' : Adm S A' r f') {x x' : Space d} (hx : 2 < ‖x - x'‖) : ⟪vec (slab S A r f x), vec (slab S A' r f' x')⟫ = 0 := by
  rw [inner_slab h h']
  refine (setIntegral_congr_fun (g := fun _ => (0 : ℝ)) measurableSet_Ioo fun s hs => ?_).trans (integral_zero _ _)
  have h1 : ∀ z, f (z + (r s)⁻¹ • (x - x')) * f' z = 0 := fun z => by
    rcases le_total 1 ‖z‖ with hz | hz
    · rw [h'.f0 z hz, mul_zero]
    · have h2 : 2 < ‖(r s)⁻¹ • (x - x')‖ := by
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 (h.hr s hs).1.le)]
        exact hx.trans_le (le_mul_of_one_le_left (norm_nonneg _) ((one_le_inv₀ (h.hr s hs).1).2 (h.hr s hs).2))
      have h3 : ‖(r s)⁻¹ • (x - x')‖ ≤ ‖z + (r s)⁻¹ • (x - x')‖ + ‖z‖ := by simpa using norm_sub_le (z + (r s)⁻¹ • (x - x')) z
      rw [h.f0 _ (by linarith), zero_mul]
  simp only [h1, integral_zero, mul_zero]

/-- A slab of a Lipschitz function is Lipschitz in the point. -/
theorem norm_slab_sub_le (h : Adm S A r f) {L ρ : ℝ} (hL0 : 0 ≤ L) (hρ : 0 < ρ) (hL : ∀ x y, |f x - f y| ≤ L * ‖x - y‖) (hr : ∀ s ∈ Ioo S⁻¹ 1, ρ ≤ r s) :
    ∃ C, 0 ≤ C ∧ ∀ x x' : Space d, ‖vec (slab S A r f x) - vec (slab S A r f x')‖ ≤ C * ‖x - x'‖ := by
  obtain ⟨B, hB0, hB⟩ := h.bA
  refine ⟨B * (L * ρ⁻¹) * √(2 * volume.real (box S (0 : Space d))), by positivity, fun x x' => ?_⟩
  have hT : volume (box S x ∪ box S x') ≠ ⊤ := measure_union_ne_top (volume_box_ne_top x) (volume_box_ne_top x')
  have h1 := norm_sub_le_of_ae (coeFn_slab h x) (coeFn_slab h x') ((measurableSet_box x).union (measurableSet_box x')) hT (B := B * (L * ρ⁻¹) * ‖x - x'‖) (by positivity) (fun p hp => ?_)
    fun p hp => ⟨slab_eq_zero h fun hq => hp (Or.inl hq), slab_eq_zero h fun hq => hp (Or.inr hq)⟩
  · have h2 : volume.real (box S x ∪ box S x') ≤ 2 * volume.real (box S (0 : Space d)) := by
      refine (measureReal_union_le _ _).trans_eq ?_
      rw [volume_real_box x, volume_real_box x']; ring
    refine h1.trans ((mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt h2) (by positivity)).trans_eq ?_)
    ring
  · have hs : p.1 ∈ Ioo S⁻¹ 1 := hp.elim (fun h => (mem_prod.1 h).1) fun h => (mem_prod.1 h).1
    rw [slab_of_mem hs, slab_of_mem hs, ← mul_sub, abs_mul, mul_assoc]
    refine mul_le_mul (hB _ hs) ((hL _ _).trans ?_) (abs_nonneg _) hB0
    rw [← smul_sub, sub_sub_sub_cancel_right, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 (h.hr _ hs).1.le), ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (inv_anti₀ hρ (hr _ hs)) hL0) (norm_nonneg _)

end ThickPoints.Qg
