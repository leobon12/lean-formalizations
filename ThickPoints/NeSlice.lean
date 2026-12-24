import ThickPoints.NeOverlap
import ThickPoints.SkelRT1

/-! # Step F9a, part 2: the pinned kernel and its Gram function

`ker K ι x (u,y) = u^{-(d+1)/2} (K((ι x - y)/u) - 1_{u ≥ 1} K((ι 0 - y)/u))` for `u > 0`, so `traceFun K ι φ p = ∫ φ(x) ker K ι x p dx`.
For `x ≠ x'`: `∫ ker x · ker x' = c - log ‖x - x'‖ - A(ι x - ι 0) - A(ι x' - ι 0)`, with a bound for the integral of the absolute value. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory Filter Topology Set
open PositiveQMetric
open HigherDimLFPP (scaleKernel)

namespace ThickPoints.Ne

variable {d j : ℕ} {K : Space d → ℝ} {ι : Space j →ᵃⁱ[ℝ] Space d}

variable (K ι) in
/-- The pinned kernel at the point `x` of the plane. -/
def ker (x : Space j) (p : ℝ × Space d) : ℝ :=
  if 0 < p.1 then scaleKernel K p.1 (ι x - p.2) - (if 1 ≤ p.1 then scaleKernel K p.1 (ι 0 - p.2) else 0) else 0

theorem traceFun_eq (φ : Space j → ℝ) (p : ℝ × Space d) : RT1.traceFun K ι φ p = ∫ x, φ x * ker K ι x p := by
  unfold RT1.traceFun ker scaleKernel
  split_ifs with h h1
  · rw [← integral_const_mul]; congr 1; funext x; ring
  · rw [← integral_const_mul]; congr 1; funext x; ring
  · simp only [mul_zero, integral_zero]

theorem measurable_ker (hK : IsBandKernel K) : Measurable fun q : Space j × (ℝ × Space d) => ker K ι q.1 q.2 := by
  have hu : Measurable fun q : Space j × (ℝ × Space d) => q.2.1 := measurable_fst.comp measurable_snd
  have hy : Measurable fun q : Space j × (ℝ × Space d) => q.2.2 := measurable_snd.comp measurable_snd
  have hx : Measurable fun q : Space j × (ℝ × Space d) => ι q.1 := ι.continuous.measurable.comp measurable_fst
  have h : ∀ g : Space j × (ℝ × Space d) → Space d, Measurable g → Measurable fun q => scaleKernel K q.2.1 (g q - q.2.2) := fun g hg => by
    unfold scaleKernel
    exact (hu.pow_const _).mul (hK.measurable.comp (hu.inv.smul (hg.sub hy)))
  exact Measurable.ite (measurableSet_lt measurable_const hu)
    ((h _ hx).sub (Measurable.ite (measurableSet_le measurable_const hu) (h _ measurable_const) measurable_const)) measurable_const

theorem overlap_neg (hK : IsBandKernel K) (v : Space d) : overlap K (-v) = overlap K v := overlap_eq_of_norm_eq hK (norm_neg v)

/-- The slice at `u > 0`: integrable, with its integral. -/
theorem slice (hK : IsBandKernel K) (x x' : Space j) {u : ℝ} (hu : 0 < u) :
    Integrable (fun y => ker K ι x (u, y) * ker K ι x' (u, y)) ∧
      ∫ y, ker K ι x (u, y) * ker K ι x' (u, y) = prof K (ι x - ι x') u - far K (ι x - ι 0) u - far K (ι x' - ι 0) u := by
  have i := fun z w : Space d => ST.integrable_scaleKernel_mul hK hu z w
  have e : ∀ z w : Space d, ∫ y, scaleKernel K u (z - y) * scaleKernel K u (w - y) = overlap K (u⁻¹ • (z - w)) / u := fun z w => HigherDimLFPP.integral_scaleKernel_mul (κ := K) hu z w
  unfold ker prof far
  simp only [hu, ite_true]
  by_cases h : 1 ≤ u
  · simp only [h, ite_true]
    have e1 : ∀ y, (scaleKernel K u (ι x - y) - scaleKernel K u (ι 0 - y)) * (scaleKernel K u (ι x' - y) - scaleKernel K u (ι 0 - y)) =
        scaleKernel K u (ι x - y) * scaleKernel K u (ι x' - y) - scaleKernel K u (ι x - y) * scaleKernel K u (ι 0 - y) -
          (scaleKernel K u (ι x' - y) * scaleKernel K u (ι 0 - y) - scaleKernel K u (ι 0 - y) * scaleKernel K u (ι 0 - y)) := fun y => by ring
    simp only [e1]
    have i1 : Integrable fun y => scaleKernel K u (ι x - y) * scaleKernel K u (ι x' - y) - scaleKernel K u (ι x - y) * scaleKernel K u (ι 0 - y) := (i _ _).sub (i _ _)
    have i2 : Integrable fun y => scaleKernel K u (ι x' - y) * scaleKernel K u (ι 0 - y) - scaleKernel K u (ι 0 - y) * scaleKernel K u (ι 0 - y) := (i _ _).sub (i _ _)
    refine ⟨i1.sub i2, ?_⟩
    rw [integral_sub i1 i2, integral_sub (i _ _) (i _ _), integral_sub (i _ _) (i _ _), e, e, e, e, sub_self, smul_zero, ST.overlap_zero hK]
    ring
  · simp only [h, ite_false, sub_zero]
    exact ⟨i _ _, e _ _⟩

/-- The slice of the absolute value. -/
theorem slice_abs (hK : IsBandKernel K) (x x' : Space j) {u : ℝ} (hu : 0 < u) :
    ∫ y, ‖ker K ι x (u, y) * ker K ι x' (u, y)‖ ≤ |prof K (ι x - ι x') u| + |far K (ι x - ι 0) u| + |far K (ι x' - ι 0) u| := by
  by_cases h : 1 ≤ u
  · have h1 := slice (ι := ι) hK x x hu
    have h2 := slice (ι := ι) hK x' x' hu
    have h3 : ∫ y, ‖ker K ι x (u, y) * ker K ι x' (u, y)‖ ≤ ∫ y, (ker K ι x (u, y) * ker K ι x (u, y) + ker K ι x' (u, y) * ker K ι x' (u, y)) / 2 := by
      refine integral_mono (slice hK x x' hu).1.norm ((h1.1.add h2.1).div_const 2) fun y => ?_
      simp only [Real.norm_eq_abs, abs_mul]
      nlinarith [sq_nonneg (|ker K ι x (u, y)| - |ker K ι x' (u, y)|), abs_mul_abs_self (ker K ι x (u, y)), abs_mul_abs_self (ker K ι x' (u, y))]
    rw [integral_div, integral_add h1.1 h2.1, h1.2, h2.2, sub_self, sub_self] at h3
    have h4 : prof K (0 : Space d) u = 0 := by
      unfold prof; rw [smul_zero, ST.overlap_zero hK, ite_eq_left h, sub_self, zero_div]
    rw [h4] at h3
    rw [abs_of_nonpos (far_nonpos hK (ι x - ι 0) u), abs_of_nonpos (far_nonpos hK (ι x' - ι 0) u)]
    have := abs_nonneg (prof K (ι x - ι x') u)
    linarith
  · have h0 : ∀ z y, 0 ≤ ker K ι z (u, y) := fun z y => by
      unfold ker
      simp only [hu, h, ite_true, ite_false, sub_zero]
      exact mul_nonneg (Real.rpow_nonneg hu.le _) (hK.nonneg _)
    have h1 : ∀ y, ‖ker K ι x (u, y) * ker K ι x' (u, y)‖ = ker K ι x (u, y) * ker K ι x' (u, y) := fun y => by
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (h0 _ _) (h0 _ _))]
    simp only [h1]
    rw [(slice hK x x' hu).2]
    have h2 : ∀ w, far K w u = 0 := fun w => by unfold far; rw [ite_eq_right h]
    rw [h2, h2, sub_zero, sub_zero, abs_zero, add_zero, add_zero]
    exact le_abs_self _

theorem ker_of_nonpos (x : Space j) {u : ℝ} (hu : ¬ 0 < u) (y : Space d) : ker K ι x (u, y) = 0 := by
  unfold ker; exact ite_eq_right hu

/-- **The Gram function of the pinned kernel**, one constant `c` for all planes. -/
theorem exists_gram (hK : IsBandKernel K) : ∃ c : ℝ, ∀ {j : ℕ} (ι : Space j →ᵃⁱ[ℝ] Space d) (x x' : Space j), x ≠ x' →
    Integrable (fun p : ℝ × Space d => ker K ι x p * ker K ι x' p) ∧
    ∫ p, ker K ι x p * ker K ι x' p = c - Real.log ‖x - x'‖ - farInt K (ι x - ι 0) - farInt K (ι x' - ι 0) ∧
    ∫ p, ‖ker K ι x p * ker K ι x' p‖ ≤ c - Real.log ‖x - x'‖ - 2 * farInt K (ι x - ι x') - farInt K (ι x - ι 0) - farInt K (ι x' - ι 0) := by
  obtain ⟨c, hc⟩ := exists_integral_prof hK
  refine ⟨c, fun {j} ι x x' hx => ?_⟩
  have hw : ι x - ι x' ≠ 0 := sub_ne_zero.2 (ι.injective.ne hx)
  have hn : ‖ι x - ι x'‖ = ‖x - x'‖ := by rw [← dist_eq_norm, ι.dist_map, dist_eq_norm]
  have hc' := hc _ hw
  rw [hn] at hc'
  have iP := integrableOn_prof hK hw
  have iF := integrableOn_far hK
  have hm : Measurable fun p : ℝ × Space d => ker K ι x p * ker K ι x' p :=
    ((measurable_ker hK).comp (measurable_const.prodMk measurable_id)).mul ((measurable_ker hK).comp (measurable_const.prodMk measurable_id))
  set b : ℝ → ℝ := fun u => |prof K (ι x - ι x') u| + |far K (ι x - ι 0) u| + |far K (ι x' - ι 0) u| with hb
  have ib : IntegrableOn b (Ioi 0) := (iP.abs.add (iF _).abs).add (iF _).abs
  have s0 : ∀ u, ¬ 0 < u → ∫ y, ‖ker K ι x (u, y) * ker K ι x' (u, y)‖ = 0 := fun u hu => by
    simp only [ker_of_nonpos _ hu, mul_zero, norm_zero, integral_zero]
  have hle : ∀ u, ∫ y, ‖ker K ι x (u, y) * ker K ι x' (u, y)‖ ≤ (Ioi (0 : ℝ)).indicator b u := fun u => by
    by_cases hu : 0 < u
    · rw [indicator_of_mem (mem_Ioi.2 hu)]; exact slice_abs hK x x' hu
    · rw [s0 u hu, indicator_of_notMem (by simpa using hu)]
  have ib' : Integrable ((Ioi (0 : ℝ)).indicator b) := (integrable_indicator_iff measurableSet_Ioi).2 ib
  have iN : Integrable fun u : ℝ => ∫ y, ‖ker K ι x (u, y) * ker K ι x' (u, y)‖ := by
    refine ib'.mono' ?_ (Eventually.of_forall fun u => ?_)
    · exact (hm.norm.stronglyMeasurable.integral_prod_right' (ν := (volume : Measure (Space d)))).aestronglyMeasurable
    · rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun y => norm_nonneg _)]; exact hle u
  have I : Integrable (fun p : ℝ × Space d => ker K ι x p * ker K ι x' p) (volume.prod volume) := by
    refine (integrable_prod_iff hm.aestronglyMeasurable).2 ⟨Eventually.of_forall fun u => ?_, iN⟩
    by_cases hu : 0 < u
    · exact (slice hK x x' hu).1
    · simp only [ker_of_nonpos _ hu, mul_zero]; exact integrable_zero _ _ _
  refine ⟨I, ?_, ?_⟩
  · rw [show (volume : Measure (ℝ × Space d)) = volume.prod volume from rfl, integral_prod _ I]
    have h1 : ∀ u, ∫ y, ker K ι x (u, y) * ker K ι x' (u, y) =
        (Ioi (0 : ℝ)).indicator (fun u => prof K (ι x - ι x') u - far K (ι x - ι 0) u - far K (ι x' - ι 0) u) u := fun u => by
      by_cases hu : 0 < u
      · rw [indicator_of_mem (mem_Ioi.2 hu)]; exact (slice hK x x' hu).2
      · rw [indicator_of_notMem (by simpa using hu)]; simp only [ker_of_nonpos _ hu, mul_zero, integral_zero]
    simp only [h1]
    have iPF : IntegrableOn (fun u => prof K (ι x - ι x') u - far K (ι x - ι 0) u) (Ioi 0) := iP.sub (iF _)
    rw [integral_indicator measurableSet_Ioi, integral_sub iPF (iF _), integral_sub iP (iF _), hc']
    rfl
  · rw [show (volume : Measure (ℝ × Space d)) = volume.prod volume from rfl, integral_prod _ I.norm]
    refine (integral_mono iN ib' hle).trans (le_of_eq ?_)
    rw [integral_indicator measurableSet_Ioi]
    have h2 : ∀ u ∈ Ioi (0 : ℝ), b u = prof K (ι x - ι x') u - 2 * far K (ι x - ι x') u - far K (ι x - ι 0) u - far K (ι x' - ι 0) u := fun u hu => by
      simp only [hb]
      rw [abs_prof hK _ hu, abs_of_nonpos (far_nonpos hK _ u), abs_of_nonpos (far_nonpos hK _ u)]; ring
    have j1 : IntegrableOn (fun u => prof K (ι x - ι x') u - 2 * far K (ι x - ι x') u) (Ioi 0) := iP.sub ((iF _).const_mul 2)
    have j2 : IntegrableOn (fun u => prof K (ι x - ι x') u - 2 * far K (ι x - ι x') u - far K (ι x - ι 0) u) (Ioi 0) := j1.sub (iF _)
    rw [setIntegral_congr_fun measurableSet_Ioi h2, integral_sub j2 (iF _), integral_sub j1 (iF _), integral_sub iP ((iF _).const_mul 2), integral_const_mul, hc']
    rfl

end ThickPoints.Ne
