import StrongConfluence.NoiShift
import StrongConfluence.NoiMain
import StrongConfluence.NrmCubes

/-!
# The reserved directions, part 1: reserved directions of the noise and their fields

For a centre `z`, a side `r > 0` and a label `j : Fin 2`:

| notion | Lean |
|---|---|
| the disjoint intervals `I_1, I_2 ⊆ [A_*, (3/2)A_*]` | `win A j`, `j : Fin 2` |
| the box `rI_j × B_{ε_* r}(z)` (scale first) | `box A ε z r j` |
| the unit vector `e_{C,j}` | `dir A ε z r j` (`norm_dir`) |
| the field `g_{C,j}` | `bump K (Ioi 0) (dir A ε z r j)` `= prof K A ε j ((· - z)/r)` (`bump_dir`) |
| the two fixed functions | `prof K A ε j` |

Here `z`, `r` are arbitrary; the dyadic cubes are in `ResCube.lean`.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Filter Topology Set
open PositiveQMetric NonposCharge NonposCharge.Proofs
open HigherDimLFPP (scaleKernel)
open StrongConfluence.Noi
open scoped NNReal ENNReal RealInnerProductSpace

namespace StrongConfluence.Res

variable {d : ℕ} {A ε r : ℝ} {z : Space d} {j : Fin 2}

/-- the interval `I_j` -/
def win (A : ℝ) (j : Fin 2) : Set ℝ := Ico (A * (1 + (j : ℕ) / 4)) (A * (1 + ((j : ℕ) + 1) / 4))

/-- the unit box `I_j × B_ε(0)` -/
def box0 (d : ℕ) (A ε : ℝ) (j : Fin 2) : Set (ℝ × Space d) := win A j ×ˢ Metric.ball 0 ε

/-- the box `rI_j × B_{εr}(z)` -/
def box (A ε : ℝ) (z : Space d) (r : ℝ) (j : Fin 2) : Set (ℝ × Space d) := {p | (r⁻¹ * p.1, r⁻¹ • (p.2 - z)) ∈ box0 d A ε j}

theorem win_subset (hA : 0 < A) (j : Fin 2) : win A j ⊆ Ico A (3 / 2 * A) := fun t ht => by
  have h0 : (0 : ℝ) ≤ (j : ℕ) := Nat.cast_nonneg _
  have h1 : ((j : ℕ) : ℝ) ≤ 1 := by exact_mod_cast Nat.lt_succ_iff.1 j.2
  exact ⟨by nlinarith [ht.1], by nlinarith [ht.2]⟩

theorem disjoint_win (hA : 0 < A) {j j' : Fin 2} (h : j ≠ j') : Disjoint (win A j) (win A j') := by
  refine disjoint_left.2 fun t h1 h2 => ?_
  have h3 : ∀ {a b : Fin 2}, a < b → t ∈ win A a → t ∈ win A b → False := fun {a b} hab ha hb => by
    have h4 : ((a : ℕ) : ℝ) + 1 ≤ (b : ℕ) := by exact_mod_cast hab
    have := ha.2.trans_le ((mul_le_mul_of_nonneg_left (by linarith) hA.le).trans hb.1)
    exact lt_irrefl _ this
  rcases lt_or_gt_of_ne h with h | h
  · exact h3 h h1 h2
  · exact h3 h h2 h1

theorem measurableSet_box0 (d : ℕ) (A ε : ℝ) (j : Fin 2) : MeasurableSet (box0 d A ε j) := measurableSet_Ico.prod Metric.isOpen_ball.measurableSet

theorem measurableSet_box (A ε : ℝ) (z : Space d) (r : ℝ) (j : Fin 2) : MeasurableSet (box A ε z r j) := by
  have h : Measurable fun p : ℝ × Space d => (r⁻¹ * p.1, r⁻¹ • (p.2 - z)) := by fun_prop
  exact h (measurableSet_box0 d A ε j)

theorem volume_box0_ne_top (d : ℕ) (A ε : ℝ) (j : Fin 2) : volume (box0 d A ε j) ≠ ∞ := by
  rw [box0, Measure.volume_eq_prod, Measure.prod_prod]
  exact ENNReal.mul_ne_top (by rw [win, Real.volume_Ico]; exact ENNReal.ofReal_ne_top) Metric.isBounded_ball.measure_lt_top.ne

theorem volume_box0_pos (d : ℕ) (hA : 0 < A) (hε : 0 < ε) (j : Fin 2) : 0 < volume.real (box0 d A ε j) := by
  refine ENNReal.toReal_pos ?_ (volume_box0_ne_top d A ε j)
  rw [box0, Measure.volume_eq_prod, Measure.prod_prod]
  refine mul_ne_zero ?_ (Metric.measure_ball_pos _ _ hε).ne'
  rw [win, Real.volume_Ico]
  exact (ENNReal.ofReal_pos.2 (by nlinarith)).ne'

/-! ### Change of variables -/

theorem finrank_noise (d : ℕ) : Module.finrank ℝ (ℝ × Space d) = d + 1 := by
  rw [Module.finrank_prod, Module.finrank_self, finrank_euclideanSpace_fin, add_comm]

theorem isAddHaar_noise (d : ℕ) : (volume : Measure (ℝ × Space d)).IsAddHaarMeasure := by rw [Measure.volume_eq_prod]; infer_instance

/-- `∫ F(p) dp = r^{d+1} ∫ F(rs, z + rv) ds dv` -/
theorem integral_aff (hr : 0 < r) (z : Space d) (F : ℝ × Space d → ℝ) : ∫ p, F p = r ^ (d + 1) * ∫ q : ℝ × Space d, F (r * q.1, z + r • q.2) := by
  have := isAddHaar_noise d
  have h1 := Measure.integral_comp_smul (volume : Measure (ℝ × Space d)) (fun p => F ((0, z) + p)) r
  rw [finrank_noise, integral_add_left_eq_self (μ := (volume : Measure (ℝ × Space d))) F, abs_of_pos (by positivity), smul_eq_mul] at h1
  have h2 : (fun q : ℝ × Space d => F ((0, z) + r • q)) = fun q => F (r * q.1, z + r • q.2) := funext fun q => by
    congr 1; ext <;> simp
  rw [h2] at h1
  rw [h1, ← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul]

theorem aff_mem_box (hr : 0 < r) (q : ℝ × Space d) : (r * q.1, z + r • q.2) ∈ box A ε z r j ↔ q ∈ box0 d A ε j := by
  have h : (r⁻¹ * (r * q.1), r⁻¹ • (z + r • q.2 - z)) = q := by
    ext1
    · exact inv_mul_cancel_left₀ hr.ne' _
    · rw [add_sub_cancel_left]; exact inv_smul_smul₀ hr.ne' _
  change (r⁻¹ * (r * q.1), r⁻¹ • (z + r • q.2 - z)) ∈ box0 d A ε j ↔ _
  rw [h]

theorem mem_box (hr : 0 < r) {p : ℝ × Space d} : p ∈ box A ε z r j ↔ r⁻¹ * p.1 ∈ win A j ∧ ‖p.2 - z‖ < ε * r := by
  change r⁻¹ * p.1 ∈ win A j ∧ r⁻¹ • (p.2 - z) ∈ Metric.ball (0 : Space d) ε ↔ _
  rw [mem_ball_zero_iff, norm_smul, norm_inv, Real.norm_of_nonneg hr.le, inv_mul_lt_iff₀ hr, mul_comm r ε]

theorem fst_mem_of_box (hA : 0 < A) (hr : 0 < r) {p : ℝ × Space d} (h : p ∈ box A ε z r j) : p.1 ∈ Ico (r * A) (r * (3 / 2 * A)) := by
  have h1 := win_subset hA j ((mem_box hr).1 h).1
  exact ⟨(le_inv_mul_iff₀ hr).1 h1.1, (inv_mul_lt_iff₀ hr).1 h1.2⟩

theorem lintegral_box (hr : 0 < r) : volume.real (box A ε z r j) = r ^ (d + 1) * volume.real (box0 d A ε j) := by
  have h := integral_aff hr z ((box A ε z r j).indicator fun _ => (1 : ℝ))
  rw [integral_indicator_const _ (measurableSet_box A ε z r j), smul_eq_mul, mul_one] at h
  rw [h]; congr 1
  have h2 : (fun q : ℝ × Space d => (box A ε z r j).indicator (fun _ => (1 : ℝ)) (r * q.1, z + r • q.2)) = (box0 d A ε j).indicator fun _ => 1 := funext fun q => by
    by_cases hq : q ∈ box0 d A ε j
    · rw [indicator_of_mem hq, indicator_of_mem ((aff_mem_box hr q).2 hq)]
    · rw [indicator_of_notMem hq, indicator_of_notMem fun h => hq ((aff_mem_box hr q).1 h)]
  rw [h2, integral_indicator_const _ (measurableSet_box0 d A ε j), smul_eq_mul, mul_one]

theorem volume_box_ne_top (hA : 0 < A) (hr : 0 < r) : volume (box A ε z r j) ≠ ∞ := by
  refine ((Metric.isBounded_Icc (r * A) (r * (3 / 2 * A))).prod (Metric.isBounded_closedBall (x := z) (r := ε * r))).subset (fun p hp => ?_) |>.measure_lt_top.ne
  exact ⟨Ico_subset_Icc_self (fst_mem_of_box hA hr hp), mem_closedBall_iff_norm.2 ((mem_box hr).1 hp).2.le⟩

/-! ### The unit vectors -/

/-- the constant `|I_j × B_ε|^{-1/2}` -/
def cst (d : ℕ) (A ε : ℝ) (j : Fin 2) : ℝ := (√(volume.real (box0 d A ε j)))⁻¹

theorem cst_pos (d : ℕ) (hA : 0 < A) (hε : 0 < ε) (j : Fin 2) : 0 < cst d A ε j := inv_pos.2 (Real.sqrt_pos.2 (volume_box0_pos d hA hε j))

/-- the unit vector `e_{C,j}`; the default value `0` is for `r ≤ 0` or `A ≤ 0` only -/
def dir (A ε : ℝ) (z : Space d) (r : ℝ) (j : Fin 2) : WhiteNoiseIndex d := by
  classical exact if h : 0 < A ∧ 0 < r then indicatorConstLp 2 (measurableSet_box A ε z r j) (volume_box_ne_top h.1 h.2) (r ^ (-((d : ℝ) + 1) / 2) * cst d A ε j) else 0

theorem dir_eq (hA : 0 < A) (hr : 0 < r) : dir A ε z r j = indicatorConstLp 2 (measurableSet_box A ε z r j) (volume_box_ne_top hA hr) (r ^ (-((d : ℝ) + 1) / 2) * cst d A ε j) := by
  rw [dir, dite_eq_left ⟨hA, hr⟩]

theorem coeFn_dir (hA : 0 < A) (hr : 0 < r) : (dir A ε z r j : ℝ × Space d → ℝ) =ᵐ[volume] (box A ε z r j).indicator fun _ => r ^ (-((d : ℝ) + 1) / 2) * cst d A ε j := by
  rw [dir_eq hA hr]; exact indicatorConstLp_coeFn

theorem rpow_half_mul (hr : 0 < r) (d : ℕ) : r ^ (-((d : ℝ) + 1) / 2) * r ^ (-((d : ℝ) + 1) / 2) = (r ^ (d + 1))⁻¹ := by
  rw [← Real.rpow_add hr, ← Real.rpow_natCast, ← Real.rpow_neg hr.le]; congr 1; push_cast; ring

theorem norm_dir (hA : 0 < A) (hε : 0 < ε) (hr : 0 < r) : ‖dir A ε z r j‖ = 1 := by
  have h1 := volume_box0_pos d hA hε j
  have h2 : ⟪dir A ε z r j, dir A ε z r j⟫ = 1 := by
    rw [inner_eq_integral]
    have : ∀ᵐ p ∂(volume : Measure (ℝ × Space d)), dir A ε z r j p * dir A ε z r j p = (box A ε z r j).indicator (fun _ => (r ^ (d + 1))⁻¹ * (volume.real (box0 d A ε j))⁻¹) p := by
      filter_upwards [coeFn_dir (z := z) (ε := ε) (j := j) hA hr] with p hp
      rw [hp]
      by_cases h : p ∈ box A ε z r j
      · rw [indicator_of_mem h, indicator_of_mem h, mul_mul_mul_comm, rpow_half_mul hr, cst, ← mul_inv, Real.mul_self_sqrt h1.le]
      · rw [indicator_of_notMem h, indicator_of_notMem h, mul_zero]
    rw [integral_congr_ae this, integral_indicator_const _ (measurableSet_box A ε z r j), lintegral_box hr, smul_eq_mul]
    field_simp
  rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, ← real_inner_self_eq_norm_sq, h2, one_pow]

/-- boxes which are disjoint give orthogonal vectors -/
theorem inner_dir_eq_zero (hA : 0 < A) {z' : Space d} {r' : ℝ} {j' : Fin 2} (hr : 0 < r) (hr' : 0 < r') (h : Disjoint (box A ε z r j) (box A ε z' r' j')) :
    ⟪dir A ε z r j, dir A ε z' r' j'⟫ = 0 := by
  rw [inner_eq_integral]
  refine integral_eq_zero_of_ae ?_
  filter_upwards [coeFn_dir (z := z) (ε := ε) (j := j) hA hr, coeFn_dir (z := z') (ε := ε) (j := j') hA hr'] with p h1 h2
  rw [h1, h2]
  by_cases hp : p ∈ box A ε z r j
  · rw [indicator_of_notMem (disjoint_left.1 h hp), mul_zero]; rfl
  · rw [indicator_of_notMem hp, zero_mul]; rfl

theorem isBoxed_dir (hA : 0 < A) (hr : 0 < r) (ε : ℝ) (z : Space d) (j : Fin 2) : IsBoxed (dir A ε z r j) (r * A) (r * (3 / 2 * A)) (‖z‖ + ε * r) := by
  refine ⟨mul_pos hr hA, ?_⟩
  filter_upwards [coeFn_dir (z := z) (ε := ε) (j := j) hA hr] with p hp hn
  rw [hp]
  refine indicator_of_notMem (fun h => hn ⟨Ico_subset_Icc_self (fst_mem_of_box hA hr h), ?_⟩) _
  have h1 := norm_add_le (p.2 - z) z
  rw [sub_add_cancel] at h1
  linarith [((mem_box hr).1 h).2]

/-! ### The fields -/

/-- the two fixed functions -/
def prof (K : NoiseKernel d) (A ε : ℝ) (j : Fin 2) (u : Space d) : ℝ := cst d A ε j * ∫ q in box0 d A ε j, scaleKernel K.1 q.1 (u - q.2)

theorem scaleKernel_scale (K : NoiseKernel d) (hr : 0 < r) {t : ℝ} (ht : 0 < t) (v : Space d) : scaleKernel K.1 (r * t) v = r ^ (-((d : ℝ) + 1) / 2) * scaleKernel K.1 t (r⁻¹ • v) := by
  rw [scaleKernel, scaleKernel, Real.mul_rpow hr.le ht.le, mul_assoc, mul_inv, mul_comm r⁻¹, mul_smul]

/-- **`g_{C,j}` is the rescaled translate of a fixed function.** -/
theorem bump_dir (K : NoiseKernel d) (hA : 0 < A) (hr : 0 < r) (ε : ℝ) (z : Space d) (j : Fin 2) (x : Space d) :
    bump K (Ioi 0) (dir A ε z r j) x = prof K A ε j (r⁻¹ • (x - z)) := by
  have h1 : bump K (Ioi 0) (dir A ε z r j) x = ∫ p : ℝ × Space d, (box A ε z r j).indicator (fun p => scaleKernel K.1 p.1 (x - p.2) * (r ^ (-((d : ℝ) + 1) / 2) * cst d A ε j)) p := by
    rw [bump_eq K measurableSet_Ioi]
    refine integral_congr_ae ?_
    filter_upwards [coeFn_dir (z := z) (ε := ε) (j := j) hA hr] with p hp
    rw [hp]
    by_cases h : p ∈ box A ε z r j
    · have h0 : p.1 ∈ Ioi (0 : ℝ) := (mul_pos hr hA).trans_le (fst_mem_of_box hA hr h).1
      rw [indicator_of_mem h, indicator_of_mem h, indicator_of_mem h0]
    · rw [indicator_of_notMem h, indicator_of_notMem h, mul_zero]
  rw [h1, integral_aff hr z, prof, ← integral_indicator (measurableSet_box0 d A ε j), ← integral_const_mul, ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun q => ?_)
  by_cases h : q ∈ box0 d A ε j
  · have h0 : 0 < q.1 := hA.trans_le (win_subset hA j h.1).1
    have h2 : r⁻¹ • (x - (z + r • q.2)) = r⁻¹ • (x - z) - q.2 := by rw [← sub_sub, smul_sub, inv_smul_smul₀ hr.ne']
    have h3 : r ^ (d + 1) ≠ 0 := by positivity
    simp only [indicator_of_mem h, indicator_of_mem ((aff_mem_box hr q).2 h)]
    rw [scaleKernel_scale K hr h0, h2]
    have h4 := rpow_half_mul hr d
    calc _ = r ^ (d + 1) * (r ^ (-((d : ℝ) + 1) / 2) * r ^ (-((d : ℝ) + 1) / 2)) * (cst d A ε j * scaleKernel K.1 q.1 (r⁻¹ • (x - z) - q.2)) := by ring
      _ = _ := by rw [h4, mul_inv_cancel₀ h3, one_mul]
  · simp only [indicator_of_notMem h, indicator_of_notMem fun h' => h ((aff_mem_box hr q).1 h'), mul_zero]

theorem scaleKernel_nonneg (K : NoiseKernel d) {t : ℝ} (ht : 0 ≤ t) (v : Space d) : 0 ≤ scaleKernel K.1 t v := mul_nonneg (Real.rpow_nonneg ht _) (K.2.nonneg _)

theorem prof_nonneg (K : NoiseKernel d) (hA : 0 < A) (hε : 0 < ε) (j : Fin 2) (u : Space d) : 0 ≤ prof K A ε j u :=
  mul_nonneg (cst_pos d hA hε j).le (setIntegral_nonneg (measurableSet_box0 d A ε j) fun _ hq => scaleKernel_nonneg K (hA.le.trans (win_subset hA j hq.1).1) _)

theorem prof_eq (K : NoiseKernel d) (hA : 0 < A) (ε : ℝ) (j : Fin 2) : prof K A ε j = bump K (Ioi 0) (dir A ε 0 1 j) := funext fun u => by
  rw [bump_dir K hA one_pos, inv_one, one_smul, sub_zero]

theorem contDiff_prof (K : NoiseKernel d) (hA : 0 < A) (ε : ℝ) (j : Fin 2) : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (prof K A ε j) := by
  rw [prof_eq K hA]; exact contDiff_bump K (isBoxed_dir hA one_pos ε 0 j)

theorem hasCompactSupport_prof (K : NoiseKernel d) (hA : 0 < A) (ε : ℝ) (j : Fin 2) : HasCompactSupport (prof K A ε j) := by
  rw [prof_eq K hA]; exact hasCompactSupport_bump K (isBoxed_dir hA one_pos ε 0 j) _

theorem prof_eq_zero (K : NoiseKernel d) (hA : 0 < A) {c : ℝ} (hc : IsKernelRadius K c) {u : Space d} (hu : ε + c * (3 / 2 * A) < ‖u‖) : prof K A ε j u = 0 := by
  rw [prof_eq K hA]
  refine bump_eq_zero_of_far hc (isBoxed_dir hA one_pos ε 0 j) _ ?_
  rwa [norm_zero, zero_add, mul_one, one_mul]

theorem prof_lower (K : NoiseKernel d) (hA : 0 < A) (hε : 0 < ε) {κ : ℝ} (hκ : 0 ≤ κ) {u : Space d} (h : ∀ q ∈ box0 d A ε j, κ ≤ K.1 (q.1⁻¹ • (u - q.2))) :
    cst d A ε j * (volume.real (box0 d A ε j) * ((3 / 2 * A) ^ (-((d : ℝ) + 1) / 2) * κ)) ≤ prof K A ε j u := by
  refine mul_le_mul_of_nonneg_left ?_ (cst_pos d hA hε j).le
  have hi : IntegrableOn (fun q : ℝ × Space d => scaleKernel K.1 q.1 (u - q.2)) (box0 d A ε j) := by
    have h1 := integrable_bump K (isBoxed_dir hA one_pos ε (0 : Space d) j) measurableSet_Ioi u (I := Ioi 0)
    have h2 := (h1.integrableOn (s := box0 d A ε j)).mul_const (cst d A ε j)⁻¹
    refine h2.congr ?_
    filter_upwards [ae_restrict_of_ae (coeFn_dir (z := (0 : Space d)) (ε := ε) (j := j) hA one_pos), ae_restrict_mem (measurableSet_box0 d A ε j)] with q h3 h4
    have h5 : q ∈ box A ε (0 : Space d) 1 j := by have := (aff_mem_box (A := A) (ε := ε) (z := (0 : Space d)) (j := j) one_pos q).2 h4; simpa using this
    have h6 : q.1 ∈ Ioi (0 : ℝ) := hA.trans_le (win_subset hA j h4.1).1
    rw [h3, indicator_of_mem h5, indicator_of_mem h6, Real.one_rpow, one_mul, mul_inv_cancel_right₀ (cst_pos d hA hε j).ne']
  have h1 := setIntegral_mono_on (integrableOn_const (volume_box0_ne_top d A ε j)) hi (measurableSet_box0 d A ε j) (f := fun _ => (3 / 2 * A) ^ (-((d : ℝ) + 1) / 2) * κ) fun q hq => by
    have h2 := win_subset hA j hq.1
    exact mul_le_mul (Real.rpow_le_rpow_of_nonpos (hA.trans_le h2.1) h2.2.le (by have : (0 : ℝ) ≤ d := Nat.cast_nonneg d; linarith)) (h q hq) hκ (Real.rpow_nonneg (hA.le.trans h2.1) _)
  rwa [setIntegral_const, smul_eq_mul] at h1

end StrongConfluence.Res
