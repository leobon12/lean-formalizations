import NonposCharge.Defs.S05
import PositiveQMetric.S03.DistanceLaws

/-!
# Deterministic part of Proposition 5.10 (`prop:level`)

Lengths of arms, the multiplicity of the cubes `C_{2r}(z)`, `z ∈ rℤ^d`, and the covering of the parameter interval of a section by the
times which the section spends in the cubes `C_{r/2}(z)`.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Filter Topology Set
open PositiveQMetric HigherDimLQGMetric
open HigherDimLFPP.DGZ (cbox obox latPt)
open HigherDimLQGMetric.DGZ
open HigherDimLFPP.Perc (Zd)
open scoped NNReal ENNReal

namespace NonposCharge.Proofs

variable {d : ℕ}

/-- The integrand of `weightedLength`. -/
def lenDensity (ξ : ℝ) (φ : Space d → ℝ) (P : ℝ → Space d) (s : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.exp (ξ * φ (P s)) * ‖deriv P s‖)

theorem weightedLength_eq_lenDensity (ξ : ℝ) (φ : Space d → ℝ) (P : ℝ → Space d) :
    weightedLength ξ φ P = ∫⁻ s in Icc (0 : ℝ) 1, lenDensity ξ φ P s := rfl

theorem aemeasurable_lenDensity (ξ : ℝ) {φ : Space d → ℝ} (hφ : Continuous φ) {P : ℝ → Space d}
    (hP : ContinuousOn P (Icc 0 1)) : AEMeasurable (lenDensity ξ φ P) (volume.restrict (Icc 0 1)) := by
  have h1 : AEMeasurable (fun s => Real.exp (ξ * φ (P s))) (volume.restrict (Icc 0 1)) :=
    ((Real.continuous_exp.comp (continuous_const.mul hφ)).comp_continuousOn hP).aemeasurable measurableSet_Icc
  exact (h1.mul (measurable_deriv P).norm.aemeasurable).ennreal_ofReal

/-- The length of a subpath is an integral over its parameter interval. -/
theorem weightedLength_subPath_le (ξ : ℝ) (φ : Space d → ℝ) (P : ℝ → Space d) {u v : ℝ} (huv : u < v) :
    weightedLength ξ φ (HigherDimLFPP.subPath P u v) ≤ ∫⁻ s in Icc u v, lenDensity ξ φ P s := by
  have hc : 0 < v - u := sub_pos.2 huv
  have hder : ∀ s, deriv (HigherDimLFPP.subPath P u v) s = (v - u) • deriv P ((v - u) * s + u) := fun s => by
    have h1 : HigherDimLFPP.subPath P u v = fun s => (fun r => P (r + u)) ((v - u) * s) := rfl
    rw [h1]
    refine (deriv_comp_mul_left (v - u) (fun r => P (r + u)) s).trans ?_
    rw [deriv_comp_add_const P u ((v - u) * s)]
  have hpt : ∀ s, lenDensity ξ φ (HigherDimLFPP.subPath P u v) s =
      ENNReal.ofReal |v - u| * lenDensity ξ φ P ((v - u) * s + u) := fun s => by
    rw [lenDensity, lenDensity, hder, norm_smul, Real.norm_eq_abs, ← ENNReal.ofReal_mul (abs_nonneg _)]
    simp only [HigherDimLFPP.subPath]
    congr 1
    ring
  rw [weightedLength_eq_lenDensity]
  simp_rw [hpt]
  have hderiv : ∀ s ∈ Icc (0 : ℝ) 1, HasDerivWithinAt (fun s => (v - u) * s + u) (v - u) (Icc 0 1) s := fun s _ => by
    simpa using (((hasDerivAt_id s).const_mul (v - u)).add_const u).hasDerivWithinAt
  have hinj : InjOn (fun s => (v - u) * s + u) (Icc (0 : ℝ) 1) := fun s _ s' _ h =>
    mul_left_cancel₀ hc.ne' (add_right_cancel h)
  rw [← lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Icc hderiv hinj (lenDensity ξ φ P)]
  refine lintegral_mono_set ?_
  rintro _ ⟨s, hs, rfl⟩
  exact HigherDimLFPP.affine_mem_Icc huv.le hs

/-- An arm is at least as long as the distance of the two boundaries. -/
theorem setDistance_le_arm (ξ : ℝ) {φ : Space d → ℝ} (hφ : Continuous φ) {P : ℝ → Space d} {q q' z : Space d}
    (hP : HigherDimLFPP.IsPcwC1Path P q q') {r₁ r₂ u v : ℝ} (hu : 0 ≤ u) (hv : v ≤ 1) (h : IsArm P z r₁ r₂ u v) :
    weightedSetDistanceIn ξ φ univ (lsph z r₁) (lsph z r₂) ≤ ∫⁻ s in Icc u v, lenDensity ξ φ P s := by
  refine le_trans ?_ (weightedLength_subPath_le ξ φ P h.1)
  have hle : weightedDistanceIn ξ φ univ (P u) (P v) ≤ weightedLength ξ φ (HigherDimLFPP.subPath P u v) :=
    fieldDistIn_le_lfppLen (hP.subPath hu h.1.le hv) (mapsTo_univ _ _)
  rcases h.2.2 with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact (weightedSetDistanceIn_le ξ φ h1 h2).trans hle
  · refine (weightedSetDistanceIn_le ξ φ h2 h1).trans ?_
    rwa [weightedDistanceIn_comm ξ hφ]

/-- Every point is in at most `5^d` of the cubes `C_{2r}(z)`, `z ∈ rℤ^d`. -/
theorem exists_finset_cubes {r : ℝ} (hr : 0 < r) (y : Space d) :
    ∃ F : Finset (Zd d), F.card ≤ 5 ^ d ∧ ∀ n : Zd d, y ∈ cbox (latPt r n) (2 * r) → n ∈ F := by
  classical
  refine ⟨Fintype.piFinset fun i => Finset.Icc ⌈y i / r - 2⌉ ⌊y i / r + 2⌋, ?_, fun n hn => ?_⟩
  · rw [Fintype.card_piFinset]
    refine (Finset.prod_le_pow_card _ _ 5 fun i _ => ?_).trans (by simp)
    rw [Int.card_Icc]
    have h1 : (⌊y i / r + 2⌋ : ℝ) ≤ y i / r + 2 := Int.floor_le _
    have h2 : y i / r - 2 ≤ (⌈y i / r - 2⌉ : ℝ) := Int.le_ceil _
    have h3 : ⌊y i / r + 2⌋ - ⌈y i / r - 2⌉ ≤ 4 := by
      have : ((⌊y i / r + 2⌋ - ⌈y i / r - 2⌉ : ℤ) : ℝ) ≤ (4 : ℤ) := by push_cast; linarith
      exact_mod_cast this
    omega
  · refine Fintype.mem_piFinset.2 fun i => Finset.mem_Icc.2 ?_
    have h := abs_le.1 (hn i)
    rw [HigherDimLFPP.DGZ.latPt_apply] at h
    constructor
    · refine Int.ceil_le.2 ?_
      rw [sub_le_iff_le_add, div_le_iff₀ hr]; nlinarith [h.2]
    · refine Int.le_floor.2 ?_
      rw [← sub_le_iff_le_add, le_div_iff₀ hr]; nlinarith [h.1]

/-- The parts of a path in the cubes `C_{2r}(z)`, `z ∈ rℤ^d`, have total length at most `5^d` times the length of the path. -/
theorem tsum_cubes_le {r : ℝ} (hr : 0 < r) {P : ℝ → Space d} (hP : ContinuousOn P (Icc 0 1)) {w : ℝ → ℝ≥0∞}
    (hw : AEMeasurable w (volume.restrict (Icc 0 1))) :
    ∑' n : Zd d, ∫⁻ s in Icc (0 : ℝ) 1 ∩ P ⁻¹' cbox (latPt r n) (2 * r), w s ≤ 5 ^ d * ∫⁻ s in Icc (0 : ℝ) 1, w s := by
  classical
  set E : Zd d → Set ℝ := fun n => Icc (0 : ℝ) 1 ∩ P ⁻¹' cbox (latPt r n) (2 * r) with hE
  have hEm : ∀ n, MeasurableSet (E n) := fun n =>
    (hP.preimage_isClosed_of_isClosed isClosed_Icc (HigherDimLFPP.DGZ.isClosed_cbox _ _)).measurableSet
  have h1 : ∀ n, ∫⁻ s in E n, w s = ∫⁻ s in Icc (0 : ℝ) 1, (E n).indicator w s := fun n => by
    rw [lintegral_indicator (hEm n), Measure.restrict_restrict (hEm n), inter_eq_left.2 inter_subset_left]
  calc ∑' n, ∫⁻ s in E n, w s = ∫⁻ s in Icc (0 : ℝ) 1, ∑' n, (E n).indicator w s := by
        rw [lintegral_tsum fun n => hw.indicator (hEm n)]
        exact tsum_congr h1
    _ ≤ ∫⁻ s in Icc (0 : ℝ) 1, 5 ^ d * w s := by
        refine lintegral_mono fun s => ?_
        obtain ⟨F, hF, hmem⟩ := exists_finset_cubes hr (P s)
        rw [tsum_eq_sum (s := F) fun n hn => indicator_of_notMem (fun h => hn (hmem n h.2)) _]
        calc ∑ n ∈ F, (E n).indicator w s ≤ ∑ _n ∈ F, w s :=
              Finset.sum_le_sum fun n _ => indicator_le_self _ _ s
          _ = (F.card : ℝ≥0∞) * w s := by rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ 5 ^ d * w s := by gcongr; exact_mod_cast hF
    _ = 5 ^ d * ∫⁻ s in Icc (0 : ℝ) 1, w s := lintegral_const_mul' _ _ (ENNReal.pow_ne_top (by norm_num))

/-- Every point is in a cube `C_{r/2}(z)`, `z ∈ rℤ^d`. -/
theorem exists_mem_cbox_half {r : ℝ} (hr : 0 < r) (y : Space d) : ∃ n : Zd d, y ∈ cbox (latPt r n) (r / 2) := by
  refine ⟨fun i => round (y i / r), fun i => ?_⟩
  rw [HigherDimLFPP.DGZ.latPt_apply]
  have h := abs_sub_round (y i / r)
  have h2 : y i - r * (round (y i / r) : ℝ) = r * (y i / r - round (y i / r)) := by field_simp
  rw [h2, abs_mul, abs_of_pos hr]
  nlinarith

/-- The covering argument of Proposition 5.10. If for all times `τ` of the section with `x(τ) ∈ C_{r/2}(z)` the number `r f(τ)` is at most the length of the part of the path
in `C_{2r}(z)`, then `∫_I f ≤ 5^d len`. -/
theorem section_lintegral_le {φ : Space d → ℝ} {P x : ℝ → Space d} {ϱ a b : ℝ} (hx : IsSection φ P ϱ a b x)
    (hP : ContinuousOn P (Icc 0 1)) {r : ℝ} (hr : 0 < r) {w f : ℝ → ℝ≥0∞}
    (hw : AEMeasurable w (volume.restrict (Icc 0 1)))
    (hf : ∀ τ ∈ Icc a b, ∀ n : Zd d, x τ ∈ cbox (latPt r n) (r / 2) →
      ENNReal.ofReal r * f τ ≤ ∫⁻ s in Icc (0 : ℝ) 1 ∩ P ⁻¹' cbox (latPt r n) (2 * r), w s) :
    ∫⁻ τ in Icc a b, f τ ≤ 5 ^ d * ∫⁻ s in Icc (0 : ℝ) 1, w s := by
  set T : Zd d → Set ℝ := fun n => {τ | τ ∈ Icc a b ∧ x τ ∈ cbox (latPt r n) (r / 2)} with hT
  have hTm : ∀ n, MeasurableSet (T n) := fun n => by
    have h := MeasurableSet.subtype_image measurableSet_Icc
      (hx.measurable (HigherDimLFPP.DGZ.isClosed_cbox (latPt r n) (r / 2)).measurableSet)
    convert h using 1
    ext τ
    simp [hT, and_comm]
  have hTv : ∀ n, volume (T n) ≤ ENNReal.ofReal r := fun n => by
    refine (Real.volume_le_diam _).trans (Metric.ediam_le fun τ hτ σ hσ => ?_)
    rw [edist_dist, Real.dist_eq]
    refine ENNReal.ofReal_le_ofReal ?_
    have h := hx.lipschitz (x τ) (x σ) r fun i => by
      have h1 := abs_le.1 (hτ.2 i)
      have h2 := abs_le.1 (hσ.2 i)
      exact abs_le.2 ⟨by linarith [h1.1, h2.2], by linarith [h1.2, h2.1]⟩
    rwa [hx.eq τ hτ.1, hx.eq σ hσ.1] at h
  have hr0 : ENNReal.ofReal r ≠ 0 := (ENNReal.ofReal_pos.2 hr).ne'
  refine le_trans ?_ (tsum_cubes_le hr hP hw)
  calc ∫⁻ τ in Icc a b, f τ ≤ ∫⁻ τ in ⋃ n, T n, f τ := lintegral_mono_set fun τ hτ => by
        obtain ⟨n, hn⟩ := exists_mem_cbox_half hr (x τ)
        exact mem_iUnion.2 ⟨n, hτ, hn⟩
    _ ≤ ∑' n, ∫⁻ τ in T n, f τ := lintegral_iUnion_le _ _
    _ ≤ _ := ENNReal.tsum_le_tsum fun n => ?_
  set L := ∫⁻ s in Icc (0 : ℝ) 1 ∩ P ⁻¹' cbox (latPt r n) (2 * r), w s
  calc ∫⁻ τ in T n, f τ ≤ ∫⁻ _τ in T n, (ENNReal.ofReal r)⁻¹ * L := setLIntegral_mono' (hTm n) fun τ hτ => by
        rw [← ENNReal.mul_le_iff_le_inv hr0 ENNReal.ofReal_ne_top]
        exact hf τ hτ.1 n hτ.2
    _ = (ENNReal.ofReal r)⁻¹ * L * volume (T n) := setLIntegral_const _ _
    _ ≤ (ENNReal.ofReal r)⁻¹ * L * ENNReal.ofReal r := by gcongr; exact hTv n
    _ = L := by rw [mul_right_comm, ENNReal.inv_mul_cancel hr0 ENNReal.ofReal_ne_top, one_mul]

end NonposCharge.Proofs
