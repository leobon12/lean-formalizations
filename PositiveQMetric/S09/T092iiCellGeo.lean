import PositiveQMetric.S09.BarrierTail
import PositiveQMetric.S09.Restoration
import PositiveQMetric.S09.BridgedNetAffine
import PositiveQMetric.S06.FunctionalField

/-!
# T09-2ii (6): deterministic cell geometry for Lemma 9.1 at cell scale

* `t092ii_barrier_le`: the barrier `max_{0≤j≤n-m} (H_{m+j}(x) - H_m(c) - αj log 2)^+` at a point `x` is at
  most `B + max_{0≤j'≤n-K} (H_{K+j'}(x) - H_K(x) - αj' log 2)^+` when `|H_k(x)| + |H_m(c)| ≤ B` for
  `k ≤ K` (`m ≤ K ≤ n`, `α ≥ 0`): the coarse depths are absorbed into `B`, the fine ones are the rescaled
  fine barrier.
* `t092iiRefTrace K' z ε`: the core `K'` of a cell of center `z` and side `ε`, in reference coordinates
  `u = ε⁻¹(x - z)`; its trace, connectedness, window coverage and the mass comparison
  `mass_w(ref) ≤ ε⁻¹ a mass_{w₀}(K')` when `w(ε⁻¹(x - z)) ≤ a w₀(x)` on `K'`.
* `t092ii_section_transfer`: a section of the reference window `Ioo (-r) r` in the reference core with
  a level tail gives a section of the cell window `Ioo (z_j - εr) (z_j + εr)` in `K'` with the same tail.
-/

set_option autoImplicit false
noncomputable section
open Set MeasureTheory
open HigherDimLFPP.DGZ (cbox obox)
open scoped ENNReal NNReal

namespace PositiveQMetric

variable {d : ℕ}

/-- **The barrier at a cell point splits into a coarse bound and the fine barrier.** -/
theorem t092ii_barrier_le (H : ℕ → Space d → ℝ) {m K n : ℕ} (hmK : m ≤ K) (hKn : K ≤ n)
    (c : Space d) {α : ℝ} (hα : 0 ≤ α) (x : Space d) {B : ℝ}
    (hB : ∀ k ≤ K, |H k x| + |H m c| ≤ B) (f : ℕ → ℝ → ℝ) (t : ℝ)
    (hf : ∀ j, f j t = H (K + j) x - H K x - α * j * Real.log 2) :
    s06_barrier H m n c α x ≤ B + finiteBarrier (n - K) f t := by
  have hl2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hB0 : 0 ≤ B := le_trans (by positivity) (hB K le_rfl)
  have hFB0 : 0 ≤ finiteBarrier (n - K) f t :=
    (le_max_right _ _).trans (Finset.le_sup' (fun j => max (f j t) 0)
      (Finset.mem_range.mpr (Nat.succ_pos _)))
  unfold s06_barrier
  apply Finset.sup'_le
  intro j hj
  have hjn : j ≤ n - m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  apply max_le _ (by linarith)
  by_cases hjK : m + j ≤ K
  · have h1 := hB (m + j) hjK
    have h2 : H (m + j) x - H m c ≤ |H (m + j) x| + |H m c| := by
      have := le_abs_self (H (m + j) x)
      have := neg_abs_le (H m c)
      linarith
    have h3 : 0 ≤ α * (j : ℝ) * Real.log 2 := by positivity
    linarith
  · push_neg at hjK
    set j' := m + j - K with hj'
    have hj'N : j' ≤ n - K := by omega
    have hmj : m + j = K + j' := by omega
    have hjreal : (j : ℝ) = ((K - m : ℕ) : ℝ) + j' := by
      have : j = (K - m) + j' := by omega
      rw [this]
      push_cast
      ring
    have hfj := hf j'
    have hle : f j' t ≤ finiteBarrier (n - K) f t :=
      (le_max_left _ _).trans (Finset.le_sup' (fun j => max (f j t) 0)
        (Finset.mem_range.mpr (Nat.lt_succ_of_le hj'N)))
    have h1 := hB K le_rfl
    have h2 : H K x - H m c ≤ |H K x| + |H m c| := by
      have := le_abs_self (H K x)
      have := neg_abs_le (H m c)
      linarith
    have h3 : 0 ≤ α * ((K - m : ℕ) : ℝ) * Real.log 2 := by positivity
    rw [hmj, hjreal]
    have e : H (K + j') x - H m c - α * (((K - m : ℕ) : ℝ) + j') * Real.log 2 =
        (H (K + j') x - H K x - α * j' * Real.log 2) + (H K x - H m c) -
          α * ((K - m : ℕ) : ℝ) * Real.log 2 := by ring
    rw [e, ← hfj]
    linarith

/-- The core of a cell in reference coordinates `u = ε⁻¹(x - z)`. -/
def t092iiRefTrace (K' : PolygonalTrace (Space d)) (z : Space d) {ε : ℝ} (hε : 0 < ε) :
    PolygonalTrace (Space d) :=
  (K'.s09translate (-z)).homothety 0 (inv_pos.mpr hε).ne'

/-- The reference coordinates of a point. -/
theorem t092ii_refCoord_apply (z x : Space d) (ε : ℝ) (i : Fin d) :
    blockHomothety (0 : Space d) ε⁻¹ (-z + x) i = ε⁻¹ * (x i - z i) := by
  rw [blockHomothety_apply]
  simp only [PiLp.add_apply, PiLp.neg_apply, PiLp.zero_apply, sub_zero, add_zero]
  ring

theorem t092ii_refCoord_inv (z x : Space d) {ε : ℝ} (hε : 0 < ε) :
    z + ε • blockHomothety (0 : Space d) ε⁻¹ (-z + x) = x := by
  ext i
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, t092ii_refCoord_apply]
  field_simp
  ring

theorem t092ii_refCoord_of (z u : Space d) {ε : ℝ} (hε : 0 < ε) :
    blockHomothety (0 : Space d) ε⁻¹ (-z + (z + ε • u)) = u := by
  ext i
  rw [t092ii_refCoord_apply]
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  field_simp
  ring

theorem t092iiRefTrace_trace (K' : PolygonalTrace (Space d)) (z : Space d) {ε : ℝ}
    (hε : 0 < ε) :
    (t092iiRefTrace K' z hε).trace =
      (fun x => blockHomothety (0 : Space d) ε⁻¹ (-z + x)) '' K'.trace := by
  unfold t092iiRefTrace
  rw [PolygonalTrace.trace_homothety, PolygonalTrace.trace_s09translate, image_image]

theorem t092iiRefTrace_isPreconnected (K' : PolygonalTrace (Space d)) (z : Space d) {ε : ℝ}
    (hε : 0 < ε) (hK : IsPreconnected K'.trace) :
    IsPreconnected (t092iiRefTrace K' z hε).trace := by
  rw [t092iiRefTrace_trace]
  exact hK.image _ ((AffineMap.homothety_continuous (0 : Space d) ε⁻¹).comp
    (continuous_const.add continuous_id)).continuousOn

theorem t092iiRefTrace_cover (K' : PolygonalTrace (Space d)) (z : Space d) {ε : ℝ}
    (hε : 0 < ε) (j : Fin d) {r : ℝ}
    (hcov : Ioo (z j - ε * r) (z j + ε * r) ⊆ (fun x : Space d => x j) '' K'.trace) :
    Ioo (-r) r ⊆ (fun x : Space d => x j) '' (t092iiRefTrace K' z hε).trace := by
  intro τ hτ
  have ht : z j + ε * τ ∈ Ioo (z j - ε * r) (z j + ε * r) := by
    constructor <;> nlinarith [hτ.1, hτ.2]
  obtain ⟨x, hx, hxj⟩ := hcov ht
  refine ⟨blockHomothety (0 : Space d) ε⁻¹ (-z + x), ?_, ?_⟩
  · rw [t092iiRefTrace_trace]
    exact ⟨x, hx, rfl⟩
  · simp only at hxj ⊢
    rw [t092ii_refCoord_apply, hxj]
    field_simp
    ring

/-- **Mass comparison** of the reference core. -/
theorem t092iiRefTrace_mass_le (K' : PolygonalTrace (Space d)) (z : Space d) {ε : ℝ}
    (hε : 0 < ε) (w w₀ : Space d → ℝ≥0∞) {a : ℝ≥0∞} (ha : a ≠ ⊤)
    (h : ∀ x ∈ K'.trace, w (blockHomothety (0 : Space d) ε⁻¹ (-z + x)) ≤ a * w₀ x) :
    (t092iiRefTrace K' z hε).mass w ≤ ENNReal.ofReal ε⁻¹ * (a * K'.mass w₀) := by
  unfold t092iiRefTrace
  rw [PolygonalTrace.mass_homothety _ _ (inv_pos.mpr hε)]
  gcongr
  have e : (∫⁻ y in (K'.s09translate (-z)).trace,
      w (blockHomothety (0 : Space d) ε⁻¹ y) ∂(Measure.hausdorffMeasure 1)) =
      (K'.s09translate (-z)).mass (fun y => w (blockHomothety (0 : Space d) ε⁻¹ y)) := rfl
  rw [e, PolygonalTrace.mass_s09translate, PolygonalTrace.mass, ← lintegral_const_mul' _ _ ha]
  exact setLIntegral_mono' K'.measurableSet_trace h

/-- **Transfer of a section and its level tail from reference to cell coordinates.** -/
theorem t092ii_section_transfer (K' : PolygonalTrace (Space d)) (z : Space d) {ε : ℝ}
    (hε : 0 < ε) (j : Fin d) {r : ℝ} (hr : 0 < r) (f : Space d → ℝ) {sA : ℝ → Space d}
    (hsA : ∀ τ ∈ Ioo (-r) r, sA τ ∈ (t092iiRefTrace K' z hε).trace ∧ sA τ j = τ)
    {F : ℝ → ℝ}
    (htail : ∀ v : ℝ, 0 ≤ v → volume.real {τ | τ ∈ Ioo (-r) r ∧ v < f (z + ε • sA τ)} ≤
      volume.real (Ioo (-r) r) * F v) :
    ∃ s : ℝ → Space d,
      (∀ t ∈ Ioo (z j - ε * r) (z j + ε * r), s t ∈ K'.trace ∧ s t j = t) ∧
      ∀ v : ℝ, 0 ≤ v → volume.real {t | t ∈ Ioo (z j - ε * r) (z j + ε * r) ∧ v < f (s t)} ≤
        volume.real (Ioo (z j - ε * r) (z j + ε * r)) * F v := by
  set φ : ℝ → ℝ := fun t => ε⁻¹ * (t - z j) with hφ
  refine ⟨fun t => z + ε • sA (φ t), ?_, ?_⟩
  · intro t ht
    have hτ : φ t ∈ Ioo (-r) r := by
      simp only [hφ, mem_Ioo] at ht ⊢
      constructor
      · rw [lt_inv_mul_iff₀ hε]; linarith
      · rw [inv_mul_lt_iff₀ hε]; linarith
    obtain ⟨hmem, hcoord⟩ := hsA _ hτ
    rw [t092iiRefTrace_trace] at hmem
    obtain ⟨x, hx, hxe⟩ := hmem
    refine ⟨?_, ?_⟩
    · simp only
      rw [← hxe, t092ii_refCoord_inv z x hε]
      exact hx
    · have e : (z + ε • sA (φ t)) j = z j + ε * sA (φ t) j := by
        simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      show (z + ε • sA (φ t)) j = t
      rw [e, hcoord]
      simp only [hφ]
      field_simp
      ring
  · intro v hv
    have hset : {t | t ∈ Ioo (z j - ε * r) (z j + ε * r) ∧ v < f (z + ε • sA (φ t))} =
        (fun t => t + -z j) ⁻¹' ((fun τ => ε⁻¹ * τ) ⁻¹'
          {τ | τ ∈ Ioo (-r) r ∧ v < f (z + ε • sA τ)}) := by
      ext t
      simp only [mem_setOf_eq, mem_preimage, mem_Ioo, hφ, ← sub_eq_add_neg]
      constructor
      · rintro ⟨⟨h1, h2⟩, h3⟩
        refine ⟨⟨?_, ?_⟩, h3⟩
        · rw [lt_inv_mul_iff₀ hε]; linarith
        · rw [inv_mul_lt_iff₀ hε]; linarith
      · rintro ⟨⟨h1, h2⟩, h3⟩
        refine ⟨⟨?_, ?_⟩, h3⟩
        · rw [lt_inv_mul_iff₀ hε] at h1; linarith
        · rw [inv_mul_lt_iff₀ hε] at h2; linarith
    have hvol : volume.real {t | t ∈ Ioo (z j - ε * r) (z j + ε * r) ∧
        v < f (z + ε • sA (φ t))} =
        ε * volume.real {τ | τ ∈ Ioo (-r) r ∧ v < f (z + ε • sA τ)} := by
      rw [hset, measureReal_def, measure_preimage_add_right,
        Real.volume_preimage_mul_left (inv_ne_zero hε.ne'), inv_inv, abs_of_pos hε,
        ENNReal.toReal_mul, ENNReal.toReal_ofReal hε.le, measureReal_def]
    have hJ : volume.real (Ioo (z j - ε * r) (z j + ε * r)) = ε * volume.real (Ioo (-r) r) := by
      rw [Real.volume_real_Ioo_of_le (by nlinarith), Real.volume_real_Ioo_of_le (by linarith)]
      ring
    simp only
    rw [hvol, hJ, mul_assoc]
    exact mul_le_mul_of_nonneg_left (htail v hv) hε.le

end PositiveQMetric

#print axioms PositiveQMetric.t092ii_barrier_le
#print axioms PositiveQMetric.t092iiRefTrace_mass_le
#print axioms PositiveQMetric.t092iiRefTrace_cover
#print axioms PositiveQMetric.t092ii_section_transfer
