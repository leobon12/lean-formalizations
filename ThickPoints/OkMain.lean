import ThickPoints.OkAvg

/-!
# G8: averages of bounded local functions in disjoint scale bands are directions of the field

`main_G8 : RT2.StG8`. The averages at scale `s` are the pairings of the band kernels with `dirFun s φ`, supported in the slab `(s, 2s) × supp φ`;
then Cauchy–Schwarz on each support, and the supports overlap at most `N₁` times.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Filter Topology Set
open PositiveQMetric
open HigherDimLFPP (scaleKernel bandKernel)

namespace ThickPoints.Ok

variable {d : ℕ} {K : Space d → ℝ}

/-- Cauchy–Schwarz, squared form. -/
theorem sq_integral_mul_le {α : Type*} [MeasurableSpace α] {μ : Measure α} {f g : α → ℝ} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    (∫ x, f x * g x ∂μ) ^ 2 ≤ (∫ x, f x ^ 2 ∂μ) * ∫ x, g x ^ 2 ∂μ := by
  have hfg : Integrable (fun x => f x * g x) μ := hf.integrable_mul hg
  have h : ∀ t : ℝ, 0 ≤ (∫ x, f x ^ 2 ∂μ) * (t * t) + 2 * (∫ x, f x * g x ∂μ) * t + ∫ x, g x ^ 2 ∂μ := fun t => by
    have e : ∫ x, (t * f x + g x) ^ 2 ∂μ = (∫ x, f x ^ 2 ∂μ) * (t * t) + 2 * (∫ x, f x * g x ∂μ) * t + ∫ x, g x ^ 2 ∂μ := by
      have e1 : ∀ x, (t * f x + g x) ^ 2 = t * t * f x ^ 2 + 2 * t * (f x * g x) + g x ^ 2 := fun x => by ring
      have i1 : Integrable (fun x => t * t * f x ^ 2 + 2 * t * (f x * g x)) μ := (hf.integrable_sq.const_mul _).add (hfg.const_mul _)
      simp only [e1]
      rw [integral_add i1 hg.integrable_sq, integral_add (hf.integrable_sq.const_mul _) (hfg.const_mul _), integral_const_mul, integral_const_mul]
      ring
    rw [← e]; exact integral_nonneg fun x => sq_nonneg _
  have h2 := discrim_le_zero h
  rw [discrim] at h2; nlinarith

/-- The direction in the white-noise space which gives the average of `φ` at the scale `s`. -/
def dirFun (s : ℝ) (φ : Space d → ℝ) (p : ℝ × Space d) : ℝ := (Ioo s (2 * s)).indicator (fun u => u ^ (-((d : ℝ) + 1) / 2) * φ p.2) p.1

/-- The support of a direction. -/
def box (s : ℝ) (c : Space d) (r : ℝ) : Set (ℝ × Space d) := Ioo s (2 * s) ×ˢ Metric.closedBall c r

theorem measurableSet_box (s : ℝ) (c : Space d) (r : ℝ) : MeasurableSet (box s c r) := measurableSet_Ioo.prod Metric.isClosed_closedBall.measurableSet

theorem rpow_mul_self {u : ℝ} (hu : 0 < u) : u ^ (-((d : ℝ) + 1) / 2) * u ^ (-((d : ℝ) + 1) / 2) = (u ^ (d + 1))⁻¹ := by
  rw [← Real.rpow_add hu, ← Real.rpow_natCast, ← Real.rpow_neg hu.le]
  congr 1; push_cast; ring

theorem measurable_dirFun (s : ℝ) {φ : Space d → ℝ} (hφ : Measurable φ) : Measurable (dirFun s φ) := by
  have e : dirFun s φ = (Ioo s (2 * s) ×ˢ univ).indicator fun p : ℝ × Space d => p.1 ^ (-((d : ℝ) + 1) / 2) * φ p.2 := by
    funext p
    by_cases h : p.1 ∈ Ioo s (2 * s)
    · rw [dirFun, indicator_of_mem h, indicator_of_mem (show p ∈ Ioo s (2 * s) ×ˢ univ from ⟨h, mem_univ _⟩)]
    · rw [dirFun, indicator_of_notMem h, indicator_of_notMem (show p ∉ Ioo s (2 * s) ×ˢ univ from fun h' => h h'.1)]
  rw [e]
  exact ((measurable_fst.pow_const _).mul (hφ.comp measurable_snd)).indicator (measurableSet_Ioo.prod MeasurableSet.univ)

theorem dirFun_eq_zero {s r : ℝ} {φ : Space d → ℝ} {c : Space d} (hsupp : ∀ x, φ x ≠ 0 → ‖x - c‖ ≤ r) {p : ℝ × Space d} (hp : p ∉ box s c r) : dirFun s φ p = 0 := by
  by_cases h : p.1 ∈ Ioo s (2 * s)
  · rw [dirFun, indicator_of_mem h]
    by_cases h0 : φ p.2 = 0
    · rw [h0, mul_zero]
    · exact absurd ⟨h, mem_closedBall_iff_norm.2 (hsupp _ h0)⟩ hp
  · rw [dirFun, indicator_of_notMem h]

theorem dirFun_sq_le {s r C : ℝ} (hs : 0 < s) {φ : Space d → ℝ} {c : Space d} (hC : ∀ x, |φ x| ≤ C) (hsupp : ∀ x, φ x ≠ 0 → ‖x - c‖ ≤ r) (p : ℝ × Space d) :
    dirFun s φ p ^ 2 ≤ (box s c r).indicator (fun _ => (s ^ (d + 1))⁻¹ * C ^ 2) p := by
  by_cases hp : p ∈ box s c r
  · rw [indicator_of_mem hp, dirFun, indicator_of_mem hp.1, mul_pow, sq (p.1 ^ _), rpow_mul_self (hs.trans hp.1.1)]
    have h1 : φ p.2 ^ 2 ≤ C ^ 2 := sq_le_sq' (abs_le.1 (hC _)).1 (abs_le.1 (hC _)).2
    have h2 : (p.1 ^ (d + 1))⁻¹ ≤ (s ^ (d + 1))⁻¹ := inv_anti₀ (pow_pos hs _) (pow_le_pow_left₀ hs.le hp.1.1.le _)
    exact mul_le_mul h2 h1 (sq_nonneg _) (inv_nonneg.2 (pow_nonneg hs.le _))
  · rw [indicator_of_notMem hp, dirFun_eq_zero hsupp hp]; simp

theorem volume_box_lt_top (s : ℝ) (c : Space d) (r : ℝ) : volume (box s c r) < ⊤ := by
  rw [box, Measure.volume_eq_prod, Measure.prod_prod]
  exact ENNReal.mul_lt_top measure_Ioo_lt_top measure_closedBall_lt_top

theorem volume_real_box {s r : ℝ} (hs : 0 < s) (hr : 0 ≤ r) (c : Space d) : volume.real (box s c r) = s * (r ^ d * volume.real (Metric.closedBall (0 : Space d) 1)) := by
  rw [box, Measure.volume_eq_prod, measureReal_prod_prod, Real.volume_real_Ioo_of_le (by linarith), Measure.addHaar_real_closedBall' _ _ hr, finrank_euclideanSpace_fin]
  ring

theorem memLp_dirFun {s r C : ℝ} (hs : 0 < s) {φ : Space d → ℝ} {c : Space d} (hφ : Measurable φ) (hC : ∀ x, |φ x| ≤ C) (hsupp : ∀ x, φ x ≠ 0 → ‖x - c‖ ≤ r) :
    MemLp (dirFun s φ) 2 volume := by
  refine (memLp_two_iff_integrable_sq (measurable_dirFun s hφ).aestronglyMeasurable).2 ?_
  refine Integrable.mono' ((integrableOn_const (C := (s ^ (d + 1))⁻¹ * C ^ 2) (volume_box_lt_top s c r).ne).integrable_indicator (measurableSet_box s c r))
    ((measurable_dirFun s hφ).pow_const 2).aestronglyMeasurable (Eventually.of_forall fun p => ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  exact dirFun_sq_le hs hC hsupp p

/-- The size of a direction does not depend on the scale: `‖Φ‖² ≤ C² L^d |B|`. -/
theorem integral_dirFun_sq_le {s L C : ℝ} (hs : 0 < s) (hL : 0 ≤ L) {φ : Space d → ℝ} {c : Space d} (hφ : Measurable φ) (hC : ∀ x, |φ x| ≤ C)
    (hsupp : ∀ x, φ x ≠ 0 → ‖x - c‖ ≤ L * s) : ∫ p, dirFun s φ p ^ 2 ≤ C ^ 2 * (L ^ d * volume.real (Metric.closedBall (0 : Space d) 1)) := by
  have hi := (integrableOn_const (C := (s ^ (d + 1))⁻¹ * C ^ 2) (volume_box_lt_top s c (L * s)).ne).integrable_indicator (measurableSet_box s c (L * s))
  refine (integral_mono (memLp_dirFun hs hφ hC hsupp).integrable_sq hi (dirFun_sq_le hs hC hsupp)).trans_eq ?_
  rw [integral_indicator (measurableSet_box _ _ _), setIntegral_const, volume_real_box hs (mul_nonneg hL hs.le), smul_eq_mul, mul_pow, pow_succ]
  have h : s ^ d ≠ 0 := pow_ne_zero _ hs.ne'
  field_simp

/-- **The pairing of the band kernel at `x` with the direction of `φ` is the average at `x`.** -/
theorem integral_bandKernel_mul_dirFun (hK : IsBandKernel K) {a b s r C : ℝ} (ha : 0 < a) (has : a ≤ s) (hsb : 2 * s ≤ b) {φ : Space d → ℝ} {c : Space d}
    (hφ : Measurable φ) (hC : ∀ x, |φ x| ≤ C) (hsupp : ∀ x, φ x ≠ 0 → ‖x - c‖ ≤ r) (x : Space d) :
    ∫ p, bandKernel K a b x p * dirFun s φ p = (Real.log 2 * ∫ y, K y) * RT2.avgOp K s φ x := by
  have hs : 0 < s := ha.trans_le has
  have hi : Integrable (fun p => bandKernel K a b x p * dirFun s φ p) (volume.prod volume) :=
    (ST.memLp_bandKernel hK ha b x).integrable_mul (memLp_dirFun hs hφ hC hsupp)
  have hsl : ∀ u : ℝ, ∫ y, bandKernel K a b x (u, y) * dirFun s φ (u, y) = (Ioo s (2 * s)).indicator (fun u => (∫ y, wt K u x y * φ y) / u) u := fun u => by
    by_cases hu : u ∈ Ioo s (2 * s)
    · have hu0 : 0 < u := hs.trans hu.1
      rw [indicator_of_mem hu, ← integral_div]
      refine integral_congr_ae (Eventually.of_forall fun y => ?_)
      have hu' : u ∈ Ioo a b := ⟨has.trans_lt hu.1, hu.2.trans_le hsb⟩
      simp only [bandKernel, dirFun, indicator_of_mem hu, indicator_of_mem hu', scaleKernel, wt]
      calc _ = (u ^ (-((d : ℝ) + 1) / 2) * u ^ (-((d : ℝ) + 1) / 2)) * (K (u⁻¹ • (x - y)) * φ y) := by ring
        _ = _ := by rw [rpow_mul_self hu0, pow_succ, mul_inv]; ring
    · simp only [dirFun, indicator_of_notMem hu, mul_zero, integral_zero]
  have hne : Real.log 2 * ∫ y, K y ≠ 0 := (mul_pos (Real.log_pos one_lt_two) (integral_kernel_pos hK)).ne'
  rw [show (volume : Measure (ℝ × Space d)) = volume.prod volume from rfl, integral_prod _ hi, avgOp_eq, mul_inv_cancel_left₀ hne]
  simp only [hsl]
  rw [integral_indicator measurableSet_Ioo]

/-- A finite linear combination of band kernels. -/
def comb (K : Space d → ℝ) (α β : ℝ) (X : Finset (Space d)) (a : Space d → ℝ) (p : ℝ × Space d) : ℝ := ∑ x ∈ X, a x * bandKernel K α β x p

theorem memLp_comb (hK : IsBandKernel K) {α : ℝ} (hα : 0 < α) (β : ℝ) (X : Finset (Space d)) (a : Space d → ℝ) : MemLp (comb K α β X a) 2 volume :=
  memLp_finsetSum X fun x _ => (ST.memLp_bandKernel hK hα β x).const_mul (a x)

/-- The quadratic form of the covariance is the square of the norm of the combination. -/
theorem integral_comb_sq (hK : IsBandKernel K) {α : ℝ} (hα : 0 < α) (β : ℝ) (X : Finset (Space d)) (a : Space d → ℝ) :
    ∫ p, comb K α β X a p ^ 2 = ∑ x ∈ X, ∑ y ∈ X, a x * a y * ∫ u in Ioo α β, overlap K (u⁻¹ • (x - y)) / u := by
  have hi : ∀ x y : Space d, Integrable (fun p : ℝ × Space d => bandKernel K α β x p * bandKernel K α β y p) volume := fun x y =>
    (ST.memLp_bandKernel hK hα β x).integrable_mul (ST.memLp_bandKernel hK hα β y)
  have e : ∀ p, comb K α β X a p ^ 2 = ∑ x ∈ X, ∑ y ∈ X, a x * a y * (bandKernel K α β x p * bandKernel K α β y p) := fun p => by
    rw [comb, sq, Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by ring
  simp only [e]
  rw [integral_finsetSum _ fun x _ => integrable_finsetSum _ fun y _ => (hi x y).const_mul _]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [integral_finsetSum _ fun y _ => (hi x y).const_mul _]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [integral_const_mul, show (volume : Measure (ℝ × Space d)) = volume.prod volume from rfl, integral_prod _ (hi x y)]
  simp only [ST.slice α β hα x y]
  rw [integral_indicator measurableSet_Ioo]

/-- One direction: Cauchy–Schwarz on its support. -/
theorem sq_sum_avgOp_le (hK : IsBandKernel K) {α β s L C : ℝ} (hα : 0 < α) (has : α ≤ s) (hsb : 2 * s ≤ β) (hL : 0 ≤ L) {φ : Space d → ℝ} {c : Space d}
    (hφ : Measurable φ) (hC : ∀ x, |φ x| ≤ C) (hsupp : ∀ x, φ x ≠ 0 → ‖x - c‖ ≤ L * s) (X : Finset (Space d)) (a : Space d → ℝ) :
    ((Real.log 2 * ∫ y, K y) * ∑ x ∈ X, a x * RT2.avgOp K s φ x) ^ 2 ≤
      (∫ p, (box s c (L * s)).indicator (fun p => comb K α β X a p ^ 2) p) * (C ^ 2 * (L ^ d * volume.real (Metric.closedBall (0 : Space d) 1))) := by
  have hs : 0 < s := hα.trans_le has
  have hΦ := memLp_dirFun hs hφ hC hsupp
  have hV := memLp_comb hK hα β X a
  have e1 : (Real.log 2 * ∫ y, K y) * ∑ x ∈ X, a x * RT2.avgOp K s φ x = ∫ p, (box s c (L * s)).indicator (comb K α β X a) p * dirFun s φ p := by
    have h1 : ∀ p, (box s c (L * s)).indicator (comb K α β X a) p * dirFun s φ p = ∑ x ∈ X, a x * (bandKernel K α β x p * dirFun s φ p) := fun p => by
      have h2 : (box s c (L * s)).indicator (comb K α β X a) p * dirFun s φ p = comb K α β X a p * dirFun s φ p := by
        by_cases hp : p ∈ box s c (L * s)
        · rw [indicator_of_mem hp]
        · rw [dirFun_eq_zero hsupp hp, mul_zero, mul_zero]
      rw [h2, comb, Finset.sum_mul]
      exact Finset.sum_congr rfl fun x _ => mul_assoc _ _ _
    simp only [h1]
    have hi : ∀ x : Space d, Integrable (fun p : ℝ × Space d => bandKernel K α β x p * dirFun s φ p) volume := fun x => (ST.memLp_bandKernel hK hα β x).integrable_mul hΦ
    rw [integral_finsetSum _ fun x _ => (hi x).const_mul _, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [integral_const_mul, integral_bandKernel_mul_dirFun hK hα has hsb hφ hC hsupp]; ring
  rw [e1]
  refine (sq_integral_mul_le (hV.indicator (measurableSet_box _ _ _)) hΦ).trans ?_
  have e2 : ∀ p, (box s c (L * s)).indicator (comb K α β X a) p ^ 2 = (box s c (L * s)).indicator (fun p => comb K α β X a p ^ 2) p := fun p => by
    by_cases hp : p ∈ box s c (L * s)
    · rw [indicator_of_mem hp, indicator_of_mem hp]
    · rw [indicator_of_notMem hp, indicator_of_notMem hp]; simp
  simp only [e2]
  exact mul_le_mul_of_nonneg_left (integral_dirFun_sq_le hs hL hφ hC hsupp) (integral_nonneg fun p => indicator_nonneg (fun _ _ => sq_nonneg _) p)

/-- The supports of the directions overlap at most `N₁` times. -/
theorem sum_indicator_box_le {n : ℕ} {J : Type} [Fintype J] {s : Fin n → ℝ} {L : ℝ} {c : Fin n → J → Space d} {N₁ : ℕ}
    (hsep : ∀ k k', k < k' → 2 * s k' ≤ s k) (hov : ∀ k x, Set.ncard {j | ‖x - c k j‖ ≤ L * s k} ≤ N₁) {g : ℝ × Space d → ℝ} (hg : ∀ p, 0 ≤ g p) (p : ℝ × Space d) :
    ∑ k, ∑ j, (box (s k) (c k j) (L * s k)).indicator g p ≤ N₁ * g p := by
  classical
  by_cases h : ∃ k, p.1 ∈ Ioo (s k) (2 * s k)
  · obtain ⟨k, hk⟩ := h
    have h0 : ∀ k', k' ≠ k → ∑ j, (box (s k') (c k' j) (L * s k')).indicator g p = 0 := fun k' hne => by
      refine Finset.sum_eq_zero fun j _ => indicator_of_notMem (fun hp => ?_) _
      have h1 := hp.1
      rcases lt_or_gt_of_ne hne with h2 | h2
      · exact absurd (hk.2.trans_le (hsep _ _ h2)) (not_lt.2 h1.1.le)
      · exact absurd (h1.2.trans_le (hsep _ _ h2)) (not_lt.2 hk.1.le)
    rw [Finset.sum_eq_single k (fun k' _ hne => h0 k' hne) (by simp)]
    have h2 : ∀ j, (box (s k) (c k j) (L * s k)).indicator g p = if ‖p.2 - c k j‖ ≤ L * s k then g p else 0 := fun j => by
      by_cases hj : ‖p.2 - c k j‖ ≤ L * s k
      · rw [ite_eq_left hj, indicator_of_mem]; exact ⟨hk, mem_closedBall_iff_norm.2 hj⟩
      · rw [ite_eq_right hj, indicator_of_notMem]; exact fun hp => hj (mem_closedBall_iff_norm.1 hp.2)
    simp only [h2]
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    refine mul_le_mul_of_nonneg_right ?_ (hg p)
    have h3 := hov k p.2
    rw [Set.ncard_eq_toFinset_card', Set.toFinset_ofPred] at h3
    exact_mod_cast h3
  · rw [Finset.sum_eq_zero fun k _ => Finset.sum_eq_zero fun j _ => indicator_of_notMem (fun hp => h ⟨k, hp.1⟩) _]
    exact mul_nonneg (Nat.cast_nonneg _) (hg p)

/-- The constant `τ` of G8. -/
def tau (K : Space d → ℝ) (C L : ℝ) (N₁ : ℕ) : ℝ :=
  (Real.log 2 * ∫ y, K y) / √((N₁ + 1) * ((C ^ 2 + 1) * (L ^ d * volume.real (Metric.closedBall (0 : Space d) 1))))

theorem ball_pos : 0 < volume.real (Metric.closedBall (0 : Space d) 1) :=
  ENNReal.toReal_pos (Metric.measure_closedBall_pos volume _ one_pos).ne' measure_closedBall_lt_top.ne

theorem tau_pos (hK : IsBandKernel K) {L : ℝ} (hL : 0 < L) (C : ℝ) (N₁ : ℕ) : 0 < tau K C L N₁ := by
  have h1 := integral_kernel_pos hK
  have h2 := ball_pos (d := d)
  have h3 := Real.log_pos one_lt_two
  unfold tau; positivity

/-- **G8 (a), for a band `(α, β)` with arbitrary ends and with the explicit constant `tau`.** -/
theorem partA (hK : IsBandKernel K) {α β L C : ℝ} {N₁ : ℕ} (hα : 0 < α) (hL : 0 < L) {n : ℕ} {J : Type} [Fintype J] {s : Fin n → ℝ} {c : Fin n → J → Space d}
    {φ : Fin n → J → Space d → ℝ} (hs : ∀ k, α ≤ s k ∧ 2 * s k ≤ β) (hsep : ∀ k k', k < k' → 2 * s k' ≤ s k) (hφ : ∀ k j, Measurable (φ k j)) (hC : ∀ k j x, |φ k j x| ≤ C)
    (hsupp : ∀ k j x, φ k j x ≠ 0 → ‖x - c k j‖ ≤ L * s k) (hov : ∀ k x, Set.ncard {j | ‖x - c k j‖ ≤ L * s k} ≤ N₁) (X : Finset (Space d)) (a : Space d → ℝ) :
    ∑ k, ∑ j, (∑ x ∈ X, a x * (tau K C L N₁ * RT2.avgOp K (s k) (φ k j) x)) ^ 2 ≤
      ∑ x ∈ X, ∑ y ∈ X, a x * a y * ∫ u in Ioo α β, overlap K (u⁻¹ • (x - y)) / u := by
  rw [← integral_comb_sq hK hα β X a]
  set B := L ^ d * volume.real (Metric.closedBall (0 : Space d) 1) with hB
  have hB0 : 0 < B := mul_pos (pow_pos hL _) ball_pos
  set M := ((N₁ : ℝ) + 1) * ((C ^ 2 + 1) * B) with hM
  have hM0 : 0 < M := by positivity
  set V := comb K α β X a
  have hV : Integrable fun p => V p ^ 2 := (memLp_comb hK hα β X a).integrable_sq
  have hbox : ∀ k j, Integrable ((box (s k) (c k j) (L * s k)).indicator fun p => V p ^ 2) := fun k j => hV.indicator (measurableSet_box _ _ _)
  have h1 : ∀ k j, (∑ x ∈ X, a x * (tau K C L N₁ * RT2.avgOp K (s k) (φ k j) x)) ^ 2 ≤ C ^ 2 * B / M * ∫ p, (box (s k) (c k j) (L * s k)).indicator (fun p => V p ^ 2) p := fun k j => by
    have h2 := sq_sum_avgOp_le hK hα (hs k).1 (hs k).2 hL.le (hφ k j) (hC k j) (hsupp k j) X a
    have h3 : (∑ x ∈ X, a x * (tau K C L N₁ * RT2.avgOp K (s k) (φ k j) x)) ^ 2 = ((Real.log 2 * ∫ y, K y) * ∑ x ∈ X, a x * RT2.avgOp K (s k) (φ k j) x) ^ 2 / M := by
      have h4 : ∑ x ∈ X, a x * (tau K C L N₁ * RT2.avgOp K (s k) (φ k j) x) = ((Real.log 2 * ∫ y, K y) * ∑ x ∈ X, a x * RT2.avgOp K (s k) (φ k j) x) / √M := by
        rw [Finset.mul_sum, Finset.sum_div]
        exact Finset.sum_congr rfl fun x _ => by rw [tau]; ring
      rw [h4, div_pow, Real.sq_sqrt hM0.le]
    rw [h3, div_mul_eq_mul_div]
    refine div_le_div_of_nonneg_right (h2.trans_eq ?_) hM0.le
    ring
  have h5 : ∑ k, ∑ j, ∫ p, (box (s k) (c k j) (L * s k)).indicator (fun p => V p ^ 2) p ≤ N₁ * ∫ p, V p ^ 2 := by
    simp only [← integral_finsetSum _ fun j _ => hbox _ j]
    rw [← integral_finsetSum _ fun k _ => integrable_finsetSum _ fun j _ => hbox k j, ← integral_const_mul]
    exact integral_mono (integrable_finsetSum _ fun k _ => integrable_finsetSum _ fun j _ => hbox k j) (hV.const_mul _) fun p =>
      sum_indicator_box_le hsep hov (fun p => sq_nonneg (V p)) p
  have hI : 0 ≤ ∫ p, V p ^ 2 := integral_nonneg fun p => sq_nonneg _
  calc _ ≤ ∑ k, ∑ j, C ^ 2 * B / M * ∫ p, (box (s k) (c k j) (L * s k)).indicator (fun p => V p ^ 2) p := Finset.sum_le_sum fun k _ => Finset.sum_le_sum fun j _ => h1 k j
    _ = C ^ 2 * B / M * ∑ k, ∑ j, ∫ p, (box (s k) (c k j) (L * s k)).indicator (fun p => V p ^ 2) p := by simp only [Finset.mul_sum]
    _ ≤ C ^ 2 * B / M * (N₁ * ∫ p, V p ^ 2) := mul_le_mul_of_nonneg_left h5 (by positivity)
    _ = (C ^ 2 * B * N₁) / M * ∫ p, V p ^ 2 := by ring
    _ ≤ 1 * ∫ p, V p ^ 2 := by
      refine mul_le_mul_of_nonneg_right ((div_le_one hM0).2 ?_) hI
      have hn : (0 : ℝ) ≤ N₁ := Nat.cast_nonneg _
      rw [hM]; nlinarith [mul_nonneg hn hB0.le, mul_nonneg (sq_nonneg C) hB0.le]
    _ = _ := one_mul _

/-- **G8.** -/
theorem main_G8 : RT2.StG8 := by
  intro d K hd hK C L N₁ _ hL
  have hL0 : 0 < L := one_pos.trans_le hL
  refine ⟨tau K C L N₁, tau_pos hK hL0 C N₁, ?_, fun s Λ φ hs hφ x => ⟨partB hd hK hs hφ x, avgOp_eq_zero hK hs⟩⟩
  intro N n J _ s c φ hs hsep hφ hC hsupp hov X a
  have h := partA hK (α := (2 : ℝ) ^ (-(N : ℝ))) (β := (2 : ℝ) ^ (-(0 : ℝ))) (Real.rpow_pos_of_pos two_pos _) hL0 (fun k => ⟨?_, ?_⟩) hsep hφ hC hsupp hov X a
  · exact h
  · rw [Real.rpow_neg two_pos.le, Real.rpow_natCast, ← inv_pow]; exact (hs k).1
  · rw [neg_zero, Real.rpow_zero]; exact (hs k).2

end ThickPoints.Ok
