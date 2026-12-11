import ParameterizedWalk.Capacity.QuasiOpen

/-!
# Subadditivity of the Brownian 1-capacity and closure properties of quasi-open sets (packet PW2-C1)

* `compactCapacity_union_le`: `Cap(K₁ ∪ K₂) ≤ Cap(K₁) + Cap(K₂)` on compact sets. The lattice property of the Dirichlet
  form (`E₁(u ∨ v) ≤ E₁(u) + E₁(v)`, [FOT11] Lemma 2.1.? via normal contractions) is replaced by the smooth maximum
  `M_ε(a, b) = (a + b + √((a - b)² + ε²))/2 - ε/2`: `max(a,b) - ε/2 ≤ M_ε ≤ max(a,b)`, `M_ε(0,0) = 0`, and
  `∇M_ε(φ₁, φ₂) = p ∇φ₁ + (1 - p) ∇φ₂` with `p ∈ [0,1]`, so `|∇M_ε(φ₁,φ₂)| ≤ max(|∇φ₁|, |∇φ₂|)`.
* `brownianCapacity_iUnion_le`: countable subadditivity ([FOT11] Theorem 2.1.1 / Lemma 2.1.2).
* Quasi-open sets: countable unions, finite intersections, unions with and removal of sets of zero capacity, and the
  equivalence with [FOT11]'s nest formulation (`isQuasiOpen_iff_exists_nest`).
-/

open MeasureTheory Set Filter Metric
open scoped ENNReal NNReal Topology ContDiff InnerProductSpace

namespace ParameterizedWalk

open BouRabeeGwynne

variable {d : ℕ}

/-! ### The smooth maximum -/

/-- The smooth maximum `M_ε(a, b) = (a + b + √((a - b)² + ε²))/2 - ε/2`. -/
noncomputable def smoothMax (ε a b : ℝ) : ℝ :=
  1 / 2 * (a + b + Real.sqrt ((a - b) * (a - b) + ε ^ 2)) - ε / 2

theorem smoothMax_eq (ε a b : ℝ) :
    smoothMax ε a b = (a + b + Real.sqrt ((a - b) ^ 2 + ε ^ 2)) / 2 - ε / 2 := by
  unfold smoothMax
  rw [← sq]
  ring

theorem smoothMax_arg_pos {ε : ℝ} (hε : 0 < ε) (a b : ℝ) : 0 < (a - b) * (a - b) + ε ^ 2 := by
  have h1 := mul_self_nonneg (a - b)
  have h2 : 0 < ε ^ 2 := by positivity
  linarith

theorem smoothMax_zero_zero {ε : ℝ} (hε : 0 ≤ ε) : smoothMax ε 0 0 = 0 := by
  simp [smoothMax_eq, Real.sqrt_sq hε]

theorem le_smoothMax {ε : ℝ} (a b : ℝ) : max a b - ε / 2 ≤ smoothMax ε a b := by
  rw [smoothMax_eq]
  have h1 : |a - b| ≤ Real.sqrt ((a - b) ^ 2 + ε ^ 2) := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt (by nlinarith)
  rcases le_total a b with hab | hab
  · rw [max_eq_right hab]
    rw [abs_of_nonpos (by linarith)] at h1
    linarith
  · rw [max_eq_left hab]
    rw [abs_of_nonneg (by linarith)] at h1
    linarith

theorem smoothMax_le {ε : ℝ} (hε : 0 ≤ ε) (a b : ℝ) : smoothMax ε a b ≤ max a b := by
  rw [smoothMax_eq]
  have h1 : Real.sqrt ((a - b) ^ 2 + ε ^ 2) ≤ |a - b| + ε := by
    rw [Real.sqrt_le_left (by positivity)]
    nlinarith [abs_nonneg (a - b), sq_abs (a - b)]
  rcases le_total a b with hab | hab
  · rw [max_eq_right hab]
    rw [abs_of_nonpos (by linarith)] at h1
    linarith
  · rw [max_eq_left hab]
    rw [abs_of_nonneg (by linarith)] at h1
    linarith

theorem abs_smoothMax_le {ε : ℝ} (hε : 0 ≤ ε) (a b : ℝ) : |smoothMax ε a b| ≤ max |a| |b| + ε / 2 := by
  rw [abs_le]
  constructor
  · have := le_smoothMax (ε := ε) a b
    have h2 : -max |a| |b| ≤ max a b := by
      rcases le_total a b with hab | hab
      · rw [max_eq_right hab]; linarith [neg_abs_le b, le_max_right |a| |b|]
      · rw [max_eq_left hab]; linarith [neg_abs_le a, le_max_left |a| |b|]
    linarith
  · have := smoothMax_le hε a b
    have h2 : max a b ≤ max |a| |b| := max_le_max (le_abs_self a) (le_abs_self b)
    linarith

theorem sq_smoothMax_le {ε : ℝ} (hε : 0 ≤ ε) (a b : ℝ) :
    smoothMax ε a b ^ 2 ≤ a ^ 2 + b ^ 2 + ε * (|a| + |b|) + ε ^ 2 / 4 := by
  have h := abs_smoothMax_le hε a b
  have hm : 0 ≤ max |a| |b| := (abs_nonneg a).trans (le_max_left _ _)
  have hsq : smoothMax ε a b ^ 2 ≤ (max |a| |b| + ε / 2) ^ 2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) h 2
  have hm2 : max |a| |b| ^ 2 ≤ a ^ 2 + b ^ 2 := by
    rcases le_total |a| |b| with hab | hab
    · rw [max_eq_right hab, sq_abs]; nlinarith [sq_nonneg a]
    · rw [max_eq_left hab, sq_abs]; nlinarith [sq_nonneg b]
  have hm1 : max |a| |b| ≤ |a| + |b| := max_le (by linarith [abs_nonneg b]) (by linarith [abs_nonneg a])
  nlinarith

/-- The derivative of the smooth maximum of two differentiable functions: `p D₁ + (1 - p) D₂` with `p ∈ [0, 1]`. -/
theorem hasFDerivAt_smoothMax {ε : ℝ} (hε : 0 < ε) {φ₁ φ₂ : Euc d → ℝ} {D₁ D₂ : Euc d →L[ℝ] ℝ} {x : Euc d}
    (h₁ : HasFDerivAt φ₁ D₁ x) (h₂ : HasFDerivAt φ₂ D₂ x) :
    ∃ p : ℝ, 0 ≤ p ∧ p ≤ 1 ∧
      HasFDerivAt (fun y => smoothMax ε (φ₁ y) (φ₂ y)) (p • D₁ + (1 - p) • D₂) x := by
  set a := φ₁ x
  set b := φ₂ x
  set s := Real.sqrt ((a - b) ^ 2 + ε ^ 2) with hs
  have hq : (a - b) ^ 2 + ε ^ 2 ≠ 0 := by positivity
  have hspos : 0 < s := Real.sqrt_pos.2 (by positivity)
  have habs : |a - b| ≤ s := by
    rw [hs, ← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt (by nlinarith)
  set t := (a - b) / s with ht
  have ht1 : |t| ≤ 1 := by
    rw [ht, abs_div, abs_of_pos hspos, div_le_one hspos]
    exact habs
  refine ⟨(1 + t) / 2, by linarith [neg_abs_le t], by linarith [le_abs_self t], ?_⟩
  have hd := h₁.sub h₂
  have hsq := hd.mul hd
  have hsq' := hsq.add_const (ε ^ 2)
  have hsqrt := hsq'.sqrt (by simpa [sq] using hq)
  have hall := HasFDerivAt.sub_const (ε / 2) (HasFDerivAt.const_mul ((h₁.add h₂).add hsqrt) (1 / 2))
  refine HasFDerivAt.congr_fderiv hall ?_
  refine ContinuousLinearMap.ext fun v => ?_
  have hpx : ((φ₁ - φ₂) * (φ₁ - φ₂)) x = (φ₁ x - φ₂ x) * (φ₁ x - φ₂ x) := rfl
  have hsx : Real.sqrt ((φ₁ x - φ₂ x) * (φ₁ x - φ₂ x) + ε ^ 2) = s := by
    rw [hs]; congr 1; ring
  simp only [hpx, hsx]
  simp only [add_apply, FunLike.coe_smul, FunLike.coe_sub,
    Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
  rw [ht]
  field_simp
  ring

/-- `‖∇M_ε(φ₁, φ₂)‖ ≤ max(‖∇φ₁‖, ‖∇φ₂‖)` for differentiable `φ₁, φ₂`. -/
theorem norm_gradient_smoothMax_le {ε : ℝ} (hε : 0 < ε) {φ₁ φ₂ : Euc d → ℝ} {x : Euc d}
    (h₁ : DifferentiableAt ℝ φ₁ x) (h₂ : DifferentiableAt ℝ φ₂ x) :
    ‖gradient (fun y => smoothMax ε (φ₁ y) (φ₂ y)) x‖ ≤ max ‖gradient φ₁ x‖ ‖gradient φ₂ x‖ := by
  obtain ⟨p, hp0, hp1, hder⟩ := hasFDerivAt_smoothMax hε h₁.hasFDerivAt h₂.hasFDerivAt
  have hnorm : ∀ f : Euc d → ℝ, ‖gradient f x‖ = ‖fderiv ℝ f x‖ := fun f => by
    simp [gradient]
  rw [hnorm, hnorm, hnorm, hder.fderiv]
  calc ‖p • fderiv ℝ φ₁ x + (1 - p) • fderiv ℝ φ₂ x‖
      ≤ ‖p • fderiv ℝ φ₁ x‖ + ‖(1 - p) • fderiv ℝ φ₂ x‖ := norm_add_le _ _
    _ = p * ‖fderiv ℝ φ₁ x‖ + (1 - p) * ‖fderiv ℝ φ₂ x‖ := by
        rw [norm_smul, norm_smul, Real.norm_of_nonneg hp0, Real.norm_of_nonneg (by linarith)]
    _ ≤ p * max ‖fderiv ℝ φ₁ x‖ ‖fderiv ℝ φ₂ x‖ + (1 - p) * max ‖fderiv ℝ φ₁ x‖ ‖fderiv ℝ φ₂ x‖ :=
        add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) hp0)
          (mul_le_mul_of_nonneg_left (le_max_right _ _) (by linarith))
    _ = max ‖fderiv ℝ φ₁ x‖ ‖fderiv ℝ φ₂ x‖ := by ring

/-! ### The energy of the smooth maximum -/

section Energy

variable {D : Set (Euc d)} {φ φ₁ φ₂ : Euc d → ℝ}

/-- On test functions the 1-energy is the real integral `∫ (|∇φ|² + φ²)`. -/
theorem energyOne_eq_ofReal (h : IsCapTestFunction D φ) :
    energyOne φ = ENNReal.ofReal (∫ x, ‖gradient φ x‖ ^ 2 + φ x ^ 2) := by
  unfold energyOne
  rw [ofReal_integral_eq_lintegral_ofReal h.integrable_energy
    (Eventually.of_forall fun x => by positivity)]

theorem integral_energy_nonneg (φ : Euc d → ℝ) : 0 ≤ ∫ x, ‖gradient φ x‖ ^ 2 + φ x ^ 2 :=
  integral_nonneg fun x => by positivity

/-- The smooth maximum of two test functions is a test function. -/
theorem IsCapTestFunction.smoothMax_comp (h₁ : IsCapTestFunction D φ₁) (h₂ : IsCapTestFunction D φ₂) {ε : ℝ}
    (hε : 0 < ε) : IsCapTestFunction D fun x => ParameterizedWalk.smoothMax ε (φ₁ x) (φ₂ x) := by
  have hsupp : Function.support (fun x => smoothMax ε (φ₁ x) (φ₂ x)) ⊆ tsupport φ₁ ∪ tsupport φ₂ := by
    intro x hx
    by_contra hmem
    rw [mem_union, not_or] at hmem
    apply hx
    simp only [image_eq_zero_of_notMem_tsupport hmem.1, image_eq_zero_of_notMem_tsupport hmem.2,
      smoothMax_zero_zero hε.le]
  have hts : tsupport (fun x => smoothMax ε (φ₁ x) (φ₂ x)) ⊆ tsupport φ₁ ∪ tsupport φ₂ :=
    closure_minimal hsupp ((isClosed_tsupport _).union (isClosed_tsupport _))
  refine ⟨?_, ?_, hts.trans (union_subset h₁.2.2 h₂.2.2)⟩
  · unfold ParameterizedWalk.smoothMax
    refine (contDiff_const.mul ((h₁.1.add h₂.1).add ?_)).sub contDiff_const
    exact ((h₁.1.sub h₂.1).mul (h₁.1.sub h₂.1)).add contDiff_const |>.sqrt fun x =>
      (smoothMax_arg_pos hε (φ₁ x) (φ₂ x)).ne'
  · exact IsCompact.of_isClosed_subset (h₁.2.1.union h₂.2.1) (isClosed_tsupport _) hts

/-- The pointwise energy bound for the smooth maximum. -/
theorem energy_smoothMax_le (h₁ : IsCapTestFunction D φ₁) (h₂ : IsCapTestFunction D φ₂) {ε : ℝ} (hε : 0 < ε)
    (x : Euc d) :
    ‖gradient (fun y => smoothMax ε (φ₁ y) (φ₂ y)) x‖ ^ 2 + smoothMax ε (φ₁ x) (φ₂ x) ^ 2 ≤
      (‖gradient φ₁ x‖ ^ 2 + φ₁ x ^ 2) + (‖gradient φ₂ x‖ ^ 2 + φ₂ x ^ 2) + ε * (|φ₁ x| + |φ₂ x|) +
        (tsupport φ₁ ∪ tsupport φ₂).indicator (fun _ => ε ^ 2 / 4) x := by
  by_cases hx : x ∈ tsupport φ₁ ∪ tsupport φ₂
  · rw [indicator_of_mem hx]
    have hg := norm_gradient_smoothMax_le hε (h₁.differentiable x) (h₂.differentiable x)
    have hg2 : ‖gradient (fun y => smoothMax ε (φ₁ y) (φ₂ y)) x‖ ^ 2 ≤
        ‖gradient φ₁ x‖ ^ 2 + ‖gradient φ₂ x‖ ^ 2 := by
      refine (pow_le_pow_left₀ (norm_nonneg _) hg 2).trans ?_
      rcases le_total ‖gradient φ₁ x‖ ‖gradient φ₂ x‖ with hle | hle
      · rw [max_eq_right hle]; nlinarith [sq_nonneg ‖gradient φ₁ x‖]
      · rw [max_eq_left hle]; nlinarith [sq_nonneg ‖gradient φ₂ x‖]
    have hv := sq_smoothMax_le hε.le (φ₁ x) (φ₂ x)
    linarith
  · rw [indicator_of_notMem hx]
    rw [mem_union, not_or] at hx
    have hzero : (fun y => smoothMax ε (φ₁ y) (φ₂ y)) =ᶠ[𝓝 x] fun _ => (0 : ℝ) := by
      filter_upwards [(isClosed_tsupport φ₁).isOpen_compl.mem_nhds hx.1,
        (isClosed_tsupport φ₂).isOpen_compl.mem_nhds hx.2] with y hy₁ hy₂
      rw [image_eq_zero_of_notMem_tsupport hy₁, image_eq_zero_of_notMem_tsupport hy₂, smoothMax_zero_zero hε.le]
    have hgr : gradient (fun y => smoothMax ε (φ₁ y) (φ₂ y)) x = 0 := by
      rw [gradient, hzero.fderiv_eq]
      simp
    rw [hgr, hzero.eq_of_nhds]
    simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero]
    have := abs_nonneg (φ₁ x)
    have := abs_nonneg (φ₂ x)
    positivity

/-- The 1-energy of the smooth maximum: `∫ e(M_ε(φ₁,φ₂)) ≤ ∫ e(φ₁) + ∫ e(φ₂) + ε ∫(|φ₁| + |φ₂|) + (ε²/4) λ(S)`. -/
theorem integral_energy_smoothMax_le (h₁ : IsCapTestFunction D φ₁) (h₂ : IsCapTestFunction D φ₂) {ε : ℝ}
    (hε : 0 < ε) :
    ∫ x, ‖gradient (fun y => smoothMax ε (φ₁ y) (φ₂ y)) x‖ ^ 2 + smoothMax ε (φ₁ x) (φ₂ x) ^ 2 ≤
      (∫ x, ‖gradient φ₁ x‖ ^ 2 + φ₁ x ^ 2) + (∫ x, ‖gradient φ₂ x‖ ^ 2 + φ₂ x ^ 2) +
        ε * (∫ x, (|φ₁ x| + |φ₂ x|)) + ε ^ 2 / 4 * volume.real (tsupport φ₁ ∪ tsupport φ₂) := by
  have hS : IsCompact (tsupport φ₁ ∪ tsupport φ₂) := h₁.2.1.union h₂.2.1
  have hi₁ := h₁.integrable_energy
  have hi₂ := h₂.integrable_energy
  have hia : Integrable fun x => |φ₁ x| + |φ₂ x| :=
    ((h₁.1.continuous.abs.integrable_of_hasCompactSupport h₁.2.1.abs).add
      (h₂.1.continuous.abs.integrable_of_hasCompactSupport h₂.2.1.abs))
  have hiS : Integrable ((tsupport φ₁ ∪ tsupport φ₂).indicator fun _ => ε ^ 2 / 4) :=
    (integrableOn_const hS.measure_lt_top.ne).integrable_indicator hS.measurableSet
  have h12a : Integrable fun x => ‖gradient φ₁ x‖ ^ 2 + φ₁ x ^ 2 + (‖gradient φ₂ x‖ ^ 2 + φ₂ x ^ 2) +
      ε * (|φ₁ x| + |φ₂ x|) := (hi₁.add hi₂).add (hia.const_mul ε)
  have h12 : Integrable fun x => ‖gradient φ₁ x‖ ^ 2 + φ₁ x ^ 2 + (‖gradient φ₂ x‖ ^ 2 + φ₂ x ^ 2) :=
    hi₁.add hi₂
  have hεa : Integrable fun x => ε * (|φ₁ x| + |φ₂ x|) := hia.const_mul ε
  refine (integral_mono (h₁.smoothMax_comp h₂ hε).integrable_energy (h12a.add hiS)
    fun x => energy_smoothMax_le h₁ h₂ hε x).trans (le_of_eq ?_)
  simp only [Pi.add_apply]
  rw [integral_add h12a hiS, integral_add h12 hεa, integral_add hi₁ hi₂, integral_const_mul,
    integral_indicator_const _ hS.measurableSet, smul_eq_mul, mul_comm (volume.real _)]

end Energy

/-! ### Subadditivity on compact sets -/

section Compact

variable {D K₁ K₂ : Set (Euc d)}

/-- `Cap(K₁ ∪ K₂) ≤ E₁(φ₁) + E₁(φ₂)` for test functions `φᵢ ≥ 1` on `Kᵢ`. -/
theorem compactCapacity_union_le_energyOne {φ₁ φ₂ : Euc d → ℝ} (h₁ : IsCapTestFunction D φ₁)
    (h₂ : IsCapTestFunction D φ₂) (hK₁ : ∀ x ∈ K₁, 1 ≤ φ₁ x) (hK₂ : ∀ x ∈ K₂, 1 ≤ φ₂ x) :
    compactCapacity D (K₁ ∪ K₂) ≤ energyOne φ₁ + energyOne φ₂ := by
  obtain ⟨a₁, ha₁def⟩ : ∃ a, a = ∫ x, ‖gradient φ₁ x‖ ^ 2 + φ₁ x ^ 2 := ⟨_, rfl⟩
  obtain ⟨a₂, ha₂def⟩ : ∃ a, a = ∫ x, ‖gradient φ₂ x‖ ^ 2 + φ₂ x ^ 2 := ⟨_, rfl⟩
  obtain ⟨L, hLdef⟩ : ∃ a, a = ∫ x, (|φ₁ x| + |φ₂ x|) := ⟨_, rfl⟩
  obtain ⟨V, hVdef⟩ : ∃ a, a = volume.real (tsupport φ₁ ∪ tsupport φ₂) := ⟨_, rfl⟩
  have ha₁ : 0 ≤ a₁ := ha₁def ▸ integral_energy_nonneg φ₁
  have ha₂ : 0 ≤ a₂ := ha₂def ▸ integral_energy_nonneg φ₂
  have hbound : ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 2 → compactCapacity D (K₁ ∪ K₂) ≤
      ENNReal.ofReal ((1 - ε / 2)⁻¹ ^ 2 * (a₁ + a₂ + ε * L + ε ^ 2 / 4 * V)) := by
    intro ε hε hε1
    have hc0 : 0 < 1 - ε / 2 := by linarith
    have hψ : IsCapTestFunction D fun y => smoothMax ε (φ₁ y) (φ₂ y) := h₁.smoothMax_comp h₂ hε
    have hψK : ∀ x ∈ K₁ ∪ K₂, 1 ≤ (1 - ε / 2)⁻¹ * smoothMax ε (φ₁ x) (φ₂ x) := by
      intro x hx
      have hm : 1 ≤ max (φ₁ x) (φ₂ x) := by
        rcases hx with hx | hx
        · exact (hK₁ x hx).trans (le_max_left _ _)
        · exact (hK₂ x hx).trans (le_max_right _ _)
      have := le_smoothMax (ε := ε) (φ₁ x) (φ₂ x)
      rw [← div_eq_inv_mul, le_div_iff₀ hc0]
      linarith
    refine (compactCapacity_le (hψ.const_mul (1 - ε / 2)⁻¹) hψK).trans ?_
    rw [energyOne_const_mul hψ.differentiable, energyOne_eq_ofReal hψ, ← ENNReal.ofReal_mul (sq_nonneg _)]
    have key := integral_energy_smoothMax_le h₁ h₂ hε
    rw [← ha₁def, ← ha₂def, ← hLdef, ← hVdef] at key
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left key (sq_nonneg _))
  let f : ℕ → ℝ := fun n => (1 - 1 / ((n : ℝ) + 2) / 2)⁻¹ ^ 2 *
    (a₁ + a₂ + 1 / ((n : ℝ) + 2) * L + (1 / ((n : ℝ) + 2)) ^ 2 / 4 * V)
  have hbound' : ∀ n : ℕ, compactCapacity D (K₁ ∪ K₂) ≤ ENNReal.ofReal (f n) := fun n =>
    hbound _ (by positivity)
      (one_div_le_one_div_of_le (by norm_num) (by linarith [(n.cast_nonneg : (0 : ℝ) ≤ n)]))
  have h0 : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 2)) atTop (𝓝 0) := by
    have := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
    have h2 : Tendsto (fun n : ℕ => n + 1) atTop atTop := tendsto_add_atTop_nat 1
    convert this.comp h2 using 2 with n
    simp only [Function.comp_apply, Nat.cast_add, Nat.cast_one]
    ring
  have hlim : Tendsto f atTop (𝓝 ((1 - 0 / 2)⁻¹ ^ 2 * (a₁ + a₂ + 0 * L + 0 ^ 2 / 4 * V))) := by
    refine (((tendsto_const_nhds.sub (h0.div_const 2)).inv₀ (by norm_num)).pow 2).mul ?_
    exact ((tendsto_const_nhds.add (h0.mul tendsto_const_nhds)).add
      (((h0.pow 2).div_const 4).mul tendsto_const_nhds))
  have hlim' : Tendsto (fun n => ENNReal.ofReal (f n)) atTop (𝓝 (ENNReal.ofReal (a₁ + a₂))) := by
    have := ENNReal.tendsto_ofReal hlim
    simpa using this
  rw [energyOne_eq_ofReal h₁, energyOne_eq_ofReal h₂, ← ha₁def, ← ha₂def, ← ENNReal.ofReal_add ha₁ ha₂]
  exact ge_of_tendsto' hlim' hbound'

/-- **Subadditivity on compact sets**: `Cap(K₁ ∪ K₂) ≤ Cap(K₁) + Cap(K₂)`. -/
theorem compactCapacity_union_le : compactCapacity D (K₁ ∪ K₂) ≤ compactCapacity D K₁ + compactCapacity D K₂ := by
  refine ENNReal.le_of_forall_pos_le_add fun η hη hlt => ?_
  have h₁lt : compactCapacity D K₁ < compactCapacity D K₁ + η / 2 :=
    ENNReal.lt_add_right (ne_top_of_lt (lt_of_le_of_lt le_self_add hlt)) (by simpa using hη.ne')
  have h₂lt : compactCapacity D K₂ < compactCapacity D K₂ + η / 2 :=
    ENNReal.lt_add_right (ne_top_of_lt (lt_of_le_of_lt le_add_self hlt)) (by simpa using hη.ne')
  unfold compactCapacity at h₁lt h₂lt
  simp only [iInf_lt_iff] at h₁lt h₂lt
  obtain ⟨φ₁, hφ₁, hK₁, hlt₁⟩ := h₁lt
  obtain ⟨φ₂, hφ₂, hK₂, hlt₂⟩ := h₂lt
  calc compactCapacity D (K₁ ∪ K₂) ≤ energyOne φ₁ + energyOne φ₂ :=
        compactCapacity_union_le_energyOne hφ₁ hφ₂ hK₁ hK₂
    _ ≤ (compactCapacity D K₁ + η / 2) + (compactCapacity D K₂ + η / 2) := add_le_add hlt₁.le hlt₂.le
    _ = compactCapacity D K₁ + compactCapacity D K₂ + η := by
        rw [add_add_add_comm, ENNReal.add_halves]

/-- Finite subadditivity on compact sets. -/
theorem compactCapacity_biUnion_le {ι : Type*} (t : Finset ι) (K : ι → Set (Euc d)) :
    compactCapacity D (⋃ i ∈ t, K i) ≤ ∑ i ∈ t, compactCapacity D (K i) := by
  classical
  induction t using Finset.induction_on with
  | empty => simp [compactCapacity_empty]
  | insert i t hi ih =>
    rw [Finset.set_biUnion_insert, Finset.sum_insert hi]
    exact compactCapacity_union_le.trans (add_le_add le_rfl ih)

end Compact

/-! ### Countable subadditivity -/

section Countable

variable {D : Set (Euc d)}

/-- Countable subadditivity on open sets. -/
theorem openCapacity_iUnion_le (G : ℕ → Set (Euc d)) (hG : ∀ i, IsOpen (G i)) :
    openCapacity D (⋃ i, G i) ≤ ∑' i, openCapacity D (G i) := by
  refine openCapacity_le fun K hK hKG => ?_
  obtain ⟨t, ht⟩ := hK.elim_finite_subcover G hG hKG
  obtain ⟨L, hLc, hLG, hKL⟩ := hK.finite_compact_cover t G (fun i _ => hG i) ht
  calc compactCapacity D K = compactCapacity D (⋃ i ∈ t, L i) := by rw [← hKL]
    _ ≤ ∑ i ∈ t, compactCapacity D (L i) := compactCapacity_biUnion_le t L
    _ ≤ ∑ i ∈ t, openCapacity D (G i) :=
        Finset.sum_le_sum fun i _ => compactCapacity_le_openCapacity (hLc i) (hLG i)
    _ ≤ ∑' i, openCapacity D (G i) := ENNReal.sum_le_tsum t

/-- **Countable subadditivity** of the Brownian 1-capacity ([FOT11] Theorem 2.1.1). -/
theorem brownianCapacity_iUnion_le (A : ℕ → Set (Euc d)) :
    brownianCapacity D (⋃ i, A i) ≤ ∑' i, brownianCapacity D (A i) := by
  refine ENNReal.le_of_forall_pos_le_add fun η hη hlt => ?_
  obtain ⟨η', hη'pos, hη'sum⟩ := ENNReal.exists_pos_sum_of_countable (ε := η) (by simpa using hη.ne') ℕ
  have hfin : ∀ i, brownianCapacity D (A i) < ⊤ := fun i =>
    lt_of_le_of_lt (ENNReal.le_tsum (f := fun i => brownianCapacity D (A i)) i) hlt
  have hG : ∀ i, ∃ G, IsOpen G ∧ A i ⊆ G ∧ G ⊆ D ∧ brownianCapacity D G < brownianCapacity D (A i) + η' i :=
    fun i => exists_isOpen_lt_of_lt (ENNReal.lt_add_right (hfin i).ne (by simpa using (hη'pos i).ne'))
  choose G hGo hAG hGD hGlt using hG
  calc brownianCapacity D (⋃ i, A i) ≤ brownianCapacity D (⋃ i, G i) :=
        brownianCapacity_mono (iUnion_mono hAG)
    _ = openCapacity D (⋃ i, G i) := brownianCapacity_eq_openCapacity (isOpen_iUnion hGo) (iUnion_subset hGD)
    _ ≤ ∑' i, openCapacity D (G i) := openCapacity_iUnion_le G hGo
    _ = ∑' i, brownianCapacity D (G i) := by
        congr 1; funext i; rw [brownianCapacity_eq_openCapacity (hGo i) (hGD i)]
    _ ≤ ∑' i, (brownianCapacity D (A i) + η' i) := ENNReal.tsum_le_tsum fun i => (hGlt i).le
    _ = ∑' i, brownianCapacity D (A i) + ∑' i, (η' i : ℝ≥0∞) := ENNReal.tsum_add
    _ ≤ ∑' i, brownianCapacity D (A i) + η := add_le_add le_rfl hη'sum.le

/-- Subadditivity for two sets. -/
theorem brownianCapacity_union_le (A B : Set (Euc d)) :
    brownianCapacity D (A ∪ B) ≤ brownianCapacity D A + brownianCapacity D B := by
  have h := brownianCapacity_iUnion_le (D := D) (fun i : ℕ => if i = 0 then A else if i = 1 then B else ∅)
  have hU : (⋃ i : ℕ, if i = 0 then A else if i = 1 then B else ∅) = A ∪ B := by
    ext x
    simp only [mem_iUnion, mem_union]
    constructor
    · rintro ⟨i, hi⟩
      split_ifs at hi with h0 h1
      · exact Or.inl hi
      · exact Or.inr hi
      · exact absurd hi (notMem_empty x)
    · rintro (hx | hx)
      · exact ⟨0, by simpa using hx⟩
      · exact ⟨1, by simpa using hx⟩
  rw [hU] at h
  refine h.trans (le_of_eq ?_)
  rw [tsum_eq_sum (s := {0, 1}) (fun i hi => by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
    simp [hi.1, hi.2])]
  simp

/-- A countable union of sets of zero capacity has zero capacity. -/
theorem brownianCapacity_iUnion_eq_zero {A : ℕ → Set (Euc d)} (h : ∀ i, brownianCapacity D (A i) = 0) :
    brownianCapacity D (⋃ i, A i) = 0 :=
  le_antisymm ((brownianCapacity_iUnion_le A).trans (by simp [h])) zero_le

end Countable

/-! ### Quasi-open sets: closure properties -/

section QuasiOpen

variable {D A B Z : Set (Euc d)}

/-- A countable union of quasi-open sets is quasi-open. -/
theorem IsQuasiOpen.iUnion {A : ℕ → Set (Euc d)} (h : ∀ i, IsQuasiOpen D (A i)) : IsQuasiOpen D (⋃ i, A i) := by
  refine ⟨iUnion_subset fun i => (h i).1, fun ε hε => ?_⟩
  obtain ⟨ε', hε'pos, hε'sum⟩ := ENNReal.exists_pos_sum_of_countable hε.ne' ℕ
  have hG : ∀ i, ∃ G, IsOpen G ∧ G ⊆ D ∧ brownianCapacity D G < ε' i ∧ IsOpen (A i ∪ G) := fun i =>
    (h i).2 (ε' i) (by simpa using hε'pos i)
  choose G hGo hGD hGcap hAG using hG
  refine ⟨⋃ i, G i, isOpen_iUnion hGo, iUnion_subset hGD, ?_, ?_⟩
  · calc brownianCapacity D (⋃ i, G i) ≤ ∑' i, brownianCapacity D (G i) := brownianCapacity_iUnion_le G
      _ ≤ ∑' i, (ε' i : ℝ≥0∞) := ENNReal.tsum_le_tsum fun i => (hGcap i).le
      _ < ε := hε'sum
  · have : (⋃ i, A i) ∪ ⋃ i, G i = ⋃ i, ((A i ∪ G i) ∪ ⋃ j, G j) := by
      ext x
      simp only [mem_union, mem_iUnion]
      constructor
      · rintro (⟨i, hi⟩ | ⟨j, hj⟩)
        · exact ⟨i, Or.inl (Or.inl hi)⟩
        · exact ⟨j, Or.inr ⟨j, hj⟩⟩
      · rintro ⟨i, (hi | hi) | hi⟩
        · exact Or.inl ⟨i, hi⟩
        · exact Or.inr ⟨i, hi⟩
        · exact Or.inr hi
    rw [this]
    exact isOpen_iUnion fun i => (hAG i).union (isOpen_iUnion hGo)

/-- The union of two quasi-open sets is quasi-open. -/
theorem IsQuasiOpen.union (hA : IsQuasiOpen D A) (hB : IsQuasiOpen D B) : IsQuasiOpen D (A ∪ B) := by
  have h := IsQuasiOpen.iUnion (D := D) (A := fun i : ℕ => if i = 0 then A else B) fun i => by
    split_ifs
    · exact hA
    · exact hB
  have hU : (⋃ i : ℕ, if i = 0 then A else B) = A ∪ B := by
    ext x
    simp only [mem_iUnion, mem_union]
    constructor
    · rintro ⟨i, hi⟩
      split_ifs at hi
      · exact Or.inl hi
      · exact Or.inr hi
    · rintro (hx | hx)
      · exact ⟨0, by simpa using hx⟩
      · exact ⟨1, by simpa using hx⟩
  rwa [hU] at h

/-- The intersection of two quasi-open sets is quasi-open. -/
theorem IsQuasiOpen.inter (hA : IsQuasiOpen D A) (hB : IsQuasiOpen D B) : IsQuasiOpen D (A ∩ B) := by
  refine ⟨inter_subset_left.trans hA.1, fun ε hε => ?_⟩
  have hε2 : 0 < ε / 2 := by simpa using hε.ne'
  obtain ⟨G, hG, hGD, hGcap, hAG⟩ := hA.2 (ε / 2) hε2
  obtain ⟨G', hG', hG'D, hG'cap, hBG'⟩ := hB.2 (ε / 2) hε2
  refine ⟨G ∪ G', hG.union hG', union_subset hGD hG'D, ?_, ?_⟩
  · calc brownianCapacity D (G ∪ G') ≤ brownianCapacity D G + brownianCapacity D G' :=
          brownianCapacity_union_le G G'
      _ < ε / 2 + ε / 2 := ENNReal.add_lt_add hGcap hG'cap
      _ = ε := ENNReal.add_halves ε
  · have : A ∩ B ∪ (G ∪ G') = ((A ∪ G) ∪ G') ∩ ((B ∪ G') ∪ G) := by
      ext x
      simp only [mem_union, mem_inter_iff]
      tauto
    rw [this]
    exact (hAG.union hG').inter (hBG'.union hG)

/-- Adding a set of zero capacity keeps a set quasi-open. -/
theorem IsQuasiOpen.union_of_brownianCapacity_eq_zero (hA : IsQuasiOpen D A) (hZD : Z ⊆ D)
    (hZ : brownianCapacity D Z = 0) : IsQuasiOpen D (A ∪ Z) :=
  hA.union (isQuasiOpen_of_brownianCapacity_eq_zero hZD hZ)

/-- Removing a set of zero capacity keeps a set quasi-open. -/
theorem IsQuasiOpen.diff_of_brownianCapacity_eq_zero (hA : IsQuasiOpen D A) (hZ : brownianCapacity D Z = 0) :
    IsQuasiOpen D (A \ Z) := by
  refine ⟨sdiff_subset.trans hA.1, fun ε hε => ?_⟩
  have hε2 : 0 < ε / 2 := by simpa using hε.ne'
  obtain ⟨G, hG, hGD, hGcap, hAG⟩ := hA.2 (ε / 2) hε2
  obtain ⟨G', hG', hZG', hG'D, hG'cap⟩ := exists_isOpen_lt_of_lt (hZ.trans_lt hε2)
  refine ⟨G ∪ G', hG.union hG', union_subset hGD hG'D, ?_, ?_⟩
  · calc brownianCapacity D (G ∪ G') ≤ brownianCapacity D G + brownianCapacity D G' :=
          brownianCapacity_union_le G G'
      _ < ε / 2 + ε / 2 := ENNReal.add_lt_add hGcap hG'cap
      _ = ε := ENNReal.add_halves ε
  · have : A \ Z ∪ (G ∪ G') = (A ∪ G) ∪ G' := by
      ext x
      by_cases hxZ : x ∈ Z
      · have := hZG' hxZ
        simp only [mem_union, Set.mem_sdiff]
        tauto
      · simp only [mem_union, Set.mem_sdiff]
        tauto
    rw [this]
    exact hAG.union hG'

end QuasiOpen

/-! ### The nest formulation of [FOT11] -/

section Nest

variable {D A : Set (Euc d)}

/-- An `E`-nest in `D` ([FOT11] §2.1): an increasing sequence of relatively closed subsets `F_k` of `D` with
`Cap(D \ F_k) → 0`. -/
def IsCapNest (D : Set (Euc d)) (F : ℕ → Set (Euc d)) : Prop :=
  Monotone F ∧ (∀ k, ∃ C, IsClosed C ∧ F k = D ∩ C) ∧ Tendsto (fun k => brownianCapacity D (D \ F k)) atTop (𝓝 0)

/-- **Quasi-open sets in the sense of [FOT11]**: `A ⊆ D` is quasi-open iff there is a nest `{F_k}` such that each
`A ∩ F_k` is relatively open in `F_k`. -/
theorem isQuasiOpen_iff_exists_nest (hD : IsOpen D) :
    IsQuasiOpen D A ↔ A ⊆ D ∧ ∃ F : ℕ → Set (Euc d), IsCapNest D F ∧
      ∀ k, ∃ O, IsOpen O ∧ A ∩ F k = O ∩ F k := by
  constructor
  · intro hA
    refine ⟨hA.1, ?_⟩
    have hG : ∀ j : ℕ, ∃ G, IsOpen G ∧ G ⊆ D ∧ brownianCapacity D G < ((1 / 2 : ℝ≥0∞) ^ j) ∧ IsOpen (A ∪ G) :=
      fun j => hA.2 _ (ENNReal.pow_pos (by norm_num) j)
    choose G hGo hGD hGcap hAG using hG
    refine ⟨fun k => D \ ⋃ j ≥ k, G j, ⟨?_, ?_, ?_⟩, fun k => ⟨A ∪ G k, hAG k, ?_⟩⟩
    · intro k l hkl x hx
      refine ⟨hx.1, fun hmem => hx.2 ?_⟩
      obtain ⟨j, hj, hxj⟩ := mem_iUnion₂.1 hmem
      exact mem_iUnion₂.2 ⟨j, hkl.trans hj, hxj⟩
    · intro k
      refine ⟨(⋃ j ≥ k, G j)ᶜ, (isOpen_biUnion fun j _ => hGo j).isClosed_compl, ?_⟩
      ext x
      simp only [Set.mem_sdiff, mem_inter_iff, mem_compl_iff]
    · have hle : ∀ k, brownianCapacity D (D \ (D \ ⋃ j ≥ k, G j)) ≤ (1 / 2 : ℝ≥0∞) ^ k * 2 := by
        intro k
        have hsub : D \ (D \ ⋃ j ≥ k, G j) ⊆ ⋃ i : ℕ, G (i + k) := by
          intro x hx
          have hx' : x ∈ ⋃ j ≥ k, G j := by
            by_contra h
            exact hx.2 ⟨hx.1, h⟩
          obtain ⟨j, hj, hxj⟩ := mem_iUnion₂.1 hx'
          exact mem_iUnion.2 ⟨j - k, by rwa [Nat.sub_add_cancel hj]⟩
        calc brownianCapacity D (D \ (D \ ⋃ j ≥ k, G j)) ≤ brownianCapacity D (⋃ i : ℕ, G (i + k)) :=
              brownianCapacity_mono hsub
          _ ≤ ∑' i, brownianCapacity D (G (i + k)) := brownianCapacity_iUnion_le _
          _ ≤ ∑' i : ℕ, (1 / 2 : ℝ≥0∞) ^ (i + k) := ENNReal.tsum_le_tsum fun i => (hGcap (i + k)).le
          _ = (1 / 2 : ℝ≥0∞) ^ k * ∑' i : ℕ, (1 / 2 : ℝ≥0∞) ^ i := by
              rw [← ENNReal.tsum_mul_left]
              congr 1
              funext i
              rw [pow_add, mul_comm]
          _ = (1 / 2 : ℝ≥0∞) ^ k * 2 := by
              rw [ENNReal.tsum_geometric]
              norm_num
      have h0 : Tendsto (fun k : ℕ => (1 / 2 : ℝ≥0∞) ^ k * 2) atTop (𝓝 0) := by
        have := ENNReal.Tendsto.mul_const (b := 2)
          (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one (r := 1 / 2) (by norm_num)) (Or.inr (by norm_num))
        simpa using this
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h0 (fun k => zero_le) hle
    · ext x
      constructor
      · rintro ⟨hxA, hxF⟩
        exact ⟨Or.inl hxA, hxF⟩
      · rintro ⟨hxA | hxG, hxF⟩
        · exact ⟨hxA, hxF⟩
        · exact absurd (mem_iUnion₂.2 ⟨k, le_refl k, hxG⟩) hxF.2
  · rintro ⟨hAD, F, ⟨-, hFc, hF0⟩, hAF⟩
    refine ⟨hAD, fun ε hε => ?_⟩
    obtain ⟨k, hk⟩ := (hF0.eventually (gt_mem_nhds hε)).exists
    obtain ⟨C, hC, hFk⟩ := hFc k
    obtain ⟨O, hO, hAO⟩ := hAF k
    have hDF : D \ F k = D ∩ Cᶜ := by rw [hFk]; ext x; simp
    refine ⟨D \ F k, by rw [hDF]; exact hD.inter hC.isOpen_compl, sdiff_subset, hk, ?_⟩
    have : A ∪ D \ F k = (O ∩ D) ∪ (D \ F k) := by
      ext x
      constructor
      · rintro (hxA | hx)
        · by_cases hxF : x ∈ F k
          · have : x ∈ O ∩ F k := hAO ▸ ⟨hxA, hxF⟩
            exact Or.inl ⟨this.1, hAD hxA⟩
          · exact Or.inr ⟨hAD hxA, hxF⟩
        · exact Or.inr hx
      · rintro (⟨hxO, hxD⟩ | hx)
        · by_cases hxF : x ∈ F k
          · have : x ∈ A ∩ F k := hAO.symm ▸ ⟨hxO, hxF⟩
            exact Or.inl this.1
          · exact Or.inr ⟨hxD, hxF⟩
        · exact Or.inr hx
    rw [this, hDF]
    exact (hO.inter hD).union (hD.inter hC.isOpen_compl)

end Nest

end ParameterizedWalk
