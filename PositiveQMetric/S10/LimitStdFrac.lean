import PositiveQMetric.S10.LimitStdCapped
import PositiveQMetric.S18.AssemblyInputs
import PositiveQMetric.S18.AssemblyMenus
import PositiveQMetric.Interfaces.I03Pinned
import PositiveQMetric.S19.ShellMesh
import PositiveQMetric.S19.Rescaling
import PositiveQMetric.S05.ShellCharging
import PositiveQMetric.Bridges.F0.Common
import PositiveQMetric.S01.StationarySplit

/-!
# PR-SV-10 round 7: deterministic geometry for the fractional cutoffs

Helpers for moving SV-10.14 from integer cutoffs to real cutoffs by the exact scaling of the
pinned field:

* cubical radius `‖·‖_∞` and the centered boxes, frontiers and buffers;
* the sub-arm lemma `s10f_subArm`: a path from `‖·‖_∞ ≤ α` to `‖·‖_∞ ≥ β` contains a sub-path
  that is an arm of the centered annulus `(α, β)`;
* LFPP lengths: sub-paths are shorter (`s10f_weightedLength_subPath_le`), dilations scale by `r`
  (`s10f_weightedLength_smul`), and constants in the field factor out
  (`s10f_weightedLength_add_const`);
* the field identity `s10f_field_dilate`: the cutoff-`(N+θ)` pinned field at `2^{-θ}u` is the
  cutoff-`N` field of the normalized dilation `T_{2^{-θ}} h` at `u`, plus `h_{2^{-θ}}(0)`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory Metric
open scoped ENNReal NNReal

namespace PositiveQMetric.S11

open Assembly Interfaces

section Geometry

variable {d : ℕ}

theorem s10f_abs_le_cR (x : Space d) (i : Fin d) : |x i| ≤ cubicalRadius x := by
  have := norm_le_pi_norm (fun i : Fin d => x i) i
  simpa [cubicalRadius, Real.norm_eq_abs] using this

theorem s10f_cR_le_iff {x : Space d} {a : ℝ} (ha : 0 ≤ a) :
    cubicalRadius x ≤ a ↔ ∀ i, |x i| ≤ a := by
  unfold cubicalRadius
  rw [pi_norm_le_iff_of_nonneg ha]
  simp [Real.norm_eq_abs]

theorem s10f_cR_lt_iff {x : Space d} {a : ℝ} (ha : 0 < a) :
    cubicalRadius x < a ↔ ∀ i, |x i| < a := by
  unfold cubicalRadius
  rw [pi_norm_lt_iff ha]
  simp [Real.norm_eq_abs]

theorem s10f_continuous_cR : Continuous (cubicalRadius (d := d)) := by
  unfold cubicalRadius
  exact continuous_norm.comp (continuous_pi fun i => (EuclideanSpace.proj i).continuous)

theorem s10f_cR_smul (c : ℝ) (x : Space d) : cubicalRadius (c • x) = |c| * cubicalRadius x :=
  cubicalRadius_smul c x

theorem s10f_mem_closure_box {a : ℝ} (ha : 0 < a) {x : Space d} (hx : ∀ i, |x i| ≤ a) :
    x ∈ closure (box a (0 : Space d)) := by
  have h1 : a⁻¹ • x ∈ closure (box (1 : ℝ) (0 : Space d)) := s10m_mem_closure_box_one fun i => by
    simp only [PiLp.smul_apply, smul_eq_mul, abs_mul, abs_inv, abs_of_pos ha]
    rw [inv_mul_le_iff₀ ha, mul_one]
    exact hx i
  have h2 := map_mem_closure (continuous_const_smul a) h1 (t := box a (0 : Space d))
    (fun y hy i => by
      have := hy i
      simp only [PiLp.zero_apply, sub_zero] at this
      simp only [PiLp.smul_apply, smul_eq_mul, PiLp.zero_apply, sub_zero, abs_mul,
        abs_of_pos ha]
      nlinarith [abs_nonneg (y i)])
  simpa [smul_smul, mul_inv_cancel₀ ha.ne'] using h2

theorem s10f_abs_le_of_mem_closure_box {a : ℝ} {x : Space d}
    (hx : x ∈ closure (box a (0 : Space d))) : ∀ i, |x i| ≤ a := by
  have h := closure_obox_subset_cbox (0 : Space d) a hx
  intro i
  have := h i
  simpa using this

/-- Membership in the buffer of a centered annulus in terms of the cubical radius. -/
theorem s10f_mem_buffer_of {A : Annulus d} (hc : A.center = 0) {x : Space d}
    (h1 : A.inner.1 / 2 < cubicalRadius x) (h2 : cubicalRadius x < 2 * A.outer.1) :
    x ∈ annularBuffer A := by
  unfold annularBuffer
  rw [hc]
  refine ⟨fun i => ?_, fun hcl => ?_⟩
  · have := (s10f_cR_lt_iff (by linarith [A.outer.2] : (0 : ℝ) < 2 * A.outer.1)).mp h2 i
    simpa using this
  · have := s10f_abs_le_of_mem_closure_box hcl
    have hle := (s10f_cR_le_iff (by linarith [A.inner.2] : (0 : ℝ) ≤ A.inner.1 / 2)).mpr this
    linarith

theorem s10f_cR_of_mem_buffer {A : Annulus d} (hc : A.center = 0) {x : Space d}
    (hx : x ∈ annularBuffer A) :
    A.inner.1 / 2 < cubicalRadius x ∧ cubicalRadius x < 2 * A.outer.1 := by
  unfold annularBuffer at hx
  rw [hc] at hx
  obtain ⟨hb, hcl⟩ := hx
  refine ⟨?_, ?_⟩
  · by_contra hcon
    push Not at hcon
    apply hcl
    exact s10f_mem_closure_box (by linarith [A.inner.2])
      ((s10f_cR_le_iff (by linarith [A.inner.2])).mp hcon)
  · refine (s10f_cR_lt_iff (by linarith [A.outer.2])).mpr fun i => ?_
    have := hb i
    simpa using this

theorem s10f_cR_of_mem_frontier {a : ℝ} (ha : 0 < a) {x : Space d}
    (hx : x ∈ frontier (box a (0 : Space d))) : cubicalRadius x = a := by
  have h := i06_frontier_box_subset_lsph (0 : Space d) a hx
  rw [HigherDimLQGMetric.DGZ.mem_lsph] at h
  obtain ⟨h1, h2⟩ := h
  refine le_antisymm ((s10f_cR_le_iff ha.le).mpr fun i => ?_) ?_
  · have := h1 i
    simpa using this
  · by_contra hcon
    push Not at hcon
    apply h2
    intro i
    have := (s10f_abs_le_cR x i).trans_lt hcon
    simpa using this

theorem s10f_mem_frontier_of_cR {a : ℝ} (ha : 0 < a) {x : Space d}
    (h : cubicalRadius x = a) : x ∈ frontier (box a (0 : Space d)) :=
  i03_lsph_subset_frontier (0 : Space d) ha (mem_lsph_of_cubicalRadius ha (by simpa using h))

/-- The centered cubical annulus with radii `α < β`. -/
def s10fAnn (d : ℕ) (α β : ℝ) (hα : 0 < α) (hαβ : α < β) : Annulus d :=
  ⟨0, ⟨α, hα⟩, ⟨β, hα.trans hαβ⟩, hαβ⟩

/-- **Sub-arms.** A piecewise-`C¹` path from `‖·‖_∞ ≤ α` to `‖·‖_∞ ≥ β` contains a sub-path that
is an arm of the centered annulus `(α, β)`. -/
theorem s10f_subArm {P : ℝ → Space d} (hP : HigherDimLFPP.IsPcwC1Path P (P 0) (P 1))
    {α β : ℝ} (hα : 0 < α) (hαβ : α < β) (h0 : cubicalRadius (P 0) ≤ α)
    (h1 : β ≤ cubicalRadius (P 1)) :
    ∃ s₁ s₂ : ℝ, 0 ≤ s₁ ∧ s₁ ≤ s₂ ∧ s₂ ≤ 1 ∧
      S10BIsArm (annularBuffer (s10fAnn d α β hα hαβ)) (i07cInner (s10fAnn d α β hα hαβ))
        (i07cOuter (s10fAnn d α β hα hαβ)) (HigherDimLFPP.subPath P s₁ s₂) := by
  obtain ⟨s₁, s₂, h0s, h12, h2s, hf1, hf2, hmid⟩ :=
    s19_exists_crossing_subinterval (f := fun u => cubicalRadius (P u)) zero_le_one
      (s10f_continuous_cR.comp_continuousOn hP.continuousOn) hαβ h0 h1
  refine ⟨s₁, s₂, h0s, h12, h2s, ⟨?_, ?_, ?_, ?_⟩⟩
  · have := hP.subPath h0s h12 h2s
    simpa using this
  · intro u hu
    have hm := HigherDimLFPP.affine_mem_Icc h12 hu
    obtain ⟨hlo, hhi⟩ := hmid _ hm
    refine s10f_mem_buffer_of rfl ?_ ?_
    · show α / 2 < cubicalRadius (P ((s₂ - s₁) * u + s₁))
      linarith
    · show cubicalRadius (P ((s₂ - s₁) * u + s₁)) < 2 * β
      linarith
  · show HigherDimLFPP.subPath P s₁ s₂ 0 ∈ frontier (box α (0 : Space d))
    rw [HigherDimLFPP.subPath_zero]
    exact s10f_mem_frontier_of_cR hα hf1
  · show HigherDimLFPP.subPath P s₁ s₂ 1 ∈ frontier (box β (0 : Space d))
    rw [HigherDimLFPP.subPath_one]
    exact s10f_mem_frontier_of_cR (hα.trans hαβ) hf2

end Geometry

/-! ### LFPP lengths under sub-paths, dilations and constants -/

section Lengths

variable {d : ℕ}

theorem s10f_deriv_subPath (P : ℝ → Space d) (s₁ s₂ u : ℝ) :
    deriv (HigherDimLFPP.subPath P s₁ s₂) u = (s₂ - s₁) • deriv P ((s₂ - s₁) * u + s₁) := by
  have h1 : HigherDimLFPP.subPath P s₁ s₂ =
      fun u => (fun v => P (v + s₁)) ((s₂ - s₁) * u) := rfl
  rw [h1]
  refine (deriv_comp_mul_left (s₂ - s₁) (fun v => P (v + s₁)) u).trans ?_
  rw [deriv_comp_add_const P s₁ ((s₂ - s₁) * u)]

theorem s10f_weightedLength_subPath_le (ξ : ℝ) (φ : Space d → ℝ) (P : ℝ → Space d)
    {s₁ s₂ : ℝ} (h0 : 0 ≤ s₁) (h12 : s₁ ≤ s₂) (h1 : s₂ ≤ 1) :
    weightedLength ξ φ (HigherDimLFPP.subPath P s₁ s₂) ≤ weightedLength ξ φ P := by
  set g : ℝ → ℝ≥0∞ := fun v => ENNReal.ofReal (Real.exp (ξ * φ (P v)) * ‖deriv P v‖) with hg
  set c : ℝ := s₂ - s₁ with hc
  have hc0 : 0 ≤ c := sub_nonneg.mpr h12
  have hpt : ∀ u, ENNReal.ofReal (Real.exp (ξ * φ (HigherDimLFPP.subPath P s₁ s₂ u)) *
      ‖deriv (HigherDimLFPP.subPath P s₁ s₂) u‖) = ENNReal.ofReal |c| * g (c * u + s₁) := by
    intro u
    rw [s10f_deriv_subPath, norm_smul, Real.norm_eq_abs, ← ENNReal.ofReal_mul (abs_nonneg _)]
    simp only [HigherDimLFPP.subPath, hc]
    congr 1
    ring
  show HigherDimLQGMetric.lfppLen ξ φ _ ≤ HigherDimLQGMetric.lfppLen ξ φ P
  unfold HigherDimLQGMetric.lfppLen
  simp_rw [hpt]
  rcases hc0.lt_or_eq with hcpos | hczero
  · have hderiv : ∀ x ∈ Icc (0 : ℝ) 1,
        HasDerivWithinAt (fun u => c * u + s₁) c (Icc 0 1) x := fun x _ => by
      simpa using (((hasDerivAt_id x).const_mul c).add_const s₁).hasDerivWithinAt
    have hinj : InjOn (fun u => c * u + s₁) (Icc (0 : ℝ) 1) := fun x _ y _ hxy => by
      simp only at hxy
      have := mul_left_cancel₀ hcpos.ne' (add_right_cancel hxy)
      exact this
    rw [← lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Icc hderiv hinj g]
    refine lintegral_mono_set ?_
    rintro _ ⟨u, hu, rfl⟩
    have := HigherDimLFPP.affine_mem_Icc h12 hu
    exact ⟨h0.trans this.1, this.2.trans h1⟩
  · rw [← hczero]
    simp

theorem s10f_weightedLength_smul (ξ : ℝ) (ψ : Space d → ℝ) (Q : ℝ → Space d) {r : ℝ}
    (hr : 0 < r) :
    weightedLength ξ ψ (fun u => r • Q u) =
      ENNReal.ofReal r * weightedLength ξ (fun x => ψ (r • x)) Q := by
  show HigherDimLQGMetric.lfppLen ξ ψ _ = _ * HigherDimLQGMetric.lfppLen ξ _ Q
  unfold HigherDimLQGMetric.lfppLen
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  congr 1
  funext t
  have hd : deriv (fun u => r • Q u) t = r • deriv Q t := deriv_const_smul_field r Q
  rw [hd, norm_smul, Real.norm_eq_abs, abs_of_pos hr, ← ENNReal.ofReal_mul hr.le]
  congr 1
  ring

theorem s10f_weightedLength_add_const (ξ : ℝ) (Φ : Space d → ℝ) (c : ℝ) (Q : ℝ → Space d) :
    weightedLength ξ (fun x => Φ x + c) Q =
      ENNReal.ofReal (Real.exp (ξ * c)) * weightedLength ξ Φ Q := by
  show HigherDimLQGMetric.lfppLen ξ _ Q = _ * HigherDimLQGMetric.lfppLen ξ Φ Q
  unfold HigherDimLQGMetric.lfppLen
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  congr 1
  funext t
  rw [← ENNReal.ofReal_mul (Real.exp_pos _).le]
  congr 1
  rw [mul_add, Real.exp_add]
  ring

end Lengths


/-! ### The exact dilation of the pinned field -/

section Dilation

variable {d : ℕ}

theorem s10f_wl_dilate (ξ : ℝ) {ψ Φ : Space d → ℝ} {r c : ℝ} (hr : 0 < r)
    (hψ : ∀ u, ψ (r • u) = Φ u + c) (Q : ℝ → Space d) :
    weightedLength ξ ψ (fun u => r • Q u) =
      ENNReal.ofReal r * (ENNReal.ofReal (Real.exp (ξ * c)) * weightedLength ξ Φ Q) := by
  rw [s10f_weightedLength_smul _ _ _ hr,
    show (fun x => ψ (r • x)) = fun x => Φ x + c from funext hψ, s10f_weightedLength_add_const]

theorem s10f_wdi_dilate (ξ : ℝ) {ψ Φ : Space d → ℝ} (hψc : Continuous ψ) (hΦc : Continuous Φ)
    {r c : ℝ} (hr : 0 < r) (hψ : ∀ u, ψ (r • u) = Φ u + c) {V V' : Set (Space d)}
    (hVV : ∀ x ∈ V', r • x ∈ V) (x y : Space d) :
    weightedDistanceIn ξ ψ V (r • x) (r • y) ≤
      ENNReal.ofReal r * (ENNReal.ofReal (Real.exp (ξ * c)) * weightedDistanceIn ξ Φ V' x y) := by
  have e : ∀ z : Space d, (0 : Space d) + r • z = r • z := fun z => zero_add _
  have himg : (fun u => (0 : Space d) + r • u) '' V' ⊆ V := by
    rintro _ ⟨u, hu, rfl⟩
    show (0 : Space d) + r • u ∈ V
    rw [e]
    exact hVV u hu
  rw [← e x, ← e y]
  refine (weightedDistanceIn_anti ξ ψ himg _ _).trans (le_of_eq ?_)
  rw [S01.weightedDistanceIn_similarity ξ hψc 0 hr V' x y]
  congr 1
  rw [show (fun u => ψ (0 + r • u)) = fun u => Φ u + c from funext fun u => by rw [e]; exact hψ u]
  exact Bridges.weightedDistanceIn_add_const ξ hΦc c V' x y

theorem s10f_scale_eq (N : ℕ) {θ : ℝ} (hθ : 0 ≤ θ) :
    Bridges.divScaleF (i07cScale ((N : ℝ) + θ)) ⟨(2 : ℝ) ^ (-θ), by positivity⟩ =
      i07cScale (N : ℝ) := by
  apply Subtype.ext
  show (2 : ℝ) ^ (-((Real.toNNReal ((N : ℝ) + θ) : ℝ))) / (2 : ℝ) ^ (-θ) =
    (2 : ℝ) ^ (-((Real.toNNReal (N : ℝ) : ℝ)))
  rw [Real.coe_toNNReal _ (by positivity), Real.coe_toNNReal _ (by positivity),
    ← Real.rpow_sub (by norm_num)]
  congr 1
  ring

/-- **The exact scaling of the pinned field**: the cutoff-`(N+θ)` field at `2^{-θ}u` is the
cutoff-`N` field of the normalized dilation `T_{2^{-θ}}h` at `u`, plus `h_{2^{-θ}}(0)`. -/
theorem s10f_field_dilate (p : Parameters) (N : ℕ) {θ : ℝ} (hθ : 0 ≤ θ)
    (h : Distribution p.d) (u : Space p.d) :
    i07cField p ((N : ℝ) + θ) h ((2 : ℝ) ^ (-θ) • u) =
      i07cField p (N : ℝ) (s19NormalizedDilation p ((2 : ℝ) ^ (-θ)) h) u +
        HigherDimLQGMetric.sphereAvg h ((2 : ℝ) ^ (-θ)) 0 := by
  have h1 := Bridges.mollify_affine p.ρ (i07cScale ((N : ℝ) + θ))
    ⟨(2 : ℝ) ^ (-θ), by positivity⟩ h 0 u
  rw [zero_add, s10f_scale_eq N hθ] at h1
  unfold i07cField
  rw [show ((2 : ℝ) ^ (-θ)) • u = (⟨(2 : ℝ) ^ (-θ), by positivity⟩ : Scale).1 • u from rfl, h1]
  unfold s19NormalizedDilation
  rw [mollify_addConst]
  ring

end Dilation

/-! ### Two fixed annuli cover every fractional shift -/

section Cases

variable {d : ℕ}

/-- Inner radius of the two fixed annuli: `71/25` (shifts `r ≥ 141/200`) and `4` (`r < 141/200`). -/
def s10fα (b : Bool) : ℝ := if b then 4 else 71 / 25
/-- Outer radius of the two fixed annuli: `3` and `17/4`. -/
def s10fβ (b : Bool) : ℝ := if b then 17 / 4 else 3

theorem s10fα_pos (b : Bool) : 0 < s10fα b := by cases b <;> norm_num [s10fα]
theorem s10fαβ (b : Bool) : s10fα b < s10fβ b := by cases b <;> norm_num [s10fα, s10fβ]

/-- The two fixed annuli. -/
def s10fA (d : ℕ) (b : Bool) : Annulus d := s10fAnn d (s10fα b) (s10fβ b) (s10fα_pos b) (s10fαβ b)

/-- The dilation factors served by each fixed annulus. -/
def s10fI (b : Bool) : Set ℝ := if b then Icc (1 / 2) (141 / 200 + 1 / 2000) else Icc (141 / 200) 1

/-- Which fixed annulus serves the dilation factor `r`. -/
def s10fCase (r : ℝ) : Bool := decide (r < 141 / 200)

theorem s10f_I_bounds {b : Bool} {s : ℝ} (hs : s ∈ s10fI b) :
    0 < s ∧ 2 ≤ s * s10fα b ∧ s * s10fβ b ≤ 3 := by
  cases b
  · simp only [s10fI, s10fα, s10fβ, Bool.false_eq_true, ite_false, mem_Icc] at hs ⊢
    obtain ⟨h1, h2⟩ := hs
    refine ⟨by linarith, by nlinarith, by nlinarith⟩
  · simp only [s10fI, s10fα, s10fβ, ite_true, mem_Icc] at hs ⊢
    obtain ⟨h1, h2⟩ := hs
    refine ⟨by linarith, by nlinarith, by nlinarith⟩

theorem s10f_isCompact_I (b : Bool) : IsCompact (s10fI b) := by
  cases b
  · simp only [s10fI, Bool.false_eq_true, ite_false]; exact isCompact_Icc
  · simp only [s10fI, ite_true]; exact isCompact_Icc

theorem s10f_mem_I {r r' : ℝ} (hr1 : 1 / 2 < r) (hr2 : r ≤ 1) (hrr' : r ≤ r') (hr'1 : r' ≤ 1)
    (hr'r : r' ≤ r + 1 / 2000) : r ∈ s10fI (s10fCase r) ∧ r' ∈ s10fI (s10fCase r) := by
  by_cases h : r < 141 / 200
  · have hc : s10fCase r = true := by simp [s10fCase, h]
    rw [hc]
    simp only [s10fI, ite_true, mem_Icc]
    refine ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  · have hc : s10fCase r = false := by simp [s10fCase, h]
    rw [hc]
    simp only [s10fI, Bool.false_eq_true, ite_false, mem_Icc]
    push Not at h
    refine ⟨⟨h, hr2⟩, ⟨by linarith, hr'1⟩⟩

theorem s10f_dilate_mem_buffer {b : Bool} {s : ℝ} (hs : s ∈ s10fI b) {x : Space d}
    (hx : x ∈ annularBuffer (s10fA d b)) : s • x ∈ annularBuffer (stdAnnulus d) := by
  obtain ⟨hs0, h2, h3⟩ := s10f_I_bounds hs
  obtain ⟨hx1, hx2⟩ := s10f_cR_of_mem_buffer rfl hx
  change s10fα b / 2 < cubicalRadius x at hx1
  change cubicalRadius x < 2 * s10fβ b at hx2
  refine s10f_mem_buffer_of rfl ?_ ?_
  · rw [s10f_cR_smul, abs_of_pos hs0]
    show (2 : ℝ) / 2 < s * cubicalRadius x
    nlinarith
  · rw [s10f_cR_smul, abs_of_pos hs0]
    show s * cubicalRadius x < 2 * 3
    nlinarith

/-- **A standard arm, shrunk by `r`, contains an arm of the fixed annulus serving `r`.** -/
theorem s10f_std_subArm {P : ℝ → Space d}
    (hP : S10BIsArm (annularBuffer (stdAnnulus d)) (i07cInner (stdAnnulus d))
      (i07cOuter (stdAnnulus d)) P)
    {b : Bool} {r : ℝ} (hr : r ∈ s10fI b) :
    ∃ s₁ s₂ : ℝ, 0 ≤ s₁ ∧ s₁ ≤ s₂ ∧ s₂ ≤ 1 ∧
      S10BIsArm (annularBuffer (s10fA d b)) (i07cInner (s10fA d b)) (i07cOuter (s10fA d b))
        (HigherDimLFPP.subPath (fun u => r⁻¹ • P u) s₁ s₂) := by
  obtain ⟨hr0, h2, h3⟩ := s10f_I_bounds hr
  have hP' : HigherDimLFPP.IsPcwC1Path (fun u => r⁻¹ • P u) (r⁻¹ • P 0) (r⁻¹ • P 1) :=
    hP.1.comp_contDiff (T := fun x => r⁻¹ • x) (contDiff_const_smul r⁻¹)
  have hP0 : cubicalRadius (P 0) = 2 :=
    s10f_cR_of_mem_frontier (by norm_num) (show P 0 ∈ frontier (box (2 : ℝ) (0 : Space d)) from
      hP.2.2.1)
  have hP1 : cubicalRadius (P 1) = 3 :=
    s10f_cR_of_mem_frontier (by norm_num) (show P 1 ∈ frontier (box (3 : ℝ) (0 : Space d)) from
      hP.2.2.2)
  have hrinv : 0 < r⁻¹ := inv_pos.mpr hr0
  refine s10f_subArm hP' (s10fα_pos b) (s10fαβ b) ?_ ?_
  · show cubicalRadius (r⁻¹ • P 0) ≤ s10fα b
    rw [s10f_cR_smul, abs_of_pos hrinv, hP0, inv_mul_le_iff₀ hr0]
    linarith
  · show s10fβ b ≤ cubicalRadius (r⁻¹ • P 1)
    rw [s10f_cR_smul, abs_of_pos hrinv, hP1, le_inv_mul_iff₀ hr0]
    linarith

theorem s10f_subPath_smul_inv (P : ℝ → Space d) {r : ℝ} (hr : r ≠ 0) (s₁ s₂ : ℝ) :
    HigherDimLFPP.subPath P s₁ s₂ =
      fun u => r • HigherDimLFPP.subPath (fun u => r⁻¹ • P u) s₁ s₂ u := by
  funext u
  simp only [HigherDimLFPP.subPath, smul_smul, mul_inv_cancel₀ hr, one_smul]

end Cases

end PositiveQMetric.S11

#print axioms PositiveQMetric.S11.s10f_subArm
#print axioms PositiveQMetric.S11.s10f_weightedLength_subPath_le
#print axioms PositiveQMetric.S11.s10f_field_dilate
#print axioms PositiveQMetric.S11.s10f_wdi_dilate
#print axioms PositiveQMetric.S11.s10f_std_subArm
