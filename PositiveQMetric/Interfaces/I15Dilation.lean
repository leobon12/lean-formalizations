import PositiveQMetric.Interfaces.I15Inputs
import PositiveQMetric.S14.B_Scaling
import PositiveQMetric.S19.FixedRadius
import LQGMetric.Metric.InternalOps
import LQGMetric.Metric.WeylConcat

/-!
# I15: capped witnesses under dilation (radius comparison for Lemma 13.44)

Lemma 13.44's proof, paper p. 95, text lines 4999–5001: "If capped witnesses had
probability below a sufficiently small fixed `p_*`, exact covariance would make this
true at every microscopic radius."

* `i15_cappedWitness_dilate` (deterministic): if `A(r x, r y) = λ A'(x, y)` and
  `B(r x, r y) = λ B'(x, y)`, a capped witness for `(A, B)` at radius `r` with unit
  `λ s` gives one for `(A', B')` at radius `1` with unit `s` (space rescaled by `r⁻¹`,
  time by `λ⁻¹`).
* `i15_capped_prob_le_one`: for two strong rules, under the pinned law, the
  capped-witness probability at any radius `ρ` with the literal unit `s_ρ(0)` is at
  most the one at radius `1`. Exact covariance and the constant Weyl rule give
  `D_h(ρ·, ρ·) = s_ρ(0) D_{T_ρ h}` (`S14.ae_metric_rescaling_of_exact_covariance`);
  `T_ρ h = h(ρ·) − h_ρ(0)` has the pinned law (`s19_map_normalizedDilation`); and
  the pinned field has `s_1(0) = 1` almost surely. The witness event need not be
  measurable: only `μ(T⁻¹ S) ≤ (μ.map T)(S)` (`Measure.le_map_apply`) is used.
-/

set_option autoImplicit false
noncomputable section
open Set MeasureTheory LQGMetric.MetricGeometry
open scoped ENNReal Pointwise

namespace PositiveQMetric.Interfaces

open Assembly

section Deterministic

variable {d : ℕ}

theorem i15_cubicalRadius_smul (c : ℝ) (x : Space d) :
    cubicalRadius (c • x) = |c| * cubicalRadius x := by
  unfold cubicalRadius
  have h : (fun i : Fin d => (c • x) i) = c • (fun i : Fin d => x i) := by
    funext i
    simp [PiLp.smul_apply]
  rw [h, norm_smul, Real.norm_eq_abs]

theorem i15_cubicalRadius_inv_smul {r : ℝ} (hr : 0 < r) (x : Space d) :
    cubicalRadius (r⁻¹ • x) = r⁻¹ * cubicalRadius x := by
  rw [i15_cubicalRadius_smul, abs_inv, abs_of_pos hr]

theorem i15_smul_cappedConstraint {r : ℝ} (hr : 0 < r) :
    r • cappedConstraint (0 : Space d) 1 = cappedConstraint (0 : Space d) r := by
  ext x
  rw [mem_smul_set_iff_inv_smul_mem₀ hr.ne']
  simp only [cappedConstraint, mem_ofPred_eq, sub_zero, i15_cubicalRadius_inv_smul hr]
  rw [le_inv_mul_iff₀ hr, inv_mul_le_iff₀ hr]
  constructor
  · rintro ⟨h1, h2⟩
    constructor <;> linarith
  · rintro ⟨h1, h2⟩
    constructor <;> linarith

theorem i15_inv_smul_mem_capped {r : ℝ} (hr : 0 < r) {x : Space d}
    (hx : x ∈ cappedConstraint (0 : Space d) r) :
    r⁻¹ • x ∈ cappedConstraint (0 : Space d) 1 := by
  rw [← i15_smul_cappedConstraint hr, mem_smul_set_iff_inv_smul_mem₀ hr.ne'] at hx
  exact hx

/-- The reverse dilation multiplies distances by `λ⁻¹`. -/
theorem i15_edist_inv_dilate (A A' : ExtMetric (Space d)) {r l : ℝ} (hr : 0 < r) (hl : 0 < l)
    (hA : ∀ x y, A (r • x, r • y) = ENNReal.ofReal l * A' (x, y)) (x y : A.Space) :
    edist (A'.pt (r⁻¹ • A.val x)) (A'.pt (r⁻¹ • A.val y)) =
      ENNReal.ofReal l⁻¹ * edist x y := by
  change A' (r⁻¹ • A.val x, r⁻¹ • A.val y) = ENNReal.ofReal l⁻¹ * A (A.val x, A.val y)
  have h := hA (r⁻¹ • A.val x) (r⁻¹ • A.val y)
  rw [smul_inv_smul₀ hr.ne', smul_inv_smul₀ hr.ne'] at h
  rw [h, ← mul_assoc, ← ENNReal.ofReal_mul (inv_nonneg.2 hl.le), inv_mul_cancel₀ hl.ne',
    ENNReal.ofReal_one, one_mul]

/-- Length of a dilated, time-rescaled curve. -/
theorem i15_len_dilate (A A' : ExtMetric (Space d)) {r l : ℝ} (hr : 0 < r) (hl : 0 < l)
    (hA : ∀ x y, A (r • x, r • y) = ENNReal.ofReal l * A' (x, y))
    (f : ℝ → Space d) {s t : ℝ} (hst : s ≤ t) :
    A'.len (fun τ => r⁻¹ • f (l * τ)) s t = ENNReal.ofReal l⁻¹ * A.len f (l * s) (l * t) := by
  unfold ExtMetric.len
  have h1 : (A'.pt ∘ fun τ => r⁻¹ • f (l * τ)) =
      (fun x : A.Space => A'.pt (r⁻¹ • A.val x)) ∘ ((A.pt ∘ f) ∘ fun τ => l * τ) := rfl
  rw [h1, curveLength_comp_of_edist_eq (i15_edist_inv_dilate A A' hr hl hA),
    curveLength_comp_of_continuousOn_monotoneOn (A.pt ∘ f) (φ := fun τ => l * τ) hst
      (show Continuous fun τ : ℝ => l * τ from continuous_const.mul continuous_id).continuousOn
      (fun x _ y _ hxy => mul_le_mul_of_nonneg_left hxy hl.le)]

/-- Metric continuity of a dilated, time-rescaled curve. -/
theorem i15_continuousOn_dilate (A A' : ExtMetric (Space d)) {r l : ℝ} (hr : 0 < r)
    (hl : 0 < l) (hA : ∀ x y, A (r • x, r • y) = ENNReal.ofReal l * A' (x, y))
    (f : ℝ → Space d) {s t : ℝ} (hf : ContinuousOn (A.pt ∘ f) (Icc (l * s) (l * t))) :
    ContinuousOn (A'.pt ∘ fun τ => r⁻¹ • f (l * τ)) (Icc s t) := by
  have hlip : LipschitzWith (Real.toNNReal l⁻¹)
      (fun x : A.Space => A'.pt (r⁻¹ • A.val x)) := fun x y =>
    (i15_edist_inv_dilate A A' hr hl hA x y).le
  have hmaps : MapsTo (fun τ : ℝ => l * τ) (Icc s t) (Icc (l * s) (l * t)) :=
    fun τ hτ => ⟨mul_le_mul_of_nonneg_left hτ.1 hl.le, mul_le_mul_of_nonneg_left hτ.2 hl.le⟩
  exact hlip.continuous.comp_continuousOn
    (hf.comp (show Continuous fun τ : ℝ => l * τ from continuous_const.mul continuous_id).continuousOn hmaps)

/-- Internal distance in the capped constraint under the dilation. -/
theorem i15_internal_capped_dilate (A A' : ExtMetric (Space d)) {r l : ℝ} (hr : 0 < r)
    (hl : 0 < l) (hA : ∀ x y, A (r • x, r • y) = ENNReal.ofReal l * A' (x, y))
    (x y : cappedConstraint (0 : Space d) r) :
    A.internal (cappedConstraint (0 : Space d) r) (x, y) =
      ENNReal.ofReal l * A'.internal (cappedConstraint (0 : Space d) 1)
        (⟨r⁻¹ • (x : Space d), i15_inv_smul_mem_capped hr x.2⟩,
          ⟨r⁻¹ • (y : Space d), i15_inv_smul_mem_capped hr y.2⟩) := by
  unfold ExtMetric.internal
  have h := s19_internal_dilate A A' hr hl hA (cappedConstraint (0 : Space d) 1)
    (r⁻¹ • (x : Space d)) (r⁻¹ • (y : Space d))
  rw [i15_smul_cappedConstraint hr, smul_inv_smul₀ hr.ne', smul_inv_smul₀ hr.ne'] at h
  exact h

/-- **Dilation of a capped witness.** -/
theorem i15_cappedWitness_dilate (A B A' B' : ExtMetric (Space d)) {r l : ℝ} (hr : 0 < r)
    (hl : 0 < l) (hA : ∀ x y, A (r • x, r • y) = ENNReal.ofReal l * A' (x, y))
    (hB : ∀ x y, B (r • x, r • y) = ENNReal.ofReal l * B' (x, y)) {c s AH : ℝ}
    (hW : CappedWitness A B 0 r c (l * s) AH) : CappedWitness A' B' 0 1 c s AH := by
  obtain ⟨a, b, P, u, v, hab, ⟨hcurve, hgeo⟩, hunit, hcont, hlen, ha, hb, hau, huv, hvb,
    hu, hv, hmid, hwit⟩ := hW
  set f : ℝ → Space d := fun t => (P t : Space d) with hf
  have hL : ∀ τ : ℝ, l * (τ / l) = τ := fun τ => by field_simp
  have hmem : ∀ τ : ℝ, r⁻¹ • f (l * τ) ∈ cappedConstraint (0 : Space d) 1 :=
    fun τ => i15_inv_smul_mem_capped hr (P (l * τ)).2
  let P' : ℝ → cappedConstraint (0 : Space d) 1 := fun τ => ⟨r⁻¹ • f (l * τ), hmem τ⟩
  have hP'val : (fun τ => (P' τ : Space d)) = fun τ => r⁻¹ • f (l * τ) := rfl
  have hdiv : ∀ {x y : ℝ}, x ≤ y → x / l ≤ y / l := fun h =>
    div_le_div_of_nonneg_right h hl.le
  have hrad : ∀ τ : ℝ, cubicalRadius ((P' τ : Space d) - 0) =
      r⁻¹ * cubicalRadius ((P (l * τ) : Space d) - 0) := fun τ => by
    simp only [sub_zero]
    exact i15_cubicalRadius_inv_smul hr _
  have hinv : ENNReal.ofReal l⁻¹ * ENNReal.ofReal l = 1 := by
    rw [← ENNReal.ofReal_mul (inv_nonneg.2 hl.le), inv_mul_cancel₀ hl.ne', ENNReal.ofReal_one]
  -- internal distances of the endpoints of `P'`
  have hint : ∀ τ₁ τ₂ : ℝ, A.internal (cappedConstraint (0 : Space d) r) (P (l * τ₁), P (l * τ₂)) =
      ENNReal.ofReal l * A'.internal (cappedConstraint (0 : Space d) 1) (P' τ₁, P' τ₂) :=
    fun τ₁ τ₂ => i15_internal_capped_dilate A A' hr hl hA _ _
  have hintB : ∀ τ₁ τ₂ : ℝ,
      B.internal (cappedConstraint (0 : Space d) r) (P (l * τ₁), P (l * τ₂)) =
      ENNReal.ofReal l * B'.internal (cappedConstraint (0 : Space d) 1) (P' τ₁, P' τ₂) :=
    fun τ₁ τ₂ => i15_internal_capped_dilate B B' hr hl hB _ _
  refine ⟨a / l, b / l, P', u / l, v / l, hdiv hab, ⟨⟨hdiv hab, ?_⟩, ?_⟩, ?_, ?_, ?_, ?_, ?_,
    hdiv hau, div_lt_div_of_pos_right huv hl, hdiv hvb, ?_, ?_, ?_, ?_⟩
  · -- metric continuity
    rw [hP'val]
    apply i15_continuousOn_dilate A A' hr hl hA f
    rw [hL, hL]
    exact hcurve.2
  · -- geodesic: length equals constrained distance
    rw [hP'val, i15_len_dilate A A' hr hl hA f (hdiv hab), hL, hL]
    rw [hgeo]
    have h := hint (a / l) (b / l)
    rw [hL, hL] at h
    rw [h, ← mul_assoc, hinv, one_mul]
  · -- unit speed
    rw [hasUnitSpeedOn_Icc_iff'] at hunit ⊢
    intro x y hx hxy hy
    have hx' : a ≤ l * x := by
      have := mul_le_mul_of_nonneg_left hx hl.le
      rwa [hL] at this
    have hy' : l * y ≤ b := by
      have := mul_le_mul_of_nonneg_left hy hl.le
      rwa [hL] at this
    have hlxy : l * x ≤ l * y := mul_le_mul_of_nonneg_left hxy hl.le
    have h := i15_len_dilate A A' hr hl hA f hxy
    unfold ExtMetric.len at h
    rw [hP'val, h, hunit (l * x) (l * y) hx' hlxy hy', ← ENNReal.ofReal_mul (inv_nonneg.2 hl.le)]
    congr 1
    field_simp
  · -- Euclidean continuity
    rw [hP'val]
    have hmaps : MapsTo (fun τ : ℝ => l * τ) (Icc (a / l) (b / l)) (Icc a b) := fun τ hτ => by
      constructor
      · have := mul_le_mul_of_nonneg_left hτ.1 hl.le
        rwa [hL] at this
      · have := mul_le_mul_of_nonneg_left hτ.2 hl.le
        rwa [hL] at this
    exact (continuous_const_smul r⁻¹).comp_continuousOn
      (hcont.comp (show Continuous fun τ : ℝ => l * τ from continuous_const.mul continuous_id).continuousOn hmaps)
  · -- duration
    rw [← sub_div, div_le_iff₀ hl]
    linarith [hlen]
  · rw [hrad, hL, ha]
    field_simp
  · rw [hrad, hL, hb]
    field_simp
  · rw [hrad, hL, hu]
    field_simp
  · rw [hrad, hL, hv]
    field_simp
  · intro τ hτ
    have hτ' : l * τ ∈ Icc u v := by
      constructor
      · have := mul_le_mul_of_nonneg_left hτ.1 hl.le
        rwa [hL] at this
      · have := mul_le_mul_of_nonneg_left hτ.2 hl.le
        rwa [hL] at this
    obtain ⟨h1, h2⟩ := hmid _ hτ'
    rw [hrad]
    constructor
    · rw [le_inv_mul_iff₀ hr]
      linarith
    · rw [inv_mul_le_iff₀ hr]
      linarith
  · -- the witness inequality, divided by `λ`
    rw [hP'val, i15_len_dilate A A' hr hl hA f (hdiv huv.le), hL, hL]
    have h := hintB (u / l) (v / l)
    rw [hL, hL] at h
    change ENNReal.ofReal c * A.len f u v < _ at hwit
    rw [h] at hwit
    have hl0 : ENNReal.ofReal l⁻¹ ≠ 0 := (ENNReal.ofReal_pos.2 (inv_pos.2 hl)).ne'
    have hlt := ENNReal.mul_lt_mul_left hl0 ENNReal.ofReal_ne_top hwit
    calc ENNReal.ofReal c * (ENNReal.ofReal l⁻¹ * A.len f u v)
        = (ENNReal.ofReal c * A.len f u v) * ENNReal.ofReal l⁻¹ := by ring
      _ < (ENNReal.ofReal l *
          B'.internal (cappedConstraint (0 : Space d) 1) (P' (u / l), P' (v / l))) *
            ENNReal.ofReal l⁻¹ := hlt
      _ = B'.internal (cappedConstraint (0 : Space d) 1) (P' (u / l), P' (v / l)) := by
        rw [mul_comm, ← mul_assoc, hinv, one_mul]

end Deterministic

/-- **Radius comparison.** For two strong rules, the capped-witness probability at
any radius `ρ` with the literal unit `s_ρ(0)` is at most the one at radius `1`. -/
theorem i15_capped_prob_le_one (p : Parameters) (Ecan Dcomp : Rule p) (hE : Strong p Ecan)
    (hD : Strong p Dcomp) {ρ : ℝ} (hρ : 0 < ρ) (c AH : ℝ) :
    i15Law p {g | CappedWitness (i15Metric Dcomp g) (i15Metric Ecan g) 0 ρ c
      (i15Unit p ρ g) AH} ≤
    i15Law p {g | CappedWitness (i15Metric Dcomp g) (i15Metric Ecan g) 0 1 c
      (i15Unit p 1 g) AH} := by
  have hd2 : 2 ≤ p.d := le_trans (by norm_num) p.dimension
  obtain ⟨hprob, hnorm, -⟩ := HigherDimLQGMetric.normLGFLaw_spec_holds p.d hd2
  have := hprob
  set T : Distribution p.d → Distribution p.d := s19NormalizedDilation p ρ with hT
  set S : Set (Distribution p.d) :=
    {h | CappedWitness (i15Metric Dcomp h) (i15Metric Ecan h) 0 1 c 1 AH} with hS
  have hDsc := S14.ae_metric_rescaling_of_exact_covariance p Dcomp hD.2.1 hD.2.2 (i15Law p) id
    hnorm ⟨ρ, hρ⟩
  have hEsc := S14.ae_metric_rescaling_of_exact_covariance p Ecan hE.2.1 hE.2.2 (i15Law p) id
    hnorm ⟨ρ, hρ⟩
  have hsub : ∀ᵐ g ∂i15Law p, g ∈ {g | CappedWitness (i15Metric Dcomp g) (i15Metric Ecan g)
      0 ρ c (i15Unit p ρ g) AH} → g ∈ T ⁻¹' S := by
    filter_upwards [hDsc, hEsc] with g hg1 hg2 hW
    have hunit : 0 < i15Unit p ρ g :=
      mul_pos (Real.rpow_pos_of_pos hρ _) (Real.exp_pos _)
    have hW' : CappedWitness (i15Metric Dcomp g) (i15Metric Ecan g) 0 ρ c
        (i15Unit p ρ g * 1) AH := by
      rw [mul_one]
      exact hW
    exact i15_cappedWitness_dilate (i15Metric Dcomp g) (i15Metric Ecan g)
      (i15Metric Dcomp (T g)) (i15Metric Ecan (T g)) hρ hunit (fun x y => hg1 x y)
      (fun x y => hg2 x y) hW'
  have hT_meas : Measurable T := s19_measurable_normalizedDilation p ρ
  have hmap : (i15Law p).map T = i15Law p := s19_map_normalizedDilation p hρ
  have hpin : ∀ᵐ h ∂i15Law p, i15Unit p 1 h = 1 := by
    filter_upwards [hnorm.2] with h hh
    simp only [i15Unit, Real.one_rpow, one_mul]
    rw [show HigherDimLQGMetric.sphereAvg h 1 0 = 0 from hh, mul_zero, Real.exp_zero]
  calc i15Law p {g | CappedWitness (i15Metric Dcomp g) (i15Metric Ecan g) 0 ρ c
        (i15Unit p ρ g) AH}
      ≤ i15Law p (T ⁻¹' S) := measure_mono_ae hsub
    _ ≤ (i15Law p).map T S := Measure.le_map_apply hT_meas.aemeasurable S
    _ = i15Law p S := by rw [hmap]
    _ = i15Law p {g | CappedWitness (i15Metric Dcomp g) (i15Metric Ecan g) 0 1 c
          (i15Unit p 1 g) AH} := by
        refine measure_congr (hpin.mono fun h hh => ?_)
        change CappedWitness (i15Metric Dcomp h) (i15Metric Ecan h) 0 1 c 1 AH =
          CappedWitness (i15Metric Dcomp h) (i15Metric Ecan h) 0 1 c (i15Unit p 1 h) AH
        rw [hh]

end PositiveQMetric.Interfaces

#print axioms PositiveQMetric.Interfaces.i15_cappedWitness_dilate
#print axioms PositiveQMetric.Interfaces.i15_capped_prob_le_one
