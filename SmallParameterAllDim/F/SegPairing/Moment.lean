import SmallParameterAllDim.F.SegPairing.Law

/-!
# F §2 (PG-SP): Gaussian moments of the length-weighted mollified segment pairings

For a whole-space LGF `h` (any probability space, `d ≥ 2`) and `ε > 0` put
`Z_ε(x, y) = |x - y| (⟨h, segMol ε x y⟩ - ⟨h, φ_*⟩)` with the fixed reference test function
`φ_* = sphMol 1 0 1` (unit mass, density of `refLaw d = sphLaw 1 0 1`). Then every increment
`Z_ε(x, y) - Z_ε'(x', y')` is the pairing of `h` with a mean-zero test function, hence a centred Gaussian
(`hasLaw_zMol_sub`), and on every box `|x|, |y|, |x'|, |y'| ≤ R`, `0 < ε, ε' ≤ 1`:

`E[(Z_ε(x, y) - Z_ε'(x', y'))²] ≤ K_R u`, `u = |x - x'| + |(y - x) - (y' - x')| + |ε - ε'|`
(`exists_integral_sq_zMol_sub_le`).

The reference pairing makes the additive constant of the field irrelevant (it cancels in every increment), so the
normalization `h₁(0) = 0` is not used here. The bound combines the two transport bounds of `Law.lean`:
`E[(⟨h, segMol_q - segMol_q'⟩)²] ≤ C u / min(r, r')` and `E[(⟨h, segMol_q - φ_*⟩)²] ≤ C D / min(r, 1)` with a case
split `u ≤ min(r, r')` (then `Z_q - Z_q' = r ⟨h, segMol_q - segMol_q'⟩ + (r - r') ⟨h, segMol_q' - φ_*⟩`) or
`max(r, r') ≤ 2u` (then both `Z_q`, `Z_q'` are small: `E Z_q² ≤ C D r (1 + r)`).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology Set Metric
open scoped ENNReal NNReal

namespace SmallParameterAllDim.F.SegPair

open HigherDimLQGMetric
open HigherDimLFPP (Rd)

variable {d : ℕ}

/-- The reference test function `φ_* = sphMol 1 0 1`. -/
abbrev refTest (d : ℕ) : TestRd d := sphMol 1 (0 : Rd d) 1

theorem integral_refTest (hd : 1 ≤ d) : ∫ w, refTest d w = 1 := integral_sphMol hd one_pos 0 1

theorem refTest_nonneg (w : Rd d) : 0 ≤ refTest d w := sphMol_nonneg one_pos 0 1 w

theorem posM_refTest (hd : 1 ≤ d) : posM (refTest d) = refLaw d := posM_sphMol hd one_pos 0 1

/-- `Z_ε(x, y) = |x - y| (⟨g, segMol ε x y⟩ - ⟨g, φ_*⟩)`. -/
def zMol (g : DistRd d) (ε : ℝ) (x y : Rd d) : ℝ := dist x y * (g (segMol ε x y) - g (refTest d))

theorem measurable_zMol (ε : ℝ) (x y : Rd d) : Measurable fun g : DistRd d => zMol g ε x y :=
  measurable_const.mul ((measurable_distOn_apply _).sub (measurable_distOn_apply _))

/-! ### Elementary second-moment algebra -/

theorem integral_sq_add_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X Y : Ω → ℝ}
    (hXm : AEMeasurable X P) (hYm : AEMeasurable Y P)
    (hX : Integrable (fun ω => X ω ^ 2) P) (hY : Integrable (fun ω => Y ω ^ 2) P) :
    Integrable (fun ω => (X ω + Y ω) ^ 2) P ∧
      ∫ ω, (X ω + Y ω) ^ 2 ∂P ≤ 2 * ∫ ω, X ω ^ 2 ∂P + 2 * ∫ ω, Y ω ^ 2 ∂P := by
  have hpt : ∀ ω, (X ω + Y ω) ^ 2 ≤ 2 * X ω ^ 2 + 2 * Y ω ^ 2 := fun ω => by
    nlinarith [sq_nonneg (X ω - Y ω)]
  have hB : Integrable (fun ω => 2 * X ω ^ 2 + 2 * Y ω ^ 2) P := (hX.const_mul 2).add (hY.const_mul 2)
  have hI : Integrable (fun ω => (X ω + Y ω) ^ 2) P := by
    refine hB.mono' ((hXm.add hYm).pow_const 2).aestronglyMeasurable (ae_of_all _ fun ω => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact hpt ω
  refine ⟨hI, ?_⟩
  rw [← integral_const_mul, ← integral_const_mul, ← integral_add (hX.const_mul 2) (hY.const_mul 2)]
  exact integral_mono hI hB hpt

theorem integral_const_mul_sq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} (c : ℝ) (X : Ω → ℝ) :
    ∫ ω, (c * X ω) ^ 2 ∂P = c ^ 2 * ∫ ω, X ω ^ 2 ∂P := by
  simp_rw [mul_pow]; exact integral_const_mul _ _

/-! ### Second moments as log covariances -/

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {h : Ω → DistRd d}

theorem sq_ref (hd : 2 ≤ d) (hh : IsWholeSpaceLGF h P) {ε : ℝ} (hε : 0 < ε)
    (x y : Rd d) :
    Integrable (fun ω => (h ω (segMol ε x y) - h ω (refTest d)) ^ 2) P ∧
      ∫ ω, (h ω (segMol ε x y) - h ω (refTest d)) ^ 2 ∂P =
        HigherDimLFPP.logCov (segLaw x y ε) (refLaw d) (segLaw x y ε) (refLaw d) := by
  have : NeZero d := ⟨by omega⟩
  have hm : ∫ w, segMol ε x y w = ∫ w, refTest d w := by
    rw [integral_segMol hε, integral_refTest (by omega)]
  obtain ⟨hi, he⟩ := hh.integral_sq_sub hm (segMol_nonneg hε x y) refTest_nonneg
  rw [posM_segMol hε, posM_refTest (by omega)] at he
  exact ⟨hi, he⟩

theorem sq_mol (hh : IsWholeSpaceLGF h P) {ε ε' : ℝ} (hε : 0 < ε) (hε' : 0 < ε')
    (x y x' y' : Rd d) [NeZero d] :
    Integrable (fun ω => (h ω (segMol ε x y) - h ω (segMol ε' x' y')) ^ 2) P ∧
      ∫ ω, (h ω (segMol ε x y) - h ω (segMol ε' x' y')) ^ 2 ∂P =
        HigherDimLFPP.logCov (segLaw x y ε) (segLaw x' y' ε') (segLaw x y ε) (segLaw x' y' ε') := by
  have hm : ∫ w, segMol ε x y w = ∫ w, segMol ε' x' y' w := by
    rw [integral_segMol hε, integral_segMol hε']
  obtain ⟨hi, he⟩ := hh.integral_sq_sub hm (segMol_nonneg hε x y) (segMol_nonneg hε' x' y')
  rw [posM_segMol hε, posM_segMol hε'] at he
  exact ⟨hi, he⟩

/-- `E[Z_ε(x, y)²] ≤ C D r (1 + r)` with `r = |y - x|`, `D = |x| + |y - x| + |ε| + 2`. -/
theorem sq_zMol_le (hd : 2 ≤ d) (hh : IsWholeSpaceLGF h P) {C : ℝ}
    (hC : ∀ (x y : Rd d) (ε : ℝ), x ≠ y →
      |HigherDimLFPP.logCov (segLaw x y ε) (refLaw d) (segLaw x y ε) (refLaw d)| ≤
        C * (‖x‖ + ‖y - x‖ + |ε| + 2) / min ‖y - x‖ 1) (hC0 : 0 ≤ C)
    {ε : ℝ} (hε : 0 < ε) (x y : Rd d) :
    Integrable (fun ω => zMol (h ω) ε x y ^ 2) P ∧
      ∫ ω, zMol (h ω) ε x y ^ 2 ∂P ≤
        C * (‖x‖ + ‖y - x‖ + |ε| + 2) * (‖y - x‖ * (1 + ‖y - x‖)) := by
  obtain ⟨hi, he⟩ := sq_ref hd hh hε x y
  have hr : dist x y = ‖y - x‖ := by rw [dist_eq_norm, norm_sub_rev]
  have e : (fun ω => zMol (h ω) ε x y ^ 2) =
      fun ω => (dist x y * (h ω (segMol ε x y) - h ω (refTest d))) ^ 2 := rfl
  refine ⟨by rw [e]; simp_rw [mul_pow]; exact hi.const_mul _, ?_⟩
  rw [e, integral_const_mul_sq, he, hr]
  set r := ‖y - x‖ with hrdef
  set D := ‖x‖ + ‖y - x‖ + |ε| + 2 with hD
  have hD0 : 0 ≤ D := by positivity
  rcases eq_or_lt_of_le (norm_nonneg (y - x)) with h0 | hpos
  · rw [← hrdef] at h0; rw [← h0]; simp
  have hxy : x ≠ y := fun hxy => by rw [hxy, sub_self, norm_zero] at hrdef; linarith
  have hb := (le_abs_self _).trans (hC x y ε hxy)
  have hm0 : 0 < min r 1 := lt_min hpos one_pos
  have key : r ^ 2 / min r 1 ≤ r * (1 + r) := by
    rw [div_le_iff₀ hm0]
    rcases le_total r 1 with h1 | h1
    · rw [min_eq_left h1]; nlinarith
    · rw [min_eq_right h1]; nlinarith
  calc r ^ 2 * HigherDimLFPP.logCov (segLaw x y ε) (refLaw d) (segLaw x y ε) (refLaw d)
      ≤ r ^ 2 * (C * D / min r 1) := mul_le_mul_of_nonneg_left hb (sq_nonneg _)
    _ = C * D * (r ^ 2 / min r 1) := by ring
    _ ≤ C * D * (r * (1 + r)) := mul_le_mul_of_nonneg_left key (by positivity)

/-! ### The increment bound on a box -/

theorem le_min_add_of_abs_sub_le {r r' u : ℝ} (h : |r - r'| ≤ u) :
    r ≤ min r r' + u ∧ r' ≤ min r r' + u := by
  have h1 := (abs_le.1 h).1
  have h2 := (abs_le.1 h).2
  rcases le_total r r' with hle | hle
  · rw [min_eq_left hle]; constructor <;> linarith
  · rw [min_eq_right hle]; constructor <;> linarith

/-- The arithmetic of the case `0 < m = min(r, r')`, `u ≤ m`. -/
theorem caseA_arith {r r' u C₁ C₂ D U R L1 L2 : ℝ} (hr0 : 0 ≤ r) (hm0 : 0 < min r r')
    (hum : u ≤ min r r') (hrm : r ≤ min r r' + u) (hrR : r ≤ 2 * R) (hr' : 0 < r') (huU : u ≤ U)
    (hrr : |r - r'| ≤ u) (hB : L1 ≤ C₁ * u / min r r') (hL2D : L2 ≤ C₂ * D / min r' 1)
    (hL20 : 0 ≤ L2) (hC₁0 : 0 ≤ C₁) (hC₂0 : 0 ≤ C₂) (hD0 : 0 ≤ D) (hu0 : 0 ≤ u) (hR : 0 ≤ R)
    (_hU0 : 0 ≤ U) :
    2 * (r ^ 2 * L1) + 2 * ((r - r') ^ 2 * L2) ≤
      (8 * C₁ * R + 2 * C₂ * D * (U + 1) + 8 * C₂ * D * (1 + 4 * R)) * u := by
  have hm1 : 0 < min r' 1 := lt_min hr' one_pos
  have t1 : r ^ 2 * L1 ≤ 4 * C₁ * R * u := by
    have hr2 : r ^ 2 / min r r' ≤ 4 * R := by
      rw [div_le_iff₀ hm0]
      have h2m : r ≤ 2 * min r r' := by linarith
      have := mul_le_mul h2m hrR hr0 (by positivity : (0 : ℝ) ≤ 2 * min r r')
      nlinarith
    calc r ^ 2 * L1 ≤ r ^ 2 * (C₁ * u / min r r') := mul_le_mul_of_nonneg_left hB (sq_nonneg r)
      _ = C₁ * u * (r ^ 2 / min r r') := by ring
      _ ≤ C₁ * u * (4 * R) := mul_le_mul_of_nonneg_left hr2 (by positivity)
      _ = 4 * C₁ * R * u := by ring
  have t2 : (r - r') ^ 2 * L2 ≤ C₂ * D * (U + 1) * u := by
    have hsq : (r - r') ^ 2 ≤ u ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hrr 2
    have hu2 : u ^ 2 / min r' 1 ≤ (U + 1) * u := by
      rw [div_le_iff₀ hm1]
      rcases le_total r' 1 with h1 | h1
      · rw [min_eq_left h1]
        have h3 : u ≤ r' := hum.trans (min_le_right _ _)
        have h4 : u * u ≤ u * r' := mul_le_mul_of_nonneg_left h3 hu0
        have h5 : u * r' ≤ (U + 1) * u * r' := by
          have : u ≤ (U + 1) * u := by nlinarith
          exact mul_le_mul_of_nonneg_right this hr'.le
        nlinarith
      · rw [min_eq_right h1]
        have : u * u ≤ U * u := mul_le_mul_of_nonneg_right huU hu0
        nlinarith
    calc (r - r') ^ 2 * L2 ≤ u ^ 2 * (C₂ * D / min r' 1) :=
          mul_le_mul hsq hL2D hL20 (sq_nonneg _)
      _ = C₂ * D * (u ^ 2 / min r' 1) := by ring
      _ ≤ C₂ * D * ((U + 1) * u) := mul_le_mul_of_nonneg_left hu2 (by positivity)
      _ = C₂ * D * (U + 1) * u := by ring
  have e : (8 * C₁ * R + 2 * C₂ * D * (U + 1) + 8 * C₂ * D * (1 + 4 * R)) * u =
      2 * (4 * C₁ * R * u) + 2 * (C₂ * D * (U + 1) * u) + 8 * C₂ * D * (1 + 4 * R) * u := by ring
  have h3 : 0 ≤ 8 * C₂ * D * (1 + 4 * R) * u := by positivity
  rw [e]
  linarith

/-- The arithmetic of the case `max(r, r') ≤ 2u`. -/
theorem caseB_arith {r r' u C₁ C₂ D U R B1 B2 : ℝ} (h1 : r ≤ 2 * u) (h2 : r' ≤ 2 * u)
    (hr0 : 0 ≤ r) (hr'0 : 0 ≤ r') (hrR : r ≤ 2 * R) (hr'R : r' ≤ 2 * R)
    (hB1 : B1 ≤ C₂ * D * (r * (1 + r))) (hB2 : B2 ≤ C₂ * D * (r' * (1 + r')))
    (hC₁0 : 0 ≤ C₁) (hC₂0 : 0 ≤ C₂) (hD0 : 0 ≤ D) (hu0 : 0 ≤ u) (hR : 0 ≤ R) (hU0 : 0 ≤ U) :
    2 * B1 + 2 * B2 ≤ (8 * C₁ * R + 2 * C₂ * D * (U + 1) + 8 * C₂ * D * (1 + 4 * R)) * u := by
  have hCD : 0 ≤ C₂ * D := mul_nonneg hC₂0 hD0
  have b1 : C₂ * D * (r * (1 + r)) ≤ C₂ * D * (2 * u * (1 + 4 * R)) :=
    mul_le_mul_of_nonneg_left (mul_le_mul h1 (by linarith) (by positivity) (by positivity)) hCD
  have b2 : C₂ * D * (r' * (1 + r')) ≤ C₂ * D * (2 * u * (1 + 4 * R)) :=
    mul_le_mul_of_nonneg_left (mul_le_mul h2 (by linarith) (by positivity) (by positivity)) hCD
  have e : (8 * C₁ * R + 2 * C₂ * D * (U + 1) + 8 * C₂ * D * (1 + 4 * R)) * u =
      8 * C₁ * R * u + 2 * C₂ * D * (U + 1) * u + 4 * (C₂ * D * (2 * u * (1 + 4 * R))) := by ring
  have h3 : 0 ≤ 8 * C₁ * R * u := by positivity
  have h4 : 0 ≤ 2 * C₂ * D * (U + 1) * u := by positivity
  rw [e]
  linarith

/-- **The second-moment bound of the increments** of `Z` on a box (`d ≥ 2`): there is `K = K(d, R)` with
`E[(Z_ε(x, y) - Z_ε'(x', y'))²] ≤ K u` for `|x|, |y|, |x'|, |y'| ≤ R`, `0 < ε, ε' ≤ 1`. -/
theorem exists_integral_sq_zMol_sub_le (hd : 2 ≤ d) (R : ℝ) (hR : 0 ≤ R) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {h : Ω → DistRd d},
      IsWholeSpaceLGF h P → ∀ {ε ε' : ℝ}, 0 < ε → ε ≤ 1 → 0 < ε' → ε' ≤ 1 →
      ∀ x y x' y' : Rd d, ‖x‖ ≤ R → ‖y‖ ≤ R → ‖x'‖ ≤ R → ‖y'‖ ≤ R →
        Integrable (fun ω => (zMol (h ω) ε x y - zMol (h ω) ε' x' y') ^ 2) P ∧
        ∫ ω, (zMol (h ω) ε x y - zMol (h ω) ε' x' y') ^ 2 ∂P ≤ K * segCpl x y ε x' y' ε' := by
  obtain ⟨C₁, hC₁0, hC₁⟩ := exists_abs_logCov_segLaw_le d
  obtain ⟨C₂, hC₂0, hC₂⟩ := exists_abs_logCov_segLaw_ref_le hd
  have hD0 : 0 ≤ 3 * R + 3 := by positivity
  have hU0 : 0 ≤ 6 * R + 1 := by positivity
  refine ⟨8 * C₁ * R + 2 * C₂ * (3 * R + 3) * ((6 * R + 1) + 1) +
    8 * C₂ * (3 * R + 3) * (1 + 4 * R), by positivity, ?_⟩
  intro Ω _ P h hh ε ε' hε hε1 hε' hε'1 x y x' y' hx hy hx' hy'
  have : NeZero d := ⟨by omega⟩
  have hmeas : ∀ φ : TestRd d, Measurable fun ω => h ω φ := fun φ =>
    (measurable_distOn_apply φ).comp hh.measurable
  have hzm : ∀ (e : ℝ) (a b : Rd d), Measurable fun ω => zMol (h ω) e a b := fun e a b =>
    (measurable_zMol e a b).comp hh.measurable
  obtain ⟨hi1, hb1⟩ := sq_zMol_le hd hh hC₂ hC₂0 hε x y
  obtain ⟨hi2, hb2⟩ := sq_zMol_le hd hh hC₂ hC₂0 hε' x' y'
  have hneg : Integrable (fun ω => (-zMol (h ω) ε' x' y') ^ 2) P := by simpa [neg_sq] using hi2
  obtain ⟨hI, hIb⟩ := integral_sq_add_le (Y := fun ω => -zMol (h ω) ε' x' y')
    (hzm ε x y).aemeasurable (hzm ε' x' y').neg.aemeasurable hi1 hneg
  have e2 : ∀ ω, (zMol (h ω) ε x y + -zMol (h ω) ε' x' y') ^ 2 =
      (zMol (h ω) ε x y - zMol (h ω) ε' x' y') ^ 2 := fun ω => by ring
  have e3 : ∀ ω, (-zMol (h ω) ε' x' y') ^ 2 = zMol (h ω) ε' x' y' ^ 2 := fun ω => by ring
  simp only [e2, e3] at hI hIb
  refine ⟨hI, ?_⟩
  have hr0 : 0 ≤ ‖y - x‖ := norm_nonneg _
  have hr'0 : 0 ≤ ‖y' - x'‖ := norm_nonneg _
  have hu0 : 0 ≤ segCpl x y ε x' y' ε' := segCpl_nonneg _ _ _ _ _ _
  have hrR : ‖y - x‖ ≤ 2 * R := (norm_sub_le y x).trans (by linarith)
  have hr'R : ‖y' - x'‖ ≤ 2 * R := (norm_sub_le y' x').trans (by linarith)
  have hε0 : |ε| ≤ 1 := by rw [abs_of_pos hε]; exact hε1
  have hε0' : |ε'| ≤ 1 := by rw [abs_of_pos hε']; exact hε'1
  have huU : segCpl x y ε x' y' ε' ≤ 6 * R + 1 := by
    have e1 : ‖x - x'‖ ≤ 2 * R := (norm_sub_le x x').trans (by linarith)
    have e2 : ‖(y - x) - (y' - x')‖ ≤ 4 * R := (norm_sub_le _ _).trans (by linarith)
    have e3 : |ε - ε'| ≤ 1 := by
      rw [abs_le]; constructor <;> linarith
    simp only [segCpl]; linarith
  have hDx : ‖x‖ + ‖y - x‖ + |ε| + 2 ≤ 3 * R + 3 := by linarith
  have hDx' : ‖x'‖ + ‖y' - x'‖ + |ε'| + 2 ≤ 3 * R + 3 := by linarith
  have hrr := abs_norm_sub_norm_le_segCpl x y ε x' y' ε'
  obtain ⟨hrm, hr'm⟩ := le_min_add_of_abs_sub_le hrr
  by_cases hA : 0 < min ‖y - x‖ ‖y' - x'‖ ∧ segCpl x y ε x' y' ε' ≤ min ‖y - x‖ ‖y' - x'‖
  · obtain ⟨hm0, hum⟩ := hA
    have hr : 0 < ‖y - x‖ := lt_of_lt_of_le hm0 (min_le_left _ _)
    have hr' : 0 < ‖y' - x'‖ := lt_of_lt_of_le hm0 (min_le_right _ _)
    have hxy : x ≠ y := fun e => by rw [e, sub_self, norm_zero] at hr; exact lt_irrefl _ hr
    have hxy' : x' ≠ y' := fun e => by rw [e, sub_self, norm_zero] at hr'; exact lt_irrefl _ hr'
    obtain ⟨hiB, heB⟩ := sq_mol hh (P := P) hε hε' x y x' y'
    obtain ⟨hiA', heA'⟩ := sq_ref hd hh (P := P) hε' x' y'
    have hdist : dist x y = ‖y - x‖ := by rw [dist_eq_norm, norm_sub_rev]
    have hdist' : dist x' y' = ‖y' - x'‖ := by rw [dist_eq_norm, norm_sub_rev]
    have hpt : ∀ ω, zMol (h ω) ε x y - zMol (h ω) ε' x' y' =
        ‖y - x‖ * (h ω (segMol ε x y) - h ω (segMol ε' x' y')) +
          (‖y - x‖ - ‖y' - x'‖) * (h ω (segMol ε' x' y') - h ω (refTest d)) := by
      intro ω; simp only [zMol, hdist, hdist']; ring
    simp_rw [hpt]
    have hiB' : Integrable
        (fun ω => (‖y - x‖ * (h ω (segMol ε x y) - h ω (segMol ε' x' y'))) ^ 2) P := by
      simp_rw [mul_pow]; exact hiB.const_mul _
    have hiA'' : Integrable (fun ω => ((‖y - x‖ - ‖y' - x'‖) *
        (h ω (segMol ε' x' y') - h ω (refTest d))) ^ 2) P := by
      simp_rw [mul_pow]; exact hiA'.const_mul _
    obtain ⟨-, hsplit⟩ := integral_sq_add_le
      (X := fun ω => ‖y - x‖ * (h ω (segMol ε x y) - h ω (segMol ε' x' y')))
      (Y := fun ω => (‖y - x‖ - ‖y' - x'‖) * (h ω (segMol ε' x' y') - h ω (refTest d)))
      (measurable_const.mul ((hmeas _).sub (hmeas _))).aemeasurable
      (measurable_const.mul ((hmeas _).sub (hmeas _))).aemeasurable hiB' hiA''
    rw [integral_const_mul_sq, integral_const_mul_sq, heB, heA'] at hsplit
    refine hsplit.trans (caseA_arith hr0 hm0 hum hrm hrR hr' huU hrr
      ((le_abs_self _).trans (hC₁ x y ε x' y' ε' hxy hxy'))
      (((le_abs_self _).trans (hC₂ x' y' ε' hxy')).trans
        (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hDx' hC₂0)
          (lt_min hr' one_pos).le))
      (by rw [← heA']; exact integral_nonneg fun ω => sq_nonneg _)
      hC₁0 hC₂0 hD0 hu0 hR hU0)
  · have hm : min ‖y - x‖ ‖y' - x'‖ ≤ segCpl x y ε x' y' ε' := by
      by_contra hc
      exact hA ⟨lt_of_le_of_lt hu0 (not_le.1 hc), (not_le.1 hc).le⟩
    refine hIb.trans (caseB_arith (by linarith) (by linarith) hr0 hr'0 hrR hr'R
      (hb1.trans ?_) (hb2.trans ?_) hC₁0 hC₂0 hD0 hu0 hR hU0)
    · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hDx hC₂0) (by positivity)
    · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hDx' hC₂0) (by positivity)

/-! ### Gaussian law and moments of the increments -/

theorem integral_smul_testRd (c : ℝ) (φ : TestRd d) : ∫ w, (c • φ) w = c * ∫ w, φ w := by
  simp_rw [smul_apply, smul_eq_mul]; exact integral_const_mul _ _

/-- The increments of `Z` are pairings with a mean-zero test function, hence centred Gaussians. -/
theorem hasLaw_zMol_sub (hd : 1 ≤ d) (hh : IsWholeSpaceLGF h P) {ε ε' : ℝ} (hε : 0 < ε)
    (hε' : 0 < ε') (x y x' y' : Rd d) :
    P.map (fun ω => zMol (h ω) ε x y - zMol (h ω) ε' x' y') =
      gaussianReal 0 (∫ ω, (zMol (h ω) ε x y - zMol (h ω) ε' x' y') ^ 2 ∂P).toNNReal := by
  set ψ : TestRd d := dist x y • (segMol ε x y - refTest d) - dist x' y' • (segMol ε' x' y' - refTest d)
    with hψ
  have hψ0 : ∫ w, ψ w = 0 := by
    rw [hψ, integral_sub_testRd, integral_smul_testRd, integral_smul_testRd, integral_sub_testRd,
      integral_sub_testRd, integral_segMol hε, integral_segMol hε', integral_refTest hd]
    ring
  have hG := hh.gaussian.hasGaussianLaw_eval (⟨ψ, hψ0⟩ : TestRd0 d)
  have hc := hh.centered (⟨ψ, hψ0⟩ : TestRd0 d)
  have e : (fun ω => h ω (⟨ψ, hψ0⟩ : TestRd0 d).1) =
      fun ω => zMol (h ω) ε x y - zMol (h ω) ε' x' y' := by
    funext ω
    simp only [hψ, map_sub, map_smul, smul_eq_mul, zMol]
  rw [e] at hG hc
  rw [hG.map_eq_gaussianReal, hc, variance_eq_integral hG.aemeasurable, hc]
  simp

/-- `E|Z_q - Z_q'|^{2k} = (E[(Z_q - Z_q')²])^k E|N(0,1)|^{2k}`. -/
theorem lintegral_pow_zMol_sub (hd : 1 ≤ d) (hh : IsWholeSpaceLGF h P) {ε ε' : ℝ} (hε : 0 < ε)
    (hε' : 0 < ε') (x y x' y' : Rd d) (k : ℕ) :
    ∫⁻ ω, ENNReal.ofReal (|zMol (h ω) ε x y - zMol (h ω) ε' x' y'| ^ (2 * k)) ∂P =
      ENNReal.ofReal ((∫ ω, (zMol (h ω) ε x y - zMol (h ω) ε' x' y') ^ 2 ∂P) ^ k *
        QuantumZipper.gaussianAbsMoment (2 * k)) := by
  have hm : Measurable fun ω => zMol (h ω) ε x y - zMol (h ω) ε' x' y' :=
    ((measurable_zMol ε x y).comp hh.measurable).sub ((measurable_zMol ε' x' y').comp hh.measurable)
  rw [QuantumZipper.KolmG.lintegral_pow_two_mul_of_map_eq hm k (hasLaw_zMol_sub hd hh hε hε' x y x' y'),
    Real.coe_toNNReal _ (integral_nonneg fun ω => sq_nonneg _)]

end SmallParameterAllDim.F.SegPair
