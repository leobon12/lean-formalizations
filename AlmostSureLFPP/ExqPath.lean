import AlmostSureLFPP.ExqPlane
import NonposCharge.Defs.ABPath
import NonposCharge.Proofs.S02Lip
import LQGMetric.Papers.DDDF.LenBasic
import LQGMetric.Papers.DFGPS.L2_8GenHeat

/-!
# The exponent in the plane, part 2: crossings of a shell in `ℝ²` and crossings in `ℂ`

For the similarity `aff c s x = c + s · iso⁻¹ x` and fields `g` on `ℝ²`, `φ` on `ℂ` with `|g x - φ (aff c s x)| ≤ m`, the crossing of the shell `C_b \ C_a` for `g` and the crossing between its images for `φ` differ at most by the factors `s^{±1} e^{ξ m}`.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology
open PositiveQMetric NonposCharge
open HigherDimLFPP.DGZ (cbox obox)
open HigherDimLQGMetric.DGZ (lsph)
open LQGMetric.DDDF (crossLenIn)
open scoped ENNReal

namespace AlmostSureLFPP.Exq

/-- The similarity `ℝ² → ℂ`. -/
def aff (c : ℂ) (s : ℝ) (x : Space 2) : ℂ := c + (s : ℂ) * iso.symm x

/-- Its inverse. -/
def affInv (c : ℂ) (s : ℝ) (z : ℂ) : Space 2 := iso ((s : ℂ)⁻¹ * (z - c))

theorem affInv_aff (c : ℂ) {s : ℝ} (hs : 0 < s) (x : Space 2) : affInv c s (aff c s x) = x := by
  have : (s : ℂ) ≠ 0 := by exact_mod_cast hs.ne'
  simp [aff, affInv, this]

theorem aff_affInv (c : ℂ) {s : ℝ} (hs : 0 < s) (z : ℂ) : aff c s (affInv c s z) = z := by
  have : (s : ℂ) ≠ 0 := by exact_mod_cast hs.ne'
  simp [aff, affInv, this]

theorem aff_eq (c : ℂ) (s : ℝ) (x : Space 2) : aff c s x = c + s • iso.symm x := by simp [aff]

theorem continuous_aff (c : ℂ) (s : ℝ) : Continuous (aff c s) := by unfold aff; fun_prop

theorem contDiff_aff (c : ℂ) (s : ℝ) : ContDiff ℝ 1 (aff c s) := by
  rw [show aff c s = fun x => c + s • iso.symm x from funext (aff_eq c s)]
  exact contDiff_const.add (iso.symm.contDiff.const_smul s)

theorem contDiff_affInv (c : ℂ) (s : ℝ) : ContDiff ℝ 1 (affInv c s) := by
  have : affInv c s = fun z => iso (s⁻¹ • (z - c)) := funext fun z => by simp [affInv]
  rw [this]
  exact iso.contDiff.comp ((contDiff_id.sub contDiff_const).const_smul s⁻¹)

/-- Derivative of the image path; no differentiability is needed. -/
theorem norm_deriv_aff (c : ℂ) (s : ℝ) (P : ℝ → Space 2) (t : ℝ) : ‖deriv (fun u => aff c s (P u)) t‖ = |s| * ‖deriv P t‖ := by
  have h1 : (fun u => aff c s (P u)) = fun u => c + s • (iso.symm (P u)) := funext fun u => aff_eq c s _
  have h2 : deriv (fun u => iso.symm (P u)) t = iso.symm (deriv P t) := by
    by_cases h : DifferentiableAt ℝ P t
    · exact (iso.symm.toContinuousLinearEquiv.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t h.hasDerivAt).deriv
    · rw [deriv_zero_of_not_differentiableAt h, map_zero]
      refine deriv_zero_of_not_differentiableAt fun h' => h ?_
      have := iso.toContinuousLinearEquiv.toContinuousLinearMap.differentiableAt.comp t h'
      refine this.congr_of_eventuallyEq (Eventually.of_forall fun u => ?_)
      simp
  rw [h1, deriv_const_add, deriv_fun_const_smul_field, h2, norm_smul, iso.symm.norm_map, Real.norm_eq_abs]

/-- The weighted length of the image path. -/
theorem lfppLen_aff (ξ : ℝ) (φ : ℂ → ℝ) (c : ℂ) {s : ℝ} (hs : 0 < s) (P : ℝ → Space 2) :
    LQGMetric.lfppLen ξ φ (fun u => aff c s (P u)) = ENNReal.ofReal s * weightedLength ξ (fun x => φ (aff c s x)) P := by
  change _ = _ * ∫⁻ t in Icc (0 : ℝ) 1, _
  unfold LQGMetric.lfppLen
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine setLIntegral_congr_fun measurableSet_Icc fun t _ => ?_
  simp only
  rw [norm_deriv_aff, abs_of_pos hs, ← ENNReal.ofReal_mul hs.le]
  congr 1; ring

theorem isPiecewiseC1Path_aff (c : ℂ) (s : ℝ) {P : ℝ → Space 2} {x y : Space 2} (hP : HigherDimLQGMetric.IsPiecewiseC1Path P x y) :
    LQGMetric.IsPiecewiseC1Path (fun u => aff c s (P u)) (aff c s x) (aff c s y) := by
  obtain ⟨k, t, ht, h0, h1, h⟩ := hP.piecewise_contDiff
  exact ⟨by simp only [hP.source], by simp only [hP.target], (continuous_aff c s).comp_continuousOn hP.continuousOn, k, t, ht, h0, h1, fun i => (contDiff_aff c s).comp_contDiffOn (h i)⟩

theorem isPiecewiseC1Path_affInv (c : ℂ) (s : ℝ) {P : ℝ → ℂ} {x y : ℂ} (hP : LQGMetric.IsPiecewiseC1Path P x y) :
    HigherDimLQGMetric.IsPiecewiseC1Path (fun u => affInv c s (P u)) (affInv c s x) (affInv c s y) := by
  obtain ⟨k, t, ht, h0, h1, h⟩ := hP.piecewise
  exact ⟨by simp only [hP.source], by simp only [hP.target], (contDiff_affInv c s).continuous.comp_continuousOn hP.continuousOn, k, t, ht, h0, h1, fun i => (contDiff_affInv c s).comp_contDiffOn (h i)⟩

variable {ξ : ℝ} {g : Space 2 → ℝ} {φ : ℂ → ℝ} {c : ℂ} {s a b m : ℝ} {U : Set ℂ}

/-- **Lower bound**: the crossing for `φ` is at most `s e^{ξm}` times the shell crossing for `g`. -/
theorem crossLenIn_le_crossT (hξ : 0 ≤ ξ) (hg : Continuous g) (hs : 0 < s) (hab : a < b)
    (hU : aff c s '' cbox 0 b ⊆ U) (hm : ∀ x ∈ cbox (0 : Space 2) b, |φ (aff c s x) - g x| ≤ m) :
    crossLenIn ξ φ U (aff c s '' cbox 0 a) (aff c s '' lsph 0 b) ≤ ENNReal.ofReal (s * Real.exp (ξ * m)) * crossT (fun p => weightedDistanceIn ξ g univ p.1 p.2) a b := by
  have hc := crossT_plDist_eq_shell ξ hg hab
  simp only [plDist_eq ξ hg] at hc
  have h0 : ENNReal.ofReal (s * Real.exp (ξ * m)) ≠ 0 := (ENNReal.ofReal_pos.2 (by positivity)).ne'
  rw [hc, weightedSetDistanceIn, ENNReal.mul_iInf_of_ne h0 ENNReal.ofReal_ne_top]
  refine le_iInf fun ⟨x, y⟩ => ?_
  change _ ≤ _ * ⨅ _, _
  rw [ENNReal.mul_iInf_of_ne h0 ENNReal.ofReal_ne_top]
  refine le_iInf fun ⟨P, hP, hPS⟩ => ?_
  have hPb : ∀ t ∈ Icc (0 : ℝ) 1, P t ∈ cbox (0 : Space 2) b := fun t ht => (hPS ht).1
  have hx : (x : Space 2) ∈ cbox (0 : Space 2) a := x.2.1
  have h1 : crossLenIn ξ φ U (aff c s '' cbox 0 a) (aff c s '' lsph 0 b) ≤ LQGMetric.lfppLen ξ φ (fun u => aff c s (P u)) :=
    iInf₂_le_of_le (aff c s x) ⟨x, hx, rfl⟩ (iInf₂_le_of_le (aff c s y) ⟨y, y.2, rfl⟩
      (iInf_le_of_le ⟨_, isPiecewiseC1Path_aff c s hP, fun t ht => hU ⟨_, hPb t ht, rfl⟩⟩ le_rfl))
  refine h1.trans ?_
  rw [lfppLen_aff ξ φ c hs, ENNReal.ofReal_mul hs.le, mul_assoc]
  exact mul_le_mul_right (Proofs.weightedLength_le_of_abs_le hξ hm hPb) _

/-- **Upper bound**: the shell crossing for `g` is at most `s⁻¹ e^{ξm}` times the crossing for `φ`. -/
theorem crossT_le_crossLenIn (hξ : 0 ≤ ξ) (hs : 0 < s) (hm : ∀ x, aff c s x ∈ U → |g x - φ (aff c s x)| ≤ m) :
    crossT (fun p => weightedDistanceIn ξ g univ p.1 p.2) a b ≤ ENNReal.ofReal (s⁻¹ * Real.exp (ξ * m)) * crossLenIn ξ φ U (aff c s '' cbox 0 a) (aff c s '' lsph 0 b) := by
  have h0 : ENNReal.ofReal (s⁻¹ * Real.exp (ξ * m)) ≠ 0 := (ENNReal.ofReal_pos.2 (by positivity)).ne'
  unfold crossLenIn
  simp only [ENNReal.mul_iInf_of_ne h0 ENNReal.ofReal_ne_top]
  refine le_iInf₂ fun z hz => le_iInf₂ fun w hw => le_iInf fun ⟨P, hP, hPU⟩ => ?_
  obtain ⟨x, hx, rfl⟩ := hz
  obtain ⟨y, hy, rfl⟩ := hw
  have hQ := isPiecewiseC1Path_affInv c s hP
  rw [affInv_aff c hs, affInv_aff c hs] at hQ
  have e : (fun u => aff c s (affInv c s (P u))) = P := funext fun u => aff_affInv c hs _
  have h1 : crossT (fun p => weightedDistanceIn ξ g univ p.1 p.2) a b ≤ weightedLength ξ g (fun u => affInv c s (P u)) :=
    iInf₂_le_of_le x hx (iInf₂_le_of_le y hy (iInf_le_of_le ⟨_, hQ, mapsTo_univ _ _⟩ le_rfl))
  have h2 := lfppLen_aff ξ φ c hs (fun u => affInv c s (P u))
  rw [e] at h2
  have h3 : weightedLength ξ g (fun u => affInv c s (P u)) ≤ ENNReal.ofReal (Real.exp (ξ * m)) * weightedLength ξ (fun x => φ (aff c s x)) (fun u => affInv c s (P u)) :=
    Proofs.weightedLength_le_of_abs_le (U := {x | aff c s x ∈ U}) hξ (fun x hx => hm x hx) fun t ht => by
      change aff c s _ ∈ U; rw [aff_affInv c hs]; exact hPU t ht
  refine (h1.trans h3).trans (le_of_eq ?_)
  rw [h2, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
  congr 2; field_simp

end AlmostSureLFPP.Exq
