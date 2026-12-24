import ThickPoints.SkelRT6
import ThickPoints.LaExp

/-!
# Step L1: almost sure shell exponents of the smoothed field, `d ≥ 2`

* `main_L1 : RT6.StL1`, the step.
* `ae_tendsto_acrossDist_smoothed`: the same as `ε ↓ 0` through all positive reals and for every shell `r < R`.
* `ae_tendsto_lfppSetDist_smoothed`: the same for the distance in `ℝ^d` of two disjoint compact sets with nonempty interiors.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Filter Topology Set
open PositiveQMetric NonposCharge AlmostSureLFPP
open HigherDimLFPP HigherDimLQGMetric.DGZ
open HigherDimLFPP.DGZ (cbox obox isOpen_obox isClosed_cbox obox_subset_cbox)
open HigherDimLQGMetric (IsNormalizedLGF)
open scoped ENNReal

namespace ThickPoints.La

variable {d : ℕ}

theorem lfppDist_eq_ofReal (ψ : ℝ) {φ : Space d → ℝ} (hφ : Continuous φ) (x y : Space d) : lfppDist ψ φ (x, y) = ENNReal.ofReal (lfppDistOn ψ φ univ x y) :=
  weightedDistanceIn_eq_ofReal ψ hφ (pcwJoined_univ x y)

theorem setDist_lfppDist_le (ψ : ℝ) {φ : Space d → ℝ} (hφ : Continuous φ) {A B : Set (Space d)} (hA : A.Nonempty) (hB : B.Nonempty) : setDist (lfppDist ψ φ) A B ≤ ENNReal.ofReal (lfppSetDist ψ φ univ A B) := by
  rw [← weightedSetDistanceIn_eq_ofReal ψ hφ hA hB fun x _ y _ => pcwJoined_univ x y]
  exact le_iInf fun p => iInf₂_le_of_le p.1.1 p.1.2 (iInf₂_le p.2.1 p.2.2)

section
variable (hd : 2 ≤ d) {ψ : ℝ} (hψ : 0 < ψ) (ϱ : Mollifier d) {a : ℝ} (ha : 0 < a) (ha' : a < 1 / (100 * √d)) {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (h : Ω → Distribution d) (hh : IsNormalizedLGF h P)
include hd hψ ha ha' hh

/-- **Every cube annulus, through all positive reals `ε ↓ 0`.** -/
theorem ae_tendsto_acrossDist_smoothed (z : Space d) {r R : ℝ} (hr : 0 < r) (hrR : r < R) :
    ∀ᵐ ω ∂P, Tendsto (fun ε : Scale => Real.log (acrossDist ψ (mollify ϱ ε (h ω)) z R r) / Real.log (1 / ε.1)) Assembly.smallScales (𝓝 (ψ * lfppCharge ψ ϱ a - 1)) := by
  have hd0 : 0 < d := by omega
  have hc : ∀ ε g, Continuous (mollify ϱ ε g) := fun ε g => (mollifiedField ϱ ε g).continuous
  have hV : ((cbox z R)ᶜ : Set (Space d)).Nonempty := by
    refine ⟨z + EuclideanSpace.single ⟨0, hd0⟩ (R + 1), fun hx => ?_⟩
    have h1 := hx ⟨0, hd0⟩
    simp only [PiLp.add_apply, add_sub_cancel_left, PiLp.single_apply, ite_true] at h1
    linarith [le_abs_self (R + 1)]
  have hAB : Disjoint (lsph z r) (lsph z R) := disjoint_left.2 fun x hx hy => hy.2 fun i => (hx.1 i).trans_lt hrR
  have hUV : Disjoint (obox z r) (cbox z R)ᶜ := disjoint_left.2 fun x hx hy => hy fun i => (hx i).le.trans hrR.le
  filter_upwards [ae_tendsto_log hd hψ ϱ ha ha' P h hh ((NonposCharge.isCompact_cbox z r).diff (isOpen_obox z r)) ((NonposCharge.isCompact_cbox z R).diff (isOpen_obox z R)) hAB (isOpen_obox z r) (isClosed_cbox z R).isOpen_compl
    ⟨z, fun i => by simpa using hr⟩ hV hUV] with ω hω
  refine hω _ (fun ε => acrossDist_pos hd0 (hc ε _) hr.le hrR) (fun ε => setDist_lfppDist_le ψ (hc ε _) (lsph_nonempty hd0 z hr.le) (lsph_nonempty hd0 z (hr.trans hrR).le)) fun ε x hx y hy => ?_
  rw [lfppDist_eq_ofReal ψ (hc ε _)]
  exact ENNReal.ofReal_le_ofReal (acrossDist_le_lfppDistOn (hc ε _) hrR (obox_subset_cbox z r hx) (fun h' => hy (obox_subset_cbox z R h')) (pcwJoined_univ x y))

/-- **Two disjoint compact sets with nonempty interiors, through all positive reals `ε ↓ 0`.** The distance is the one in `ℝ^d`. -/
theorem ae_tendsto_lfppSetDist_smoothed {A B : Set (Space d)} (hA : IsCompact A) (hB : IsCompact B) (hAB : Disjoint A B) (hAi : (interior A).Nonempty) (hBi : (interior B).Nonempty) :
    ∀ᵐ ω ∂P, Tendsto (fun ε : Scale => Real.log (lfppSetDist ψ (mollify ϱ ε (h ω)) univ A B) / Real.log (1 / ε.1)) Assembly.smallScales (𝓝 (ψ * lfppCharge ψ ϱ a - 1)) := by
  have hc : ∀ ε g, Continuous (mollify ϱ ε g) := fun ε g => (mollifiedField ϱ ε g).continuous
  have hAn := hAi.mono interior_subset
  have hBn := hBi.mono interior_subset
  filter_upwards [ae_tendsto_log hd hψ ϱ ha ha' P h hh hA hB hAB isOpen_interior isOpen_interior hAi hBi (hAB.mono interior_subset interior_subset)] with ω hω
  refine hω _ (fun ε => lfppSetDist_pos (hc ε _) hA hAn hB.isClosed hBn hAB fun x _ y _ => pcwJoined_univ x y) (fun ε => setDist_lfppDist_le ψ (hc ε _) hAn hBn) fun ε x hx y hy => ?_
  rw [lfppDist_eq_ofReal ψ (hc ε _)]
  exact ENNReal.ofReal_le_ofReal (lfppSetDist_le (interior_subset hx) (interior_subset hy))

end

/-- `r_n = 2^{-n} → 0`. -/
theorem tendsto_rad : Tendsto RT6.rad atTop Assembly.smallScales :=
  ST.tendsto_smallScales.2 (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num))

theorem log_one_div_rad (n : ℕ) : Real.log (1 / (RT6.rad n).1) = bandTime n := by
  change Real.log (1 / (2 : ℝ)⁻¹ ^ n) = n * Real.log 2
  rw [one_div, ← inv_pow, inv_inv, Real.log_pow]

/-- **Step L1.** -/
theorem main_L1 : RT6.StL1 := by
  intro d hd ψ hψ ϱ a ha ha' Ω _ P _ h hh z r hr
  filter_upwards [ae_tendsto_acrossDist_smoothed hd hψ ϱ ha ha' P h hh z hr (show r < 2 * r by linarith)] with ω hω
  exact (hω.comp tendsto_rad).congr fun n => by rw [Function.comp_apply, log_one_div_rad]

end ThickPoints.La
