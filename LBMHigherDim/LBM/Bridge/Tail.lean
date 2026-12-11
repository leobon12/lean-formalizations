import LBMHigherDim.LBM.Bridge.Version
import LBMHigherDim.Coupling.SmallTime

/-!
# Theorem 5.15 (D3), part 2: the tail near the endpoint (blueprint L2, proof of (D3), step (i))

For a Lipschitz `f` with bounded oscillation and `0 < η < t`, with `r = t − η`:
`E_{x,y,t}|f(F|_{[0,t]}) − f(E_η F)| ≤ (L + C) · bridgeConst η t y x · E_y[F_η ∧ 1]` (`lintegral_tail_le`), by
`‖F − E_η F‖ ≤ F_η(ω̂^t)` on `CauchyOn ν t` (`Bridge/Version.lean`), (Rev) and (AC) at time `η`. Lemma L2.15
(`tendsto_iSup_lintegral_min_pcafClock`) makes the right side small uniformly for `y` in a ball.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal NNReal

namespace LBMHigherDim.BridgeClock

open BouRabeeGwynne ParameterizedWalk GMCTilings

variable {d : ℕ} {ν : Measure (Euc d)}

/-- Pointwise: `|f(a) − f(b)| ≤ (L + C) (u ∧ 1)` if `dist a b ≤ u`, `f` is `L`-Lipschitz with oscillation `≤ C`. -/
theorem ofReal_abs_sub_le_min {α : Type*} [PseudoMetricSpace α] {f : α → ℝ} {L : ℝ≥0} (hL : LipschitzWith L f)
    {C : ℝ} (hC : ∀ a b, dist (f a) (f b) ≤ C) {a b : α} {u : ℝ≥0∞} (hu : u ≠ ⊤) (hab : dist a b ≤ u.toReal) :
    ENNReal.ofReal |f a - f b| ≤ ENNReal.ofReal ((L : ℝ) + C) * min u 1 := by
  have hC0 : 0 ≤ C := (dist_nonneg).trans (hC a a)
  have h1 : |f a - f b| ≤ L * u.toReal := by
    rw [← Real.dist_eq]; exact (hL.dist_le_mul a b).trans (mul_le_mul_of_nonneg_left hab L.coe_nonneg)
  have h2 : |f a - f b| ≤ C := by rw [← Real.dist_eq]; exact hC a b
  rcases le_total u 1 with hu1 | hu1
  · rw [min_eq_left hu1, ← ENNReal.ofReal_toReal hu, ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal (h1.trans ?_)
    exact mul_le_mul_of_nonneg_right (by linarith) ENNReal.toReal_nonneg
  · rw [min_eq_right hu1, mul_one]
    exact ENNReal.ofReal_le_ofReal (h2.trans (by linarith [L.coe_nonneg]))

theorem nnreal_sub_sub_cancel {t η : ℝ≥0} (hη : η ≤ t) : t - (t - η) = η := tsub_tsub_cancel_of_le hη

/-- `F_η ∧ 1` is `𝓕⁰_η`-measurable. -/
theorem measurable_pathSigma_min_pcafClock [IsLocallyFiniteMeasure ν] (η : ℝ≥0) :
    Measurable[pathSigma d η] fun b : BrownianPath d => min (pcafClock ν b η) 1 :=
  PCAF.measurable_pathSigma_of_stop ((PCAF.measurable_pcafClock η).min measurable_const)
    fun b => by rw [PCAF.pcafClock_stopPath]

/-- **The tail bound** (step (i) of (D3)). -/
theorem lintegral_tail_le (hd : 2 ≤ d) (hν : IsTCMeasure ν) {t η : ℝ≥0} (hη0 : 0 < η) (hηt : η < t)
    {f : C(Icc (0 : ℝ≥0) t, ℝ) → ℝ} {L : ℝ≥0} (hL : LipschitzWith L f) {C : ℝ} (hC : ∀ a b, dist (f a) (f b) ≤ C)
    (x y : Euc d) :
    haveI := hν.1.1
    ∫⁻ b, ENNReal.ofReal |f (clockVer ν t b) - f (stretch t (t - η) (clockVer ν (t - η) b))| ∂(bridge x y t) ≤
      ENNReal.ofReal ((L : ℝ) + C) * bridgeConst η t y x * ∫⁻ b, min (pcafClock ν b η) 1 ∂(bm y) := by
  haveI := hν.1.1
  have ht : 0 < t := hη0.trans hηt
  have hpt : ∀ b, CauchyOn ν t b → ENNReal.ofReal |f (clockVer ν t b) - f (stretch t (t - η) (clockVer ν (t - η) b))| ≤
      ENNReal.ofReal ((L : ℝ) + C) * min (pcafClock ν (revPath t b) η) 1 := by
    intro b hb
    have hd1 := dist_clockVer_stretch_le (tsub_le_self : t - η ≤ t) hb
    rw [toReal_sub_eq_rev tsub_le_self hb, nnreal_sub_sub_cancel hηt.le] at hd1
    exact ofReal_abs_sub_le_min hL hC (hb.rev.pcafClock_ne_top hηt.le) hd1
  have hGm := measurable_pathSigma_min_pcafClock (ν := ν) (d := d) η
  calc _ ≤ ∫⁻ b, ENNReal.ofReal ((L : ℝ) + C) * min (pcafClock ν (revPath t b) η) 1 ∂(bridge x y t) :=
        lintegral_mono_ae ((ae_bridge_cauchyOn hd hν ht x y).mono hpt)
    _ = ENNReal.ofReal ((L : ℝ) + C) * ∫⁻ b, min (pcafClock ν b η) 1 ∂(bridge y x t) := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
          lintegral_bridge_revPath x y ht (G := fun b => min (pcafClock ν b η) 1) (hGm.mono (pathSigma_le d η) le_rfl)]
    _ ≤ ENNReal.ofReal ((L : ℝ) + C) * (bridgeConst η t y x * ∫⁻ b, min (pcafClock ν b η) 1 ∂(bm y)) :=
        mul_le_mul' le_rfl (lintegral_bridge_le y x hηt hGm)
    _ = _ := (mul_assoc _ _ _).symm

/-- `bridgeConst` is monotone in the conditioning time. -/
theorem bridgeConst_mono {s s' t : ℝ≥0} (hss' : s ≤ s') (hs't : s' < t) (x y : Euc d) :
    bridgeConst s t x y ≤ bridgeConst s' t x y := by
  unfold bridgeConst
  refine ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right ?_ (heat_pos (by
    exact_mod_cast lt_of_le_of_lt (zero_le : (0 : ℝ≥0) ≤ s') hs't) x y).le)
  have h1 : (0 : ℝ) < 2 * Real.pi * ((t : ℝ) - s') := by
    have : (s' : ℝ) < t := by exact_mod_cast hs't
    have := Real.pi_pos
    nlinarith
  refine Real.rpow_le_rpow_of_nonpos h1 ?_ (by
    have : (0 : ℝ) ≤ d := Nat.cast_nonneg d
    linarith)
  have : (s : ℝ) ≤ s' := by exact_mod_cast hss'
  have := Real.pi_pos
  nlinarith

end LBMHigherDim.BridgeClock
