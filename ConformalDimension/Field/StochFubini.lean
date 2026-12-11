import HigherDimLQGMetric.LGF.StochFubini
import LQGMetric.Field.ExistKernel

/-!
# Stochastic Fubini over a σ-finite parameter space

For a white noise `W` on `(Ω, P)`, a family `u : T → WN d` over a σ-finite measure space `(T, ν)`, a jointly
measurable version `Y` of `t ↦ W(u t)` and a weight `ψ` with `ψ`, `ψ ‖u‖²` integrable: if
`∫ ψ(t) ⟪u t, g⟫ dν = ⟪V, g⟫` for every `g`, then almost surely `∫ ψ(t) Y(t) dν = W(V)` (`wn_ae_integral_mul_eq`).
This generalizes HigherDimLQGMetric's `wns_ae_integral_mul_eq` (compactly supported continuous weights on `ℝ^d`,
locally bounded `‖u‖`) to integrable weights on an arbitrary σ-finite space (used with `T = ℝ`, the scale
variable of the radial Brownian motion, where `‖u t‖² = |t|` is unbounded).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set
open scoped RealInnerProductSpace
open HigherDimLFPP (WN IsWhiteNoise)

namespace ConformalDimension.Field

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {W : WN d → Ω → ℝ}

theorem sf_memLp_Y {T : Type*} (hW : IsWhiteNoise P W) {u : T → WN d} {Y : T → Ω → ℝ}
    (hYW : ∀ t, (fun ω => Y t ω) =ᵐ[P] W (u t)) (t : T) : MemLp (Y t) 2 P :=
  (hW.memLp _ 2 (by norm_num)).ae_eq (hYW t).symm

theorem sf_integral_sq_Y {T : Type*} (hW : IsWhiteNoise P W) {u : T → WN d} {Y : T → Ω → ℝ}
    (hYW : ∀ t, (fun ω => Y t ω) =ᵐ[P] W (u t)) (t : T) : ∫ ω, Y t ω ^ 2 ∂P = ‖u t‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, ← HigherDimLQGMetric.wn_integral_mul hW]
  refine integral_congr_ae ?_
  filter_upwards [hYW t] with ω h
  rw [h, sq]

variable {T : Type*} [MeasurableSpace T] {ν : Measure T} [SFinite ν]

section SFub

variable (hW : IsWhiteNoise P W) {u : T → WN d} {Y : T → Ω → ℝ}
  (hYm : Measurable fun p : Ω × T => Y p.2 p.1) (hYW : ∀ t, (fun ω => Y t ω) =ᵐ[P] W (u t))
  {ψ : T → ℝ} (hψm : Measurable ψ) (hψ : Integrable ψ ν)
  (hψu : Integrable (fun t => ψ t * ‖u t‖ ^ 2) ν)
include hW hYm hYW hψm hψ hψu

/-- `E[(∫ ψ Y dν) Z] = ∫ ψ(t) E[Y(t) Z] dν` for `Z ∈ L²(P)`. -/
theorem sf_integral_integral_mul_Y_mul {Z : Ω → ℝ} (hZ : MemLp Z 2 P) :
    ∫ ω, (∫ t, ψ t * Y t ω ∂ν) * Z ω ∂P = ∫ t, ψ t * ∫ ω, Y t ω * Z ω ∂P ∂ν := by
  have := hW.isProbabilityMeasure
  set H : Ω × T → ℝ := fun p => ψ p.2 * Y p.2 p.1 * Z p.1 with hH
  have hHm : AEStronglyMeasurable H (P.prod ν) :=
    (((hψm.comp measurable_snd).mul hYm).aestronglyMeasurable).mul hZ.1.comp_fst
  have hZ2 := hZ.integrable_sq
  have hbd : ∀ t, ∫ ω, ‖Y t ω‖ * ‖Z ω‖ ∂P ≤ (‖u t‖ ^ 2 + ∫ ω, Z ω ^ 2 ∂P) / 2 := by
    intro t
    have h1 := (sf_memLp_Y hW hYW t).integrable_sq
    rw [← sf_integral_sq_Y hW hYW t]
    calc ∫ ω, ‖Y t ω‖ * ‖Z ω‖ ∂P ≤ ∫ ω, (Y t ω ^ 2 + Z ω ^ 2) / 2 ∂P := by
          refine integral_mono (((sf_memLp_Y hW hYW t).integrable_mul hZ).norm.congr
            (Eventually.of_forall fun ω => norm_mul _ _)) ((h1.add hZ2).div_const _) fun ω => ?_
          simp only [Real.norm_eq_abs]
          nlinarith [sq_nonneg (|Y t ω| - |Z ω|), sq_abs (Y t ω), sq_abs (Z ω)]
      _ = _ := by rw [integral_div, integral_add h1 hZ2]
  have hHi : Integrable H (P.prod ν) := by
    rw [integrable_prod_iff' hHm]
    refine ⟨Eventually.of_forall fun t => ?_, ?_⟩
    · simp only [hH, mul_assoc]
      exact ((sf_memLp_Y hW hYW t).integrable_mul hZ).const_mul _
    · refine Integrable.mono' ((hψu.norm.add (hψ.norm.mul_const (∫ ω, Z ω ^ 2 ∂P))).div_const 2)
        hHm.norm.prod_swap.integral_prod_right' (Eventually.of_forall fun t => ?_)
      have e0 : ∫ ω, ‖H (ω, t)‖ ∂P = ‖ψ t‖ * ∫ ω, ‖Y t ω‖ * ‖Z ω‖ ∂P := by
        simp only [hH, norm_mul]
        rw [← integral_const_mul]
        congr 1
        funext ω
        ring
      rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _), e0]
      calc ‖ψ t‖ * ∫ ω, ‖Y t ω‖ * ‖Z ω‖ ∂P ≤ ‖ψ t‖ * ((‖u t‖ ^ 2 + ∫ ω, Z ω ^ 2 ∂P) / 2) :=
            mul_le_mul_of_nonneg_left (hbd t) (norm_nonneg _)
        _ = (‖ψ t * ‖u t‖ ^ 2‖ + ‖ψ t‖ * ∫ ω, Z ω ^ 2 ∂P) / 2 := by
            rw [norm_mul, Real.norm_of_nonneg (sq_nonneg ‖u t‖)]; ring
  have e1 : ∀ ω, (∫ t, ψ t * Y t ω ∂ν) * Z ω = ∫ t, H (ω, t) ∂ν := fun ω => by
    rw [← integral_mul_const]
  simp_rw [e1]
  rw [integral_integral_swap (f := fun ω t => H (ω, t)) hHi]
  congr 1
  funext t
  simp only [hH]
  rw [← integral_const_mul]
  congr 1
  funext ω
  ring

/-- `ω ↦ ∫ ψ(t) Y(t, ω) dν` is in `L²(P)`. -/
theorem sf_memLp_integral_mul_Y : MemLp (fun ω => ∫ t, ψ t * Y t ω ∂ν) 2 P := by
  have := hW.isProbabilityMeasure
  have hAm : Measurable fun ω => ∫ t, ψ t * Y t ω ∂ν :=
    (((hψm.comp measurable_snd).mul hYm).stronglyMeasurable.integral_prod_right'
      (ν := ν)).measurable
  set Q : Ω × T → ℝ := fun p => |ψ p.2| * Y p.2 p.1 ^ 2 with hQ
  have hQm : Measurable Q :=
    (continuous_abs.measurable.comp (hψm.comp measurable_snd)).mul (hYm.pow_const 2)
  have hQi : Integrable Q (P.prod ν) := by
    rw [integrable_prod_iff' hQm.aestronglyMeasurable]
    refine ⟨Eventually.of_forall fun t => ?_, ?_⟩
    · simp only [hQ]
      exact (sf_memLp_Y hW hYW t).integrable_sq.const_mul _
    · refine hψu.norm.mono' hQm.aestronglyMeasurable.norm.prod_swap.integral_prod_right'
        (Eventually.of_forall fun t => ?_)
      have e0 : ∫ ω, ‖Q (ω, t)‖ ∂P = ‖ψ t‖ * ∫ ω, Y t ω ^ 2 ∂P := by
        simp only [hQ, norm_mul, norm_pow, Real.norm_eq_abs, abs_abs, sq_abs]
        rw [integral_const_mul]
      rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _), e0,
        sf_integral_sq_Y hW hYW t, norm_mul, Real.norm_of_nonneg (sq_nonneg ‖u t‖)]
  have hQ1 := hQi.integral_prod_left
  rw [memLp_two_iff_integrable_sq hAm.aestronglyMeasurable]
  refine (hQ1.const_mul (∫ t, |ψ t| ∂ν)).mono' (hAm.pow_const 2).aestronglyMeasurable ?_
  filter_upwards [hQi.prod_right_ae] with ω hω
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  have hint2 : Integrable (fun t => |ψ t| * Y t ω ^ 2) ν := hω
  have hint1 : Integrable (fun t => ψ t * Y t ω) ν := by
    refine ((hψ.norm.add hint2).div_const 2 |>.add (hint2.div_const 2)).mono'
      ((hψm.mul (hYm.comp (measurable_const.prodMk measurable_id))).aestronglyMeasurable)
      (Eventually.of_forall fun t => ?_)
    simp only [Real.norm_eq_abs, abs_mul, Pi.add_apply]
    nlinarith [abs_nonneg (ψ t), sq_nonneg (|Y t ω| - 1), sq_abs (Y t ω),
      mul_nonneg (abs_nonneg (ψ t)) (sq_nonneg (|Y t ω| - 1))]
  exact LQGMetric.GFFExist.sq_integral_mul_le (μ := ν) (a := fun t => ψ t)
    (b := fun t => Y t ω) hψ hint1 hint2

/-- **Stochastic Fubini** (integrable weights, σ-finite parameter space): if
`∫ ψ(t) ⟪u t, g⟫ dν = ⟪V, g⟫` for all `g`, then `∫ ψ(t) Y(t) dν = W(V)` almost surely. -/
theorem wn_ae_integral_mul_eq {V : WN d} (hV : ∀ g : WN d, ∫ t, ψ t * ⟪u t, g⟫ ∂ν = ⟪V, g⟫) :
    (fun ω => ∫ t, ψ t * Y t ω ∂ν) =ᵐ[P] W V := by
  have := hW.isProbabilityMeasure
  set A : Ω → ℝ := fun ω => ∫ t, ψ t * Y t ω ∂ν with hA
  set B : Ω → ℝ := W V with hB
  set S : ℝ := ⟪V, V⟫ with hS
  have hAL : MemLp A 2 P := sf_memLp_integral_mul_Y hW hYm hYW hψm hψ hψu
  have hBL : MemLp B 2 P := hW.memLp _ 2 (by norm_num)
  have hAW : ∀ g : WN d, ∫ ω, A ω * W g ω ∂P = ⟪V, g⟫ := fun g => by
    rw [hA, sf_integral_integral_mul_Y_mul hW hYm hYW hψm hψ hψu (hW.memLp _ 2 (by norm_num))]
    have e : ∀ t, ∫ ω, Y t ω * W g ω ∂P = ⟪u t, g⟫ := fun t => by
      rw [← HigherDimLQGMetric.wn_integral_mul hW]
      refine integral_congr_ae ?_
      filter_upwards [hYW t] with ω h
      rw [h]
    simp_rw [e]
    exact hV g
  have hAB : ∫ ω, A ω * B ω ∂P = S := hAW V
  have hAA : ∫ ω, A ω * A ω ∂P = S := by
    rw [hA, sf_integral_integral_mul_Y_mul hW hYm hYW hψm hψ hψu hAL]
    have e : ∀ t, ψ t * ∫ ω, Y t ω * A ω ∂P = ψ t * ⟪u t, V⟫ := fun t => by
      have e1 : ∫ ω, Y t ω * A ω ∂P = ∫ ω, A ω * W (u t) ω ∂P := by
        refine integral_congr_ae ?_
        filter_upwards [hYW t] with ω h
        rw [h, mul_comm]
      rw [e1, hAW, real_inner_comm]
    simp_rw [e]
    exact hV V
  have hBB : ∫ ω, B ω * B ω ∂P = S := HigherDimLQGMetric.wn_integral_mul hW V V
  have hiAA : Integrable (fun ω => A ω * A ω) P := hAL.integrable_mul hAL
  have hiAB : Integrable (fun ω => A ω * B ω) P := hAL.integrable_mul hBL
  have hiBB : Integrable (fun ω => B ω * B ω) P := hBL.integrable_mul hBL
  have hsq : ∫ ω, (A ω - B ω) ^ 2 ∂P = 0 := by
    have e : ∀ ω, (A ω - B ω) ^ 2 = A ω * A ω - 2 * (A ω * B ω) + B ω * B ω := fun ω => by ring
    simp_rw [e]
    have i1 : Integrable (fun ω => A ω * A ω - 2 * (A ω * B ω)) P := hiAA.sub (hiAB.const_mul 2)
    rw [integral_add i1 hiBB, integral_sub hiAA (hiAB.const_mul 2),
      integral_const_mul, hAA, hAB, hBB]
    ring
  have hint : Integrable (fun ω => (A ω - B ω) ^ 2) P := (hAL.sub hBL).integrable_sq
  have h0 := (integral_eq_zero_iff_of_nonneg (fun ω => sq_nonneg (A ω - B ω)) hint).mp hsq
  filter_upwards [h0] with ω hω
  have h1 : (A ω - B ω) ^ 2 = 0 := hω
  have h2 : A ω = B ω := by
    have := pow_eq_zero_iff (n := 2) (by norm_num) |>.mp h1
    linarith
  exact h2

end SFub

end ConformalDimension.Field
