import ParameterizedWalk.Brownian.ContinuousMartingale
import Mathlib

/-!
# Doob's `L²` maximal inequality for nonnegative submartingales (discrete time)

Mathlib has only the weak-type inequality `MeasureTheory.Submartingale.maximal_ineq`. ParameterizedWalk proves Doob's `L²`
inequality for martingales (`ParameterizedWalk.integral_runningMax_sq_le`, through the pathwise inequality
`ParameterizedWalk.runningMax_sq_le` of Acciaio–Beiglböck–Penkner–Schachermayer–Temme). Here the same argument is run for a
**nonnegative submartingale**, which is the form used by blueprint L1, Proposition L1.10 (the `sup_n` bound for the
Gram–Schmidt measures `µ_{(n)}(A) = E[µ(A) | ℱ_n]`), Corollary L1.10d (c) and Theorem L1B.5 (d) (shared lemma, L1B notes
row Thm L1B.5, R3-L1B#04).

* `Submartingale.integral_runningMax_sq_le`: `E[(max_{k ≤ n} a_k)²] ≤ 4 E[a_n²]`;
* `Submartingale.lintegral_iSup_sq_le`: `E[sup_n a_n²] ≤ 4 sup_n E[a_n²]` (in `ℝ≥0∞`);
* `Martingale.lintegral_iSup_sq_le_of_condExp`: for `a_n = E[X | ℱ_n]` with `X ≥ 0` in `L²`,
  `E[sup_n a_n²] ≤ 4 E[X²]`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory Filter
open scoped ENNReal

namespace LBMHigherDim

open ParameterizedWalk (runningMax runningMax_sq_le le_runningMax runningMax_nonneg)

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} {𝒢 : Filtration ℕ m} {a : ℕ → Ω → ℝ}

/-- **Doob's `L²` inequality** for a nonnegative `L²` submartingale: `E[(max_{k ≤ n} a_k)²] ≤ 4 E[a_n²]`. -/
theorem Submartingale.integral_runningMax_sq_le [IsProbabilityMeasure P] (ha : Submartingale a 𝒢 P)
    (hnn : ∀ k ω, 0 ≤ a k ω) (hL : ∀ k, MemLp (a k) 2 P) (n : ℕ) :
    ∫ ω, runningMax (fun k => a k ω) n ^ 2 ∂P ≤ 4 * ∫ ω, a n ω ^ 2 ∂P := by
  let S : ℕ → Ω → ℝ := fun k ω => runningMax (fun j => a j ω) k
  have hLS : ∀ k, MemLp (S k) 2 P := ParameterizedWalk.memLp_runningMax ha.1 hnn hL
  have hSm : ∀ k, StronglyMeasurable[𝒢 k] (S k) := ParameterizedWalk.stronglyMeasurable_runningMax ha.1
  have hprod : ∀ k j, Integrable (fun ω => S k ω * a j ω) P := fun k j =>
    (hLS k).integrable_mul (hL j)
  have hdrift : ∀ k, 0 ≤ ∫ ω, S k ω * (a (k + 1) ω - a k ω) ∂P := by
    intro k
    have hpull := condExp_mul_of_stronglyMeasurable_left (μ := P) (hSm k) (hprod k (k + 1))
      ((hL (k + 1)).integrable one_le_two)
    have h1 : ∫ ω, S k ω * a (k + 1) ω ∂P = ∫ ω, S k ω * (P[a (k + 1) | 𝒢 k]) ω ∂P := by
      rw [← integral_condExp (𝒢.le k) (f := fun ω => S k ω * a (k + 1) ω)]
      exact integral_congr_ae hpull
    have hmono : ∫ ω, S k ω * a k ω ∂P ≤ ∫ ω, S k ω * (P[a (k + 1) | 𝒢 k]) ω ∂P := by
      refine integral_mono_of_nonneg (Eventually.of_forall fun ω => ?_) ?_ ?_
      · exact mul_nonneg (runningMax_nonneg (fun j => hnn j ω) k) (hnn k ω)
      · refine (integrable_condExp (m := 𝒢 k) (μ := P)
          (f := fun ω => S k ω * a (k + 1) ω)).congr ?_
        exact hpull
      · filter_upwards [ha.2.1 k (k + 1) (Nat.le_succ k)] with ω hω
        exact mul_le_mul_of_nonneg_left hω (runningMax_nonneg (fun j => hnn j ω) k)
    have hsub : ∫ ω, S k ω * (a (k + 1) ω - a k ω) ∂P =
        ∫ ω, S k ω * a (k + 1) ω ∂P - ∫ ω, S k ω * a k ω ∂P := by
      rw [← integral_sub (hprod k (k + 1)) (hprod k k)]
      simp only [mul_sub]
    rw [hsub, h1]
    linarith
  have hdrifti : ∀ k, Integrable (fun ω => S k ω * (a (k + 1) ω - a k ω)) P := fun k => by
    simp only [mul_sub]
    exact (hprod k (k + 1)).sub (hprod k k)
  have hsq : ∀ k, Integrable (fun ω => a k ω ^ 2) P := fun k => (hL k).integrable_sq
  have hSsq : Integrable (fun ω => S n ω ^ 2) P := (hLS n).integrable_sq
  have hsum : Integrable (fun ω => ∑ k ∈ Finset.range n, S k ω * (a (k + 1) ω - a k ω)) P :=
    integrable_finsetSum _ fun k _ => hdrifti k
  have hmain : ∫ ω, S n ω ^ 2 ∂P ≤
      ∫ ω, (4 * a n ω ^ 2 - 4 * ∑ k ∈ Finset.range n, S k ω * (a (k + 1) ω - a k ω)) ∂P :=
    integral_mono hSsq (((hsq n).const_mul 4).sub (hsum.const_mul 4)) fun ω =>
      runningMax_sq_le (fun j => a j ω) n
  rw [integral_sub ((hsq n).const_mul 4) (hsum.const_mul 4), integral_const_mul, integral_const_mul,
    integral_finsetSum _ fun k _ => hdrifti k] at hmain
  have hnonneg : 0 ≤ ∑ k ∈ Finset.range n, ∫ ω, S k ω * (a (k + 1) ω - a k ω) ∂P :=
    Finset.sum_nonneg fun k _ => hdrift k
  change ∫ ω, S n ω ^ 2 ∂P ≤ _
  linarith

/-- `n ↦ max_{k ≤ n} a_k` is monotone. -/
theorem monotone_runningMax (a : ℕ → ℝ) : Monotone (runningMax a) :=
  monotone_nat_of_le_succ fun _ => le_max_left _ _

/-- The running maxima exhaust the supremum: `sup_n (max_{k ≤ n} a_k)² = sup_n a_n²` for nonnegative `a`. -/
theorem iSup_ofReal_runningMax_sq {a : ℕ → ℝ} (hnn : ∀ k, 0 ≤ a k) :
    ⨆ n, ENNReal.ofReal (runningMax a n ^ 2) = ⨆ n, ENNReal.ofReal (a n ^ 2) := by
  refine le_antisymm (iSup_le fun n => ?_) (iSup_mono fun n => ?_)
  · -- `runningMax a n = a k` for some `k ≤ n`
    have : ∃ k, runningMax a n = a k := by
      induction n with
      | zero => exact ⟨0, rfl⟩
      | succ n ih =>
        obtain ⟨k, hk⟩ := ih
        change ∃ j, max (runningMax a n) (a (n + 1)) = a j
        rcases le_total (runningMax a n) (a (n + 1)) with h | h
        · exact ⟨n + 1, max_eq_right h⟩
        · exact ⟨k, (max_eq_left h).trans hk⟩
    obtain ⟨k, hk⟩ := this
    rw [hk]
    exact le_iSup (fun j => ENNReal.ofReal (a j ^ 2)) k
  · refine ENNReal.ofReal_le_ofReal ?_
    have h1 := le_runningMax a (le_refl n)
    nlinarith [hnn n]

/-- **Doob's `L²` inequality, supremum form**: `E[sup_n a_n²] ≤ 4 sup_n E[a_n²]` for a nonnegative `L²` submartingale. -/
theorem Submartingale.lintegral_iSup_sq_le [IsProbabilityMeasure P] (ha : Submartingale a 𝒢 P)
    (hnn : ∀ k ω, 0 ≤ a k ω) (hL : ∀ k, MemLp (a k) 2 P) :
    ∫⁻ ω, ⨆ n, ENNReal.ofReal (a n ω ^ 2) ∂P ≤ 4 * ⨆ n, ∫⁻ ω, ENNReal.ofReal (a n ω ^ 2) ∂P := by
  have hmeasS : ∀ n, Measurable fun ω => ENNReal.ofReal (runningMax (fun k => a k ω) n ^ 2) := fun n =>
    (((ParameterizedWalk.stronglyMeasurable_runningMax ha.1 n).mono (𝒢.le n)).measurable.pow_const 2).ennreal_ofReal
  have hmono : Monotone fun n ω => ENNReal.ofReal (runningMax (fun k => a k ω) n ^ 2) := by
    intro i j hij ω
    refine ENNReal.ofReal_le_ofReal ?_
    have h0 := runningMax_nonneg (fun k => hnn k ω) i
    have h1 := monotone_runningMax (fun k => a k ω) hij
    nlinarith
  have hrw : (fun ω => ⨆ n, ENNReal.ofReal (a n ω ^ 2)) =
      fun ω => ⨆ n, ENNReal.ofReal (runningMax (fun k => a k ω) n ^ 2) := by
    funext ω
    exact (iSup_ofReal_runningMax_sq fun k => hnn k ω).symm
  rw [hrw, lintegral_iSup hmeasS hmono, ENNReal.mul_iSup]
  refine iSup_mono fun n => ?_
  have hLS := ParameterizedWalk.memLp_runningMax ha.1 hnn hL n
  rw [← ofReal_integral_eq_lintegral_ofReal hLS.integrable_sq (Eventually.of_forall fun ω => sq_nonneg _),
    ← ofReal_integral_eq_lintegral_ofReal (hL n).integrable_sq (Eventually.of_forall fun ω => sq_nonneg _),
    ← ENNReal.ofReal_ofNat 4, ← ENNReal.ofReal_mul (by norm_num)]
  exact ENNReal.ofReal_le_ofReal (Submartingale.integral_runningMax_sq_le ha hnn hL n)

/-- **Doob's `L²` inequality for a closed martingale**: if `X ≥ 0` is in `L²` and `a_n = E[X | 𝒢_n]` (nonnegative versions),
then `E[sup_n a_n²] ≤ 4 E[X²]`. -/
theorem lintegral_iSup_sq_condExp_le [IsProbabilityMeasure P] {X : Ω → ℝ} (hX : MemLp X 2 P)
    (ha : ∀ n, a n =ᵐ[P] P[X | 𝒢 n]) (hsm : ∀ n, StronglyMeasurable[𝒢 n] (a n))
    (hnn : ∀ k ω, 0 ≤ a k ω) :
    ∫⁻ ω, ⨆ n, ENNReal.ofReal (a n ω ^ 2) ∂P ≤ 4 * ∫⁻ ω, ENNReal.ofReal (X ω ^ 2) ∂P := by
  have hmart : Martingale a 𝒢 P := by
    refine ⟨hsm, fun i j hij => ?_⟩
    calc P[a j | 𝒢 i] =ᵐ[P] P[P[X | 𝒢 j] | 𝒢 i] := condExp_congr_ae (ha j)
      _ =ᵐ[P] P[X | 𝒢 i] := condExp_condExp_of_le (𝒢.mono hij) (𝒢.le j)
      _ =ᵐ[P] a i := (ha i).symm
  have hL : ∀ n, MemLp (a n) 2 P := fun n => (memLp_congr_ae (ha n)).2 (MemLp.condExp one_le_two hX)
  refine (Submartingale.lintegral_iSup_sq_le hmart.submartingale hnn hL).trans ?_
  refine mul_le_mul_right (a := 4) (iSup_le fun n => ?_)
  -- conditional Jensen in `L²`: `E[E[X|𝒢]²] ≤ E[X²]`
  have hj : ∫ ω, a n ω ^ 2 ∂P ≤ ∫ ω, X ω ^ 2 ∂P := by
    have h1 : ∫ ω, a n ω ^ 2 ∂P = ∫ ω, (P[X | 𝒢 n]) ω ^ 2 ∂P :=
      integral_congr_ae ((ha n).fun_comp fun x => x ^ 2)
    rw [h1]
    have := eLpNorm_condExp_le_eLpNorm (μ := P) (m := 𝒢 n) X (p := 2) one_le_two
    have hc : MemLp (P[X | 𝒢 n]) 2 P := MemLp.condExp one_le_two hX
    rw [hc.eLpNorm_eq_integral_rpow_norm two_ne_zero ENNReal.ofNat_ne_top,
      hX.eLpNorm_eq_integral_rpow_norm two_ne_zero ENNReal.ofNat_ne_top] at this
    have hi1 : 0 ≤ ∫ ω, ‖(P[X | 𝒢 n]) ω‖ ^ (2 : ℝ≥0∞).toReal ∂P := integral_nonneg fun _ => by positivity
    have hi2 : 0 ≤ ∫ ω, ‖X ω‖ ^ (2 : ℝ≥0∞).toReal ∂P := integral_nonneg fun _ => by positivity
    rw [ENNReal.ofReal_le_ofReal_iff (by positivity)] at this
    have hpow := (Real.rpow_le_rpow_iff hi1 hi2 (by norm_num : (0 : ℝ) < ((2 : ℝ≥0∞).toReal)⁻¹)).1 this
    simpa [Real.norm_eq_abs, sq_abs] using hpow
  rw [← ofReal_integral_eq_lintegral_ofReal (hL n).integrable_sq (Eventually.of_forall fun ω => sq_nonneg _),
    ← ofReal_integral_eq_lintegral_ofReal hX.integrable_sq (Eventually.of_forall fun ω => sq_nonneg _)]
  exact ENNReal.ofReal_le_ofReal hj

end LBMHigherDim
