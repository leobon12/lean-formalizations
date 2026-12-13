import LFPPSmallDisorder.Cycle.Resolvent
import LFPPSmallDisorder.Defs.Profile
import LFPPSmallDisorder.Defs.Periodic
import LQGDimension.Statement.Defs
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# U9 — The zero mode: SD (2.11)–(2.14)

Packet P-LS-U9 of `planning/PACKETS-LS.md` (nodes `SD:eq2.11#interpolant`, `SD:eq2.11#variational`, `SD:eq2.11`,
`SD:eq2.12`, `SD:eq2.13`, `SD:eq2.14`; source SD §2.4 l. 360–400).

**(2.11)** (`U9.Rres_le_sqrt`): in BAK normalization (`t = a/h`, `v = hν`, `T = Mh`),
`R(v) ≤ 1/(2√(tv)) + 1/(Mv)`. SD passes through the periodic affine interpolant and the continuum Green function
(`coth`); we use the purely discrete form of the same variational argument, which needs neither:
* `U9.cycle_osc_le`: on the cycle, `2 (y_i − y_j) ≤ Σ_k |y_{k+1} − y_k|` (telescope along both arcs from `j` to `i`);
* `U9.sq_le_cycle_energy` (discrete Sobolev, the analogue of `#interpolant`): with `y = x²`, averaging over `j` and
  `√(tv) |a² − b²| ≤ t (b − a)² + v (a² + b²)/2`,
  `x_i² ≤ (1/(2√(tv)) + 1/(Mv)) (v Σ x_j² + t Σ (x_j − x_{j+1})²)`;
* `U9.inv_diag_le` (`#variational`): for `x = (v + tL)⁻¹ e_i` one has `x_i = ⟨x, (v + tL) x⟩`, so the Sobolev bound gives
  `((v + tL)⁻¹)_{ii} ≤ 1/(2√(tv)) + 1/(Mv)`; averaging the diagonal gives (2.11).

**(2.12)** (`U9.Kres_le_young`, headline `P_U9_Kres_le`): with `w = K(s)`, `s = R(w) ≤ α + β`, `α = 1/(2√(tw))`,
`β = 1/(Mw)`; the quadratic Young inequality `(α + β)² ≤ (1+η) α² + (1+η⁻¹) β²` and the zero mode `β ≤ R(w) = s`
(`inv_le_Rres`, U1) give `w s² ≤ (1+η)/(4t) + (1+η⁻¹) s/M`.

**(2.13)** (`P_U9_periodic_ground_state_of`): U8's bound with `S = (1+η)/(8a) ∫ H⁻² + E`; the hypothesis `hS` of U8
follows from (2.12) integrated in `z` (`U9.integral_Kres_trialH_le`). U8 had not landed when this file was written
(ruling LS20, early start), so its probe headline is the hypothesis `hU8`.

**(2.14)** (`P_U9_ET_le`): `H(z) ≥ H(0) + ℓ z` gives `∫₀^q H⁻¹ ≤ ℓ⁻¹ log(1 + ℓ q / H(0))`; then
`log(1 + cq) ≤ log(1 + c) + log(1 + q)` and `log x ≤ x − 1` at `x = (1 + q)/(2κT²)` absorb the confinement `−q/(2T³)`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open Set Matrix MeasureTheory
open Fin.NatCast

namespace LFPPSmallDisorder

open HigherDimLFPP (Rd)
open LQGDimension (gaussianExpectedMax)

namespace U9

/-! ## SD (2.11): the discrete Sobolev inequality on the cycle and the resolvent bound -/

/-- On the cycle, the oscillation is at most half the total variation: `2 (y_i − y_j) ≤ Σ_k |y_{k+1} − y_k|`. -/
theorem cycle_osc_le (n : ℕ) (y : Fin (n + 1) → ℝ) (i j : Fin (n + 1)) :
    2 * (y i - y j) ≤ ∑ k, |y (k + 1) - y k| := by
  set b := (j - i).val with hbdef
  set f : ℕ → ℝ := fun m => y (i + (m : Fin (n + 1))) with hfdef
  have hf0 : f 0 = y i := by simp [f]
  have hfb : f b = y j := by simp [f, b]
  have hfM : f (n + 1) = y i := by simp [f]
  have hb : b ≤ n + 1 := (j - i).isLt.le
  have h1 : f b - f 0 = ∑ m ∈ Finset.range b, (f (m + 1) - f m) := (Finset.sum_range_sub f b).symm
  have h2 : f (n + 1) - f b = ∑ m ∈ Finset.Ico b (n + 1), (f (m + 1) - f m) := by
    rw [Finset.sum_Ico_eq_sub _ hb, Finset.sum_range_sub, Finset.sum_range_sub]; ring
  have h3 : ∑ m ∈ Finset.range (n + 1), |f (m + 1) - f m| = ∑ k, |y (k + 1) - y k| := by
    rw [← Fin.sum_univ_eq_sum_range (fun m => |f (m + 1) - f m|)]
    have e : ∀ k : Fin (n + 1), |f ((k : ℕ) + 1) - f k| = |y (i + k + 1) - y (i + k)| := by
      intro k
      simp only [f, Nat.cast_succ, Fin.cast_val_eq_self, add_assoc]
    rw [Finset.sum_congr rfl (fun k _ => e k)]
    exact Equiv.sum_comp (Equiv.addLeft i) (fun k => |y (k + 1) - y k|)
  have h4 : -∑ m ∈ Finset.range b, (f (m + 1) - f m) ≤ ∑ m ∈ Finset.range b, |f (m + 1) - f m| := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_le_sum fun m _ => neg_le_abs _
  have h5 : ∑ m ∈ Finset.Ico b (n + 1), (f (m + 1) - f m) ≤ ∑ m ∈ Finset.Ico b (n + 1), |f (m + 1) - f m| :=
    Finset.sum_le_sum fun m _ => le_abs_self _
  have h6 := Finset.sum_range_add_sum_Ico (fun m => |f (m + 1) - f m|) hb
  linarith

/-- `√(tv) |a² − b²| ≤ t (b − a)² + v (a² + b²)/2` (AM–GM on `|a − b| |a + b|`). -/
theorem abs_sq_sub_le {t v a b : ℝ} (ht : 0 ≤ t) (hv : 0 ≤ v) :
    Real.sqrt (t * v) * |a ^ 2 - b ^ 2| ≤ t * (b - a) ^ 2 + v * ((a ^ 2 + b ^ 2) / 2) := by
  have e1 : Real.sqrt (t * v) = Real.sqrt t * Real.sqrt v := Real.sqrt_mul ht v
  have e2 : |a ^ 2 - b ^ 2| = |a - b| * |a + b| := by rw [← abs_mul]; ring_nf
  have st := Real.sq_sqrt ht
  have sv := Real.sq_sqrt hv
  set X := Real.sqrt t * |a - b|
  set Y := Real.sqrt v * |a + b| / 2
  have hX : X ^ 2 = t * (b - a) ^ 2 := by
    simp only [X, mul_pow, sq_abs, st]; ring
  have hY : Y ^ 2 = v * (a + b) ^ 2 / 4 := by
    simp only [Y, div_pow, mul_pow, sq_abs, sv]; ring
  have hXY : Real.sqrt (t * v) * |a ^ 2 - b ^ 2| = 2 * X * Y := by
    rw [e1, e2]; simp only [X, Y]; ring
  have h2 : 2 * X * Y ≤ X ^ 2 + Y ^ 2 := by nlinarith [sq_nonneg (X - Y)]
  have h3 : v * (a + b) ^ 2 / 4 ≤ v * ((a ^ 2 + b ^ 2) / 2) := by
    have : (a + b) ^ 2 / 4 ≤ (a ^ 2 + b ^ 2) / 2 := by nlinarith [sq_nonneg (a - b)]
    nlinarith
  linarith

/-- Discrete Sobolev inequality on the `M`-cycle (SD (2.11), variational form):
`x_i² ≤ (1/(2√(tv)) + 1/(Mv)) (v Σ x_j² + t Σ (x_j − x_{j+1})²)`. -/
theorem sq_le_cycle_energy (M : ℕ) (hM : 0 < M) {t v : ℝ} (ht : 0 < t) (hv : 0 < v)
    (x : Fin M → ℝ) (i : Fin M) :
    x i ^ 2 ≤ (1 / (2 * Real.sqrt (t * v)) + 1 / (M * v)) *
      (v * ∑ j, x j ^ 2 + t * ∑ j, (x j - x (finRotate M j)) ^ 2) := by
  obtain ⟨n, rfl⟩ : ∃ n, M = n + 1 := ⟨M - 1, by omega⟩
  simp only [finRotate_apply]
  set TV := ∑ k, |x (k + 1) ^ 2 - x k ^ 2|
  set Sx := ∑ j, x j ^ 2
  set SD := ∑ j, (x j - x (j + 1)) ^ 2
  have hσ : 0 < Real.sqrt (t * v) := Real.sqrt_pos.2 (mul_pos ht hv)
  have hM' : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
  -- oscillation: M x_i² − Σ x_j² ≤ M TV / 2
  have hosc : ((n + 1 : ℕ) : ℝ) * x i ^ 2 - Sx ≤ ((n + 1 : ℕ) : ℝ) * TV / 2 := by
    have h := fun j => cycle_osc_le n (fun k => x k ^ 2) i j
    have hs := Finset.sum_le_sum (fun j (_ : j ∈ Finset.univ) => h j)
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      ← Finset.mul_sum, Finset.sum_sub_distrib] at hs
    push_cast at hs ⊢
    linarith
  -- the total variation is controlled by the energy
  have hTV : Real.sqrt (t * v) * TV ≤ t * SD + v * Sx := by
    have hk := fun k : Fin (n + 1) => abs_sq_sub_le (t := t) (v := v) (a := x (k + 1)) (b := x k) ht.le hv.le
    have hs := Finset.sum_le_sum (fun k (_ : k ∈ Finset.univ) => hk k)
    rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at hs
    have hrot : ∑ k : Fin (n + 1), x (k + 1) ^ 2 = Sx :=
      Equiv.sum_comp (Equiv.addRight 1) (fun k => x k ^ 2)
    have hhalf : ∑ k : Fin (n + 1), (x (k + 1) ^ 2 + x k ^ 2) / 2 = Sx := by
      rw [← Finset.sum_div, Finset.sum_add_distrib, hrot]; ring
    have hSD : ∑ k : Fin (n + 1), (x k - x (k + 1)) ^ 2 = SD := rfl
    rw [hhalf, hSD] at hs
    exact hs
  have hSx : 0 ≤ Sx := Finset.sum_nonneg fun j _ => sq_nonneg _
  have hSD0 : 0 ≤ SD := Finset.sum_nonneg fun j _ => sq_nonneg _
  have hxi : x i ^ 2 ≤ Sx / ((n + 1 : ℕ) : ℝ) + TV / 2 := by
    rw [div_add_div _ _ hM'.ne' two_ne_zero, le_div_iff₀ (by positivity)]; nlinarith
  have hTV' : TV / 2 ≤ (t * SD + v * Sx) / (2 * Real.sqrt (t * v)) := by
    rw [le_div_iff₀ (by positivity)]; nlinarith
  have e : (1 / (2 * Real.sqrt (t * v)) + 1 / (((n + 1 : ℕ) : ℝ) * v)) * (v * Sx + t * SD)
      = (t * SD + v * Sx) / (2 * Real.sqrt (t * v)) + Sx / ((n + 1 : ℕ) : ℝ)
        + t * SD / (((n + 1 : ℕ) : ℝ) * v) := by
    field_simp; ring
  rw [e]
  have : 0 ≤ t * SD / (((n + 1 : ℕ) : ℝ) * v) := by positivity
  linarith

/-- Each diagonal entry of `(v + tL)⁻¹` is at most `1/(2√(tv)) + 1/(Mv)` (variational characterization of point
evaluation). -/
theorem inv_diag_le (M : ℕ) (hM : 0 < M) {t v : ℝ} (ht : 0 < t) (hv : 0 < v) (i : Fin M) :
    (v • (1 : Matrix (Fin M) (Fin M) ℝ) + t • cycleLap M)⁻¹ i i
      ≤ 1 / (2 * Real.sqrt (t * v)) + 1 / (M * v) := by
  set A := v • (1 : Matrix (Fin M) (Fin M) ℝ) + t • cycleLap M with hA
  set c := 1 / (2 * Real.sqrt (t * v)) + 1 / (M * v)
  have hM' : (0 : ℝ) < M := by exact_mod_cast hM
  have hc : 0 < c := by positivity
  have hdet : IsUnit A.det := by
    rw [hA, cycleLap_det_eq_prod, isUnit_iff_ne_zero]
    exact (Finset.prod_pos fun k _ => add_mul_cycleEig_pos M ht.le hv k).ne'
  set x : Fin M → ℝ := fun j => A⁻¹ j i with hx
  have hAx : A *ᵥ x = Pi.single i 1 := by
    funext j
    have h := congrFun (congrFun (Matrix.mul_nonsing_inv A hdet) j) i
    simp only [Matrix.mul_apply] at h
    simp only [Matrix.mulVec, dotProduct, x, h, Matrix.one_apply, Pi.single_apply]
  have hq1 : x ⬝ᵥ (A *ᵥ x) = x i := by
    rw [hAx, dotProduct_single, mul_one]
  have hq2 : x ⬝ᵥ (A *ᵥ x) = v * ∑ j, x j ^ 2 + t * ∑ j, (x j - x (finRotate M j)) ^ 2 := by
    rw [hA, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_add,
      dotProduct_smul, dotProduct_smul, cycleLap_quad, smul_eq_mul, smul_eq_mul]
    congr 1
    simp only [dotProduct, sq]
  have hsob := sq_le_cycle_energy M hM ht hv x i
  rw [← hq2, hq1] at hsob
  have hxi0 : 0 ≤ x i := by
    rw [← hq1, hq2]; positivity
  show x i ≤ c
  rcases hxi0.eq_or_lt with h0 | h0
  · rw [← h0]; exact hc.le
  · nlinarith

/-- SD (2.11) in BAK normalization: `R(v) ≤ 1/(2√(tv)) + 1/(Mv)`. -/
theorem Rres_le_sqrt (M : ℕ) (hM : 0 < M) {t v : ℝ} (ht : 0 < t) (hv : 0 < v) :
    Rres M t v ≤ 1 / (2 * Real.sqrt (t * v)) + 1 / (M * v) := by
  have hM' : (0 : ℝ) < M := by exact_mod_cast hM
  unfold Rres
  rw [Matrix.trace]
  have h := Finset.sum_le_sum (fun i (_ : i ∈ (Finset.univ : Finset (Fin M))) => inv_diag_le M hM ht hv i)
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h
  simp only [Matrix.diag_apply]
  calc (M : ℝ)⁻¹ * ∑ i, (v • (1 : Matrix (Fin M) (Fin M) ℝ) + t • cycleLap M)⁻¹ i i
      ≤ (M : ℝ)⁻¹ * (M * (1 / (2 * Real.sqrt (t * v)) + 1 / (M * v))) := by gcongr
    _ = _ := by field_simp

/-- SD (2.12) in BAK normalization: `K(s) ≤ (1+η)/(4 t s²) + (1+η⁻¹)/(M s)` (quadratic Young inequality and the
zero mode `1/(M K(s)) ≤ s`). -/
theorem Kres_le_young (M : ℕ) (hM : 0 < M) {t η s : ℝ} (ht : 0 < t) (hη : 0 < η) (hs : 0 < s) :
    Kres M t s ≤ (1 + η) / (4 * t * s ^ 2) + (1 + η⁻¹) / (M * s) := by
  have hM' : (0 : ℝ) < M := by exact_mod_cast hM
  set w := Kres M t s
  have hw : 0 < w := Kres_pos M hM ht.le hs
  have hRw : Rres M t w = s := Rres_Kres M hM ht.le hs
  set α := 1 / (2 * Real.sqrt (t * w))
  set β := 1 / (M * w)
  have hsα : s ≤ α + β := hRw ▸ Rres_le_sqrt M hM ht hw
  have hβs : β ≤ s := by
    have := inv_le_Rres M hM ht.le hw
    rw [hRw] at this
    simpa [β, one_div] using this
  have hα0 : 0 ≤ α := by positivity
  have hβ0 : 0 ≤ β := by positivity
  have hα2 : α ^ 2 = 1 / (4 * (t * w)) := by
    simp only [α, div_pow, one_pow, mul_pow, Real.sq_sqrt (mul_pos ht hw).le]; ring
  have hyoung : (α + β) ^ 2 ≤ (1 + η) * α ^ 2 + (1 + η⁻¹) * β ^ 2 := by
    have h1 : 2 * α * β ≤ η * α ^ 2 + η⁻¹ * β ^ 2 := by
      have := sq_nonneg (η * α - β)
      have hη' : η * (η * α ^ 2 + η⁻¹ * β ^ 2 - 2 * α * β) = (η * α - β) ^ 2 := by
        field_simp; ring
      nlinarith
    nlinarith
  have hs2 : s ^ 2 ≤ (1 + η) / (4 * (t * w)) + (1 + η⁻¹) * s / (M * w) := by
    have h1 : s ^ 2 ≤ (α + β) ^ 2 := by gcongr
    have h2 : (1 + η⁻¹) * β ^ 2 ≤ (1 + η⁻¹) * s * β := by
      have : 0 ≤ 1 + η⁻¹ := by positivity
      rw [sq, mul_assoc]; gcongr
    have e : (1 + η⁻¹) * s * β = (1 + η⁻¹) * s / (M * w) := by simp only [β]; ring
    rw [hα2] at hyoung
    have e2 : (1 + η) * (1 / (4 * (t * w))) = (1 + η) / (4 * (t * w)) := by ring
    linarith
  have key : w * s ^ 2 ≤ (1 + η) / (4 * t) + (1 + η⁻¹) * s / M := by
    have e1 : w * ((1 + η) / (4 * (t * w))) = (1 + η) / (4 * t) := by field_simp
    have e2 : w * ((1 + η⁻¹) * s / (M * w)) = (1 + η⁻¹) * s / M := by field_simp
    calc w * s ^ 2 ≤ w * ((1 + η) / (4 * (t * w)) + (1 + η⁻¹) * s / (M * w)) := by gcongr
      _ = _ := by rw [mul_add, e1, e2]
  have e : (1 + η) / (4 * t * s ^ 2) + (1 + η⁻¹) / (M * s)
      = ((1 + η) / (4 * t) + (1 + η⁻¹) * s / M) / s ^ 2 := by
    field_simp
  rw [e, le_div_iff₀ (by positivity)]
  exact key

end U9

/-- **U9, SD (2.12)**: `K_h(s)/h ≤ (1+η)/(4as²) + (1+η⁻¹)/(Ths)` (`T = Mh`). -/
theorem P_U9_Kres_le (M : ℕ) (hM : 3 ≤ M) {a h η s : ℝ} (ha : 0 < a) (hh : 0 < h) (hη : 0 < η) (hs : 0 < s) :
    Kres M (a / h) s / h ≤ (1 + η) / (4 * a * s ^ 2) + (1 + η⁻¹) / (M * h * s) := by
  have hM0 : 0 < M := by omega
  have hM' : (0 : ℝ) < M := by exact_mod_cast hM0
  have h1 := U9.Kres_le_young M hM0 (div_pos ha hh) hη hs
  have e : ((1 + η) / (4 * (a / h) * s ^ 2) + (1 + η⁻¹) / (M * s)) / h
      = (1 + η) / (4 * a * s ^ 2) + (1 + η⁻¹) / (M * h * s) := by
    field_simp
  rw [← e]
  gcongr

namespace U9

/-! ## The trial functions -/

/-- Trial functions are differentiable. -/
theorem trialH_differentiable {H : ℝ → ℝ} (hH : IsTrialH H) : Differentiable ℝ H :=
  hH.contDiff.differentiable one_ne_zero

/-- Trial functions are continuous. -/
theorem trialH_continuous {H : ℝ → ℝ} (hH : IsTrialH H) : Continuous H :=
  hH.contDiff.continuous

/-- `H(z) ≥ H(0) + ℓ z` on `[0, ∞)` for any slope bound `ℓ ≤ H'`. -/
theorem trialH_ge_linear {H : ℝ → ℝ} (hH : IsTrialH H) {l : ℝ} (hder : ∀ z ∈ Ici (0 : ℝ), l ≤ deriv H z)
    {z : ℝ} (hz : 0 ≤ z) : H 0 + l * z ≤ H z := by
  have hd := trialH_differentiable hH
  have hmono : MonotoneOn (fun x => H x - l * x) (Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
    · exact ((trialH_continuous hH).sub (continuous_const.mul continuous_id)).continuousOn
    · exact (hd.sub (differentiable_const _ |>.mul differentiable_id)).differentiableOn
    · intro x hx
      rw [interior_Ici] at hx
      have h1 : deriv (fun x => H x - l * x) x = deriv H x - l := by
        have h : HasDerivAt (fun x => H x - l * x) (deriv H x - l * 1) x :=
          (hd x).hasDerivAt.sub ((hasDerivAt_id' x).const_mul l)
        rw [h.deriv, mul_one]
      rw [h1]
      linarith [hder x (mem_Ici.2 (le_of_lt hx))]
  have := hmono (mem_Ici.2 (le_refl (0 : ℝ))) (show z ∈ Ici (0 : ℝ) from hz) hz
  simp only [mul_zero, sub_zero] at this
  linarith

/-- Trial functions are positive on `[0, ∞)`. -/
theorem trialH_pos {H : ℝ → ℝ} (hH : IsTrialH H) {z : ℝ} (hz : 0 ≤ z) : 0 < H z := by
  obtain ⟨l, hl, hder⟩ := hH.slope
  have := trialH_ge_linear hH hder hz
  have := hH.pos
  nlinarith

/-- `∫₀^q H⁻¹ ≤ ℓ⁻¹ log(1 + ℓ q / H(0))`. -/
theorem integral_inv_trialH_le {H : ℝ → ℝ} (hH : IsTrialH H) {l : ℝ} (hl : 0 < l)
    (hder : ∀ z ∈ Ici (0 : ℝ), l ≤ deriv H z) {q : ℝ} (hq : 0 ≤ q) :
    ∫ z in (0 : ℝ)..q, (H z)⁻¹ ≤ l⁻¹ * Real.log (1 + l / H 0 * q) := by
  have hH0 := hH.pos
  have hpos : ∀ z ∈ Icc (0 : ℝ) q, 0 < H 0 + l * z := fun z hz => by nlinarith [hz.1]
  have hint1 : IntervalIntegrable (fun z => (H z)⁻¹) volume 0 q := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hq]
    exact ((trialH_continuous hH).continuousOn).inv₀ fun z hz => (trialH_pos hH hz.1).ne'
  have hint2 : IntervalIntegrable (fun z => (H 0 + l * z)⁻¹) volume 0 q := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hq]
    exact (by fun_prop : Continuous fun z : ℝ => H 0 + l * z).continuousOn.inv₀ fun z hz => (hpos z hz).ne'
  have hmono : ∫ z in (0 : ℝ)..q, (H z)⁻¹ ≤ ∫ z in (0 : ℝ)..q, (H 0 + l * z)⁻¹ := by
    apply intervalIntegral.integral_mono_on hq hint1 hint2
    intro z hz
    exact inv_anti₀ (hpos z hz) (trialH_ge_linear hH hder hz.1)
  have hftc : ∫ z in (0 : ℝ)..q, (H 0 + l * z)⁻¹
      = l⁻¹ * Real.log (H 0 + l * q) - l⁻¹ * Real.log (H 0 + l * 0) := by
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt _ hint2
    intro z hz
    rw [uIcc_of_le hq] at hz
    have hp := hpos z hz
    have h1 : HasDerivAt (fun z => H 0 + l * z) l z := by
      simpa using ((hasDerivAt_id z).const_mul l).const_add (H 0)
    have h2 := (h1.log hp.ne').const_mul l⁻¹
    refine h2.congr_deriv ?_
    rw [mul_div_assoc', inv_mul_cancel₀ hl.ne', one_div]
  have e : l⁻¹ * Real.log (H 0 + l * q) - l⁻¹ * Real.log (H 0 + l * 0) = l⁻¹ * Real.log (1 + l / H 0 * q) := by
    rw [mul_zero, add_zero, ← mul_sub, ← Real.log_div (by nlinarith) hH0.ne']
    congr 2
    field_simp
  linarith


/-! ## SD (2.13): integrating the zero-mode bound -/

/-- The `q`-integral of `K(H)` against the zero-mode bound (SD (2.12) integrated): for `q ≥ 0`,
`(2h)⁻¹ ∫₀^q K(H) ≤ (1+η)/(8a) ∫_{(0,∞)} H⁻² + (1+η⁻¹)/(2Mh) ∫₀^q H⁻¹`. -/
theorem integral_Kres_trialH_le (M : ℕ) (hM : 3 ≤ M) {h a η : ℝ} (hh : 0 < h) (ha : 0 < a) (hη : 0 < η)
    {H : ℝ → ℝ} (hH : IsTrialH H) (hI1 : IntegrableOn (fun z => ((H z)⁻¹) ^ 2) (Set.Ioi 0))
    {q : ℝ} (hq : 0 ≤ q) :
    (2 * h)⁻¹ * ∫ z in (0 : ℝ)..q, Kres M (a / h) (H z)
      ≤ (1 + η) / (8 * a) * (∫ z in Set.Ioi (0 : ℝ), ((H z)⁻¹) ^ 2)
        + (1 + η⁻¹) / (2 * (M * h)) * ∫ z in (0 : ℝ)..q, (H z)⁻¹ := by
  have hM0 : 0 < M := by omega
  have hM' : (0 : ℝ) < M := by exact_mod_cast hM0
  have hHc := U9.trialH_continuous hH
  have hHpos : ∀ z ∈ Icc (0 : ℝ) q, 0 < H z := fun z hz => U9.trialH_pos hH hz.1
  set A := h * (1 + η) / (4 * a)
  set Bc := (1 + η⁻¹) / M
  have hcinv : ContinuousOn (fun z => (H z)⁻¹) (Icc 0 q) :=
    hHc.continuousOn.inv₀ fun z hz => (hHpos z hz).ne'
  have hint_inv : IntervalIntegrable (fun z => (H z)⁻¹) volume 0 q := by
    apply ContinuousOn.intervalIntegrable; rw [uIcc_of_le hq]; exact hcinv
  have hint_inv2 : IntervalIntegrable (fun z => ((H z)⁻¹) ^ 2) volume 0 q := by
    apply ContinuousOn.intervalIntegrable; rw [uIcc_of_le hq]; exact hcinv.pow 2
  have hint_K : IntervalIntegrable (fun z => Kres M (a / h) (H z)) volume 0 q := by
    apply ContinuousOn.intervalIntegrable; rw [uIcc_of_le hq]
    exact (Kres_continuousOn M hM0 (div_pos ha hh).le).comp hHc.continuousOn fun z hz => hHpos z hz
  have hpt : ∀ z ∈ Icc (0 : ℝ) q, Kres M (a / h) (H z) ≤ A * ((H z)⁻¹) ^ 2 + Bc * (H z)⁻¹ := by
    intro z hz
    have hs := hHpos z hz
    have hK := (div_le_iff₀ hh).1 (P_U9_Kres_le M hM ha hh hη hs)
    have e : ((1 + η) / (4 * a * H z ^ 2) + (1 + η⁻¹) / (M * h * H z)) * h
        = A * ((H z)⁻¹) ^ 2 + Bc * (H z)⁻¹ := by
      simp only [A, Bc]; field_simp
    linarith
  have h1 : ∫ z in (0 : ℝ)..q, Kres M (a / h) (H z)
      ≤ ∫ z in (0 : ℝ)..q, (A * ((H z)⁻¹) ^ 2 + Bc * (H z)⁻¹) :=
    intervalIntegral.integral_mono_on hq hint_K ((hint_inv2.const_mul A).add (hint_inv.const_mul Bc)) hpt
  have h2 : ∫ z in (0 : ℝ)..q, (A * ((H z)⁻¹) ^ 2 + Bc * (H z)⁻¹)
      = A * (∫ z in (0 : ℝ)..q, ((H z)⁻¹) ^ 2) + Bc * ∫ z in (0 : ℝ)..q, (H z)⁻¹ := by
    rw [intervalIntegral.integral_add (hint_inv2.const_mul A) (hint_inv.const_mul Bc),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  have h3 : ∫ z in (0 : ℝ)..q, ((H z)⁻¹) ^ 2 ≤ ∫ z in Set.Ioi (0 : ℝ), ((H z)⁻¹) ^ 2 := by
    rw [intervalIntegral.integral_of_le hq]
    exact setIntegral_mono_set hI1 (Filter.Eventually.of_forall fun z => sq_nonneg _)
      (Filter.Eventually.of_forall Ioc_subset_Ioi_self)
  have hA : 0 ≤ A := by positivity
  have hh2 : 0 ≤ (2 * h)⁻¹ := by positivity
  calc (2 * h)⁻¹ * ∫ z in (0 : ℝ)..q, Kres M (a / h) (H z)
      ≤ (2 * h)⁻¹ * (A * (∫ z in Set.Ioi (0 : ℝ), ((H z)⁻¹) ^ 2) + Bc * ∫ z in (0 : ℝ)..q, (H z)⁻¹) := by
        apply mul_le_mul_of_nonneg_left _ hh2
        calc _ ≤ _ := h1
          _ = _ := h2
          _ ≤ _ := by gcongr
    _ = _ := by simp only [A, Bc]; field_simp; ring
end U9

set_option linter.unusedVariables false in
/-- **U9, SD (2.13)** (early start, ruling LS20): the periodic massive ground-state bound, from the probe headline of
U8 (`P_U8_periodic_parisi_upper`, taken verbatim as the hypothesis `hU8`) applied with
`S = (1+η)/(8a) ∫ H⁻² + E` and the zero-mode bound `P_U9_Kres_le`. -/
theorem P_U9_periodic_ground_state_of
    (hU8 : ∀ (m M : ℕ) (hm : 1 ≤ m) (hM : 3 ≤ M) (B : ℝ → ℝ) (hB : IsCompactMixture B)
      {h a μ : ℝ} (hh : 0 < h) (ha : 0 < a) (hμ : 0 < μ) (H : ℝ → ℝ) (hH : IsTrialH H) (S : ℝ)
      (hS : ∀ q : ℝ, 0 ≤ q → -μ * q / 2 + (2 * h)⁻¹ * ∫ z in (0 : ℝ)..q, Kres M (a / h) (H z) ≤ S)
      (hI : IntegrableOn (fun z => H z * iteratedDeriv 2 B (2 * z)) (Set.Ioi 0))
      (F : Finset (Fin M → Rd m)),
      gaussianExpectedMax F (perCov m M h B) (perDrift m M h a μ)
        ≤ m * M * h * (2 * (∫ z in Set.Ioi (0 : ℝ), H z * iteratedDeriv 2 B (2 * z)) + S))
    (m M : ℕ) (hm : 1 ≤ m) (hM : 3 ≤ M) (B : ℝ → ℝ) (hB : IsCompactMixture B)
    {h a μ η : ℝ} (hh : 0 < h) (ha : 0 < a) (hμ : 0 < μ) (hη : 0 < η) (H : ℝ → ℝ) (hH : IsTrialH H) (E : ℝ)
    (hE : ∀ q : ℝ, 0 ≤ q → -μ * q / 2 + (1 + η⁻¹) / (2 * (M * h)) * ∫ z in (0 : ℝ)..q, (H z)⁻¹ ≤ E)
    (hI1 : IntegrableOn (fun z => ((H z)⁻¹) ^ 2) (Set.Ioi 0))
    (hI2 : IntegrableOn (fun z => H z * iteratedDeriv 2 B (2 * z)) (Set.Ioi 0))
    (F : Finset (Fin M → Rd m)) :
    gaussianExpectedMax F (perCov m M h B) (perDrift m M h a μ)
      ≤ m * (M * h) * ((1 + η) / (8 * a) * (∫ z in Set.Ioi (0 : ℝ), ((H z)⁻¹) ^ 2)
          + 2 * (∫ z in Set.Ioi (0 : ℝ), H z * iteratedDeriv 2 B (2 * z)) + E) := by
  have hS : ∀ q : ℝ, 0 ≤ q → -μ * q / 2 + (2 * h)⁻¹ * ∫ z in (0 : ℝ)..q, Kres M (a / h) (H z)
      ≤ (1 + η) / (8 * a) * (∫ z in Set.Ioi (0 : ℝ), ((H z)⁻¹) ^ 2) + E := by
    intro q hq
    have h1 := U9.integral_Kres_trialH_le M hM hh ha hη hH hI1 hq
    have h2 := hE q hq
    linarith
  have := hU8 m M hm hM B hB hh ha hμ H hH _ hS hI2 F
  calc _ ≤ _ := this
    _ = _ := by ring

/-- **U9, SD (2.14)**: `E_{T,T⁻³,η}(H) = O_{H,η}((1 + log T)/T)`. -/
theorem P_U9_ET_le (H : ℝ → ℝ) (hH : IsTrialH H) {η : ℝ} (hη : 0 < η) :
    ∃ C : ℝ, ∀ T : ℝ, 1 ≤ T → ∀ q : ℝ, 0 ≤ q →
      -(T⁻¹) ^ 3 * q / 2 + (1 + η⁻¹) / (2 * T) * ∫ z in (0 : ℝ)..q, (H z)⁻¹ ≤ C * (1 + Real.log T) / T := by
  obtain ⟨l, hl, hder⟩ := hH.slope
  have hH0 := hH.pos
  set c := l / H 0 with hc
  have hc0 : 0 < c := div_pos hl hH0
  set κ := (1 + η⁻¹) / (2 * l) with hκ
  have hκ0 : 0 < κ := by positivity
  set C0 := κ * Real.log (1 + c) + |κ * Real.log (2 * κ)| + 1 / 2 with hC0def
  refine ⟨C0 + 2 * κ, fun T hT q hq => ?_⟩
  have hT0 : 0 < T := by linarith
  have hlogT : 0 ≤ Real.log T := Real.log_nonneg hT
  have hI := U9.integral_inv_trialH_le hH hl hder hq
  have hlog1 : Real.log (1 + c * q) ≤ Real.log (1 + c) + Real.log (1 + q) := by
    rw [← Real.log_mul (by positivity) (by positivity)]
    apply Real.log_le_log (by positivity)
    nlinarith
  have hlog2 : Real.log (1 + q) ≤ Real.log (2 * κ * T ^ 2) + (1 + q) / (2 * κ * T ^ 2) - 1 := by
    have h := Real.log_le_sub_one_of_pos (show 0 < (1 + q) / (2 * κ * T ^ 2) by positivity)
    rw [Real.log_div (by positivity) (by positivity)] at h
    linarith
  have hlog3 : Real.log (2 * κ * T ^ 2) = Real.log (2 * κ) + 2 * Real.log T := by
    rw [Real.log_mul (by positivity) (by positivity), Real.log_pow]; push_cast; ring
  -- the bound after multiplying by `T`
  have key : -q / (2 * T ^ 2) + κ * Real.log (1 + c * q) ≤ (C0 + 2 * κ) * (1 + Real.log T) := by
    have h1 : κ * Real.log (1 + q) ≤ κ * Real.log (2 * κ) + 2 * κ * Real.log T + (1 + q) / (2 * T ^ 2) - κ := by
      have := mul_le_mul_of_nonneg_left (hlog2.trans_eq (by rw [hlog3])) hκ0.le
      have e : κ * ((1 + q) / (2 * κ * T ^ 2)) = (1 + q) / (2 * T ^ 2) := by field_simp
      nlinarith
    have h2 : κ * Real.log (1 + c * q) ≤ κ * Real.log (1 + c) + κ * Real.log (1 + q) :=
      by nlinarith
    have h3 : 1 / (2 * T ^ 2) ≤ 1 / 2 := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
    have h4 : κ * Real.log (2 * κ) ≤ |κ * Real.log (2 * κ)| := le_abs_self _
    have e : -q / (2 * T ^ 2) + (1 + q) / (2 * T ^ 2) = 1 / (2 * T ^ 2) := by field_simp; ring
    have hC0 : 0 ≤ C0 := by
      have : 0 ≤ Real.log (1 + c) := Real.log_nonneg (by linarith)
      positivity
    have h5 := mul_nonneg hC0 hlogT
    have e2 : (C0 + 2 * κ) * (1 + Real.log T) = C0 + C0 * Real.log T + 2 * κ + 2 * κ * Real.log T := by ring
    rw [e2]
    linarith
  have hbound : -(T⁻¹) ^ 3 * q / 2 + (1 + η⁻¹) / (2 * T) * ∫ z in (0 : ℝ)..q, (H z)⁻¹
      ≤ (-q / (2 * T ^ 2) + κ * Real.log (1 + c * q)) / T := by
    have hcoef : 0 ≤ (1 + η⁻¹) / (2 * T) := by positivity
    have := mul_le_mul_of_nonneg_left hI hcoef
    have e1 : (1 + η⁻¹) / (2 * T) * (l⁻¹ * Real.log (1 + l / H 0 * q)) = κ * Real.log (1 + c * q) / T := by
      simp only [hκ, hc]; field_simp
    have e2 : -(T⁻¹) ^ 3 * q / 2 = -q / (2 * T ^ 2) / T := by field_simp
    rw [e1] at this
    have e3 : (-q / (2 * T ^ 2) + κ * Real.log (1 + c * q)) / T
        = -q / (2 * T ^ 2) / T + κ * Real.log (1 + c * q) / T := add_div _ _ _
    rw [e2, e3]
    linarith
  calc _ ≤ (-q / (2 * T ^ 2) + κ * Real.log (1 + c * q)) / T := hbound
    _ ≤ (C0 + 2 * κ) * (1 + Real.log T) / T := by gcongr

end LFPPSmallDisorder
