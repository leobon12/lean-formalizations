import ChargeContinuity.C5Slice
import ChargeContinuity.C5Pen

/-!
# The penalty is Lipschitz in the noise, (3.9)

`main` is the statement `Skel.StC5 d` of `SkelC.lean`, word for word (without importing that file). The proof gives more:
* `pen_lipschitz`: two shifts `v`, `v'`, ANY set `A` (not only compact), all scales (no `BandL`);
* `sum_exp_le`: the penalty part of the objective changes by a factor `≤ e^{Cλ‖v-v'‖}`, for the states `addSt K v L x` (used in `C6`).
`C` depends on `d, K` only.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set
open PositiveQMetric
open NonposCharge.Proofs.Mean (Fld kf)
open ChargeContinuity.Skel ChargeContinuity.Skel.Sec3
open scoped ENNReal

namespace ChargeContinuity.C5

variable {d : ℕ} [NeZero d]

/-- the constant `C` has the property (3.9), for two shifts of the noise and every set -/
def LipC (K : NoiseKernel d) (C : ℝ) : Prop := ∀ (α : ℝ) (m : ℕ) (T : Tgt d) (i : Fin 2) (f : Fld d) (A : Set (Space d)) (v v' : WhiteNoiseIndex d),
  |(pen α m T i (f + kf K v) A).toReal - (pen α m T i (f + kf K v') A).toReal| ≤ C * ‖v - v'‖

/-- **(3.9), for two shifts**, for every set `A` and without any condition on the scales. -/
theorem pen_lipschitz (K : NoiseKernel d) : ∃ C : ℝ, 0 < C ∧ LipC K C := by
  obtain ⟨C, hC, hS⟩ := exists_slice K
  have key : ∀ (α : ℝ) (m : ℕ) (T : Tgt d) (i : Fin 2) (f : Fld d) (A : Set (Space d)) (v v' : WhiteNoiseIndex d),
      (pen α m T i (f + kf K v) A).toReal ≤ (pen α m T i (f + kf K v') A).toReal + C * ‖v - v'‖ := by
    intro α m T i f A v v'
    obtain ⟨S, hSm, h, hI⟩ := hS m T i (v - v')
    refine toReal_pen_le_add (by positivity) (pen_le_add hSm (fun x hx hxJ l => ?_) hI)
    rw [incr_sub]; exact h x hx.2 hxJ l
  refine ⟨C, hC, fun α m T i f A v v' => ?_⟩
  have h1 := key α m T i f A v v'
  have h2 := key α m T i f A v' v
  rw [norm_sub_rev] at h2
  rw [abs_le]; constructor <;> linarith

/-- **`StC5`, (3.9)**: this is `Skel.StC5 d`. -/
theorem main : ∀ K : NoiseKernel d, ∃ C : ℝ, 0 < C ∧ ∀ (α : ℝ) (m : ℕ) (T : Tgt d) (i : Fin 2) (f : Fld d) (A : Set (Space d)), IsCompact A → ∀ (L : ℕ) (v : WhiteNoiseIndex d), BandL L v →
    |(pen α m T i (f + kf K v) A).toReal - (pen α m T i f A).toReal| ≤ C * ‖v‖ := by
  intro K
  obtain ⟨C, hC, h⟩ := pen_lipschitz K
  refine ⟨C, hC, fun α m T i f A _ L v _ => ?_⟩
  have h0 : kf K (0 : WhiteNoiseIndex d) = 0 := by
    funext j; ext x; simp [NonposCharge.Proofs.Mean.kf_apply]
  simpa [h0] using h α m T i f A v 0

omit [NeZero d] in
/-- the penalty part of the objective at the two states `x + v`, `x + v'` -/
theorem sum_exp_le {K : NoiseKernel d} {C : ℝ} (hC : LipC K C) (Q : Par d) (hl : 0 ≤ Q.lam) (x : St d) (A : Set (Space d)) (v v' : WhiteNoiseIndex d) (L L' : ℕ) :
    ∑ i : Fin 2, ENNReal.ofReal (Real.exp (Q.lam * (pen Q.al Q.m Q.T i (addSt K v L x).2 A).toReal)) ≤
      ENNReal.ofReal (Real.exp (C * Q.lam * ‖v - v'‖)) * ∑ i : Fin 2, ENNReal.ofReal (Real.exp (Q.lam * (pen Q.al Q.m Q.T i (addSt K v' L' x).2 A).toReal)) := by
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
  refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)
  have h := (abs_le.1 (hC Q.al Q.m Q.T i x.2 A v v')).2
  change Q.lam * (pen Q.al Q.m Q.T i (x.2 + kf K v) A).toReal ≤ C * Q.lam * ‖v - v'‖ + Q.lam * (pen Q.al Q.m Q.T i (x.2 + kf K v') A).toReal
  nlinarith [mul_le_mul_of_nonneg_left h hl]

/-! ### Extreme cases -/

/-- the empty set: both penalties are `m`, the difference is `0` -/
example (K : NoiseKernel d) (α : ℝ) (m : ℕ) (T : Tgt d) (i : Fin 2) (f : Fld d) (v : WhiteNoiseIndex d) :
    (pen α m T i (f + kf K v) ∅).toReal - (pen α m T i f ∅).toReal = 0 := by rw [pen_empty, pen_empty, sub_self]

/-- `m = 0`: both penalties are `0` -/
example (K : NoiseKernel d) (α : ℝ) (T : Tgt d) (i : Fin 2) (f : Fld d) (A : Set (Space d)) (v : WhiteNoiseIndex d) :
    (pen α 0 T i (f + kf K v) A).toReal - (pen α 0 T i f A).toReal = 0 := by
  have h : ∀ f : Fld d, pen α 0 T i f A = 0 := fun f => le_antisymm ((pen_le α 0 T i f A).trans_eq (by simp)) zero_le
  rw [h, h, sub_self]

end ChargeContinuity.C5
