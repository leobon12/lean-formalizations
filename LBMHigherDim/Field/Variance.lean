import LBMHigherDim.Field.Similarity
import GMCTilings.Field.RadialLaw

/-!
# The variance of the spherical-average increments (blueprint L1 and L4, Lemma 3.9; Remark L4.6′)

For a whole-space LGF `h` (any additive constant), every centre `x` and all `s, t ∈ ℝ` (`d ≥ 2`):
`Var(h_{e^{−t}}(x) − h_{e^{−s}}(x)) = φ_d(|t − s|)`, with `φ_d = PhiF d` in GMCTilings' coordinate form
`φ_d(τ) = τ + 2E_d − 2∫ F₁(e^{−τ}ϑ) dσ̄(ϑ)` (Remark L4.6′; the angle form of the paper is not needed in Lean).

* `variance_sphereAvg_exp_sub`: the identity with `PhiF d (t − s)` (signed);
* `PhiF_neg`: `φ_d(−τ) = φ_d(τ)` (`d ≥ 2`; from the symmetry of the variance);
* **`IsWholeSpaceLGF.variance_sphereAvg_exp_sub_abs`** (Lemma 3.9): the identity with `φ_d(|t − s|)`, every centre `x`;
* `PhiF_zero`, `PhiF_nonneg`, and for `d ≥ 3` the bounds `φ_d(τ) ≤ τ` (`τ ≥ 0`) and `|φ_d(τ) − φ_d(σ)| ≤ |τ − σ|`
  (Lemma L4.8(d), from GMCTilings' `PhiF_eq_phiMA` and `abs_phiMA_sub_le`).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology Set

namespace LBMHigherDim

open HigherDimLQGMetric GMCTilings
open HigherDimLFPP (Rd)

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {h : Ω → DistRd d}

/-- `Var(h_{e^{−a}}(x) − h_{e^{−b}}(x)) = φ_d(a − b)` (signed form). -/
theorem variance_sphereAvg_exp_sub (hd : 2 ≤ d) (hh : IsWholeSpaceLGF h P) (x : Rd d) (a b : ℝ) :
    Var[fun ω => sphereAvg (h ω) (Real.exp (-a)) x - sphereAvg (h ω) (Real.exp (-b)) x; P] = PhiF d (a - b) := by
  rw [hh.variance_sphereAvg_sub_eq hd (Real.exp_pos _) (Real.exp_pos _) x x]
  unfold PhiF
  have e1 : Real.log (Real.exp (-b) / Real.exp (-a)) = a - b := by
    rw [← Real.exp_sub, Real.log_exp]; ring
  rw [e1]
  congr 2
  refine integral_congr_ae (ae_of_all _ fun u => ?_)
  simp only [add_sub_cancel_left]
  rw [smul_smul, ← Real.exp_neg, ← Real.exp_add]
  congr 2
  ring_nf

theorem variance_sub_comm {X Y : Ω → ℝ} : Var[fun ω => X ω - Y ω; P] = Var[fun ω => Y ω - X ω; P] := by
  have : (fun ω => X ω - Y ω) = -(fun ω => Y ω - X ω) := by funext ω; simp
  rw [this, variance_neg]

/-- `φ_d` is even (`d ≥ 2`): both values are the same variance. -/
theorem PhiF_neg (hd : 2 ≤ d) (τ : ℝ) : PhiF d (-τ) = PhiF d τ := by
  obtain ⟨Ω, _, P, h, hP, hh⟩ := exists_isWholeSpaceLGF (d := d) (by omega)
  have e1 := variance_sphereAvg_exp_sub (P := P) hd hh 0 0 τ
  have e2 := variance_sphereAvg_exp_sub (P := P) hd hh 0 τ 0
  rw [variance_sub_comm] at e1
  rw [zero_sub] at e1
  rw [sub_zero] at e2
  rw [← e1, e2]

/-- **Lemma 3.9** (every centre, every whole-space LGF, `d ≥ 2`):
`Var(h_{e^{−t}}(x) − h_{e^{−s}}(x)) = φ_d(|t − s|)`. -/
theorem _root_.HigherDimLQGMetric.IsWholeSpaceLGF.variance_sphereAvg_exp_sub_abs (hd : 2 ≤ d)
    (hh : IsWholeSpaceLGF h P) (x : Rd d) (t s : ℝ) :
    Var[fun ω => sphereAvg (h ω) (Real.exp (-t)) x - sphereAvg (h ω) (Real.exp (-s)) x; P] = PhiF d |t - s| := by
  rw [variance_sphereAvg_exp_sub hd hh x t s]
  rcases le_total s t with hst | hst
  · rw [abs_of_nonneg (by linarith)]
  · rw [abs_of_nonpos (by linarith), neg_sub, ← PhiF_neg hd (s - t), neg_sub]

/-- Lemma 3.9 at `s = 0`: `E(h_{e^{−t}}(x) − h_1(x))² = φ_d(|t|)` (as a variance; the increment is centred). -/
theorem _root_.HigherDimLQGMetric.IsWholeSpaceLGF.variance_sphereAvg_exp_sub_one (hd : 2 ≤ d)
    (hh : IsWholeSpaceLGF h P) (x : Rd d) (t : ℝ) :
    Var[fun ω => sphereAvg (h ω) (Real.exp (-t)) x - sphereAvg (h ω) 1 x; P] = PhiF d |t| := by
  have := hh.variance_sphereAvg_exp_sub_abs hd x t 0
  rwa [neg_zero, Real.exp_zero, sub_zero] at this

/-- `φ_d(0) = 0`. -/
theorem PhiF_zero (hd : 2 ≤ d) : PhiF d 0 = 0 := by
  obtain ⟨Ω, _, P, h, hP, hh⟩ := exists_isWholeSpaceLGF (d := d) (by omega)
  have := variance_sphereAvg_exp_sub (P := P) hd hh 0 0 0
  rw [sub_self] at this
  rw [← this]
  have e : (fun ω => sphereAvg (h ω) (Real.exp (-0)) 0 - sphereAvg (h ω) (Real.exp (-0)) 0) = fun _ => (0 : ℝ) := by
    funext ω; ring
  rw [e]
  exact variance_zero P

/-- `φ_d ≥ 0` (a variance). -/
theorem PhiF_nonneg (hd : 2 ≤ d) (τ : ℝ) : 0 ≤ PhiF d τ := by
  obtain ⟨Ω, _, P, h, hP, hh⟩ := exists_isWholeSpaceLGF (d := d) (by omega)
  rw [← sub_zero τ, ← variance_sphereAvg_exp_sub (P := P) hd hh 0 τ 0]
  exact variance_nonneg _ _

/-- Lemma L4.8(d), `d ≥ 3`: `φ_d` is `1`-Lipschitz. -/
theorem abs_PhiF_sub_le (hd : 3 ≤ d) (τ σ : ℝ) : |PhiF d (|τ|) - PhiF d (|σ|)| ≤ |τ - σ| := by
  rw [PhiF_eq_phiMA hd (abs_nonneg τ), PhiF_eq_phiMA hd (abs_nonneg σ)]
  exact (abs_phiMA_sub_le hd _ _).trans (abs_abs_sub_abs_le_abs_sub τ σ)

/-- Lemma L4.8(d), `d ≥ 3`: `0 ≤ φ_d(τ) ≤ τ` for `τ ≥ 0`. -/
theorem PhiF_le_self (hd : 3 ≤ d) {τ : ℝ} (hτ : 0 ≤ τ) : PhiF d τ ≤ τ := by
  have h1 := abs_PhiF_sub_le hd τ 0
  rw [abs_zero, PhiF_zero (by omega), sub_zero, sub_zero, abs_of_nonneg hτ] at h1
  exact (le_abs_self _).trans h1

end LBMHigherDim
