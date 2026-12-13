import LFPPSmallDisorder.Defs.Nodal
import LFPPSmallDisorder.Profile.Mixture
import LFPPSmallDisorder.S1.Split
import LFPPSmallDisorder.Profile.PSD
import HigherDimLFPP.Var.Basic
import HigherDimLFPP.Var.Scaling
import HigherDimLFPP.Var.Theorem11
import HigherDimLFPP.Var.PSD
import HigherDimLFPP.Var.Subadditive
import LQGDimension.Gaussian.MaxInequality
import LQGDimension.Gaussian.Basic
import LQGDimension.Gaussian.SudakovFernique
import LQGDimension.Section2.Subadditive
import Mathlib.MeasureTheory.Integral.IntervalIntegral.TrapezoidalRule
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# P5a — The smooth nodal model: SD (5.1)–(5.5)

Packet P-LS-P5a of `planning/PACKETS-LS.md` (source SD l. 867–939; LS-PROOFS-45 P45-5.0–5.1c).
Nodes `SD:eq5.1`, `SD:eq5.3`, `SD:eq5.4`, `SD:eq5.5#sf-comparison`, `SD:eq5.5#Z-value`,
`SD:eq5.5#compact-exhaustion`, `SD:eq5.5`.

Headline `P_P5a_Seps_le`: for `0 < ε < 1` there is `L` with, for all `m ≥ 1`, `n`, `0 < η < a`,
`S^ε_{n,m}(a) ≤ m^{1/3} (a - η)^{-1/3} A_{n,m+1} + L h²/12 · m 2ⁿ/(2η)` (`h = 2⁻ⁿ`), in `EReal`.

Proof, on each finite family `F` (the finite-family convention makes the exhaustion step of SD
l. 938–939 void):
* (5.3) `qfun_beps_le`: `q_{ε,m}(v) = 2m (B_ε(0) - B_ε(|v|²/m)) ≤ 2π √m |v|`, from the exact
  splitting `S1a_split` (packet S1a) at `z = v/√m`.
* (5.4) `nodal_trap`: the trapezoid estimate on every dyadic piece (Mathlib
  `trapezoidal_error_le`, one panel), with the second derivative of `t ↦ q(ℓ(t))` (`ℓ` affine)
  bounded by `12 c |ℓ'|²`, `c` a bound for `|B'|` and `s B''(s)` on `[0, ∞)` obtained from the
  compact-mixture representation of `B_ε` (packet U2). Here `L = 12 c` (SD: `L_ε = 4√(π/2)(ε⁻¹-1)`;
  any constant works since `L` is existential). No Hessian of `q` and no convexity is used.
* (5.5) `gEM_nodal_le`: Sudakov–Fernique (`LQGDimension.sudakovFernique`) against the
  independent sum `m^{1/4} G ⊕ Z` realised as `PiLp.single 0 (T₁ f) + PiLp.single 1 (T₂ f)`; the
  drift splits as `-aE = -(a-η)E - ηE` and a maximum of a sum is at most the sum of maxima
  (`LQGDimension.Subadd.vecEM_add_le`); the first block is (5.1) (`gblock_le`, from
  `HigherDimLFPP.Var.scaling25`), the second is `zblock_le`: `⟪w, x⟫ - ‖w‖²/(2t) ≤ (t/2)‖x‖²` and
  `E ‖x‖² = dim = m 2ⁿ`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory Filter Topology Set ProbabilityTheory
open scoped RealInnerProductSpace

namespace LFPPSmallDisorder

open HigherDimLFPP (Rd Vg energy gCov A)
open LQGDimension (gaussianExpectedMax vecExpectedMax PSDOn)

namespace P5a

theorem trap_one_le {ψ ψ1 ψ2 : ℝ → ℝ} {a b ζ : ℝ} (hab : a < b)
    (h1 : ∀ x, HasDerivAt ψ (ψ1 x) x) (h2 : ∀ x, HasDerivAt ψ1 (ψ2 x) x)
    (hζ : ∀ x, |ψ2 x| ≤ ζ) :
    (b - a) / 2 * (ψ a + ψ b) - ∫ x in a..b, ψ x ≤ (b - a) ^ 3 * ζ / 12 := by
  have hs : uIcc a b = Icc a b := uIcc_of_le hab.le
  have hU : UniqueDiffOn ℝ (Icc a b) := uniqueDiffOn_Icc hab
  have hd1 : EqOn (derivWithin ψ (uIcc a b)) ψ1 (uIcc a b) := by
    intro x hx
    rw [hs] at hx ⊢
    exact (h1 x).hasDerivWithinAt.derivWithin (hU x hx)
  have hdf : DifferentiableOn ℝ ψ (uIcc a b) := fun x _ =>
    (h1 x).differentiableAt.differentiableWithinAt
  have hψ1 : DifferentiableOn ℝ ψ1 (uIcc a b) := fun x _ =>
    (h2 x).differentiableAt.differentiableWithinAt
  have hddf : DifferentiableOn ℝ (derivWithin ψ (uIcc a b)) (uIcc a b) := hψ1.congr hd1
  have hfpp : ∀ x, |iteratedDerivWithin 2 ψ (uIcc a b) x| ≤ ζ := by
    intro x
    by_cases hx : x ∈ uIcc a b
    · have e : iteratedDerivWithin 2 ψ (uIcc a b) x = ψ2 x := by
        simp only [iteratedDerivWithin_succ', iteratedDerivWithin_zero]
        rw [derivWithin_congr hd1 (hd1 hx)]
        rw [hs] at hx ⊢
        exact (h2 x).hasDerivWithinAt.derivWithin (hU x hx)
      rw [e]; exact hζ x
    · rw [iteratedDerivWithin_succ, derivWithin_zero_of_notMem_closure
        (by rwa [hs, closure_Icc, ← hs]), abs_zero]
      exact (abs_nonneg _).trans (hζ x)
  have := trapezoidal_error_le hdf hddf hfpp one_pos
  rw [trapezoidal_error, trapezoidal_integral_one, abs_of_pos (sub_pos.2 hab)] at this
  have h' := (abs_le.1 this).2
  norm_num at h'
  linarith

/-- The second-derivative bound for `ψ(x) = 2m (B 0 - B(‖ℓ x‖²/m))`, `ℓ` affine. -/
theorem psi_deriv2 {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {B B1 B2 : ℝ → ℝ} (hB1 : ∀ s, HasDerivAt B (B1 s) s) (hB2 : ∀ s, HasDerivAt B1 (B2 s) s)
    {c : ℝ} (hc1 : ∀ s, 0 ≤ s → |B1 s| ≤ c) (hc2 : ∀ s, 0 ≤ s → 0 ≤ B2 s)
    (hc3 : ∀ s, 0 ≤ s → s * B2 s ≤ c) {m : ℝ} (hm : 0 < m) (β α : V) (κ d : ℝ) :
    let ℓ : ℝ → V := fun x => β + (κ * x - d) • α
    let ψ : ℝ → ℝ := fun x => 2 * m * (B 0 - B (‖ℓ x‖ ^ 2 / m))
    let ψ1 : ℝ → ℝ := fun x => -(2 * m) * (B1 (‖ℓ x‖ ^ 2 / m) * (2 * ⟪ℓ x, κ • α⟫ / m))
    let ψ2 : ℝ → ℝ := fun x => -(2 * m) * (B2 (‖ℓ x‖ ^ 2 / m) * (2 * ⟪ℓ x, κ • α⟫ / m) *
      (2 * ⟪ℓ x, κ • α⟫ / m) + B1 (‖ℓ x‖ ^ 2 / m) * (2 * ‖κ • α‖ ^ 2 / m))
    (∀ x, HasDerivAt ψ (ψ1 x) x) ∧ (∀ x, HasDerivAt ψ1 (ψ2 x) x) ∧
      ∀ x, |ψ2 x| ≤ 12 * c * ‖κ • α‖ ^ 2 := by
  intro ℓ ψ ψ1 ψ2
  have hℓ : ∀ x, HasDerivAt ℓ (κ • α) x := by
    intro x
    have := ((((hasDerivAt_id x).const_mul κ).sub_const d).smul_const α).const_add β
    exact this.congr_deriv (by simp)
  have hQ : ∀ x, HasDerivAt (fun x => ‖ℓ x‖ ^ 2 / m) (2 * ⟪ℓ x, κ • α⟫ / m) x :=
    fun x => ((hℓ x).norm_sq).div_const m
  have hI : ∀ x, HasDerivAt (fun x => 2 * ⟪ℓ x, κ • α⟫ / m) (2 * ‖κ • α‖ ^ 2 / m) x := by
    intro x
    have := (((hℓ x).inner ℝ (hasDerivAt_const x (κ • α))).const_mul 2).div_const m
    simpa [real_inner_self_eq_norm_sq] using this
  refine ⟨fun x => ?_, fun x => ?_, fun x => ?_⟩
  · have := (((hB1 (‖ℓ x‖ ^ 2 / m)).comp x (hQ x)).const_sub (B 0)).const_mul (2 * m)
    exact this.congr_deriv (by simp only [ψ1]; ring)
  · have := (((hB2 (‖ℓ x‖ ^ 2 / m)).comp x (hQ x)).mul (hI x)).const_mul (-(2 * m))
    exact this.congr_deriv (by simp only [ψ2, Function.comp_apply])
  · set A := ‖κ • α‖ ^ 2 with hA
    set I := ⟪ℓ x, κ • α⟫ with hIdef
    set N := ‖ℓ x‖ ^ 2 with hN
    have hA0 : 0 ≤ A := sq_nonneg _
    have hN0 : 0 ≤ N := sq_nonneg _
    have hQ0 : 0 ≤ N / m := div_nonneg hN0 hm.le
    have hIN : I ^ 2 ≤ N * A := by
      have := abs_real_inner_le_norm (ℓ x) (κ • α)
      have h2 : |I| ^ 2 ≤ (‖ℓ x‖ * ‖κ • α‖) ^ 2 :=
        pow_le_pow_left₀ (abs_nonneg _) this 2
      rw [sq_abs, mul_pow] at h2
      simpa [hN, hA] using h2
    have b1 := hc1 _ hQ0
    have b2 := hc2 _ hQ0
    have b3 := hc3 _ hQ0
    have e : ψ2 x = -(8 * (B2 (N / m) * I ^ 2) / m + 4 * B1 (N / m) * A) := by
      simp only [ψ2, ← hN, ← hIdef, ← hA]
      field_simp
      ring
    have k1 : 0 ≤ B2 (N / m) * I ^ 2 := mul_nonneg b2 (sq_nonneg _)
    have k2 : B2 (N / m) * I ^ 2 ≤ c * A * m := by
      have : B2 (N / m) * I ^ 2 ≤ B2 (N / m) * (N * A) := mul_le_mul_of_nonneg_left hIN b2
      have e2 : B2 (N / m) * (N * A) = (N / m * B2 (N / m)) * A * m := by
        field_simp
      rw [e2] at this
      have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right b3 hA0) hm.le
      linarith
    have k3 : 8 * (B2 (N / m) * I ^ 2) / m ≤ 8 * c * A := by
      rw [div_le_iff₀ hm]; nlinarith
    have k4 : 0 ≤ 8 * (B2 (N / m) * I ^ 2) / m := by positivity
    have k5 : |4 * B1 (N / m) * A| ≤ 4 * c * A := by
      rw [abs_mul, abs_mul]
      have := mul_le_mul_of_nonneg_right b1 hA0
      rw [abs_of_nonneg hA0]; norm_num; nlinarith [abs_nonneg (B1 (N / m))]
    rw [e, abs_le]
    constructor
    · have := (abs_le.1 k5).2; linarith
    · have := (abs_le.1 k5).1; linarith


/-- The nodal increment function `q(x) = 2m (B 0 - B(‖x‖²/m))`. -/
def qfun (B : ℝ → ℝ) (m : ℕ) (x : Rd m) : ℝ := 2 * m * (B 0 - B (‖x‖ ^ 2 / m))

/-- One dyadic piece: the trapezoid error of `q ∘ w` is at most `c 2⁻ⁿ ‖Δₖ w‖²`. -/
theorem piece_le {B B1 B2 : ℝ → ℝ} (hB1 : ∀ s, HasDerivAt B (B1 s) s)
    (hB2 : ∀ s, HasDerivAt B1 (B2 s) s)
    {c : ℝ} (hc1 : ∀ s, 0 ≤ s → |B1 s| ≤ c) (hc2 : ∀ s, 0 ≤ s → 0 ≤ B2 s)
    (hc3 : ∀ s, 0 ≤ s → s * B2 s ≤ c) {m n : ℕ} (hm : 1 ≤ m) {w : ℝ → Rd m}
    (hw : w ∈ Vg (Rd m) n) {k : ℕ} (hk : k < 2 ^ n) :
    (2 : ℝ)⁻¹ ^ n / 2 * (qfun B m (w ((k : ℝ) / 2 ^ n)) + qfun B m (w (((k : ℝ) + 1) / 2 ^ n)))
      - ∫ x in ((k : ℝ) / 2 ^ n)..(((k : ℝ) + 1) / 2 ^ n), qfun B m (w x)
      ≤ c * (2 : ℝ)⁻¹ ^ n * ‖w (((k : ℝ) + 1) / 2 ^ n) - w ((k : ℝ) / 2 ^ n)‖ ^ 2 := by
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  have hL : (0 : ℝ) < 2 ^ n := by positivity
  set a : ℝ := (k : ℝ) / 2 ^ n with ha
  set b : ℝ := ((k : ℝ) + 1) / 2 ^ n with hb
  set β : Rd m := w a with hβ
  set α : Rd m := w b - w a with hα
  obtain ⟨h1, h2, h3⟩ := psi_deriv2 hB1 hB2 hc1 hc2 hc3 hm0 β α ((2 : ℝ) ^ n) (k : ℝ)
  have hab : a < b := by rw [ha, hb]; gcongr; linarith
  have hba : b - a = (2 : ℝ)⁻¹ ^ n := by
    rw [ha, hb, inv_pow]; field_simp; ring
  have hpiece : ∀ x ∈ Icc a b, w x = β + ((2 : ℝ) ^ n * x - k) • α := fun x hx =>
    HigherDimLFPP.Var.Vg_piece hw hk hx
  have heq : EqOn (fun x => 2 * (m : ℝ) * (B 0 - B (‖β + ((2 : ℝ) ^ n * x - k) • α‖ ^ 2 / m)))
      (fun x => qfun B m (w x)) (uIcc a b) := by
    intro x hx
    rw [uIcc_of_le hab.le] at hx
    simp only [qfun, hpiece x hx]
  have hT := trap_one_le hab h1 h2 h3
  rw [intervalIntegral.integral_congr heq] at hT
  have ea : 2 * (m : ℝ) * (B 0 - B (‖β + ((2 : ℝ) ^ n * a - k) • α‖ ^ 2 / m)) =
      qfun B m (w a) := heq (left_mem_uIcc)
  have eb : 2 * (m : ℝ) * (B 0 - B (‖β + ((2 : ℝ) ^ n * b - k) • α‖ ^ 2 / m)) =
      qfun B m (w b) := heq (right_mem_uIcc)
  simp only at hT
  rw [ea, eb, hba] at hT
  have e2 : ((2 : ℝ)⁻¹ ^ n) ^ 3 * (12 * c * ‖(2 : ℝ) ^ n • α‖ ^ 2) / 12 =
      c * (2 : ℝ)⁻¹ ^ n * ‖α‖ ^ 2 := by
    rw [norm_smul, mul_pow, Real.norm_eq_abs, abs_of_pos hL, inv_pow]
    field_simp
  rw [e2] at hT
  exact hT


/-- Trapezoid bookkeeping: with `g 0 = g N = 0`, `∑_{k<N} (g k + g (k+1)) = 2 ∑_{0<j<N} g j`. -/
theorem sum_range_add_succ_eq {g : ℕ → ℝ} {N : ℕ} (hN : 1 ≤ N) (h0 : g 0 = 0) (hN0 : g N = 0) :
    ∑ k ∈ Finset.range N, (g k + g (k + 1)) = 2 * ∑ j ∈ Finset.Ioo (0 : ℕ) N, g j := by
  obtain ⟨M, rfl⟩ : ∃ M, N = M + 1 := ⟨N - 1, by omega⟩
  have hI : Finset.Ioo (0 : ℕ) (M + 1) = (Finset.range M).image (· + 1) := by
    ext j; simp only [Finset.mem_Ioo, Finset.mem_image, Finset.mem_range]
    constructor
    · intro h; exact ⟨j - 1, by omega, by omega⟩
    · rintro ⟨i, hi, rfl⟩; omega
  rw [hI, Finset.sum_image (fun i _ j _ h => by simpa using h), Finset.sum_add_distrib,
    Finset.sum_range_succ', Finset.sum_range_succ (fun k => g (k + 1)), h0, hN0]
  ring

theorem qfun_zero (B : ℝ → ℝ) (m : ℕ) : qfun B m 0 = 0 := by simp [qfun]

theorem continuous_qfun {B : ℝ → ℝ} (hB : Continuous B) (m : ℕ) : Continuous (qfun B m) := by
  unfold qfun; fun_prop

/-- All pieces: `h ∑_{0<j<2ⁿ} q(w(j h)) - ∫₀¹ q ∘ w ≤ c h ∑ₖ ‖Δₖ w‖²`. -/
theorem sum_pieces_le {B B1 B2 : ℝ → ℝ} (hB1 : ∀ s, HasDerivAt B (B1 s) s)
    (hB2 : ∀ s, HasDerivAt B1 (B2 s) s)
    {c : ℝ} (hc1 : ∀ s, 0 ≤ s → |B1 s| ≤ c) (hc2 : ∀ s, 0 ≤ s → 0 ≤ B2 s)
    (hc3 : ∀ s, 0 ≤ s → s * B2 s ≤ c) {m n : ℕ} (hm : 1 ≤ m) {w : ℝ → Rd m}
    (hw : w ∈ Vg (Rd m) n) :
    (2 : ℝ)⁻¹ ^ n * ∑ j ∈ Finset.Ioo (0 : ℕ) (2 ^ n), qfun B m (w ((j : ℝ) / 2 ^ n))
      - ∫ x in (0 : ℝ)..1, qfun B m (w x)
      ≤ c * (2 : ℝ)⁻¹ ^ n * ∑ k ∈ Finset.range (2 ^ n),
          ‖w (((k : ℝ) + 1) / 2 ^ n) - w ((k : ℝ) / 2 ^ n)‖ ^ 2 := by
  have hL : (0 : ℝ) < 2 ^ n := by positivity
  have hBc : Continuous B := continuous_iff_continuousAt.2 fun s => (hB1 s).continuousAt
  have hqc : Continuous fun x => qfun B m (w x) :=
    (continuous_qfun hBc m).comp (HigherDimLFPP.Var.Vg_continuous hw)
  set g : ℕ → ℝ := fun j => qfun B m (w ((j : ℝ) / 2 ^ n)) with hg
  have hg0 : g 0 = 0 := by simp [hg, hw.1, qfun_zero]
  have hgN : g (2 ^ n) = 0 := by
    simp only [hg]; push_cast; rw [div_self hL.ne', hw.2.1, qfun_zero]
  set a : ℕ → ℝ := fun k => (k : ℝ) / 2 ^ n with ha
  have hint : ∀ k < 2 ^ n, IntervalIntegrable (fun x => qfun B m (w x)) volume (a k) (a (k + 1)) :=
    fun k _ => hqc.intervalIntegrable _ _
  have h0 : a 0 = 0 := by simp [ha]
  have h1 : a (2 ^ n) = 1 := by simp [ha, hL.ne']
  have hsumI : ∫ x in (0 : ℝ)..1, qfun B m (w x) =
      ∑ k ∈ Finset.range (2 ^ n), ∫ x in ((k : ℝ) / 2 ^ n)..(((k : ℝ) + 1) / 2 ^ n), qfun B m (w x) := by
    have := intervalIntegral.sum_integral_adjacent_intervals hint
    rw [h0, h1] at this
    rw [← this]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [ha]; push_cast; rfl
  have htrap : (2 : ℝ)⁻¹ ^ n * ∑ j ∈ Finset.Ioo (0 : ℕ) (2 ^ n), g j =
      ∑ k ∈ Finset.range (2 ^ n), (2 : ℝ)⁻¹ ^ n / 2 *
        (qfun B m (w ((k : ℝ) / 2 ^ n)) + qfun B m (w (((k : ℝ) + 1) / 2 ^ n))) := by
    rw [← Finset.mul_sum]
    have := sum_range_add_succ_eq (g := g) (Nat.one_le_two_pow) hg0 hgN
    simp only [hg] at this ⊢
    push_cast at this
    rw [this]; ring
  simp only [hg] at htrap
  rw [htrap, hsumI, ← Finset.sum_sub_distrib, Finset.mul_sum]
  exact Finset.sum_le_sum fun k hk =>
    piece_le hB1 hB2 hc1 hc2 hc3 hm hw (Finset.mem_range.1 hk)


/-- Uniform constants of a compact mixture on `[0, ∞)`: `|B'| ≤ c` and `s B''(s) ≤ c`. -/
theorem mixture_consts {B : ℝ → ℝ} (hB : IsCompactMixture B) :
    ∃ c : ℝ, 0 < c ∧ (∀ s, 0 ≤ s → |iteratedDeriv 1 B s| ≤ c) ∧
      (∀ s, 0 ≤ s → s * iteratedDeriv 2 B s ≤ c) := by
  obtain ⟨ν, L, hfin, hsupp, hk⟩ := hB.exists_iteratedDeriv
  have hν : 0 ≤ ν.real univ := measureReal_nonneg
  refine ⟨|L| * ν.real univ + 1, by positivity, fun s hs => ?_, fun s hs => ?_⟩
  · rw [hk]
    have h := norm_integral_le_of_norm_le_const (μ := ν)
      (f := fun l => (-l) ^ 1 * Real.exp (-s * l)) (C := |L|) (by
        filter_upwards [mixMoment_ae_mem hsupp] with l hl
        rw [pow_one, norm_mul, norm_neg, Real.norm_eq_abs, Real.norm_eq_abs,
          abs_of_nonneg hl.1, abs_of_pos (Real.exp_pos _)]
        have : Real.exp (-s * l) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith [hl.1])
        calc l * Real.exp (-s * l) ≤ l * 1 := mul_le_mul_of_nonneg_left this hl.1
          _ ≤ |L| := by rw [mul_one]; exact hl.2.trans (le_abs_self L))
    rw [Real.norm_eq_abs] at h
    linarith
  · rw [hk, ← integral_const_mul]
    have h := norm_integral_le_of_norm_le_const (μ := ν)
      (f := fun l => s * ((-l) ^ 2 * Real.exp (-s * l))) (C := |L|) (by
        filter_upwards [mixMoment_ae_mem hsupp] with l hl
        have hx : s * l * Real.exp (-(s * l)) ≤ 1 := by
          have h1 := Real.add_one_le_exp (s * l)
          have h2 : Real.exp (s * l) * Real.exp (-(s * l)) = 1 := by
            rw [← Real.exp_add]; simp
          nlinarith [Real.exp_pos (-(s * l)), mul_nonneg hs hl.1]
        have e : s * ((-l) ^ 2 * Real.exp (-s * l)) = l * (s * l * Real.exp (-(s * l))) := by
          rw [neg_mul]; ring
        rw [e, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hl.1,
          abs_of_nonneg (mul_nonneg (mul_nonneg hs hl.1) (Real.exp_pos _).le)]
        calc l * (s * l * Real.exp (-(s * l))) ≤ l * 1 :=
              mul_le_mul_of_nonneg_left hx hl.1
          _ ≤ |L| := by rw [mul_one]; exact hl.2.trans (le_abs_self L))
    rw [Real.norm_eq_abs] at h
    linarith [le_abs_self (∫ l, s * ((-l) ^ 2 * Real.exp (-s * l)) ∂ν)]

/-- SD (5.3), first half: `q_{ε,m}(v) ≤ 2π √m |v|`. -/
theorem qfun_beps_le {ε : ℝ} (hε : ε ∈ Ioo (0 : ℝ) 1) {m : ℕ} (hm : 1 ≤ m) (x : Rd m) :
    qfun (Beps ε) m x ≤ 2 * Real.pi * Real.sqrt m * ‖x‖ := by
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  have hs : 0 < Real.sqrt m := Real.sqrt_pos.2 hm0
  set z : Rd m := (Real.sqrt m)⁻¹ • x with hz
  have hzn : ‖z‖ = ‖x‖ / Real.sqrt m := by
    rw [hz, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hs)]; ring
  have hzn2 : ‖z‖ ^ 2 = ‖x‖ ^ 2 / m := by
    rw [hzn, div_pow, Real.sq_sqrt hm0.le]
  have hsplit := S1a_split m hε.1 hε.2.le z
  have hD1 := S1a_D1_nonneg ‖z‖ ε
  have hD2 := S1a_D2_nonneg ‖z‖
  have hband : 2 * (Beps ε 0 - Beps ε (‖x‖ ^ 2 / m)) ≤ 2 * Real.pi * (‖x‖ / Real.sqrt m) := by
    have e0 : heatLineCov m ε 0 = Beps ε 0 := by simp [heatLineCov]
    have e1 : heatLineCov m ε z = Beps ε (‖x‖ ^ 2 / m) := by simp only [heatLineCov, hzn2]
    rw [e0, e1] at hsplit
    rw [← hzn]
    linarith
  have e : qfun (Beps ε) m x = (m : ℝ) * (2 * (Beps ε 0 - Beps ε (‖x‖ ^ 2 / m))) := by
    unfold qfun; ring
  rw [e]
  calc (m : ℝ) * (2 * (Beps ε 0 - Beps ε (‖x‖ ^ 2 / m)))
      ≤ (m : ℝ) * (2 * Real.pi * (‖x‖ / Real.sqrt m)) := mul_le_mul_of_nonneg_left hband hm0.le
    _ = 2 * Real.pi * ‖x‖ * ((m : ℝ) / Real.sqrt m) := by ring
    _ = 2 * Real.pi * Real.sqrt m * ‖x‖ := by rw [Real.div_sqrt]; ring

/-- SD (5.3)–(5.4) on the nodes of a dyadic path. -/
theorem nodal_trap {ε : ℝ} (hε : ε ∈ Ioo (0 : ℝ) 1) : ∃ c : ℝ, 0 < c ∧
    ∀ (m n : ℕ), 1 ≤ m → ∀ w : ℝ → Rd m, w ∈ Vg (Rd m) n →
      (2 : ℝ)⁻¹ ^ n * ∑ j ∈ Finset.Ioo (0 : ℕ) (2 ^ n), qfun (Beps ε) m (w ((j : ℝ) / 2 ^ n))
        ≤ 2 * Real.pi * Real.sqrt m * (∫ x in (0 : ℝ)..1, ‖w x‖)
          + c * (2 : ℝ)⁻¹ ^ n * ∑ k ∈ Finset.range (2 ^ n),
              ‖w (((k : ℝ) + 1) / 2 ^ n) - w ((k : ℝ) / 2 ^ n)‖ ^ 2 := by
  have hB := (P_U2_Beps_mixture hε).1
  obtain ⟨c, hc, hc1, hc3⟩ := mixture_consts hB
  refine ⟨c, hc, fun m n hm w hw => ?_⟩
  have hB1 : ∀ s, HasDerivAt (Beps ε) (iteratedDeriv 1 (Beps ε) s) s := by
    intro s; simpa using hB.hasDerivAt_iteratedDeriv 0 s
  have hB2 : ∀ s, HasDerivAt (iteratedDeriv 1 (Beps ε)) (iteratedDeriv 2 (Beps ε) s) s :=
    fun s => hB.hasDerivAt_iteratedDeriv 1 s
  have hS := sum_pieces_le hB1 hB2 hc1 (fun s _ => hB.iteratedDeriv_two_nonneg s) hc3 hm hw
  have hBc : Continuous (Beps ε) := hB.continuous
  have hwc := HigherDimLFPP.Var.Vg_continuous hw
  have hI : ∫ x in (0 : ℝ)..1, qfun (Beps ε) m (w x) ≤
      2 * Real.pi * Real.sqrt m * ∫ x in (0 : ℝ)..1, ‖w x‖ := by
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_mono_on zero_le_one
      (((continuous_qfun hBc m).comp hwc).intervalIntegrable _ _)
      ((continuous_const.mul hwc.norm).intervalIntegrable _ _)
      (fun x _ => qfun_beps_le hε hm (w x))
  linarith

/-- `E ‖x‖² = dim E` for the standard Gaussian vector of `E`. -/
theorem integral_norm_sq_stdGaussian (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] :
    Integrable (fun x : E => ‖x‖ ^ 2) (stdGaussian E) ∧
      ∫ x, ‖x‖ ^ 2 ∂stdGaussian E = Module.finrank ℝ E := by
  set b := stdOrthonormalBasis ℝ E
  have h : (fun x : E => ‖x‖ ^ 2) = fun x => ∑ i, ⟪b i, x⟫ ^ 2 := by
    funext x; rw [← b.sum_sq_norm_inner_right x]; simp [Real.norm_eq_abs, sq_abs]
  rw [h]
  refine ⟨integrable_finsetSum _ fun i _ => LQGDimension.GaussianMax.integrable_inner_sq (b i), ?_⟩
  rw [integral_finsetSum _ (fun i _ => LQGDimension.GaussianMax.integrable_inner_sq (b i))]
  simp [LQGDimension.GaussianMax.integral_inner_sq, b.orthonormal.1]

theorem finrank_slopeSpace (N m : ℕ) :
    Module.finrank ℝ (PiLp 2 (fun _ : Fin N => Rd m)) = N * m := by
  rw [(WithLp.linearEquiv 2 ℝ (Fin N → Rd m)).finrank_eq, Module.finrank_pi_fintype]
  simp [finrank_euclideanSpace]

/-- `⟪w, x⟫ - ‖w‖²/(2t) ≤ (t/2) ‖x‖²`. -/
theorem inner_sub_le {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] (w x : V)
    {t : ℝ} (ht : 0 < t) : ⟪w, x⟫ - ‖w‖ ^ 2 / (2 * t) ≤ t / 2 * ‖x‖ ^ 2 := by
  have h1 := real_inner_le_norm w x
  have h2 : ‖w‖ * ‖x‖ ≤ ‖w‖ ^ 2 / (2 * t) + t / 2 * ‖x‖ ^ 2 := by
    have e : ‖w‖ ^ 2 / (2 * t) + t / 2 * ‖x‖ ^ 2 =
        ((‖w‖ - t * ‖x‖) ^ 2 + 2 * t * (‖w‖ * ‖x‖)) / (2 * t) := by
      field_simp; ring
    rw [e, le_div_iff₀ (by positivity)]
    nlinarith [sq_nonneg (‖w‖ - t * ‖x‖)]
  linarith

/-- The slopes of a dyadic path, scaled by `r`: the Gram vector of the independent part `Z`. -/
def zvec (r : ℝ) (m n : ℕ) (f : ℝ → Rd m) : PiLp 2 (fun _ : Fin (2 ^ n) => Rd m) :=
  WithLp.toLp 2 (fun k => r • (f ((((k : ℕ) : ℝ) + 1) / 2 ^ n) - f (((k : ℕ) : ℝ) / 2 ^ n)))

theorem zvec_sub (r : ℝ) (m n : ℕ) (f g : ℝ → Rd m) :
    zvec r m n f - zvec r m n g = zvec r m n (f - g) := by
  unfold zvec
  rw [← WithLp.toLp_sub]
  congr 1
  funext k
  simp only [Pi.sub_apply, ← smul_sub]
  congr 1
  abel

theorem norm_zvec_sq (r : ℝ) (m n : ℕ) (f : ℝ → Rd m) :
    ‖zvec r m n f‖ ^ 2 = r ^ 2 * ∑ k ∈ Finset.range (2 ^ n),
      ‖f (((k : ℝ) + 1) / 2 ^ n) - f ((k : ℝ) / 2 ^ n)‖ ^ 2 := by
  unfold zvec
  rw [PiLp.norm_sq_eq_of_L2, Finset.mul_sum]
  simp only [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
  exact Fin.sum_univ_eq_sum_range
    (fun k : ℕ => r ^ 2 * ‖f (((k : ℝ) + 1) / 2 ^ n) - f ((k : ℝ) / 2 ^ n)‖ ^ 2) (2 ^ n)

/-- The `Z`-block: `E max_f {Z(f) - η E(f)} ≤ v m 2ⁿ/(2η)` with `v = c 4⁻ⁿ`. -/
theorem zblock_le {m n : ℕ} {c η : ℝ} (hc : 0 < c) (hη : 0 < η) (F : Finset (Vg (Rd m) n)) :
    vecExpectedMax F
        (fun f => zvec (Real.sqrt (c * (2 : ℝ)⁻¹ ^ n)) m n (f : ℝ → Rd m))
        (fun f => -(η * energy (f : ℝ → Rd m)))
      ≤ c * ((2 : ℝ)⁻¹ ^ n) ^ 2 * (m * 2 ^ n) / (2 * η) := by
  set h : ℝ := (2 : ℝ)⁻¹ ^ n with hh
  have hh0 : 0 < h := by positivity
  have hL : (0 : ℝ) < 2 ^ n := by positivity
  have h2n : (2 : ℝ) ^ n * h = 1 := by rw [hh, inv_pow, mul_inv_cancel₀ hL.ne']
  set t : ℝ := c * h ^ 2 / η with ht
  have ht0 : 0 < t := by positivity
  have hpt : ∀ x : PiLp 2 (fun _ : Fin (2 ^ n) => Rd m),
      (⨆ i : F, ⟪zvec (Real.sqrt (c * h)) m n ((i : Vg (Rd m) n) : ℝ → Rd m), x⟫ +
        -(η * energy (((i : Vg (Rd m) n)) : ℝ → Rd m))) ≤ t / 2 * ‖x‖ ^ 2 := by
    intro x
    rcases isEmpty_or_nonempty F with hF | hF
    · rw [Real.iSup_of_isEmpty]; positivity
    refine ciSup_le fun i => ?_
    have hE := HigherDimLFPP.Var.Vg_energy (i : Vg (Rd m) n).2
    have hN := norm_zvec_sq (Real.sqrt (c * h)) m n (((i : Vg (Rd m) n)) : ℝ → Rd m)
    rw [Real.sq_sqrt (by positivity)] at hN
    have key : η * energy (((i : Vg (Rd m) n)) : ℝ → Rd m) =
        ‖zvec (Real.sqrt (c * h)) m n (((i : Vg (Rd m) n)) : ℝ → Rd m)‖ ^ 2 / (2 * t) := by
      have h2n' : (2 : ℝ) ^ n = h⁻¹ := by rw [hh, inv_pow, inv_inv]
      generalize (∑ k ∈ Finset.range (2 ^ n), ‖((i : Vg (Rd m) n) : ℝ → Rd m) (((k : ℝ) + 1) / 2 ^ n) -
        ((i : Vg (Rd m) n) : ℝ → Rd m) ((k : ℝ) / 2 ^ n)‖ ^ 2) = S at hE hN
      rw [hE, hN, ht, h2n']
      field_simp
    have := inner_sub_le (zvec (Real.sqrt (c * h)) m n (((i : Vg (Rd m) n)) : ℝ → Rd m)) x ht0
    linarith
  obtain ⟨hint2, hval⟩ := integral_norm_sq_stdGaussian (PiLp 2 (fun _ : Fin (2 ^ n) => Rd m))
  have hI := LQGDimension.integrable_iSup_inner_add F
    (fun f => zvec (Real.sqrt (c * h)) m n (f : ℝ → Rd m)) (fun f => -(η * energy (f : ℝ → Rd m)))
  have step := integral_mono hI (hint2.const_mul (t / 2)) hpt
  have hfin : ∫ x, t / 2 * ‖x‖ ^ 2 ∂stdGaussian (PiLp 2 (fun _ : Fin (2 ^ n) => Rd m)) =
      c * h ^ 2 * (m * 2 ^ n) / (2 * η) := by
    rw [integral_const_mul, hval, finrank_slopeSpace, ht]
    push_cast
    field_simp
  rw [hfin] at step
  exact step


/-! ## The `G`-block: SD (5.1) on finite families -/

/-- SD (5.1) on a finite family: `E max {m^{1/4} G - b E} ≤ m^{1/3} b^{-1/3} A_{n,m+1}`. -/
theorem gblock_le {m : ℕ} (hm : 1 ≤ m) (n : ℕ) {b : ℝ} (hb : 0 < b) (F : Finset (Vg (Rd m) n)) :
    gaussianExpectedMax F (fun f g => ((m : ℝ) ^ (1 / 4 : ℝ)) ^ 2 * gCov (f : ℝ → Rd m) g)
        (fun f => -(b * energy (f : ℝ → Rd m))) ≤
      (m : ℝ) ^ (1 / 3 : ℝ) * b ^ (-(1 / 3) : ℝ) * (A n (m + 1)).toReal := by
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  have ha : 0 < (m : ℝ) ^ (1 / 4 : ℝ) := Real.rpow_pos_of_pos hm0 _
  have h := HigherDimLFPP.Var.scaling25 (E := Rd m) n ha hb
  have hle := le_iSup (fun F : Finset (Vg (Rd m) n) => ((gaussianExpectedMax F
    (fun f g => ((m : ℝ) ^ (1 / 4 : ℝ)) ^ 2 * gCov (f : ℝ → Rd m) g)
    (fun f => -(b * energy (f : ℝ → Rd m))) : ℝ) : EReal)) F
  rw [h] at hle
  have hA : HigherDimLFPP.Ag (Rd m) n ≠ ⊤ := HigherDimLFPP.Var.A_ne_top (d := m + 1) (by omega) n
  rw [← HigherDimLFPP.Var.Ag_eq_coe_toReal hA, ← EReal.coe_mul, EReal.coe_le_coe_iff] at hle
  have hc : ((m : ℝ) ^ (1 / 4 : ℝ)) ^ (4 / 3 : ℝ) * b ^ (-1 / 3 : ℝ) =
      (m : ℝ) ^ (1 / 3 : ℝ) * b ^ (-(1 / 3) : ℝ) := by
    rw [← Real.rpow_mul hm0.le]; norm_num
  rw [hc] at hle
  exact hle


/-! ## SD (5.5) on a finite family -/

/-- The canonical distance of the nodal field: `h ∑_{0<j<2ⁿ} q_{ε,m}(f(jh) - g(jh))`. -/
theorem nodalCov_dist (m n : ℕ) (ε : ℝ) (f g : ℝ → Rd m) :
    nodalCov m n ε f f + nodalCov m n ε g g - 2 * nodalCov m n ε f g =
      (2 : ℝ)⁻¹ ^ n * ∑ j ∈ Finset.Ioo (0 : ℕ) (2 ^ n),
        qfun (Beps ε) m ((f - g) ((j : ℝ) / 2 ^ n)) := by
  unfold nodalCov qfun
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [sub_self, norm_zero, Pi.sub_apply, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, zero_div]
  ring

/-- SD (5.5) for one finite family (Sudakov–Fernique against `m^{1/4} G ⊕ Z`, split of the
penalty `a = (a - η) + η`, (5.1) for the first block, AM–GM for the second). -/
theorem gEM_nodal_le {ε : ℝ} (hε : ε ∈ Ioo (0 : ℝ) 1) {c : ℝ} (hc : 0 < c)
    (htrap : ∀ (m n : ℕ), 1 ≤ m → ∀ w : ℝ → Rd m, w ∈ Vg (Rd m) n →
      (2 : ℝ)⁻¹ ^ n * ∑ j ∈ Finset.Ioo (0 : ℕ) (2 ^ n), qfun (Beps ε) m (w ((j : ℝ) / 2 ^ n))
        ≤ 2 * Real.pi * Real.sqrt m * (∫ x in (0 : ℝ)..1, ‖w x‖)
          + c * (2 : ℝ)⁻¹ ^ n * ∑ k ∈ Finset.range (2 ^ n),
              ‖w (((k : ℝ) + 1) / 2 ^ n) - w ((k : ℝ) / 2 ^ n)‖ ^ 2)
    {m n : ℕ} (hm : 1 ≤ m) {a η : ℝ} (hη : 0 < η) (hηa : η < a) (F : Finset (Vg (Rd m) n)) :
    gaussianExpectedMax F (fun f g => nodalCov m n ε (f : ℝ → Rd m) g)
        (fun f => -(a * energy (f : ℝ → Rd m))) ≤
      (m : ℝ) ^ (1 / 3 : ℝ) * (a - η) ^ (-(1 / 3) : ℝ) * (A n (m + 1)).toReal
        + c * ((2 : ℝ)⁻¹ ^ n) ^ 2 * (m * 2 ^ n) / (2 * η) := by
  classical
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  set s : ℝ := (m : ℝ) ^ (1 / 4 : ℝ) with hs
  have hs2 : s ^ 2 = Real.sqrt m := by
    rw [hs, ← Real.rpow_natCast, ← Real.rpow_mul hm0.le, Real.sqrt_eq_rpow]; norm_num
  have hPSD₁ : PSDOn F (fun f g : Vg (Rd m) n => s ^ 2 * gCov (f : ℝ → Rd m) g) :=
    HigherDimLFPP.Var.psdOn_const_mul (HigherDimLFPP.Var.gCov_psdOn_Vg n F) (sq_nonneg s)
  have hPSD₂ : PSDOn F (fun f g : Vg (Rd m) n =>
      ⟪zvec (Real.sqrt (c * (2 : ℝ)⁻¹ ^ n)) m n (f : ℝ → Rd m),
        zvec (Real.sqrt (c * (2 : ℝ)⁻¹ ^ n)) m n (g : ℝ → Rd m)⟫) :=
    LQGDimension.posSemidef_gramOn F (fun f => zvec (Real.sqrt (c * (2 : ℝ)⁻¹ ^ n)) m n (f : ℝ → Rd m))
  obtain ⟨T₁, hT₁⟩ := LQGDimension.exists_gram_of_psdOn F _ hPSD₁
  obtain ⟨T₂, hT₂⟩ := LQGDimension.exists_gram_of_psdOn F _ hPSD₂
  obtain ⟨v, hv⟩ := LQGDimension.exists_gram_of_psdOn F
    (fun f g : Vg (Rd m) n => nodalCov m n ε (f : ℝ → Rd m) g)
    (nodalCov_psdOn m n hε F (fun f : Vg (Rd m) n => (f : ℝ → Rd m)))
  let W₁ : Vg (Rd m) n → PiLp 2 (fun _ : Fin 2 => EuclideanSpace ℝ F) :=
    fun f => PiLp.single 2 0 (T₁ f)
  let W₂ : Vg (Rd m) n → PiLp 2 (fun _ : Fin 2 => EuclideanSpace ℝ F) :=
    fun f => PiLp.single 2 1 (T₂ f)
  have step1 : gaussianExpectedMax F (fun f g => nodalCov m n ε (f : ℝ → Rd m) g)
      (fun f => -(a * energy (f : ℝ → Rd m))) =
      vecExpectedMax F v (fun f => -(a * energy (f : ℝ → Rd m))) := by
    rw [← LQGDimension.gaussianExpectedMax_gram_eq_vecExpectedMax]
    exact LQGDimension.gaussianExpectedMax_congr F _ (fun i hi j hj => (hv i hi j hj).symm)
  have step2 : vecExpectedMax F v (fun f => -(a * energy (f : ℝ → Rd m))) ≤
      vecExpectedMax F (fun f => W₁ f + W₂ f) (fun f => -(a * energy (f : ℝ → Rd m))) := by
    refine LQGDimension.sudakovFernique _ (EuclideanSpace ℝ F)
      (PiLp 2 (fun _ : Fin 2 => EuclideanSpace ℝ F)) F v _ _ fun i hi j hj => ?_
    rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)]
    have h1 : ‖v i - v j‖ ^ 2 = nodalCov m n ε (i : ℝ → Rd m) i + nodalCov m n ε (j : ℝ → Rd m) j
        - 2 * nodalCov m n ε (i : ℝ → Rd m) j := by
      rw [norm_sub_sq_real, ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
        hv i hi i hi, hv j hj j hj, hv i hi j hj]; ring
    have hW : ‖(W₁ i + W₂ i) - (W₁ j + W₂ j)‖ ^ 2 = ‖T₁ i - T₁ j‖ ^ 2 + ‖T₂ i - T₂ j‖ ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
      simp [W₁, W₂]
    have hT1 : ‖T₁ i - T₁ j‖ ^ 2 =
        s ^ 2 * (2 * Real.pi * ∫ x in (0 : ℝ)..1, ‖(i : ℝ → Rd m) x - (j : ℝ → Rd m) x‖) := by
      rw [norm_sub_sq_real, ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
        hT₁ i hi i hi, hT₁ j hj j hj, hT₁ i hi j hj,
        ← HigherDimLFPP.Var.gCov_dist_formula (HigherDimLFPP.Var.Vg_continuous i.2)
          (HigherDimLFPP.Var.Vg_continuous j.2)]
      ring
    have hT2 : ‖T₂ i - T₂ j‖ ^ 2 =
        ‖zvec (Real.sqrt (c * (2 : ℝ)⁻¹ ^ n)) m n (i : ℝ → Rd m) -
          zvec (Real.sqrt (c * (2 : ℝ)⁻¹ ^ n)) m n (j : ℝ → Rd m)‖ ^ 2 := by
      rw [norm_sub_sq_real, norm_sub_sq_real, ← real_inner_self_eq_norm_sq,
        ← real_inner_self_eq_norm_sq, hT₂ i hi i hi, hT₂ j hj j hj, hT₂ i hi j hj,
        real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]
    beta_reduce
    rw [h1, hW, hT1, hT2, zvec_sub, norm_zvec_sq, Real.sq_sqrt (by positivity), nodalCov_dist, hs2]
    have := htrap m n hm _ (HigherDimLFPP.Var.sub_mem_Vg i.2 j.2)
    simp only [Pi.sub_apply] at this ⊢
    linarith
  have step3 : vecExpectedMax F (fun f => W₁ f + W₂ f) (fun f => -(a * energy (f : ℝ → Rd m))) ≤
      vecExpectedMax F W₁ (fun f => -((a - η) * energy (f : ℝ → Rd m))) +
        vecExpectedMax F W₂ (fun f => -(η * energy (f : ℝ → Rd m))) := by
    rw [HigherDimLFPP.Var.vecEM_congr_drift F _
      (b' := fun f => -((a - η) * energy (f : ℝ → Rd m)) + -(η * energy (f : ℝ → Rd m)))
      (fun f _ => by ring)]
    exact LQGDimension.Subadd.vecEM_add_le LQGDimension.maxIntegrable F W₁ W₂ _ _
  have step4 : vecExpectedMax F W₁ (fun f => -((a - η) * energy (f : ℝ → Rd m))) ≤
      (m : ℝ) ^ (1 / 3 : ℝ) * (a - η) ^ (-(1 / 3) : ℝ) * (A n (m + 1)).toReal := by
    have e : vecExpectedMax F W₁ (fun f => -((a - η) * energy (f : ℝ → Rd m))) =
        gaussianExpectedMax F (fun f g : Vg (Rd m) n => s ^ 2 * gCov (f : ℝ → Rd m) g)
          (fun f => -((a - η) * energy (f : ℝ → Rd m))) := by
      rw [← LQGDimension.gaussianExpectedMax_gram_eq_vecExpectedMax]
      refine LQGDimension.gaussianExpectedMax_congr F _ (fun i hi j hj => ?_)
      simp only [W₁]
      rw [LQGDimension.Subadd.inner_single_single, hT₁ i hi j hj]
    rw [e]
    exact gblock_le hm n (by linarith) F
  have step5 : vecExpectedMax F W₂ (fun f => -(η * energy (f : ℝ → Rd m))) ≤
      c * ((2 : ℝ)⁻¹ ^ n) ^ 2 * (m * 2 ^ n) / (2 * η) := by
    have e : vecExpectedMax F W₂ (fun f => -(η * energy (f : ℝ → Rd m))) =
        vecExpectedMax F (fun f => zvec (Real.sqrt (c * (2 : ℝ)⁻¹ ^ n)) m n (f : ℝ → Rd m))
          (fun f => -(η * energy (f : ℝ → Rd m))) :=
      LQGDimension.vecExpectedMax_eq_of_gram_eq F _ _ _ (fun i hi j hj => by
        simp only [W₂]; rw [LQGDimension.Subadd.inner_single_single, hT₂ i hi j hj])
    rw [e]
    exact zblock_le hc hη F
  rw [step1]
  linarith [step2, step3, step4, step5]

end P5a

/-- **P5a** (SD (5.1), nodal model, (5.3)–(5.5)). -/
theorem P_P5a_Seps_le {ε : ℝ} (hε : ε ∈ Ioo (0 : ℝ) 1) : ∃ L : ℝ, ∀ (m n : ℕ), 1 ≤ m → ∀ a η : ℝ, 0 < η → η < a →
    Seps m n ε a ≤ (((m : ℝ) ^ (1 / 3 : ℝ) * (a - η) ^ (-(1 / 3) : ℝ) * (A n (m + 1)).toReal
      + L * ((2 : ℝ)⁻¹ ^ n) ^ 2 / 12 * (m * 2 ^ n) / (2 * η) : ℝ) : EReal) := by
  obtain ⟨c, hc, htrap⟩ := P5a.nodal_trap hε
  refine ⟨12 * c, fun m n hm a η hη hηa => ?_⟩
  refine iSup_le fun F => ?_
  rw [EReal.coe_le_coe_iff]
  have h := P5a.gEM_nodal_le hε hc htrap hm hη hηa F
  have e : 12 * c * ((2 : ℝ)⁻¹ ^ n) ^ 2 / 12 * (m * 2 ^ n) / (2 * η) =
      c * ((2 : ℝ)⁻¹ ^ n) ^ 2 * (m * 2 ^ n) / (2 * η) := by ring
  rw [e]
  exact h

end LFPPSmallDisorder
