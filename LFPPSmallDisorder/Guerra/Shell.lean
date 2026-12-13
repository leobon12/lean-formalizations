import LFPPSmallDisorder.Guerra.Finite
import LFPPSmallDisorder.Guerra.Cavity
import LFPPSmallDisorder.Parisi.Pointwise
import LFPPSmallDisorder.Profile.Mixture
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.Analysis.Matrix.Order

/-!
# U4 — the per-shell Guerra bound with explicit multiplier dependence

Packet P-LS-U4 of `planning/PACKETS-LS.md` (nodes `RU:U4`, `RU:U4#comparison-field`, `RU:U5`,
`RU:U7#per-shell` as restated in §2.2 (a); source BAK5 survey U4–U5, U7).

For points `u_i ∈ ℝ^{M×n}` in the shell `r ≤ |u|²/(Mn) < r + δ`, pairwise `η`-separated in the sup norm,
a PSD covariance with `C(u, v) ≥ Mn B̃(|u − v|²/(Mn))` and `C(u, u) ≤ Mn B̃(0)`, every `k`-level `ζ`
and every real multiplier `λ` with `W₀ = µ' + λ − d₁ > 0`:

  `E log Σ_i η^{Mn} e^{X_i − ⟨u_i, D u_i⟩/2} ≤ Mn [A^full_r(ζ, λ) + (|B̃'(−2)| + λ₊/2) δ + (µ' + 2t + λ₊) η²/24]`.

**Proof.** Three elementary steps around the two predecessor theorems.
* *Multiplier* (`lse_multiplier`): `λ|u|² ≤ Mn (λ r + λ₊ δ)` on the shell, so the weights
  `η^{Mn} e^{−⟨u, Du⟩/2}` are at most `e^{Mn(λr + λ₊δ)/2}` times `η^{Mn} e^{−⟨u, (D + λ)u⟩/2}`.
* *Guerra with the sharp remainder* (`guerra_shell`): `P_U3_guerra_finite` with the Gram levels
  `Γ_l = γ_l ⟨u_i, u_j⟩`, `γ₀ = c₀`, `γ_l = c_l − c_{l−1}` (so `Σ_{l' ≤ l} Γ_{l'} = c_l ⟨u_i, u_j⟩`),
  `D₀ = Mn (B̃(0) − c_k r)` and `ρ_l = Mn (ξ̄(0) − θ(q_l) − 2δ|B̃'(−2)|)`. The pair bound is two tangent
  lines of the convex `B̃` (`shell_pair`): `B̃(|u−v|²/(Mn)) ≥ ξ̄(R) − 2δ|B̃'(−2)|` on the shell
  (`2r − 2R ≥ −2δ ≥ −2`, `B̃'` nondecreasing and `≤ 0`), and `ξ̄(R) ≥ ξ̄(q_l) + c_l (R − q_l)`.
* *Cavity* (`cavity_shell`): `P_U5_cavity_cube` at `X = (µ' + λ + tL) ⊗ 1_n` on `Fin (M * n)`
  (`Xbig`); `X − d 1 = Xbig (µ' + λ − d)`, `log det Xbig w = Mn Γ(w)`, `tr Xbig(w)⁻¹ = Mn R(w)`,
  `tr Xbig w ≤ Mn (w + 2t)`; the hypothesis `hW` makes `X − d₁` positive definite.

The main proof is `P_U4_shell_bound_of` (U5's probe statement as a hypothesis); the headline
`P_U4_shell_bound` plugs in the landed `P_U5_cavity_cube`.
Helpers live in `LFPPSmallDisorder.U4`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Matrix
open scoped Kronecker

namespace LFPPSmallDisorder.U4

/-! ## Part A: tangent lines of a compact mixture -/

/-- `B̃'` is nondecreasing. -/
theorem deriv_monotone {Bt : ℝ → ℝ} (hBt : IsCompactMixture Bt) : Monotone (deriv Bt) := by
  apply monotone_of_deriv_nonneg
  · simpa [iteratedDeriv_one] using hBt.differentiable_iteratedDeriv 1
  · exact hBt.deriv_deriv_nonneg

/-- Tangent line of the convex `B̃` at `x`, valid on all of `ℝ`. -/
theorem tangent_le {Bt : ℝ → ℝ} (hBt : IsCompactMixture Bt) (x y : ℝ) :
    Bt x + deriv Bt x * (y - x) ≤ Bt y := by
  have hc := hBt.convexOn
  rcases lt_trichotomy x y with h | rfl | h
  · have := hc.deriv_le_slope (Set.mem_univ x) (Set.mem_univ y) h (hBt.differentiable x)
    rw [slope_def_field, le_div_iff₀ (sub_pos.2 h)] at this
    linarith
  · simp
  · have := hc.slope_le_deriv (Set.mem_univ y) (Set.mem_univ x) h (hBt.differentiable x)
    rw [slope_def_field, div_le_iff₀ (sub_pos.2 h)] at this
    linarith

/-- **The sharp remainder on the shell** (`RU:U4#comparison-field`). For `s_i, s_j ∈ [r, r + δ)`,
`δ ≤ 1`, and `R` with `s_i + s_j − 2R ≥ 0` (`R = ⟨u_i, u_j⟩/(Mn)`):
`B̃(s_i + s_j − 2R) ≥ ξ̄(0) − θ(Q) − 2δ|B̃'(−2)| + c(Q) R` for every `Q`. -/
theorem shell_pair {Bt : ℝ → ℝ} (hBt : IsCompactMixture Bt) {r δ si sj R Q : ℝ} (hδ : δ ≤ 1)
    (hi : r ≤ si ∧ si < r + δ) (hj : r ≤ sj ∧ sj < r + δ) (hR : 0 ≤ si + sj - 2 * R) :
    xiBar Bt r 0 - thetaLev Bt r Q - 2 * δ * |deriv Bt (-2)| + cLev Bt r Q * R
      ≤ Bt (si + sj - 2 * R) := by
  have h1 := tangent_le hBt (2 * r - 2 * R) (si + sj - 2 * R)
  have h2 := tangent_le hBt (2 * r - 2 * Q) (2 * r - 2 * R)
  have hdm : deriv Bt (-2) ≤ deriv Bt (2 * r - 2 * R) := deriv_monotone hBt (by linarith)
  have hd2 : deriv Bt (-2) ≤ 0 := hBt.deriv_nonpos _
  have he0 : 0 ≤ si + sj - 2 * r := by linarith
  have he1 : si + sj - 2 * r ≤ 2 * δ := by linarith
  have hprod : deriv Bt (-2) * (2 * δ) ≤ deriv Bt (2 * r - 2 * R) * (si + sj - 2 * r) := by
    nlinarith [mul_nonneg (sub_nonneg.2 hdm) he0, mul_nonneg (neg_nonneg.2 hd2) (sub_nonneg.2 he1)]
  rw [abs_of_nonpos hd2]
  simp only [thetaLev, xiBar, cLev]
  linarith

/-! ## Part B: configurations as vectors of `Fin (M * n)` coordinates -/

section Flat

variable {M n : ℕ}

/-- `v : Fin M → Fin n → ℝ` as a vector indexed by `Fin (M * n)`. -/
def flat (v : Fin M → Fin n → ℝ) : Fin (M * n) → ℝ :=
  fun p => v (finProdFinEquiv.symm p).1 (finProdFinEquiv.symm p).2

theorem flat_apply (v : Fin M → Fin n → ℝ) (a : Fin M) (c : Fin n) :
    flat v (finProdFinEquiv (a, c)) = v a c := by
  simp [flat]

theorem sum_finMul (f : Fin (M * n) → ℝ) : ∑ p, f p = ∑ a, ∑ c, f (finProdFinEquiv (a, c)) := by
  rw [← finProdFinEquiv.sum_comp, Fintype.sum_prod_type]

theorem flat_dot (u v : Fin M → Fin n → ℝ) : flat u ⬝ᵥ flat v = ∑ a, ∑ c, u a c * v a c := by
  rw [dotProduct, sum_finMul]
  simp only [flat_apply]

theorem sqCfg_eq_dot (v : Fin M → Fin n → ℝ) : sqCfg v = flat v ⬝ᵥ flat v := by
  rw [flat_dot]
  simp [sqCfg, sq]

theorem sqCfg_sub (u v : Fin M → Fin n → ℝ) :
    sqCfg (u - v) = sqCfg u + sqCfg v - 2 * (flat u ⬝ᵥ flat v) := by
  rw [flat_dot]
  have h : ∀ a c, (u - v) a c ^ 2 = u a c ^ 2 + v a c ^ 2 - 2 * (u a c * v a c) := fun a c => by
    simp only [Pi.sub_apply]; ring
  simp only [sqCfg, h, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.mul_sum]

theorem sqCfg_nonneg (v : Fin M → Fin n → ℝ) : 0 ≤ sqCfg v := by
  unfold sqCfg; positivity

end Flat

/-! ## Part C: the matrix `X = (w + tL) ⊗ 1_n` on `Fin (M * n)` -/

section Big

variable {M n : ℕ}

/-- `w + tL` on the `M`-cycle. -/
def Acyc (M : ℕ) (t w : ℝ) : Matrix (Fin M) (Fin M) ℝ :=
  w • (1 : Matrix (Fin M) (Fin M) ℝ) + t • cycleLap M

/-- `(w + tL) ⊗ 1_n`, reindexed by `Fin M × Fin n ≃ Fin (M * n)`. -/
def Xbig (M n : ℕ) (t w : ℝ) : Matrix (Fin (M * n)) (Fin (M * n)) ℝ :=
  Matrix.reindex finProdFinEquiv finProdFinEquiv (Acyc M t w ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℝ))

theorem Xbig_apply (t w : ℝ) (a a' : Fin M) (c c' : Fin n) :
    Xbig M n t w (finProdFinEquiv (a, c)) (finProdFinEquiv (a', c'))
      = Acyc M t w a a' * (1 : Matrix (Fin n) (Fin n) ℝ) c c' := by
  simp [Xbig]

theorem Xbig_sub (t w s : ℝ) :
    Xbig M n t w - s • (1 : Matrix (Fin (M * n)) (Fin (M * n)) ℝ) = Xbig M n t (w - s) := by
  ext p q
  obtain ⟨⟨a, c⟩, rfl⟩ := finProdFinEquiv.surjective p
  obtain ⟨⟨a', c'⟩, rfl⟩ := finProdFinEquiv.surjective q
  rw [Matrix.sub_apply, Xbig_apply, Xbig_apply, Matrix.smul_apply, Matrix.one_apply]
  simp only [Acyc, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
    EmbeddingLike.apply_eq_iff_eq, Prod.mk.injEq]
  by_cases ha : a = a' <;> by_cases hc : c = c' <;> simp [ha, hc]; ring

theorem det_Xbig (t w : ℝ) : (Xbig M n t w).det = (Acyc M t w).det ^ n := by
  rw [Xbig, Matrix.det_reindex_self, Matrix.det_kronecker, Matrix.det_one, one_pow, mul_one,
    Fintype.card_fin]

theorem log_det_Xbig (hM : 0 < M) (t w : ℝ) :
    Real.log (Xbig M n t w).det = (M * n : ℝ) * GamFn M t w := by
  rw [det_Xbig, Real.log_pow, GamFn, Acyc]
  have : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hM.ne'
  field_simp

theorem trace_reindex_fin (N : Matrix (Fin M × Fin n) (Fin M × Fin n) ℝ) :
    (Matrix.reindex finProdFinEquiv finProdFinEquiv N).trace = N.trace := by
  simp only [Matrix.trace, Matrix.diag, Matrix.reindex_apply, Matrix.submatrix_apply]
  exact finProdFinEquiv.symm.sum_comp (fun x => N x x)

theorem trace_inv_Xbig (hM : 0 < M) (t w : ℝ) :
    ((Xbig M n t w)⁻¹).trace = (M * n : ℝ) * Rres M t w := by
  rw [Xbig, Matrix.inv_reindex, Matrix.inv_kronecker, inv_one, trace_reindex_fin,
    Matrix.trace_kronecker, Matrix.trace_one, Fintype.card_fin, Rres, Acyc]
  have : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hM.ne'
  field_simp

theorem trace_cycleLap_le (M : ℕ) : (cycleLap M).trace ≤ 2 * M := by
  have h : ∀ i, cycleLap M i i ≤ 2 := fun i => by
    simp only [cycleLap, Matrix.of_apply, ite_true]
    split_ifs <;> norm_num
  calc (cycleLap M).trace = ∑ i, cycleLap M i i := rfl
    _ ≤ ∑ _i : Fin M, (2 : ℝ) := Finset.sum_le_sum fun i _ => h i
    _ = 2 * M := by simp [mul_comm]

theorem trace_Xbig_le {t : ℝ} (ht : 0 ≤ t) (w : ℝ) :
    (Xbig M n t w).trace ≤ (M * n : ℝ) * (w + 2 * t) := by
  rw [Xbig, trace_reindex_fin, Matrix.trace_kronecker, Matrix.trace_one, Fintype.card_fin, Acyc,
    Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin,
    smul_eq_mul, smul_eq_mul]
  have h1 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (trace_cycleLap_le M) ht)
    (Nat.cast_nonneg n : (0 : ℝ) ≤ n)
  nlinarith

theorem cycleLap_posSemidef (M : ℕ) : (cycleLap M).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (cycleLap_isHermitian M) fun x => ?_
  rw [star_trivial, cycleLap_quad]
  positivity

theorem Acyc_posDef {t w : ℝ} (ht : 0 ≤ t) (hw : 0 < w) : (Acyc M t w).PosDef :=
  (Matrix.PosDef.one.smul hw).add_posSemidef ((cycleLap_posSemidef M).smul ht)

theorem Xbig_posDef {t w : ℝ} (ht : 0 ≤ t) (hw : 0 < w) : (Xbig M n t w).PosDef := by
  have h := (Acyc_posDef (M := M) ht hw).kronecker (Matrix.PosDef.one (n := Fin n) (R := ℝ))
  rw [Xbig, Matrix.reindex_apply]
  exact h.submatrix finProdFinEquiv.symm.injective

theorem flat_quad_kron (A : Matrix (Fin M) (Fin M) ℝ) (v : Fin M → Fin n → ℝ) :
    flat v ⬝ᵥ (Matrix.reindex finProdFinEquiv finProdFinEquiv
        (A ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℝ))).mulVec (flat v)
      = ∑ c, (fun a => v a c) ⬝ᵥ A.mulVec (fun a => v a c) := by
  have hmv : ∀ a c, (Matrix.reindex finProdFinEquiv finProdFinEquiv
        (A ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℝ))).mulVec (flat v) (finProdFinEquiv (a, c))
      = A.mulVec (fun a' => v a' c) a := by
    intro a c
    simp only [Matrix.mulVec, dotProduct]
    rw [sum_finMul]
    refine Finset.sum_congr rfl fun a' _ => ?_
    simp [Matrix.one_apply, flat_apply]
  simp only [dotProduct]
  rw [sum_finMul]
  simp only [hmv, flat_apply]
  exact Finset.sum_comm

theorem Acyc_quad (t w : ℝ) (x : Fin M → ℝ) :
    x ⬝ᵥ (Acyc M t w).mulVec x = w * ∑ a, x a ^ 2 + t * ∑ a, (x (finRotate M a) - x a) ^ 2 := by
  rw [Acyc, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
    dotProduct_add, dotProduct_smul, dotProduct_smul, cycleLap_quad, smul_eq_mul, smul_eq_mul]
  congr 1
  · simp [dotProduct, sq]
  · congr 1
    exact Finset.sum_congr rfl fun a _ => by ring

theorem flat_quad (t w : ℝ) (v : Fin M → Fin n → ℝ) :
    flat v ⬝ᵥ (Xbig M n t w).mulVec (flat v)
      = w * sqCfg v + t * ∑ a, ∑ c, (v (finRotate M a) c - v a c) ^ 2 := by
  rw [Xbig, flat_quad_kron]
  simp only [Acyc_quad, Finset.sum_add_distrib, ← Finset.mul_sum, sqCfg]
  rw [Finset.sum_comm (f := fun c a => v a c ^ 2),
    Finset.sum_comm (f := fun c a => (v (finRotate M a) c - v a c) ^ 2)]

/-- `⟨u, (µ' + λ + tL) u⟩ = ⟨u, (µ' + tL) u⟩ + λ|u|²`. -/
theorem flat_quad_quadCyc (t μ' lam : ℝ) (v : Fin M → Fin n → ℝ) :
    flat v ⬝ᵥ (Xbig M n t (μ' + lam)).mulVec (flat v) = quadCyc M t μ' v + lam * sqCfg v := by
  rw [flat_quad, quadCyc]
  ring

end Big

/-- The Gram matrix of a family of vectors is PSD. -/
theorem gram_posSemidef {ι : Type} [Fintype ι] {N : ℕ} (u : ι → Fin N → ℝ) :
    (Matrix.of fun i j => u i ⬝ᵥ u j).PosSemidef := by
  have h := Matrix.posSemidef_conjTranspose_mul_self (Matrix.of fun (p : Fin N) (i : ι) => u i p)
  convert h using 1
  ext i j
  simp [Matrix.mul_apply, dotProduct]

/-! ## Part D: log-sum-exp under a change of weights; integrability -/

theorem lse_le_of_weights {ι : Type} [Fintype ι] [Nonempty ι] {w w' : ι → ℝ} (hw : ∀ i, 0 < w i)
    (hw' : ∀ i, 0 < w' i) {K : ℝ} (hle : ∀ i, w i ≤ Real.exp K * w' i) (x : EuclideanSpace ℝ ι) :
    logSumExpW w x ≤ K + logSumExpW w' x := by
  unfold logSumExpW
  have hpos : 0 < ∑ i, w i * Real.exp (x i) :=
    Finset.sum_pos (fun i _ => mul_pos (hw i) (Real.exp_pos _)) Finset.univ_nonempty
  have hpos' : 0 < ∑ i, w' i * Real.exp (x i) :=
    Finset.sum_pos (fun i _ => mul_pos (hw' i) (Real.exp_pos _)) Finset.univ_nonempty
  have hle' : ∑ i, w i * Real.exp (x i) ≤ Real.exp K * ∑ i, w' i * Real.exp (x i) := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => by
      rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right (hle i) (Real.exp_pos _).le
  calc Real.log (∑ i, w i * Real.exp (x i))
      ≤ Real.log (Real.exp K * ∑ i, w' i * Real.exp (x i)) := Real.log_le_log hpos hle'
    _ = K + Real.log (∑ i, w' i * Real.exp (x i)) := by
      rw [Real.log_mul (Real.exp_pos K).ne' hpos'.ne', Real.log_exp]

theorem integrable_lse {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι] {w : ι → ℝ}
    (hw : ∀ i, 0 < w i) (C : Matrix ι ι ℝ) :
    Integrable (fun x => logSumExpW w x) (multivariateGaussian 0 C) := by
  set i₀ := Classical.arbitrary ι
  have hcont : Continuous (fun x : EuclideanSpace ℝ ι => logSumExpW w x) := (U3.good_lse hw i₀).cont 0
  refine Integrable.mono' ((integrable_const (|Real.log (∑ i, w i)| + |Real.log (w i₀)|)).add
    (IsGaussian.integrable_id (μ := multivariateGaussian 0 C)).norm) hcont.aestronglyMeasurable
    (Filter.Eventually.of_forall fun y => ?_)
  rw [Real.norm_eq_abs]
  exact U3.abs_lse_le hw i₀ y

/-! ## Part E: the levels `γ_l` -/

/-- `γ₀ = c₀`, `γ_l = c_l − c_{l−1}` (`c_l = c(q_l)`), so that `Σ_{l' ≤ l} γ_{l'} = c_l`. -/
def gam (Bt : ℝ → ℝ) (r : ℝ) (q : ℕ → ℝ) (l : ℕ) : ℝ :=
  if l = 0 then cLev Bt r (q 0) else cLev Bt r (q l) - cLev Bt r (q (l - 1))

theorem gam_zero (Bt : ℝ → ℝ) (r : ℝ) (q : ℕ → ℝ) : gam Bt r q 0 = cLev Bt r (q 0) := by
  simp [gam]

theorem gam_sum_range (Bt : ℝ → ℝ) (r : ℝ) (q : ℕ → ℝ) (l : ℕ) :
    ∑ l' ∈ Finset.range (l + 1), gam Bt r q l' = cLev Bt r (q l) := by
  induction l with
  | zero => simp [gam]
  | succ l ih =>
    rw [Finset.sum_range_succ, ih]
    simp [gam]

theorem gam_dLev (Bt : ℝ → ℝ) (r : ℝ) (q mm : ℕ → ℝ) (k : ℕ) {l : ℕ} (hl : 1 ≤ l) :
    ∑ j ∈ Finset.Icc l k, mm j * gam Bt r q j = dLev k (fun l => cLev Bt r (q l)) mm l := by
  unfold dLev
  refine Finset.sum_congr rfl fun j hj => ?_
  have hj0 : j ≠ 0 := by rw [Finset.mem_Icc] at hj; omega
  simp [gam, hj0]

theorem cLev_nonneg {Bt : ℝ → ℝ} (hBt : IsCompactMixture Bt) (r Q : ℝ) : 0 ≤ cLev Bt r Q := by
  unfold cLev
  linarith [hBt.deriv_nonpos (2 * r - 2 * Q)]

theorem gam_nonneg {Bt : ℝ → ℝ} (hBt : IsCompactMixture Bt) {k : ℕ} {r : ℝ} {q mm : ℕ → ℝ}
    (hk : IsKLevel k r q mm) {l : ℕ} (hl : l ≤ k) : 0 ≤ gam Bt r q l := by
  unfold gam
  split_ifs with h0
  · exact cLev_nonneg hBt r (q 0)
  · exact sub_nonneg.2 (U6.cLev_mono hBt r (U6.klevel_q_mono hk (Nat.sub_le l 1) hl))

/-! ## Part F: the three steps -/

/-- **The multiplier** (`RU:U5`). On the shell `λ|u|² ≤ Mn (λr + λ₊δ)`, so the free energy with the
weights of `µ' + tL` is at most `Mn (λr + λ₊δ)/2` plus the free energy with the weights of
`µ' + λ + tL`. -/
theorem lse_multiplier {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι] {M n : ℕ} (hM : 0 < M)
    (hn : 0 < n) (t μ' : ℝ) (pt : ι → Fin M → Fin n → ℝ) {η r δ : ℝ} (hη : 0 < η)
    (hshell : ∀ i, r ≤ sqCfg (pt i) / (M * n) ∧ sqCfg (pt i) / (M * n) < r + δ)
    (C : Matrix ι ι ℝ) (lam : ℝ) :
    ∫ x, logSumExpW (fun i => η ^ (M * n) * Real.exp (-(quadCyc M t μ' (pt i)) / 2)) x
        ∂(multivariateGaussian 0 C)
      ≤ (M * n : ℝ) * (lam * r + max lam 0 * δ) / 2
        + ∫ x, logSumExpW (fun i => η ^ (M * n) *
            Real.exp (-(flat (pt i) ⬝ᵥ (Xbig M n t (μ' + lam)).mulVec (flat (pt i))) / 2)) x
            ∂(multivariateGaussian 0 C) := by
  have hMn : (0 : ℝ) < (M * n : ℝ) := by positivity
  set K : ℝ := (M * n : ℝ) * (lam * r + max lam 0 * δ) / 2 with hK
  have hw : ∀ i, 0 < η ^ (M * n) * Real.exp (-(quadCyc M t μ' (pt i)) / 2) := fun i => by
    positivity
  have hw' : ∀ i, 0 < η ^ (M * n) *
      Real.exp (-(flat (pt i) ⬝ᵥ (Xbig M n t (μ' + lam)).mulVec (flat (pt i))) / 2) := fun i => by
    positivity
  have hle : ∀ i, η ^ (M * n) * Real.exp (-(quadCyc M t μ' (pt i)) / 2)
      ≤ Real.exp K * (η ^ (M * n) *
          Real.exp (-(flat (pt i) ⬝ᵥ (Xbig M n t (μ' + lam)).mulVec (flat (pt i))) / 2)) := by
    intro i
    obtain ⟨h1, h2⟩ := hshell i
    have hx : lam * (sqCfg (pt i) / (M * n)) ≤ lam * r + max lam 0 * δ := by
      rcases le_or_gt 0 lam with hl | hl
      · rw [max_eq_left hl]
        nlinarith [mul_le_mul_of_nonneg_left h2.le hl]
      · rw [max_eq_right hl.le]
        nlinarith [mul_le_mul_of_nonpos_left h1 hl.le]
    have hs : lam * sqCfg (pt i) = (M * n : ℝ) * (lam * (sqCfg (pt i) / (M * n))) := by
      field_simp
    have key : lam * sqCfg (pt i) ≤ 2 * K := by
      rw [hs, hK]
      nlinarith [mul_le_mul_of_nonneg_left hx hMn.le]
    have e : Real.exp K * (η ^ (M * n) *
          Real.exp (-(quadCyc M t μ' (pt i) + lam * sqCfg (pt i)) / 2))
        = η ^ (M * n) * Real.exp (K + -(quadCyc M t μ' (pt i) + lam * sqCfg (pt i)) / 2) := by
      rw [Real.exp_add]; ring
    rw [flat_quad_quadCyc, e]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by linarith)) (by positivity)
  calc _ ≤ ∫ x, (K + logSumExpW (fun i => η ^ (M * n) *
            Real.exp (-(flat (pt i) ⬝ᵥ (Xbig M n t (μ' + lam)).mulVec (flat (pt i))) / 2)) x)
            ∂(multivariateGaussian 0 C) :=
        integral_mono (integrable_lse hw C) ((integrable_const _).add (integrable_lse hw' C))
          fun x => lse_le_of_weights hw hw' hle x
    _ = _ := by
      rw [integral_add (integrable_const _) (integrable_lse hw' C), integral_const]
      simp

/-- **Guerra's bound with the sharp remainder on the shell** (`RU:U4`, `RU:U4#comparison-field`):
`P_U3_guerra_finite` with the Gram levels `γ_l ⟨u_i, u_j⟩`, `D₀ = Mn (B̃(0) − c_k r)` and
`ρ_l = Mn (ξ̄(0) − θ(q_l) − 2δ|B̃'(−2)|)`. -/
theorem guerra_shell {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι] {M n : ℕ} (hM : 0 < M)
    (hn : 0 < n) {Bt : ℝ → ℝ} (hBt : IsCompactMixture Bt) (pt : ι → Fin M → Fin n → ℝ) {r δ : ℝ}
    (hδ : δ ≤ 1) (hshell : ∀ i, r ≤ sqCfg (pt i) / (M * n) ∧ sqCfg (pt i) / (M * n) < r + δ)
    (C : Matrix ι ι ℝ) (hC : C.PosSemidef)
    (hdom : ∀ i j, (M * n : ℝ) * Bt (sqCfg (pt i - pt j) / (M * n)) ≤ C i j)
    (hdiag : ∀ i, C i i ≤ (M * n : ℝ) * Bt 0)
    {k : ℕ} {q mm : ℕ → ℝ} (hk : IsKLevel k r q mm) (w : ι → ℝ) (hw : ∀ i, 0 < w i) :
    ∫ x, logSumExpW w x ∂(multivariateGaussian 0 C)
      ≤ nestList ((List.range (k + 1)).map fun l =>
            (mm l, gam Bt r q l • Matrix.of fun i j => flat (pt i) ⬝ᵥ flat (pt j))) (logSumExpW w) 0
        + (M * n : ℝ) * ((Bt 0 - Bt (2 * r) - cLev Bt r (q k) * r)
            + ∑ l ∈ Finset.range (k + 1), (mm (l + 1) - mm l) * thetaLev Bt r (q l)) / 2
        + (M * n : ℝ) * (|deriv Bt (-2)| * δ) := by
  have hMn : (0 : ℝ) < (M * n : ℝ) := by positivity
  have hGii : ∀ i, (Matrix.of fun i j => flat (pt i) ⬝ᵥ flat (pt j)) i i = sqCfg (pt i) :=
    fun i => by rw [Matrix.of_apply, sqCfg_eq_dot]
  have hΓsum : ∀ l i j, ∑ l' ∈ Finset.range (l + 1),
      (gam Bt r q l' • Matrix.of fun i j => flat (pt i) ⬝ᵥ flat (pt j)) i j
        = cLev Bt r (q l) * (Matrix.of fun i j => flat (pt i) ⬝ᵥ flat (pt j)) i j := by
    intro l i j
    simp only [Matrix.smul_apply, smul_eq_mul, ← Finset.sum_mul, gam_sum_range]
  have hdiag3 : ∀ i, C i i - ∑ l ∈ Finset.range (k + 1),
      (gam Bt r q l • Matrix.of fun i j => flat (pt i) ⬝ᵥ flat (pt j)) i i
        ≤ (M * n : ℝ) * (Bt 0 - cLev Bt r (q k) * r) := by
    intro i
    rw [hΓsum, hGii]
    have h1 := hdiag i
    have h2 : (M * n : ℝ) * r ≤ sqCfg (pt i) := by
      have := (hshell i).1
      rwa [le_div_iff₀ hMn, mul_comm] at this
    nlinarith [mul_le_mul_of_nonneg_left h2 (cLev_nonneg hBt r (q k))]
  have hpair3 : ∀ l, l ≤ k → ∀ i j,
      (M * n : ℝ) * (xiBar Bt r 0 - thetaLev Bt r (q l) - 2 * δ * |deriv Bt (-2)|)
        ≤ C i j - ∑ l' ∈ Finset.range (l + 1),
            (gam Bt r q l' • Matrix.of fun i j => flat (pt i) ⬝ᵥ flat (pt j)) i j := by
    intro l _ i j
    rw [hΓsum, Matrix.of_apply]
    have hd := hdom i j
    have harg : sqCfg (pt i - pt j) / (M * n) = sqCfg (pt i) / (M * n) + sqCfg (pt j) / (M * n)
        - 2 * ((flat (pt i) ⬝ᵥ flat (pt j)) / (M * n)) := by
      rw [sqCfg_sub]; field_simp
    rw [harg] at hd
    have hR : 0 ≤ sqCfg (pt i) / (M * n) + sqCfg (pt j) / (M * n)
        - 2 * ((flat (pt i) ⬝ᵥ flat (pt j)) / (M * n)) := by
      rw [← harg]; exact div_nonneg (sqCfg_nonneg _) hMn.le
    have key := shell_pair hBt (Q := q l) hδ (hshell i) (hshell j) hR
    have hGR : flat (pt i) ⬝ᵥ flat (pt j) = (M * n : ℝ) * ((flat (pt i) ⬝ᵥ flat (pt j)) / (M * n)) := by
      field_simp
    rw [hGR]
    nlinarith [mul_le_mul_of_nonneg_left key hMn.le]
  have h3 := P_U3_guerra_finite w hw C hC k mm
    (fun l => gam Bt r q l • Matrix.of fun i j => flat (pt i) ⬝ᵥ flat (pt j))
    (fun l hl => (gram_posSemidef _).smul (gam_nonneg hBt hk hl)) hk.2.2.2.1 hk.2.2.2.2.1
    hk.2.2.2.2.2.1 hk.2.2.2.2.2.2 ((M * n : ℝ) * (Bt 0 - cLev Bt r (q k) * r))
    (fun l => (M * n : ℝ) * (xiBar Bt r 0 - thetaLev Bt r (q l) - 2 * δ * |deriv Bt (-2)|))
    hdiag3 hpair3
  have htel : ∑ l ∈ Finset.range (k + 1), (mm (l + 1) - mm l) = 1 := by
    rw [Finset.sum_range_sub, hk.2.2.2.2.2.2, hk.2.2.2.1]; ring
  have hsplit : ∑ l ∈ Finset.range (k + 1), (mm (l + 1) - mm l) *
        ((M * n : ℝ) * (xiBar Bt r 0 - thetaLev Bt r (q l) - 2 * δ * |deriv Bt (-2)|))
      = (M * n : ℝ) * (xiBar Bt r 0 - 2 * δ * |deriv Bt (-2)|)
        - (M * n : ℝ) * ∑ l ∈ Finset.range (k + 1), (mm (l + 1) - mm l) * thetaLev Bt r (q l) := by
    have e : ∀ l, (mm (l + 1) - mm l) *
          ((M * n : ℝ) * (xiBar Bt r 0 - thetaLev Bt r (q l) - 2 * δ * |deriv Bt (-2)|))
        = (M * n : ℝ) * (xiBar Bt r 0 - 2 * δ * |deriv Bt (-2)|) * (mm (l + 1) - mm l)
          - (M * n : ℝ) * ((mm (l + 1) - mm l) * thetaLev Bt r (q l)) := fun l => by ring
    simp only [e, Finset.sum_sub_distrib, ← Finset.mul_sum, htel, mul_one]
  have hxi : xiBar Bt r 0 = Bt (2 * r) := by simp [xiBar]
  refine h3.trans (le_of_eq ?_)
  rw [add_assoc]
  congr 1
  rw [hsplit, hxi]
  ring

/-- **The cavity integral on the shell** (`RU:U7#per-shell`, point (2)): the value of
`P_U5_cavity_cube` at `X = (µ' + λ + tL) ⊗ 1_n` in the normalization of `Afull2`. -/
theorem cavity_shell {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι] {M n : ℕ} (hM : 0 < M)
    {Bt : ℝ → ℝ} {t μ' : ℝ} (ht : 0 ≤ t) (pt : ι → Fin M → Fin n → ℝ) {η r : ℝ}
    {k : ℕ} {q mm : ℕ → ℝ} (lam : ℝ)
    (h5 : nestList ((List.range (k + 1)).map fun l =>
          (mm l, gam Bt r q l • Matrix.of fun i j => flat (pt i) ⬝ᵥ flat (pt j)))
        (logSumExpW fun i => η ^ (M * n) *
          Real.exp (-(flat (pt i) ⬝ᵥ (Xbig M n t (μ' + lam)).mulVec (flat (pt i))) / 2)) 0
      ≤ (((M * n : ℕ) : ℝ) * Real.log (2 * Real.pi) - Real.log (Xbig M n t (μ' + lam)).det
          + ∑ l ∈ Finset.Icc 1 k, (mm l)⁻¹ *
              (Real.log (Xbig M n t (μ' + lam) - (∑ j ∈ Finset.Icc (l + 1) k, mm j * gam Bt r q j) •
                  (1 : Matrix (Fin (M * n)) (Fin (M * n)) ℝ)).det
                - Real.log (Xbig M n t (μ' + lam) - (∑ j ∈ Finset.Icc l k, mm j * gam Bt r q j) •
                  (1 : Matrix (Fin (M * n)) (Fin (M * n)) ℝ)).det)
          + gam Bt r q 0 * ((Xbig M n t (μ' + lam) - (∑ j ∈ Finset.Icc 1 k, mm j * gam Bt r q j) •
              (1 : Matrix (Fin (M * n)) (Fin (M * n)) ℝ))⁻¹).trace) / 2
        + (Xbig M n t (μ' + lam)).trace * η ^ 2 / 24) :
    nestList ((List.range (k + 1)).map fun l =>
          (mm l, gam Bt r q l • Matrix.of fun i j => flat (pt i) ⬝ᵥ flat (pt j)))
        (logSumExpW fun i => η ^ (M * n) *
          Real.exp (-(flat (pt i) ⬝ᵥ (Xbig M n t (μ' + lam)).mulVec (flat (pt i))) / 2)) 0
      ≤ (M * n : ℝ) * (Real.log (2 * Real.pi) - GamFn M t (μ' + lam)
          + ∑ l ∈ Finset.Icc 1 k, (mm l)⁻¹ *
              (GamFn M t (μ' + lam - dLev k (fun l => cLev Bt r (q l)) mm (l + 1))
                - GamFn M t (μ' + lam - dLev k (fun l => cLev Bt r (q l)) mm l))
          + cLev Bt r (q 0) * Rres M t (μ' + lam - dLev k (fun l => cLev Bt r (q l)) mm 1)) / 2
        + (M * n : ℝ) * ((μ' + 2 * t + max lam 0) * η ^ 2 / 24) := by
  refine h5.trans ?_
  have hsum : ∑ l ∈ Finset.Icc 1 k, (mm l)⁻¹ *
        (Real.log (Xbig M n t (μ' + lam) - (∑ j ∈ Finset.Icc (l + 1) k, mm j * gam Bt r q j) •
            (1 : Matrix (Fin (M * n)) (Fin (M * n)) ℝ)).det
          - Real.log (Xbig M n t (μ' + lam) - (∑ j ∈ Finset.Icc l k, mm j * gam Bt r q j) •
            (1 : Matrix (Fin (M * n)) (Fin (M * n)) ℝ)).det)
      = (M * n : ℝ) * ∑ l ∈ Finset.Icc 1 k, (mm l)⁻¹ *
          (GamFn M t (μ' + lam - dLev k (fun l => cLev Bt r (q l)) mm (l + 1))
            - GamFn M t (μ' + lam - dLev k (fun l => cLev Bt r (q l)) mm l)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun l hl => ?_
    have hl1 : 1 ≤ l := (Finset.mem_Icc.1 hl).1
    rw [gam_dLev Bt r q mm k hl1, gam_dLev Bt r q mm k (by omega : 1 ≤ l + 1), Xbig_sub, Xbig_sub,
      log_det_Xbig hM, log_det_Xbig hM]
    ring
  rw [hsum, gam_dLev Bt r q mm k le_rfl, Xbig_sub, trace_inv_Xbig hM, log_det_Xbig hM, gam_zero]
  have hMn : (0 : ℝ) ≤ (M * n : ℝ) := by positivity
  have htr : (Xbig M n t (μ' + lam)).trace ≤ (M * n : ℝ) * (μ' + 2 * t + max lam 0) := by
    have h1 := trace_Xbig_le (M := M) (n := n) ht (μ' + lam)
    nlinarith [mul_le_mul_of_nonneg_left (le_max_left lam 0) hMn]
  have hη2 : 0 ≤ η ^ 2 := sq_nonneg η
  have h2 := mul_le_mul_of_nonneg_right htr hη2
  push_cast
  nlinarith

end LFPPSmallDisorder.U4

namespace LFPPSmallDisorder

open LFPPSmallDisorder.U4

-- `hr`, `hδ0`, `hμ` are part of the frozen statement but are not needed for this upper bound
-- (`hshell` already forces `δ > 0`, and `hW` gives the positivity of every matrix used).
set_option linter.unusedVariables false in
/-- **U4, conditional form** (`P_U4_shell_bound` with `P_U5_cavity_cube`'s probe statement as the
hypothesis `hU5`). -/
theorem P_U4_shell_bound_of
    (hU5 : ∀ {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι] (D : ℕ) (pt : ι → Fin D → ℝ)
      {η : ℝ} (hη : 0 < η) (hsep : ∀ i j, i ≠ j → ∃ c, η ≤ |pt i c - pt j c|)
      (X : Matrix (Fin D) (Fin D) ℝ) (k : ℕ) (mm γ : ℕ → ℝ) (hγ : ∀ l, l ≤ k → 0 ≤ γ l)
      (hm0 : mm 0 = 0) (hmpos : ∀ l, 1 ≤ l → 0 < mm l) (hmm : ∀ l, l ≤ k → mm l ≤ mm (l + 1))
      (hm1 : mm (k + 1) = 1)
      (hX0 : (X - (∑ j ∈ Finset.Icc 1 k, mm j * γ j) • (1 : Matrix (Fin D) (Fin D) ℝ)).PosDef),
      nestList ((List.range (k + 1)).map fun l => (mm l, γ l • Matrix.of fun i j => pt i ⬝ᵥ pt j))
          (logSumExpW fun i => η ^ D * Real.exp (-(pt i ⬝ᵥ X.mulVec (pt i)) / 2)) 0
        ≤ (D * Real.log (2 * Real.pi) - Real.log X.det
            + ∑ l ∈ Finset.Icc 1 k, (mm l)⁻¹ *
                (Real.log (X - (∑ j ∈ Finset.Icc (l + 1) k, mm j * γ j) • (1 : Matrix (Fin D) (Fin D) ℝ)).det
                  - Real.log (X - (∑ j ∈ Finset.Icc l k, mm j * γ j) • (1 : Matrix (Fin D) (Fin D) ℝ)).det)
            + γ 0 * ((X - (∑ j ∈ Finset.Icc 1 k, mm j * γ j) • (1 : Matrix (Fin D) (Fin D) ℝ))⁻¹).trace) / 2
          + X.trace * η ^ 2 / 24)
    {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι] (M n : ℕ) (hM : 3 ≤ M) (hn : 1 ≤ n)
    (Bt : ℝ → ℝ) (hBt : IsCompactMixture Bt) {t μ' : ℝ} (ht : 0 < t) (hμ : 0 < μ')
    (pt : ι → Fin M → Fin n → ℝ) {η r δ : ℝ} (hη : 0 < η) (hr : 0 < r) (hδ0 : 0 < δ) (hδ : δ ≤ 1)
    (hsep : ∀ i j, i ≠ j → ∃ a c, η ≤ |pt i a c - pt j a c|)
    (hshell : ∀ i, r ≤ sqCfg (pt i) / (M * n) ∧ sqCfg (pt i) / (M * n) < r + δ)
    (C : Matrix ι ι ℝ) (hC : C.PosSemidef)
    (hdom : ∀ i j, (M * n : ℝ) * Bt (sqCfg (pt i - pt j) / (M * n)) ≤ C i j)
    (hdiag : ∀ i, C i i ≤ (M * n : ℝ) * Bt 0)
    (k : ℕ) (q mm : ℕ → ℝ) (hk : IsKLevel k r q mm) (lam : ℝ)
    (hW : 0 < μ' + lam - dLev k (fun l => cLev Bt r (q l)) mm 1) :
    ∫ x, logSumExpW (fun i => η ^ (M * n) * Real.exp (-(quadCyc M t μ' (pt i)) / 2)) x
        ∂(multivariateGaussian 0 C)
      ≤ (M * n : ℝ) * (Afull2 M t μ' Bt r k q mm lam / 2 + (|deriv Bt (-2)| + max lam 0 / 2) * δ
          + (μ' + 2 * t + max lam 0) * η ^ 2 / 24) := by
  have hM0 : 0 < M := by omega
  have hn0 : 0 < n := by omega
  have hA := lse_multiplier hM0 hn0 t μ' pt hη hshell C lam
  have hw' : ∀ i, 0 < η ^ (M * n) *
      Real.exp (-(flat (pt i) ⬝ᵥ (Xbig M n t (μ' + lam)).mulVec (flat (pt i))) / 2) := fun i => by
    positivity
  have hB := guerra_shell hM0 hn0 hBt pt hδ hshell C hC hdom hdiag hk _ hw'
  have hsep' : ∀ i j, i ≠ j → ∃ c, η ≤ |flat (pt i) c - flat (pt j) c| := by
    intro i j hij
    obtain ⟨a, c, h⟩ := hsep i j hij
    exact ⟨finProdFinEquiv (a, c), by rw [flat_apply, flat_apply]; exact h⟩
  have hX0 : (Xbig M n t (μ' + lam) - (∑ j ∈ Finset.Icc 1 k, mm j * gam Bt r q j) •
      (1 : Matrix (Fin (M * n)) (Fin (M * n)) ℝ)).PosDef := by
    rw [gam_dLev Bt r q mm k le_rfl, Xbig_sub]
    exact Xbig_posDef ht.le hW
  have h5 := hU5 (M * n) (fun i => flat (pt i)) hη hsep' (Xbig M n t (μ' + lam)) k mm (gam Bt r q)
    (fun l hl => gam_nonneg hBt hk hl) hk.2.2.2.1 hk.2.2.2.2.1 hk.2.2.2.2.2.1 hk.2.2.2.2.2.2 hX0
  have hC5 := cavity_shell hM0 ht.le pt lam h5
  unfold Afull2
  nlinarith

-- `hr`, `hδ0`, `hμ` are part of the frozen statement but are not needed for this upper bound.
set_option linter.unusedVariables false in
/-- **U4** (`RU:U4`, `RU:U4#comparison-field`, `RU:U5`, `RU:U7#per-shell` restated): the per-shell
Guerra bound with explicit multiplier dependence. For points in the shell `r ≤ |u|²/(Mn) < r + δ`
(`δ ≤ 1`), pairwise `η`-separated in the sup norm, a PSD covariance with
`C(u, v) ≥ Mn B̃(|u − v|²/(Mn))` and `C(u, u) ≤ Mn B̃(0)`, every `k`-level `ζ` and every real `λ`
with `W₀ > 0`:
`E log Σ η^{Mn} e^{X_u − ⟨u, Du⟩/2} ≤ Mn [A^full_r(ζ, λ) + (|B̃'(−2)| + λ₊/2) δ + (µ' + 2t + λ₊) η²/24]`.
No uniformity in `λ` is claimed. -/
theorem P_U4_shell_bound {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι] (M n : ℕ) (hM : 3 ≤ M) (hn : 1 ≤ n)
    (Bt : ℝ → ℝ) (hBt : IsCompactMixture Bt) {t μ' : ℝ} (ht : 0 < t) (hμ : 0 < μ')
    (pt : ι → Fin M → Fin n → ℝ) {η r δ : ℝ} (hη : 0 < η) (hr : 0 < r) (hδ0 : 0 < δ) (hδ : δ ≤ 1)
    (hsep : ∀ i j, i ≠ j → ∃ a c, η ≤ |pt i a c - pt j a c|)
    (hshell : ∀ i, r ≤ sqCfg (pt i) / (M * n) ∧ sqCfg (pt i) / (M * n) < r + δ)
    (C : Matrix ι ι ℝ) (hC : C.PosSemidef)
    (hdom : ∀ i j, (M * n : ℝ) * Bt (sqCfg (pt i - pt j) / (M * n)) ≤ C i j)
    (hdiag : ∀ i, C i i ≤ (M * n : ℝ) * Bt 0)
    (k : ℕ) (q mm : ℕ → ℝ) (hk : IsKLevel k r q mm) (lam : ℝ)
    (hW : 0 < μ' + lam - dLev k (fun l => cLev Bt r (q l)) mm 1) :
    ∫ x, logSumExpW (fun i => η ^ (M * n) * Real.exp (-(quadCyc M t μ' (pt i)) / 2)) x
        ∂(multivariateGaussian 0 C)
      ≤ (M * n : ℝ) * (Afull2 M t μ' Bt r k q mm lam / 2 + (|deriv Bt (-2)| + max lam 0 / 2) * δ
          + (μ' + 2 * t + max lam 0) * η ^ 2 / 24) :=
  P_U4_shell_bound_of P_U5_cavity_cube M n hM hn Bt hBt ht hμ pt hη hr hδ0 hδ hsep hshell C hC hdom
    hdiag k q mm hk lam hW

end LFPPSmallDisorder
