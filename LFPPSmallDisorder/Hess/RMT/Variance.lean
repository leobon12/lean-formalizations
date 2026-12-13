import LFPPSmallDisorder.Hess.RMT.Stein
import LQGMetric.Papers.DDDF.L23Gauss

/-!
# H5a / HR3 — the variance of the block traces (`HESS:RM3`)

Packet P-LS-H5a (ruling LS14) of `planning/PACKETS-LS.md` (LS-HESS §5 RM3, §9 HR3; blueprint `blueprint/LS-HESS.md`
§5.1). With `g_j(ζ) = blockTrace (resolvGOE m M σ t z ζ) j` (`Im z > 0`, `ζ ∼ stdCoord (Fin M × Fin m × Fin m)`):

* **RM3** `variance_blockTrace_le`: `Var[Re g_j] + Var[Im g_j] ≤ 4σ²/(m² Im z⁴)` (LS-HESS HR3, the H5a | H5b interface).
* `integral_norm_blockTrace_sub_sq_le`: the same bound for `E|g_j − E g_j|²` (complex form), and
  `integral_norm_blockTrace_sub_le`: `E|g_j − E g_j| ≤ 2|σ|/(m Im z²)`.

Proof (blueprint RM3). By the resolvent identity `g_j(ζ) − g_j(ζ') = m⁻¹ tr(P_j G Δ G') = m⁻¹ tr((G' P_j G) Δ)` with
`Δ = A(ζ) − A(ζ')` and `P_j = blockProj j`; trace Cauchy–Schwarz and the Frobenius bounds of `G`, `G'` give
`|g_j(ζ) − g_j(ζ')|² ≤ m⁻² (m/Im z⁴) ‖Δ‖_F²` and `‖Δ‖_F² ≤ (2σ²/m) |ζ − ζ'|²` (`frobSq_blockA_sub_le`), so `Re g_j`, `Im g_j`
are `|σ|√2/(m Im z²)`-Lipschitz (`norm_blockTrace_sub_sq_le`). The host Gaussian Poincaré bound
`LQGMetric.GaussConc.variance_le_of_lipschitz` (on `stdGaussian (EuclideanSpace ℝ κ)`) is transferred to `stdCoord κ` by
`stdCoord_eq_map_ofLp` (from Mathlib's `map_pi_eq_stdGaussian`): `variance_stdCoord_le_of_lipschitz`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

open Matrix MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal

namespace LFPPSmallDisorder

/-! ### `stdCoord` as the image of `stdGaussian`, and the Poincaré bound -/

theorem stdCoord_eq_map_ofLp (κ : Type) [Fintype κ] :
    stdCoord κ = (stdGaussian (EuclideanSpace ℝ κ)).map WithLp.ofLp := by
  rw [← map_pi_eq_stdGaussian, Measure.map_map (by fun_prop) (by fun_prop)]
  have : (WithLp.ofLp ∘ WithLp.toLp 2 : (κ → ℝ) → κ → ℝ) = id := by
    funext x; rfl
  rw [this, Measure.map_id]
  rfl

/-- **Gaussian Poincaré bound on `stdCoord`**: `Var F ≤ L²` if `F` is `L`-Lipschitz for the Euclidean metric. -/
theorem variance_stdCoord_le_of_lipschitz {κ : Type} [Fintype κ] {F : (κ → ℝ) → ℝ} {L : ℝ≥0}
    (hF : LipschitzWith L fun x : EuclideanSpace ℝ κ => F (WithLp.ofLp x)) (hFc : Continuous F) :
    Var[F; stdCoord κ] ≤ (L : ℝ) ^ 2 := by
  rw [stdCoord_eq_map_ofLp, variance_map hFc.aemeasurable (by fun_prop)]
  exact LQGMetric.GaussConc.variance_le_of_lipschitz hF

section Block

variable {m M : ℕ}

/-! ### The site projector and the Frobenius increment of `A` -/

/-- The diagonal projector `P_j` onto the site-`j` coordinates. -/
def blockProj (j : Fin M) : Matrix (Fin M × Fin m) (Fin M × Fin m) ℂ :=
  Matrix.diagonal fun x => if x.1 = j then 1 else 0

theorem trace_blockProj_mul (j : Fin M) (X : Matrix (Fin M × Fin m) (Fin M × Fin m) ℂ) :
    (blockProj j * X).trace = ∑ b, X (j, b) (j, b) := by
  rw [blockProj, trace, Fintype.sum_prod_type, Finset.sum_eq_single j]
  · simp [diagonal_mul]
  · intro j' _ hj'
    simp [diagonal_mul, hj']
  · simp

theorem frobSq_blockProj (j : Fin M) : frobSq (blockProj (m := m) j) = m := by
  unfold frobSq blockProj
  have : ∀ x : Fin M × Fin m, ∑ y, ‖(diagonal fun x : Fin M × Fin m =>
      if x.1 = j then (1 : ℂ) else 0) x y‖ ^ 2 = if x.1 = j then 1 else 0 := by
    intro x
    rw [Finset.sum_eq_single x]
    · by_cases h : x.1 = j <;> simp [h]
    · intro y _ hy; simp [diagonal_apply_ne _ (Ne.symm hy)]
    · simp
  rw [Finset.sum_congr rfl fun x _ => this x, Fintype.sum_prod_type, Finset.sum_eq_single j]
  · simp
  · intro j' _ hj'; simp [hj']
  · simp

theorem add_sq_le_two_mul (a b : ℝ) : (a + b) ^ 2 ≤ 2 * a ^ 2 + 2 * b ^ 2 := by
  nlinarith [sq_nonneg (a - b)]

/-- `‖A(ζ) − A(ζ')‖_F² ≤ (2σ²/m) |ζ − ζ'|²`. -/
theorem frobSq_blockA_sub_le (σ t : ℝ) (ζ ζ' : Fin M × Fin m × Fin m → ℝ) :
    frobSq ((blockA m M σ t (goeBlocks m M ζ) - blockA m M σ t (goeBlocks m M ζ')).map
      ((↑) : ℝ → ℂ)) ≤ 2 * σ ^ 2 / m * ∑ k, (ζ k - ζ' k) ^ 2 := by
  rcases Nat.eq_zero_or_pos m with hm | hm
  · subst hm; simp [frobSq]
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  set d : Fin M × Fin m × Fin m → ℝ := fun k => ζ k - ζ' k with hd
  have hentry : ∀ x y : Fin M × Fin m,
      ‖((blockA m M σ t (goeBlocks m M ζ) - blockA m M σ t (goeBlocks m M ζ')).map
        ((↑) : ℝ → ℂ)) x y‖ ^ 2 =
      if x.1 = y.1 then σ ^ 2 * (d (x.1, x.2, y.2) + d (x.1, y.2, x.2)) ^ 2 / (2 * m) else 0 := by
    intro x y
    simp only [Matrix.map_apply, Matrix.sub_apply, blockA, goeBlocks, of_apply, Complex.norm_real,
      Real.norm_eq_abs, sq_abs, hd]
    have h2m : (0 : ℝ) ≤ 2 * m := by positivity
    split_ifs with h1 h2 h2
    · rw [show σ * ((ζ (x.1, x.2, y.2) + ζ (x.1, y.2, x.2)) / Real.sqrt (2 * m)) -
          t * cycleLap M x.1 y.1 - (σ * ((ζ' (x.1, x.2, y.2) + ζ' (x.1, y.2, x.2)) /
            Real.sqrt (2 * m)) - t * cycleLap M x.1 y.1) =
          σ * (ζ (x.1, x.2, y.2) - ζ' (x.1, x.2, y.2) + (ζ (x.1, y.2, x.2) - ζ' (x.1, y.2, x.2))) /
            Real.sqrt (2 * m) by ring, div_pow, mul_pow, Real.sq_sqrt h2m]
    · rw [show σ * ((ζ (x.1, x.2, y.2) + ζ (x.1, y.2, x.2)) / Real.sqrt (2 * m)) - 0 -
          (σ * ((ζ' (x.1, x.2, y.2) + ζ' (x.1, y.2, x.2)) / Real.sqrt (2 * m)) - 0) =
          σ * (ζ (x.1, x.2, y.2) - ζ' (x.1, x.2, y.2) + (ζ (x.1, y.2, x.2) - ζ' (x.1, y.2, x.2))) /
            Real.sqrt (2 * m) by ring, div_pow, mul_pow, Real.sq_sqrt h2m]
    · simp
    · simp
  have hrow : ∀ x : Fin M × Fin m, ∑ y, ‖((blockA m M σ t (goeBlocks m M ζ) -
      blockA m M σ t (goeBlocks m M ζ')).map ((↑) : ℝ → ℂ)) x y‖ ^ 2 =
      ∑ b, σ ^ 2 * (d (x.1, x.2, b) + d (x.1, b, x.2)) ^ 2 / (2 * m) := by
    intro x
    simp_rw [hentry]
    rw [Fintype.sum_prod_type, Finset.sum_eq_single x.1]
    · simp
    · intro j' _ hj'
      simp [Ne.symm hj']
    · simp
  unfold frobSq
  rw [Finset.sum_congr rfl fun x _ => hrow x]
  have hS1 : ∑ x : Fin M × Fin m, ∑ b, d (x.1, x.2, b) ^ 2 = ∑ k, d k ^ 2 := by
    rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Fintype.sum_prod_type]
  have hS2 : ∑ x : Fin M × Fin m, ∑ b, d (x.1, b, x.2) ^ 2 = ∑ k, d k ^ 2 := by
    rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Fintype.sum_prod_type, Finset.sum_comm]
  calc ∑ x : Fin M × Fin m, ∑ b, σ ^ 2 * (d (x.1, x.2, b) + d (x.1, b, x.2)) ^ 2 / (2 * m)
      ≤ ∑ x : Fin M × Fin m, ∑ b, σ ^ 2 / m * (d (x.1, x.2, b) ^ 2 + d (x.1, b, x.2) ^ 2) := by
        refine Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun b _ => ?_
        have h := add_sq_le_two_mul (d (x.1, x.2, b)) (d (x.1, b, x.2))
        rw [div_le_iff₀ (by positivity)]
        have hσ : 0 ≤ σ ^ 2 := sq_nonneg σ
        calc σ ^ 2 * (d (x.1, x.2, b) + d (x.1, b, x.2)) ^ 2
            ≤ σ ^ 2 * (2 * d (x.1, x.2, b) ^ 2 + 2 * d (x.1, b, x.2) ^ 2) :=
              mul_le_mul_of_nonneg_left h hσ
          _ = σ ^ 2 / m * (d (x.1, x.2, b) ^ 2 + d (x.1, b, x.2) ^ 2) * (2 * m) := by
              field_simp
    _ = σ ^ 2 / m * (∑ x : Fin M × Fin m, ∑ b, d (x.1, x.2, b) ^ 2 +
          ∑ x : Fin M × Fin m, ∑ b, d (x.1, b, x.2) ^ 2) := by
        rw [mul_add, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun b _ => ?_
        ring
    _ = 2 * σ ^ 2 / m * ∑ k, (ζ k - ζ' k) ^ 2 := by
        rw [hS1, hS2]; ring

/-- `|g_j(ζ) − g_j(ζ')|² ≤ 2σ²/(m² Im z⁴) · |ζ − ζ'|²`. -/
theorem norm_blockTrace_sub_sq_le (σ t : ℝ) {z : ℂ} (hz : 0 < z.im)
    (ζ ζ' : Fin M × Fin m × Fin m → ℝ) (j : Fin M) :
    ‖blockTrace (resolvGOE m M σ t z ζ) j - blockTrace (resolvGOE m M σ t z ζ') j‖ ^ 2 ≤
      2 * σ ^ 2 / (m ^ 2 * z.im ^ 4) * ∑ k, (ζ k - ζ' k) ^ 2 := by
  rcases Nat.eq_zero_or_pos m with hm | hm
  · subst hm; simp [blockTrace]
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  set A := blockA m M σ t (goeBlocks m M ζ)
  set A' := blockA m M σ t (goeBlocks m M ζ')
  have hA : A.IsHermitian := blockA_goeBlocks_isHermitian σ t ζ
  have hA' : A'.IsHermitian := blockA_goeBlocks_isHermitian σ t ζ'
  set Δ := (A - A').map ((↑) : ℝ → ℂ)
  set P := blockProj (m := m) j
  have htr : blockTrace (resolvGOE m M σ t z ζ) j - blockTrace (resolvGOE m M σ t z ζ') j =
      (m : ℂ)⁻¹ * ((resolv A' z * (P * resolv A z)) * Δ).trace := by
    rw [blockTrace, blockTrace, ← mul_sub, ← Finset.sum_sub_distrib]
    congr 1
    have e1 : ∑ b, (resolvGOE m M σ t z ζ (j, b) (j, b) - resolvGOE m M σ t z ζ' (j, b) (j, b)) =
        (P * (resolv A z - resolv A' z)).trace := by
      rw [trace_blockProj_mul]; rfl
    rw [e1, resolv_sub_resolv hA hA' hz, ← Matrix.mul_assoc, ← Matrix.mul_assoc, trace_mul_comm,
      ← Matrix.mul_assoc, ← Matrix.mul_assoc]
  have hF1 := sq_im_mul_frobSq_resolv_mul_le hA' hz (P * resolv A z)
  have hF2 := sq_im_mul_frobSq_mul_resolv_le hA hz P
  rw [frobSq_blockProj] at hF2
  have hη : 0 < z.im ^ 2 := by positivity
  have hF : frobSq (resolv A' z * (P * resolv A z)) ≤ m / z.im ^ 4 := by
    rw [le_div_iff₀ (by positivity)]
    have h0 := frobSq_nonneg (P * resolv A z)
    nlinarith
  have hΔ := frobSq_blockA_sub_le σ t ζ ζ'
  have hCS := norm_trace_mul_sq_le (resolv A' z * (P * resolv A z)) Δ
  rw [htr, norm_mul, mul_pow, norm_inv, Complex.norm_natCast]
  have hS : 0 ≤ ∑ k, (ζ k - ζ' k) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  calc ((m : ℝ)⁻¹) ^ 2 * ‖((resolv A' z * (P * resolv A z)) * Δ).trace‖ ^ 2
      ≤ ((m : ℝ)⁻¹) ^ 2 * (frobSq (resolv A' z * (P * resolv A z)) * frobSq Δ) :=
        mul_le_mul_of_nonneg_left hCS (by positivity)
    _ ≤ ((m : ℝ)⁻¹) ^ 2 * ((m / z.im ^ 4) * (2 * σ ^ 2 / m * ∑ k, (ζ k - ζ' k) ^ 2)) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        exact mul_le_mul hF hΔ (frobSq_nonneg _) (by positivity)
    _ = 2 * σ ^ 2 / (m ^ 2 * z.im ^ 4) * ∑ k, (ζ k - ζ' k) ^ 2 := by
        field_simp

/-- The Lipschitz constant `|σ| √2 / (m Im z²)` of `Re g_j` and `Im g_j`. -/
theorem norm_blockTrace_sub_le (σ t : ℝ) {z : ℂ} (hz : 0 < z.im)
    (x x' : EuclideanSpace ℝ (Fin M × Fin m × Fin m)) (j : Fin M) :
    ‖blockTrace (resolvGOE m M σ t z (WithLp.ofLp x)) j -
        blockTrace (resolvGOE m M σ t z (WithLp.ofLp x')) j‖ ≤
      |σ| * Real.sqrt 2 / (m * z.im ^ 2) * dist x x' := by
  have h := norm_blockTrace_sub_sq_le σ t hz (WithLp.ofLp x) (WithLp.ofLp x') j
  have hK : (|σ| * Real.sqrt 2 / (m * z.im ^ 2)) ^ 2 = 2 * σ ^ 2 / (m ^ 2 * z.im ^ 4) := by
    rw [div_pow, mul_pow, mul_pow, sq_abs, Real.sq_sqrt (by norm_num)]; ring
  have hd : dist x x' ^ 2 = ∑ k, (WithLp.ofLp x k - WithLp.ofLp x' k) ^ 2 := by
    rw [EuclideanSpace.dist_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Real.dist_eq, sq_abs]
  rw [← hK, ← hd, ← mul_pow] at h
  have h0 : 0 ≤ |σ| * Real.sqrt 2 / (m * z.im ^ 2) * dist x x' := by positivity
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) h0 two_ne_zero).mp h


theorem lipschitzConst_sq (σ : ℝ) (m : ℕ) (η : ℝ) :
    (|σ| * Real.sqrt 2 / (m * η ^ 2)) ^ 2 = 2 * σ ^ 2 / (m ^ 2 * η ^ 4) := by
  rw [div_pow, mul_pow, mul_pow, sq_abs, Real.sq_sqrt (by norm_num)]; ring

theorem lipschitzWith_re_blockTrace (σ t : ℝ) {z : ℂ} (hz : 0 < z.im) (j : Fin M) :
    LipschitzWith (Real.toNNReal (|σ| * Real.sqrt 2 / (m * z.im ^ 2)))
      (fun x : EuclideanSpace ℝ (Fin M × Fin m × Fin m) =>
        (blockTrace (resolvGOE m M σ t z (WithLp.ofLp x)) j).re) := by
  refine LipschitzWith.of_dist_le_mul fun x x' => ?_
  rw [Real.coe_toNNReal _ (by positivity), Real.dist_eq, ← Complex.sub_re]
  exact (Complex.abs_re_le_norm _).trans (norm_blockTrace_sub_le σ t hz x x' j)

theorem lipschitzWith_im_blockTrace (σ t : ℝ) {z : ℂ} (hz : 0 < z.im) (j : Fin M) :
    LipschitzWith (Real.toNNReal (|σ| * Real.sqrt 2 / (m * z.im ^ 2)))
      (fun x : EuclideanSpace ℝ (Fin M × Fin m × Fin m) =>
        (blockTrace (resolvGOE m M σ t z (WithLp.ofLp x)) j).im) := by
  refine LipschitzWith.of_dist_le_mul fun x x' => ?_
  rw [Real.coe_toNNReal _ (by positivity), Real.dist_eq, ← Complex.sub_im]
  exact (Complex.abs_im_le_norm _).trans (norm_blockTrace_sub_le σ t hz x x' j)

theorem variance_re_blockTrace_le (σ t : ℝ) {z : ℂ} (hz : 0 < z.im) (j : Fin M) :
    Var[fun ζ => (blockTrace (resolvGOE m M σ t z ζ) j).re; stdCoord (Fin M × Fin m × Fin m)] ≤
      2 * σ ^ 2 / (m ^ 2 * z.im ^ 4) := by
  have h := variance_stdCoord_le_of_lipschitz (lipschitzWith_re_blockTrace (m := m) σ t hz j)
    (Complex.continuous_re.comp (continuous_blockTrace_resolvGOE (m := m) σ t hz j))
  rwa [Real.coe_toNNReal _ (by positivity), lipschitzConst_sq] at h

theorem variance_im_blockTrace_le (σ t : ℝ) {z : ℂ} (hz : 0 < z.im) (j : Fin M) :
    Var[fun ζ => (blockTrace (resolvGOE m M σ t z ζ) j).im; stdCoord (Fin M × Fin m × Fin m)] ≤
      2 * σ ^ 2 / (m ^ 2 * z.im ^ 4) := by
  have h := variance_stdCoord_le_of_lipschitz (lipschitzWith_im_blockTrace (m := m) σ t hz j)
    (Complex.continuous_im.comp (continuous_blockTrace_resolvGOE (m := m) σ t hz j))
  rwa [Real.coe_toNNReal _ (by positivity), lipschitzConst_sq] at h

/-- **RM3 (variance of the block traces)** (LS-HESS HR3 `variance_blockTrace_le`):
`Var[Re g_j] + Var[Im g_j] ≤ 4σ²/(m² Im z⁴)` for `g_j = blockTrace (resolvGOE m M σ t z ζ) j`. -/
theorem variance_blockTrace_le (σ t : ℝ) {z : ℂ} (hz : 0 < z.im) (j : Fin M) :
    Var[fun ζ => (blockTrace (resolvGOE m M σ t z ζ) j).re; stdCoord (Fin M × Fin m × Fin m)] +
      Var[fun ζ => (blockTrace (resolvGOE m M σ t z ζ) j).im; stdCoord (Fin M × Fin m × Fin m)] ≤
      4 * σ ^ 2 / (m ^ 2 * z.im ^ 4) := by
  calc _ ≤ 2 * σ ^ 2 / (m ^ 2 * z.im ^ 4) + 2 * σ ^ 2 / (m ^ 2 * z.im ^ 4) :=
        add_le_add (variance_re_blockTrace_le σ t hz j) (variance_im_blockTrace_le σ t hz j)
    _ = 4 * σ ^ 2 / (m ^ 2 * z.im ^ 4) := by ring

/-! ### Complex forms -/

theorem integrable_sub_sq_of_continuous_bdd {κ : Type} [Fintype κ] {f : (κ → ℝ) → ℝ}
    (hf : Continuous f) {C : ℝ} (hC : ∀ ζ, |f ζ| ≤ C) (c : ℝ) :
    Integrable (fun ζ => (f ζ - c) ^ 2) (stdCoord κ) := by
  refine Integrable.of_bound ((hf.sub continuous_const).pow 2).aestronglyMeasurable
    ((C + |c|) ^ 2) (ae_of_all _ fun ζ => ?_)
  rw [Real.norm_eq_abs, abs_pow]
  have h1 : |f ζ - c| ≤ C + |c| := (abs_sub _ _).trans (add_le_add (hC ζ) le_rfl)
  exact pow_le_pow_left₀ (abs_nonneg _) h1 2

/-- `E|g_j − E g_j|² = Var[Re g_j] + Var[Im g_j]`. -/
theorem integral_norm_blockTrace_sub_sq_eq (σ t : ℝ) {z : ℂ} (hz : 0 < z.im) (j : Fin M) :
    ∫ ζ, ‖blockTrace (resolvGOE m M σ t z ζ) j -
        ∫ ζ', blockTrace (resolvGOE m M σ t z ζ') j ∂stdCoord (Fin M × Fin m × Fin m)‖ ^ 2
        ∂stdCoord (Fin M × Fin m × Fin m) =
      Var[fun ζ => (blockTrace (resolvGOE m M σ t z ζ) j).re; stdCoord (Fin M × Fin m × Fin m)] +
        Var[fun ζ => (blockTrace (resolvGOE m M σ t z ζ) j).im; stdCoord (Fin M × Fin m × Fin m)] := by
  set μ := stdCoord (Fin M × Fin m × Fin m)
  have hc := continuous_blockTrace_resolvGOE (m := m) σ t hz j
  have hI := integrable_blockTrace_resolvGOE (m := m) σ t hz j
  have hre := integral_re hI
  have him := integral_im hI
  simp only [RCLike.re_to_complex, RCLike.im_to_complex] at hre him
  have hcre : Continuous fun ζ => (blockTrace (resolvGOE m M σ t z ζ) j).re :=
    Complex.continuous_re.comp hc
  have hcim : Continuous fun ζ => (blockTrace (resolvGOE m M σ t z ζ) j).im :=
    Complex.continuous_im.comp hc
  rw [variance_eq_integral hcre.aemeasurable, variance_eq_integral hcim.aemeasurable,
    ← integral_add]
  · refine integral_congr_ae (ae_of_all _ fun ζ => ?_)
    simp only [Function.comp_apply]
    rw [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im, ← hre, ← him]
    ring
  · exact integrable_sub_sq_of_continuous_bdd hcre
      (fun ζ => (Complex.abs_re_le_norm _).trans (norm_blockTrace_resolvGOE_le σ t hz ζ j)) _
  · exact integrable_sub_sq_of_continuous_bdd hcim
      (fun ζ => (Complex.abs_im_le_norm _).trans (norm_blockTrace_resolvGOE_le σ t hz ζ j)) _

/-- **RM3, complex form**: `E|g_j − E g_j|² ≤ 4σ²/(m² Im z⁴)`. -/
theorem integral_norm_blockTrace_sub_sq_le (σ t : ℝ) {z : ℂ} (hz : 0 < z.im) (j : Fin M) :
    ∫ ζ, ‖blockTrace (resolvGOE m M σ t z ζ) j -
        ∫ ζ', blockTrace (resolvGOE m M σ t z ζ') j ∂stdCoord (Fin M × Fin m × Fin m)‖ ^ 2
        ∂stdCoord (Fin M × Fin m × Fin m) ≤ 4 * σ ^ 2 / (m ^ 2 * z.im ^ 4) := by
  rw [integral_norm_blockTrace_sub_sq_eq σ t hz j]
  exact variance_blockTrace_le σ t hz j

/-- **RM3, first moment**: `E|g_j − E g_j| ≤ 2|σ|/(m Im z²)`. -/
theorem integral_norm_blockTrace_sub_le (σ t : ℝ) {z : ℂ} (hz : 0 < z.im) (j : Fin M) :
    ∫ ζ, ‖blockTrace (resolvGOE m M σ t z ζ) j -
        ∫ ζ', blockTrace (resolvGOE m M σ t z ζ') j ∂stdCoord (Fin M × Fin m × Fin m)‖
        ∂stdCoord (Fin M × Fin m × Fin m) ≤ 2 * |σ| / (m * z.im ^ 2) := by
  set μ := stdCoord (Fin M × Fin m × Fin m)
  set c := ∫ ζ', blockTrace (resolvGOE m M σ t z ζ') j ∂μ
  set X : (Fin M × Fin m × Fin m → ℝ) → ℝ := fun ζ => ‖blockTrace (resolvGOE m M σ t z ζ) j - c‖
  have hXc : Continuous X :=
    ((continuous_blockTrace_resolvGOE σ t hz j).sub continuous_const).norm
  have hXb : ∀ ζ, ‖X ζ‖ ≤ 1 / z.im + ‖c‖ := fun ζ => by
    rw [Real.norm_eq_abs, abs_norm]
    exact (norm_sub_le _ _).trans (add_le_add (norm_blockTrace_resolvGOE_le σ t hz ζ j) le_rfl)
  have hX2 : MemLp X 2 μ := MemLp.of_bound hXc.aestronglyMeasurable _ (ae_of_all _ hXb)
  have hvar := variance_eq_sub hX2
  have hnn := variance_nonneg X μ
  have hsq : ∫ ζ, (X ^ 2) ζ ∂μ ≤ (2 * |σ| / (m * z.im ^ 2)) ^ 2 := by
    have h := integral_norm_blockTrace_sub_sq_le (m := m) σ t hz j
    have e : (2 * |σ| / (m * z.im ^ 2)) ^ 2 = 4 * σ ^ 2 / (m ^ 2 * z.im ^ 4) := by
      rw [div_pow, mul_pow, mul_pow, sq_abs]; ring
    rw [e]
    simpa [X, Pi.pow_apply] using h
  have h0 : 0 ≤ ∫ ζ, X ζ ∂μ := integral_nonneg fun ζ => norm_nonneg _
  have h1 : (∫ ζ, X ζ ∂μ) ^ 2 ≤ (2 * |σ| / (m * z.im ^ 2)) ^ 2 := by
    have : (∫ ζ, X ζ ∂μ) ^ 2 ≤ ∫ ζ, (X ^ 2) ζ ∂μ := by linarith
    exact this.trans hsq
  exact (pow_le_pow_iff_left₀ h0 (by positivity) two_ne_zero).mp h1

/-! ### The GOE normalization (`HESS:thmRMT#goe-model` (a)) -/

theorem integral_coord_sq_stdCoord {κ : Type} [Fintype κ] (k : κ) :
    ∫ ζ, (ζ k) ^ 2 ∂stdCoord κ = 1 := by
  rw [stdCoord, integral_comp_eval (μ := fun _ : κ => gaussianReal 0 1) (f := fun x : ℝ => x ^ 2)
    (by fun_prop)]
  have h := variance_eq_sub (μ := gaussianReal 0 1) (IsGaussian.memLp_two_id (μ := gaussianReal 0 1))
  rw [variance_id_gaussianReal] at h
  have h0 : ∫ x, id x ∂gaussianReal 0 1 = 0 := integral_id_gaussianReal
  rw [h0] at h
  simp at h
  linarith

theorem integral_coord_mul_coord_stdCoord {κ : Type} [Fintype κ] [DecidableEq κ] {k l : κ}
    (hkl : k ≠ l) : ∫ ζ, ζ k * ζ l ∂stdCoord κ = 0 := by
  have e : (fun ζ : κ → ℝ => ζ k * ζ l) = fun ζ => ∏ i, (fun i (x : ℝ) =>
      (if i = k then x else 1) * (if i = l then x else 1)) i (ζ i) := by
    funext ζ
    rw [Finset.prod_mul_distrib, Finset.prod_ite_eq' Finset.univ k, Finset.prod_ite_eq' Finset.univ l]
    simp
  rw [e, stdCoord]
  refine (integral_fintype_prod_eq_prod (μ := fun _ : κ => gaussianReal 0 1)
    (fun i (x : ℝ) => (if i = k then x else 1) * (if i = l then x else 1))).trans ?_
  refine Finset.prod_eq_zero (Finset.mem_univ k) ?_
  simp only [if_true, hkl, if_false, mul_one]
  exact integral_id_gaussianReal

/-- `E (G_j)_ab² = (1 + δ_ab)/m` for the GOE blocks `goeBlocks`. -/
theorem integral_goeBlocks_sq (j : Fin M) (a b : Fin m) :
    ∫ ζ, (goeBlocks m M ζ j a b) ^ 2 ∂stdCoord (Fin M × Fin m × Fin m) =
      (if a = b then 2 else 1) / m := by
  have hint : ∀ k : Fin M × Fin m × Fin m,
      Integrable (fun ζ : Fin M × Fin m × Fin m → ℝ => (ζ k) ^ 2) (stdCoord (Fin M × Fin m × Fin m)) :=
    fun k => integrable_comp_eval (μ := fun _ : Fin M × Fin m × Fin m => gaussianReal 0 1) (i := k)
      (f := fun x : ℝ => x ^ 2) (by simpa using
        (IsGaussian.memLp_two_id (μ := gaussianReal 0 1)).integrable_sq)
  rcases Nat.eq_zero_or_pos m with hm | hm
  · subst hm; exact a.elim0
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have h2m : Real.sqrt (2 * m) ^ 2 = 2 * m := Real.sq_sqrt (by positivity)
  simp only [goeBlocks, of_apply]
  by_cases hab : a = b
  · subst hab
    have e : (fun ζ : Fin M × Fin m × Fin m → ℝ => ((ζ (j, a, a) + ζ (j, a, a)) /
        Real.sqrt (2 * m)) ^ 2) = fun ζ => (2 / (m : ℝ)) * (ζ (j, a, a)) ^ 2 := by
      funext ζ; rw [div_pow, h2m]; field_simp; ring
    rw [e, integral_const_mul, integral_coord_sq_stdCoord, if_pos rfl]; ring
  · have hne : ((j, a, b) : Fin M × Fin m × Fin m) ≠ (j, b, a) := by
      intro h; simp only [Prod.mk.injEq] at h; exact hab h.2.1
    have e : (fun ζ : Fin M × Fin m × Fin m → ℝ => ((ζ (j, a, b) + ζ (j, b, a)) /
        Real.sqrt (2 * m)) ^ 2) = fun ζ => (2 * (m : ℝ))⁻¹ * ((ζ (j, a, b)) ^ 2 + (ζ (j, b, a)) ^ 2 +
          2 * (ζ (j, a, b) * ζ (j, b, a))) := by
      funext ζ; rw [div_pow, h2m]; field_simp; ring
    have hint2 : Integrable (fun ζ : Fin M × Fin m × Fin m → ℝ => ζ (j, a, b) * ζ (j, b, a))
        (stdCoord (Fin M × Fin m × Fin m)) := by
      refine Integrable.mono' ((hint (j, a, b)).add (hint (j, b, a)))
        (by fun_prop) (ae_of_all _ fun ζ => ?_)
      simp only [Pi.add_apply]
      rw [Real.norm_eq_abs, abs_mul]
      nlinarith [abs_nonneg (ζ (j, a, b)), abs_nonneg (ζ (j, b, a)), sq_abs (ζ (j, a, b)),
        sq_abs (ζ (j, b, a)), sq_nonneg (|ζ (j, a, b)| - |ζ (j, b, a)|)]
    have hsq2 : Integrable (fun ζ : Fin M × Fin m × Fin m → ℝ => ζ (j, a, b) ^ 2 + ζ (j, b, a) ^ 2)
        (stdCoord (Fin M × Fin m × Fin m)) := (hint _).add (hint _)
    have h2' : Integrable (fun ζ : Fin M × Fin m × Fin m → ℝ => 2 * (ζ (j, a, b) * ζ (j, b, a)))
        (stdCoord (Fin M × Fin m × Fin m)) := hint2.const_mul 2
    rw [e, integral_const_mul, integral_add hsq2 h2', integral_add (hint _) (hint _), integral_const_mul, integral_coord_sq_stdCoord,
      integral_coord_sq_stdCoord, integral_coord_mul_coord_stdCoord hne, if_neg hab]
    field_simp
    ring

end Block

/-- **RM3, unfolded form** — literally the body of H5b's early-start `VarBlockTrStmt`
(`planning/drafts/P-LS-H5/H5b_Dyson.lean`), so that `VarBlockTrStmt` is discharged by this term. -/
theorem variance_blockTrace_le_form : ∀ (m M : ℕ) (σ t : ℝ) (z : ℂ), 0 < m → 0 < z.im → ∀ j : Fin M,
    variance (fun ζ => ((m : ℂ)⁻¹ * ∑ b, resolvGOE m M σ t z ζ (j, b) (j, b)).re)
        (stdCoord (Fin M × Fin m × Fin m))
      + variance (fun ζ => ((m : ℂ)⁻¹ * ∑ b, resolvGOE m M σ t z ζ (j, b) (j, b)).im)
        (stdCoord (Fin M × Fin m × Fin m))
      ≤ 4 * σ ^ 2 / (m ^ 2 * z.im ^ 4) :=
  fun _ _ σ t _ _ hz j => variance_blockTrace_le σ t hz j

end LFPPSmallDisorder
