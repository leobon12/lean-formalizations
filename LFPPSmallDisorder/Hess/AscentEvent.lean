import LFPPSmallDisorder.Hess.AscentStep
import LFPPSmallDisorder.Hess.HessLaw
import LFPPSmallDisorder.Defs.Hess
import LFPPSmallDisorder.Cycle.Resolvent

/-!
# H7a, part 2 — the events at a fixed point (`HESS:def-Gm#sl-at-nets`, Lemma T5's use)

Packet P-LS-H7a (ruling LS18). The early-start inputs, verbatim from
`planning/drafts/P-LS-H7/RepairStatements.lean` (H6b's and H4b's probe-checked headlines, as `Prop`s; the three
definitions `projBasis`, `restrHessMat`, `restrGoeMat` are copied into this namespace, `LFPPSmallDisorder.H7a`):
`H6bBalancedVectorStmt` (`P_H6_balanced_vector_whp`) and `H4bRestrictedHessLawStmt` (`P_H4b_restrictedHess_law`).

At a point `u` with `|u_j|² = pm`:
* `perpSub u = W_u = {x : x_j ⊥ u_j ∀ j}` (corank `≤ M`, `finrank_perpSub`), `cycKron = L ⊗ I_m`.
* `goodMat u t thr β`: the matrices `Y` with a unit, site-balanced `x ∈ W_u` and `x·Yx − t x·(L⊗I)x ≥ thr`; closed
  (`isClosed_goodMat`, compactness of the unit balanced vectors).
* `quad_restrGoeMat`: on `W_u`, `x·(restrGoeMat)x − t x·(L⊗I)x = x·(blockA (goeBlocks ζ))x`; so H6b's event at
  `V = W_u` lies inside `{restrGoeMat ∈ goodMat}` (`subset_goodMat_of_H6b`).
* `quad_restrHessMat`: on `W_u`, `x·(restrHessMat J)x − t x·(L⊗I)x = bil … t J u x x` (the Hessian of `F` restricted
  to `W_u`), so `{restrHessMat ∈ goodMat}` gives a balanced direction for `ascent_step` (`exists_dir_of_goodMat`).
* `prob_not_goodMat_le`: by H4b's law equality (Lemma T5(a)) the `J`-probability of `restrHessMat ∉ goodMat` equals
  the `ζ`-probability of `restrGoeMat ∉ goodMat`, which H6b bounds.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open Matrix MeasureTheory ProbabilityTheory Filter Topology
open HigherDimLFPP (Rd)

namespace LFPPSmallDisorder

namespace H7a

/-! ### The early-start inputs (verbatim from `planning/drafts/P-LS-H7/RepairStatements.lean`) -/

/-- H6b's headline `P_H6_balanced_vector_whp` (Prop SL (i)+(ii) + Lemma A2, vector form), as a `Prop`. -/
def H6bBalancedVectorStmt : Prop :=
  ∀ (M : ℕ), 3 ≤ M → ∀ {σ t δ β : ℝ}, 0 < σ → 0 < t → 0 < δ → 0 < β →
    ∃ c₂ : ℝ, 0 < c₂ ∧ ∃ m₀ : ℕ, ∀ m : ℕ, m₀ ≤ m → ∀ V : Submodule ℝ (Fin M × Fin m → ℝ),
      m * M ≤ Module.finrank ℝ V + M →
      (stdCoord (Fin M × Fin m × Fin m)).real
          {ζ | ¬ ∃ x ∈ V, x ≠ 0 ∧
            (edgeFn M t (σ ^ 2) - δ) * (x ⬝ᵥ x) ≤ x ⬝ᵥ (blockA m M σ t (goeBlocks m M ζ) *ᵥ x) ∧
            ∀ j : Fin M, |(M : ℝ) * ∑ a, x (j, a) ^ 2 - x ⬝ᵥ x| ≤ β * (x ⬝ᵥ x)}
        ≤ Real.exp (-c₂ * m ^ 2)

/-- `P_{u} e_a`: the `a`-th basis vector projected onto `u^⊥` (for `u = 0` it is `e_a`, since `x / 0 = 0`). -/
def projBasis {m : ℕ} (u : Rd m) (a : Fin m) : Rd m :=
  EuclideanSpace.single a 1 - (u a / ‖u‖ ^ 2) • u

/-- The restricted Hessian of the site fields at `u`, in the projected bases (block diagonal). -/
def restrHessMat (m M K : ℕ) (c : ℕ → ℝ) (u : Fin M → Rd m) (J : EuclideanSpace ℝ (Fin M × polyIdx m K)) :
    Matrix (Fin M × Fin m) (Fin M × Fin m) ℝ :=
  Matrix.of fun x y => if x.1 = y.1 then
    iteratedFDeriv ℝ 2 (polyField m K c (polySite m M K J x.1)) (u x.1)
      ![projBasis (u x.1) x.2, projBasis (u x.1) y.2] else 0

/-- The same compression of `σ ⊕_j G_j`. -/
def restrGoeMat (m M : ℕ) (σ : ℝ) (u : Fin M → Rd m) (ζ : Fin M × Fin m × Fin m → ℝ) :
    Matrix (Fin M × Fin m) (Fin M × Fin m) ℝ :=
  Matrix.of fun x y => if x.1 = y.1 then
    σ * ∑ a, ∑ b, projBasis (u x.1) x.2 a * goeBlocks m M ζ x.1 a b * projBasis (u x.1) y.2 b else 0

/-- H4b's headline `P_H4b_restrictedHess_law` (LS-HESS Lemma T5(a) as a law equality), as a `Prop`. -/
def H4bRestrictedHessLawStmt : Prop :=
  ∀ (m M K : ℕ), 1 ≤ m → ∀ (c : ℕ → ℝ), (∀ k, 0 ≤ c k) → ∀ (u : Fin M → Rd m) (p : ℝ),
    (∀ j, ‖u j‖ ^ 2 = p * m) →
    (stdGaussian (EuclideanSpace ℝ (Fin M × polyIdx m K))).map (restrHessMat m M K c u)
      = (stdCoord (Fin M × Fin m × Fin m)).map (restrGoeMat m M (Real.sqrt (hessXi2 c K p)) u)


/-! ### Coordinates `Fin M × Fin m → ℝ` versus configurations `Fin M → Rd m` -/

variable {m M : ℕ}

/-- The configuration of a coordinate vector: `(ofMat x)_j = (x(j, a))_a`. -/
def ofMat (x : Fin M × Fin m → ℝ) : Fin M → Rd m := fun j => WithLp.toLp 2 (fun a => x (j, a))

theorem ofMat_apply (x : Fin M × Fin m → ℝ) (j : Fin M) (a : Fin m) : ofMat x j a = x (j, a) := rfl

theorem norm_ofMat_sq (x : Fin M × Fin m → ℝ) (j : Fin M) : ‖ofMat x j‖ ^ 2 = ∑ a, x (j, a) ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  simp [ofMat_apply]

theorem sqn_ofMat (x : Fin M × Fin m → ℝ) : sqn (ofMat x) = x ⬝ᵥ x := by
  simp only [sqn, norm_ofMat_sq]
  simp only [dotProduct, Fintype.sum_prod_type, sq]

theorem inner_ofMat (u : Fin M → Rd m) (x : Fin M × Fin m → ℝ) (j : Fin M) :
    inner ℝ (u j) (ofMat x j) = ∑ a, x (j, a) * u j a := by
  rw [inner_rd_eq_sum]
  simp [ofMat_apply, mul_comm]

/-- `x ↦ (Σ_a x(j,a) u_j(a))_j`. -/
def perpMap (u : Fin M → Rd m) : (Fin M × Fin m → ℝ) →ₗ[ℝ] (Fin M → ℝ) where
  toFun x j := ∑ a, x (j, a) * u j a
  map_add' x y := by ext j; simp [add_mul, Finset.sum_add_distrib]
  map_smul' r x := by ext j; simp [Finset.mul_sum, mul_assoc]

/-- `W_u = {x : x_j ⊥ u_j for all j}`. -/
def perpSub (u : Fin M → Rd m) : Submodule ℝ (Fin M × Fin m → ℝ) := LinearMap.ker (perpMap u)

theorem mem_perpSub {u : Fin M → Rd m} {x : Fin M × Fin m → ℝ} :
    x ∈ perpSub u ↔ ∀ j, ∑ a, x (j, a) * u j a = 0 := by
  simp only [perpSub, LinearMap.mem_ker, funext_iff]
  rfl

/-- `W_u` has corank at most `M`. -/
theorem finrank_perpSub (u : Fin M → Rd m) : m * M ≤ Module.finrank ℝ (perpSub u) + M := by
  have h := LinearMap.finrank_range_add_finrank_ker (perpMap u)
  have h1 : Module.finrank ℝ (LinearMap.range (perpMap u)) ≤ M := by
    have := Submodule.finrank_le (LinearMap.range (perpMap u))
    simpa [Module.finrank_fintype_fun_eq_card] using this
  rw [Module.finrank_fintype_fun_eq_card, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin] at h
  rw [perpSub]
  nlinarith

/-- `L ⊗ I_m` on `Fin M × Fin m`. -/
def cycKron (m M : ℕ) : Matrix (Fin M × Fin m) (Fin M × Fin m) ℝ :=
  Matrix.of fun x y => if x.2 = y.2 then cycleLap M x.1 y.1 else 0

/-- The block-diagonal matrix with blocks `B j`. -/
def blkDiag (B : Fin M → Fin m → Fin m → ℝ) : Matrix (Fin M × Fin m) (Fin M × Fin m) ℝ :=
  Matrix.of fun x y => if x.1 = y.1 then B x.1 x.2 y.2 else 0

theorem dot_mulVec_blkDiag (B : Fin M → Fin m → Fin m → ℝ) (x : Fin M × Fin m → ℝ) :
    x ⬝ᵥ (blkDiag B *ᵥ x) = ∑ j, ∑ c, ∑ d, x (j, c) * B j c d * x (j, d) := by
  simp only [dotProduct, mulVec, blkDiag, of_apply, Fintype.sum_prod_type, ite_mul, zero_mul,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun c _ => ?_
  rw [Finset.sum_eq_single j]
  · refine Finset.sum_congr rfl fun d _ => ?_
    simp only [↓reduceIte]; ring
  · intro j' _ hj
    simp [Ne.symm hj]
  · simp

theorem dot_mulVec_cycKron (x : Fin M × Fin m → ℝ) :
    x ⬝ᵥ (cycKron m M *ᵥ x) = ∑ j, ‖ofMat x (finRotate M j) - ofMat x j‖ ^ 2 := by
  have h1 : x ⬝ᵥ (cycKron m M *ᵥ x)
      = ∑ a, (fun i => x (i, a)) ⬝ᵥ (cycleLap M *ᵥ fun i => x (i, a)) := by
    simp only [dotProduct, mulVec, cycKron, of_apply, Fintype.sum_prod_type, ite_mul, zero_mul,
      Finset.mul_sum, mul_ite, mul_zero]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun i _ => ?_
    refine Finset.sum_congr rfl fun i' _ => ?_
    rw [Finset.sum_eq_single a]
    · simp only [↓reduceIte]
    · intro b _ hb; simp [Ne.symm hb]
    · simp
  rw [h1]
  simp only [cycleLap_quad]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [EuclideanSpace.norm_sq_eq]
  refine Finset.sum_congr rfl fun a _ => ?_
  simp only [PiLp.sub_apply, ofMat_apply, Real.norm_eq_abs, sq_abs]
  ring

/-- `blockA = σ ⊕_j G_j − t (L ⊗ I)`. -/
theorem blockA_eq (σ t : ℝ) (G : Fin M → Matrix (Fin m) (Fin m) ℝ) :
    blockA m M σ t G = blkDiag (fun j a b => σ * G j a b) - t • cycKron m M := by
  ext x y
  simp only [blockA, blkDiag, cycKron, of_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, mul_ite,
    mul_zero]

theorem dot_mulVec_blockA (σ t : ℝ) (G : Fin M → Matrix (Fin m) (Fin m) ℝ) (x : Fin M × Fin m → ℝ) :
    x ⬝ᵥ (blockA m M σ t G *ᵥ x)
      = x ⬝ᵥ (blkDiag (fun j a b => σ * G j a b) *ᵥ x) - t * (x ⬝ᵥ (cycKron m M *ᵥ x)) := by
  rw [blockA_eq, sub_mulVec, dotProduct_sub, smul_mulVec, dotProduct_smul, smul_eq_mul]

/-! ### The quadratic forms of `restrGoeMat` and `restrHessMat` on `W_u` -/

theorem projBasis_apply (u : Rd m) (c a : Fin m) :
    projBasis u c a = (if a = c then 1 else 0) - u c / ‖u‖ ^ 2 * u a := by
  simp [projBasis]

/-- `Σ_c x_c P_u(e_c) = x` for `x ⊥ u`, coordinatewise. -/
theorem sum_mul_projBasis {u : Rd m} {x : Fin m → ℝ} (hx : ∑ c, x c * u c = 0) (a : Fin m) :
    ∑ c, x c * projBasis u c a = x a := by
  simp only [projBasis_apply, mul_sub, Finset.sum_sub_distrib, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  have : ∑ c, x c * (u c / ‖u‖ ^ 2 * u a) = (∑ c, x c * u c) * (u a / ‖u‖ ^ 2) := by
    rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun c _ => by ring
  rw [this, hx, zero_mul, sub_zero]

/-- `Σ_c y_c P_u(e_c) = y` for `y ⊥ u`. -/
theorem sum_smul_projBasis {u y : Rd m} (hy : inner ℝ u y = 0) : ∑ c, y c • projBasis u c = y := by
  have hx : ∑ c, y c * u c = 0 := by
    rw [inner_rd_eq_sum] at hy; rw [← hy]; exact Finset.sum_congr rfl fun c _ => mul_comm _ _
  ext a
  simpa using sum_mul_projBasis hx a

/-- Change of variables in a quadratic form. -/
theorem quad_change (x : Fin m → ℝ) (v : Fin m → Fin m → ℝ) (f : Fin m → Fin m → ℝ) :
    ∑ c, ∑ d, x c * (∑ a, ∑ b, v c a * f a b * v d b) * x d
      = ∑ a, ∑ b, (∑ c, x c * v c a) * f a b * (∑ d, x d * v d b) := by
  have h1 : ∑ c, ∑ d, x c * (∑ a, ∑ b, v c a * f a b * v d b) * x d
      = ∑ c, ∑ d, ∑ a, ∑ b, x c * v c a * f a b * (x d * v d b) := by
    refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => ?_
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun b _ => by ring
  have h2 : ∑ a, ∑ b, (∑ c, x c * v c a) * f a b * (∑ d, x d * v d b)
      = ∑ a, ∑ b, ∑ c, ∑ d, x c * v c a * f a b * (x d * v d b) := by
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    rw [Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [Finset.mul_sum]
  rw [h1, h2]
  calc ∑ c, ∑ d, ∑ a, ∑ b, x c * v c a * f a b * (x d * v d b)
      = ∑ c, ∑ a, ∑ d, ∑ b, x c * v c a * f a b * (x d * v d b) :=
        Finset.sum_congr rfl fun c _ => Finset.sum_comm
    _ = ∑ c, ∑ a, ∑ b, ∑ d, x c * v c a * f a b * (x d * v d b) :=
        Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun a _ => Finset.sum_comm
    _ = ∑ a, ∑ c, ∑ b, ∑ d, x c * v c a * f a b * (x d * v d b) := Finset.sum_comm
    _ = ∑ a, ∑ b, ∑ c, ∑ d, x c * v c a * f a b * (x d * v d b) :=
        Finset.sum_congr rfl fun a _ => Finset.sum_comm

/-- On `W_u`, the compression `restrGoeMat` has the quadratic form of `σ ⊕_j G_j`. -/
theorem dot_mulVec_restrGoeMat (σ : ℝ) (u : Fin M → Rd m) (ζ : Fin M × Fin m × Fin m → ℝ)
    {x : Fin M × Fin m → ℝ} (hx : x ∈ perpSub u) :
    x ⬝ᵥ (restrGoeMat m M σ u ζ *ᵥ x)
      = x ⬝ᵥ (blkDiag (fun j a b => σ * goeBlocks m M ζ j a b) *ᵥ x) := by
  have e : restrGoeMat m M σ u ζ = blkDiag (fun j c d => σ * ∑ a, ∑ b,
      projBasis (u j) c a * goeBlocks m M ζ j a b * projBasis (u j) d b) := rfl
  rw [e, dot_mulVec_blkDiag, dot_mulVec_blkDiag]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hxj : ∑ c, x (j, c) * u j c = 0 := mem_perpSub.1 hx j
  have h := quad_change (fun c => x (j, c)) (fun c a => projBasis (u j) c a)
    (fun a b => σ * goeBlocks m M ζ j a b)
  simp only [sum_mul_projBasis hxj] at h
  rw [← h]
  refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => ?_
  rw [Finset.mul_sum]
  congr 1; congr 1
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun b _ => by ring

/-- On `W_u`, `x·(restrHessMat J)x = Σ_j D²H_j(u_j)[x_j, x_j]`. -/
theorem dot_mulVec_restrHessMat (K : ℕ) (c : ℕ → ℝ) (u : Fin M → Rd m)
    (J : EuclideanSpace ℝ (Fin M × polyIdx m K)) {x : Fin M × Fin m → ℝ} (hx : x ∈ perpSub u) :
    x ⬝ᵥ (restrHessMat m M K c u J *ᵥ x)
      = ∑ j, fderiv ℝ (fderiv ℝ (polyField m K c (polySite m M K J j))) (u j) (ofMat x j) (ofMat x j) := by
  have e : restrHessMat m M K c u J = blkDiag (fun j a b =>
      fderiv ℝ (fderiv ℝ (polyField m K c (polySite m M K J j))) (u j) (projBasis (u j) a)
        (projBasis (u j) b)) := by
    ext y z
    simp only [restrHessMat, blkDiag, of_apply, fderiv_fderiv_eq_iteratedFDeriv]
  rw [e, dot_mulVec_blkDiag]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hy : ∑ c, ofMat x j c • projBasis (u j) c = ofMat x j :=
    sum_smul_projBasis (by rw [inner_ofMat]; exact mem_perpSub.1 hx j)
  conv_rhs => rw [← hy]
  simp only [map_sum, map_smul, _root_.sum_apply, _root_.smul_apply, smul_eq_mul, ofMat_apply,
    Finset.mul_sum]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => ?_
  ring

/-- On `W_u`: `x·(restrHessMat J)x − t x·(L⊗I)x` is the Hessian form `bil … t J u x x` of `F`. -/
theorem bil_ofMat_eq (K : ℕ) (c : ℕ → ℝ) (t : ℝ) (u : Fin M → Rd m)
    (J : EuclideanSpace ℝ (Fin M × polyIdx m K)) {x : Fin M × Fin m → ℝ} (hx : x ∈ perpSub u) :
    bil m M K c t J u (ofMat x) (ofMat x)
      = x ⬝ᵥ (restrHessMat m M K c u J *ᵥ x) - t * (x ⬝ᵥ (cycKron m M *ᵥ x)) := by
  rw [dot_mulVec_restrHessMat K c u J hx, dot_mulVec_cycKron, bil]
  simp only [real_inner_self_eq_norm_sq]

/-! ### The good event at a point: closed, transferred along Lemma T5, and used pathwise -/

/-- The matrices `Y` with a unit, site-balanced direction `x ∈ W_u` such that `x·Yx − t x·(L⊗I)x ≥ thr`. -/
def goodMat (u : Fin M → Rd m) (t thr β : ℝ) : Set (Matrix (Fin M × Fin m) (Fin M × Fin m) ℝ) :=
  {Y | ∃ x ∈ perpSub u, x ⬝ᵥ x = 1 ∧ thr ≤ x ⬝ᵥ (Y *ᵥ x) - t * (x ⬝ᵥ (cycKron m M *ᵥ x)) ∧
    ∀ j, |(M : ℝ) * ∑ a, x (j, a) ^ 2 - 1| ≤ β}

/-- The unit site-balanced vectors of `W_u`. -/
def unitBal (u : Fin M → Rd m) (β : ℝ) : Set (Fin M × Fin m → ℝ) :=
  {x | x ∈ perpSub u ∧ x ⬝ᵥ x = 1 ∧ ∀ j, |(M : ℝ) * ∑ a, x (j, a) ^ 2 - 1| ≤ β}

theorem dotProduct_self_nonneg' (x : Fin M × Fin m → ℝ) : 0 ≤ x ⬝ᵥ x :=
  Finset.sum_nonneg fun i _ => mul_self_nonneg (x i)

theorem isCompact_unitBal (u : Fin M → Rd m) (β : ℝ) : IsCompact (unitBal u β) := by
  have e : unitBal u β = (perpSub u : Set (Fin M × Fin m → ℝ)) ∩ ({x | x ⬝ᵥ x = 1} ∩
      ⋂ j, {x | |(M : ℝ) * ∑ a, x (j, a) ^ 2 - 1| ≤ β}) := by
    ext x; simp [unitBal]
  apply Metric.isCompact_of_isClosed_isBounded
  · rw [e]
    refine (Submodule.closed_of_finiteDimensional (perpSub u)).inter
      ((isClosed_eq ?_ continuous_const).inter (isClosed_iInter fun j => isClosed_le ?_ continuous_const))
    · exact continuous_id.dotProduct continuous_id
    · fun_prop
  · rw [Metric.isBounded_iff_subset_closedBall 0]
    refine ⟨1, fun x hx => ?_⟩
    rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg zero_le_one]
    intro i
    have h1 : x i ^ 2 ≤ x ⬝ᵥ x := by
      rw [dotProduct]
      simp only [← sq]
      exact Finset.single_le_sum (fun j _ => sq_nonneg (x j)) (Finset.mem_univ i)
    rw [hx.2.1] at h1
    rw [Real.norm_eq_abs, abs_le]
    constructor <;> nlinarith

/-- `goodMat` is closed (projection of a closed set along the compact `unitBal`). -/
theorem isClosed_goodMat (u : Fin M → Rd m) (t thr β : ℝ) : IsClosed (goodMat u t thr β) := by
  have : CompactSpace (unitBal u β) := isCompact_iff_compactSpace.mp (isCompact_unitBal u β)
  have e : goodMat u t thr β = Prod.fst '' {p : Matrix (Fin M × Fin m) (Fin M × Fin m) ℝ × unitBal u β |
      thr ≤ (p.2 : Fin M × Fin m → ℝ) ⬝ᵥ (p.1 *ᵥ (p.2 : Fin M × Fin m → ℝ))
        - t * ((p.2 : Fin M × Fin m → ℝ) ⬝ᵥ (cycKron m M *ᵥ (p.2 : Fin M × Fin m → ℝ)))} := by
    ext Y
    constructor
    · rintro ⟨x, hxV, hx1, hthr, hbal⟩
      exact ⟨(Y, ⟨x, hxV, hx1, hbal⟩), hthr, rfl⟩
    · rintro ⟨⟨Y', ⟨x, hxV, hx1, hbal⟩⟩, hthr, rfl⟩
      exact ⟨x, hxV, hx1, hthr, hbal⟩
  rw [e]
  refine isClosedMap_fst_of_compactSpace _ (isClosed_le continuous_const ?_)
  have h2 : Continuous fun p : Matrix (Fin M × Fin m) (Fin M × Fin m) ℝ × unitBal u β =>
      (p.2 : Fin M × Fin m → ℝ) := continuous_subtype_val.comp continuous_snd
  exact (h2.dotProduct (continuous_fst.matrix_mulVec h2)).sub
    (continuous_const.mul (h2.dotProduct (continuous_const.matrix_mulVec h2)))

theorem quad_smul (Y : Matrix (Fin M × Fin m) (Fin M × Fin m) ℝ) (s : ℝ) (x : Fin M × Fin m → ℝ) :
    (s • x) ⬝ᵥ (Y *ᵥ (s • x)) = s ^ 2 * (x ⬝ᵥ (Y *ᵥ x)) := by
  rw [mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul]; ring

/-- **H6b's event at `V = W_u` lies in `{restrGoeMat ∈ goodMat}`** (normalize the direction). -/
theorem subset_goodMat_of_H6b (σ t δ β : ℝ) (u : Fin M → Rd m) :
    {ζ : Fin M × Fin m × Fin m → ℝ | ∃ x ∈ perpSub u, x ≠ 0 ∧
        (edgeFn M t (σ ^ 2) - δ) * (x ⬝ᵥ x) ≤ x ⬝ᵥ (blockA m M σ t (goeBlocks m M ζ) *ᵥ x) ∧
        ∀ j : Fin M, |(M : ℝ) * ∑ a, x (j, a) ^ 2 - x ⬝ᵥ x| ≤ β * (x ⬝ᵥ x)}
      ⊆ restrGoeMat m M σ u ⁻¹' goodMat u t (edgeFn M t (σ ^ 2) - δ) β := by
  rintro ζ ⟨x, hxV, hx0, hthr, hbal⟩
  have hn : 0 < x ⬝ᵥ x :=
    lt_of_le_of_ne (dotProduct_self_nonneg' x) (Ne.symm (mt dotProduct_self_eq_zero.1 hx0))
  obtain ⟨s, hs2⟩ : ∃ s : ℝ, s ^ 2 = (x ⬝ᵥ x)⁻¹ :=
    ⟨(Real.sqrt (x ⬝ᵥ x))⁻¹, by rw [inv_pow, Real.sq_sqrt hn.le]⟩
  have hsx : (s • x) ∈ perpSub u := (perpSub u).smul_mem s hxV
  refine ⟨s • x, hsx, ?_, ?_, ?_⟩
  · rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, ← mul_assoc, ← sq, hs2,
      inv_mul_cancel₀ hn.ne']
  · rw [quad_smul, quad_smul, dot_mulVec_restrGoeMat σ u ζ hxV]
    have hb := dot_mulVec_blockA σ t (goeBlocks m M ζ) x
    calc edgeFn M t (σ ^ 2) - δ = s ^ 2 * ((edgeFn M t (σ ^ 2) - δ) * (x ⬝ᵥ x)) := by
          rw [hs2]; field_simp
      _ ≤ s ^ 2 * (x ⬝ᵥ (blockA m M σ t (goeBlocks m M ζ) *ᵥ x)) := by gcongr
      _ = _ := by rw [hb]; ring
  · intro j
    have e : (M : ℝ) * ∑ a, (s • x) (j, a) ^ 2 - 1 = s ^ 2 * ((M : ℝ) * ∑ a, x (j, a) ^ 2 - x ⬝ᵥ x) := by
      simp only [Pi.smul_apply, smul_eq_mul, mul_pow, ← Finset.mul_sum]
      rw [mul_sub, hs2, inv_mul_cancel₀ hn.ne']; ring
    rw [e, abs_mul, abs_of_nonneg (sq_nonneg s)]
    calc s ^ 2 * |(M : ℝ) * ∑ a, x (j, a) ^ 2 - x ⬝ᵥ x| ≤ s ^ 2 * (β * (x ⬝ᵥ x)) := by
          gcongr; exact hbal j
      _ = β := by rw [hs2]; field_simp

theorem continuous_restrGoeMat (σ : ℝ) (u : Fin M → Rd m) : Continuous (restrGoeMat m M σ u) := by
  refine continuous_pi fun y => continuous_pi fun z => ?_
  simp only [restrGoeMat, of_apply, goeBlocks]
  split_ifs
  · fun_prop
  · exact continuous_const

theorem continuous_polySite (K : ℕ) (j : Fin M) :
    Continuous fun J : EuclideanSpace ℝ (Fin M × polyIdx m K) => polySite m M K J j :=
  (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => (PiLp.continuous_apply 2 _ (j, i)))

theorem continuous_restrHessMat (K : ℕ) (c : ℕ → ℝ) (u : Fin M → Rd m) :
    Continuous (restrHessMat m M K c u) := by
  refine continuous_pi fun y => continuous_pi fun z => ?_
  simp only [restrHessMat, of_apply]
  split_ifs
  · simp only [iteratedFDeriv_polyField_apply_inner]
    exact continuous_const.inner (continuous_polySite K y.1)
  · exact continuous_const

instance isProbabilityMeasure_stdCoord' (κ : Type) [Fintype κ] : IsProbabilityMeasure (stdCoord κ) := by
  unfold stdCoord; infer_instance

/-- **`HESS:def-Gm#sl-at-nets`** at one point (Lemma T5's use): the `J`-probability that `restrHessMat` misses
`goodMat` is the `ζ`-probability that `restrGoeMat` misses it (H4b's law equality), hence at most H6b's bound. -/
theorem prob_not_goodMat_le (hH4b : H4bRestrictedHessLawStmt) {K : ℕ} (hm : 1 ≤ m) {c : ℕ → ℝ}
    (hc : ∀ k, 0 ≤ c k) {u : Fin M → Rd m} {p : ℝ} (hu : ∀ j, ‖u j‖ ^ 2 = p * m) {σ t δ β B : ℝ}
    (hσ : σ = Real.sqrt (hessXi2 c K p))
    (hB : (stdCoord (Fin M × Fin m × Fin m)).real {ζ | ¬ ∃ x ∈ perpSub u, x ≠ 0 ∧
        (edgeFn M t (σ ^ 2) - δ) * (x ⬝ᵥ x) ≤ x ⬝ᵥ (blockA m M σ t (goeBlocks m M ζ) *ᵥ x) ∧
        ∀ j : Fin M, |(M : ℝ) * ∑ a, x (j, a) ^ 2 - x ⬝ᵥ x| ≤ β * (x ⬝ᵥ x)} ≤ B) :
    (stdGaussian (EuclideanSpace ℝ (Fin M × polyIdx m K))).real
        (restrHessMat m M K c u ⁻¹' (goodMat u t (edgeFn M t (σ ^ 2) - δ) β)ᶜ) ≤ B := by
  have hS : MeasurableSet (goodMat u t (edgeFn M t (σ ^ 2) - δ) β)ᶜ :=
    (isClosed_goodMat _ _ _ _).measurableSet.compl
  rw [← map_measureReal_apply (continuous_restrHessMat K c u).measurable hS, hH4b m M K hm c hc u p hu,
    map_measureReal_apply (continuous_restrGoeMat _ u).measurable hS, ← hσ]
  refine le_trans (measureReal_mono ?_ (measure_ne_top _ _)) hB
  intro ζ hζ hgood
  exact hζ (subset_goodMat_of_H6b σ t δ β u hgood)

/-- **Pathwise use of the event** (`HESS:lemA3#band-direction`): on `{restrHessMat ∈ goodMat}` there is a direction
`x` of configurations with `x_j ⊥ u_j`, `|x| = 1`, site balance `β` and Hessian form `≥ thr |x|²`. -/
theorem exists_dir_of_goodMat {K : ℕ} {c : ℕ → ℝ} {t thr β : ℝ} {u : Fin M → Rd m}
    {J : EuclideanSpace ℝ (Fin M × polyIdx m K)} (hY : restrHessMat m M K c u J ∈ goodMat u t thr β) :
    ∃ x : Fin M → Rd m, (∀ j, inner ℝ (u j) (x j) = 0) ∧ 0 < sqn x ∧
      (∀ j, |(M : ℝ) * ‖x j‖ ^ 2 - sqn x| ≤ β * sqn x) ∧ thr * sqn x ≤ bil m M K c t J u x x := by
  obtain ⟨x, hxV, hx1, hthr, hbal⟩ := hY
  refine ⟨ofMat x, fun j => by rw [inner_ofMat]; exact mem_perpSub.1 hxV j, by rw [sqn_ofMat, hx1]; norm_num,
    fun j => ?_, ?_⟩
  · rw [norm_ofMat_sq, sqn_ofMat, hx1, mul_one]; exact hbal j
  · rw [sqn_ofMat, hx1, mul_one, bil_ofMat_eq K c t u J hxV]; exact hthr

end H7a

end LFPPSmallDisorder
