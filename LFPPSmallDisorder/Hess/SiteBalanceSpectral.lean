import LFPPSmallDisorder.Hess.SiteBalanceSigns
import LFPPSmallDisorder.Hess.SpectralPoint

/-!
# H6b — spectral site traces: Frobenius–Lipschitz calculus (`HESS:RM7`), basis independence, spectral subspaces

Packet P-LS-H6b (ruling LS18) of `planning/PACKETS-LS.md`; LS-HESS §5 RM7 and the deterministic part of RM9/RM10
(blueprint `blueprint/LS-HESS.md` L422–L451).

For an orthonormal basis `v` of `EuclideanSpace ℝ κ` and weights `λ` (eigen-data of a real symmetric `A` when
`IsEig A v λ`):

* `fCalc v λ f = Σ_i f(λ_i) v_i v_iᵀ` and, on `κ = ι × α`, the site trace `siteTr v λ f j = Tr(P_j f(A))
  = Σ_i f(λ_i) |P_j v_i|²`.
* **RM7** `frob_fCalc_sub_le`: `‖f(A) − f(B)‖_F² ≤ L² ‖A − B‖_F²` for `L`-Lipschitz `f` (two eigenbases; the proof
  expands both sides in the pair of bases, `sum_sq_dot_mulVec`), and the trace form `sq_siteTr_sub_le`:
  `(Tr P_j f(A) − Tr P_j f(B))² ≤ |α| L² ‖A − B‖_F²`.
* At `A = B` this gives **basis independence** (`siteTr_eq_of_isEig`), hence the equivariance
  `siteTr_submatrix_prodCongr`: conjugating `A` by a site permutation `ρ` moves `Tr(P_j f(A))` to site `ρ j` (the
  deterministic half of **RM10**).
* Spectral subspaces `specSub v λ a = {x : x ⊥ v_i for λ_i < a}`: the form is `≥ a` on it (`le_dot_mulVec_of_mem_specSub`),
  its dimension is `≥ #{λ_i ≥ a}` (`card_le_finrank_specSub`), and the count is `≤ #{λ_i ≥ thr}`
  (`edgeCountOn_top_le_card`). For a dot-orthonormal family in `specSub`, every coordinate has
  `Σ_l φ_l(x)² ≤ Σ_{λ_i ≥ a} v_i(x)²` (`sum_sq_le_of_mem_specSub`): this is the compression cost of **RM9** in trace
  form (exact, no `E‖A‖`).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

open Matrix Finset

namespace LFPPSmallDisorder

namespace SiteBalance

section ONB

variable {κ : Type} [Fintype κ] [DecidableEq κ]

theorem ob_inner_toLp (v : OrthonormalBasis κ ℝ (EuclideanSpace ℝ κ)) (i : κ) (y : κ → ℝ) :
    inner ℝ (v i) (WithLp.toLp 2 y) = y ⬝ᵥ (v i).ofLp := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp

theorem ob_inner_toLp' (v : OrthonormalBasis κ ℝ (EuclideanSpace ℝ κ)) (i : κ) (y : κ → ℝ) :
    inner ℝ (WithLp.toLp 2 y) (v i) = y ⬝ᵥ (v i).ofLp := by
  rw [real_inner_comm, ob_inner_toLp]

/-- Orthonormality as dot products. -/
theorem ob_dot (v : OrthonormalBasis κ ℝ (EuclideanSpace ℝ κ)) (i i' : κ) :
    (v i).ofLp ⬝ᵥ (v i').ofLp = if i = i' then 1 else 0 := by
  have h := orthonormal_iff_ite.1 v.orthonormal i i'
  rw [EuclideanSpace.inner_eq_star_dotProduct] at h
  simpa [dotProduct_comm] using h

/-- Parseval: `Σ_i (y·v_i)² = y·y`. -/
theorem ob_parseval (v : OrthonormalBasis κ ℝ (EuclideanSpace ℝ κ)) (y : κ → ℝ) :
    ∑ i, (y ⬝ᵥ (v i).ofLp) ^ 2 = y ⬝ᵥ y := by
  have h := v.sum_inner_mul_inner (WithLp.toLp 2 y) (WithLp.toLp 2 y)
  simp only [ob_inner_toLp, ob_inner_toLp'] at h
  rw [EuclideanSpace.inner_eq_star_dotProduct] at h
  simpa [sq] using h

/-- Expansion: `y = Σ_i (y·v_i) v_i`. -/
theorem ob_expand (v : OrthonormalBasis κ ℝ (EuclideanSpace ℝ κ)) (y : κ → ℝ) :
    ∑ i, (y ⬝ᵥ (v i).ofLp) • (v i).ofLp = y := by
  have h := congrArg WithLp.ofLp (v.sum_repr' (WithLp.toLp 2 y))
  simp only [ob_inner_toLp, WithLp.ofLp_sum, WithLp.ofLp_smul] at h
  exact h

/-- **Double Parseval**: `Σ_{i,k} (u_i · X w_k)² = ‖X‖_F²` for orthonormal bases `u`, `w`. -/
theorem sum_sq_dot_mulVec (u w : OrthonormalBasis κ ℝ (EuclideanSpace ℝ κ)) (X : Matrix κ κ ℝ) :
    ∑ i, ∑ k, ((u i).ofLp ⬝ᵥ X *ᵥ (w k).ofLp) ^ 2 = ∑ x, ∑ y, X x y ^ 2 := by
  have h1 : ∀ i, ∑ k, ((u i).ofLp ⬝ᵥ X *ᵥ (w k).ofLp) ^ 2 =
      ∑ y, ((fun x => X x y) ⬝ᵥ (u i).ofLp) ^ 2 := by
    intro i
    simp only [dotProduct_mulVec]
    rw [ob_parseval w]
    simp only [dotProduct, vecMul, sq]
    refine Finset.sum_congr rfl fun y _ => ?_
    congr 1 <;> exact Finset.sum_congr rfl fun x _ => mul_comm _ _
  simp only [h1]
  rw [Finset.sum_comm, Finset.sum_comm (s := Finset.univ) (t := Finset.univ) (f := fun x y => X x y ^ 2)]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [ob_parseval u]
  simp [dotProduct, sq]

/-- `f(A) := Σ_i f(λ_i) v_i v_iᵀ`. -/
def fCalc (v : OrthonormalBasis κ ℝ (EuclideanSpace ℝ κ)) (lam : κ → ℝ) (f : ℝ → ℝ) : Matrix κ κ ℝ :=
  Matrix.of fun x y => ∑ i, f (lam i) * (v i).ofLp x * (v i).ofLp y

theorem fCalc_mulVec (v : OrthonormalBasis κ ℝ (EuclideanSpace ℝ κ)) (lam : κ → ℝ) (f : ℝ → ℝ) (w : κ → ℝ) :
    fCalc v lam f *ᵥ w = ∑ i, (f (lam i) * ((v i).ofLp ⬝ᵥ w)) • (v i).ofLp := by
  funext x
  simp only [fCalc, mulVec, dotProduct, of_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
    Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun y _ => by ring

theorem dot_fCalc_mulVec (v : OrthonormalBasis κ ℝ (EuclideanSpace ℝ κ)) (lam : κ → ℝ) (f : ℝ → ℝ) (i : κ)
    (w : κ → ℝ) : (v i).ofLp ⬝ᵥ fCalc v lam f *ᵥ w = f (lam i) * ((v i).ofLp ⬝ᵥ w) := by
  rw [fCalc_mulVec, dotProduct_sum]
  simp only [dotProduct_smul, smul_eq_mul, ob_dot, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_ite_eq]
  simp

theorem fCalc_mulVec_self (v : OrthonormalBasis κ ℝ (EuclideanSpace ℝ κ)) (lam : κ → ℝ) (f : ℝ → ℝ) (k : κ) :
    fCalc v lam f *ᵥ (v k).ofLp = f (lam k) • (v k).ofLp := by
  rw [fCalc_mulVec]
  simp only [ob_dot, mul_ite, mul_one, mul_zero, ite_smul, zero_smul]
  rw [Finset.sum_ite_eq']
  simp

/-- `(v, λ)` is an orthonormal eigenbasis of `A`. -/
def IsEig (A : Matrix κ κ ℝ) (v : OrthonormalBasis κ ℝ (EuclideanSpace ℝ κ)) (lam : κ → ℝ) : Prop :=
  ∀ i, A *ᵥ (v i).ofLp = lam i • (v i).ofLp

theorem isEig_eigenvectorBasis {A : Matrix κ κ ℝ} (hA : A.IsHermitian) :
    IsEig A hA.eigenvectorBasis hA.eigenvalues := fun i => hA.mulVec_eigenvectorBasis i

theorem dot_mulVec_comm {A : Matrix κ κ ℝ} (hA : A.IsHermitian) (x y : κ → ℝ) :
    x ⬝ᵥ A *ᵥ y = (A *ᵥ x) ⬝ᵥ y := by
  have : Aᵀ = A := by
    have h := hA.eq
    rwa [conjTranspose_eq_transpose_of_trivial] at h
  rw [dotProduct_mulVec, ← mulVec_transpose, this]

/-- **RM7 (a)** (Frobenius–Lipschitz functional calculus): for `L`-Lipschitz `f` and eigenbases of `A` and `B`,
`‖f(A) − f(B)‖_F² ≤ L² ‖A − B‖_F²`. -/
theorem frob_fCalc_sub_le {A B : Matrix κ κ ℝ} (hA : A.IsHermitian)
    {u w : OrthonormalBasis κ ℝ (EuclideanSpace ℝ κ)} {lam mu : κ → ℝ} (hu : IsEig A u lam) (hw : IsEig B w mu)
    {f : ℝ → ℝ} {L : ℝ} (hf : ∀ a b, |f a - f b| ≤ L * |a - b|) :
    ∑ x, ∑ y, (fCalc u lam f - fCalc w mu f) x y ^ 2 ≤ L ^ 2 * ∑ x, ∑ y, (A - B) x y ^ 2 := by
  rw [← sum_sq_dot_mulVec u w, ← sum_sq_dot_mulVec u w, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun k _ => ?_
  have e1 : (u i).ofLp ⬝ᵥ (fCalc u lam f - fCalc w mu f) *ᵥ (w k).ofLp =
      (f (lam i) - f (mu k)) * ((u i).ofLp ⬝ᵥ (w k).ofLp) := by
    rw [sub_mulVec, dotProduct_sub, dot_fCalc_mulVec, fCalc_mulVec_self, dotProduct_smul, smul_eq_mul]
    ring
  have e2 : (u i).ofLp ⬝ᵥ (A - B) *ᵥ (w k).ofLp = (lam i - mu k) * ((u i).ofLp ⬝ᵥ (w k).ofLp) := by
    rw [sub_mulVec, dotProduct_sub, dot_mulVec_comm hA, hu i, hw k, smul_dotProduct, dotProduct_smul,
      smul_eq_mul, smul_eq_mul]
    ring
  rw [e1, e2, mul_pow, mul_pow, ← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
  have h := hf (lam i) (mu k)
  have h0 : 0 ≤ |f (lam i) - f (mu k)| := abs_nonneg _
  calc (f (lam i) - f (mu k)) ^ 2 = |f (lam i) - f (mu k)| ^ 2 := (sq_abs _).symm
    _ ≤ (L * |lam i - mu k|) ^ 2 := pow_le_pow_left₀ h0 h 2
    _ = L ^ 2 * (lam i - mu k) ^ 2 := by rw [mul_pow, sq_abs]

end ONB

section SiteTrace

variable {ι α : Type} [Fintype ι] [Fintype α] [DecidableEq ι] [DecidableEq α]

/-- `Tr(P_j f(A)) = Σ_i f(λ_i) |P_j v_i|²`. -/
def siteTr (v : OrthonormalBasis (ι × α) ℝ (EuclideanSpace ℝ (ι × α))) (lam : ι × α → ℝ) (f : ℝ → ℝ) (j : ι) : ℝ :=
  ∑ i, f (lam i) * ∑ a, (v i).ofLp (j, a) ^ 2

theorem siteTr_eq_diag (v : OrthonormalBasis (ι × α) ℝ (EuclideanSpace ℝ (ι × α))) (lam : ι × α → ℝ)
    (f : ℝ → ℝ) (j : ι) : siteTr v lam f j = ∑ a, fCalc v lam f (j, a) (j, a) := by
  simp only [siteTr, fCalc, of_apply, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun i _ => by ring

/-- The diagonal of one site is part of the Frobenius norm. -/
theorem sum_diag_sq_le (D : Matrix (ι × α) (ι × α) ℝ) (j : ι) :
    ∑ a, D (j, a) (j, a) ^ 2 ≤ ∑ x, ∑ y, D x y ^ 2 := by
  calc ∑ a, D (j, a) (j, a) ^ 2 ≤ ∑ a, ∑ y, D (j, a) y ^ 2 :=
        Finset.sum_le_sum fun a _ => Finset.single_le_sum (f := fun y => D (j, a) y ^ 2)
          (fun y _ => sq_nonneg _) (Finset.mem_univ (j, a))
    _ ≤ ∑ j', ∑ a, ∑ y, D (j', a) y ^ 2 :=
        Finset.single_le_sum (f := fun j' => ∑ a, ∑ y, D (j', a) y ^ 2)
          (fun j' _ => Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun y _ => sq_nonneg _)
          (Finset.mem_univ j)
    _ = ∑ x, ∑ y, D x y ^ 2 := by rw [Fintype.sum_prod_type]

/-- **RM7 (b)** for `P = P_j`: `(Tr P_j f(A) − Tr P_j f(B))² ≤ |α| L² ‖A − B‖_F²`. -/
theorem sq_siteTr_sub_le {A B : Matrix (ι × α) (ι × α) ℝ} (hA : A.IsHermitian)
    {u w : OrthonormalBasis (ι × α) ℝ (EuclideanSpace ℝ (ι × α))} {lam mu : ι × α → ℝ}
    (hu : IsEig A u lam) (hw : IsEig B w mu) {f : ℝ → ℝ} {L : ℝ} (hf : ∀ a b, |f a - f b| ≤ L * |a - b|)
    (j : ι) :
    (siteTr u lam f j - siteTr w mu f j) ^ 2 ≤ Fintype.card α * L ^ 2 * ∑ x, ∑ y, (A - B) x y ^ 2 := by
  set D := fCalc u lam f - fCalc w mu f with hD
  have h1 : siteTr u lam f j - siteTr w mu f j = ∑ a, D (j, a) (j, a) * 1 := by
    rw [siteTr_eq_diag, siteTr_eq_diag, ← Finset.sum_sub_distrib]
    simp [hD]
  have h2 := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun a => D (j, a) (j, a)) (fun _ => (1 : ℝ))
  have h3 := sum_diag_sq_le D j
  have h4 := frob_fCalc_sub_le hA hu hw hf
  rw [← hD] at h4
  simp only [one_pow, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one] at h2
  rw [h1]
  have hc : (0 : ℝ) ≤ Fintype.card α := Nat.cast_nonneg _
  calc (∑ a, D (j, a) (j, a) * 1) ^ 2 ≤ (∑ a, D (j, a) (j, a) ^ 2) * Fintype.card α := by simpa using h2
    _ ≤ (∑ x, ∑ y, D x y ^ 2) * Fintype.card α := mul_le_mul_of_nonneg_right h3 hc
    _ ≤ (L ^ 2 * ∑ x, ∑ y, (A - B) x y ^ 2) * Fintype.card α := mul_le_mul_of_nonneg_right h4 hc
    _ = Fintype.card α * L ^ 2 * ∑ x, ∑ y, (A - B) x y ^ 2 := by ring

/-- **Basis independence** of the site trace (for Lipschitz `f`). -/
theorem siteTr_eq_of_isEig {A : Matrix (ι × α) (ι × α) ℝ} (hA : A.IsHermitian)
    {u w : OrthonormalBasis (ι × α) ℝ (EuclideanSpace ℝ (ι × α))} {lam mu : ι × α → ℝ}
    (hu : IsEig A u lam) (hw : IsEig A w mu) {f : ℝ → ℝ} {L : ℝ} (hf : ∀ a b, |f a - f b| ≤ L * |a - b|)
    (j : ι) : siteTr u lam f j = siteTr w mu f j := by
  have h := sq_siteTr_sub_le hA hu hw hf j
  simp only [sub_self, Matrix.zero_apply, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    Finset.sum_const_zero, mul_zero] at h
  have := pow_eq_zero_iff (n := 2) (two_ne_zero) |>.1 (le_antisymm h (sq_nonneg _))
  linarith

/-- The site shift of a basis: `(v' i)(j, a) = (v i)(ρ j, a)`. -/
def shiftBasis (ρ : ι ≃ ι) (v : OrthonormalBasis (ι × α) ℝ (EuclideanSpace ℝ (ι × α))) :
    OrthonormalBasis (ι × α) ℝ (EuclideanSpace ℝ (ι × α)) :=
  v.map (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (Equiv.prodCongr ρ (Equiv.refl α)).symm)

theorem shiftBasis_apply (ρ : ι ≃ ι) (v : OrthonormalBasis (ι × α) ℝ (EuclideanSpace ℝ (ι × α)))
    (i : ι × α) (x : ι × α) : (shiftBasis ρ v i).ofLp x = (v i).ofLp (ρ x.1, x.2) := by
  simp only [shiftBasis, OrthonormalBasis.map_apply, LinearIsometryEquiv.piLpCongrLeft_apply,
    Equiv.piCongrLeft'_apply, Equiv.symm_symm]
  rfl

theorem isEig_shiftBasis {A : Matrix (ι × α) (ι × α) ℝ} (ρ : ι ≃ ι)
    {v : OrthonormalBasis (ι × α) ℝ (EuclideanSpace ℝ (ι × α))} {lam : ι × α → ℝ} (hv : IsEig A v lam) :
    IsEig (A.submatrix (Equiv.prodCongr ρ (Equiv.refl α)) (Equiv.prodCongr ρ (Equiv.refl α)))
      (shiftBasis ρ v) lam := by
  intro i
  funext x
  have h := congrFun (hv i) (ρ x.1, x.2)
  simp only [mulVec, dotProduct, submatrix_apply, Pi.smul_apply, smul_eq_mul, shiftBasis_apply] at h ⊢
  rw [← h]
  exact Equiv.sum_comp (Equiv.prodCongr ρ (Equiv.refl α))
    (fun y => A (ρ x.1, x.2) y * (v i).ofLp y)

/-- **Equivariance** (deterministic half of RM10): if `B = A` conjugated by the site permutation `ρ`, then
`Tr(P_j f(B)) = Tr(P_{ρ j} f(A))` for any eigenbases. -/
theorem siteTr_submatrix_prodCongr {A : Matrix (ι × α) (ι × α) ℝ} (hA : A.IsHermitian) (ρ : ι ≃ ι)
    {v w : OrthonormalBasis (ι × α) ℝ (EuclideanSpace ℝ (ι × α))} {lam mu : ι × α → ℝ} (hv : IsEig A v lam)
    (hw : IsEig (A.submatrix (Equiv.prodCongr ρ (Equiv.refl α)) (Equiv.prodCongr ρ (Equiv.refl α))) w mu)
    {f : ℝ → ℝ} {L : ℝ} (hf : ∀ a b, |f a - f b| ≤ L * |a - b|) (j : ι) :
    siteTr w mu f j = siteTr v lam f (ρ j) := by
  have hB : (A.submatrix (Equiv.prodCongr ρ (Equiv.refl α)) (Equiv.prodCongr ρ (Equiv.refl α))).IsHermitian :=
    hA.submatrix _
  rw [siteTr_eq_of_isEig hB hw (isEig_shiftBasis ρ hv) hf j]
  simp only [siteTr, shiftBasis_apply]

end SiteTrace

section SpecSub

variable {κ : Type} [Fintype κ] [DecidableEq κ]

/-- The spectral subspace `{x : x ⊥ v_i whenever λ_i < a}`. -/
def specSub (v : OrthonormalBasis κ ℝ (EuclideanSpace ℝ κ)) (lam : κ → ℝ) (a : ℝ) : Submodule ℝ (κ → ℝ) :=
  LinearMap.ker (Matrix.mulVecLin (Matrix.of fun (i : {i // lam i < a}) (x : κ) => (v i.1).ofLp x))

theorem mem_specSub {v : OrthonormalBasis κ ℝ (EuclideanSpace ℝ κ)} {lam : κ → ℝ} {a : ℝ} {x : κ → ℝ} :
    x ∈ specSub v lam a ↔ ∀ i, lam i < a → x ⬝ᵥ (v i).ofLp = 0 := by
  constructor
  · intro hx i hi
    have := congrFun (LinearMap.mem_ker.1 hx) ⟨i, hi⟩
    rw [dotProduct_comm]
    simpa [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct] using this
  · intro h
    refine LinearMap.mem_ker.2 (funext fun i => ?_)
    have := h i.1 i.2
    rw [dotProduct_comm] at this
    simpa [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct] using this

/-- The quadratic form in an eigenbasis: `x·Ax = Σ_i λ_i (x·v_i)²`. -/
theorem dot_mulVec_eq_sum_isEig {A : Matrix κ κ ℝ} {v : OrthonormalBasis κ ℝ (EuclideanSpace ℝ κ)}
    {lam : κ → ℝ} (hv : IsEig A v lam) (x : κ → ℝ) :
    x ⬝ᵥ A *ᵥ x = ∑ i, lam i * (x ⬝ᵥ (v i).ofLp) ^ 2 := by
  have hAx : A *ᵥ x = ∑ i, ((x ⬝ᵥ (v i).ofLp) * lam i) • (v i).ofLp := by
    conv_lhs => rw [← ob_expand v x]
    rw [Matrix.mulVec_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Matrix.mulVec_smul, hv i, smul_smul]
  rw [hAx, dotProduct_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [dotProduct_smul, smul_eq_mul]
  ring

/-- The form is `≥ a` on the spectral subspace. -/
theorem le_dot_mulVec_of_mem_specSub {A : Matrix κ κ ℝ} {v : OrthonormalBasis κ ℝ (EuclideanSpace ℝ κ)}
    {lam : κ → ℝ} (hv : IsEig A v lam) {a : ℝ} {x : κ → ℝ} (hx : x ∈ specSub v lam a) :
    a * (x ⬝ᵥ x) ≤ x ⬝ᵥ A *ᵥ x := by
  rw [dot_mulVec_eq_sum_isEig hv, ← ob_parseval v x, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  by_cases hi : lam i < a
  · rw [mem_specSub.1 hx i hi]; simp
  · exact mul_le_mul_of_nonneg_right (not_lt.1 hi) (sq_nonneg _)

/-- `dim specSub ≥ #{i : a ≤ λ_i}`. -/
theorem card_le_finrank_specSub (v : OrthonormalBasis κ ℝ (EuclideanSpace ℝ κ)) (lam : κ → ℝ) (a : ℝ) :
    (Finset.univ.filter fun i => a ≤ lam i).card ≤ Module.finrank ℝ (specSub v lam a) := by
  set Lm := Matrix.mulVecLin (Matrix.of fun (i : {i // lam i < a}) (x : κ) => (v i.1).ofLp x)
  have h1 := Lm.finrank_range_add_finrank_ker
  have h2 := Submodule.finrank_le (LinearMap.range Lm)
  rw [Module.finrank_fintype_fun_eq_card] at h1 h2
  have h3 : (Finset.univ.filter fun i => a ≤ lam i).card + Fintype.card {i // lam i < a} = Fintype.card κ := by
    rw [Fintype.card_subtype, ← Finset.card_union_of_disjoint]
    · congr 1
      ext i
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun _ => trivial, fun _ => le_or_gt a (lam i)⟩
    · rw [Finset.disjoint_filter]
      intro i _ h1 h2
      linarith
  show _ ≤ Module.finrank ℝ (LinearMap.ker Lm)
  omega

/-- **The count is at most the number of eigenvalues above the threshold.** -/
theorem edgeCountOn_top_le_card {A : Matrix κ κ ℝ} {v : OrthonormalBasis κ ℝ (EuclideanSpace ℝ κ)}
    {lam : κ → ℝ} (hv : IsEig A v lam) (thr : ℝ) :
    edgeCountOn ⊤ A thr ≤ (Finset.univ.filter fun i => thr ≤ lam i).card := by
  obtain ⟨W, -, hWk, hW⟩ := SpectralPoint.exists_edgeCountOn_witness ⊤ A thr
  set I := {i // thr ≤ lam i}
  set Lm : (κ → ℝ) →ₗ[ℝ] (I → ℝ) := Matrix.mulVecLin (Matrix.of fun (i : I) (x : κ) => (v i.1).ofLp x)
  have hinj : Function.Injective (Lm.domRestrict W) := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    rintro ⟨x, hxW⟩ hx
    have hx0 : ∀ i, thr ≤ lam i → x ⬝ᵥ (v i).ofLp = 0 := by
      intro i hi
      have := congrFun (LinearMap.mem_ker.1 hx) ⟨i, hi⟩
      rw [dotProduct_comm]
      simpa [Lm, Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct] using this
    have h1 := hW x hxW
    rw [dot_mulVec_eq_sum_isEig hv, ← ob_parseval v x, Finset.mul_sum] at h1
    -- every term of `Σ (λ_i - thr) (x·v_i)²` is `≤ 0`, and the sum is `≥ 0`
    have h2 : ∀ i, (lam i - thr) * (x ⬝ᵥ (v i).ofLp) ^ 2 ≤ 0 := by
      intro i
      by_cases hi : thr ≤ lam i
      · rw [hx0 i hi]; simp
      · exact mul_nonpos_of_nonpos_of_nonneg (by linarith [not_le.1 hi]) (sq_nonneg _)
    have h3 : 0 ≤ ∑ i, (lam i - thr) * (x ⬝ᵥ (v i).ofLp) ^ 2 := by
      have : ∑ i, (lam i - thr) * (x ⬝ᵥ (v i).ofLp) ^ 2 =
          ∑ i, lam i * (x ⬝ᵥ (v i).ofLp) ^ 2 - ∑ i, thr * (x ⬝ᵥ (v i).ofLp) ^ 2 := by
        rw [← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun i _ => by ring
      linarith
    have h4 : ∀ i, (lam i - thr) * (x ⬝ᵥ (v i).ofLp) ^ 2 = 0 := by
      intro i
      have := (Finset.sum_eq_zero_iff_of_nonpos fun i _ => h2 i).1
        (le_antisymm (Finset.sum_nonpos fun i _ => h2 i) h3) i (Finset.mem_univ i)
      exact this
    have h5 : ∀ i, x ⬝ᵥ (v i).ofLp = 0 := by
      intro i
      by_cases hi : thr ≤ lam i
      · exact hx0 i hi
      · have h := h4 i
        have hne : lam i - thr ≠ 0 := by linarith [not_le.1 hi]
        exact pow_eq_zero_iff two_ne_zero |>.1 ((mul_eq_zero.1 h).resolve_left hne)
    have hx' : x = 0 := by
      rw [← ob_expand v x]
      simp [h5]
    simp [hx']
  have h := LinearMap.finrank_le_finrank_of_injective hinj
  rw [Module.finrank_fintype_fun_eq_card, Fintype.card_subtype] at h
  rw [← hWk]
  exact h

/-- For a dot-orthonormal family inside the spectral subspace, every coordinate has
`Σ_l φ_l(x)² ≤ Σ_{λ_i ≥ a} v_i(x)²` (the trace of the projection onto `span φ` is dominated). -/
theorem sum_sq_le_of_mem_specSub {v : OrthonormalBasis κ ℝ (EuclideanSpace ℝ κ)} {lam : κ → ℝ} {a : ℝ}
    {k : ℕ} {φ : Fin k → κ → ℝ} (hφ : ∀ l l', φ l ⬝ᵥ φ l' = if l = l' then 1 else 0)
    (hmem : ∀ l, φ l ∈ specSub v lam a) (x : κ) :
    ∑ l, φ l x ^ 2 ≤ ∑ i ∈ Finset.univ.filter (fun i => a ≤ lam i), (v i).ofLp x ^ 2 := by
  set I := Finset.univ.filter (fun i => a ≤ lam i) with hI
  set z : κ → ℝ := ∑ i ∈ I, (v i).ofLp x • (v i).ofLp with hz
  have hφz : ∀ l, φ l x = z ⬝ᵥ φ l := by
    intro l
    have h1 := congrFun (ob_expand v (φ l)) x
    rw [Finset.sum_apply] at h1
    rw [← h1, hz, sum_dotProduct]
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i => a ≤ lam i)]
    have h0 : ∑ i ∈ Finset.univ.filter (fun i => ¬ a ≤ lam i),
        ((φ l ⬝ᵥ (v i).ofLp) • (v i).ofLp) x = 0 := by
      refine Finset.sum_eq_zero fun i hi => ?_
      have hi' : lam i < a := not_le.1 (Finset.mem_filter.1 hi).2
      rw [mem_specSub.1 (hmem l) i hi']
      simp
    rw [h0, add_zero]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Pi.smul_apply, smul_eq_mul, smul_dotProduct]
    rw [dotProduct_comm]
    ring
  have hzz : z ⬝ᵥ z = ∑ i ∈ I, (v i).ofLp x ^ 2 := by
    rw [hz, sum_dotProduct]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [smul_dotProduct, dotProduct_sum]
    simp only [dotProduct_smul, smul_eq_mul, ob_dot, mul_ite, mul_one, mul_zero]
    rw [Finset.sum_ite_eq]
    simp only [hi, ↓reduceIte]
    ring
  calc ∑ l, φ l x ^ 2 = ∑ l, (z ⬝ᵥ φ l) ^ 2 := Finset.sum_congr rfl fun l _ => by rw [hφz l]
    _ ≤ z ⬝ᵥ z := sum_dot_sq_le hφ z
    _ = _ := hzz

/-- Every subspace of `κ → ℝ` has a dot-orthonormal basis family indexed by `Fin (finrank W)`. -/
theorem exists_orthonormal_family (W : Submodule ℝ (κ → ℝ)) :
    ∃ φ : Fin (Module.finrank ℝ W) → κ → ℝ, (∀ l, φ l ∈ W) ∧
      ∀ l l', φ l ⬝ᵥ φ l' = if l = l' then 1 else 0 := by
  set e : EuclideanSpace ℝ κ ≃ₗ[ℝ] (κ → ℝ) := WithLp.linearEquiv 2 ℝ (κ → ℝ) with he
  set W' : Submodule ℝ (EuclideanSpace ℝ κ) := W.map e.symm.toLinearMap with hW'
  have hdim : Module.finrank ℝ W' = Module.finrank ℝ W := (e.symm.submoduleMap W).finrank_eq.symm
  set b := (stdOrthonormalBasis ℝ W').reindex (finCongr hdim) with hb
  refine ⟨fun l => ((b l : W') : EuclideanSpace ℝ κ).ofLp, fun l => ?_, fun l l' => ?_⟩
  · obtain ⟨y, hy, hy'⟩ := Submodule.mem_map.1 (b l).2
    have : ((b l : W') : EuclideanSpace ℝ κ).ofLp = y := by
      rw [← hy']
      rfl
    show ((b l : W') : EuclideanSpace ℝ κ).ofLp ∈ W
    rw [this]
    exact hy
  · have h := orthonormal_iff_ite.1 b.orthonormal l l'
    rw [Submodule.coe_inner, EuclideanSpace.inner_eq_star_dotProduct] at h
    simpa [dotProduct_comm] using h

end SpecSub

end SiteBalance

end LFPPSmallDisorder
