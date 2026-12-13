import LFPPSmallDisorder.Defs.Hess
import LFPPSmallDisorder.Hess.Tensor
import LFPPSmallDisorder.Hess.HessLaw

/-!
# H4b — The law of the restricted Hessian (`HESS:lemT5`, LS-HESS Lemma T5(a))

Packet P-LS-H4b of `planning/PACKETS-LS.md` (ruling LS18; LS-HESS §4, §9 HT4; blueprint `blueprint/LS-HESS.md`
L291–L307). The statement is the one type-checked as `H4bRestrictedHessLawStatement` in
`planning/drafts/P-LS-H7/RepairStatements.lean`; the definitions `projBasis`, `restrHessMat`, `restrGoeMat` are moved
here from that file unchanged.

**Lemma T5(a).** Fix `u ∈ (ℝ^m)^M` with `|u_j|² = pm` for all `j`. In the projected bases `P_{u_j} e_a`, the
restricted Hessian `(D²H_j(u_j)[P_{u_j}e_a, P_{u_j}e_b])` (block diagonal over the sites `j`) of the polynomial site fields
`H_j = polyField m K c (polySite m M K J j)`, `J` standard Gaussian, has the law of the same compression
`(σ_p (P_{u_j}e_a)ᵀ G_j (P_{u_j}e_b))` of `σ_p ⊕_j G_j`, `G_j = goeBlocks` independent `GOE(m)`, `σ_p = √ξ_K''(p)`.
(The elastic part `−tL⊗I` is deterministic and is the same on both sides; it is not part of the statement.)

**Proof (Gram form; no independence or Gaussian-ext bookkeeping).**
* `stdGaussian_map_gram_eq`: the law of `z ↦ (⟪f i, z⟫)_i` under `stdGaussian E` depends only on the Gram matrix
  `⟪f i, f k⟫` (`Measure.ext_of_charFun` on `EuclideanSpace ℝ ι` with `charFun_stdGaussian`);
  `stdGaussian_map_gram_matrix_eq` is the matrix-valued form.
* `restrHessMat_eq`: entry `(x, y)` of the restricted Hessian is `⟪restrHessVec x y, J⟫`, the vector being
  `D²ψ(u_j)[P e_a, P e_b]` embedded at site `j` (`siteEmbed`), by `iteratedFDeriv_polyField_apply_inner`.
* `restrGoeMat_eq` + `stdCoord_map_comp_toLp` (`map_pi_eq_stdGaussian`): entry `(x, y)` of the GOE model is
  `⟪restrGoeVec x y, ζ⟫`, the vector being `σ/√(2m) (v ⊗ w + w ⊗ v)` (`symVec`) embedded at site `j`.
* `inner_restrHessVec_eq` (Gram identity): different sites are orthogonal on both sides (`inner_siteEmbed_siteEmbed`);
  on one site, Lemma T4 (`inner_iteratedFDeriv_two_of_kernel`, with `P_{u_j}e_a ⊥ u_j`, `inner_projBasis`) gives
  `(ξ_K''(p)/m)[(v₁·v₃)(v₂·v₄) + (v₁·v₄)(v₂·v₃)]`, and `inner_symVec` gives `σ_p²/(2m) · 2[…]`, equal since
  `σ_p² = ξ_K''(p) ≥ 0` (`hessXi2_nonneg`; `p ≥ 0` because `pm = |u_j|²`).

The bases `P_{u_j} e_a` are not orthonormal; the Gram form needs no orthonormality.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Complex

namespace LFPPSmallDisorder

open HigherDimLFPP (Rd)

/-! ### Gram laws of standard Gaussian vectors -/

/-- `‖Σ_i t_i v_i‖² = Σ_i Σ_k t_i t_k ⟪v_i, v_k⟫`. -/
theorem norm_sq_sum_smul_eq {ι G : Type*} [Fintype ι] [NormedAddCommGroup G] [InnerProductSpace ℝ G]
    (t : ι → ℝ) (v : ι → G) :
    ‖∑ i, t i • v i‖ ^ 2 = ∑ i, ∑ k, t i * t k * inner ℝ (v i) (v k) := by
  rw [← real_inner_self_eq_norm_sq, sum_inner]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [inner_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [real_inner_smul_left, real_inner_smul_right]; ring

section Gram

variable {ι E F : Type*} [Fintype ι]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F]

omit [Fintype ι] [FiniteDimensional ℝ E] in
theorem measurable_inner_family (f : ι → E) : Measurable (fun (z : E) (i : ι) => inner ℝ (f i) z) :=
  measurable_pi_iff.mpr fun _ => (continuous_const.inner continuous_id).measurable

/-- `charFun` of the law of `(⟪f i, z⟫)_i` under `stdGaussian E` (on `EuclideanSpace ℝ ι`). -/
theorem charFun_map_inner_family (f : ι → E) (t : EuclideanSpace ℝ ι) :
    charFun ((stdGaussian E).map (WithLp.toLp 2 ∘ fun (z : E) (i : ι) => inner ℝ (f i) z)) t
      = cexp (-‖∑ i, t i • f i‖ ^ 2 / 2) := by
  have hm : Measurable (WithLp.toLp 2 ∘ fun (z : E) (i : ι) => inner ℝ (f i) z) :=
    (by fun_prop : Measurable (WithLp.toLp 2 : (ι → ℝ) → EuclideanSpace ℝ ι)).comp
      (measurable_inner_family f)
  rw [charFun_apply, integral_map hm.aemeasurable (by fun_prop)]
  have key : ∀ z : E, inner ℝ ((WithLp.toLp 2 ∘ fun (z : E) (i : ι) => inner ℝ (f i) z) z) t
      = inner ℝ z (∑ i, t i • f i) := by
    intro z
    rw [inner_sum, PiLp.inner_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [real_inner_smul_right, real_inner_comm]
  simp_rw [key]
  rw [← charFun_apply, charFun_stdGaussian]

/-- The law of `(⟪f i, z⟫)_i` under `stdGaussian E` depends only on the Gram matrix `⟪f i, f k⟫`. -/
theorem stdGaussian_map_gram_eq (f : ι → E) (g : ι → F)
    (h : ∀ i k, inner ℝ (f i) (f k) = inner ℝ (g i) (g k)) :
    (stdGaussian E).map (fun z i => inner ℝ (f i) z) = (stdGaussian F).map (fun z i => inner ℝ (g i) z) := by
  refine (MeasurableEquiv.toLp 2 (ι → ℝ)).map_measurableEquiv_injective ?_
  rw [MeasurableEquiv.coe_toLp, Measure.map_map (by fun_prop) (measurable_inner_family f),
    Measure.map_map (by fun_prop) (measurable_inner_family g)]
  refine Measure.ext_of_charFun (funext fun t => ?_)
  rw [charFun_map_inner_family, charFun_map_inner_family]
  have hfg : ‖∑ i, t i • f i‖ = ‖∑ i, t i • g i‖ := by
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
    rw [norm_sq_sum_smul_eq, norm_sq_sum_smul_eq]
    simp_rw [h]
  rw [hfg]

/-- Matrix form of `stdGaussian_map_gram_eq`. -/
theorem stdGaussian_map_gram_matrix_eq {α β : Type*} [Fintype α] [Fintype β] (f : α → β → E) (g : α → β → F)
    (h : ∀ a b a' b', inner ℝ (f a b) (f a' b') = inner ℝ (g a b) (g a' b')) :
    (stdGaussian E).map (fun z => Matrix.of fun a b => inner ℝ (f a b) z)
      = (stdGaussian F).map (fun z => Matrix.of fun a b => inner ℝ (g a b) z) := by
  have hc : Measurable (fun (v : α × β → ℝ) => Matrix.of fun a b => v (a, b)) :=
    Measurable.of_eval_matrix _ fun a b => measurable_pi_apply (a, b)
  have e1 : (fun z : E => Matrix.of fun a b => inner ℝ (f a b) z)
      = (fun (v : α × β → ℝ) => Matrix.of fun a b => v (a, b))
        ∘ (fun z (q : α × β) => inner ℝ (f q.1 q.2) z) := rfl
  have e2 : (fun z : F => Matrix.of fun a b => inner ℝ (g a b) z)
      = (fun (v : α × β → ℝ) => Matrix.of fun a b => v (a, b))
        ∘ (fun z (q : α × β) => inner ℝ (g q.1 q.2) z) := rfl
  rw [e1, e2, ← Measure.map_map hc (measurable_inner_family _), ← Measure.map_map hc (measurable_inner_family _),
    stdGaussian_map_gram_eq (fun q : α × β => f q.1 q.2) (fun q => g q.1 q.2) (fun q q' => h _ _ _ _)]

end Gram

/-- `stdCoord κ` pushed forward by `G ∘ toLp` is `stdGaussian` pushed forward by `G`. -/
theorem stdCoord_map_comp_toLp {κ : Type} [Fintype κ] {Y : Type*} [MeasurableSpace Y]
    {G : EuclideanSpace ℝ κ → Y} (hG : Measurable G) :
    (stdCoord κ).map (G ∘ WithLp.toLp 2) = (stdGaussian (EuclideanSpace ℝ κ)).map G := by
  rw [← Measure.map_map hG (by fun_prop), stdCoord, map_pi_eq_stdGaussian]

/-! ### Site embeddings and symmetric tensors -/

/-- The embedding of `ℝ^ι` as site `j` of `⊕_{j < M} ℝ^ι`. -/
def siteEmbed {M : ℕ} {ι : Type*} (j : Fin M) (w : EuclideanSpace ℝ ι) : EuclideanSpace ℝ (Fin M × ι) :=
  WithLp.toLp 2 fun q => if q.1 = j then w q.2 else 0

theorem inner_siteEmbed_left {M : ℕ} {ι : Type*} [Fintype ι] (j : Fin M) (w : EuclideanSpace ℝ ι)
    (z : EuclideanSpace ℝ (Fin M × ι)) :
    inner ℝ (siteEmbed j w) z = inner ℝ w (WithLp.toLp 2 fun i => z (j, i)) := by
  simp only [PiLp.inner_apply, Fintype.sum_prod_type, siteEmbed]
  rw [Finset.sum_eq_single j]
  · simp
  · intro b _ hb; simp [hb]
  · simp

theorem inner_siteEmbed_siteEmbed {M : ℕ} {ι : Type*} [Fintype ι] (j j' : Fin M) (w w' : EuclideanSpace ℝ ι) :
    inner ℝ (siteEmbed j w) (siteEmbed j' w') = if j = j' then inner ℝ w w' else 0 := by
  rw [inner_siteEmbed_left]
  split_ifs with hj
  · subst hj
    congr 1
    ext i
    simp [siteEmbed]
  · have h0 : (WithLp.toLp 2 fun i => (siteEmbed j' w') (j, i)) = 0 := by
      ext i
      simp [siteEmbed, hj]
    rw [h0, inner_zero_right]

/-- `v ⊗ w + w ⊗ v` as a vector of `ℝ^{m × m}`. -/
def symVec {m : ℕ} (v w : Rd m) : EuclideanSpace ℝ (Fin m × Fin m) :=
  WithLp.toLp 2 fun q => v q.1 * w q.2 + v q.2 * w q.1

theorem sum_sum_mul_swap {m : ℕ} (X Y : Fin m → ℝ) : ∑ a, ∑ b, X b * Y a = (∑ a, X a) * ∑ b, Y b := by
  rw [Finset.sum_comm, Finset.sum_mul_sum]

/-- `⟪v₁ ⊗ v₂ + v₂ ⊗ v₁, v₃ ⊗ v₄ + v₄ ⊗ v₃⟫ = 2[(v₁·v₃)(v₂·v₄) + (v₁·v₄)(v₂·v₃)]`. -/
theorem inner_symVec {m : ℕ} (v₁ v₂ v₃ v₄ : Rd m) :
    inner ℝ (symVec v₁ v₂) (symVec v₃ v₄)
      = 2 * (inner ℝ v₁ v₃ * inner ℝ v₂ v₄ + inner ℝ v₁ v₄ * inner ℝ v₂ v₃) := by
  simp only [PiLp.inner_apply, Fintype.sum_prod_type, symVec, RCLike.inner_apply, conj_trivial]
  have c1 : ∀ X Y : Rd m, ∑ x, X x * Y x = ∑ x, Y x * X x :=
    fun X Y => Finset.sum_congr rfl fun _ _ => mul_comm _ _
  have e : ∀ a b : Fin m, (v₃ a * v₄ b + v₃ b * v₄ a) * (v₁ a * v₂ b + v₁ b * v₂ a)
      = (v₁ a * v₃ a) * (v₂ b * v₄ b) + (v₁ a * v₄ a) * (v₂ b * v₃ b)
        + ((v₁ b * v₄ b) * (v₂ a * v₃ a) + (v₁ b * v₃ b) * (v₂ a * v₄ a)) := by
    intro a b; ring
  simp_rw [e, Finset.sum_add_distrib, ← Finset.sum_mul_sum, sum_sum_mul_swap]
  rw [c1 v₃ v₁, c1 v₄ v₂, c1 v₄ v₁, c1 v₃ v₂]
  ring

/-- `⟪v ⊗ w + w ⊗ v, z⟫ = Σ_a Σ_b v_a (z_{ab} + z_{ba}) w_b`. -/
theorem inner_symVec_left {m : ℕ} (v w : Rd m) (z : EuclideanSpace ℝ (Fin m × Fin m)) :
    inner ℝ (symVec v w) z = ∑ a, ∑ b, v a * (z (a, b) + z (b, a)) * w b := by
  simp only [PiLp.inner_apply, Fintype.sum_prod_type, symVec, RCLike.inner_apply, conj_trivial]
  have e1 : ∑ a, ∑ b, z (a, b) * (v a * w b + v b * w a)
      = ∑ a, ∑ b, v a * z (a, b) * w b + ∑ a, ∑ b, v b * z (a, b) * w a := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun b _ => ?_
    ring
  have e2 : ∑ a, ∑ b, v a * (z (a, b) + z (b, a)) * w b
      = ∑ a, ∑ b, v a * z (a, b) * w b + ∑ a, ∑ b, v a * z (b, a) * w b := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun b _ => ?_
    ring
  rw [e1, e2, Finset.sum_comm (f := fun a b => v b * z (a, b) * w a)]

/-! ### The projected basis and `ξ_K''` -/

/-- `P_{u} e_a`: the `a`-th basis vector projected onto `u^⊥` (for `u = 0` it is `e_a`, since `x / 0 = 0`). -/
def projBasis {m : ℕ} (u : Rd m) (a : Fin m) : Rd m :=
  EuclideanSpace.single a 1 - (u a / ‖u‖ ^ 2) • u

/-- `u · P_u e_a = 0`. -/
theorem inner_projBasis {m : ℕ} (u : Rd m) (a : Fin m) : inner ℝ u (projBasis u a) = 0 := by
  rw [projBasis, inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq,
    EuclideanSpace.inner_single_right]
  by_cases hu : ‖u‖ = 0
  · have h0 : u = 0 := norm_eq_zero.1 hu
    simp [h0]
  · field_simp
    simp

/-- `ξ_K''(p) ≥ 0` for `c_k ≥ 0` and `p ≥ 0`. -/
theorem hessXi2_nonneg (c : ℕ → ℝ) (hc : ∀ k, 0 ≤ c k) (K : ℕ) {p : ℝ} (hp : 0 ≤ p) : 0 ≤ hessXi2 c K p := by
  unfold hessXi2
  refine Finset.sum_nonneg fun k _ => ?_
  rcases k with _ | k
  · simp
  · have h1 : (0 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) - 1 := by push_cast; linarith [(k.cast_nonneg : (0 : ℝ) ≤ k)]
    exact mul_nonneg (mul_nonneg (mul_nonneg (hc _) (Nat.cast_nonneg _)) h1) (pow_nonneg hp _)

/-! ### The restricted Hessian and its GOE model -/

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

/-- The vector of `⊕_j E_{m,K}` representing the entry `(x, y)` of `restrHessMat` (`restrHessMat_eq`). -/
def restrHessVec (m M K : ℕ) (c : ℕ → ℝ) (u : Fin M → Rd m) (x y : Fin M × Fin m) :
    EuclideanSpace ℝ (Fin M × polyIdx m K) :=
  if x.1 = y.1 then siteEmbed x.1 (iteratedFDeriv ℝ 2 (polyFeat m K c) (u x.1)
    ![projBasis (u x.1) x.2, projBasis (u x.1) y.2]) else 0

/-- The vector of `ℝ^{M × m × m}` representing the entry `(x, y)` of `restrGoeMat` (`restrGoeMat_eq`). -/
def restrGoeVec (m M : ℕ) (σ : ℝ) (u : Fin M → Rd m) (x y : Fin M × Fin m) :
    EuclideanSpace ℝ (Fin M × Fin m × Fin m) :=
  if x.1 = y.1 then siteEmbed x.1 ((σ / Real.sqrt (2 * m)) •
    symVec (projBasis (u x.1) x.2) (projBasis (u x.1) y.2)) else 0

/-- Every entry of the restricted Hessian is a linear functional `⟪restrHessVec x y, J⟫` of `J`. -/
theorem restrHessMat_eq (m M K : ℕ) (c : ℕ → ℝ) (u : Fin M → Rd m) :
    restrHessMat m M K c u = fun J => Matrix.of fun x y => inner ℝ (restrHessVec m M K c u x y) J := by
  funext J
  ext x y
  simp only [restrHessMat, restrHessVec, Matrix.of_apply]
  split_ifs
  · rw [inner_siteEmbed_left, iteratedFDeriv_polyField_apply_inner]
    rfl
  · simp

/-- Every entry of the GOE model is a linear functional `⟪restrGoeVec x y, ζ⟫` of the coordinates `ζ`. -/
theorem restrGoeMat_eq (m M : ℕ) (σ : ℝ) (u : Fin M → Rd m) :
    restrGoeMat m M σ u
      = (fun z => Matrix.of fun x y => inner ℝ (restrGoeVec m M σ u x y) z) ∘ WithLp.toLp 2 := by
  funext ζ
  ext x y
  simp only [Function.comp_apply, restrGoeMat, restrGoeVec, Matrix.of_apply]
  split_ifs
  · rw [inner_siteEmbed_left, real_inner_smul_left, inner_symVec_left]
    simp only [goeBlocks, Matrix.of_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    ring
  · simp

/-- **Gram identity.** For `|u_j|² = pm`, the entry vectors of the restricted Hessian and of the GOE model with
`σ = √ξ_K''(p)` have the same Gram matrix (Lemma T4 against the `GOE` covariance). -/
theorem inner_restrHessVec_eq (m M K : ℕ) (hm : 1 ≤ m) (c : ℕ → ℝ) (hc : ∀ k, 0 ≤ c k) (u : Fin M → Rd m)
    (p : ℝ) (hu : ∀ j, ‖u j‖ ^ 2 = p * m) (x y x' y' : Fin M × Fin m) :
    inner ℝ (restrHessVec m M K c u x y) (restrHessVec m M K c u x' y')
      = inner ℝ (restrGoeVec m M (Real.sqrt (hessXi2 c K p)) u x y)
          (restrGoeVec m M (Real.sqrt (hessXi2 c K p)) u x' y') := by
  obtain ⟨j₁, a₁⟩ := x
  obtain ⟨j₂, a₂⟩ := y
  obtain ⟨j₃, a₃⟩ := x'
  obtain ⟨j₄, a₄⟩ := y'
  simp only [restrHessVec, restrGoeVec]
  by_cases h12 : j₁ = j₂
  · by_cases h34 : j₃ = j₄
    · subst h12
      subst h34
      simp only [↓reduceIte, inner_siteEmbed_siteEmbed]
      split_ifs with h13
      · subst h13
        have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
        have hp : 0 ≤ p := by
          have h := hu j₁
          have : 0 ≤ p * m := h ▸ sq_nonneg _
          exact nonneg_of_mul_nonneg_left this hm0
        have hσ : Real.sqrt (hessXi2 c K p) ^ 2 = hessXi2 c K p := Real.sq_sqrt (hessXi2_nonneg c hc K hp)
        have hs : Real.sqrt (2 * m) ^ 2 = 2 * m := Real.sq_sqrt (by positivity)
        rw [inner_iteratedFDeriv_two_of_kernel m K hm c (polyFeat m K c) (contDiff_polyFeat m K c)
            (inner_polyFeat m K c hc) (u j₁) _ _ _ _ p (hu j₁) (inner_projBasis _ _) (inner_projBasis _ _)
            (inner_projBasis _ _) (inner_projBasis _ _),
          real_inner_smul_left, real_inner_smul_right, inner_symVec]
        change hessXi2 c K p / m * _ = _
        have key : ∀ a b Y : ℝ, a / b * (a / b * Y) = a ^ 2 / b ^ 2 * Y := fun a b Y => by ring
        rw [key, hσ, hs]
        field_simp
      · rfl
    · simp [h34]
  · simp [h12]

/-- **H4b** (`HESS:lemT5`, LS-HESS Lemma T5(a)): at `u` with `|u_j|² = pm` for all `j`, the restricted Hessian of the
polynomial site fields, written in the projected bases `P_{u_j} e_a`, has the law of the same compression of
`σ_p ⊕_j G_j`, `G_j` independent `GOE(m)`, `σ_p = √ξ_K''(p)`. -/
theorem P_H4b_restrictedHess_law (m M K : ℕ) (hm : 1 ≤ m) (c : ℕ → ℝ) (hc : ∀ k, 0 ≤ c k) (u : Fin M → Rd m) (p : ℝ)
    (hu : ∀ j, ‖u j‖ ^ 2 = p * m) :
    (stdGaussian (EuclideanSpace ℝ (Fin M × polyIdx m K))).map (restrHessMat m M K c u)
      = (stdCoord (Fin M × Fin m × Fin m)).map (restrGoeMat m M (Real.sqrt (hessXi2 c K p)) u) := by
  have hG : Measurable (fun z : EuclideanSpace ℝ (Fin M × Fin m × Fin m) =>
      Matrix.of fun x y => inner ℝ (restrGoeVec m M (Real.sqrt (hessXi2 c K p)) u x y) z) :=
    Measurable.of_eval_matrix _ fun _ _ => (continuous_const.inner continuous_id).measurable
  rw [restrGoeMat_eq, stdCoord_map_comp_toLp hG, restrHessMat_eq]
  exact stdGaussian_map_gram_matrix_eq _ _ (inner_restrHessVec_eq m M K hm c hc u p hu)

end LFPPSmallDisorder
