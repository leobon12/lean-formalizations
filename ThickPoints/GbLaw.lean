import ThickPoints.GbProduct

/-!
# The law of the vector made from adapted directions
-/

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Matrix

namespace ThickPoints.Gb

/-- A square root of the remaining covariance. -/
theorem exists_root {κ J X : Type*} [Fintype κ] [Fintype J] [Fintype X] [DecidableEq X] (C : Matrix X X ℝ) (hC : C.IsSymm) (f : κ → J → X → ℝ)
    (h : ∀ a : X → ℝ, ∑ k, ∑ j, (∑ x, a x * f k j x) ^ 2 ≤ ∑ x, ∑ y, a x * a y * C x y) :
    ∃ R : Matrix X X ℝ, ∀ a : X → ℝ, ∑ y, (∑ x, a x * R x y) ^ 2 = (∑ x, ∑ y, a x * a y * C x y) - ∑ k, ∑ j, (∑ x, a x * f k j x) ^ 2 := by
  let M : Matrix X X ℝ := C - Matrix.of fun x y => ∑ k, ∑ j, f k j x * f k j y
  have hq : ∀ a : X → ℝ, a ⬝ᵥ (M *ᵥ a) = (∑ x, ∑ y, a x * a y * C x y) - ∑ k, ∑ j, (∑ x, a x * f k j x) ^ 2 := by
    intro a
    have h2 : ∑ k, ∑ j, (∑ x, a x * f k j x) ^ 2 = ∑ x, ∑ y, a x * a y * ∑ k, ∑ j, f k j x * f k j y := by
      simp only [sq, Finset.sum_mul_sum]
      simp only [Finset.mul_sum]
      calc _ = ∑ k, ∑ x, ∑ j, ∑ y, a x * f k j x * (a y * f k j y) := Finset.sum_congr rfl fun k _ => Finset.sum_comm
        _ = ∑ x, ∑ k, ∑ j, ∑ y, a x * f k j x * (a y * f k j y) := Finset.sum_comm
        _ = ∑ x, ∑ k, ∑ y, ∑ j, a x * f k j x * (a y * f k j y) :=
          Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun k _ => Finset.sum_comm
        _ = ∑ x, ∑ y, ∑ k, ∑ j, a x * f k j x * (a y * f k j y) := Finset.sum_congr rfl fun x _ => Finset.sum_comm
        _ = _ := by
          refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j _ => ?_
          ring
    rw [h2, ← Finset.sum_sub_distrib]
    simp only [dotProduct, mulVec, Finset.mul_sum (s := Finset.univ (α := X)), ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
    simp only [M, Matrix.sub_apply, Matrix.of_apply]; ring
  have hM : M.PosSemidef := by
    refine .of_dotProduct_mulVec_nonneg ?_ fun a => ?_
    · ext x y
      simp only [M, Matrix.conjTranspose_apply, Matrix.sub_apply, Matrix.of_apply, star_trivial, hC.apply x y]
      congr 1
      exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j _ => mul_comm _ _
    · rw [star_trivial, hq]; linarith [h a]
  obtain ⟨B, hB⟩ : ∃ B : Matrix X X ℝ, M = Bᴴ * B := by
    open scoped MatrixOrder in
    obtain ⟨B, hB⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hM.nonneg
    exact ⟨B, hB⟩
  refine ⟨Bᵀ, fun a => ?_⟩
  rw [← hq, hB, ← mulVec_mulVec, dotProduct_mulVec, conjTranspose_eq_transpose_of_trivial, vecMul_transpose]
  simp only [dotProduct, mulVec, Matrix.transpose_apply, sq]
  exact Finset.sum_congr rfl fun y _ => by simp only [mul_comm]

/-- The characteristic function of one `N(0,1)`. -/
theorem integral_cexp (t : ℝ) : ∫ z, Complex.exp (((z * t : ℝ) : ℂ) * Complex.I) ∂(gaussianReal 0 1) = Complex.exp (((-(t ^ 2) / 2 : ℝ) : ℂ)) := by
  have h := charFun_gaussianReal (μ := 0) (v := 1) t
  rw [charFun_apply_real] at h
  convert h using 2
  · ext z; push_cast; ring_nf
  · push_cast; ring

/-- The characteristic function of independent `N(0,1)`. -/
theorem integral_cexp_sum {X : Type*} [Fintype X] (c : X → ℝ) :
    ∫ g : X → ℝ, Complex.exp (((∑ y, g y * c y : ℝ) : ℂ) * Complex.I) ∂(Measure.pi fun _ => gaussianReal 0 1) = Complex.exp (((-(∑ y, c y ^ 2) / 2 : ℝ) : ℂ)) := by
  have h1 : ∀ g : X → ℝ, Complex.exp (((∑ y, g y * c y : ℝ) : ℂ) * Complex.I) = ∏ y, Complex.exp (((g y * c y : ℝ) : ℂ) * Complex.I) := by
    intro g; rw [← Complex.exp_sum, Complex.ofReal_sum, Finset.sum_mul]
  simp only [h1]
  rw [integral_fintype_prod_eq_prod (fun y (z : ℝ) => Complex.exp (((z * c y : ℝ) : ℂ) * Complex.I))]
  simp only [integral_cexp]
  rw [← Complex.exp_sum, ← Complex.ofReal_sum, neg_div, Finset.sum_div, ← Finset.sum_neg_distrib]
  simp only [neg_div]

/-- The factor of one step, with the coefficients `a`. -/
noncomputable def fac {J : Type*} [Fintype J] (a y : J → ℝ) : ℂ := ∏ j, Complex.exp (((y j * a j : ℝ) : ℂ) * Complex.I + ((a j ^ 2 / 2 : ℝ) : ℂ))

theorem norm_fac {J : Type*} [Fintype J] (a y : J → ℝ) : ‖fac a y‖ = ∏ j, Real.exp (a j ^ 2 / 2) := by
  simp only [fac, norm_prod, Complex.norm_exp]
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [Complex.add_re, Complex.re_ofReal_mul, Complex.I_re, mul_zero, zero_add, Complex.ofReal_re]

theorem integral_fac {J : Type*} [Fintype J] (a : J → ℝ) : ∫ y, fac a y ∂(Measure.pi fun _ => gaussianReal 0 1) = 1 := by
  unfold fac
  rw [integral_fintype_prod_eq_prod (fun j (z : ℝ) => Complex.exp (((z * a j : ℝ) : ℂ) * Complex.I + ((a j ^ 2 / 2 : ℝ) : ℂ)))]
  refine Finset.prod_eq_one fun j _ => ?_
  simp only [Complex.exp_add]
  rw [integral_mul_const, integral_cexp, ← Complex.exp_add, ← Complex.ofReal_add]
  simp [neg_div]

variable {n : ℕ} {J S X : Type*} [Fintype J] [Finite S] [MeasurableSpace S] [DiscreteMeasurableSpace S]

/-- The history seen through `u : ℝ → S`. -/
def hist (u : ℝ → S) (z : Fin n → J → ℝ) : Fin n → J → S := fun k j => u (z k j)

omit [Finite S] [DiscreteMeasurableSpace S] [Fintype J] in
theorem measurable_hist {u : ℝ → S} (hu : Measurable u) : Measurable (hist u : (Fin n → J → ℝ) → Fin n → J → S) :=
  measurable_pi_iff.2 fun k => measurable_pi_iff.2 fun j => hu.comp ((measurable_pi_apply j).comp (measurable_pi_apply k))

theorem measurable_comp_hist {β : Type*} [MeasurableSpace β] {u : ℝ → S} (hu : Measurable u) (φ : (Fin n → J → S) → β) :
    Measurable fun z : Fin n → J → ℝ => φ (hist u z) :=
  (Measurable.of_discrete (f := φ)).comp (measurable_hist hu)

/-- The exponential martingale with adapted coefficients has mean one. -/
theorem integral_adapted {u : ℝ → S} (hu : Measurable u) (α : Fin n → (Fin n → J → S) → J → ℝ)
    (hα : ∀ k s s', (∀ i, i < k → s i = s' i) → α k s = α k s') :
    ∫ z : Fin n → J → ℝ, ∏ k, fac (α k (hist u z)) (z k) ∂(Measure.pi fun _ => Measure.pi fun _ => gaussianReal 0 1) = 1 := by
  obtain ⟨B, hB⟩ := (Set.finite_range fun p : Fin n × (Fin n → J → S) => ∏ j, Real.exp (α p.1 p.2 j ^ 2 / 2)).bddAbove
  refine integral_prod_adapted (Measure.pi fun _ : J => gaussianReal 0 1) B n (fun k z => fac (α k (hist u z)) (z k)) ?_ ?_ ?_ ?_
  · intro k
    refine Finset.measurable_prod _ fun j _ => ?_
    have h1 : Measurable fun z : Fin n → J → ℝ => α k (hist u z) j := measurable_comp_hist hu fun s => α k s j
    have h2 : Measurable fun z : Fin n → J → ℝ => z k j := (measurable_pi_apply j).comp (measurable_pi_apply k)
    exact Complex.measurable_exp.comp (((Complex.measurable_ofReal.comp (h2.mul h1)).mul_const _).add
      (Complex.measurable_ofReal.comp ((h1.pow_const 2).div_const 2)))
  · intro k z
    rw [norm_fac]
    exact hB ⟨(k, hist u z), rfl⟩
  · intro k z z' h
    have : α k (hist u z) = α k (hist u z') := hα _ _ _ fun i hi => funext fun j => by simp only [hist, h i hi.le]
    simp only [this, h k le_rfl]
  · intro k z
    have : ∀ y, α k (hist u (Function.update z k y)) = α k (hist u z) := fun y => hα _ _ _ fun i hi => funext fun j => by simp only [hist, Function.update_of_ne hi.ne]
    simp only [this, Function.update_self]
    exact integral_fac _

variable [Fintype X]

/-- `H = Σ Z_{k,j} F_{k,j}(σ) + R_σ g`. -/
def vec (u : ℝ → S) (F : Fin n → J → (Fin n → J → S) → X → ℝ) (R : (Fin n → J → S) → Matrix X X ℝ) (p : (Fin n → J → ℝ) × (X → ℝ)) (x : X) : ℝ :=
  (∑ k, ∑ j, p.1 k j * F k j (hist u p.1) x) + ∑ y, p.2 y * R (hist u p.1) x y

theorem measurable_vec {u : ℝ → S} (hu : Measurable u) (F : Fin n → J → (Fin n → J → S) → X → ℝ) (R : (Fin n → J → S) → Matrix X X ℝ) : Measurable (vec u F R) := by
  refine measurable_pi_iff.2 fun x => Measurable.add ?_ ?_
  · refine Finset.measurable_sum _ fun k _ => Finset.measurable_sum _ fun j _ => ?_
    have h1 : Measurable fun z : Fin n → J → ℝ => F k j (hist u z) x := measurable_comp_hist hu fun s => F k j s x
    have h2 : Measurable fun z : Fin n → J → ℝ => z k j := (measurable_pi_apply j).comp (measurable_pi_apply k)
    exact (h2.mul h1).comp measurable_fst
  · refine Finset.measurable_sum _ fun y _ => ?_
    exact ((measurable_pi_apply y).comp measurable_snd).mul ((measurable_comp_hist hu fun s => R s x y).comp measurable_fst)

/-- The law of `H` is `N(0,C)`. -/
theorem map_vec [DecidableEq X] {u : ℝ → S} (hu : Measurable u) (C : Matrix X X ℝ) (hC : C.PosSemidef) (F : Fin n → J → (Fin n → J → S) → X → ℝ)
    (hF : ∀ k j s s', (∀ i, i < k → s i = s' i) → F k j s = F k j s') (R : (Fin n → J → S) → Matrix X X ℝ)
    (hR : ∀ s, ∀ a : X → ℝ, ∑ y, (∑ x, a x * R s x y) ^ 2 = (∑ x, ∑ y, a x * a y * C x y) - ∑ k, ∑ j, (∑ x, a x * F k j s x) ^ 2) :
    ((Measure.pi fun _ : Fin n => Measure.pi fun _ : J => gaussianReal 0 1).prod (Measure.pi fun _ : X => gaussianReal 0 1)).map
      (fun p => WithLp.toLp 2 (vec u F R p)) = multivariateGaussian 0 C := by
  have hm : Measurable fun p => WithLp.toLp 2 (vec u F R p) := (WithLp.measurable_toLp 2 _).comp (measurable_vec hu F R)
  have : IsProbabilityMeasure (((Measure.pi fun _ : Fin n => Measure.pi fun _ : J => gaussianReal 0 1).prod (Measure.pi fun _ : X => gaussianReal 0 1)).map
      (fun p => WithLp.toLp 2 (vec u F R p))) := (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).2 inferInstance
  refine Measure.ext_of_charFun (funext fun ξ => ?_)
  rw [charFun_multivariateGaussian hC, charFun_apply, integral_map hm.aemeasurable (by fun_prop)]
  set Q : ℝ := ∑ x, ∑ y, ξ x * ξ y * C x y with hQ
  let α : Fin n → (Fin n → J → S) → J → ℝ := fun k s j => ∑ x, ξ x * F k j s x
  have key : ∀ p : (Fin n → J → ℝ) × (X → ℝ), inner ℝ (WithLp.toLp 2 (vec u F R p)) ξ =
      (∑ k, ∑ j, p.1 k j * α k (hist u p.1) j) + ∑ y, p.2 y * ∑ x, ξ x * R (hist u p.1) x y := by
    intro p
    have e : inner ℝ (WithLp.toLp 2 (vec u F R p)) ξ = ∑ x, ξ x * vec u F R p x := by
      simp [PiLp.inner_apply]
    rw [e]
    simp only [vec, mul_add, Finset.sum_add_distrib, Finset.mul_sum, α]
    congr 1
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun x _ => by ring
    · rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun x _ => by ring
  have hint : Integrable (fun p : (Fin n → J → ℝ) × (X → ℝ) => Complex.exp ((inner ℝ (WithLp.toLp 2 (vec u F R p)) ξ : ℝ) * Complex.I))
      ((Measure.pi fun _ : Fin n => Measure.pi fun _ : J => gaussianReal 0 1).prod (Measure.pi fun _ : X => gaussianReal 0 1)) := by
    refine Integrable.of_bound (C := 1) ?_ (Filter.Eventually.of_forall fun p => (Complex.norm_exp_ofReal_mul_I _).le)
    exact (Complex.measurable_exp.comp ((Complex.measurable_ofReal.comp (hm.inner_const)).mul_const _)).aestronglyMeasurable
  rw [integral_prod _ hint]
  have inner1 : ∀ z : Fin n → J → ℝ, ∫ g, Complex.exp ((inner ℝ (WithLp.toLp 2 (vec u F R (z, g))) ξ : ℝ) * Complex.I) ∂(Measure.pi fun _ : X => gaussianReal 0 1) =
      Complex.exp ((-Q / 2 : ℝ) : ℂ) * ∏ k, fac (α k (hist u z)) (z k) := by
    intro z
    simp only [key, Complex.ofReal_add, add_mul, Complex.exp_add]
    have hRz : ∑ y, (∑ x, ξ x * R (hist u z) x y) ^ 2 = Q - ∑ k, ∑ j, α k (hist u z) j ^ 2 := hR (hist u z) ξ
    rw [integral_const_mul, integral_cexp_sum, hRz]
    have : ∏ k, fac (α k (hist u z)) (z k) =
        Complex.exp (((∑ k, ∑ j, z k j * α k (hist u z) j : ℝ) : ℂ) * Complex.I + ((∑ k, ∑ j, α k (hist u z) j ^ 2 / 2 : ℝ) : ℂ)) := by
      simp only [fac, ← Complex.exp_sum, Finset.sum_add_distrib, Complex.ofReal_sum, Finset.sum_mul]
    rw [this, ← Complex.exp_add, ← Complex.exp_add]
    congr 1
    simp only [← Finset.sum_div]
    push_cast
    ring
  simp only [inner1]
  rw [integral_const_mul, integral_adapted hu α, mul_one]
  · congr 1
    have : (ξ : X → ℝ) ⬝ᵥ C *ᵥ ξ = Q := by
      simp only [hQ, dotProduct, mulVec, Finset.mul_sum]
      exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by ring
    rw [this]; simp [neg_div]
  · intro k s s' h
    funext j
    simp only [α, hF k j s s' h]

end ThickPoints.Gb
