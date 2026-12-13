import LFPPSmallDisorder.Hess.PolyField

/-!
# H4 — The covariance of the restricted Hessian (`HESS:lemT4`)

Packet P-LS-H4 of `planning/PACKETS-LS.md` (LS-HESS §4, §9 HT4; blueprint `blueprint/LS-HESS.md` L278–L289).

**Lemma T4.** Let `ψ : ℝ^m → F` be `C²` with `⟨ψ x, ψ y⟩ = m ξ_K(x·y/m)`, `ξ_K(p) = Σ_{k ≤ K} c_k p^k`. If
`|x|² = pm` and `x·w_i = 0` (`i = 1,…,4`), then

  `⟨D²ψ(x)[w₁,w₂], D²ψ(x)[w₃,w₄]⟩ = (ξ_K''(p)/m) [(w₁·w₃)(w₂·w₄) + (w₁·w₄)(w₂·w₃)]`.

For the polynomial field `H(x) = ⟨ψ(x), J⟩` with `J` standard Gaussian, the left side is
`E D²H(x)[w₁,w₂] D²H(x)[w₃,w₄]` (`integral_iteratedFDeriv_polyField_mul`), which is the source's form.

**Proof (kernel calculus, not the source's tensor bookkeeping).** It works for any `C²` feature map of the kernel.
* `iteratedFDeriv_two_eq_deriv_deriv`: `D²f(x)[u,v] = ∂_s ∂_t f(x + s u + t v)|_{s=t=0}` for `C²` `f`.
* With `B := D²ψ(x)[w₃,w₄]`, the same formula applied to `⟨ψ y, ψ ·⟩ = m ξ_K(y·(·)/m)` gives, on the plane
  `y = x + s w₁ + t w₂`, `y·(x + r w₃ + q w₄)/m = p + α r + β q`, where `α = (s w₁·w₃ + t w₂·w₃)/m` and
  `β = (s w₁·w₄ + t w₂·w₄)/m` (orthogonality). Hence
  `⟨B, ψ(x + s w₁ + t w₂)⟩ = m α β ξ_K''(p)` (`deriv_deriv_hessXi`).
* Then `∂_s ∂_t` of this quadratic form in `(s,t)` (`deriv_deriv_bilin`) is the right side.

`HESS:lemT5` (the law of `Q̂_u`, `Qhat_map_eq`, `Qhat_lipschitz`) is not formalized here: the probe has no headline for
it (see the report `planning/reports/P-LS-H4.md`).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory

namespace LFPPSmallDisorder

open HigherDimLFPP (Rd)

/-! ### Second derivatives as iterated one-variable derivatives -/

section Calc

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- `D²f(x)[u,v] = ∂_s ∂_t f(x + s u + t v)` at `s = t = 0`, for `C²` `f` (the inner derivative is in `v`). -/
theorem iteratedFDeriv_two_eq_deriv_deriv {f : E → F} (hf : ContDiff ℝ 2 f) (x u v : E) :
    iteratedFDeriv ℝ 2 f x ![u, v]
      = deriv (fun s : ℝ => deriv (fun t : ℝ => f (x + s • u + t • v)) 0) 0 := by
  have hd : Differentiable ℝ f := hf.differentiable (by norm_num)
  have hd2 : Differentiable ℝ (fderiv ℝ f) :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num)
  have hin : ∀ s : ℝ, deriv (fun t : ℝ => f (x + s • u + t • v)) 0 = fderiv ℝ f (x + s • u) v := by
    intro s
    have hl : HasDerivAt (fun t : ℝ => x + s • u + t • v) v 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add (x + s • u)
    have h := ((hd (x + s • u + (0 : ℝ) • v)).hasFDerivAt).comp_hasDerivAt (0 : ℝ) hl
    rw [zero_smul, add_zero] at h
    exact h.deriv
  simp_rw [hin]
  have hl : HasDerivAt (fun s : ℝ => x + s • u) u 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const u).const_add x
  have h := ((hd2 (x + (0 : ℝ) • u)).hasFDerivAt).comp_hasDerivAt (0 : ℝ) hl
  rw [zero_smul, add_zero] at h
  have h2 := (ContinuousLinearMap.apply ℝ F v).hasFDerivAt.comp_hasDerivAt (0 : ℝ) h
  rw [iteratedFDeriv_two_apply]
  exact h2.deriv.symm

end Calc

/-- `⟨v, D²ψ(x)[a,b]⟩ = ∂_s ∂_t ⟨v, ψ(x + s a + t b)⟩` at `s = t = 0`, for `C²` `ψ`. -/
theorem inner_iteratedFDeriv_two_eq_deriv_deriv {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] {ψ : E → F} (hψ : ContDiff ℝ 2 ψ)
    (v : F) (x a b : E) :
    inner ℝ v (iteratedFDeriv ℝ 2 ψ x ![a, b])
      = deriv (fun s : ℝ => deriv (fun t : ℝ => inner ℝ v (ψ (x + s • a + t • b))) 0) 0 := by
  have hc : ContDiff ℝ 2 ((innerSL ℝ v) ∘ ψ) := (innerSL ℝ v).contDiff.comp hψ
  have h1 := (innerSL ℝ v).iteratedFDeriv_comp_left hψ.contDiffAt (x := x) (i := 2) (by norm_num)
  have h2 := iteratedFDeriv_two_eq_deriv_deriv hc x a b
  rw [h1] at h2
  simpa only [ContinuousLinearMap.compContinuousMultilinearMap_coe, Function.comp_apply,
    innerSL_apply_apply] using h2

/-! ### The kernel polynomial and its derivatives -/

/-- `ξ_K(t) = Σ_{k ≤ K} c_k t^k`. -/
def hessXi (c : ℕ → ℝ) (K : ℕ) (t : ℝ) : ℝ := ∑ k ∈ Finset.range (K + 1), c k * t ^ k

/-- `ξ_K'(t) = Σ_{k ≤ K} c_k k t^{k-1}`. -/
def hessXi1 (c : ℕ → ℝ) (K : ℕ) (t : ℝ) : ℝ := ∑ k ∈ Finset.range (K + 1), c k * k * t ^ (k - 1)

/-- `ξ_K''(t) = Σ_{k ≤ K} c_k k (k-1) t^{k-2}` (the sum in the H4 headline; the `k = 0, 1` terms vanish). -/
def hessXi2 (c : ℕ → ℝ) (K : ℕ) (t : ℝ) : ℝ :=
  ∑ k ∈ Finset.range (K + 1), c k * k * (k - 1) * t ^ (k - 2)

theorem hasDerivAt_hessXi (c : ℕ → ℝ) (K : ℕ) (t : ℝ) :
    HasDerivAt (hessXi c K) (hessXi1 c K t) t := by
  unfold hessXi hessXi1
  have := HasDerivAt.fun_sum (u := Finset.range (K + 1)) (A := fun k (y : ℝ) => c k * y ^ k)
    (fun k _ => (hasDerivAt_pow k t).const_mul (c k))
  refine this.congr_deriv (Finset.sum_congr rfl fun k _ => ?_)
  ring

theorem hasDerivAt_hessXi1 (c : ℕ → ℝ) (K : ℕ) (t : ℝ) :
    HasDerivAt (hessXi1 c K) (hessXi2 c K t) t := by
  unfold hessXi1 hessXi2
  have := HasDerivAt.fun_sum (u := Finset.range (K + 1)) (A := fun k (y : ℝ) => c k * k * y ^ (k - 1))
    (fun k _ => (hasDerivAt_pow (k - 1) t).const_mul (c k * k))
  refine this.congr_deriv (Finset.sum_congr rfl fun k _ => ?_)
  rcases k with _ | k
  · simp
  · rcases k with _ | k
    · simp
    · have e1 : k + 1 + 1 - 2 = k := by omega
      have e2 : k + 1 + 1 - 1 - 1 = k := by omega
      have e3 : k + 1 + 1 - 1 = k + 1 := by omega
      rw [e1, e2, e3]; push_cast; ring

/-- Chain rule along the affine map `r ↦ a + b r`. -/
theorem hasDerivAt_comp_affine {g g' : ℝ → ℝ} (hg : ∀ t, HasDerivAt g (g' t) t) (a b q : ℝ) :
    HasDerivAt (fun r => g (a + b * r)) (g' (a + b * q) * b) q := by
  have hl : HasDerivAt (fun r : ℝ => a + b * r) b q := by
    simpa using ((hasDerivAt_id q).const_mul b).const_add a
  exact (hg (a + b * q)).comp q hl

/-- `∂_r ∂_q [μ ξ_K(p + α r + β q)] = μ α β ξ_K''(p)` at `r = q = 0`. -/
theorem deriv_deriv_hessXi (c : ℕ → ℝ) (K : ℕ) (μ p α β : ℝ) :
    deriv (fun r : ℝ => deriv (fun q : ℝ => μ * hessXi c K (p + α * r + β * q)) 0) 0
      = μ * α * β * hessXi2 c K p := by
  have hin : ∀ r : ℝ, deriv (fun q : ℝ => μ * hessXi c K (p + α * r + β * q)) 0
      = μ * hessXi1 c K (p + α * r) * β := by
    intro r
    have h := (hasDerivAt_comp_affine (hasDerivAt_hessXi c K) (p + α * r) β 0).const_mul μ
    simp only [mul_zero, add_zero] at h
    rw [h.deriv]; ring
  simp_rw [hin]
  have h := ((hasDerivAt_comp_affine (hasDerivAt_hessXi1 c K) p α 0).const_mul μ).mul_const β
  simp only [mul_zero, add_zero] at h
  rw [h.deriv]; ring

/-- `∂_s ∂_t [C (s a + t b)(s d + t e)] = C (a e + b d)` at `s = t = 0`. -/
theorem deriv_deriv_bilin (C a b d e : ℝ) :
    deriv (fun s : ℝ => deriv (fun t : ℝ => C * ((s * a + t * b) * (s * d + t * e))) 0) 0
      = C * (a * e + b * d) := by
  have hin : ∀ s : ℝ, deriv (fun t : ℝ => C * ((s * a + t * b) * (s * d + t * e))) 0
      = C * (s * (a * e) + b * (s * d)) := by
    intro s
    have h1 : HasDerivAt (fun t : ℝ => s * a + t * b) b 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).mul_const b).const_add (s * a)
    have h2 : HasDerivAt (fun t : ℝ => s * d + t * e) e 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).mul_const e).const_add (s * d)
    have h := (h1.fun_mul h2).const_mul C
    rw [h.deriv]; ring
  simp_rw [hin]
  have h := ((((hasDerivAt_id' (0 : ℝ)).mul_const (a * e)).fun_add
      (((hasDerivAt_id' (0 : ℝ)).mul_const d).const_mul b)).const_mul C)
  rw [h.deriv]; ring

/-! ### Lemma T4 -/

/-- **Lemma T4** (`HESS:lemT4`, Gram form, any target inner product space): for a `C²` feature map `ψ` of the kernel
`m ξ_K(x·y/m)`, `|x|² = pm` and `x·wᵢ = 0`, `⟨D²ψ(x)[w₁,w₂], D²ψ(x)[w₃,w₄]⟩ = (ξ_K''(p)/m)[(w₁·w₃)(w₂·w₄) +
(w₁·w₄)(w₂·w₃)]`. -/
theorem inner_iteratedFDeriv_two_of_kernel {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (m K : ℕ) (hm : 1 ≤ m) (c : ℕ → ℝ) (ψ : Rd m → F) (hψ : ContDiff ℝ 2 ψ)
    (hker : ∀ x y : Rd m, inner ℝ (ψ x) (ψ y) = m * ∑ k ∈ Finset.range (K + 1), c k * (inner ℝ x y / m) ^ k)
    (x w₁ w₂ w₃ w₄ : Rd m) (p : ℝ) (hx : ‖x‖ ^ 2 = p * m)
    (h₁ : inner ℝ x w₁ = (0 : ℝ)) (h₂ : inner ℝ x w₂ = (0 : ℝ)) (h₃ : inner ℝ x w₃ = (0 : ℝ))
    (h₄ : inner ℝ x w₄ = (0 : ℝ)) :
    inner ℝ (iteratedFDeriv ℝ 2 ψ x ![w₁, w₂]) (iteratedFDeriv ℝ 2 ψ x ![w₃, w₄])
      = (∑ k ∈ Finset.range (K + 1), c k * k * (k - 1) * p ^ (k - 2)) / m
          * (inner ℝ w₁ w₃ * inner ℝ w₂ w₄ + inner ℝ w₁ w₄ * inner ℝ w₂ w₃) := by
  have hm0 : (m : ℝ) ≠ 0 := by
    have : (0 : ℝ) < m := by exact_mod_cast hm
    exact this.ne'
  have h₁' : inner ℝ w₁ x = (0 : ℝ) := by rw [real_inner_comm]; exact h₁
  have h₂' : inner ℝ w₂ x = (0 : ℝ) := by rw [real_inner_comm]; exact h₂
  set a13 : ℝ := inner ℝ w₁ w₃
  set a14 : ℝ := inner ℝ w₁ w₄
  set a23 : ℝ := inner ℝ w₂ w₃
  set a24 : ℝ := inner ℝ w₂ w₄
  set B := iteratedFDeriv ℝ 2 ψ x ![w₃, w₄]
  -- the base inner product between the two planes
  have hplane : ∀ s t r q : ℝ, inner ℝ (x + s • w₁ + t • w₂) (x + r • w₃ + q • w₄) / m
      = p + ((s * a13 + t * a23) / m) * r + ((s * a14 + t * a24) / m) * q := by
    intro s t r q
    simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
      real_inner_self_eq_norm_sq, hx, h₃, h₄, h₁', h₂']
    field_simp
    ring
  -- `⟨B, ψ(x + s w₁ + t w₂)⟩` is a quadratic form in `(s, t)`
  have hpt : ∀ s t : ℝ, inner ℝ B (ψ (x + s • w₁ + t • w₂))
      = hessXi2 c K p / m * ((s * a13 + t * a23) * (s * a14 + t * a24)) := by
    intro s t
    rw [real_inner_comm, inner_iteratedFDeriv_two_eq_deriv_deriv hψ]
    have hfun : (fun r : ℝ => deriv (fun q : ℝ =>
          inner ℝ (ψ (x + s • w₁ + t • w₂)) (ψ (x + r • w₃ + q • w₄))) 0)
        = fun r : ℝ => deriv (fun q : ℝ => (m : ℝ) * hessXi c K
            (p + ((s * a13 + t * a23) / m) * r + ((s * a14 + t * a24) / m) * q)) 0 := by
      funext r
      congr 1
      funext q
      rw [hker, hplane]
      rfl
    rw [hfun, deriv_deriv_hessXi]
    field_simp
  rw [real_inner_comm, inner_iteratedFDeriv_two_eq_deriv_deriv hψ]
  simp_rw [hpt]
  rw [deriv_deriv_bilin]
  simp only [hessXi2]
  ring

/-- **H4** (`HESS:lemT4`): the covariance of the Hessian of the polynomial field orthogonal to the base point, in
Gram form for a `C²` feature map `ψ : ℝ^m → ℝ^N` of the kernel `m ξ_K(x·y/m)`. -/
theorem P_H4_restrictedHess_cov (m K N : ℕ) (hm : 1 ≤ m) (c : ℕ → ℝ) (ψ : Rd m → EuclideanSpace ℝ (Fin N))
    (hψ : ContDiff ℝ 2 ψ)
    (hker : ∀ x y : Rd m, inner ℝ (ψ x) (ψ y) = m * ∑ k ∈ Finset.range (K + 1), c k * (inner ℝ x y / m) ^ k)
    (x w₁ w₂ w₃ w₄ : Rd m) (p : ℝ) (hx : ‖x‖ ^ 2 = p * m)
    (h₁ : inner ℝ x w₁ = (0 : ℝ)) (h₂ : inner ℝ x w₂ = (0 : ℝ)) (h₃ : inner ℝ x w₃ = (0 : ℝ))
    (h₄ : inner ℝ x w₄ = (0 : ℝ)) :
    inner ℝ (iteratedFDeriv ℝ 2 ψ x ![w₁, w₂]) (iteratedFDeriv ℝ 2 ψ x ![w₃, w₄])
      = (∑ k ∈ Finset.range (K + 1), c k * k * (k - 1) * p ^ (k - 2)) / m
          * (inner ℝ w₁ w₃ * inner ℝ w₂ w₄ + inner ℝ w₁ w₄ * inner ℝ w₂ w₃) :=
  inner_iteratedFDeriv_two_of_kernel m K hm c ψ hψ hker x w₁ w₂ w₃ w₄ p hx h₁ h₂ h₃ h₄

/-! ### Lemma T4 for the polynomial field (expectation form) -/

/-- `D²H(x)[v] = ⟨J, D²ψ(x)[v]⟩` for the polynomial field `H = polyField m K c J`. -/
theorem iteratedFDeriv_polyField (m K : ℕ) (c : ℕ → ℝ) (J : EuclideanSpace ℝ (polyIdx m K)) (x : Rd m)
    (v : Fin 2 → Rd m) :
    iteratedFDeriv ℝ 2 (polyField m K c J) x v = inner ℝ J (iteratedFDeriv ℝ 2 (polyFeat m K c) x v) := by
  have hfun : polyField m K c J = (innerSL ℝ J) ∘ polyFeat m K c := by
    funext y
    simp only [polyField, Function.comp_apply, innerSL_apply_apply, real_inner_comm]
  rw [hfun, (innerSL ℝ J).iteratedFDeriv_comp_left ((contDiff_polyFeat m K c (n := 2)).contDiffAt)
    (x := x) (i := 2) (by norm_num)]
  simp only [ContinuousLinearMap.compContinuousMultilinearMap_coe, Function.comp_apply,
    innerSL_apply_apply]

/-- **Lemma T4** (`HESS:lemT4`, the source's expectation form): for the polynomial field `H(x) = ⟨ψ(x), J⟩`, `J`
standard Gaussian, `c_k ≥ 0`, `|x|² = pm` and `x·wᵢ = 0`:
`E D²H(x)[w₁,w₂] D²H(x)[w₃,w₄] = (ξ_K''(p)/m)[(w₁·w₃)(w₂·w₄) + (w₁·w₄)(w₂·w₃)]`. -/
theorem integral_iteratedFDeriv_polyField_mul (m K : ℕ) (hm : 1 ≤ m) (c : ℕ → ℝ) (hc : ∀ k, 0 ≤ c k)
    (x w₁ w₂ w₃ w₄ : Rd m) (p : ℝ) (hx : ‖x‖ ^ 2 = p * m)
    (h₁ : inner ℝ x w₁ = (0 : ℝ)) (h₂ : inner ℝ x w₂ = (0 : ℝ)) (h₃ : inner ℝ x w₃ = (0 : ℝ))
    (h₄ : inner ℝ x w₄ = (0 : ℝ)) :
    ∫ J, iteratedFDeriv ℝ 2 (polyField m K c J) x ![w₁, w₂]
        * iteratedFDeriv ℝ 2 (polyField m K c J) x ![w₃, w₄] ∂(stdGaussian (EuclideanSpace ℝ (polyIdx m K)))
      = (∑ k ∈ Finset.range (K + 1), c k * k * (k - 1) * p ^ (k - 2)) / m
          * (inner ℝ w₁ w₃ * inner ℝ w₂ w₄ + inner ℝ w₁ w₄ * inner ℝ w₂ w₃) := by
  have hJ : ∀ J : EuclideanSpace ℝ (polyIdx m K),
      iteratedFDeriv ℝ 2 (polyField m K c J) x ![w₁, w₂] * iteratedFDeriv ℝ 2 (polyField m K c J) x ![w₃, w₄]
        = inner ℝ (iteratedFDeriv ℝ 2 (polyFeat m K c) x ![w₁, w₂]) J
          * inner ℝ (iteratedFDeriv ℝ 2 (polyFeat m K c) x ![w₃, w₄]) J := by
    intro J
    rw [iteratedFDeriv_polyField, iteratedFDeriv_polyField, real_inner_comm _ J, real_inner_comm _ J]
  simp_rw [hJ]
  rw [integral_inner_mul_inner_stdGaussian]
  exact inner_iteratedFDeriv_two_of_kernel m K hm c (polyFeat m K c) (contDiff_polyFeat m K c)
    (inner_polyFeat m K c hc) x w₁ w₂ w₃ w₄ p hx h₁ h₂ h₃ h₄

end LFPPSmallDisorder
