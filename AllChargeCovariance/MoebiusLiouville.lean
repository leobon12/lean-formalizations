import AllChargeCovariance.MoebiusStruct

/-!
# Liouville's theorem on conformal maps in dimension at least three

`liouville_of_factor` is the algebraic end of the proof, `liouville` the theorem for `C⁴` maps with conformal derivative.
-/

open scoped RealInnerProductSpace ContDiff Topology
open EuclideanGeometry

namespace AllChargeCovariance.Moebius

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem exists_small_mem {U : Set E} (hU : IsOpen U) {p : E} (hp : p ∈ U) (v : E) :
    ∃ t : ℝ, 0 < t ∧ p + t • v ∈ U ∧ p - t • v ∈ U := by
  have h1 : ContinuousAt (fun t : ℝ => p + t • v) 0 := by fun_prop
  have h2 : ContinuousAt (fun t : ℝ => p - t • v) 0 := by fun_prop
  have h3 := (h1.eventually (hU.mem_nhds (by simpa using hp))).and
    (h2.eventually (hU.mem_nhds (by simpa using hp)))
  obtain ⟨t, ht, ht0⟩ := ((h3.filter_mono nhdsWithin_le_nhds).and
    (self_mem_nhdsWithin : Set.Ioi (0 : ℝ) ∈ 𝓝[>] 0)).exists
  exact ⟨t, ht0, ht.1, ht.2⟩

/-- An affine map with `|L x + c| = |x - x₀|` on a nonempty open set is `x ↦ O (x - x₀)`. -/
theorem affine_isometry [FiniteDimensional ℝ E] {U : Set E} (hU : IsOpen U) {p : E} (hp : p ∈ U) (L : E →L[ℝ] E)
    (c x₀ : E) (h : ∀ x ∈ U, ‖L x + c‖ ^ 2 = ‖x - x₀‖ ^ 2) :
    (∀ v, ‖L v‖ = ‖v‖) ∧ ∀ x, L x + c = L (x - x₀) := by
  have key : ∀ v, ‖L v‖ ^ 2 = ‖v‖ ^ 2 ∧ ⟪L p + c, L v⟫ = ⟪p - x₀, v⟫ := by
    intro v
    obtain ⟨t, ht, h1, h2⟩ := exists_small_mem hU hp v
    have e0 := h p hp
    have e1 := h _ h1
    have e2 := h _ h2
    rw [show L (p + t • v) + c = (L p + c) + t • L v by simp; abel,
      show p + t • v - x₀ = (p - x₀) + t • v by abel, norm_add_sq_real (L p + c),
      norm_add_sq_real (p - x₀),
      inner_smul_right, inner_smul_right, norm_smul, norm_smul, mul_pow, mul_pow, e0] at e1
    rw [show L (p - t • v) + c = (L p + c) - t • L v by simp; abel,
      show p - t • v - x₀ = (p - x₀) - t • v by abel, norm_sub_sq_real (L p + c),
      norm_sub_sq_real (p - x₀),
      inner_smul_right, inner_smul_right, norm_smul, norm_smul, mul_pow, mul_pow, e0] at e2
    rw [Real.norm_eq_abs, sq_abs] at e1 e2
    constructor
    · apply mul_left_cancel₀ (pow_ne_zero 2 ht.ne')
      linarith
    · apply mul_left_cancel₀ ht.ne'
      linarith
  have hn : ∀ v, ‖L v‖ = ‖v‖ := fun v => by
    have := (key v).1
    rwa [sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)] at this
  let O : E →ₗᵢ[ℝ] E := ⟨(L : E →ₗ[ℝ] E), hn⟩
  have hO : ∀ v, O v = L v := fun _ => rfl
  have hs : Function.Surjective O := (LinearMap.injective_iff_surjective (f := O.toLinearMap)).1 O.injective
  have hp' : L p + c = L (p - x₀) := by
    refine ext_inner_right ℝ fun z => ?_
    obtain ⟨v, rfl⟩ := hs z
    rw [hO, (key v).2, ← hO, ← hO, O.inner_map_map]
  refine ⟨hn, fun x => ?_⟩
  have h3 : c = - L x₀ := by
    rw [map_sub] at hp'
    have : L p + c = L p + - L x₀ := by rw [hp']; abel
    exact add_left_cancel this
  rw [h3, map_sub]; abel

/-- The conclusion of Liouville's theorem: on `U` the map is a similarity, or a similarity after an inversion with pole outside `U`. -/
def IsMoebiusOn (U : Set E) (φ : E → E) : Prop :=
  ∃ (a : E) (c : ℝ) (O : E →ₗᵢ[ℝ] E), 0 < c ∧
    ((∀ x ∈ U, φ x = a + c • O x) ∨ ∃ x₀ ∉ U, ∀ x ∈ U, φ x = a + c • O (inversion x₀ 1 x))

variable [FiniteDimensional ℝ E] {U : Set E} {φ : E → E} {ρ : E → ℝ}

theorem liouville_of_factor (h : IsConfFactor U φ ρ) (hd : 3 ≤ Module.finrank ℝ E) (hU : IsOpen U)
    (hc : IsPreconnected U) (hρ : ContDiffOn ℝ 3 ρ U) (hφ : ContDiffOn ℝ 3 φ U) : IsMoebiusOn U φ := by
  obtain rfl | ⟨p, hp⟩ := U.eq_empty_or_nonempty
  · exact ⟨0, 1, LinearIsometry.id, one_pos, Or.inl (by simp)⟩
  have hρ' : ∀ y ∈ U, ContDiffAt ℝ 2 ρ y := fun y hy => (hρ.contDiffAt (hU.mem_nhds hy)).of_le (by norm_num)
  have hφ' : ∀ y ∈ U, ContDiffAt ℝ 2 φ y := fun y hy => (hφ.contDiffAt (hU.mem_nhds hy)).of_le (by norm_num)
  obtain ⟨σ, ℓ, b, r0, r1, r2⟩ := quadratic_of_D2_orthogonal (by omega) hU hc hρ
    fun x hx u v huv => h.D2_orthogonal hd hU hρ hφ hx huv
  obtain ⟨m, L, c, s0, s1, s2⟩ := quadratic_of_D2_orthogonal (by omega) hU hc (hρ.smul hφ)
    fun x hx u v huv => by
      rw [show (ρ • φ) = fun y => ρ y • φ y from rfl, h.D2_smul_orthogonal hU hx (hρ' x hx) (hφ' x hx) huv,
        h.D2_orthogonal hd hU hρ hφ hx huv, zero_smul]
  replace s1 : ∀ x ∈ U, ∀ v, ρ x • fderiv ℝ φ x v + fderiv ℝ ρ x v • φ x = ⟪x, v⟫ • m + L v := by
    intro x hx v
    rw [← s1 x hx v, show (ρ • φ) = fun y => ρ y • φ y from rfl,
      fderiv_fun_smul ((hρ' x hx).differentiableAt (by simp)) ((hφ' x hx).differentiableAt (by simp))]
    simp
  obtain ⟨g, hg⟩ : ∃ g : E, ∀ v, ℓ v = ⟪g, v⟫ :=
    ⟨(InnerProductSpace.toDual ℝ E).symm ℓ, fun v => by simp⟩
  -- the gradient of `ρ` at `x` is `σ x + g`
  have star : ∀ x ∈ U, m - σ • φ x = fderiv ℝ φ x (σ • x + g) := by
    intro x hx
    obtain ⟨e, he, -⟩ := exists_unit_orthogonal (E := E) (by omega) 0
    refine h.eq_of_inner hx fun w => ?_
    have h1 := h.second hU hx (hρ' x hx) (hφ' x hx) e e w
    have h2 := D2_smul (hρ' x hx) (hφ' x hx) e e
    have h3 := s2 x hx e e
    rw [show (ρ • φ) = fun y => ρ y • φ y from rfl] at h3
    rw [h3, r2 x hx, real_inner_self_eq_norm_sq, he] at h2
    simp only [one_pow, one_smul] at h2
    rw [← sub_eq_iff_eq_add'.2 h2, r1 x hx, hg, real_inner_self_eq_norm_sq, he] at h1
    apply mul_left_cancel₀ (pow_ne_zero 2 (h.pos x hx).ne')
    rw [h.inner_eq x hx, h1, inner_add_left, real_inner_smul_left, smul_eq_mul]; ring
  by_cases hσ : σ = 0
  · -- `ρ` is affine, hence constant
    subst hσ
    simp only [zero_smul, sub_zero, zero_add, smul_zero] at star r0
    have hm : ∀ x ∈ U, ρ x ^ 2 * ‖m‖ ^ 2 = ‖g‖ ^ 2 := fun x hx => by
      rw [← real_inner_self_eq_norm_sq g, ← h.inner_eq x hx, ← star x hx, real_inner_self_eq_norm_sq]
    have hg0 : g = 0 := by
      by_contra hne
      have hm0 : ‖m‖ ^ 2 ≠ 0 := by
        intro h0
        have := hm p hp
        rw [h0, mul_zero] at this
        exact hne (by simpa using this.symm)
      obtain ⟨t, ht, h1, -⟩ := exists_small_mem hU hp g
      have h2 := mul_right_cancel₀ hm0 ((hm p hp).trans (hm _ h1).symm)
      rw [sq_eq_sq₀ (h.pos p hp).le (h.pos _ h1).le, r0 p hp, r0 _ h1, map_add, map_smul, hg g,
        real_inner_self_eq_norm_sq, smul_eq_mul] at h2
      have : 0 < t * ‖g‖ ^ 2 := by positivity
      linarith
    have hℓ : ∀ v, ℓ v = 0 := fun v => by rw [hg, hg0, inner_zero_left]
    have hm0 : m = 0 := by rw [star p hp, hg0, map_zero]
    simp only [hℓ, zero_add] at r0
    have hb : 0 < b := r0 p hp ▸ h.pos p hp
    have hL : ∀ v, ‖L v‖ = ‖v‖ := by
      intro v
      have h1 := s1 p hp v
      rw [r1 p hp, hℓ, hm0] at h1
      simp only [smul_zero, zero_smul, add_zero, zero_add] at h1
      rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), ← h1, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs,
        ← real_inner_self_eq_norm_sq, h.inner_eq p hp, real_inner_self_eq_norm_sq]
    refine ⟨b⁻¹ • c, b⁻¹, ⟨(L : E →ₗ[ℝ] E), hL⟩, inv_pos.2 hb, Or.inl fun x hx => ?_⟩
    have h1 := s0 x hx
    simp only [Pi.smul_apply', hm0, smul_zero, zero_add, r0 x hx] at h1
    change φ x = b⁻¹ • c + b⁻¹ • L x
    rw [← smul_add, add_comm c, ← h1, inv_smul_smul₀ hb.ne']
  · -- `ρ = (σ/2) |x - x₀|²`
    set x₀ : E := -(σ⁻¹ • g) with hx₀
    have hy : ∀ x, σ • x + g = σ • (x - x₀) := fun x => by
      rw [hx₀, sub_neg_eq_add, smul_add, smul_inv_smul₀ hσ]
    clear_value x₀
    have hgx : g = -(σ • x₀) := by rw [hx₀, smul_neg, neg_neg, smul_inv_smul₀ hσ]
    have hφ1 : ∀ x ∈ U, φ x = σ⁻¹ • m - fderiv ℝ φ x (x - x₀) := by
      intro x hx
      have h1 := star x hx
      rw [hy, map_smul, sub_eq_iff_eq_add] at h1
      rw [h1, smul_add, inv_smul_smul₀ hσ, inv_smul_smul₀ hσ]; abel
    let L' : E →L[ℝ] E := L - ℓ.smulRight (σ⁻¹ • m)
    have hL' : ∀ v, L' v = L v - ℓ v • σ⁻¹ • m := fun _ => rfl
    have hf : ∀ x ∈ U, L' x + (c - b • σ⁻¹ • m) = -(ρ x • fderiv ℝ φ x (x - x₀)) := by
      intro x hx
      have h1 : ρ x • φ x = _ := s0 x hx
      rw [hφ1 x hx, smul_sub, sub_eq_iff_eq_add] at h1
      have h2 : ρ x • fderiv ℝ φ x (x - x₀) =
          ρ x • σ⁻¹ • m - ((‖x‖ ^ 2 / 2) • m + L x + c) := by rw [h1]; abel
      rw [h2, hL', r0 x hx]
      simp only [smul_eq_mul, smul_smul]
      rw [show (‖x‖ ^ 2 / 2 * σ + ℓ x + b) * σ⁻¹ = ‖x‖ ^ 2 / 2 + ℓ x * σ⁻¹ + b * σ⁻¹ by field_simp]
      module
    obtain ⟨hn, hLa⟩ := affine_isometry hU hp L' (c - b • σ⁻¹ • m) x₀ fun x hx => by
      rw [hf x hx, norm_neg, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, ← real_inner_self_eq_norm_sq,
        h.inner_eq x hx, real_inner_self_eq_norm_sq]
    -- `2 ρ = σ |x - x₀|²` away from `x₀`
    have hρ1 : ∀ x ∈ U, x ≠ x₀ → ρ x = σ / 2 * ‖x - x₀‖ ^ 2 := by
      intro x hx hne
      have hne' : x - x₀ ≠ 0 := sub_ne_zero.2 hne
      have h1 := s1 x hx (x - x₀)
      have h2 : fderiv ℝ ρ x (x - x₀) = σ * ‖x - x₀‖ ^ 2 := by
        rw [r1 x hx, hg, smul_eq_mul, mul_comm, ← real_inner_smul_left, ← inner_add_left, hy,
          real_inner_smul_left, real_inner_self_eq_norm_sq]
      have h3 : L (x - x₀) = -(ρ x • fderiv ℝ φ x (x - x₀)) + ℓ (x - x₀) • σ⁻¹ • m := by
        rw [← hf x hx, hLa, hL', sub_add_cancel]
      have h4 : ⟪x, x - x₀⟫ = ‖x - x₀‖ ^ 2 - ℓ (x - x₀) * σ⁻¹ := by
        rw [hg, hgx, inner_neg_left, real_inner_smul_left, ← real_inner_self_eq_norm_sq, inner_sub_left x x₀]
        field_simp; ring
      rw [h2, h3, h4, hφ1 x hx] at h1
      have h5 : (2 * ρ x - σ * ‖x - x₀‖ ^ 2) • fderiv ℝ φ x (x - x₀) = 0 := by
        have h6 : (σ * ‖x - x₀‖ ^ 2) • σ⁻¹ • m = ‖x - x₀‖ ^ 2 • m := by
          rw [smul_smul, mul_right_comm, mul_inv_cancel₀ hσ, one_mul]
        rw [smul_sub, h6, smul_smul] at h1
        rw [← sub_eq_zero] at h1
        rw [← h1]; module
      rcases smul_eq_zero.1 h5 with h6 | h6
      · linarith
      · exact absurd (h.injective hx (h6.trans (map_zero _).symm)) hne'
    have hx₀U : x₀ ∉ U := by
      intro hx0
      -- `ρ` is continuous at `x₀` and equals `(σ/2)|x-x₀|²` nearby
      obtain ⟨e, he, -⟩ := exists_unit_orthogonal (E := E) (by omega) 0
      obtain ⟨t, ht, h1, -⟩ := exists_small_mem hU hx0 e
      have hne : x₀ + t • e ≠ x₀ := by
        intro h2
        have h3 : t • e = 0 := by simpa using h2
        rcases smul_eq_zero.1 h3 with h4 | h4
        · exact ht.ne' h4
        · simp [h4] at he
      have h2 := hρ1 _ h1 hne
      rw [r0 _ h1, add_sub_cancel_left, norm_add_sq_real, inner_smul_right, map_add, map_smul, hg e, hgx,
        inner_neg_left, real_inner_smul_left] at h2
      have h3 := r0 _ hx0
      have h4 := h.pos _ hx0
      simp only [smul_eq_mul] at h2 h3
      have : ρ x₀ = 0 := by rw [h3]; linear_combination h2
      exact h4.ne' this
    have hne : ∀ x ∈ U, x ≠ x₀ := fun x hx h0 => hx₀U (h0 ▸ hx)
    have hσ0 : 0 < σ := by
      have h1 := h.pos p hp
      rw [hρ1 p hp (hne p hp)] at h1
      have h2 : 0 ≤ ‖p - x₀‖ ^ 2 := by positivity
      by_contra h3
      nlinarith
    let O : E →ₗᵢ[ℝ] E := ⟨(L' : E →ₗ[ℝ] E), hn⟩
    have hO : ∀ v, O v = L' v := fun _ => rfl
    refine ⟨σ⁻¹ • m - (2 / σ) • O x₀, 2 / σ, O, by positivity, Or.inr ⟨x₀, hx₀U, fun x hx => ?_⟩⟩
    have h1 := hf x hx
    rw [hLa] at h1
    have hr := (h.pos x hx).ne'
    have hx2 : ‖x - x₀‖ ≠ 0 := norm_ne_zero_iff.2 (sub_ne_zero.2 (hne x hx))
    have h2 : fderiv ℝ φ x (x - x₀) = -((ρ x)⁻¹ • O (x - x₀)) := by
      rw [hO, h1, smul_neg, neg_neg, inv_smul_smul₀ hr]
    rw [hφ1 x hx, h2, inversion]
    rw [hρ1 x hx (hne x hx)]
    simp only [vsub_eq_sub, vadd_eq_add, map_add, map_smul, dist_eq_norm, smul_add, smul_smul]
    rw [show (σ / 2 * ‖x - x₀‖ ^ 2)⁻¹ = 2 / σ * (1 / ‖x - x₀‖) ^ 2 by field_simp]
    abel

end AllChargeCovariance.Moebius
