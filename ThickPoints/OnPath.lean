import ThickPoints.StatementCheckHeight

/-! # From a chain of high points to an annular crossing (step G11, deterministic part) -/

set_option autoImplicit false
open Set PositiveQMetric
open scoped unitInterval

namespace ThickPoints.On

variable {d : ℕ}

theorem convex_cube (s : ℝ) : Convex ℝ (cube s : Set (Space d)) := by
  intro x hx y hy a b ha hb hab i
  have h : (a • x + b • y) i = a * x i + b * y i := by simp
  rw [h]
  calc |a * x i + b * y i| ≤ |a * x i| + |b * y i| := abs_add_le _ _
    _ = a * |x i| + b * |y i| := by rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
    _ ≤ a * s + b * s := add_le_add (mul_le_mul_of_nonneg_left (hx i) ha) (mul_le_mul_of_nonneg_left (hy i) hb)
    _ = s := by rw [← add_mul, hab, one_mul]

theorem cube_mono {s t : ℝ} (h : s ≤ t) : (cube s : Set (Space d)) ⊆ cube t := fun _ hx i => (hx i).trans h

/-- A curve from `Q_1` which leaves `Q_2` has, up to its first visit of `∂Q_2`, a piece in `𝒜`. -/
theorem exists_crossing (P : Curve d) (h0 : P 0 ∈ cube 1) (h1 : P 1 ∉ cube 2) : ∃ P' ∈ crossings d, ∀ t, ∃ s, P' t = P s := by
  have hcl : IsClosed (cube 2 : Set (Space d)) := (ST.isCompact_cube 2).isClosed
  let A : Set I := {t | P t ∉ interior (cube 2)}
  have hA : IsCompact A := (isOpen_interior.isClosed_compl.preimage P.continuous).isCompact
  obtain ⟨t₀, ht₀, hmin⟩ := hA.exists_isLeast ⟨1, fun h => h1 (interior_subset h)⟩
  have hlt : ∀ t < t₀, P t ∈ cube 2 := fun t ht => interior_subset (by_contra fun h => (not_le.2 ht) (hmin h))
  have h2 : P t₀ ∈ cube 2 := by
    rcases (Iio t₀).eq_empty_or_nonempty with he | he
    · have : t₀ = 0 := le_antisymm (not_lt.1 fun h => (he ▸ h : (0 : I) ∈ (∅ : Set I))) t₀.2.1
      rw [this]; exact cube_mono one_le_two h0
    · have h3 : closure (Iio t₀) ⊆ P ⁻¹' cube 2 := closure_minimal hlt (hcl.preimage P.continuous)
      rw [closure_Iio' he] at h3
      exact h3 self_mem_Iic
  refine ⟨⟨fun t => P (t * t₀), by fun_prop⟩, ⟨fun t => ?_, ?_, ?_⟩, fun t => ⟨_, rfl⟩⟩
  · rcases (show t * t₀ ≤ t₀ from unitInterval.mul_le_right).lt_or_eq with h | h
    · exact hlt _ h
    · change P (t * t₀) ∈ _; rw [h]; exact h2
  · change P (0 * t₀) ∈ _; rwa [zero_mul]
  · change P (1 * t₀) ∈ _; rw [one_mul, hcl.frontier_eq]; exact ⟨h2, ht₀⟩

/-- **The deterministic step of G11.** A chain of points with `f ≥ a`, from `Q_1` to the outside of `Q_2`, whose steps are so small that `f` changes by at most `o`, gives an annular crossing of height at least `a - o`. -/
theorem le_annularHeight_of_chain {f : Space d → ℝ} (hf : Continuous f) {ρ o a : ℝ} (hρ : ρ ≤ 1)
    (hmod : ∀ x ∈ cube 3, ∀ y ∈ cube 3, ‖y - x‖ ≤ ρ → |f y - f x| ≤ o) {r : ℕ} {γ : ℕ → Space d} (h0 : γ 0 ∈ cube 1) (hr : γ r ∉ cube 2)
    (hstep : ∀ i < r, ‖γ (i + 1) - γ i‖ ≤ ρ) (ha : ∀ i ≤ r, a ≤ f (γ i)) : a - o ≤ annularHeight f := by
  classical
  have hex : ∃ k, γ k ∉ cube 2 := ⟨r, hr⟩
  set k := Nat.find hex with hk
  have hkr : k ≤ r := Nat.find_min' hex hr
  have hin : ∀ i < k, γ i ∈ cube 2 := fun i hi => not_not.1 (Nat.find_min hex hi)
  let S : Set (Space d) := {x | a - o ≤ f x}
  have hseg : ∀ i < k, segment ℝ (γ i) (γ (i + 1)) ⊆ S := by
    intro i hi z hz
    have hi2 := hin i hi
    have hs := hstep i (hi.trans_le hkr)
    have h3 : γ (i + 1) ∈ cube 3 := fun j => by
      have h4 := (PiLp.norm_apply_le (γ (i + 1) - γ i) j).trans hs
      rw [PiLp.sub_apply, Real.norm_eq_abs] at h4
      have h5 := hi2 j
      have h6 := abs_add_le (γ (i + 1) j - γ i j) (γ i j)
      rw [sub_add_cancel] at h6; linarith
    have hi3 := cube_mono (by norm_num : (2 : ℝ) ≤ 3) hi2
    have hz3 := (convex_cube 3).segment_subset hi3 h3 hz
    have hzn : ‖z - γ i‖ ≤ ρ := (norm_sub_le_of_mem_segment hz).trans hs
    have := (abs_le.1 (hmod _ hi3 z hz3 hzn)).1
    have := ha i (hi.le.trans hkr)
    change a - o ≤ f z; linarith
  have hk0 : 0 < k := Nat.pos_of_ne_zero fun h => Nat.find_spec hex (by rw [← hk, h]; exact cube_mono one_le_two h0)
  have hjoin : ∀ i ≤ k, JoinedIn S (γ 0) (γ i) := by
    intro i
    induction i with
    | zero => exact fun _ => JoinedIn.refl (hseg 0 hk0 (left_mem_segment ℝ _ _))
    | succ i ih => exact fun h => (ih (Nat.le_of_succ_le h)).trans (JoinedIn.of_segment_subset (hseg i h))
  obtain ⟨p, hp⟩ := hjoin k le_rfl
  obtain ⟨P', hP', hs⟩ := exists_crossing (p : C(I, Space d)) (by simpa using h0) (by simpa using Nat.find_spec hex)
  refine le_trans (le_ciInf fun t => ?_) (ST.le_annularHeight hf hP')
  obtain ⟨s, hs⟩ := hs t
  rw [hs]; exact hp s

end ThickPoints.On
