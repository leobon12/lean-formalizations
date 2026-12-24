import ThickPoints.SkelRT2

/-! # G10, part 2: deterministic estimates on the moving surface (error of the averages, Lipschitz bound, gain) -/

set_option autoImplicit false
noncomputable section
open Set
open PositiveQMetric
open ThickPoints.RT2

namespace ThickPoints.Om

variable {d n : ℕ} {J : Type} [Fintype J]

/-- The square `[-2,2]²`. -/
abbrev Sq : Set (ℝ × ℝ) := Icc (-2 : ℝ) 2 ×ˢ Icc (-2 : ℝ) 2

/-- The conclusion of G9 for one `A` and one `n`. -/
structure Surf (C κ A : ℝ) (N₁ M : ℕ) (c : Fin n → J → Space d) (χ : Fin n → J → Space d → ℝ) (D : Fin n → (Fin n → J → ℝ) → Space d → ℝ)
    (pos : ℕ → (Fin n → J → ℝ) → ℝ × ℝ → Space d) : Prop where
  cutoff : ∀ k j x, χ k j x ∈ Icc (0 : ℝ) 1 ∧ (χ k j x ≠ 0 → ‖x - c k j‖ ≤ (2 : ℝ)⁻¹ ^ (M * k.1))
  overlap : ∀ k x, Set.ncard {j | ‖x - c k j‖ ≤ 2 * (2 : ℝ)⁻¹ ^ (M * k.1)} ≤ N₁
  adapted : ∀ η, (∀ k j, |η k j| ≤ A) → ∀ η', (∀ k j, |η' k j| ≤ A) → ∀ k : Fin n, AgreeBefore k.1 η η' → D k η = D k η' ∧ pos k.1 η = pos k.1 η'
  bound : ∀ η, (∀ k j, |η k j| ≤ A) → ∀ k j x, |χ k j x * D k η x| ≤ C
  lip : ∀ η, (∀ k j, |η k j| ≤ A) → ∀ k j x y, |χ k j x * D k η x - χ k j y * D k η y| ≤ C * 2 ^ (M * k.1) * ‖x - y‖
  one : ∀ η, (∀ k j, |η k j| ≤ A) → ∀ u ∈ Sq, ∀ k : Fin n, ∃ j, χ k j (pos k.1 η u) = 1
  near : ∀ η, (∀ k j, |η k j| ≤ A) → ∀ u ∈ Sq, ‖pos n η u - flat d u‖ ≤ 1 / 10
  pos_lip : ∀ η, (∀ k j, |η k j| ≤ A) → ∀ u u', ‖pos n η u - pos n η u'‖ ≤ 2 ^ (n + 1) * ‖u - u'‖
  gain : ∀ η, (∀ k j, |η k j| ≤ A) → ∀ u ∈ Sq,
    κ / A * ∑ k : Fin n, (∑ j, η k j * χ k j (pos k.1 η u)) ^ 2 ≤ ∑ k : Fin n, ∑ j, η k j * (χ k j (pos n η u) * D k η (pos n η u))

theorem surf_of_G9 (h : StG9) (hd : 3 ≤ d) : ∃ (C κ : ℝ) (N₁ M : ℕ), 1 ≤ C ∧ 0 < κ ∧ 1 ≤ M ∧ ∀ (A : ℝ) (n : ℕ), 1 ≤ A →
    ∃ (J : Type) (_ : Fintype J) (c : Fin n → J → Space d) (χ : Fin n → J → Space d → ℝ) (D : Fin n → (Fin n → J → ℝ) → Space d → ℝ)
      (pos : ℕ → (Fin n → J → ℝ) → ℝ × ℝ → Space d), Surf C κ A N₁ M c χ D pos := by
  obtain ⟨C, κ, N₁, M, hC, hκ, hM, h⟩ := h d hd
  refine ⟨C, κ, N₁, M, hC, hκ, hM, fun A n hA => ?_⟩
  obtain ⟨J, i, c, χ, D, pos, h1, h2, h3⟩ := h A n hA
  exact ⟨J, i, c, χ, D, pos, h1, h2, fun η hη => (h3 η hη).1, fun η hη => (h3 η hη).2.1, fun η hη => (h3 η hη).2.2.1, fun η hη => (h3 η hη).2.2.2.1,
    fun η hη => (h3 η hη).2.2.2.2.1, fun η hη => (h3 η hη).2.2.2.2.2.1, fun η hη => (h3 η hη).2.2.2.2.2.2⟩

/-- A sum with at most `N` nonzero terms. -/
theorem abs_sum_le_card {f : J → ℝ} {s : Set J} {N : ℕ} {b : ℝ} (hb : 0 ≤ b) (hs : s.ncard ≤ N) (h0 : ∀ j, f j ≠ 0 → j ∈ s) (hf : ∀ j, |f j| ≤ b) :
    |∑ j, f j| ≤ N * b := by
  classical
  have h1 : ∑ j, f j = ∑ j ∈ s.toFinset, f j := by
    refine (Finset.sum_subset (Finset.subset_univ _) fun j _ hj => ?_).symm
    by_contra h; exact hj (Set.mem_toFinset.2 (h0 j h))
  rw [h1]
  calc |∑ j ∈ s.toFinset, f j| ≤ ∑ j ∈ s.toFinset, |f j| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _j ∈ s.toFinset, b := Finset.sum_le_sum fun j _ => hf j
    _ = s.ncard * b := by rw [Finset.sum_const, nsmul_eq_mul, Set.ncard_eq_toFinset_card']
    _ ≤ N * b := by gcongr

/-- The second part of G8 for a fixed averaging operator. -/
def AvgOK (K : Space d → ℝ) : Prop :=
  ∀ (s Λ : ℝ) (φ : Space d → ℝ), 0 < s → (∀ x y, |φ x - φ y| ≤ Λ * ‖x - y‖) → ∀ x, |avgOp K s φ x - φ x| ≤ 2 * s * Λ ∧ ((∀ y, ‖y - x‖ ≤ 2 * s → φ y = 0) → avgOp K s φ x = 0)

variable {C κ A : ℝ} {N₁ M : ℕ} {c : Fin n → J → Space d} {χ : Fin n → J → Space d → ℝ} {D : Fin n → (Fin n → J → ℝ) → Space d → ℝ}
  {pos : ℕ → (Fin n → J → ℝ) → ℝ × ℝ → Space d}

/-- **Error of the averages** at the noise scales `ℓ_k/L`, and of the rounding. -/
theorem Surf.error (hS : Surf C κ A N₁ M c χ D pos) {K : Space d → ℝ} (hK : AvgOK K) (hC : 0 ≤ C) (hA : 0 ≤ A) {L e : ℝ} (hL : 2 ≤ L) (he : 0 ≤ e)
    {η ζ : Fin n → J → ℝ} (hη : ∀ k j, |η k j| ≤ A) (hζ : ∀ k j, |ζ k j| ≤ A) (hηζ : ∀ k j, |η k j - ζ k j| ≤ e) (x : Space d) :
    |∑ k : Fin n, ∑ j, ζ k j * avgOp K ((2 : ℝ)⁻¹ ^ (M * k.1) / L) (fun y => χ k j y * D k η y) x - ∑ k : Fin n, ∑ j, η k j * (χ k j x * D k η x)|
      ≤ n * (N₁ * (A * (2 * C / L) + e * C)) := by
  have hL0 : 0 < L := by linarith
  rw [← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have key : ∀ k : Fin n, |∑ j, ζ k j * avgOp K ((2 : ℝ)⁻¹ ^ (M * k.1) / L) (fun y => χ k j y * D k η y) x - ∑ j, η k j * (χ k j x * D k η x)| ≤ N₁ * (A * (2 * C / L) + e * C) := by
    intro k
    rw [← Finset.sum_sub_distrib]
    set ℓ : ℝ := (2 : ℝ)⁻¹ ^ (M * k.1) with hℓ
    have hℓ0 : 0 < ℓ := by positivity
    have hs0 : 0 < ℓ / L := by positivity
    have hsℓ : 2 * (ℓ / L) ≤ ℓ := by
      rw [mul_div_assoc', div_le_iff₀ hL0]; nlinarith
    have hsum : 2 * (ℓ / L) * (C * 2 ^ (M * k.1)) = 2 * C / L := by
      have : ℓ * 2 ^ (M * k.1) = 1 := by rw [hℓ, ← mul_pow]; norm_num
      calc _ = 2 * C / L * (ℓ * 2 ^ (M * k.1)) := by ring
        _ = _ := by rw [this, mul_one]
    refine abs_sum_le_card (s := {j | ‖x - c k j‖ ≤ 2 * ℓ}) (by positivity) (hS.overlap k x) (fun j hj => ?_) fun j => ?_
    · by_contra hfar
      simp only [mem_ofPred_eq, not_le] at hfar
      have h0 : ∀ y, ‖y - x‖ ≤ 2 * (ℓ / L) → χ k j y * D k η y = 0 := by
        intro y hy
        by_contra hne
        have h1 := (hS.cutoff k j y).2 (left_ne_zero_of_mul hne)
        have h2 : ‖x - c k j‖ ≤ ‖y - x‖ + ‖y - c k j‖ := by
          rw [norm_sub_rev y x]; exact norm_sub_le_norm_sub_add_norm_sub x y (c k j)
        linarith
      apply hj
      rw [(hK _ _ _ hs0 (hS.lip η hη k j) x).2 h0, h0 x (by simp; positivity)]; ring
    · have h1 := (hK _ _ _ hs0 (hS.lip η hη k j) x).1
      rw [hsum] at h1
      have h2 := hS.bound η hη k j x
      set a := avgOp K (ℓ / L) (fun y => χ k j y * D k η y) x
      set b := χ k j x * D k η x
      calc |ζ k j * a - η k j * b| = |ζ k j * (a - b) - (η k j - ζ k j) * b| := by congr 1; ring
        _ ≤ |ζ k j * (a - b)| + |(η k j - ζ k j) * b| := abs_sub _ _
        _ = |ζ k j| * |a - b| + |η k j - ζ k j| * |b| := by rw [abs_mul, abs_mul]
        _ ≤ _ := by
          have := hζ k j; have := hηζ k j
          gcongr
  calc _ ≤ ∑ _k : Fin n, (N₁ * (A * (2 * C / L) + e * C) : ℝ) := Finset.sum_le_sum fun k _ => key k
    _ = _ := by simp

/-- The main term of the drift at the final position. -/
def drift (χ : Fin n → J → Space d → ℝ) (D : Fin n → (Fin n → J → ℝ) → Space d → ℝ) (pos : ℕ → (Fin n → J → ℝ) → ℝ × ℝ → Space d) (η : Fin n → J → ℝ) (u : ℝ × ℝ) : ℝ :=
  ∑ k : Fin n, ∑ j, η k j * (χ k j (pos n η u) * D k η (pos n η u))

/-- **Lipschitz bound** of the drift on the surface. -/
theorem Surf.drift_lip (hS : Surf C κ A N₁ M c χ D pos) (hC : 0 ≤ C) (hA : 0 ≤ A) (hM : 1 ≤ M) {η : Fin n → J → ℝ} (hη : ∀ k j, |η k j| ≤ A) (u u' : ℝ × ℝ) :
    |drift χ D pos η u - drift χ D pos η u'| ≤ 4 * N₁ * A * C * 2 ^ ((M + 1) * n) * ‖u - u'‖ := by
  set x := pos n η u
  set x' := pos n η u'
  have hx : ‖x - x'‖ ≤ 2 ^ (n + 1) * ‖u - u'‖ := hS.pos_lip η hη u u'
  have key : ∀ k : Fin n, |∑ j, η k j * (χ k j x * D k η x) - ∑ j, η k j * (χ k j x' * D k η x')| ≤ (2 * N₁ * A * C * ‖x - x'‖) * 2 ^ (M * k.1) := by
    intro k
    rw [← Finset.sum_sub_distrib]
    refine (abs_sum_le_card (s := {j | ‖x - c k j‖ ≤ 2 * (2 : ℝ)⁻¹ ^ (M * k.1)} ∪ {j | ‖x' - c k j‖ ≤ 2 * (2 : ℝ)⁻¹ ^ (M * k.1)}) (N := N₁ + N₁)
      (b := A * (C * 2 ^ (M * k.1) * ‖x - x'‖)) (by positivity) ?_ (fun j hj => ?_) fun j => ?_).trans (le_of_eq (by push_cast; ring))
    · exact (Set.ncard_union_le _ _).trans (add_le_add (hS.overlap k x) (hS.overlap k x'))
    · by_contra hfar
      simp only [mem_union, mem_ofPred_eq, not_or, not_le] at hfar
      have hp : (0 : ℝ) < (2 : ℝ)⁻¹ ^ (M * k.1) := by positivity
      have h1 : χ k j x = 0 := by
        by_contra h; linarith [(hS.cutoff k j x).2 h, hfar.1]
      have h2 : χ k j x' = 0 := by
        by_contra h; linarith [(hS.cutoff k j x').2 h, hfar.2]
      apply hj; rw [h1, h2]; ring
    · rw [← mul_sub, abs_mul]
      exact mul_le_mul (hη k j) (hS.lip η hη k j x x') (abs_nonneg _) hA
  have hgeom : ∀ m : ℕ, ∑ k : Fin m, (2 : ℝ) ^ (M * k.1) ≤ 2 ^ (M * m) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Fin.sum_univ_castSucc]
      simp only [Fin.val_castSucc, Fin.val_last]
      have h1 : (2 : ℝ) ^ (M * m) * 2 ≤ 2 ^ (M * (m + 1)) := by
        rw [← pow_succ]; exact pow_le_pow_right₀ (by norm_num) (by nlinarith)
      linarith
  unfold drift
  rw [← Finset.sum_sub_distrib]
  calc _ ≤ ∑ k : Fin n, (2 * N₁ * A * C * ‖x - x'‖) * 2 ^ (M * k.1) := (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ => key k)
    _ = (2 * N₁ * A * C * ‖x - x'‖) * ∑ k : Fin n, (2 : ℝ) ^ (M * k.1) := by rw [Finset.mul_sum]
    _ ≤ (2 * N₁ * A * C * (2 ^ (n + 1) * ‖u - u'‖)) * 2 ^ (M * n) := by gcongr; exact hgeom n
    _ = _ := by rw [show (M + 1) * n = M * n + n by ring, pow_add, pow_succ]; ring

end ThickPoints.Om
