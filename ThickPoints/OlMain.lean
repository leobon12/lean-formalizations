import ThickPoints.OlTraj
import ThickPoints.GeCut
import ThickPoints.GfMain
import ThickPoints.SkelRT2

/-!
# Step G9: the moving surface (Lemma 4.2 and the deterministic part of Lemma 4.3)

`main_G9 : RT2.StG9`. Constants: `C₀, N₁` from G6b, `C = 1 + N₁(10|C₀| + 10)` (G6), `R = 2^M ≥ max(8, R₁)` and `ε₁ ≤ 1/(32C²)`
(G7, G5), `κ = ε₁/8`.
-/

set_option autoImplicit false
noncomputable section
open Set
open PositiveQMetric

namespace ThickPoints.Ol

open ThickPoints.Gd (RelGrad)
open ThickPoints.Ge

theorem flat_sub_le (d : ℕ) (u u' : ℝ × ℝ) : ‖RT2.flat d u - RT2.flat d u'‖ ≤ 2 * ‖u - u'‖ := by
  have h1 : |u.1 - u'.1| ≤ ‖u - u'‖ := norm_fst_le (u - u')
  have h2 : |u.2 - u'.2| ≤ ‖u - u'‖ := norm_snd_le (u - u')
  have key : ∑ i : Fin d, ‖(RT2.flat d u - RT2.flat d u') i‖ ^ 2 ≤ (u.1 - u'.1) ^ 2 + (u.2 - u'.2) ^ 2 := by
    have e : ∀ i : Fin d, ‖(RT2.flat d u - RT2.flat d u') i‖ ^ 2 =
        (fun m : ℕ => if m = 0 then (u.1 - u'.1) ^ 2 else if m = 1 then (u.2 - u'.2) ^ 2 else 0) i.1 := fun i => by
      simp only [RT2.flat, PiLp.sub_apply, Real.norm_eq_abs, sq_abs]
      split_ifs <;> simp
    rw [Finset.sum_congr rfl fun i _ => e i,
      Fin.sum_univ_eq_sum_range (fun m : ℕ => if m = 0 then (u.1 - u'.1) ^ 2 else if m = 1 then (u.2 - u'.2) ^ 2 else 0) d]
    refine (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (Nat.le_add_right d 2)) fun i _ _ => ?_).trans ?_
    · split_ifs <;> positivity
    · simp [Finset.sum_range_succ', add_comm]
  rw [EuclideanSpace.norm_eq]
  refine Real.sqrt_le_iff.2 ⟨by positivity, key.trans ?_⟩
  have := sq_le_sq' (by linarith [neg_abs_le (u.1 - u'.1)]) ((le_abs_self _).trans h1)
  have := sq_le_sq' (by linarith [neg_abs_le (u.2 - u'.2)]) ((le_abs_self _).trans h2)
  nlinarith [sq_nonneg ‖u - u'‖]

theorem norm_flat_le (d : ℕ) {u : ℝ × ℝ} (hu : u ∈ Icc (-2 : ℝ) 2 ×ˢ Icc (-2 : ℝ) 2) : ‖RT2.flat d u‖ ≤ 4 := by
  have h0 : RT2.flat d 0 = 0 := by ext i; simp [RT2.flat]
  have h := flat_sub_le d u 0
  rw [h0, sub_zero, sub_zero] at h
  have : ‖u‖ ≤ 2 := max_le (abs_le.2 hu.1) (abs_le.2 hu.2)
  linarith

/-- The coefficients continued by `0` after the last step. -/
def extend {n : ℕ} {J : Type} (η : Fin n → J → ℝ) (k : ℕ) (j : J) : ℝ := if h : k < n then η ⟨k, h⟩ j else 0

theorem extend_fin {n : ℕ} {J : Type} (η : Fin n → J → ℝ) (k : Fin n) : extend η k.1 = η k := by
  funext j; simp [extend]

/-- **Step G9.** -/
theorem main_G9 : RT2.StG9 := by
  intro d hd
  obtain ⟨C₀, N₁, -, hcut⟩ := exists_cutoffs d
  set C : ℝ := 1 + N₁ * (10 * |C₀| + 10) with hCdef
  have hC1 : 1 ≤ C := by have : 0 ≤ N₁ * (10 * |C₀| + 10) := by positivity
                         linarith
  have hC0 : 0 < C := by linarith
  obtain ⟨R₁, ε', hR₁, hε', hgain⟩ := Gf.main_G7General.{0} C (1 / 2) hC1 (by norm_num)
  obtain ⟨M, hM⟩ := pow_unbounded_of_one_lt (max 8 R₁) (one_lt_two (α := ℝ))
  set R : ℝ := 2 ^ M with hRdef
  have hR8 : 8 ≤ R := (le_max_left _ _).trans hM.le
  have hRR : R₁ ≤ R := (le_max_right _ _).trans hM.le
  have hR0 : 0 < R := by linarith
  have hM1 : 1 ≤ M := by
    rcases Nat.eq_zero_or_pos M with h | h
    · rw [hRdef, h, pow_zero] at hR8; norm_num at hR8
    · exact h
  set ε₁ : ℝ := min ε' (1 / (32 * C ^ 2)) with hε₁
  have hε0 : 0 < ε₁ := lt_min hε' (by positivity)
  have hεC : 32 * C ^ 2 * ε₁ ≤ 1 := by
    have := (le_div_iff₀ (by positivity)).1 (min_le_right ε' (1 / (32 * C ^ 2)))
    rw [mul_comm]; exact this
  refine ⟨C, ε₁ / 8, N₁, M, hC1, by positivity, hM1, fun A n hA => ?_⟩
  have hA0 : 0 < A := by linarith
  set l : ℕ → ℝ := fun k => (2 : ℝ)⁻¹ ^ (M * k) with hldef
  have hl : ∀ k, 0 < l k := fun k => by positivity
  have hl0 : l 0 = 1 := by simp [hldef]
  have hlk : ∀ k, l k = (R ^ k)⁻¹ := fun k => by rw [hldef, hRdef]; simp only [inv_pow, pow_mul]
  have hlR : ∀ k, l k = R * l (k + 1) := fun k => by rw [hlk, hlk, pow_succ]; field_simp
  obtain ⟨J, hJ, hJ'⟩ := hcut 5 (l n) (by norm_num) (hl n)
  have hln : ∀ k, k ≤ n → l n ≤ l k := fun k hk => pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.mul_le_mul_left M hk)
  have hex : ∀ k : ℕ, ∃ (χ : J → Space d → ℝ) (c : J → Space d), k ≤ n → IsCutoffs χ c (l k) C₀ N₁ ∧ ∀ x, ‖x‖ ≤ 5 → ∃ j, χ j x = 1 := fun k => by
    by_cases hk : k ≤ n
    · obtain ⟨χ, c, -, h⟩ := hJ' (l k) (hln k hk)
      exact ⟨χ, c, fun _ => h⟩
    · exact ⟨0, 0, fun h => absurd h hk⟩
  choose χ c hχ using hex
  have hcu : ∀ k < n, IsCutoffs (χ k) (c k) (l k) C₀ N₁ := fun k hk => (hχ k hk.le).1
  let L₀ : Space d →L[ℝ] ℝ := EuclideanSpace.proj (⟨2, by omega⟩ : Fin d)
  let f₀ : Space d → ℝ := fun x => L₀ x + 0
  have hf₀ : RelGrad f₀ (R * l 0) := by
    refine Gd.relGrad_linear L₀ (fun h => ?_) 0 (by rw [hl0]; linarith)
    have := congrArg (fun L => L (EuclideanSpace.single (⟨2, by omega⟩ : Fin d) (1 : ℝ))) h
    simp [L₀] at this
  have h0 : ∀ u, f₀ (RT2.flat d u) = 0 := fun u => by simp [f₀, L₀, RT2.flat]
  set e : ℝ := ε₁ / A with hedef
  have he : 0 ≤ e := by positivity
  have heA : 32 * C ^ 2 * (e * A) ≤ 1 := by rw [hedef, div_mul_cancel₀ _ hA0.ne']; exact hεC
  let T : (Fin n → J → ℝ) → ℕ → (Space d → ℝ) × (ℝ × ℝ → Space d) := fun η => traj χ c l e f₀ (RT2.flat d) (extend η)
  refine ⟨J, hJ, fun k => c k, fun k => χ k, fun k η => driftFun (χ k) (c k) (l k) (T η k).1, fun k η => (T η k).2,
    fun k j x => ⟨(hcu k k.2).mem j x, (hcu k k.2).supp j x⟩, fun k x => (hcu k k.2).overlap x, fun η hη => ?_⟩
  have hη' : ∀ k j, |extend η k j| ≤ A := fun k j => by
    unfold extend; split_ifs
    · exact hη _ _
    · simpa using hA0.le
  have inv := traj_inv le_rfl hl hlR hA0.le he heA hR8 hcu hη' hf₀ h0
  have hb := fun (k : ℕ) (hk : k < n) => step_bounds (C := C) le_rfl (hl k) hR8 (hcu k hk) (inv k hk.le).1
  have hnear : ∀ k ≤ n, ∀ u, ‖(T η k).2 u - RT2.flat d u‖ ≤ 1 / 16 := fun k hk u =>
    ((inv k hk).2.2.1 u).trans (by rw [hl0]; linarith [hl k])
  have hcov : ∀ u ∈ Icc (-2 : ℝ) 2 ×ˢ Icc (-2 : ℝ) 2, ∀ k < n, ∃ j, χ k j ((T η k).2 u) = 1 := fun u hu k hk => by
    refine (hχ k hk.le).2 _ ?_
    linarith [norm_le_norm_add_norm_sub' ((T η k).2 u) (RT2.flat d u), hnear k hk.le u, norm_flat_le d hu]
  refine ⟨fun η' _ k hk => ?_, fun k j x => ?_, fun k j x y => ?_, fun u hu k => hcov u hu k k.2,
    fun u _ => (hnear n le_rfl u).trans (by norm_num), fun u u' => ?_, fun u hu => ?_⟩
  · have : T η k = T η' k := traj_congr k.1 fun i hi => by
      have hin : i < n := hi.trans k.2
      rw [← extend_fin η ⟨i, hin⟩ |>.trans (hk ⟨i, hin⟩ hi) |>.trans (extend_fin η' ⟨i, hin⟩).symm]
    simp only [this, and_self]
  · rw [abs_mul]
    refine (mul_le_mul ?_ ((hb k k.2).2.1.2.1 x) (abs_nonneg _) zero_le_one).trans (one_mul C).le
    rw [abs_of_nonneg ((hcu k k.2).mem j x).1]; exact ((hcu k k.2).mem j x).2
  · refine ((hb k k.2).2.1.2.2.2 j y x).trans (le_of_eq ?_)
    rw [hldef]; simp only [inv_pow]; rw [div_inv_eq_mul]; ring
  · refine ((inv n le_rfl).2.2.2 u u').trans ?_
    rw [pow_succ, mul_assoc]
    gcongr
    exact flat_sub_le d u u'
  · have hg : ∀ k < n, Gf.GoodZero (driftFun (χ k) (c k) (l k) (T η k).1) ((T η k).2 u) (dirField (χ k) (c k) (T η k).1 ((T η k).2 u)) (l k) C (1 / 2) :=
      fun k hk => (hb k hk).2.2 _ ((inv k hk.le).2.1 u) (hcov u hu k hk)
    have hΛ : ∀ k, ∃ Λ : Space d →L[ℝ] ℝ, k < n → ‖Λ‖ ≤ C / l k ∧
        (∀ y, |driftFun (χ k) (c k) (l k) (T η k).1 y - Λ (y - (T η k).2 u)| ≤ C * ‖y - (T η k).2 u‖ ^ 2 / l k ^ 2) ∧
        1 / 2 / l k ≤ Λ (dirField (χ k) (c k) (T η k).1 ((T η k).2 u)) := fun k => by
      by_cases hk : k < n
      · obtain ⟨-, Λ, h⟩ := hg k hk
        exact ⟨Λ, fun _ => h⟩
      · exact ⟨0, fun h => absurd h hk⟩
    choose Λ hΛ using hΛ
    have main := hgain R ε₁ A hRR hε0 (min_le_left _ _) hA (Space d) n (fun k => (T η k).2 u) (fun k => rev (χ k) (extend η k))
      (fun k => driftFun (χ k) (c k) (l k) (T η k).1) (fun k => dirField (χ k) (c k) (T η k).1) Λ (fun k hk => by
        rw [← hlk k]
        obtain ⟨-, b1, -, -, b4⟩ := rev_bounds (C := C) le_rfl (hl k) hA0.le (hcu k hk) (hη' k)
        obtain ⟨⟨v0, v1, v2, -⟩, ⟨-, -, w2, -⟩, -⟩ := hb k hk
        exact {
          B_bound := b1
          B_lip := b4
          V_bound := v1
          V_lip := fun y z => convex_univ.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ) (fun z _ => v0 z) (fun z _ => v2 z) (mem_univ z) (mem_univ y)
          D_lip := fun y z => (w2 z y).trans (le_of_eq (by ring))
          D_zero := (hg k hk).1
          Λ_bound := (hΛ k hk).1
          D_taylor := (hΛ k hk).2.1
          gain := (hΛ k hk).2.2
          move := traj_move le_rfl hl hlR hA0.le he heA hR8 hcu hη' hf₀ h0 hk u })
    rw [← Fin.sum_univ_eq_sum_range (fun k => rev (χ k) (extend η k) ((T η k).2 u) ^ 2) n,
      ← Fin.sum_univ_eq_sum_range (fun k => rev (χ k) (extend η k) ((T η n).2 u) * driftFun (χ k) (c k) (l k) (T η k).1 ((T η n).2 u)) n] at main
    simp only [rev, extend_fin, Finset.sum_mul, mul_assoc] at main
    refine le_trans (le_of_eq ?_) main
    ring

end ThickPoints.Ol
