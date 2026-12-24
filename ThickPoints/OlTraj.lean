import ThickPoints.OlStep

/-!
# Step G9 (the moving surface), part 2: the recursion and its invariants

`traj … k = (f_k, x_k)`: the defining function and the positions after `k` steps. The motion is `x_{k+1} = Ψ_k⁻¹(x_k)`,
`f_{k+1} = f_k ∘ Ψ_k`, `Ψ_k = id - shift_k`. The inverse is `Function.invFun`, so the recursion makes sense for all coefficients;
for bounded ones `Ψ_k` is bijective (G5).
-/

set_option autoImplicit false
noncomputable section
open Set
open PositiveQMetric

namespace ThickPoints.Ol

open ThickPoints.Gd (RelGrad)
open ThickPoints.Ge

variable {d : ℕ} {J : Type} [Fintype J] {U : Type*}

/-- The defining function and the positions after `k` steps. -/
def traj (χ : ℕ → J → Space d → ℝ) (c : ℕ → J → Space d) (l : ℕ → ℝ) (e : ℝ) (f₀ : Space d → ℝ) (p₀ : U → Space d) (η : ℕ → J → ℝ) :
    ℕ → (Space d → ℝ) × (U → Space d)
  | 0 => (f₀, p₀)
  | k + 1 =>
    (fun x => (traj χ c l e f₀ p₀ η k).1 (x - shift (χ k) (c k) (l k) e (η k) (traj χ c l e f₀ p₀ η k).1 x),
      fun u => Function.invFun (fun x => x - shift (χ k) (c k) (l k) e (η k) (traj χ c l e f₀ p₀ η k).1 x) ((traj χ c l e f₀ p₀ η k).2 u))

variable {χ : ℕ → J → Space d → ℝ} {c : ℕ → J → Space d} {l : ℕ → ℝ} {R C₀ C A e : ℝ} {N₁ n : ℕ} {f₀ : Space d → ℝ} {p₀ : U → Space d}
  {η η' : ℕ → J → ℝ}

/-- The surface after `k` steps depends only on the coefficients before step `k`. -/
theorem traj_congr (k : ℕ) (h : ∀ i < k, η i = η' i) : traj χ c l e f₀ p₀ η k = traj χ c l e f₀ p₀ η' k := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [traj, ih fun i hi => h i (by omega), h k (by omega)]

/-- **The invariants** of the recursion, for `k ≤ n`. -/
theorem traj_inv (hC : 1 + N₁ * (10 * |C₀| + 10) ≤ C) (hl : ∀ k, 0 < l k) (hlR : ∀ k, l k = R * l (k + 1)) (hA : 0 ≤ A) (he : 0 ≤ e)
    (heA : 32 * C ^ 2 * (e * A) ≤ 1) (hR : 8 ≤ R) (h : ∀ k < n, IsCutoffs (χ k) (c k) (l k) C₀ N₁) (hη : ∀ k j, |η k j| ≤ A)
    (hf : RelGrad f₀ (R * l 0)) (h0 : ∀ u, f₀ (p₀ u) = 0) :
    ∀ k ≤ n, RelGrad (traj χ c l e f₀ p₀ η k).1 (R * l k) ∧ (∀ u, (traj χ c l e f₀ p₀ η k).1 ((traj χ c l e f₀ p₀ η k).2 u) = 0) ∧
      (∀ u, ‖(traj χ c l e f₀ p₀ η k).2 u - p₀ u‖ ≤ (l 0 - l k) / 16) ∧
      ∀ u u', ‖(traj χ c l e f₀ p₀ η k).2 u - (traj χ c l e f₀ p₀ η k).2 u'‖ ≤ 2 ^ k * ‖p₀ u - p₀ u'‖ := by
  intro k
  induction k with
  | zero => exact fun _ => ⟨hf, h0, fun u => by simp [traj], fun u u' => by simp [traj]⟩
  | succ k ih =>
    intro hk
    obtain ⟨i1, i2, i3, i4⟩ := ih (by omega)
    obtain ⟨s0, s1, s2, s3⟩ := shift_bounds hC (hl k) hA he heA hR (h k (by omega)) i1 (hη k)
    obtain ⟨g1, g2, g3⟩ := Gd.step_complete (hl k) (by linarith) i1 s0 s2 s3
    set S := traj χ c l e f₀ p₀ η k with hS
    set P := shift (χ k) (c k) (l k) e (η k) S.1 with hP
    have hinv : ∀ u, (traj χ c l e f₀ p₀ η (k + 1)).2 u - P ((traj χ c l e f₀ p₀ η (k + 1)).2 u) = S.2 u := fun u =>
      Function.rightInverse_invFun g1.2 (S.2 u)
    refine ⟨by rw [← hlR k]; exact g3, fun u => ?_, fun u => ?_, fun u u' => ?_⟩
    · change S.1 ((traj χ c l e f₀ p₀ η (k + 1)).2 u - P ((traj χ c l e f₀ p₀ η (k + 1)).2 u)) = 0
      rw [hinv u, i2 u]
    · set y := (traj χ c l e f₀ p₀ η (k + 1)).2 u with hy
      have e1 : y - p₀ u = P y + (S.2 u - p₀ u) := by rw [← hinv u]; abel
      rw [e1]
      refine (norm_add_le_of_le (s1 y) (i3 u)).trans ?_
      have := hlR k
      nlinarith [hl (k + 1)]
    · refine (g2 _ _).trans ?_
      rw [hinv u, hinv u', pow_succ]
      linarith [i4 u u']

/-- The equation of the motion. -/
theorem traj_move (hC : 1 + N₁ * (10 * |C₀| + 10) ≤ C) (hl : ∀ k, 0 < l k) (hlR : ∀ k, l k = R * l (k + 1)) (hA : 0 ≤ A) (he : 0 ≤ e)
    (heA : 32 * C ^ 2 * (e * A) ≤ 1) (hR : 8 ≤ R) (h : ∀ k < n, IsCutoffs (χ k) (c k) (l k) C₀ N₁) (hη : ∀ k j, |η k j| ≤ A)
    (hf : RelGrad f₀ (R * l 0)) (h0 : ∀ u, f₀ (p₀ u) = 0) {k : ℕ} (hk : k < n) (u : U) :
    (traj χ c l e f₀ p₀ η (k + 1)).2 u = (traj χ c l e f₀ p₀ η k).2 u +
      (e * l k * rev (χ k) (η k) ((traj χ c l e f₀ p₀ η (k + 1)).2 u)) •
        dirField (χ k) (c k) (traj χ c l e f₀ p₀ η k).1 ((traj χ c l e f₀ p₀ η (k + 1)).2 u) := by
  obtain ⟨i1, -⟩ := traj_inv hC hl hlR hA he heA hR h hη hf h0 k hk.le
  obtain ⟨s0, -, s2, s3⟩ := shift_bounds hC (hl k) hA he heA hR (h k hk) i1 (hη k)
  obtain ⟨g1, -⟩ := Gd.step_complete (hl k) (by linarith) i1 s0 s2 s3
  exact eq_add_of_sub_eq (Function.rightInverse_invFun g1.2 ((traj χ c l e f₀ p₀ η k).2 u))

end ThickPoints.Ol
