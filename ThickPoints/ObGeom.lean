import ThickPoints.SkelRT3
import NonposCharge.Proofs.S16ShaPiece

/-! Step E3a, part 1: the two ends of an edge are far apart; the cube of radius `P₀(k) 2^{-k}` is in a ball of radius `disp C q k`; chains in a set. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory Filter Topology Set
open PositiveQMetric NonposCharge
open HigherDimLFPP.DGZ (cbox obox)
open HigherDimLFPP.Perc (Zd LAdj)
open scoped unitInterval NNReal ENNReal

namespace ThickPoints.Ob

open ThickPoints.RT3
open NonposCharge.Proofs.Sha (two_rpow_pos)

variable {d : ℕ}

/-- The displacement `disp` with real exponents: every point of the cube is in the ball. -/
theorem exists_disp {P₀ : Polynomial ℝ} (hP₀ : ∀ i, 0 ≤ P₀.coeff i) :
    ∃ (C : ℝ) (q : ℕ), ∀ (k : ℕ) (x z : Space d), z ∈ cbox x (P₀.eval (k : ℝ) * (2 : ℝ) ^ (-(k : ℝ))) → ‖z - x‖ ≤ disp C q k := by
  refine ⟨Real.sqrt d * ∑ i ∈ Finset.range (P₀.natDegree + 1), P₀.coeff i, P₀.natDegree, fun k x z hz => ?_⟩
  refine (NonposCharge.Proofs.norm_le_of_mem_cbox_S04Aco hz).trans ?_
  have h1 : P₀.eval (k : ℝ) ≤ (∑ i ∈ Finset.range (P₀.natDegree + 1), P₀.coeff i) * ((k : ℝ) + 2) ^ P₀.natDegree := by
    rw [Polynomial.eval_eq_sum_range, Finset.sum_mul]
    refine Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_left ?_ (hP₀ i)
    have hk : (0 : ℝ) ≤ k := k.cast_nonneg
    exact (pow_le_pow_left₀ hk (by linarith) i).trans (pow_le_pow_right₀ (by linarith) (Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)))
  have h2 : (2 : ℝ) ^ (-(k : ℝ)) = (2 : ℝ)⁻¹ ^ k := by rw [Real.rpow_neg two_pos.le, Real.rpow_natCast, inv_pow]
  rw [h2, disp, mul_assoc (Real.sqrt d), mul_assoc (Real.sqrt d)]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h1 (by positivity)) (Real.sqrt_nonneg _)

/-- The ends of a level edge. -/
theorem sep_level (hd : 0 < d) {k : ℕ} {n n' : Zd d} (h : LAdj n n') {p p' : Space d}
    (hp : p ∈ cbox (vtx k n) (rhoZero * (2 : ℝ) ^ (-(k : ℝ)))) (hp' : p' ∈ cbox (vtx k n') (rhoZero * (2 : ℝ) ^ (-(k : ℝ)))) :
    ∃ i, 3 * (2 : ℝ) ^ (-(k : ℝ)) ≤ |p i - p' i| := by
  obtain ⟨i, hi⟩ : ∃ i, n i - n' i ≠ 0 := by
    by_contra hcon
    push Not at hcon
    simp [LAdj, hcon] at h
  have h1 : (1 : ℝ) ≤ |(n i : ℝ) - n' i| := by exact_mod_cast Int.one_le_abs hi
  have hr := two_rpow_pos (k : ℝ)
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  refine ⟨i, ?_⟩
  have a1 := hp i
  have a2 := hp' i
  have e : vtx k n i - vtx k n' i = 32 * d * (2 : ℝ) ^ (-(k : ℝ)) * ((n i : ℝ) - n' i) := by
    simp only [vtx, HigherDimLFPP.DGZ.latPt_apply, meshL, ellZero]; ring
  have a3 : 32 * (2 : ℝ) ^ (-(k : ℝ)) ≤ |vtx k n i - vtx k n' i| := by
    rw [e, abs_mul, abs_of_nonneg (by positivity)]
    calc 32 * (2 : ℝ) ^ (-(k : ℝ)) ≤ 32 * d * (2 : ℝ) ^ (-(k : ℝ)) := by nlinarith
      _ ≤ _ := le_mul_of_one_le_right (by positivity) h1
  have a4 : |vtx k n i - vtx k n' i| ≤ |p i - vtx k n i| + |p i - p' i| + |p' i - vtx k n' i| := by
    rw [show vtx k n i - vtx k n' i = -(p i - vtx k n i) + (p i - p' i) + (p' i - vtx k n' i) by ring]
    refine (abs_add_three _ _ _).trans ?_
    rw [abs_neg]
  rw [rhoZero] at a1 a2
  linarith

/-- The ends of an interlevel edge. -/
theorem sep_inter (hd : 0 < d) {k : ℕ} {n : Zd d} {p p' : Space d}
    (hp : p ∈ cbox (vtx k n) (rhoZero * (2 : ℝ) ^ (-(k : ℝ))))
    (hp' : p' ∈ cbox (vtx (k + 1) (child n)) (rhoZero * (2 : ℝ) ^ (-((k + 1 : ℕ) : ℝ)))) :
    ∃ i, 3 * (2 : ℝ) ^ (-(k : ℝ)) ≤ |p i - p' i| := by
  have hr := two_rpow_pos (k : ℝ)
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  refine ⟨⟨0, hd⟩, ?_⟩
  have a1 := hp ⟨0, hd⟩
  have a2 := hp' ⟨0, hd⟩
  have hk : (2 : ℝ) ^ (-((k + 1 : ℕ) : ℝ)) = (2 : ℝ) ^ (-(k : ℝ)) / 2 := by
    push_cast; rw [neg_add, ← sub_eq_add_neg, Real.rpow_sub two_pos, Real.rpow_one]
  have e : vtx (k + 1) (child n) ⟨0, hd⟩ - vtx k n ⟨0, hd⟩ = 16 * d * (2 : ℝ) ^ (-(k : ℝ)) := by
    simp only [vtx, HigherDimLFPP.DGZ.latPt_apply, meshL, ellZero, child, hk]; push_cast; simp; ring
  rw [hk] at a2
  have a4 : 16 * (2 : ℝ) ^ (-(k : ℝ)) ≤ 16 * d * (2 : ℝ) ^ (-(k : ℝ)) := by nlinarith
  rw [rhoZero] at a1 a2
  rw [abs_sub_comm]
  refine le_trans ?_ (le_abs_self _)
  have b1 := (abs_le.1 a1).2
  have b2 := (abs_le.1 a2).1
  linarith

/-- A polygonal path in a set joins its ends. -/
theorem joinedIn_of_polygonal {Q : ℝ → Space d} {p p' : Space d} (hQ : NonposCharge.IsPolygonal Q p p') {F : Set (Space d)}
    (h : ∀ s ∈ Icc (0 : ℝ) 1, Q s ∈ F) : JoinedIn F p p' := by
  have hP := NonposCharge.Proofs.IsPolygonal.isPcw hQ
  exact ⟨⟨⟨fun s : I => Q s, continuousOn_iff_continuous_domRestrict.1 hP.continuousOn⟩, hP.source, hP.target⟩, fun s => h s s.2⟩

/-- A chain of joined points; a chain with one point needs that this point is in the set. -/
theorem joinedIn_chain {α X : Type*} [TopologicalSpace X] {R : α → α → Prop} {g : α → X} {F : Set X} :
    ∀ (γ : List α) (u v : α), γ.IsChain R → γ.head? = some u → γ.getLast? = some v → (u = v → g u ∈ F) →
      (∀ a ∈ γ, ∀ b ∈ γ, R a b → JoinedIn F (g a) (g b)) → JoinedIn F (g u) (g v)
  | [], _, _, _, h, _, _, _ => by simp at h
  | [a], u, v, _, h1, h2, hm, _ => by
    simp only [List.head?_cons, Option.some.injEq, List.getLast?_singleton] at h1 h2
    subst h1; subst h2
    exact JoinedIn.refl (hm rfl)
  | a :: b :: l, u, v, hc, h1, h2, _, he => by
    simp only [List.head?_cons, Option.some.injEq] at h1
    subst h1
    rw [List.isChain_cons_cons] at hc
    rw [List.getLast?_cons_cons] at h2
    have h0 := he a (by simp) b (by simp) hc.1
    exact h0.trans (joinedIn_chain (b :: l) b v hc.2 rfl h2 (fun _ => h0.target_mem)
      fun x hx y hy => he x (List.mem_cons_of_mem _ hx) y (List.mem_cons_of_mem _ hy))

end ThickPoints.Ob
