import NonposCharge.Proofs.S16ShaPiece

/-!
# Proposition 16.19 (`prop:sharpchain`): chains with polynomial loss
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology Set
open PositiveQMetric HigherDimLQGMetric
open HigherDimLFPP.DGZ (cbox)
open HigherDimLFPP.Perc (Zd LAdj)
open scoped NNReal ENNReal

namespace NonposCharge.Proofs

open Sha

variable {d : ℕ}

/-- `P₁ = 2 C₀ (P₀ + 1) + √d P₀`. -/
def sharpPoly (d : ℕ) (P₀ : Polynomial ℝ) (C₀ : ℝ) : Polynomial ℝ :=
  Polynomial.C (2 * C₀) * (P₀ + 1) + Polynomial.C (Real.sqrt d) * P₀

theorem eval_sharpPoly (d : ℕ) (P₀ : Polynomial ℝ) (C₀ y : ℝ) :
    (sharpPoly d P₀ C₀).eval y = 2 * C₀ * (P₀.eval y + 1) + Real.sqrt d * P₀.eval y := by
  simp [sharpPoly]

theorem coeff_sharpPoly_nonneg {P₀ : Polynomial ℝ} (h : ∀ i, 0 ≤ P₀.coeff i) {C₀ : ℝ} (hC₀ : 0 < C₀) (i : ℕ) :
    0 ≤ (sharpPoly d P₀ C₀).coeff i := by
  have h1 : 0 ≤ (1 : Polynomial ℝ).coeff i := by rw [Polynomial.coeff_one]; split_ifs <;> norm_num
  have h2 := h i
  simp only [sharpPoly, Polynomial.coeff_add, Polynomial.coeff_C_mul]
  positivity

/-- **Proposition 16.19** (`prop:sharpchain`). -/
theorem sharp_chains [NeZero d] (hd : 3 ≤ d) {P₀ : Polynomial ℝ} (hP₀ : IsRoutePoly d P₀) {C₀ : ℝ} (hC₀ : 0 < C₀) :
    ∃ P₁ : Polynomial ℝ, (∀ i, 0 ≤ P₁.coeff i) ∧ ∀ (K : NoiseKernel d) {ξ : ℝ}, 0 < ξ → charge K ξ ≤ 0 → ∀ (G : Geometry d) (K₀ : ℝ),
      ∃ m₁ : ℕ, ∀ (m₀ : ℕ), m₁ ≤ m₀ → ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {S : Setup K P} (X : MeshPoints S ξ)
        (Θ : Set ℝ≥0) (B : ℝ≥0 → ℝ), IsUpperProfile S ξ Θ K₀ B → ∀ t ∈ Θ, ∀ᵐ ω ∂P,
        let D : DepthParam d := ⟨G, C₀, P₀, m₀, B⟩
        ∀ x ∈ G.core, ∀ k : ℕ, X.depth D t ω ≤ k → (k : ℝ≥0) ≤ t → ∀ w : Zd d, (X.labels D t ω).IsNear k x w →
          ∃ (Q : ℕ → ℝ → Space d) (p : ℕ → Space d), p k = X.pt t k w ω ∧ p (⌊t⌋₊ + 1) = x ∧
            ∀ j : ℕ, k ≤ j → j ≤ ⌊t⌋₊ → IsPolygonal (Q j) (p j) (p (j + 1)) ∧
              MapsTo (Q j) (Icc 0 1) (cbox x (P₀.eval (j : ℝ) * (2 : ℝ) ^ (-(j : ℝ)))) ∧
              cbox x (P₀.eval (j : ℝ) * (2 : ℝ) ^ (-(j : ℝ))) ⊆ G.dom ∧
              (j < ⌊t⌋₊ → weightedLength ξ (fun z => S.H j t z ω) (Q j) ≤ ENNReal.ofReal (P₁.eval (j : ℝ) * (2 : ℝ) ^ (-(j : ℝ)) * B (t - j))) ∧
              (j = ⌊t⌋₊ → weightedLength ξ (fun z => S.H j t z ω) (Q j) ≤ ENNReal.ofReal (P₁.eval (j : ℝ) * (2 : ℝ) ^ (-(j : ℝ)) *
                (B (t - j) + Real.exp (ξ * supOn (fun z => S.H j t z ω) (cbox x (P₀.eval (j : ℝ) * (2 : ℝ) ^ (-(j : ℝ)))))))) := by
  refine ⟨sharpPoly d P₀ C₀, coeff_sharpPoly_nonneg hP₀.coeff_nonneg hC₀, fun K ξ hξ _ G K₀ => ?_⟩
  obtain ⟨m₁, hm₁⟩ := exists_poly_le P₀ one_pos G.rad_pos
  refine ⟨m₁, fun m₀ hm₀ Ω _ P S X Θ B hB t ht => Eventually.of_forall fun ω => ?_⟩
  intro D x hx k hk hkt w hw
  have hkT : k ≤ ⌊t⌋₊ := Nat.le_floor hkt
  have hcast : ∀ j : ℕ, j ≤ ⌊t⌋₊ → (j : ℝ≥0) ≤ t := fun j hj => (Nat.cast_le.2 hj).trans (Nat.floor_le zero_le)
  have hgood : ∀ j, k ≤ j → j ≤ ⌊t⌋₊ → D.m₀ ≤ j ∧ X.GoodLevel D t j ω := fun j hkj hj =>
    goodLevel_of_depth_le X D t ω (hk.trans (by exact_mod_cast hkj)) (hcast j hj)
  -- the cubes are in `Ω`
  have hdom : ∀ j, k ≤ j → j ≤ ⌊t⌋₊ → cbox x (P₀.eval (j : ℝ) * (2 : ℝ) ^ (-(j : ℝ))) ⊆ G.dom := fun j hkj hj => by
    refine cbox_sub_dom G hx ?_
    have h1 := hm₁ j (hm₀.trans (hgood j hkj hj).1)
    have h2 : (2 : ℝ) ^ (1 * (j : ℝ)) * (2 : ℝ) ^ (-(j : ℝ)) = 1 := by rw [← Real.rpow_add two_pos]; simp
    calc P₀.eval (j : ℝ) * (2 : ℝ) ^ (-(j : ℝ)) ≤ G.rad * (2 : ℝ) ^ (1 * (j : ℝ)) * (2 : ℝ) ^ (-(j : ℝ)) :=
          mul_le_mul_of_nonneg_right h1 (Sha.two_rpow_pos _).le
      _ = G.rad := by rw [mul_assoc, h2, mul_one]
  have hBpos : ∀ j : ℕ, j ≤ ⌊t⌋₊ → 0 < B (t - j) := fun j hj => by
    refine hB.pos _ ?_
    rcases hB.index with h | h
    · rw [h] at ht ⊢
      obtain ⟨n, rfl⟩ := ht
      exact ⟨n - j, by simp⟩
    · rw [h]; trivial
  -- the vertices `v_j(x)`
  have hv : ∀ j, ∃ v : Zd d, (j = k → v = w) ∧ (k ≤ j → j ≤ ⌊t⌋₊ → (X.labels D t ω).IsNear j x v) := fun j => by
    by_cases hjk : j = k
    · subst hjk; exact ⟨w, fun _ => rfl, fun _ _ => hw⟩
    · by_cases h : k ≤ j ∧ j ≤ ⌊t⌋₊
      · obtain ⟨v, hv⟩ := (hP₀.component (X.labels D t ω) j G.isBounded_dom h.2 (hgood j h.1 h.2).2.1).2 x
        exact ⟨v, fun h => absurd h hjk, fun _ _ => hv⟩
      · exact ⟨w, fun _ => rfl, fun h1 h2 => absurd ⟨h1, h2⟩ h⟩
  choose v hvk hv using hv
  let p : ℕ → Space d := fun j => if j = k then X.pt t k w ω else if j ≤ ⌊t⌋₊ then X.pt t j (child (v (j - 1))) ω else x
  -- the routes
  have hroute : ∀ j, k ≤ j → j ≤ ⌊t⌋₊ → Joined ξ (fun z => S.H j t z ω) (cbox x (P₀.eval (j : ℝ) * (2 : ℝ) ^ (-(j : ℝ)))) (p j) (X.pt t j (v j) ω)
      (ENNReal.ofReal (P₀.eval (j : ℝ) * (2 * C₀ * (2 : ℝ) ^ (-(j : ℝ)) * B (t - j)))) := fun j hkj hj => by
    rcases hkj.eq_or_lt with rfl | hlt
    · have hp : p k = X.pt t k w ω := ite_eq_left rfl
      rw [hp, hvk k rfl]
      exact (joined_self (edgeDom_sub (D := D) hP₀ hw (pt_mem_edgeDom X t k w ω))).mono subset_rfl zero_le
    · obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
      have hp : p (i + 1) = X.pt t (i + 1) (child (v i)) ω := by
        simp only [p, ite_eq_right hlt.ne', ite_eq_left hj, Nat.add_sub_cancel]
      rw [hp]
      obtain ⟨γ, hγ⟩ := hP₀.route_up (X.labels D t ω) i G.isBounded_dom hj (hgood i (by omega) (by omega)).2.1 (hgood (i + 1) hkj hj).2.1 x
        (v i) (v (i + 1)) (hv i (by omega) (by omega)) (hv (i + 1) hkj hj)
      have e1 : (i : ℝ) + 1 = ((i + 1 : ℕ) : ℝ) := by push_cast; ring
      have e2 : -(i : ℝ) - 1 = -((i + 1 : ℕ) : ℝ) := by push_cast; ring
      rw [e2, e1] at hγ
      exact joined_route X (D := D) (by exact_mod_cast hcast _ hj) hC₀ (hBpos _ hj) (hdom _ hkj hj) hγ
  have hmain : ∀ j, ∃ Q : ℝ → Space d, k ≤ j → j ≤ ⌊t⌋₊ → IsPolygonal Q (p j) (p (j + 1)) ∧
      MapsTo Q (Icc 0 1) (cbox x (P₀.eval (j : ℝ) * (2 : ℝ) ^ (-(j : ℝ)))) ∧
      cbox x (P₀.eval (j : ℝ) * (2 : ℝ) ^ (-(j : ℝ))) ⊆ G.dom ∧
      (j < ⌊t⌋₊ → weightedLength ξ (fun z => S.H j t z ω) Q ≤
        ENNReal.ofReal ((sharpPoly d P₀ C₀).eval (j : ℝ) * (2 : ℝ) ^ (-(j : ℝ)) * B (t - j))) ∧
      (j = ⌊t⌋₊ → weightedLength ξ (fun z => S.H j t z ω) Q ≤ ENNReal.ofReal ((sharpPoly d P₀ C₀).eval (j : ℝ) * (2 : ℝ) ^ (-(j : ℝ)) *
        (B (t - j) + Real.exp (ξ * supOn (fun z => S.H j t z ω) (cbox x (P₀.eval (j : ℝ) * (2 : ℝ) ^ (-(j : ℝ)))))))) := fun j => by
    by_cases h : k ≤ j ∧ j ≤ ⌊t⌋₊
    swap
    · exact ⟨fun _ => x, fun h1 h2 => absurd ⟨h1, h2⟩ h⟩
    obtain ⟨hkj, hj⟩ := h
    have hjt : (j : ℝ) ≤ t := by exact_mod_cast hcast j hj
    have hf := S.continuous_H hjt ω
    have hP : 0 ≤ P₀.eval (j : ℝ) := by
      have := hP₀.le_eval j j.cast_nonneg; have := one_le_rOne d; linarith
    have hr := Sha.two_rpow_pos (j : ℝ)
    have hBj := hBpos j hj
    have hnear := hv j hkj hj
    have hs : 0 ≤ Real.sqrt d := Real.sqrt_nonneg _
    rcases hj.lt_or_eq with hlt | heq
    · have hp : p (j + 1) = X.pt t (j + 1) (child (v j)) ω := by
        simp only [p, ite_eq_right (by omega : j + 1 ≠ k), ite_eq_left (by omega : j + 1 ≤ ⌊t⌋₊), Nat.add_sub_cancel]
      have h2 := joined_inter X (D := D) hjt hC₀ hBj (hdom j hkj hj) hlt hnear.1.1 (edgeDom_sub (D := D) hP₀ hnear)
      obtain ⟨Q, hQ1, hQ2, hQ3⟩ := (hroute j hkj hj).trans hf h2
      refine ⟨Q, fun _ _ => ⟨hp ▸ hQ1, hQ2, hdom j hkj hj, fun _ => hQ3.trans ?_, fun h => absurd h hlt.ne⟩⟩
      rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [eval_sharpPoly]
      have : 0 ≤ Real.sqrt d * P₀.eval (j : ℝ) * (2 : ℝ) ^ (-(j : ℝ)) * B (t - j) := by positivity
      change P₀.eval (j : ℝ) * (2 * C₀ * (2 : ℝ) ^ (-(j : ℝ)) * B (t - j)) + 2 * C₀ * (2 : ℝ) ^ (-(j : ℝ)) * B (t - j) ≤ _
      linarith
    · have hp : p (j + 1) = x := by
        simp only [p, ite_eq_right (by omega : j + 1 ≠ k), ite_eq_right (by omega : ¬ j + 1 ≤ ⌊t⌋₊)]
      have h2 := joined_last X (D := D) hξ hP₀ hjt hnear
      obtain ⟨Q, hQ1, hQ2, hQ3⟩ := (hroute j hkj hj).trans hf h2
      refine ⟨Q, fun _ _ => ⟨hp ▸ hQ1, hQ2, hdom j hkj hj, fun h => absurd heq h.ne, fun _ => hQ3.trans ?_⟩⟩
      change _ + ENNReal.ofReal (Real.exp (ξ * supOn (fun z => S.H j t z ω) (cbox x (P₀.eval (j : ℝ) * (2 : ℝ) ^ (-(j : ℝ))))) *
        (Real.sqrt d * (P₀.eval (j : ℝ) * (2 : ℝ) ^ (-(j : ℝ))))) ≤ _
      set E := Real.exp (ξ * supOn (fun z => S.H j t z ω) (cbox x (P₀.eval (j : ℝ) * (2 : ℝ) ^ (-(j : ℝ))))) with hE
      have hE0 : 0 < E := Real.exp_pos _
      rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [eval_sharpPoly]
      have h3 : 0 ≤ 2 * C₀ * (2 : ℝ) ^ (-(j : ℝ)) * B (t - j) + Real.sqrt d * P₀.eval (j : ℝ) * (2 : ℝ) ^ (-(j : ℝ)) * B (t - j) +
        2 * C₀ * (P₀.eval (j : ℝ) + 1) * (2 : ℝ) ^ (-(j : ℝ)) * E := by positivity
      linarith
  choose Q hQ using hmain
  refine ⟨Q, p, ite_eq_left rfl, ?_, hQ⟩
  simp only [p, ite_eq_right (by omega : ⌊t⌋₊ + 1 ≠ k), ite_eq_right (by omega : ¬ ⌊t⌋₊ + 1 ≤ ⌊t⌋₊)]

end NonposCharge.Proofs
