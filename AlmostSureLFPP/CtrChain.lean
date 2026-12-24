import AlmostSureLFPP.CtrTools

/-!
# Step J4: the partners of an ordered list of crossings and of the intervals between them form one curve
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology PositiveQMetric NonposCharge NonposCharge.Proofs
open HigherDimLFPP.DGZ (cbox obox)
open HigherDimLQGMetric.DGZ (lsph)
open AlmostSureLFPP.Skel
open NonposCharge.Proofs.Bind (cbox_symm cbox_trans cbox_le self_mem_cbox)
open scoped ENNReal

namespace AlmostSureLFPP.Ctr
variable {d : ℕ}

/-- `f 0, g 0, f 1, g 1, …` -/
def mix {β : Type*} (f g : ℕ → β) (i : ℕ) : β := if i % 2 = 0 then f (i / 2) else g (i / 2)

@[simp] theorem mix_even {β : Type*} (f g : ℕ → β) (k : ℕ) : mix f g (2 * k) = f k := by simp [mix]

@[simp] theorem mix_odd {β : Type*} (f g : ℕ → β) (k : ℕ) : mix f g (2 * k + 1) = g k := by
  have h1 : (2 * k + 1) % 2 = 1 := by omega
  have h2 : (2 * k + 1) / 2 = k := by omega
  simp [mix, h1, h2]

/-- the starts of the intervals between the crossings -/
def lo (α : ℝ) (b : ℕ → ℝ) : ℕ → ℝ
  | 0 => α
  | k + 1 => b k

/-- the ends of the intervals between the crossings -/
def hi (n : ℕ) (β : ℝ) (a : ℕ → ℝ) (k : ℕ) : ℝ := if k ≤ n then a k else β

theorem sum_gap (n : ℕ) (α β : ℝ) (a b : ℕ → ℝ) :
    ∑ k ∈ Finset.range (n + 2), (hi n β a k - lo α b k) = β - α - ∑ k ∈ Finset.range (n + 1), (b k - a k) := by
  rw [Finset.sum_sub_distrib, Finset.sum_range_succ, Finset.sum_range_succ' (lo α b), Finset.sum_sub_distrib]
  have h1 : ∑ k ∈ Finset.range (n + 1), hi n β a k = ∑ k ∈ Finset.range (n + 1), a k :=
    Finset.sum_congr rfl fun k hk => ite_eq_left (Nat.lt_succ_iff.1 (Finset.mem_range.1 hk))
  have h2 : hi n β a (n + 1) = β := ite_eq_right (by omega)
  rw [h1, h2]
  simp only [lo]
  ring

/-- **The assembly**: `n+1` crossings `[a_k,b_k]` in the order of time, in shells with disjoint cubes `Q_{4r_k}(z_k)`; each has a `G`-partner of factor `κ`, and each interval of `P` one of factor `C_*`. -/
theorem assemble (hd : 1 ≤ d) (hJ : StJ1c d) {G : ExtMetric (Space d)} (hG : EucCont G) {P : ℝ → Space d} {L : ℝ} {n N : ℕ} {z : ℕ → Space d} {r a b : ℕ → ℝ} {α β r₀ r₁ η δ C Cs κ ε : ℝ}
    (hN : 0 < N) (hC : 0 < C) (hε : 0 < ε) (hκ : 0 < κ) (hCs : 0 < Cs) (hη : 0 < η) (hη' : η ≤ 1 / 200) (hr₀ : 0 < r₀) (hδ : δ ≤ η * r₀)
    (hα : 0 ≤ α) (hβ : β ≤ L) (hr : ∀ k ≤ n, r₀ ≤ r k ∧ r k ≤ r₁) (hab : ∀ k ≤ n, a k ≤ b k) (hαa : α ≤ a 0) (hbβ : b n ≤ β) (hord : ∀ k < n, b k ≤ a (k + 1))
    (hsh : ∀ k ≤ n, P (a k) ∈ shl (z k) (r k) ∧ P (b k) ∈ shl (z k) (r k) ∧ P (b k) ∉ obox (P (a k)) (r k) ∧ P (a k) ∉ obox (P (b k)) (r k))
    (hdis : ∀ j ≤ n, ∀ k ≤ n, j ≠ k → Disjoint (cbox (z j) (4 * r j)) (cbox (z k) (4 * r k)))
    (hjun : ∀ k ≤ n, ∀ x ∈ shl (z k) (r k), ∃ (w : Fin N → Space d) (ρ : Fin N → ℝ), (∀ i, 3 * η * r k ≤ ρ i ∧ x ∈ cbox (w i) (ρ i / 10) ∧ buf (w i) (ρ i) ⊆ cbox x (r k / 40) ∧ Contact G (w i) (ρ i) C) ∧
      Pairwise fun i k => Disjoint (buf (w i) (ρ i)) (buf (w k) (ρ k)))
    (hX : ∀ k, k ≤ n → ∃ (X : ℝ → Space d) (u v : ℝ), G.IsCurve X u v ∧ X u ∈ cbox (P (a k)) (η * r k) ∧ X v ∈ cbox (P (b k)) (η * r k) ∧ tr X u v ⊆ buf (z k) (r k) ∧
      G.len X u v ≤ ENNReal.ofReal (κ * (b k - a k)))
    (hY : ∀ s t : ℝ, 0 ≤ s → s ≤ t → t ≤ L → Partner G P s t δ (ENNReal.ofReal (Cs * (t - s)))) :
    ∃ (Q : ℝ → Space d) (s t : ℝ), G.IsCurve Q s t ∧ Q s ∈ cbox (P α) r₁ ∧ Q t ∈ cbox (P β) r₁ ∧ tr Q s t ⊆ nb (5 * r₁) (tr P 0 L) ∧
      G.len Q s t ≤ ENNReal.ofReal (1 + 2 * C / N) * ENNReal.ofReal (Cs * (β - α - ∑ k ∈ Finset.range (n + 1), (b k - a k)) + κ * ∑ k ∈ Finset.range (n + 1), (b k - a k)) + ENNReal.ofReal ε := by
  -- order of the times
  have hmono : ∀ k ≤ n, α ≤ a k ∧ b k ≤ β := by
    have h1 : ∀ k ≤ n, α ≤ a k := by
      intro k
      induction k with
      | zero => exact fun _ => hαa
      | succ k ih => exact fun hk => ((ih (by omega)).trans (hab k (by omega))).trans (hord k (by omega))
    have h2 : ∀ j ≤ n, b (n - j) ≤ β := by
      intro j
      induction j with
      | zero => exact fun _ => hbβ
      | succ j ih =>
        intro hj
        have h3 := hord (n - (j + 1)) (by omega)
        rw [show n - (j + 1) + 1 = n - j by omega] at h3
        exact (h3.trans (hab _ (by omega))).trans (ih (by omega))
    exact fun k hk => ⟨h1 k hk, by simpa [Nat.sub_sub_self hk] using h2 (n - k) (by omega)⟩
  have hhi : ∀ k ≤ n, hi n β a k = a k := fun k hk => ite_eq_left hk
  have hhi' : hi n β a (n + 1) = β := ite_eq_right (by omega)
  have hgap : ∀ k ≤ n + 1, 0 ≤ lo α b k ∧ lo α b k ≤ hi n β a k ∧ hi n β a k ≤ L := by
    intro k hk
    have h1 : hi n β a k ≤ L := by
      rcases Nat.lt_or_ge n k with h | h
      · rw [show k = n + 1 by omega, hhi']; exact hβ
      · rw [hhi k h]; exact ((hab k h).trans (hmono k h).2).trans hβ
    rcases k with _ | k
    · refine ⟨hα, ?_, h1⟩
      rw [hhi 0 (by omega)]; exact hαa
    · refine ⟨(hα.trans (hmono k (by omega)).1).trans (hab k (by omega)), ?_, h1⟩
      rcases Nat.lt_or_ge k n with h | h
      · rw [hhi _ h]; exact hord k h
      · rw [show k = n by omega, hhi']; exact hbβ
  have hY' : ∀ k, k ≤ n + 1 → Partner G P (lo α b k) (hi n β a k) δ (ENNReal.ofReal (Cs * (hi n β a k - lo α b k))) := fun k hk => hY _ _ (hgap k hk).1 (hgap k hk).2.1 (hgap k hk).2.2
  choose! X u v hX1 hX2 hX3 hX4 hX5 using hX
  choose! Y p q hY1 hY2 hY3 hY4 hY5 using hY'
  -- sizes
  have hrp : ∀ k ≤ n, 0 < r k := fun k hk => hr₀.trans_le (hr k hk).1
  have hδr : ∀ k ≤ n, δ ≤ η * r k := fun k hk => hδ.trans (mul_le_mul_of_nonneg_left (hr k hk).1 hη.le)
  have hηr : ∀ k ≤ n, η * r k ≤ r k / 200 := fun k hk => by have := hrp k hk; nlinarith
  have hr₁ : 0 < r₁ := (hrp 0 (by omega)).trans_le (hr 0 (by omega)).2
  have hsep : ∀ j ≤ n, ∀ k ≤ n, j ≠ k → ∀ x ∈ shl (z k) (r k), ∀ y ∈ shl (z j) (r j), y ∉ cbox x (2 * r k) := fun j hj k hk hjk x hx y hy h =>
    disjoint_left.1 (hdis j hj k hk hjk) (cbox_le hy.1 (by have := hrp j hj; linarith)) (cbox_le (cbox_trans h hx.1) (by linarith))
  have hbox : ∀ k ≤ n, ∀ x y : Space d, x ∉ obox y (r k) → x ∉ cbox y (r k / 2) := fun k hk x y h h' => h fun i => (h' i).trans_lt (by have := hrp k hk; linarith)
  -- the times are in `[0,L]`, the balls at the junctions are near `P`
  have haL : ∀ k ≤ n, a k ∈ Icc 0 L := fun k hk => ⟨hα.trans (hmono k hk).1, ((hab k hk).trans (hmono k hk).2).trans hβ⟩
  have hbL : ∀ k ≤ n, b k ∈ Icc 0 L := fun k hk => ⟨(hα.trans (hmono k hk).1).trans (hab k hk), (hmono k hk).2.trans hβ⟩
  have hU : ∀ k ≤ n, ∀ t ∈ Icc 0 L, cbox (P t) (r k / 40) ⊆ nb (5 * r₁) (tr P 0 L) := fun k hk t ht y hy => ⟨P t, mem_image_of_mem P ht, cbox_le hy (by have := (hr k hk).2; have := hrp k hk; linarith)⟩
  -- finiteness
  have hXf : ∀ k ≤ n, G.IsCurve (X k) (u k) (v k) ∧ G.len (X k) (u k) (v k) ≠ ∞ := fun k hk => ⟨hX1 k hk, ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hX5 k hk)⟩
  have hYf : ∀ k ≤ n + 1, G.IsCurve (Y k) (p k) (q k) ∧ G.len (Y k) (p k) (q k) ≠ ∞ := fun k hk => ⟨hY1 k hk, ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hY5 k hk)⟩
  -- the junction at the start of the crossing `k`
  have hstart : ∀ k ≤ n, Y k (p k) ∉ cbox (P (a k)) (r k / 40) → Linked G C N (nb (5 * r₁) (tr P 0 L)) (Y k) (p k) (q k) (X k) (u k) (v k) := fun k hk h => by
    have h1 := hY3 k (by omega)
    rw [hhi k hk] at h1
    refine linked_mono (hU k hk _ (haL k hk)) (linked_at hd hG hη (hrp k hk) (hjun k hk _ (hsh k hk).1) (hYf k (by omega)) (hXf k hk) ?_ ?_ ?_ ?_)
    · exact ⟨q k, right_mem_Icc.2 (hY1 k (by omega)).1, cbox_le h1 (hδr k hk)⟩
    · exact ⟨p k, left_mem_Icc.2 (hY1 k (by omega)).1, h⟩
    · exact ⟨u k, left_mem_Icc.2 (hX1 k hk).1, hX2 k hk⟩
    · exact ⟨v k, right_mem_Icc.2 (hX1 k hk).1, far_near (hbox k hk _ _ (hsh k hk).2.2.1) (hX3 k hk) (by have := hηr k hk; have := hrp k hk; linarith)⟩
  -- the junction at its end
  have hend : ∀ k ≤ n, Y (k + 1) (q (k + 1)) ∉ cbox (P (b k)) (r k / 40) → Linked G C N (nb (5 * r₁) (tr P 0 L)) (X k) (u k) (v k) (Y (k + 1)) (p (k + 1)) (q (k + 1)) := fun k hk h => by
    refine linked_mono (hU k hk _ (hbL k hk)) (linked_at hd hG hη (hrp k hk) (hjun k hk _ (hsh k hk).2.1) (hXf k hk) (hYf (k + 1) (by omega)) ?_ ?_ ?_ ?_)
    · exact ⟨v k, right_mem_Icc.2 (hX1 k hk).1, hX3 k hk⟩
    · exact ⟨u k, left_mem_Icc.2 (hX1 k hk).1, far_near (hbox k hk _ _ (hsh k hk).2.2.2) (hX2 k hk) (by have := hηr k hk; have := hrp k hk; linarith)⟩
    · exact ⟨p (k + 1), left_mem_Icc.2 (hY1 (k + 1) (by omega)).1, cbox_le (hY2 (k + 1) (by omega)) (hδr k hk)⟩
    · exact ⟨q (k + 1), right_mem_Icc.2 (hY1 (k + 1) (by omega)).1, h⟩
  have hgood : ∀ k ≤ n, ∀ x y w c : Space d, x ∈ cbox y (η * r k) → w ∈ cbox y (r k / 40) → w ∈ cbox c δ → x ∈ cbox c r₁ := fun k hk x y w c h1 h2 h3 =>
    cbox_le (cbox_trans (cbox_trans h1 (cbox_symm h2)) h3) (by have := hηr k hk; have := hδr k hk; have := hrp k hk; have := (hr k hk).2; linarith)
  have hδ₁ : δ ≤ r₁ := by have := hδr 0 (by omega); have := hηr 0 (by omega); have := hrp 0 (by omega); have := (hr 0 (by omega)).2; linarith
  -- the chain
  obtain ⟨Q, s, t, h1, h2, h3, h4, h5⟩ := chain_drop hJ (G := G) (C := C) (ε := ε) (N := N) (M := 2 * n) (U := nb (5 * r₁) (tr P 0 L)) (P := mix Y X) (a := mix p u) (b := mix q v) hN hC.le hε
    (by
      intro i hi
      rcases Nat.even_or_odd' i with ⟨k, rfl | rfl⟩
      · simpa using hYf k (by omega)
      · simpa using hXf k (by omega))
    (by
      intro i hi1 hi2
      rcases Nat.even_or_odd' i with ⟨k, rfl | rfl⟩
      · obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
        simp only [mix_even, mix_odd]
        exact hstart (j + 1) (by omega) (far_near (hsep j (by omega) (j + 1) (by omega) (by omega) _ (hsh (j + 1) (by omega)).1 _ (hsh j (by omega)).2.1) (hY2 (j + 1) (by omega))
          (by have := hδr (j + 1) (by omega); have := hηr (j + 1) (by omega); have := hrp (j + 1) (by omega); linarith))
      · rw [show 2 * k + 1 + 1 = 2 * (k + 1) by ring]
        simp only [mix_even, mix_odd]
        have h1 := hY3 (k + 1) (by omega)
        rw [hhi _ (by omega)] at h1
        exact hend k (by omega) (far_near (hsep (k + 1) (by omega) k (by omega) (by omega) _ (hsh k (by omega)).2.1 _ (hsh (k + 1) (by omega)).1) h1
          (by have := hδr k (by omega); have := hηr k (by omega); have := hrp k (by omega); linarith)))
    (A := fun x => x ∈ cbox (P α) r₁) (B := fun x => x ∈ cbox (P β) r₁)
    (by simpa [mix, lo] using cbox_le (hY2 0 (by omega)) hδ₁)
    (by
      by_cases h : Y 0 (p 0) ∈ cbox (P (a 0)) (r 0 / 40)
      · exact Or.inr (by simpa [mix, lo] using hgood 0 (by omega) _ _ _ _ (hX2 0 (by omega)) h (hY2 0 (by omega)))
      · exact Or.inl (by simpa [mix] using hstart 0 (by omega) h))
    (by
      have h1 := hY3 (n + 1) le_rfl
      rw [hhi'] at h1
      rw [show 2 * n + 2 = 2 * (n + 1) by ring]
      simpa using cbox_le h1 hδ₁)
    (by
      have h1 := hY3 (n + 1) le_rfl
      rw [hhi'] at h1
      rw [show 2 * n + 2 = 2 * (n + 1) by ring]
      simp only [mix_even, mix_odd]
      by_cases h : Y (n + 1) (q (n + 1)) ∈ cbox (P (b n)) (r n / 40)
      · exact Or.inr (hgood n le_rfl _ _ _ _ (hX3 n le_rfl) h h1)
      · exact Or.inl (hend n le_rfl h))
  refine ⟨Q, s, t, h1, h2, h3, h4.trans (union_subset Subset.rfl (iUnion₂_subset fun i hi => ?_)), h5.trans ?_⟩
  · rw [Finset.mem_range] at hi
    rcases Nat.even_or_odd' i with ⟨k, rfl | rfl⟩
    · simp only [mix_even]
      exact (hY4 k (by omega)).trans (nb_mono (by linarith) (image_mono (Icc_subset_Icc (hgap k (by omega)).1 (hgap k (by omega)).2.2)))
    · simp only [mix_odd]
      intro x hx
      refine ⟨P (a k), mem_image_of_mem P (haL k (by omega)), cbox_le (cbox_trans (fun i => ((hX4 k (by omega) hx).1 i).le) (cbox_symm (hsh k (by omega)).1.1)) ?_⟩
      have := (hr k (by omega)).2; have := hrp k (by omega); linarith
  · gcongr
    rw [sum_parity]
    simp only [mix_even, mix_odd]
    rw [← sum_gap n α β a b, ENNReal.ofReal_add (mul_nonneg hCs.le (Finset.sum_nonneg fun k hk => sub_nonneg.2 (hgap k (by simp at hk; omega)).2.1))
      (mul_nonneg hκ.le (Finset.sum_nonneg fun k hk => sub_nonneg.2 (hab k (by simp at hk; omega)))), Finset.mul_sum, Finset.mul_sum,
      ENNReal.ofReal_sum_of_nonneg fun k hk => mul_nonneg hCs.le (sub_nonneg.2 (hgap k (by simp at hk; omega)).2.1),
      ENNReal.ofReal_sum_of_nonneg fun k hk => mul_nonneg hκ.le (sub_nonneg.2 (hab k (by simp at hk; omega)))]
    exact add_le_add (Finset.sum_le_sum fun k hk => hY5 k (by simp at hk; omega)) (Finset.sum_le_sum fun k hk => hX5 k (by simp at hk; omega))

end AlmostSureLFPP.Ctr
