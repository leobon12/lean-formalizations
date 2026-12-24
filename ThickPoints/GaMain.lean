import ThickPoints.GaDefs
import ThickPoints.GaRect

/-!
# Two colours on a square grid: the proof (step G1)

From `GaRect.lean` (the same for `ℤ × ℤ`, by the planar duality of the library `LQGMetric`).
-/

set_option autoImplicit false

namespace ThickPoints.Ga

/-- The site of `{0,…,m}²` with given integer coordinates (cut off at `0` and `m`). -/
def toSite (m : ℕ) (v : ℤ × ℤ) : Fin (m + 1) × Fin (m + 1) :=
  (⟨min v.1.toNat m, by omega⟩, ⟨min v.2.toNat m, by omega⟩)

theorem toSite_fst {m : ℕ} {v : ℤ × ℤ} (h : GridSite m m v) : ((toSite m v).1.1 : ℤ) = v.1 := by
  obtain ⟨⟨h1, h2⟩, -, -⟩ := h; simp only [toSite]; omega

theorem toSite_snd {m : ℕ} {v : ℤ × ℤ} (h : GridSite m m v) : ((toSite m v).2.1 : ℤ) = v.2 := by
  obtain ⟨-, h1, h2⟩ := h; simp only [toSite]; omega

/-- **G1, stronger**: of the two crossings the white one has only steps to nearest neighbours. -/
theorem two_colours_square (m : ℕ) (W B : Fin (m + 1) × Fin (m + 1) → Prop) (h : ∀ v, W v ∨ B v) :
    (∃ (r : ℕ) (γ : ℕ → Fin (m + 1) × Fin (m + 1)), (γ 0).1 = 0 ∧ (γ r).1 = Fin.last m ∧
      (∀ i < r, |((γ i).1.1 : ℤ) - (γ (i + 1)).1.1| + |((γ i).2.1 : ℤ) - (γ (i + 1)).2.1| = 1) ∧ ∀ i ≤ r, W (γ i)) ∨
    ∃ (r : ℕ) (γ : ℕ → Fin (m + 1) × Fin (m + 1)), (γ 0).2 = 0 ∧ (γ r).2 = Fin.last m ∧
      (∀ i < r, StarNear (γ i) (γ (i + 1))) ∧ ∀ i ≤ r, B (γ i) := by
  rcases crossLR_edge_or_crossBT_star m m fun v => W (toSite m v) with ⟨r, p, hp, h0, h1⟩ | ⟨r, p, hp, h0, h1⟩
  · refine Or.inl ⟨r, fun k => toSite m (p k), Fin.ext ?_, Fin.ext ?_, fun i hi => ?_, hp.colour⟩
    · have := toSite_fst (hp.grid 0 (Nat.zero_le r)); simp only [Fin.val_zero]; omega
    · have := toSite_fst (hp.grid r le_rfl); simp only [Fin.val_last]; omega
    · simp only [toSite_fst (hp.grid i hi.le), toSite_fst (hp.grid (i + 1) hi), toSite_snd (hp.grid i hi.le),
        toSite_snd (hp.grid (i + 1) hi)]
      exact hp.adj i hi
  · refine Or.inr ⟨r, fun k => toSite m (p k), Fin.ext ?_, Fin.ext ?_, fun i hi => ?_,
      fun i hi => (h _).resolve_left (hp.colour i hi)⟩
    · have := toSite_snd (hp.grid 0 (Nat.zero_le r)); simp only [Fin.val_zero]; omega
    · have := toSite_snd (hp.grid r le_rfl); simp only [Fin.val_last]; omega
    · simp only [StarNear, toSite_fst (hp.grid i hi.le), toSite_fst (hp.grid (i + 1) hi), toSite_snd (hp.grid i hi.le),
        toSite_snd (hp.grid (i + 1) hi)]
      exact hp.adj i hi

/-- **G1.** -/
theorem main_G1 : StG1 := by
  intro m W B h
  refine (two_colours_square m W B h).imp_left ?_
  rintro ⟨r, γ, h0, h1, h2, h3⟩
  refine ⟨r, γ, h0, h1, fun i hi => ?_, h3⟩
  have := h2 i hi
  exact ⟨by linarith [abs_nonneg (((γ i).2.1 : ℤ) - (γ (i + 1)).2.1)], by linarith [abs_nonneg (((γ i).1.1 : ℤ) - (γ (i + 1)).1.1)]⟩

end ThickPoints.Ga
