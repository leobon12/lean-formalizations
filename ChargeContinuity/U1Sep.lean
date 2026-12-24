import StrongConfluence.SucScales
import NonposCharge.Proofs.S15Sep
import NonposCharge.Proofs.S15ScaLev

/-!
# `StU1`, part 1: separability of the set of points with a finite-distance neighbour, one realization

`exists_countable_dense`: if every point is enclosed by arbitrarily small successful shells `z + rA(1,2)` with one constant `K` (the conclusion of `StrongConfluence.Suc.enclosed`), then `𝒞` has a countable `D`-dense set `Q`.
This is shorter than Lemma 15.12 of `NonposCharge` and has no condition on `d`. For all rational cubes `A ⊂ B'` choose a path from `A` to the complement of `B'` of length `≤ D(A, B'ᶜ) + 1/n`, and in its range a countable `D`-dense set. A nonsingular point `x` is left by a path of length `≤ δ`.
At a small successful shell about `x` this path crosses the shell, and so does the chosen path of a rational pair of cubes around the shell, whose length is `≤ 2δ`. So the two paths have points at distance `≤ (3K/2 + 1)δ`. One shell is enough; no finiteness of distances of balls is used.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology TopologicalSpace
open PositiveQMetric StrongConfluence StrongConfluence.Tkt
open NonposCharge (nonsing setDist mem_nonsing_iff intSetDist)
open NonposCharge.Proofs (supD supD_le_iff supD_lt_iff supD_nonneg exists_isCurve_len_lt exists_countable_dense_curve exists_short_exit)
open HigherDimLFPP.DGZ (cbox obox)
open scoped ENNReal NNReal

namespace ChargeContinuity.U1

variable {d : ℕ}

theorem supD_pos {x y : Space d} (h : y ≠ x) : 0 < supD x y := by
  refine lt_of_le_of_ne (supD_nonneg _ _) fun h0 => h ?_
  have h1 := norm_eq_zero.1 h0.symm
  exact PiLp.ext fun i => sub_eq_zero.1 (congrFun h1 i)

theorem supD_le_dist (x y : Space d) : supD x y ≤ dist y x := by
  rw [dist_eq_norm]
  exact (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun i => PiLp.norm_apply_le (y - x) i

/-- a path between two sets of length at most `D(A,B) + η`, with a countable `D`-dense set of its range -/
theorem exists_path_dense {D : ExtMetric (Space d)} (hD : D.IsLength) (A B : Set (Space d)) {η : ℝ≥0∞} (hη : 0 < η) :
    ∃ C : Set (Space d), C.Countable ∧ (setDist D A B < ∞ → ∃ (P : ℝ → Space d) (a b : ℝ), D.IsCurve P a b ∧ P a ∈ A ∧ P b ∈ B ∧ D.len P a b ≤ setDist D A B + η ∧
      ∀ t ∈ Icc a b, ∀ e : ℝ≥0∞, 0 < e → ∃ p ∈ C, D (P t, p) < e) := by
  by_cases h : setDist D A B < ∞
  · have h1 : (⨅ x ∈ A, ⨅ y ∈ B, D (x, y)) < setDist D A B + η := ENNReal.lt_add_right h.ne hη.ne'
    simp only [iInf_lt_iff] at h1
    obtain ⟨x, hx, y, hy, hxy⟩ := h1
    obtain ⟨P, a, b, hP, ha, hb, hl⟩ := exists_isCurve_len_lt hD hxy
    obtain ⟨C, hC, hd⟩ := exists_countable_dense_curve hP
    exact ⟨C, hC, fun _ => ⟨P, a, b, hP, ha ▸ hx, hb ▸ hy, hl.le, hd⟩⟩
  · exact ⟨∅, countable_empty, fun h' => absurd h' h⟩

/-- **Separability of `𝒞`** for the topology of `D`. -/
theorem exists_countable_dense {D : ExtMetric (Space d)} (hD : Reg D) {K : ℝ} (hK : 0 < K)
    (hE : ∀ (x : Space d) (ε : ℝ), 0 < ε → ∃ (z : Space d) (r : ℝ), 0 < r ∧ r < ε ∧ supD z x ≤ r / 100 ∧ ShSucc D z r 1 2 K) :
    ∃ Q : Set (Space d), Q.Countable ∧ ∀ x ∈ nonsing D, ∀ e : ℝ≥0∞, 0 < e → ∃ p ∈ Q, D (x, p) < e := by
  have key := fun k : ℕ × ℚ × ℚ × ℕ => exists_path_dense hD.isLength (cbox (denseSeq (Space d) k.1) (k.2.1 : ℝ)) (obox (denseSeq (Space d) k.1) (k.2.2.1 : ℝ))ᶜ
    (η := ENNReal.ofReal (1 / ((k.2.2.2 : ℝ) + 1))) (ENNReal.ofReal_pos.2 Nat.one_div_pos_of_nat)
  choose C hC hCP using key
  refine ⟨⋃ k, C k, countable_iUnion hC, fun x hx e he => ?_⟩
  obtain ⟨η, hη, hηe⟩ : ∃ η : ℝ, 0 < η ∧ ENNReal.ofReal η ≤ e := by
    have h1 : min e 1 ≠ ∞ := ne_top_of_le_ne_top ENNReal.one_ne_top (min_le_right _ _)
    exact ⟨(min e 1).toReal, ENNReal.toReal_pos (lt_min he one_pos).ne' h1, by rw [ENNReal.ofReal_toReal h1]; exact min_le_left _ _⟩
  obtain ⟨δ, hδ, hδη⟩ : ∃ δ : ℝ, 0 < δ ∧ δ + ((K / 2 * (δ + 2 * δ) + δ) + δ) < η := by
    refine ⟨η / (3 * K / 2 + 4), by positivity, ?_⟩
    have h1 : η / (3 * K / 2 + 4) * (3 * K / 2 + 4) = η := div_mul_cancel₀ _ (by positivity)
    have h2 : 0 < η / (3 * K / 2 + 4) := by positivity
    nlinarith
  obtain ⟨P, s, hP, hP0, hPl, t, ht, hPt⟩ := exists_short_exit hD.isLength hx hδ
  have hL := supD_pos hPt
  obtain ⟨z, r, hr, hrL, hzx, hS⟩ := hE x (supD x (P t) / 5) (by positivity)
  -- rational cubes about the shell
  obtain ⟨m, hm⟩ := (denseRange_denseSeq (Space d)).exists_dist_lt x (show 0 < r / 100 by positivity)
  set w := denseSeq (Space d) m
  have hwx : supD w x ≤ r / 100 := (supD_le_dist _ _).trans hm.le
  obtain ⟨p, hp1, hp2⟩ := exists_rat_btwn (show r / 50 < r / 2 by linarith)
  obtain ⟨p', hp3, hp4⟩ := exists_rat_btwn (show 3 * r < 4 * r by linarith)
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hδ
  have hPt' : D.IsCurve P 0 t := ⟨ht.1, hP.2.mono (Icc_subset_Icc le_rfl ht.2)⟩
  have hlt : D.len P 0 t ≤ ENNReal.ofReal δ := (eVariationOn.mono _ (Icc_subset_Icc le_rfl ht.2)).trans hPl
  have t1 := Mny.supD_triangle x w (P t)
  have t2 := Mny.supD_triangle x z (P t)
  rw [Mny.supD_comm x w] at t1
  rw [Mny.supD_comm x z] at t2
  have hset : setDist D (cbox w (p : ℝ)) (obox w (p' : ℝ))ᶜ ≤ ENNReal.ofReal δ := by
    refine (iInf₂_le_of_le x ((supD_le_iff (by linarith)).1 (by linarith)) (iInf₂_le (P t) fun h => ?_)).trans (by rw [← hP0]; exact (D.le_len P ht.1).trans hlt)
    have := (supD_lt_iff (by linarith)).2 h
    linarith
  obtain ⟨P', a', b', hP', ha', hb', hl', hdense⟩ := hCP (m, p, p', n) (hset.trans_lt ENNReal.ofReal_lt_top)
  have hlen' : D.len P' a' b' ≤ ENNReal.ofReal (2 * δ) := by
    rw [two_mul, ENNReal.ofReal_add hδ.le hδ.le]
    exact hl'.trans (add_le_add hset (ENNReal.ofReal_le_ofReal hn.le))
  -- both paths cross the shell
  obtain ⟨s₁, t₁, i1, i2, i3, X₁⟩ := exists_shCrossing (z := z) hD hPt' (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hlt) hr one_pos one_lt_two
    (by rw [hP0]; exact (supD_le_iff (by linarith)).1 (by linarith)) (fun h => by have := (supD_lt_iff (by linarith)).2 h; linarith)
  have t3 := Mny.supD_triangle z x (P' a')
  have t4 := Mny.supD_triangle x w (P' a')
  have t5 := Mny.supD_triangle w x (P' b')
  have t6 := Mny.supD_triangle x z (P' b')
  rw [Mny.supD_comm x w] at t4
  rw [Mny.supD_comm x z] at t6
  have ha2 := (supD_le_iff (z := w) (x := P' a') (r := (p : ℝ)) (by linarith)).2 ha'
  have hb2 : (p' : ℝ) ≤ supD w (P' b') := not_lt.1 fun h => hb' ((supD_lt_iff (by linarith)).1 h)
  obtain ⟨s₂, t₂, j1, j2, j3, X₂⟩ := exists_shCrossing (z := z) hD hP' (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hlen') hr one_pos one_lt_two
    ((supD_le_iff (by linarith)).1 (by linarith)) (fun h => by have := (supD_lt_iff (by linarith)).2 h; linarith)
  -- the join
  have hj : intSetDist D (Nrm.shl z r 1 2) (P '' Icc s₁ t₁ ∩ Nrm.shl z r 1 2) (P' '' Icc s₂ t₂ ∩ Nrm.shl z r 1 2) < ENNReal.ofReal (K / 2 * (δ + 2 * δ) + δ) := by
    refine lt_of_le_of_lt ((hS _ _ _ _ _ _ X₁ X₂).trans (mul_le_mul_right (add_le_add ((eVariationOn.mono _ (Icc_subset_Icc i1 i3)).trans hlt) ((eVariationOn.mono _ (Icc_subset_Icc j1 j3)).trans hlen')) _)) ?_
    rw [← ENNReal.ofReal_add hδ.le (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).2 (by linarith)
  simp only [intSetDist, iInf_lt_iff] at hj
  obtain ⟨_, ⟨⟨u, hu, rfl⟩, -⟩, _, ⟨⟨v, hv, rfl⟩, -⟩, huv⟩ := hj
  obtain ⟨q, hq, hvq⟩ := hdense v ⟨j1.trans hv.1, hv.2.trans j3⟩ (ENNReal.ofReal δ) (ENNReal.ofReal_pos.2 hδ)
  refine ⟨q, mem_iUnion.2 ⟨_, hq⟩, lt_of_lt_of_le ?_ hηe⟩
  have h1 : D (x, P u) ≤ ENNReal.ofReal δ := by
    rw [← hP0]
    exact (D.le_len P (i1.trans hu.1)).trans ((eVariationOn.mono _ (Icc_subset_Icc le_rfl (hu.2.trans i3))).trans hlt)
  calc D (x, q) ≤ D (x, P u) + (D (P u, P' v) + D (P' v, q)) := (D.triangle x (P u) q).trans (add_le_add_right (D.triangle _ (P' v) _) _)
    _ ≤ ENNReal.ofReal δ + (ENNReal.ofReal (K / 2 * (δ + 2 * δ) + δ) + ENNReal.ofReal δ) := add_le_add h1 (add_le_add (le_intDist.trans huv.le) hvq.le)
    _ = ENNReal.ofReal (δ + ((K / 2 * (δ + 2 * δ) + δ) + δ)) := by rw [← ENNReal.ofReal_add (by positivity) hδ.le, ← ENNReal.ofReal_add hδ.le (by positivity)]
    _ < ENNReal.ofReal η := (ENNReal.ofReal_lt_ofReal_iff hη).2 hδη

end ChargeContinuity.U1
