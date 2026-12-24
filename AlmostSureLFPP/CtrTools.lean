import AlmostSureLFPP.SkelJ1
import NonposCharge.Proofs.S11FinD

/-!
# Step J4, tools: arms of a curve at a junction, the partner of a crossing, chains whose first and last curve may be dropped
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

/-! ### Distances -/

theorem far_near {x x' y : Space d} {A B e : ℝ} (h : x ∉ cbox y A) (h' : x' ∈ cbox x e) (hAB : e + B ≤ A) : x' ∉ cbox y B :=
  fun h2 => h (cbox_le (cbox_trans (cbox_symm h') h2) hAB)

theorem far_symm {x y : Space d} {A : ℝ} (h : x ∉ cbox y A) : y ∉ cbox x A := fun h' => h (cbox_symm h')

/-- the solid cube of a shell is in every cube which contains the buffer -/
theorem solid_sub (hd : 1 ≤ d) {w x : Space d} {ρ s : ℝ} (hρ : 0 < ρ) (h : buf w ρ ⊆ cbox x s) : cbox w (2 * ρ) ⊆ cbox x s := by
  have key : ∀ e : ℝ, |e| = 2 * ρ → ∀ i, |w i + e - x i| ≤ s := by
    intro e he i
    have hv : ∀ j, (w + WithLp.toLp 2 (fun _ : Fin d => e) : Space d) j - w j = e := fun j => by simp
    have h1 : (w + WithLp.toLp 2 (fun _ : Fin d => e) : Space d) ∈ buf w ρ := by
      refine ⟨fun j => ?_, fun h' => ?_⟩
      · rw [hv, he]; linarith
      · have := h' ⟨0, hd⟩; rw [hv, he] at this; linarith
    have h2 := h h1 i
    simpa using h2
  intro y hy i
  have h1 := abs_le.1 (key (2 * ρ) (abs_of_pos (by positivity)) i)
  have h2 := abs_le.1 (key (-(2 * ρ)) (by rw [abs_neg, abs_of_pos (by positivity)]) i)
  have h3 := abs_le.1 (hy i)
  exact abs_le.2 ⟨by linarith, by linarith⟩

/-! ### Arms -/

theorem hasArm_of {G : ExtMetric (Space d)} (hG : EucCont G) {Q : ℝ → Space d} {a b : ℝ} (hQ : G.IsCurve Q a b) (hL : G.len Q a b ≠ ∞) {w : Space d} {ρ : ℝ} (hρ : 0 < ρ)
    (h₁ : ∃ t ∈ Icc a b, Q t ∈ cbox w ρ) (h₂ : ∃ t ∈ Icc a b, Q t ∉ obox w (2 * ρ)) : HasArm G w ρ Q a b := by
  obtain ⟨s, hs, t, ht, hst, hin, hends⟩ := _root_.NonposCharge.Proofs.exists_arm (hG Q a b hQ hL) w hρ (by linarith : ρ < 2 * ρ) h₁ h₂
  have hc : G.IsCurve Q s t := Bind.isCurve_sub hQ hs.1 hst.le ht.2
  have hl : G.len Q s t ≠ ∞ := ne_top_of_le_ne_top hL (Bind.len_mono G Q hs.1 ht.2)
  refine ⟨s, t, hs.1, hst.le, ht.2, ?_⟩
  rcases hends with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact Or.inl ⟨⟨hc, hl, hin⟩, h1, h2⟩
  · refine Or.inr ⟨⟨Bind.isCurve_reverse hc, by rwa [G.len_reverse Q hst.le], fun u hu => hin _ ⟨by linarith [hu.2], by linarith [hu.1]⟩⟩, ?_, ?_⟩
    · simpa using h2
    · simpa using h1

/-- the two directions of a crossing, together -/
theorem arm_facts {F : ExtMetric (Space d)} {z : Space d} {r : ℝ} {P : ℝ → Space d} {a b : ℝ} (h : IsArm F z r P a b ∨ IsArm F z r (fun u => P (a + b - u)) a b) :
    (∀ t ∈ Icc a b, P t ∈ shl z r) ∧ P b ∉ obox (P a) r ∧ P a ∉ obox (P b) r := by
  have key : ∀ x y : Space d, x ∈ lsph z r → y ∈ lsph z (2 * r) → y ∉ obox x r ∧ x ∉ obox y r := fun x y hx hy => by
    have : y ∉ obox x r := fun h' => hy.2 fun i => by
      have h1 := abs_lt.1 (h' i); have h2 := abs_le.1 (hx.1 i)
      exact abs_lt.2 ⟨by linarith, by linarith⟩
    exact ⟨this, fun h' => this (Bind.obox_symm h')⟩
  rcases h with h | h
  · exact ⟨h.mapsTo, key _ _ h.left h.right⟩
  · have h1 := h.left; have h2 := h.right
    simp only [add_sub_cancel_left, add_sub_cancel_right] at h1 h2
    refine ⟨fun t ht => ?_, (key _ _ h1 h2).symm⟩
    simpa using h.mapsTo (show a + b - t ∈ Icc a b from ⟨by linarith [ht.2], by linarith [ht.1]⟩)

/-! ### A junction -/

theorem linked_mono {G : ExtMetric (Space d)} {C : ℝ} {N : ℕ} {U V : Set (Space d)} (hUV : U ⊆ V) {P : ℝ → Space d} {a b : ℝ} {Q : ℝ → Space d} {a' b' : ℝ}
    (h : Linked G C N U P a b Q a' b') : Linked G C N V P a b Q a' b' := by
  obtain ⟨z, r, h1, h2⟩ := h
  exact ⟨z, r, fun i => ⟨(h1 i).1, (h1 i).2.1.trans hUV, (h1 i).2.2⟩, h2⟩

/-- Two curves which both come within `ηr` of `x` and both leave `Q_{r/40}(x)` are linked through the `N` shells at `x`. -/
theorem linked_at (hd : 1 ≤ d) {G : ExtMetric (Space d)} (hG : EucCont G) {C η r : ℝ} {N : ℕ} {x : Space d} (hη : 0 < η) (hr : 0 < r)
    (hJ : ∃ (w : Fin N → Space d) (ρ : Fin N → ℝ), (∀ i, 3 * η * r ≤ ρ i ∧ x ∈ cbox (w i) (ρ i / 10) ∧ buf (w i) (ρ i) ⊆ cbox x (r / 40) ∧ Contact G (w i) (ρ i) C) ∧
      Pairwise fun i k => Disjoint (buf (w i) (ρ i)) (buf (w k) (ρ k)))
    {P : ℝ → Space d} {a b : ℝ} {Q : ℝ → Space d} {a' b' : ℝ} (hP : G.IsCurve P a b ∧ G.len P a b ≠ ∞) (hQ : G.IsCurve Q a' b' ∧ G.len Q a' b' ≠ ∞)
    (hP₁ : ∃ t ∈ Icc a b, P t ∈ cbox x (η * r)) (hP₂ : ∃ t ∈ Icc a b, P t ∉ cbox x (r / 40)) (hQ₁ : ∃ t ∈ Icc a' b', Q t ∈ cbox x (η * r)) (hQ₂ : ∃ t ∈ Icc a' b', Q t ∉ cbox x (r / 40)) :
    Linked G C N (cbox x (r / 40)) P a b Q a' b' := by
  obtain ⟨w, ρ, h1, h2⟩ := hJ
  have hηr : 0 < η * r := by positivity
  have hρ : ∀ i, 0 < ρ i := fun i => by have := (h1 i).1; nlinarith
  have hin : ∀ i y, y ∈ cbox x (η * r) → y ∈ cbox (w i) (ρ i) := fun i y hy => cbox_le (cbox_trans hy (h1 i).2.1) (by have := (h1 i).1; have := hρ i; nlinarith)
  have hout : ∀ i y, y ∉ cbox x (r / 40) → y ∉ obox (w i) (2 * ρ i) := fun i y hy h' => hy (solid_sub hd (hρ i) (h1 i).2.2.1 fun j => (h' j).le)
  exact ⟨w, ρ, fun i => ⟨hρ i, (h1 i).2.2.1, (h1 i).2.2.2, hasArm_of hG hP.1 hP.2 (hρ i) (hP₁.imp fun t ht => ⟨ht.1, hin i _ ht.2⟩) (hP₂.imp fun t ht => ⟨ht.1, hout i _ ht.2⟩),
    hasArm_of hG hQ.1 hQ.2 (hρ i) (hQ₁.imp fun t ht => ⟨ht.1, hin i _ ht.2⟩) (hQ₂.imp fun t ht => ⟨ht.1, hout i _ ht.2⟩)⟩, h2⟩

/-! ### The partner of a crossing -/

theorem cross_partner {F G : ExtMetric (Space d)} {P : ℝ → Space d} {L m H τ A₁ K η ζ C : ℝ} {N : ℕ} {z : Space d} {r s a b : ℝ} (hm : 0 < m) (hζ : 0 < ζ) (hK : 0 < K) (hpar : LenPar F P L)
    (h1 : Root F P L m H τ A₁ z r s) (h2 : Root4 F G H K η ζ C N z r s) (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ L) (hs : b - a ≤ 2 * H * s)
    (h : IsArm F z r P a b ∨ IsArm F z r (fun u => P (a + b - u)) a b) :
    ∃ (X : ℝ → Space d) (u v : ℝ), G.IsCurve X u v ∧ X u ∈ cbox (P a) (η * r) ∧ X v ∈ cbox (P b) (η * r) ∧ tr X u v ⊆ buf z r ∧
      G.len X u v ≤ ENNReal.ofReal ((1 + ζ * (1 + 1 / m)) * K * (b - a)) := by
  obtain ⟨sG, hG0, hGK, hM⟩ := h2.match_
  have hs0 := h1.pos
  have hlenP := hpar a b ha hab hb
  -- the cost, for either direction
  have cost : ENNReal.ofReal (m * s) ≤ ENNReal.ofReal (b - a) → ENNReal.ofReal ((1 + ζ) * (sG / s)) * ENNReal.ofReal (b - a) + ENNReal.ofReal (ζ * sG) ≤ ENNReal.ofReal ((1 + ζ * (1 + 1 / m)) * K * (b - a)) := by
    intro h3
    have h0 : 0 ≤ b - a := sub_nonneg.2 hab
    have h3' : m * s ≤ b - a := (ENNReal.ofReal_le_ofReal_iff h0).1 h3
    rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have h4 : sG / s ≤ K := (div_le_iff₀ hs0).2 hGK
    have h5 : s ≤ (b - a) / m := (le_div_iff₀ hm).2 (by linarith)
    calc (1 + ζ) * (sG / s) * (b - a) + ζ * sG ≤ (1 + ζ) * K * (b - a) + ζ * (K * ((b - a) / m)) := by gcongr; exact hGK.trans (by gcongr)
      _ = _ := by ring
  rcases h with h | h
  · obtain ⟨X, u, v, hX, hu, hv, hl⟩ := hM P a b h (by rw [hlenP]; exact ENNReal.ofReal_le_ofReal hs)
    refine ⟨X, u, v, hX.curve, hu, hv, image_subset_iff.2 hX.mapsTo, hl.trans ?_⟩
    rw [hlenP]
    exact cost ((h1.lower P a b h).trans hlenP.le)
  · have hlr : F.len (fun u => P (a + b - u)) a b = ENNReal.ofReal (b - a) := (F.len_reverse P hab).trans hlenP
    obtain ⟨X, u, v, hX, hu, hv, hl⟩ := hM _ a b h (by rw [hlr]; exact ENNReal.ofReal_le_ofReal hs)
    simp only [add_sub_cancel_left, add_sub_cancel_right] at hu hv
    refine ⟨fun t => X (u + v - t), u, v, Bind.isCurve_reverse hX.curve, by simpa using hv, by simpa using hu, image_subset_iff.2 fun t ht => hX.mapsTo ⟨by linarith [ht.2], by linarith [ht.1]⟩, ?_⟩
    rw [G.len_reverse X hX.curve.1]
    refine hl.trans ?_
    rw [hlr]
    exact cost ((h1.lower _ a b h).trans hlr.le)

/-! ### Chains -/

/-- A chain of `M+3` curves of which the first and the last may be dropped, if they are not linked. -/
theorem chain_drop (hJ : StJ1c d) {G : ExtMetric (Space d)} {C ε : ℝ} {N M : ℕ} {U : Set (Space d)} {P : ℕ → ℝ → Space d} {a b : ℕ → ℝ} (hN : 0 < N) (hC : 0 ≤ C) (hε : 0 < ε)
    (hP : ∀ i ≤ M + 2, G.IsCurve (P i) (a i) (b i) ∧ G.len (P i) (a i) (b i) ≠ ∞)
    (hl : ∀ i, 1 ≤ i → i ≤ M → Linked G C N U (P i) (a i) (b i) (P (i + 1)) (a (i + 1)) (b (i + 1))) {A B : Space d → Prop}
    (hA : A (P 0 (a 0))) (hA' : Linked G C N U (P 0) (a 0) (b 0) (P 1) (a 1) (b 1) ∨ A (P 1 (a 1)))
    (hB : B (P (M + 2) (b (M + 2)))) (hB' : Linked G C N U (P (M + 1)) (a (M + 1)) (b (M + 1)) (P (M + 2)) (a (M + 2)) (b (M + 2)) ∨ B (P (M + 1) (b (M + 1)))) :
    ∃ (Q : ℝ → Space d) (s t : ℝ), G.IsCurve Q s t ∧ A (Q s) ∧ B (Q t) ∧ tr Q s t ⊆ U ∪ ⋃ i ∈ Finset.range (M + 3), tr (P i) (a i) (b i) ∧
      G.len Q s t ≤ ENNReal.ofReal (1 + 2 * C / N) * ∑ i ∈ Finset.range (M + 3), G.len (P i) (a i) (b i) + ENNReal.ofReal ε := by
  obtain ⟨i₀, hi₀, hAi, hli⟩ : ∃ i₀ ≤ 1, A (P i₀ (a i₀)) ∧ ∀ i, i₀ ≤ i → i ≤ M → Linked G C N U (P i) (a i) (b i) (P (i + 1)) (a (i + 1)) (b (i + 1)) := by
    rcases hA' with h | h
    · refine ⟨0, zero_le_one, hA, fun i _ h2 => ?_⟩
      rcases Nat.eq_zero_or_pos i with rfl | h3
      exacts [h, hl i h3 h2]
    · exact ⟨1, le_rfl, h, hl⟩
  obtain ⟨m, hm, hBm, hlm⟩ : ∃ m, i₀ + m ≤ M + 2 ∧ B (P (i₀ + m) (b (i₀ + m))) ∧ ∀ i < m, Linked G C N U (P (i₀ + i)) (a (i₀ + i)) (b (i₀ + i)) (P (i₀ + i + 1)) (a (i₀ + i + 1)) (b (i₀ + i + 1)) := by
    rcases hB' with h | h
    · refine ⟨M + 2 - i₀, by omega, by rwa [show i₀ + (M + 2 - i₀) = M + 2 by omega], fun i hi => ?_⟩
      rcases Nat.lt_or_ge M (i₀ + i) with h3 | h3
      · rwa [show i₀ + i = M + 1 by omega]
      · exact hli _ (by omega) h3
    · exact ⟨M + 1 - i₀, by omega, by rwa [show i₀ + (M + 1 - i₀) = M + 1 by omega], fun i hi => hli _ (by omega) (by omega)⟩
  obtain ⟨Q, s, t, h1, h2, h3, h4, h5⟩ := hJ G C ε N m U (fun i => P (i₀ + i)) (fun i => a (i₀ + i)) (fun i => b (i₀ + i)) hN hC hε (fun i hi => hP _ (by omega)) fun i hi => hlm i hi
  refine ⟨Q, s, t, h1, by rw [h2]; exact hAi, by rw [h3]; exact hBm, h4.trans (union_subset_union_right _ ?_), h5.trans ?_⟩
  · refine iUnion₂_subset fun i hi => ?_
    exact subset_biUnion_of_mem (u := fun i => tr (P i) (a i) (b i)) (show i₀ + i ∈ (Finset.range (M + 3) : Set ℕ) by simp at hi ⊢; omega)
  · gcongr
    calc ∑ i ∈ Finset.range (m + 1), G.len (P (i₀ + i)) (a (i₀ + i)) (b (i₀ + i)) = ∑ i ∈ Finset.Ico i₀ (i₀ + (m + 1)), G.len (P i) (a i) (b i) := by
          rw [Finset.sum_Ico_eq_sum_range]; simp
      _ ≤ _ := Finset.sum_le_sum_of_subset fun i hi => by simp at hi ⊢; omega

/-- sums over even and odd indices -/
theorem sum_parity (f : ℕ → ℝ≥0∞) (n : ℕ) : ∑ i ∈ Finset.range (2 * n + 3), f i = ∑ k ∈ Finset.range (n + 2), f (2 * k) + ∑ k ∈ Finset.range (n + 1), f (2 * k + 1) := by
  induction n with
  | zero => simp [Finset.sum_range_succ]; ring
  | succ n ih =>
    rw [show 2 * (n + 1) + 3 = 2 * n + 3 + 1 + 1 by ring, Finset.sum_range_succ, Finset.sum_range_succ, ih, Finset.sum_range_succ (fun k => f (2 * k)) (n + 2),
      Finset.sum_range_succ (fun k => f (2 * k + 1)) (n + 1)]
    rw [show 2 * n + 3 + 1 = 2 * (n + 2) by ring, show 2 * n + 3 = 2 * (n + 1) + 1 by ring]
    ring

end AlmostSureLFPP.Ctr
