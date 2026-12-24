import AlmostSureLFPP.CuaSurg
import AlmostSureLFPP.CuaNode

/-!
# Step CUa, part 4: one stage

`stage`: all points of `X ∖ X'` on the curve which are not near its ends are removed by surgeries at disjoint shells whose weight is at most `1/N` of the total weight.
The weight is a superadditive set function `μ` with `lam F P B ≤ μ B` for every `B` which does not meet `Y` and the neighbourhood of the ends. `Y = ∅`: direction from `F` to `G`; `Y = X`: direction from `G` to `F`.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology PositiveQMetric NonposCharge NonposCharge.Proofs
open HigherDimLFPP.DGZ (cbox obox)
open scoped ENNReal NNReal

namespace AlmostSureLFPP.Cua
open Skel Ort
variable {d : ℕ} {F : ExtMetric (Space d)} {P : ℝ → Space d} {a b : ℝ}

/-- the two cubes about the ends -/
def Near (x y : Space d) (σ : ℝ) : Set (Space d) := cbox x σ ∪ cbox y σ

theorem near_mono {x y : Space d} {σ σ' : ℝ} (h : σ ≤ σ') : Near x y σ ⊆ Near x y σ' := union_subset_union (fun _ hx i => (hx i).trans h) fun _ hx i => (hx i).trans h

/-- the state between two stages, relative to the first curve `P`: error `σ`, no points of `Z` except near the ends, control of the length outside `Y`, total weight `≤ c` -/
def St (F : ExtMetric (Space d)) (P : ℝ → Space d) (a b σ : ℝ) (Z Y : Set (Space d)) (c : ℝ≥0∞) : Prop :=
  ∃ (P' : ℝ → Space d) (μ : Set (Space d) → ℝ≥0∞), F.IsCurve P' a b ∧ F.len P' a b ≠ ∞ ∧ P' a = P a ∧ P' b = P b ∧ SupAdd μ ∧ μ univ ≤ c ∧ tr P' a b ⊆ nb σ (tr P a b) ∧
    (∀ p ∈ tr P' a b, p ∈ Z → p ∈ Near (P a) (P b) σ) ∧ ∀ B, Disjoint B (Y ∪ Near (P a) (P b) σ) → lam F P' a b B ≤ μ B

/-- the trace of a curve is in a cube -/
theorem exists_cube (hF : EucCont F) (hP : F.IsCurve P a b) (hL : F.len P a b ≠ ∞) : ∃ M, tr P a b ⊆ cbox 0 M := by
  obtain ⟨M, hM⟩ := (isCompact_Icc.image_of_continuousOn (hF P a b hP hL)).isBounded.subset_closedBall 0
  exact ⟨M, fun x hx i => by simpa using (PiLp.norm_apply_le x i).trans (mem_closedBall_zero_iff.1 (hM hx))⟩

theorem stage (hF : EucCont F) {σ ρ Λ : ℝ} {Z Y X X' : Set (Space d)} {c : ℝ≥0∞} (h : St F P a b σ Z Y c) (hYX : Y ⊆ X) (hρ : 0 ≤ ρ) (hΛ : 0 ≤ Λ) {R : Finset ℝ} (hR : ∀ r ∈ R, 0 < r ∧ r ≤ ρ)
    (hR' : ∀ r ∈ R, ∀ r' ∈ R, r < r' → 100 * r ≤ r') {N : ℕ} (hN : 0 < N)
    (H : ∀ x ∈ nb σ (tr P a b), x ∈ X → x ∉ X' → ∃ S ⊆ R, N ≤ S.card ∧ ∀ r ∈ S, ∃ z ∈ cbox x (r / 20), Contact F z r Λ ∧ ∀ y ∈ X, y ∈ cbox z (7 * r) → y ∈ obox z (r / 4)) :
    St F P a b (σ + 3 * ρ) (X ∩ (X'ᶜ ∪ Z)) (Y ∩ X') (ENNReal.ofReal (1 + 2 * (Λ + 1) / N) * c) := by
  obtain ⟨P₁, μ, hP, hL, ha, hb, hμ, hc, htr, hZ, hdom⟩ := h
  have hσσ : Near (P a) (P b) σ ⊆ Near (P a) (P b) (σ + 3 * ρ) := near_mono (by linarith)
  have hab := hP.1
  set A : Set (Space d) := {p | p ∈ tr P₁ a b ∧ p ∈ X ∧ p ∉ X' ∧ p ∉ Near (P a) (P b) (σ + 3 * ρ)} with hA
  obtain ⟨M, hM⟩ := exists_cube hF hP hL
  obtain ⟨S, hS1, hS2, hS3, hS4⟩ := exists_nodes (A := A) (X := X) (fun p hp => hp.2.1) (fun p hp => hM hp.1) (fun r hr => (hR r hr).1) hR' hN (Good := fun z r => Contact F z r Λ)
    (fun p hp => H p (htr hp.1) hp.2.1 hp.2.2.1) (W := μ univ) (fun i => μ (shl i.1 i.2)) fun T _ hd => (hμ.sum T (fun i => shl i.1 i.2) hd).trans (hμ.mono (subset_univ _))
  have hpos : ∀ i ∈ S, 0 < i.2 ∧ i.2 ≤ ρ := fun i hi => hR _ (hS1 i hi).1
  -- the cubes of the nodes are far from the ends
  have far : ∀ i ∈ S, ∀ q, sup i.1 q ≤ 9 / 4 * i.2 → q ∉ Near (P a) (P b) σ ∧ ∃ p ∈ tr P₁ a b, sup p q ≤ 3 * ρ := fun i hi q hq => by
    obtain ⟨p, hp, hz⟩ := (hS1 i hi).2.2.1
    obtain ⟨h1, h2⟩ := hpos i hi
    have h3 : sup p i.1 ≤ i.2 / 20 := (mem_cbox_iff (by positivity)).1 hz
    have h4 : sup p q ≤ 3 * ρ := by linarith [sup_triangle q i.1 p]
    refine ⟨fun hn => hp.2.2.2 ?_, p, hp.1, h4⟩
    have h5 : p ∈ cbox q (3 * ρ) := (mem_cbox_iff (by positivity)).2 (by rw [Ort.sup_comm]; exact h4)
    rcases hn with hn | hn
    · exact Or.inl (Fst.cbox_tri h5 hn (by linarith))
    · exact Or.inr (Fst.cbox_tri h5 hn (by linarith))
  -- the shells and buffers are free of `X`
  have free : ∀ i ∈ S, ∀ q ∈ X, sup i.1 q ≤ 9 / 4 * i.2 → sup i.1 q < i.2 / 4 := fun i hi q hq h1 => by
    have h2 := (hpos i hi).1
    exact (Ort.mem_obox_iff (by positivity)).1 ((hS1 i hi).2.2.2 q hq ((mem_cbox_iff (by positivity)).2 (by linarith)))
  have hσ : 0 ≤ σ ∨ d = 0 := by
    by_contra! hn
    obtain ⟨y, -, hy⟩ := htr (mem_image_of_mem P₁ (left_mem_Icc.2 hab))
    exact absurd ((abs_nonneg _).trans (hy ⟨0, Nat.pos_of_ne_zero hn.2⟩)) (not_le.2 hn.1)
  have hend : P a ∈ Near (P a) (P b) σ ∧ P b ∈ Near (P a) (P b) σ := by
    rcases hσ with h0 | h0
    · exact ⟨Or.inl fun i => by simpa using h0, Or.inr fun i => by simpa using h0⟩
    · subst h0; exact ⟨Or.inl fun i => i.elim0, Or.inr fun i => i.elim0⟩
  have hends : ∀ i ∈ S, ∀ q ∈ Near (P a) (P b) σ, 2 * i.2 ≤ sup i.1 q := fun i hi q hq => by
    by_contra! hn
    exact (far i hi q (by linarith [(hpos i hi).1])).1 hq
  obtain ⟨P₂, ν, m1, m2, m3, m4, m5, m6, m7, m8, m9, m10⟩ := surgeries hF hP hL hΛ S (fun i => i.1) (fun i => i.2) (fun i hi => (hpos i hi).1) (fun i hi => (hS1 i hi).2.1)
    (fun i hi => ha ▸ hends i hi _ hend.1) (fun i hi => hb ▸ hends i hi _ hend.2) hS2
  have hbuf : ∀ i ∈ S, ∀ q ∈ buf i.1 i.2, 3 / 4 * i.2 < sup i.1 q ∧ sup i.1 q ≤ 9 / 4 * i.2 := fun i hi q hq => ((mem_buf_iff (hpos i hi).1).1 hq).imp id le_of_lt
  -- what is left of `X`
  have left : ∀ p ∈ tr P₂ a b, p ∈ X → p ∉ Near (P a) (P b) (σ + 3 * ρ) → p ∈ X' ∧ p ∈ tr P₁ a b := by
    rintro _ ⟨u, hu, rfl⟩ hX hn
    rcases m5 u hu with h | ⟨i, hi, h⟩
    · have h1 : P₂ u ∈ tr P₁ a b := h ▸ mem_image_of_mem P₁ hu
      refine ⟨by_contra fun hX' => ?_, h1⟩
      obtain ⟨i, hi, h2⟩ := hS3 _ ⟨h1, hX, hX', hn⟩
      exact m6 i hi u hu h2
    · obtain ⟨h1, h2⟩ := hbuf i hi _ h
      linarith [free i hi _ hX h2, (hpos i hi).1]
  refine ⟨P₂, fun B => μ B + ν B, m1, m2, m3.trans ha, m4.trans hb, hμ.add m7, ?_, ?_, ?_, fun B hB => ?_⟩
  · have h1 : ∑ i ∈ S, lam F P₁ a b (shl i.1 i.2) ≤ ∑ i ∈ S, μ (shl i.1 i.2) := Finset.sum_le_sum fun i hi => hdom _ (disjoint_left.2 fun q hq hq' => by
      obtain ⟨h1, h2⟩ := (mem_shl_iff (hpos i hi).1).1 hq
      have h3 : sup i.1 q ≤ 9 / 4 * i.2 := by linarith [(hpos i hi).1]
      rcases hq' with h | h
      · linarith [free i hi q (hYX h) h3, (hpos i hi).1]
      · exact (far i hi q h3).1 h)
    have hN' : (0 : ℝ) < N := by exact_mod_cast hN
    have h2 : ∑ i ∈ S, μ (shl i.1 i.2) ≤ ENNReal.ofReal (N : ℝ)⁻¹ * μ univ := by
      rw [ENNReal.ofReal_inv_of_pos hN', ENNReal.ofReal_natCast, mul_comm, ← div_eq_mul_inv, ENNReal.le_div_iff_mul_le (Or.inl (by exact_mod_cast hN.ne')) (Or.inl (ENNReal.natCast_ne_top N)), mul_comm]
      exact hS4
    calc μ univ + ν univ ≤ μ univ + ENNReal.ofReal (Λ + 1) * (ENNReal.ofReal (N : ℝ)⁻¹ * μ univ) := add_le_add_right (m8.trans (mul_le_mul_right (h1.trans h2) _)) _
      _ = ENNReal.ofReal (1 + (Λ + 1) * (N : ℝ)⁻¹) * μ univ := by
          rw [ENNReal.ofReal_add zero_le_one (by positivity), ENNReal.ofReal_one, ENNReal.ofReal_mul (by positivity)]; ring
      _ ≤ _ := by
          refine mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) hc
          rw [div_eq_mul_inv]; nlinarith [mul_nonneg (by linarith : 0 ≤ Λ + 1) (inv_pos.2 hN').le]
  · rintro _ ⟨u, hu, rfl⟩
    have h0 : ∀ q, (∃ p ∈ tr P₁ a b, sup p q ≤ 3 * ρ) → q ∈ nb (σ + 3 * ρ) (tr P a b) := fun q ⟨p, hp, hq⟩ => by
      rw [add_comm]; exact nb_nb _ _ _ ⟨p, htr hp, (mem_cbox_iff (by positivity)).2 hq⟩
    rcases m5 u hu with h | ⟨i, hi, h⟩
    · exact h0 _ ⟨P₂ u, h ▸ mem_image_of_mem P₁ hu, (mem_cbox_iff (by positivity)).1 fun i => by simpa using hρ⟩
    · exact h0 _ (far i hi _ (hbuf i hi _ h).2).2
  · rintro p hp ⟨hX, hZ'⟩
    by_contra hn
    obtain ⟨h1, h2⟩ := left p hp hX hn
    exact hn (hσσ (hZ p h2 (hZ'.resolve_left fun h => h h1)))
  · have h1 : Disjoint (B ∩ tr P₂ a b) (Y ∪ Near (P a) (P b) σ) := disjoint_left.2 fun q hq hq' => by
      have h2 := disjoint_left.1 hB hq.1
      rcases hq' with h | h
      · exact h2 (Or.inl ⟨h, (left q hq.2 (hYX h) fun h' => h2 (Or.inr h')).1⟩)
      · exact h2 (Or.inr (hσσ h))
    calc lam F P₂ a b B ≤ lam F P₂ a b (B ∩ tr P₂ a b) := lam_inter
      _ ≤ lam F P₁ a b (B ∩ tr P₂ a b) + ν (B ∩ tr P₂ a b) := m10 _
      _ ≤ μ B + ν B := add_le_add ((hdom _ h1).trans (hμ.mono inter_subset_left)) (m7.mono inter_subset_left)

end AlmostSureLFPP.Cua
