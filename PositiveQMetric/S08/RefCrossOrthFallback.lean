import PositiveQMetric.S08.OrthantFallback
import PositiveQMetric.S08.RefCrossOrthValid

/-!
# The orthant core with a prescribed coordinate crossing: the clipped fallback lattice (PR-SV-08, round 4)

The clipped fallback lattice `orthFbLattice` reaches the outer index `⌈(r₁ + η/2)/h⌉` in every
unclipped direction. `s08_orthant_fallback_grid_window` is round 1's `s08_orthant_fallback_grid` on the
widened band `s08TestBand r₀ (r₁ + η/2) ∩ orthant` (same proof); `orthFbLattice_window` gives, at every
fallback depth `J ≥ J₀`, the crossing `Ioo (−r₁) r₁ ⊆ (· j) '' trace` of every unclipped direction `j`.
`window_of_points` is the one-dimensional step shared with the good branch.
-/

noncomputable section
open Set MeasureTheory HigherDimLFPP HigherDimLFPP.Perc HigherDimLQGMetric.DGZ
open HigherDimLFPP.DGZ (latPt cbox obox)
open scoped ENNReal NNReal

namespace PositiveQMetric

variable {d : ℕ}

/-- A connected set with points of `j`-th coordinate `≤ −r₁` and `≥ r₁` crosses `(−r₁, r₁)`. -/
theorem window_of_points {G : Set (Space d)} (hG : IsConnected G) {r₁ : ℝ} (j : Fin d)
    {y₁ y₂ : Space d} (hy₁ : y₁ ∈ G) (hy₂ : y₂ ∈ G) (h₁ : y₁ j ≤ -r₁) (h₂ : r₁ ≤ y₂ j) :
    Ioo (-r₁) r₁ ⊆ (fun x : Space d => x j) '' G := by
  let f : Space d → ℝ := fun y => y j
  have hf : Continuous f := by fun_prop
  have himg : IsPreconnected (f '' G) := (hG.image f hf.continuousOn).isPreconnected
  have hsub := himg.Icc_subset (mem_image_of_mem f hy₁) (mem_image_of_mem f hy₂)
  intro t ht
  exact hsub ⟨by change y₁ j ≤ t; linarith [ht.1], by change t ≤ y₂ j; linarith [ht.2]⟩

/-- The points `±a e_j` of an unclipped direction lie in the closed orthant. -/
theorem single_mem_s08Orthant {clipped : Finset (Fin d)} {sg : Fin d → ℤ} {j : Fin d}
    (hj : j ∉ clipped) (a : ℝ) : EuclideanSpace.single j a ∈ s08Orthant clipped sg := by
  intro i hi
  have hij : i ≠ j := fun h => hj (h ▸ hi)
  simp [hij]

theorem single_mem_s08TestBand {r₀ R : ℝ} (hr : r₀ ≤ R) (j : Fin d) {a : ℝ} (ha : |a| = R) :
    EuclideanSpace.single j a ∈ s08TestBand (d := d) r₀ R := by
  have hR : 0 ≤ R := ha ▸ abs_nonneg a
  refine ⟨fun i => ?_, ⟨j, ?_⟩⟩
  · by_cases hij : i = j
    · subst hij; simp [ha]
    · simp [hij]; exact hR
  · simp [ha]; exact hr

/-- **The clipped fallback grid, density on the widened band `s08TestBand r₀ (r₁ + η/2) ∩ orthant`.** -/
theorem s08_orthant_fallback_grid_window (hd : 3 ≤ d) {clipped : Finset (Fin d)} {sg : Fin d → ℤ}
    (hsg : IsSignVec clipped sg) {r₀ r₁ η h : ℝ} (hr₀ : 0 < r₀) (hr : r₀ < r₁)
    (hη : 0 < η) (hηr : η ≤ r₀) (hh : 0 < h) (hhη : h ≤ η / 4) (hhr : h ≤ r₀ / 4)
    (w : Space d → ℝ≥0∞) (Mw : ℝ≥0∞) (hw : ∀ x ∈ cbox (0 : Space d) (r₁ + η), w x ≤ Mw) :
    let U : ℤ := fbOuterIdx r₁ η h
    let G := fbLattice (0 : Space d) hh (orthLower clipped sg U) (orthUpper clipped sg U)
      (fbInnerIdx r₀ η h)
    IsConnected G.trace ∧ G.trace ⊆ s08Band (r₀ - η) (r₁ + η) ∩ s08Orthant clipped sg ∧
      G.mass w ≤ ((2 * d * (2 * fbOuterIdx r₁ η h + 1) ^ d : ℕ) : ℝ≥0∞) * ENNReal.ofReal h * Mw ∧
      ∀ p ∈ s08TestBand (d := d) r₀ (r₁ + η / 2) ∩ s08Orthant clipped sg, ∃ v ∈ G.trace,
        segment ℝ p v ⊆ cbox p ((1 + 1 / 2) * h) := by
  intro U G
  set Ui : ℕ := fbOuterIdx r₁ η h with hUi
  set In : ℕ := fbInnerIdx r₀ η h with hIn
  have hUge : (r₁ + η / 2) / h ≤ (Ui : ℝ) := Nat.le_ceil _
  have hUlt : (Ui : ℝ) < (r₁ + η / 2) / h + 1 :=
    Nat.ceil_lt_add_one (div_nonneg (by linarith) hh.le)
  have hUc : ((U : ℤ) : ℝ) = (Ui : ℝ) := by simp only [U, Ui, Int.cast_natCast]
  have hInle : (In : ℝ) ≤ (r₀ - η / 2) / h := Nat.floor_le (by
    apply div_nonneg _ hh.le; linarith)
  have hhU : r₁ + η / 2 ≤ h * Ui := by rw [div_le_iff₀ hh] at hUge; linarith
  have hhU' : h * Ui < r₁ + η / 2 + h := by
    have := (lt_div_iff₀ hh).mp (show (Ui : ℝ) - 1 < (r₁ + η / 2) / h by linarith)
    linarith
  have hhIn : h * In ≤ r₀ - η / 2 := by rw [le_div_iff₀ hh] at hInle; linarith
  have hIn1 : 1 ≤ In := by
    have : (1 : ℝ) ≤ (r₀ - η / 2) / h := by rw [le_div_iff₀ hh]; linarith
    exact Nat.le_floor (by simpa using this)
  have hInU : In ≤ Ui := by
    have : (In : ℝ) ≤ Ui := by
      have : (r₀ - η / 2) / h ≤ (r₁ + η / 2) / h :=
        div_le_div_of_nonneg_right (by linarith) hh.le
      linarith
    exact_mod_cast this
  have hU4 : 4 ≤ Ui := by
    have : (4 : ℝ) ≤ (r₁ + η / 2) / h := by rw [le_div_iff₀ hh]; linarith
    exact_mod_cast (this.trans hUge)
  have hUU : U = (Ui : ℤ) := rfl
  have hIngt : (r₀ - η / 2) / h < (In : ℝ) + 1 := Nat.lt_floor_add_one _
  have hhIn' : r₀ - η / 2 - h < h * In := by
    have := (div_lt_iff₀ hh).mp hIngt
    linarith
  -- index bounds
  have hlo : ∀ i, -(Ui : ℤ) ≤ orthLower clipped sg U i ∧ orthLower clipped sg U i ≤ 1 := by
    intro i
    rcases orth_bounds_cases hsg U i with ⟨h1, -⟩ | ⟨h1, -⟩ | ⟨h1, -⟩ <;> rw [h1] <;> omega
  have hup : ∀ i, -1 ≤ orthUpper clipped sg U i ∧ orthUpper clipped sg U i ≤ (Ui : ℤ) := by
    intro i
    rcases orth_bounds_cases hsg U i with ⟨-, h1, -⟩ | ⟨-, h1, -⟩ | ⟨-, h1, -⟩ <;> rw [h1] <;> omega
  -- the anchor at the far corner and a second vertex
  have hanchor : ∀ i, orthLower clipped sg U i ≤ orthAnchor clipped sg U i ∧
      orthAnchor clipped sg U i ≤ orthUpper clipped sg U i := by
    intro i
    rcases orth_bounds_cases hsg U i with ⟨h1, h2, h3, -⟩ | ⟨h1, h2, h3, -⟩ | ⟨h1, h2, h3, -⟩ <;>
      rw [h1, h2, h3] <;> omega
  have habs : ∀ i, |orthAnchor clipped sg U i| = U := by
    intro i
    rcases orth_bounds_cases hsg U i with ⟨-, -, h3, -⟩ | ⟨-, -, h3, -⟩ | ⟨-, -, h3, -⟩ <;>
      rw [h3] <;>
      first
      | exact abs_of_nonneg (by omega)
      | (rw [abs_neg]; exact abs_of_nonneg (by omega))
  let i₀ : Fin d := ⟨0, by omega⟩
  let i₁ : Fin d := ⟨1, by omega⟩
  have hi01 : i₀ ≠ i₁ := by simp [i₀, i₁, Fin.ext_iff]
  let z₀ : Zd d := Function.update (orthAnchor clipped sg U) i₀ (orthNext clipped sg U i₀)
  have hz₀ : z₀ ∈ armAnnularGrid (orthLower clipped sg U) (orthUpper clipped sg U) (In : ℤ) := by
    refine ⟨fun i => ?_, i₁, ?_⟩
    · by_cases h1 : i = i₀
      · rw [h1]
        simp only [z₀, Function.update_self]
        rcases orth_bounds_cases hsg U i₀ with ⟨e1, e2, -, e4, -⟩ | ⟨e1, e2, -, e4, -⟩ |
          ⟨e1, e2, -, e4, -⟩ <;> rw [e1, e2, e4] <;> omega
      · simp only [z₀, Function.update_of_ne h1]; exact hanchor i
    · simp only [z₀, Function.update_of_ne hi01.symm]
      rw [habs, hUU]; exact_mod_cast hInU
  have hne : z₀ ≠ orthAnchor clipped sg U := by
    intro h'
    have h2 := congrFun h' i₀
    simp only [z₀, Function.update_self] at h2
    rcases orth_bounds_cases hsg U i₀ with ⟨-, -, e3, e4, -⟩ | ⟨-, -, e3, e4, -⟩ |
      ⟨-, -, e3, e4, -⟩ <;> rw [e3, e4] at h2 <;> omega
  have hbox : ∀ x : Space d, (∀ i, h * (orthLower clipped sg U i : ℝ) ≤ x i - (0 : Space d) i ∧
      x i - (0 : Space d) i ≤ h * (orthUpper clipped sg U i : ℝ)) → ∀ i, |x i| ≤ h * Ui := by
    intro x hx i
    have h1 := hx i
    have h2 := hlo i
    have h3 := hup i
    have h2' : -(Ui : ℝ) ≤ (orthLower clipped sg U i : ℝ) := by exact_mod_cast h2.1
    have h3' : (orthUpper clipped sg U i : ℝ) ≤ Ui := by exact_mod_cast h3.2
    simp only [PiLp.zero_apply, sub_zero] at h1
    rw [abs_le]; constructor <;> nlinarith
  obtain ⟨hconn, hband, hmass, hatt⟩ := smoothFallback_core (by omega) (0 : Space d) hh
    (orthLower clipped sg U) (orthUpper clipped sg U) (orthAnchor clipped sg U) (In : ℤ) (by exact_mod_cast hIn1)
    hanchor (fun i => by rw [habs, hUU]; exact_mod_cast hInU)
    hz₀ hne Ui (fun i => ⟨(hlo i).1, (hup i).2⟩) (K := 1) zero_le_one w Mw
    (fun x hx _ => hw x (fun i => by
      have := hbox x hx i
      simp only [PiLp.zero_apply, sub_zero]
      linarith))
    (s08TestBand r₀ (r₁ + η / 2) ∩ s08Orthant clipped sg)
    (fun p hp => by
      refine ⟨fun i => ?_, ?_⟩
      · have h1 := abs_le.mp (hp.1.1 i)
        have hpd1 : -(Ui : ℝ) ≤ p i / h := by rw [le_div_iff₀ hh]; nlinarith
        have hpd2 : p i / h ≤ Ui := by rw [div_le_iff₀ hh]; nlinarith
        simp only [PiLp.zero_apply, sub_zero]
        rcases orth_bounds_cases hsg U i with ⟨e1, e2, -, -, hi, hs1⟩ | ⟨e1, e2, -, -, hi, hs1⟩ |
          ⟨e1, e2, -, -, -⟩ <;> rw [e1, e2] <;> push_cast <;> rw [hUc]
        · have hpi := hp.2 i hi
          rw [hs1] at hpi; push_cast at hpi
          have : 0 ≤ p i / h := div_nonneg (by linarith) hh.le
          constructor <;> linarith
        · have hpi := hp.2 i hi
          rw [hs1] at hpi; push_cast at hpi
          have : p i / h ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hh.le
          constructor <;> linarith
        · constructor <;> linarith
      · obtain ⟨j, hj⟩ := hp.1.2
        refine ⟨j, ?_⟩
        simp only [PiLp.zero_apply, sub_zero, Int.cast_natCast]
        rw [abs_div, abs_of_pos hh, le_div_iff₀ hh]
        nlinarith)
    (fun p hp x hx => hw x (fun i => by
      have h1 := hx i
      have h2 := hp.1.1 i
      simp only [PiLp.zero_apply, sub_zero]
      have := abs_sub_abs_le_abs_sub (x i) (p i)
      nlinarith))
  refine ⟨hconn, fun x hx => ?_, hmass, fun p hp => ?_⟩
  · obtain ⟨h1, j, hj⟩ := hband x hx
    refine ⟨⟨fun i => ?_, j, ?_⟩, fun i hi => ?_⟩
    · have := hbox x h1 i
      linarith
    · simp only [PiLp.zero_apply, sub_zero, Int.cast_natCast] at hj
      linarith
    · have h2 := h1 i
      simp only [PiLp.zero_apply, sub_zero] at h2
      rcases orth_bounds_cases hsg U i with ⟨e1, -, -, -, -, hs1⟩ | ⟨-, e2, -, -, -, hs1⟩ |
        ⟨-, -, -, -, hni⟩
      · rw [e1] at h2; rw [hs1]; push_cast at h2 ⊢; nlinarith
      · rw [e2] at h2; rw [hs1]; push_cast at h2 ⊢; nlinarith
      · exact absurd hi hni
  · obtain ⟨v, hv, hseg, -⟩ := hatt p hp
    exact ⟨v, hv, hseg⟩

/-- **The clipped fallback core crosses the full window in every unclipped direction.** -/
theorem orthFbLattice_window (hd : 3 ≤ d) {clipped : Finset (Fin d)} {sg : Fin d → ℤ}
    (hsg : IsSignVec clipped sg) {r₀ r₁ η : ℝ} (hr₀ : 0 < r₀) (hr : r₀ < r₁) (hη : 0 < η)
    (hηr : η ≤ r₀) {J₀ J : ℕ} (hJ₀η : rscale J₀ ≤ η / 4) (hJ₀r : rscale J₀ ≤ r₀ / 4) (hJ : J₀ ≤ J)
    {j : Fin d} (hj : j ∉ clipped) :
    Ioo (-r₁) r₁ ⊆ (fun x : Space d => x j) '' (orthFbLattice clipped sg r₀ r₁ η J).trace := by
  have hhJ₀ : rscale J ≤ rscale J₀ := rscale_le_of_le hJ
  have hh4 : rscale J ≤ η / 4 := hhJ₀.trans hJ₀η
  obtain ⟨hconn, -, -, hnear⟩ := s08_orthant_fallback_grid_window hd hsg hr₀ hr hη hηr
    (rscale_pos J) hh4 (hhJ₀.trans hJ₀r) (fun _ => (0 : ℝ≥0∞)) 0 (fun _ _ => le_rfl)
  have hR : 0 ≤ r₁ + η / 2 := by linarith
  have hmem : ∀ a : ℝ, |a| = r₁ + η / 2 → EuclideanSpace.single j a ∈
      s08TestBand (d := d) r₀ (r₁ + η / 2) ∩ s08Orthant clipped sg := fun a ha =>
    ⟨single_mem_s08TestBand (by linarith) j ha, single_mem_s08Orthant hj a⟩
  obtain ⟨v₂, hv₂, hs₂⟩ := hnear _ (hmem (r₁ + η / 2) (abs_of_nonneg hR))
  obtain ⟨v₁, hv₁, hs₁⟩ := hnear _ (hmem (-(r₁ + η / 2)) (by rw [abs_neg, abs_of_nonneg hR]))
  have e₂ := hs₂ (right_mem_segment ℝ _ _) j
  have e₁ := hs₁ (right_mem_segment ℝ _ _) j
  simp only [EuclideanSpace.single_apply, if_true] at e₁ e₂
  rw [abs_le] at e₁ e₂
  exact window_of_points hconn j hv₁ hv₂ (by nlinarith) (by nlinarith)

end PositiveQMetric

#print axioms PositiveQMetric.s08_orthant_fallback_grid_window
#print axioms PositiveQMetric.orthFbLattice_window
