import PositiveQMetric.S08.FallbackBranchFull
import PositiveQMetric.S08.RefCrossGood

/-!
# Proposition 8.2 with a prescribed coordinate crossing: the fallback lattice (PR-SV-08, round 3)

The fallback lattice `s08FbLattice r₀ r₁ η J` extends to the outer index `⌈(r₁ + η/2)/h⌉`. Round 1's
`s08_fallback_grid` states its `h/2`-density only on the test band `s08TestBand r₀ r₁`;
`s08_fallback_grid_window` is the same proof on the widened band `s08TestBand r₀ (r₁ + η/4)`, and
`s08FbLattice_window_dense` gives the `η/4`-density of the fallback core at every fallback depth `J ≥ J₀`.
-/

noncomputable section
open Set MeasureTheory HigherDimLFPP HigherDimLFPP.Perc HigherDimLQGMetric.DGZ
open HigherDimLFPP.DGZ (latPt cbox obox)
open scoped ENNReal NNReal

namespace PositiveQMetric

variable {d : ℕ}

/-- **The fallback grid for the cubical template.** -/
theorem s08_fallback_grid_window (hd : 3 ≤ d) {r₀ r₁ η h : ℝ} (hr₀ : 0 < r₀) (hr : r₀ < r₁)
    (hη : 0 < η) (hηr : η ≤ r₀) (hh : 0 < h) (hhη : h ≤ η / 4) (hhr : h ≤ r₀ / 4)
    (w : Space d → ℝ≥0∞) (Mw : ℝ≥0∞) (hw : ∀ x ∈ cbox (0 : Space d) (r₁ + η), w x ≤ Mw) :
    let U : ℤ := fbOuterIdx r₁ η h
    let G := fbLattice (0 : Space d) hh (fun _ => -U) (fun _ => U) (fbInnerIdx r₀ η h)
    IsConnected G.trace ∧ G.trace ⊆ s08Band (r₀ - η) (r₁ + η) ∧
      G.mass w ≤ ((2 * d * (2 * fbOuterIdx r₁ η h + 1) ^ d : ℕ) : ℝ≥0∞) * ENNReal.ofReal h * Mw ∧
      ∀ p ∈ s08TestBand (d := d) r₀ (r₁ + η / 4), ∃ v ∈ G.trace, v ∈ cbox p (h / 2) := by
  intro U G
  set Ui : ℕ := fbOuterIdx r₁ η h with hUi
  set In : ℕ := fbInnerIdx r₀ η h with hIn
  have hUge : (r₁ + η / 2) / h ≤ (Ui : ℝ) := Nat.le_ceil _
  have hUlt : (Ui : ℝ) < (r₁ + η / 2) / h + 1 :=
    Nat.ceil_lt_add_one (div_nonneg (by linarith) hh.le)
  have hUc : ((U : ℤ) : ℝ) = (Ui : ℝ) := by simp only [U, Ui, Int.cast_natCast]
  have hInle : (In : ℝ) ≤ (r₀ - η / 2) / h := Nat.floor_le (by
    apply div_nonneg _ hh.le; linarith)
  have hIngt : (r₀ - η / 2) / h < (In : ℝ) + 1 := Nat.lt_floor_add_one _
  have hhU : r₁ + η / 2 ≤ h * Ui := by rw [div_le_iff₀ hh] at hUge; linarith
  have hhU' : h * Ui < r₁ + η / 2 + h := by
    have := (lt_div_iff₀ hh).mp (show (Ui : ℝ) - 1 < (r₁ + η / 2) / h by linarith)
    linarith
  have hhIn : h * In ≤ r₀ - η / 2 := by rw [le_div_iff₀ hh] at hInle; linarith
  have hhIn' : r₀ - η / 2 - h < h * In := by
    have := (div_lt_iff₀ hh).mp hIngt
    linarith
  have hIn1 : 1 ≤ In := by
    have : (1 : ℝ) ≤ (r₀ - η / 2) / h := by rw [le_div_iff₀ hh]; linarith
    exact Nat.le_floor (by simpa using this)
  have hInU : In ≤ Ui := by
    have : (In : ℝ) ≤ Ui := by
      have : (r₀ - η / 2) / h ≤ (r₁ + η / 2) / h :=
        div_le_div_of_nonneg_right (by linarith) hh.le
      linarith
    exact_mod_cast this
  have hU1 : 1 ≤ Ui := hIn1.trans hInU
  -- the anchor and a second vertex
  let anchor : Zd d := fun _ => U
  let i₀ : Fin d := ⟨0, by omega⟩
  let i₁ : Fin d := ⟨1, by omega⟩
  have hi01 : i₀ ≠ i₁ := by simp [i₀, i₁, Fin.ext_iff]
  let z₀ : Zd d := Function.update anchor i₀ (U - 1)
  have hUz : (U : ℤ) = (Ui : ℤ) := rfl
  have hz₀ : z₀ ∈ armAnnularGrid (fun _ => -U) (fun _ => U) (In : ℤ) := by
    refine ⟨fun i => ?_, i₁, ?_⟩
    · by_cases h1 : i = i₀
      · subst h1; simp only [z₀, Function.update_self]; omega
      · simp only [z₀, Function.update_of_ne h1, anchor]; omega
    · simp only [z₀, Function.update_of_ne hi01.symm, anchor]
      rw [abs_of_nonneg (by omega)]; omega
  have hne : z₀ ≠ anchor := by
    intro h'
    have := congrFun h' i₀
    simp [z₀, anchor] at this
  obtain ⟨hconn, hband, hmass, hatt⟩ := smoothFallback_core (by omega) (0 : Space d) hh
    (fun _ => -U) (fun _ => U) anchor (In : ℤ) (by exact_mod_cast hIn1)
    (fun i => ⟨by simp only [anchor]; omega, le_rfl⟩)
    (fun i => by
      simp only [anchor, U]; rw [abs_of_nonneg (by omega)]; exact_mod_cast hInU)
    hz₀ hne Ui (fun i => ⟨le_rfl, le_rfl⟩) (K := 0) le_rfl w Mw
    (fun x hx _ => hw x (fun i => by
      have h1 := hx i
      simp only [PiLp.zero_apply, sub_zero, Int.cast_neg, hUc] at h1 ⊢
      rw [abs_le]; constructor <;> nlinarith))
    (s08TestBand r₀ (r₁ + η / 4))
    (fun p hp => by
      refine ⟨fun i => ?_, ?_⟩
      · have h1 := hp.1 i
        simp only [PiLp.zero_apply, sub_zero, Int.cast_neg, hUc, sub_zero, add_zero]
        rw [abs_le] at h1
        constructor
        · rw [le_div_iff₀ hh]; nlinarith
        · rw [div_le_iff₀ hh]; nlinarith
      · obtain ⟨j, hj⟩ := hp.2
        refine ⟨j, ?_⟩
        simp only [PiLp.zero_apply, sub_zero, add_zero, Int.cast_natCast]
        rw [abs_div, abs_of_pos hh, le_div_iff₀ hh]
        nlinarith)
    (fun p hp x hx => hw x (fun i => by
      have h1 := hx i
      have h2 := hp.1 i
      simp only [PiLp.zero_apply, sub_zero]
      have := abs_sub_abs_le_abs_sub (x i) (p i)
      linarith))
  refine ⟨hconn, ?_, hmass, fun p hp => ?_⟩
  · intro x hx
    obtain ⟨h1, j, hj⟩ := hband x hx
    refine ⟨fun i => ?_, j, ?_⟩
    · have := h1 i
      simp only [PiLp.zero_apply, sub_zero, Int.cast_neg, hUc] at this
      rw [abs_lt]; constructor <;> nlinarith
    · simp only [PiLp.zero_apply, sub_zero, Int.cast_natCast] at hj
      linarith
  · obtain ⟨v, hv, hseg, -⟩ := hatt p hp
    refine ⟨v, hv, ?_⟩
    have := hseg (right_mem_segment ℝ p v)
    simp only [zero_add] at this
    convert this using 2
    ring

/-- **The fallback core is `η/4`-dense in the widened test band**, at every fallback depth `J ≥ J₀`. -/
theorem s08FbLattice_window_dense (hd : 3 ≤ d) {r₀ r₁ η : ℝ} (hr₀ : 0 < r₀) (hr : r₀ < r₁)
    (hη : 0 < η) (hηr : η ≤ r₀) {J₀ J : ℕ} (hJ₀η : rscale J₀ ≤ η / 4) (hJ₀r : rscale J₀ ≤ r₀ / 4)
    (hJ : J₀ ≤ J) :
    ∀ x ∈ s08TestBand (d := d) r₀ (r₁ + η / 4), ∃ y ∈ (s08FbLattice (d := d) r₀ r₁ η J).trace,
      y ∈ cbox x (η / 4) := by
  have hhJ₀ : rscale J ≤ rscale J₀ := rscale_le_of_le hJ
  obtain ⟨-, -, -, hnear⟩ := s08_fallback_grid_window hd hr₀ hr hη hηr (rscale_pos J)
    (hhJ₀.trans hJ₀η) (hhJ₀.trans hJ₀r) (fun _ => (0 : ℝ≥0∞)) 0 (fun _ _ => le_rfl)
  intro x hx
  obtain ⟨v, hv, hvx⟩ := hnear x hx
  refine ⟨v, hv, fun i => (hvx i).trans ?_⟩
  have := rscale_pos J
  linarith [hhJ₀.trans hJ₀η]

/-- The fallback depth is at least `J₀`. -/
theorem le_armFallbackDepth (N L J₀ : ℕ) (b ξ S I : ℝ) : J₀ ≤ armFallbackDepth N L J₀ b ξ S I := by
  unfold armFallbackDepth; omega

end PositiveQMetric

#print axioms PositiveQMetric.s08_fallback_grid_window
#print axioms PositiveQMetric.s08FbLattice_window_dense
