import StrongConfluence.MnyChain

/-!
# Many scales around every point of a box

`site c₀ n₂ j x` is the deterministic grid point for the scale `2^{-j}`: a point of `c₀2^{-j}ℤ^d` with `|site - x| ≤ c₀2^{-j}`. It depends on `x` only through the nearest point of the grid of the finest scale `2^{-n₂}`, so for `x` in a box there are finitely many
sequences of sites, and the union bound is over `≤ C(1 + 2^{n₂})^d` sequences.

`many_scales`: for all integers `n₁ ≤ n₂`, with probability `≥ 1 - C (1 + 2^{n₂})^d 2^{-A(n₂-n₁+1)}`: around every `x` of the box at most a fraction `δ` of the events `E (site x) j`, `n₁ ≤ j ≤ n₂`, fails. The one-scale probability `p₀` depends on `d, a, b, c₀, δ, A` only, not on the box.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter
open PositiveQMetric NonposCharge.Proofs
open HigherDimLQGMetric (IsWholeSpaceLGF DistRd)
open HigherDimLFPP.DGZ (cbox)
open scoped ENNReal

namespace StrongConfluence.Mny

open Nrm

variable {d : ℕ}

/-- the nearest point of the grid `sℤ^d` -/
def rnd (s : ℝ) (x : Space d) : Space d := WithLp.toLp 2 fun i => s * (round (x i / s) : ℝ)

/-- the site of scale `2^{-j}` for the point `x`; `2^{-n₂}` is the finest scale in use -/
def site (c₀ : ℝ) (n₂ j : ℤ) (x : Space d) : Space d := rnd (c₀ * rad j) (rnd (c₀ * rad n₂) x)

theorem rad_le {j n : ℤ} (h : j ≤ n) : rad n ≤ rad j := zpow_le_zpow_right₀ one_le_two (neg_le_neg h)

theorem supD_rnd {s : ℝ} (hs : 0 < s) (x : Space d) : supD (rnd s x) x ≤ s / 2 := by
  refine (supD_le_iff (by positivity)).2 fun i => ?_
  have h := abs_sub_round (x i / s)
  have e : x i - (rnd s x) i = s * (x i / s - round (x i / s)) := by simp only [rnd]; field_simp
  rw [e, abs_mul, abs_of_pos hs]
  linarith [mul_le_mul_of_nonneg_left h hs.le]

/-- the site is within `c₀2^{-j}` of `x` -/
theorem supD_site {c₀ : ℝ} (hc₀ : 0 < c₀) {j n₂ : ℤ} (hj : j ≤ n₂) (x : Space d) : supD (site c₀ n₂ j x) x ≤ c₀ * rad j := by
  have h1 := supD_rnd (mul_pos hc₀ (rad_pos j)) (rnd (c₀ * rad n₂) x)
  have h2 := supD_rnd (mul_pos hc₀ (rad_pos n₂)) x
  have h3 := mul_le_mul_of_nonneg_left (rad_le hj) hc₀.le
  have h4 := supD_triangle (site c₀ n₂ j x) (rnd (c₀ * rad n₂) x) x
  unfold site at h4 ⊢
  linarith

/-- the site is a point of the grid `c₀2^{-j}ℤ^d` -/
theorem site_grid (c₀ : ℝ) (n₂ j : ℤ) (x : Space d) : ∃ k : Fin d → ℤ, ∀ i, site c₀ n₂ j x i = c₀ * rad j * k i := ⟨fun _ => round _, fun _ => rfl⟩

/-- the grid points of a box -/
theorem exists_grid {s R : ℝ} (hs : 0 < s) (hR : 0 ≤ R) : ∃ G : Finset (Space d), (G.card : ℝ) ≤ (2 * (R / s) + 5) ^ d ∧ ∀ x ∈ cbox (0 : Space d) R, rnd s x ∈ G := by
  classical
  set K : ℕ := ⌈R / s⌉₊ + 1 with hK
  refine ⟨(Fintype.piFinset fun _ : Fin d => Finset.Icc (-(K : ℤ)) K).image fun k => WithLp.toLp 2 fun i => s * (k i : ℝ), ?_, fun x hx => ?_⟩
  · refine (Nat.cast_le.2 Finset.card_image_le).trans ?_
    rw [Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin, Int.card_Icc, Nat.cast_pow]
    refine pow_le_pow_left₀ (Nat.cast_nonneg _) ?_ _
    have h1 : ((K : ℤ) + 1 - -(K : ℤ)).toNat = 2 * K + 1 := by omega
    have h2 := (Nat.ceil_lt_add_one (div_nonneg hR hs.le)).le
    rw [h1, hK]; push_cast; linarith
  · refine Finset.mem_image.2 ⟨fun i => round (x i / s), Fintype.mem_piFinset.2 fun i => ?_, rfl⟩
    have h1 : |x i / s| ≤ R / s := by
      rw [abs_div, abs_of_pos hs]
      have := hx i
      rw [PiLp.zero_apply, sub_zero] at this
      exact div_le_div_of_nonneg_right this hs.le
    have h2 := abs_le.1 (abs_sub_round (x i / s))
    have h3 := abs_le.1 h1
    have h4 := Nat.le_ceil (R / s)
    have h5 : |(round (x i / s) : ℝ)| ≤ K := by rw [hK, abs_le]; push_cast; constructor <;> linarith
    rw [Finset.mem_Icc, ← abs_le]
    exact_mod_cast h5

open Classical in
/-- **Many scales around every point of a box.** -/
theorem many_scales (hd : 1 ≤ d) {a b c₀ δ : ℝ} (hab : a < b) (hc₀ : 0 < c₀) (hc : c₀ < a) (hδ : 0 < δ) (A : ℝ) :
    ∃ p₀ : ℝ, 0 ≤ p₀ ∧ p₀ < 1 ∧ ∀ R : ℝ, 0 ≤ R → ∃ C : ℝ, 0 ≤ C ∧
      ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (h : Ω → DistRd d), IsWholeSpaceLGF h P →
      ∀ (E : Space d → ℤ → Set Ω) (n₁ n₂ : ℤ), n₁ ≤ n₂ →
      (∀ j ∈ Finset.Icc n₁ n₂, ∀ z, (∃ x ∈ cbox (0 : Space d) R, supD z x ≤ c₀ * rad j) → IsLocal P h (shl z (rad j) a b) (E z j) ∧ ENNReal.ofReal p₀ ≤ P (E z j)) →
      P {ω | ¬ ∀ x ∈ cbox (0 : Space d) R, (1 - δ) * ((n₂ - n₁ + 1 : ℤ) : ℝ) ≤ (((Finset.Icc n₁ n₂).filter fun j => ω ∈ E (site c₀ n₂ j x) j).card : ℝ)} ≤
        ENNReal.ofReal (C * (1 + (2 : ℝ) ^ n₂) ^ d * (2 : ℝ) ^ (-(A * ((n₂ - n₁ + 1 : ℤ) : ℝ)))) := by
  obtain ⟨q, C, hq0, hq1, hC, H⟩ := chain hd hab hc₀.le hc hδ A
  refine ⟨1 - q, by linarith, by linarith, fun R hR => ⟨(2 * (R / c₀) + 5) ^ d * C, by positivity, ?_⟩⟩
  intro Ω _ P _ h hh E n₁ n₂ hn hE
  have hs : 0 < c₀ * rad n₂ := mul_pos hc₀ (rad_pos _)
  obtain ⟨G, hG, hGx⟩ := exists_grid (d := d) hs hR
  let bad : Space d → Set Ω := fun g => {ω | δ * ((n₂ - n₁ + 1 : ℤ) : ℝ) ≤ (((Finset.Icc n₁ n₂).filter fun j => ω ∉ E (rnd (c₀ * rad j) g) j).card : ℝ)}
  set G' := G.filter fun g => ∃ x ∈ cbox (0 : Space d) R, rnd (c₀ * rad n₂) x = g with hG'
  have hbad : ∀ g ∈ G', P (bad g) ≤ ENNReal.ofReal (C * (2 : ℝ) ^ (-(A * ((n₂ - n₁ + 1 : ℤ) : ℝ)))) := fun g hg => by
    obtain ⟨-, x, hx, rfl⟩ := Finset.mem_filter.1 hg
    have hz : ∀ j ∈ Finset.Icc n₁ n₂, supD (site c₀ n₂ j x) x ≤ c₀ * rad j := fun j hj => supD_site hc₀ (Finset.mem_Icc.1 hj).2 x
    refine H P h hh x n₁ n₂ (fun j => site c₀ n₂ j x) (fun j => E (site c₀ n₂ j x) j) hn hz (fun j hj => (hE j hj _ ⟨x, hx, hz j hj⟩).1) fun j hj => ?_
    obtain ⟨h1, h2⟩ := hE j hj _ ⟨x, hx, hz j hj⟩
    rw [prob_compl_eq_one_sub₀ (h1.nullMeasurableSet hh.measurable)]
    refine (tsub_le_tsub_left h2 1).trans_eq ?_
    rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ (by linarith), sub_sub_cancel]
  have hsub : {ω | ¬ ∀ x ∈ cbox (0 : Space d) R, (1 - δ) * ((n₂ - n₁ + 1 : ℤ) : ℝ) ≤ (((Finset.Icc n₁ n₂).filter fun j => ω ∈ E (site c₀ n₂ j x) j).card : ℝ)} ⊆ ⋃ g ∈ G', bad g := by
    intro ω hω
    simp only [mem_ofPred_eq, not_forall, not_le] at hω
    obtain ⟨x, hx, hlt⟩ := hω
    refine mem_iUnion₂.2 ⟨rnd (c₀ * rad n₂) x, Finset.mem_filter.2 ⟨hGx x hx, x, hx, rfl⟩, ?_⟩
    have h1 := Finset.card_filter_add_card_filter_not (s := Finset.Icc n₁ n₂) (fun j => ω ∈ E (site c₀ n₂ j x) j)
    have h2 : ((Finset.Icc n₁ n₂).card : ℝ) = ((n₂ - n₁ + 1 : ℤ) : ℝ) := by
      rw [Int.card_Icc, ← Int.cast_natCast, Int.toNat_of_nonneg (by omega)]; congr 1; ring
    rw [← h1, Nat.cast_add] at h2
    change δ * _ ≤ (((Finset.Icc n₁ n₂).filter fun j => ω ∉ E (site c₀ n₂ j x) j).card : ℝ)
    linarith
  have hcard : (G'.card : ℝ) ≤ (2 * (R / c₀) + 5) ^ d * (1 + (2 : ℝ) ^ n₂) ^ d := by
    refine (Nat.cast_le.2 (Finset.card_filter_le _ _)).trans (hG.trans ?_)
    rw [← mul_pow]
    refine pow_le_pow_left₀ (by positivity) ?_ _
    have e : R / (c₀ * rad n₂) = R / c₀ * (2 : ℝ) ^ n₂ := by rw [rad, zpow_neg]; field_simp
    have h1 : 0 < (2 : ℝ) ^ n₂ := by positivity
    have h2 : 0 ≤ R / c₀ := by positivity
    rw [e]; nlinarith
  calc _ ≤ P (⋃ g ∈ G', bad g) := measure_mono hsub
    _ ≤ ∑ g ∈ G', P (bad g) := measure_biUnion_finset_le _ _
    _ ≤ ∑ _g ∈ G', ENNReal.ofReal (C * (2 : ℝ) ^ (-(A * ((n₂ - n₁ + 1 : ℤ) : ℝ)))) := Finset.sum_le_sum hbad
    _ = ENNReal.ofReal (G'.card * (C * (2 : ℝ) ^ (-(A * ((n₂ - n₁ + 1 : ℤ) : ℝ))))) := by
      rw [Finset.sum_const, nsmul_eq_mul, ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
    _ ≤ _ := by
      refine ENNReal.ofReal_le_ofReal ((mul_le_mul_of_nonneg_right hcard (by positivity)).trans_eq ?_)
      ring

end StrongConfluence.Mny
