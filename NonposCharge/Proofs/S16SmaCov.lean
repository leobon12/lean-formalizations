import NonposCharge.Defs.S16

/-!
# Lemma 16.14 (`lem:covers`): dyadic covers

Take a cover of `E` by sets of small diameter from the definition of the Hausdorff measure, enlarge the diameters a little so that they are positive, and put each set into one dyadic cube of comparable size.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology
open PositiveQMetric HigherDimLQGMetric
open HigherDimLFPP.DGZ (cbox latPt)
open HigherDimLFPP.Perc (Zd)
open scoped NNReal ENNReal

namespace NonposCharge.Proofs

variable {d : ℕ}

theorem two_rpow_neg_nat (m : ℕ) : (2 : ℝ) ^ (-(m : ℝ)) = (1 / 2) ^ m := by
  rw [Real.rpow_neg zero_le_two, Real.rpow_natCast, one_div, inv_pow]

/-- One set of diameter at most `ϱ ≤ 2^{-n-1}` is contained in a dyadic cube of size less than `4ϱ`. -/
theorem exists_dyadic_cube {A : Set (Space d)} (hA : A.Nonempty) {ϱ : ℝ} (hϱ : 0 < ϱ) {n : ℕ} (hn : ϱ ≤ (1 / 2) ^ (n + 1))
    (hd : ∀ x ∈ A, ∀ y ∈ A, dist x y ≤ ϱ) : ∃ p : ℕ × Zd d, n ≤ p.1 ∧
      A ⊆ cbox (latPt ((2 : ℝ) ^ (-(p.1 : ℝ))) p.2) ((2 : ℝ) ^ (-(p.1 : ℝ))) ∧ (2 : ℝ) ^ (-(p.1 : ℝ)) ≤ 4 * ϱ := by
  have h1 : 2 * ϱ ≤ 1 := by
    have : ((1 : ℝ) / 2) ^ (n + 1) ≤ 1 / 2 := by
      rw [pow_succ]; have := pow_le_one₀ (n := n) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num); linarith
    linarith
  obtain ⟨m, hm1, hm2⟩ := exists_nat_pow_near_of_lt_one (show 0 < 2 * ϱ by positivity) h1 (show (0 : ℝ) < 1 / 2 by norm_num) (by norm_num)
  obtain ⟨x, hx⟩ := hA
  have hpos : (0 : ℝ) < (1 / 2) ^ m := by positivity
  rw [pow_succ] at hm1 hn
  refine ⟨(m, fun i => round (x i / (1 / 2) ^ m)), ?_, ?_, ?_⟩
  · by_contra hlt
    have h2 : m + 1 ≤ n := by simpa using hlt
    have h3 := pow_le_pow_of_le_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num) h2
    rw [pow_succ] at h3
    linarith
  · intro y hy i
    simp only [two_rpow_neg_nat]
    change |y i - (1 / 2) ^ m * (round (x i / (1 / 2) ^ m) : ℝ)| ≤ _
    have h2 : |y i - x i| ≤ ϱ := by
      have h3 : |y i - x i| ≤ dist y x := by rw [dist_eq_norm]; exact PiLp.norm_apply_le (y - x) i
      exact h3.trans (hd y hy x hx)
    have h4 : |x i - (1 / 2) ^ m * (round (x i / (1 / 2) ^ m) : ℝ)| ≤ (1 / 2) ^ m * (1 / 2) := by
      have h5 : x i - (1 / 2) ^ m * (round (x i / (1 / 2) ^ m) : ℝ) = (1 / 2) ^ m * (x i / (1 / 2) ^ m - round (x i / (1 / 2) ^ m)) := by
        field_simp
      rw [h5, abs_mul, abs_of_pos hpos]
      exact mul_le_mul_of_nonneg_left (abs_sub_round _) hpos.le
    have h6 := abs_sub_le (y i) (x i) ((1 / 2) ^ m * (round (x i / (1 / 2) ^ m) : ℝ))
    linarith
  · simp only [two_rpow_neg_nat]; linarith

/-- **Lemma 16.14** (`lem:covers`), dyadic covers. -/
theorem dyadic_cover {s : ℝ} (hs : 0 < s) {E : Set (Space d)} (hE : μH[s] E < ∞) (n : ℕ) :
    ∃ J : Set (ℕ × Zd d), (∀ p ∈ J, n ≤ p.1) ∧ (E ⊆ ⋃ p ∈ J, cbox (latPt ((2 : ℝ) ^ (-(p.1 : ℝ))) p.2) ((2 : ℝ) ^ (-(p.1 : ℝ)))) ∧
      ∑' p : J, ENNReal.ofReal ((2 : ℝ) ^ (-(s * (p.1.1 : ℝ)))) ≤ ENNReal.ofReal ((4 : ℝ) ^ s) * (μH[s] E + 2) := by
  set δ : ℝ := (1 / 2) ^ (n + 1) with hδ
  have hδ0 : 0 < δ := by positivity
  have hD0 : 0 < ENNReal.ofReal δ := ENNReal.ofReal_pos.2 hδ0
  obtain ⟨t, hcov, hdiam, hsum⟩ : ∃ t : ℕ → Set (Space d), E ⊆ ⋃ k, t k ∧ (∀ k, Metric.ediam (t k) ≤ ENNReal.ofReal δ) ∧
      ∑' k, ⨆ _ : (t k).Nonempty, Metric.ediam (t k) ^ s < μH[s] E + 1 := by
    have h1 : μH[s] E < μH[s] E + 1 := ENNReal.lt_add_right hE.ne one_ne_zero
    have h2 := (le_iSup₂ (f := fun (r : ℝ≥0∞) (_ : 0 < r) => ⨅ (t : ℕ → Set (Space d)) (_ : E ⊆ ⋃ k, t k) (_ : ∀ k, Metric.ediam (t k) ≤ r),
      ∑' k, ⨆ _ : (t k).Nonempty, Metric.ediam (t k) ^ s) _ hD0).trans_eq (Measure.hausdorffMeasure_apply s E).symm
    have h3 := h2.trans_lt h1
    simp only [iInf_lt_iff] at h3
    obtain ⟨t, a, b, c⟩ := h3
    exact ⟨t, a, b, c⟩
  obtain ⟨e, he0, he⟩ := ENNReal.exists_pos_sum_of_countable' (one_ne_zero (α := ℝ≥0∞)) ℕ
  -- the enlarged diameters
  let R : ℕ → ℝ≥0∞ := fun k => max (Metric.ediam (t k)) (min (ENNReal.ofReal δ) (e k ^ s⁻¹))
  have hR1 : ∀ k, R k ≤ ENNReal.ofReal δ := fun k => max_le (hdiam k) (min_le_left _ _)
  have hR2 : ∀ k, R k ≠ ∞ := fun k => ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hR1 k)
  have hR0 : ∀ k, 0 < R k := fun k =>
    lt_max_of_lt_right (lt_min hD0 (pos_iff_ne_zero.2 fun h => (he0 k).ne' ((ENNReal.rpow_eq_zero_iff_of_pos (inv_pos.2 hs)).1 h)))
  have hR3 : ∀ k, R k ^ s ≤ Metric.ediam (t k) ^ s + e k := fun k => by
    rcases le_total (Metric.ediam (t k)) (min (ENNReal.ofReal δ) (e k ^ s⁻¹)) with h | h
    · refine le_trans ?_ le_add_self
      calc R k ^ s ≤ (e k ^ s⁻¹) ^ s := ENNReal.rpow_le_rpow ((max_eq_right h).le.trans (min_le_right _ _)) hs.le
        _ = e k := by rw [← ENNReal.rpow_mul, inv_mul_cancel₀ hs.ne', ENNReal.rpow_one]
    · exact le_trans (ENNReal.rpow_le_rpow (max_eq_left h).le hs.le) le_self_add
  have key : ∀ k : {k // (t k).Nonempty}, ∃ p : ℕ × Zd d, n ≤ p.1 ∧
      t k ⊆ cbox (latPt ((2 : ℝ) ^ (-(p.1 : ℝ))) p.2) ((2 : ℝ) ^ (-(p.1 : ℝ))) ∧ (2 : ℝ) ^ (-(p.1 : ℝ)) ≤ 4 * (R k).toReal := by
    rintro ⟨k, hk⟩
    refine exists_dyadic_cube hk (ENNReal.toReal_pos (hR0 k).ne' (hR2 k)) (ENNReal.toReal_le_of_le_ofReal hδ0.le (hR1 k)) fun x hx y hy => ?_
    rw [dist_edist]
    exact ENNReal.toReal_mono (hR2 k) ((Metric.edist_le_ediam_of_mem hx hy).trans (le_max_left _ _))
  choose g hg1 hg2 hg3 using key
  refine ⟨range g, by rintro _ ⟨k, rfl⟩; exact hg1 k, fun x hx => ?_, ?_⟩
  · obtain ⟨k, hk⟩ := mem_iUnion.1 (hcov hx)
    exact mem_iUnion₂.2 ⟨g ⟨k, x, hk⟩, mem_range_self _, hg2 ⟨k, x, hk⟩ hk⟩
  · choose c hc using fun p : range g => p.2
    have hcinj : Function.Injective c := fun p q h => Subtype.ext (by rw [← hc p, ← hc q, h])
    have hterm : ∀ k : {k // (t k).Nonempty}, ENNReal.ofReal ((2 : ℝ) ^ (-(s * ((g k).1 : ℝ)))) ≤ ENNReal.ofReal ((4 : ℝ) ^ s) * R k ^ s := fun k => by
      have h1 : (2 : ℝ) ^ (-(s * ((g k).1 : ℝ))) = ((2 : ℝ) ^ (-((g k).1 : ℝ))) ^ s := by
        rw [← Real.rpow_mul zero_le_two]; congr 1; ring
      have h2 : R k ^ s = ENNReal.ofReal ((R k).toReal ^ s) := by
        rw [← ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg hs.le, ENNReal.ofReal_toReal (hR2 k)]
      rw [h1, h2, ← ENNReal.ofReal_mul (by positivity), ← Real.mul_rpow (by norm_num) ENNReal.toReal_nonneg]
      exact ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow (by positivity) (hg3 k) hs.le)
    calc ∑' p : range g, ENNReal.ofReal ((2 : ℝ) ^ (-(s * (p.1.1 : ℝ))))
        = ∑' p : range g, ENNReal.ofReal ((2 : ℝ) ^ (-(s * ((g (c p)).1 : ℝ)))) := by simp only [hc]
      _ ≤ ∑' k, ENNReal.ofReal ((2 : ℝ) ^ (-(s * ((g k).1 : ℝ)))) :=
          ENNReal.tsum_comp_le_tsum_of_injective hcinj fun k => ENNReal.ofReal ((2 : ℝ) ^ (-(s * ((g k).1 : ℝ))))
      _ ≤ ∑' k : {k // (t k).Nonempty}, ENNReal.ofReal ((4 : ℝ) ^ s) * R k ^ s := ENNReal.tsum_le_tsum hterm
      _ = ENNReal.ofReal ((4 : ℝ) ^ s) * ∑' k : {k // (t k).Nonempty}, R k ^ s := ENNReal.tsum_mul_left
      _ ≤ ENNReal.ofReal ((4 : ℝ) ^ s) * (μH[s] E + 2) := by
          refine mul_le_mul_right ?_ _
          calc ∑' k : {k // (t k).Nonempty}, R k ^ s
              ≤ ∑' k : {k // (t k).Nonempty}, ((⨆ _ : (t k).Nonempty, Metric.ediam (t k) ^ s) + e k) :=
                ENNReal.tsum_le_tsum fun k => by rw [ciSup_pos k.2]; exact hR3 k
            _ ≤ ∑' k, ((⨆ _ : (t k).Nonempty, Metric.ediam (t k) ^ s) + e k) :=
                ENNReal.tsum_comp_le_tsum_of_injective Subtype.val_injective fun k => (⨆ _ : (t k).Nonempty, Metric.ediam (t k) ^ s) + e k
            _ = (∑' k, ⨆ _ : (t k).Nonempty, Metric.ediam (t k) ^ s) + ∑' k, e k := ENNReal.tsum_add
            _ ≤ (μH[s] E + 1) + 1 := add_le_add hsum.le he.le
            _ = μH[s] E + 2 := by rw [add_assoc, one_add_one_eq_two]

end NonposCharge.Proofs
