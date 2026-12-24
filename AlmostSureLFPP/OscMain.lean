import AlmostSureLFPP.OscWindow
import AlmostSureLFPP.SkelJ2
import HigherDimLFPPAS.Gauss.Lemma23iii

/-!
# J13: the oscillation of `h ∗ κ_ε` between consecutive cutoffs `n^{-a}`

`main_a : Skel.StJ13 d` (almost surely, for all `R`, `sup |h ∗ κ_ε - h ∗ κ_ε'| → 0` over `Q_R` and `ε, ε' ∈ [(n+1)^{-a}, n^{-a}]`), `main_b : Skel.StJ13c d` (joint continuity in `(ε, x)` for every distribution).
The tails of `OscWindow`, polynomially many cells, Borel–Cantelli; as in `HigherDimLFPPAS.Gauss.lemma23_iii_F2b`.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology PositiveQMetric
open HigherDimLQGMetric (IsNormalizedLGF)
open HigherDimLFPP.DGZ (cbox)
open HigherDimLFPPAS.Gauss

namespace AlmostSureLFPP.Osc
variable {d : ℕ} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {h : Ω → Distribution d}

/-- one radius `R` and one bound `η` -/
theorem osc_fixed (hd : 2 ≤ d) (κ : Mollifier d) (hh : IsNormalizedLGF h P) {a : ℝ} (ha : 0 < a) {R η : ℝ} (hR : 0 ≤ R) (hη : 0 < η) :
    ∀ᵐ ω ∂P, ∀ᶠ n : ℕ in atTop, ∀ ε ε' : Scale, ε.1 ∈ Icc ((n + 1 : ℝ) ^ (-a)) ((n : ℝ) ^ (-a)) → ε'.1 ∈ Icc ((n + 1 : ℝ) ^ (-a)) ((n : ℝ) ^ (-a)) →
      ∀ x : Space d, ‖x‖ ≤ R → |mollify κ ε (h ω) x - mollify κ ε' (h ω) x| ≤ η := by
  obtain ⟨K, hK0, hKtail⟩ := exists_win_sup_tail hd κ
  set η' : ℝ := η / 2 with hη'
  have hη'0 : 0 < η' := by positivity
  set n₀ : ℕ := max 1 ⌈a⌉₊ with hn₀
  have hn₀1 : 1 ≤ n₀ := le_max_left _ _
  have hτ1 : ∀ n : ℕ, n₀ ≤ n → winSpanF2b a n ≤ 1 := by
    intro n hn
    have hn1 : 1 ≤ n := hn₀1.trans hn
    have hn0 : (0 : ℝ) < n := by exact_mod_cast hn1
    refine (winSpanF2b_le ha hn1).trans ?_
    rw [div_le_one hn0]
    exact (Nat.le_ceil a).trans (by exact_mod_cast (le_max_right 1 ⌈a⌉₊).trans hn)
  set cW : ℝ := 2 * Real.exp (1000 * ((d : ℝ) + 2)) with hcW
  set β : ℝ := η' ^ 2 / (4 * K * a) with hβ
  have hβ0 : 0 < β := by positivity
  set J : ℕ := (⌈a⌉₊ + 1) * d with hJ
  let B : ℕ → Finset (Fin d → ℤ) := fun n => boxF2b d ⌈R / winMeshF2b a n⌉₊
  let E : ℕ → Set Ω := fun n => {ω | n₀ ≤ n ∧ ∃ k ∈ B n, η' ≤ ⨆ p, |winProc κ h a n k p ω|}
  let f : ℕ → ℝ := fun n => (2 * R / a + 3) ^ d * cW * (((n : ℝ) + 1) ^ J * Real.exp (-β * n))
  have hf0 : ∀ n, 0 ≤ f n := fun n => by positivity
  have hfsum : Summable f := (summable_succ_pow_mul_exp_F2b J hβ0).mul_left _
  have hE : ∀ n, P (E n) ≤ ENNReal.ofReal (f n) := by
    intro n
    by_cases hn : n₀ ≤ n
    · have hn1 : 1 ≤ n := hn₀1.trans hn
      have hn0 : (0 : ℝ) < n := by exact_mod_cast hn1
      have hτ0 := winSpanF2b_pos ha hn1
      have hcard := card_box_win_le_F2b (d := d) hR ha hn1
      have htail : ∀ k, P.real {ω | η' ≤ ⨆ p, |winProc κ h a n k p ω|} ≤ cW * Real.exp (-β * n) := by
        intro k
        refine (hKtail hh ha hn1 (hτ1 n hn) k hη'0.le).trans ?_
        refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by positivity)
        have hτle := winSpanF2b_le ha hn1
        rw [neg_div, neg_mul, neg_le_neg_iff, le_div_iff₀ (by positivity), hβ]
        calc η' ^ 2 / (4 * K * a) * n * (2 * (2 * (K * winSpanF2b a n))) = η' ^ 2 * (n * winSpanF2b a n) / a := by field_simp; ring
          _ ≤ η' ^ 2 * a / a := by
              gcongr
              rw [le_div_iff₀ hn0] at hτle
              linarith
          _ = η' ^ 2 := by field_simp
      calc P (E n) ≤ P (⋃ k ∈ B n, {ω | η' ≤ ⨆ p, |winProc κ h a n k p ω|}) := measure_mono fun ω ⟨_, k, hk, hω⟩ => mem_biUnion hk hω
        _ ≤ ∑ k ∈ B n, P {ω | η' ≤ ⨆ p, |winProc κ h a n k p ω|} := measure_biUnion_finset_le _ _
        _ ≤ ∑ k ∈ B n, ENNReal.ofReal (cW * Real.exp (-β * n)) := by
            refine Finset.sum_le_sum fun k _ => ?_
            rw [← ofReal_measureReal]
            exact ENNReal.ofReal_le_ofReal (htail k)
        _ = ENNReal.ofReal ((B n).card * (cW * Real.exp (-β * n))) := by
            rw [Finset.sum_const, nsmul_eq_mul, ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
        _ ≤ ENNReal.ofReal (f n) := by
            refine ENNReal.ofReal_le_ofReal ?_
            calc ((B n).card : ℝ) * (cW * Real.exp (-β * n)) ≤ (2 * R / a + 3) ^ d * ((n : ℝ) + 1) ^ J * (cW * Real.exp (-β * n)) := mul_le_mul_of_nonneg_right hcard (by positivity)
              _ = f n := by simp only [f]; ring
    · simp only [E, hn, false_and, ofPred_false, measure_empty, zero_le]
  have hsum : ∑' n, P (E n) ≠ ⊤ := by
    refine ne_top_of_le_ne_top ?_ (ENNReal.tsum_le_tsum hE)
    rw [← ENNReal.ofReal_tsum_of_nonneg hf0 hfsum]
    exact ENNReal.ofReal_ne_top
  filter_upwards [ae_eventually_notMem hsum] with ω hω
  filter_upwards [hω, eventually_ge_atTop n₀] with n hωn hn ε ε' hε hε' x hxR
  have hn1 : 1 ≤ n := hn₀1.trans hn
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn1
  have hτ0 := winSpanF2b_pos ha hn1
  have hℓ0 : 0 < winMeshF2b a n := mul_pos (Real.exp_pos _) hτ0
  obtain ⟨k, hk, v, hxv⟩ := exists_cell_F2b hℓ0 hxR
  have hnot : (⨆ p, |winProc κ h a n k p ω|) < η' := lt_of_not_ge fun hmem => hωn ⟨hn, k, hk, hmem⟩
  have hcY : Continuous fun p' => |winProc κ h a n k p' ω| :=
    (((continuous_fld κ h ω).comp (continuous_winTopF2b a n k)).sub ((continuous_fld κ h ω).comp (continuous_winBaseF2b a n k))).abs
  have hone : ∀ ε : Scale, ε.1 ∈ Icc ((n + 1 : ℝ) ^ (-a)) ((n : ℝ) ^ (-a)) → |mollify κ ε (h ω) x - fld κ h (winTimeF2b a n, x) ω| < η' := by
    intro ε hε
    set t : ℝ := Real.log ε.1⁻¹ with ht
    have ht1 : winTimeF2b a n ≤ t := by
      have hle := Real.log_le_log ε.2 hε.2
      rw [Real.log_rpow hn0] at hle
      rw [ht, Real.log_inv, winTimeF2b]
      linarith
    have ht2 : t ≤ winTimeF2b a n + winSpanF2b a n := by
      have hle := Real.log_le_log (Real.rpow_pos_of_pos (by positivity) _) hε.1
      rw [Real.log_rpow (by positivity)] at hle
      rw [ht, Real.log_inv, winTimeF2b, winSpanF2b]
      linarith
    set σ : unitInterval := ⟨(t - winTimeF2b a n) / winSpanF2b a n, div_nonneg (by linarith) hτ0.le, (div_le_one hτ0).2 (by linarith)⟩ with hσ
    set p : Fin (d + 1) → unitInterval := Fin.cons σ v with hp
    have hspace : cubeSpaceF2b p = fun i => (v i : ℝ) := by
      funext i
      simp only [cubeSpaceF2b, hp, Fin.cons_succ]
    have htop : winTopF2b a n k p = (t, x) := by
      simp only [winTopF2b, hspace]
      refine Prod.ext ?_ hxv.symm
      simp only [hp, Fin.cons_zero, hσ]
      field_simp
      ring
    have hbase : winBaseF2b a n k p = (winTimeF2b a n, x) := by
      simp only [winBaseF2b, hspace]
      exact Prod.ext rfl hxv.symm
    have hεt : sc t = ε := Subtype.ext (by
      change Real.exp (-t) = ε.1
      rw [ht, Real.log_inv, neg_neg, Real.exp_log ε.2])
    have hval : mollify κ ε (h ω) x - fld κ h (winTimeF2b a n, x) ω = winProc κ h a n k p ω := by
      rw [winProc, htop, hbase]
      simp only [fld, hεt]
    rw [hval]
    exact (le_ciSup (isCompact_range hcY).bddAbove p).trans_lt hnot
  calc |mollify κ ε (h ω) x - mollify κ ε' (h ω) x|
      = |(mollify κ ε (h ω) x - fld κ h (winTimeF2b a n, x) ω) - (mollify κ ε' (h ω) x - fld κ h (winTimeF2b a n, x) ω)| := by ring_nf
    _ ≤ |mollify κ ε (h ω) x - fld κ h (winTimeF2b a n, x) ω| + |mollify κ ε' (h ω) x - fld κ h (winTimeF2b a n, x) ω| := abs_sub _ _
    _ ≤ η := by linarith [hone ε hε, hone ε' hε']

theorem norm_le_of_mem_cbox {R : ℝ} {x : Space d} (hx : x ∈ cbox (0 : Space d) R) : ‖x‖ ≤ √d * |R| :=
  norm_vecF2b_le (fun i => x i) (abs_nonneg R) fun i => by
    have := hx i
    rw [PiLp.zero_apply, sub_zero] at this
    exact this.trans (le_abs_self R)

/-- **J13.** -/
theorem main_a (d : ℕ) [NeZero d] : Skel.StJ13 d := by
  intro hd Ω _ P _ h hh κ a ha
  have hall : ∀ᵐ ω ∂P, ∀ N j : ℕ, ∀ᶠ n : ℕ in atTop, ∀ ε ε' : Scale, ε.1 ∈ Icc ((n + 1 : ℝ) ^ (-a)) ((n : ℝ) ^ (-a)) → ε'.1 ∈ Icc ((n + 1 : ℝ) ^ (-a)) ((n : ℝ) ^ (-a)) →
      ∀ x : Space d, ‖x‖ ≤ N → |mollify κ ε (h ω) x - mollify κ ε' (h ω) x| ≤ 1 / (j + 1) :=
    ae_all_iff.2 fun N => ae_all_iff.2 fun j => osc_fixed hd κ hh ha (Nat.cast_nonneg N) (by positivity)
  filter_upwards [hall] with ω hω R η hη
  obtain ⟨N, hN⟩ := exists_nat_ge (√d * |R|)
  obtain ⟨j, hj⟩ := exists_nat_one_div_lt hη
  filter_upwards [hω N j] with n hn ε ε' hε hε' x hx
  exact (hn ε ε' hε hε' x ((norm_le_of_mem_cbox hx).trans hN)).trans hj.le

/-- **J13, continuity.** -/
theorem main_b (d : ℕ) : Skel.StJ13c d := fun κ g => ST.continuous_mollify_joint κ g

end AlmostSureLFPP.Osc
