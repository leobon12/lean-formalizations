import ChargeContinuity.SkelP
import ChargeContinuity.B10
import ChargeContinuity.P2Lev
import ChargeContinuity.P2Good

/-!
# `StP2` (Lemma 5.1): rough comparison with exact end points

`main : Skel.StP2 K` from `StB7`(a), `StB9`, `StD1` (hypotheses) and `StP1`, `StB10`. `good` (`P2Good`) is the deterministic step on the good event, `main_of` the choice of the constants.
Constants: `A = 2^J`, `C₇ = 2b₁ log A + 2`, `η = θ(C₇)/4`, `N = κn`, `κ = 1/(16(C+1))`, `ε = c₀δn`, `ζ = e^{-2ε}`, `Φ = Φ_{D1} + const`. Since `A` is a power of `2`, the units `s_t(z,A^{-i})` are read off from the averages of `StD1`(a) with the density `pinA`, and no sum of pins is needed for (5.1).
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter
open PositiveQMetric StrongConfluence
open NonposCharge (Setup intDist)
open ChargeContinuity.Skel
open ChargeContinuity.A1 (InT)
open scoped ENNReal

namespace ChargeContinuity.P2
variable {d : ℕ}

/-- **`StP2`** from `StB7`(a), `StB9`, `StB10`, `StD1` -/
theorem main_of [NeZero d] (hd : 2 ≤ d) (K : NoiseKernel d) (hB7 : StB7 d K) (hB9 : StB9 d K) (hB10 : StB10 d K) (hD1 : StD1 d) : StP2 K := by
  have hd0 : 0 < d := by omega
  obtain ⟨pm, hpm, J, sm, hJ, hsm, hsm', hlev⟩ := levels hB9 hB10 hd
  obtain ⟨p₀, p₁, hp₀, hp₁, hloc⟩ := loc hD1 K
  refine ⟨min p₀ pm, min p₁ pm, lt_min hp₀ hpm, lt_min hp₁ hpm, fun χ D a b β θ R hW φ ρ hρ => ?_⟩
  set q := √(2 * (d : ℝ)) with hq
  have hq0 : 0 ≤ q := Real.sqrt_nonneg _
  have hχ := (hB7 hd χ D hW.fam).1
  have ha := hW.pos
  have hab := hW.le
  have hΛ : ∀ t ∈ Icc a b, |χ t| ≤ |χ a| + q * (b - a) := fun t ht => by
    have h1 := hχ a t ha (hW.pos_of_mem ht)
    rw [abs_of_nonneg (sub_nonneg.2 ht.1)] at h1
    have h2 : q * (t - a) ≤ q * (b - a) := by gcongr; exact ht.2
    linarith [abs_sub_abs_le_abs_sub (χ t) (χ a)]
  obtain ⟨b₁, c₁, hb₁, hc₁, hc₁', hloc⟩ := hloc a b (|χ a| + q * (b - a))
  obtain ⟨C, c, Φ, hC, hc, hΦ, hloc⟩ := hloc χ D β θ R (hW.mono (min_le_left _ _) (min_le_left _ _)) hΛ φ (ρ + 1) (by linarith)
  obtain ⟨cI, hcI, hlev⟩ := hlev χ D a b β θ R (hW.mono (min_le_right _ _) (min_le_right _ _))
  set C₇ : ℝ := 2 * b₁ * Real.log (2 ^ J) + 2 with hC₇
  have hth := P1.th_pos C₇
  obtain ⟨B, hB, hlev⟩ := hlev (P1.th C₇ / 4) (by positivity)
  obtain ⟨C', n₀, hC', hlev⟩ := hlev ρ hρ.le
  have hB0 : 0 < B := lt_of_lt_of_le (by positivity) hB
  set CB := (1 + 4 * B) * (4 * B / P1.th C₇ + 2) with hCB
  have hCB0 : 0 < CB := by positivity
  set K' : ℝ := 1 + |Real.log (3 * C)| + |Real.log CB| with hK'
  have hK1 : 1 ≤ K' := by have := abs_nonneg (Real.log (3 * C)); have := abs_nonneg (Real.log CB); linarith
  set κ : ℝ := 1 / (16 * (C + 1)) with hκ
  have hκ0 : 0 < κ := by positivity
  have hκ1 : (C + 1) * κ = 1 / 16 := by rw [hκ]; field_simp
  have hb0 : 0 < b := ha.trans_le hab
  have hJ0 : (0 : ℝ) < J := by exact_mod_cast hJ
  set c₀ : ℝ := min (min κ (c₁ / (4 * (b + 4)))) (min cI (1 / (2 * J * (q + C)))) with hc₀
  have hqC : 0 < q + C := by linarith
  have hc₀0 : 0 < c₀ := lt_min (lt_min hκ0 (by positivity)) (lt_min hcI (by positivity))
  have hc₀κ : c₀ ≤ κ := (min_le_left _ _).trans (min_le_left _ _)
  have hc₀c : c₀ ≤ c₁ / (4 * (b + 4)) := (min_le_left _ _).trans (min_le_right _ _)
  have hc₀I : c₀ ≤ cI := (min_le_right _ _).trans (min_le_left _ _)
  have hc₀J : c₀ ≤ 1 / (2 * J * (q + C)) := (min_le_right _ _).trans (min_le_right _ _)
  set n₁ : ℕ := max (max 48 n₀) (max ⌈1 / κ⌉₊ ⌈Real.log (4 * B / P1.th C₇ + 1)⌉₊) with hn₁
  refine ⟨max 4 CB, c₀, fun x => Φ x + K', C + C + C' + Real.exp n₁, min 1 (c * κ), le_max_left _ _, hc₀0, hΦ.add (A1.InT.const hK1), by positivity, lt_min one_pos (by positivity), ?_⟩
  intro Ω _ μ S g hg t ht s hs n hts
  have := S.isProbabilityMeasure
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  set c' := min 1 (c * κ) with hc'
  rcases lt_or_ge n n₁ with hlt | hge
  · -- few levels: the bound for the probability is at least `1`
    refine off_of_one_le ?_ _
    have h1 : c' * n ≤ n₁ := by
      calc c' * n ≤ 1 * n := by gcongr; exact min_le_left _ _
        _ ≤ n₁ := by rw [one_mul]; exact_mod_cast hlt.le
    calc (1 : ℝ) ≤ Real.exp n₁ * Real.exp (-(c' * n)) := by rw [← Real.exp_add]; exact Real.one_le_exp (by linarith)
      _ ≤ _ := by gcongr; linarith
  have h48 : 48 ≤ n := ((le_max_left _ _).trans (le_max_left _ _)).trans hge
  have hnn₀ : n₀ ≤ n := ((le_max_right _ _).trans (le_max_left _ _)).trans hge
  have hnκ : 1 / κ ≤ n := (Nat.le_ceil _).trans (by exact_mod_cast ((le_max_left _ _).trans (le_max_right _ _)).trans hge)
  have hnB : Real.log (4 * B / P1.th C₇ + 1) ≤ n := (Nat.le_ceil _).trans (by exact_mod_cast ((le_max_right _ _).trans (le_max_right _ _)).trans hge)
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
  have hN : 1 ≤ κ * n := by rwa [div_le_iff₀ hκ0, mul_comm] at hnκ
  have hts' : |t - s| ≤ cI := ((le_mul_of_one_le_right (abs_nonneg _) hn1).trans hts).trans hc₀I
  have hadm : AllChargeCovariance.IsAdmissible (E := Space d) g μ := by
    rcases PJoin.isFld_of_work hd S hg 1 with h | ⟨-, S', h⟩
    · exact ST.isAdmissible_of_field h
    · rw [h]; exact ST.isAdmissible_X S'
  have hreg := fun r (hr : r ∈ Icc a b) => A7.ae_reg (hW.fam r (hW.pos_of_mem hr)) μ g hadm
  have hoff := (((hloc S g hg t ht (κ * n) hN).and (hloc S g hg s hs (κ * n) hN) (by positivity) (by positivity)).and (hlev S g hg t ht s hs hts' n hnn₀ (by omega)) (by positivity) (by positivity))
  refine (hoff.of_ae (((hreg t ht).and (hreg s hs)).mono fun ω hr h => ?_)).le ?_
  · obtain ⟨⟨h1, h2⟩, h3⟩ := h
    intro P u v V w δ H k₀ hP hPρ hV hδ hδ1 hH hk₀ hdat hu hv hw hlip hL
    have hx1 : 1 ≤ 1 / δ := (one_le_div hδ).2 hδ1
    have h4 := good hd0 hJ hsm hsm' hb₁ hc₁ hc₁' hC hr.1 hr.2 h1 h2 (hW.pos_of_mem hs).le hs.2 (hχ s t (hW.pos_of_mem hs) (hW.pos_of_mem ht)) h48 ?_ ?_ hc₀0 ?_ ?_ ?_ hqC.le (K := K') ?_ hB ?_ ?_ h3
      hP hPρ hδ hδ1 hH hk₀ hdat (hΦ.pos hx1).le (by linarith) hu hv ⟨fun x hx => (hw x hx).1, fun x hx => (hw x hx).2, hlip⟩ hL
    · refine (wdist_anti hV _ _).trans (h4.trans ?_)
      gcongr
      exact le_max_right _ _
    · calc κ * n ≤ (C + 1) * κ * n := by gcongr; exact le_mul_of_one_le_left hκ0.le (by linarith)
        _ ≤ n := by rw [hκ1]; linarith
    · calc C * (κ * n) ≤ (C + 1) * κ * n := by nlinarith [mul_nonneg hκ0.le hn0]
        _ = n / 16 := by rw [hκ1]; ring
    · exact (mul_le_mul_of_nonneg_left hc₀κ (by linarith)).trans hκ1.le
    · rw [le_div_iff₀ (by positivity)] at hc₀c; linarith
    · rw [le_div_iff₀ (by positivity)] at hc₀J
      exact (mul_le_mul_of_nonneg_right hts (by positivity)).trans hc₀J
    · linarith [le_abs_self (Real.log (3 * C)), abs_nonneg (Real.log CB)]
    · exact (Real.log_le_iff_le_exp (by positivity)).1 hnB
    · linarith [le_abs_self (Real.log CB), abs_nonneg (Real.log (3 * C))]
  · have e1 : Real.exp (-(c * (κ * n))) ≤ Real.exp (-(c' * n)) := by
      refine Real.exp_le_exp.2 (neg_le_neg ?_)
      rw [← mul_assoc]; gcongr; exact min_le_right _ _
    have e2 : Real.exp (-(n : ℝ)) ≤ Real.exp (-(c' * n)) := Real.exp_le_exp.2 (neg_le_neg (mul_le_of_le_one_left hn0 (min_le_left _ _)))
    have e3 : 0 ≤ Real.exp n₁ * Real.exp (-(c' * n)) := by positivity
    calc _ ≤ C * Real.exp (-(c' * n)) + C * Real.exp (-(c' * n)) + C' * Real.exp (-(c' * n)) := by gcongr
      _ ≤ _ := by linarith

/-- **`StP2`, Lemma 5.1**: from the statements of `StB7` (only its clause (a)), `StB9`, `StD1`. -/
theorem main [NeZero d] (hd : 2 ≤ d) (K : NoiseKernel d) (hB7 : StB7 d K) (hB9 : StB9 d K) (hD1 : StD1 d) : StP2 K := main_of hd K hB7 hB9 (B10.main K) hD1

end ChargeContinuity.P2
