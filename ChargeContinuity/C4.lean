import ChargeContinuity.C4Point
import ChargeContinuity.SkelC

/-!
# `StC4` (Lemma 3.3): near minimizers have little mass in small balls

`main : StB9 d K (all K) → StC4 d`. The Hölder lower bound (`StB2`(b)) is the field `low` of `Dat.Ok`.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology
open PositiveQMetric StrongConfluence
open StrongConfluence.Tkt (Reg)
open NonposCharge (Setup)
open ChargeContinuity.Skel ChargeContinuity.Skel.Sec3
open scoped Distributions ENNReal NNReal

namespace ChargeContinuity.C4
variable {d : ℕ}

/-- **`StC4`, Lemma 3.3**, from `StB9`. -/
theorem main [NeZero d] (hB9 : ∀ K : NoiseKernel d, StB9 d K) : StC4 d := by
  intro hd K
  obtain ⟨pm, hpm, hgood⟩ := many_good (hB9 K) hd
  refine ⟨pm, hpm, fun Y hY hp₀ hp₁ C' hC' => ?_⟩
  have hd0 : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  obtain ⟨J₀, n₀, Cg, Cp, hJ₀, hCg, hCp, hgood⟩ := hgood Y.χ Y.D Y.a Y.b Y.β (6 * √d + C') hY.fam hY.a_pos hY.a_le hY.beta_pos.le hY.beta_lt (by positivity)
  obtain ⟨ch, Ch, hch, hCh, hlow⟩ := hY.low
  obtain ⟨c₁, cw, hc₁, hcw, hnear⟩ := near hY.weight hY.b₁_pos.le hY.lt_pw
  have he : 0 < 1 / (Y.pw - Y.b₁) := one_div_pos.2 (sub_pos.2 hY.lt_pw)
  obtain ⟨η, Cs, hη, hCs, hnum⟩ := numbers he hCh hc₁ hC'
  have hJr : (2 : ℝ) ≤ J₀ := by exact_mod_cast hJ₀
  set c : ℝ := min (1 / 4) (min (ch * η) (1 / (4 * J₀)))
  have hc : 0 < c := by positivity
  have hc4 : c ≤ 1 / 4 := min_le_left _ _
  have hcη : c ≤ ch * η := (min_le_right _ _).trans (min_le_left _ _)
  have hcJ : c ≤ 1 / (4 * J₀) := (min_le_right _ _).trans (min_le_right _ _)
  set C : ℝ := Cs + 32 * J₀ * cw ^ 2 * Cg + 32 * d + 4 * J₀ * (n₀ + 2) + (Ch * Real.exp ch + Cp * Real.exp 1)
  have t1 : 0 ≤ 32 * J₀ * cw ^ 2 * Cg := by positivity
  have t2 : 0 ≤ 4 * (J₀ : ℝ) * (n₀ + 2) := by positivity
  have t3 : 0 ≤ Ch * Real.exp ch + Cp * Real.exp 1 := by positivity
  refine ⟨c, C, hc, by positivity, fun t ht R hR hup m lam hm hlam hlR T hT Ω _ P S k hk => ?_⟩
  have := S.isProbabilityMeasure
  have hS : 0 ≤ Real.log R := Real.log_nonneg hR
  have hkCs : Cs * (Real.log R + 1) ≤ k := le_trans (by gcongr; linarith) hk
  obtain ⟨hn1, hn2⟩ := hnum _ k hS hkCs
  have hkJ : 4 * (J₀ : ℝ) * (n₀ + 2) ≤ k := by
    refine le_trans ?_ hk
    calc _ ≤ C := by linarith
      _ = C * 1 := (mul_one C).symm
      _ ≤ _ := by gcongr; linarith
  set n : ℕ := k / (4 * J₀) with hn
  have hnk : (k : ℝ) < 4 * J₀ * (n + 1) := by exact_mod_cast Nat.lt_mul_div_succ k (show 0 < 4 * J₀ by omega)
  have hn₀ : n₀ + 1 ≤ n := by
    have h1 : 4 * J₀ * (n₀ + 2) ≤ k := by exact_mod_cast hkJ
    exact (Nat.le_succ _).trans ((Nat.le_div_iff_mul_le (by omega)).2 (by rw [mul_comm]; exact h1))
  have hn0 : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
  have hk0 : (0 : ℝ) < k := lt_of_lt_of_le (by positivity) hkJ
  have hdat : IsSimData K Y.χ Y.D Y.β (Icc Y.a Y.b) {t} 1 R pm pm :=
    ⟨countable_singleton t, singleton_subset_iff.2 ht, one_pos, le_rfl, hR, Low.mono (hY.unit.low t ht) Subset.rfl le_rfl hp₀, Up.mono hup Subset.rfl le_rfl hp₁⟩
  have ev1 := hgood t R hdat S n (by omega)
  have ev2 := hlow t ht S ⌊η * k⌋₊
  have ev3 := A7.ae_reg (hY.fam t (hY.a_pos.trans_le ht.1)) P S.Hfine (ST.isAdmissible_X S)
  have hprob : Cp * Real.exp (-n) + Ch * Real.exp (-(ch * (⌊η * k⌋₊ : ℝ))) ≤ C * Real.exp (-(c * k)) := by
    have h1 : Real.exp (-n : ℝ) ≤ Real.exp 1 * Real.exp (-(c * k)) := by
      rw [← Real.exp_add]
      refine Real.exp_le_exp.2 ?_
      have h2 : c * k ≤ 1 / (4 * J₀) * k := mul_le_mul_of_nonneg_right hcJ hk0.le
      have h3 : 1 / (4 * (J₀ : ℝ)) * k ≤ n + 1 := by rw [one_div_mul_eq_div, div_le_iff₀ (by positivity)]; linarith
      linarith
    have h4 : Real.exp (-(ch * (⌊η * k⌋₊ : ℝ))) ≤ Real.exp ch * Real.exp (-(c * k)) := by
      rw [← Real.exp_add]
      refine Real.exp_le_exp.2 ?_
      have h2 : c * k ≤ ch * η * k := mul_le_mul_of_nonneg_right hcη hk0.le
      have h3 := mul_le_mul_of_nonneg_left (Nat.lt_floor_add_one (η * k)).le hch.le
      linarith
    calc _ ≤ Cp * (Real.exp 1 * Real.exp (-(c * k))) + Ch * (Real.exp ch * Real.exp (-(c * k))) := by gcongr
      _ = (Ch * Real.exp ch + Cp * Real.exp 1) * Real.exp (-(c * k)) := by ring
      _ ≤ _ := by gcongr; linarith
  refine ((ev1.and ev2 (by positivity) (by positivity)).of_ae ?_).le hprob
  filter_upwards [ev3] with ω hD ⟨h1, h2⟩ hg ζ hζ G hG hobj x
  refine ball_bound (Q := Y.par t lam m T) (x := stX S ω) hD hY.weight hlam hm hT hg hJ₀ hC' hCg hcw (by linarith) hc4 (by linarith) (by linarith) (by omega) hn1 hn2 (fun G hG hmass hpl => ?_) h1 hζ hG hobj x
  refine hnear _ _ _ hD (Real.exp_pos _) (Real.exp_le_one_iff.2 (neg_nonpos.2 (by positivity))) (A6.LowB.mono h2 Metric.ball_subset_closedBall) (by positivity) G hG (hmass.trans (ENNReal.ofReal_le_ofReal ?_)) hpl
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (show lam * m / 2 ≤ Real.log R / 2 by linarith)) zero_le_two

end ChargeContinuity.C4
