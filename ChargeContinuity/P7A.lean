import ChargeContinuity.P7Core
import ChargeContinuity.SkelP
import ChargeContinuity.P7Fin

/-!
# `StP7`(a): exact end points, (5.7)

`StP6` with `ε/2`, then `core_work` with the real number `m = n/Λ₆(2/ε)`. The factor `1 + C/m` is absorbed because `m ≥ 2(C₀+1)C/ε`.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory TopologicalSpace Set Filter Topology
open PositiveQMetric StrongConfluence
open NonposCharge (Setup intDist)
open ChargeContinuity.Skel
open scoped Distributions ENNReal NNReal

namespace ChargeContinuity.P7

/-- **`StP7`(a)** -/
theorem main_a {d : ℕ} [NeZero d] {K : NoiseKernel d} (hd : 2 ≤ d) (h7 : StB7 d K) (h9 : StB9 d K) (h10 : StB10 d K) (h1 : StD1 d) (h6 : StP6 K) : StP7a K := by
  obtain ⟨p₀, p₁, hp₀, hp₁, h6⟩ := h6
  obtain ⟨q₀, q₁, hq₀, hq₁, hc⟩ := core_work h7 h9 h10 h1 hd
  refine ⟨min p₀ q₀, min p₁ q₁, lt_min hp₀ hq₀, lt_min hp₁ hq₁, fun χ D a b β θ R hW => ?_⟩
  obtain ⟨pS, MS, b₁, hpS, hpS1, hMS, hb₁, h6⟩ := h6 χ D a b β θ R (hW.mono (min_le_left _ _) (min_le_left _ _))
  refine ⟨pS, MS, b₁, hpS, hpS1, hMS, hb₁, fun φ C₀ hC₀ U w p Pl Kc hU hp => ?_⟩
  obtain ⟨Λ, Φ, C, c, hΛ, hΦ, hC, hc0, h6⟩ := h6 C₀ hC₀ U w p Pl Kc hU hp
  obtain ⟨C', c', Φ', hC', hc', hΦ', hcore⟩ := hc χ D a b β θ R (hW.mono (min_le_right _ _) (min_le_right _ _)) φ U w p Pl Kc hU c hc0
  have h2x : A1.InT fun x => 2 * x := A1.InT.id.const_mul one_le_two
  set Q : ℝ := max 1 (2 * (C₀ + 1) * C') with hQ
  have hQ1 : 1 ≤ Q := le_max_left _ _
  have hΛ2 : A1.InT fun x => Λ (2 * x) := hΛ.comp h2x
  have hΦ2 : A1.InT fun x => Φ (2 * x) := hΦ.comp h2x
  have hprod : A1.InT fun x => Λ (2 * x) * (Q * x) := hΛ2.mul (A1.InT.id.const_mul hQ1)
  refine ⟨fun x => Λ (2 * x), fun x => Φ (2 * x) + Λ (2 * x) * (Q * x) + (Φ' x + 2), C + C', min c c' / 2, hΛ2, (hΦ2.add hprod).add (hΦ'.add (A1.InT.const one_le_two)), by positivity, half_pos (lt_min hc0 hc'), ?_⟩
  intro t ht s hs ε b' hε hε4 hb' hbC hP n hn hts Ω _ μ S g hg
  set c₀ : ℝ := min c c' / 2 with hc₀
  have hc₀0 : 0 < c₀ := half_pos (lt_min hc0 hc')
  have hcc : 2 * c₀ ≤ c := by rw [hc₀]; linarith [min_le_left c c']
  have hcc' : 2 * c₀ ≤ c' := by rw [hc₀]; linarith [min_le_right c c']
  have e1 : 1 ≤ 1 / ε := one_le_one_div hε (by linarith)
  have e2 : 1 / (ε / 2) = 2 * (1 / ε) := by field_simp
  have hL : 0 < Λ (2 * (1 / ε)) := hΛ2.pos e1
  have a1 := hΦ2.pos e1
  have a2 := hprod.pos e1
  have a3 := hΦ'.pos e1
  simp only at a1 a2 a3 hn
  set m : ℝ := n / Λ (2 * (1 / ε)) with hm
  have hmQ : Q * (1 / ε) ≤ m := by rw [hm, le_div_iff₀ hL]; linarith
  have hm0 : 0 < m := lt_of_lt_of_le (by positivity) hmQ
  have h6' := h6 t ht s hs (ε / 2) b' (by positivity) (by linarith) hb' hbC hP n (by rw [e2]; linarith) (hts.trans (by rw [← mul_div_assoc, mul_div_right_comm]; exact mul_le_mul_of_nonneg_right (by linarith) hε.le)) S g hg
  rw [e2] at h6'
  refine ((h6'.and (hcore S g hg s hs m hm0) (by positivity) (by positivity)).mono fun ω ⟨hω, hω'⟩ x hx y hy hxy δ H k₀ hδ hδ1 hH hk hsum hrx hry => ?_).le ?_
  swap
  · obtain ⟨x', -, y', -, hnear, hM⟩ := hω x hx y hy hxy
    have hd1 : 1 ≤ 1 / δ := one_le_one_div hδ hδ1
    have b1 := hΦ2.pos hd1
    have b2 := hprod.pos hd1
    have b3 := hΦ'.pos hd1
    simp only at b1 b2 b3 hsum
    have hcm : c₀ * δ * m ≤ c' * δ * m := by gcongr; linarith
    have h3 := hω' x hx y hy x' y' hnear δ H k₀ hδ hδ1 hH hk (by linarith) hrx hry
    obtain ⟨hr0, hr2, hrb⟩ := coeff_num hC'.le hC₀ hb' hbC hε hε4 hm0 (le_max_right 1 _) hmQ
    refine (h3.trans (by gcongr)).trans (fin_num (a := b' + ε / 2) hr0 (Real.exp_pos (-(c * m))).le (Real.exp_pos _).le hrb (err_num hr2 hc₀0 hcc hcc' hδ hδ1 hm0 (by linarith)) _)
  · have f1 : Real.exp (-(c * m)) ≤ Real.exp (-(c₀ * m)) := by gcongr; linarith
    have f2 : Real.exp (-(c' * m)) ≤ Real.exp (-(c₀ * m)) := by gcongr; linarith
    rw [add_mul]
    gcongr

end ChargeContinuity.P7
