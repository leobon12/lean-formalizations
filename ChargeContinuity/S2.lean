import ChargeContinuity.SkelSJoin8
import ChargeContinuity.SkelB2
import ChargeContinuity.S2Det

/-!
# Increments on regular points (paper, page 39)

`main : Skel.StS2 d` from the statements of `StD1`, `StP7`(a) (`StP7a`), `StR9`, and the first clause of `StB7` (`StB7`: `χ` is bounded on `[a,b]`, which `StD1` asks for).
`ε = 1/(Bx)`, `x = 1/u`, `k = n/Λ(Bx)`, `N = k/(2C₁)`. All regularity data are absorbed in the number `B` and the factor `c`, because `StP7`(a) and `StD1` have one event for all data. The numbers `n`, `k` are those of `StS1` (`S1.choice`).
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory TopologicalSpace Set Filter Topology
open PositiveQMetric StrongConfluence
open NonposCharge (Setup)
open scoped Distributions ENNReal NNReal

namespace ChargeContinuity.S2
open ChargeContinuity.Skel

variable {d : ℕ} [NeZero d]

/-- `StB7`(a): the exponent is bounded on `[a,b]` -/
theorem chi_bound (hd : 2 ≤ d) {K : NoiseKernel d} (hB7 : StB7 d K) {χ : ℝ → ℝ} {D : ℝ → Distr d → LSCMetric (Space d)} {a b β θ R p₀ p₁ : ℝ} (hW : IsWork K χ D a b β θ R p₀ p₁) :
    ∀ t ∈ Icc a b, |χ t| ≤ |χ a| + √(2 * d) * (b - a) := fun t ht => by
  have h3 := (hB7 hd χ D hW.fam).1 a t hW.pos (hW.pos_of_mem ht)
  rw [abs_of_nonneg (sub_nonneg.2 ht.1)] at h3
  have h4 : √(2 * (d : ℝ)) * (t - a) ≤ √(2 * d) * (b - a) := mul_le_mul_of_nonneg_left (by linarith [ht.2]) (Real.sqrt_nonneg _)
  linarith [abs_sub_abs_le_abs_sub (χ t) (χ a)]

/-- the cost bound of `StD1` with `N = k/(2C₁)` is at most `e^k` -/
theorem cost_num {W C₁ G Φ₁ k : ℝ} (hW : 1 ≤ W) (hC₁ : 0 < C₁) (h : 2 * (Real.log W + C₁ * G + Φ₁) ≤ k) :
    W * Real.exp (C₁ * (k / (2 * C₁) + G) + Φ₁) ≤ Real.exp k := by
  have hW0 : 0 < W := by linarith
  have h1 : C₁ * (k / (2 * C₁) + G) = k / 2 + C₁ * G := by field_simp
  rw [h1]
  nth_rw 1 [← Real.exp_log hW0]
  rw [← Real.exp_add]
  exact Real.exp_le_exp.2 (by linarith)

/-- **`StS2`, increments on regular points** -/
theorem main (hd : 2 ≤ d) (hB7 : ∀ K : NoiseKernel d, StB7 d K) (hD1 : StD1 d) (hP7 : ∀ K : NoiseKernel d, StP7a K) (hR9 : StR9 d) : StS2 d := by
  intro K
  obtain ⟨p₀, p₁, hp₀, hp₁, H⟩ := SkelS.p7_both hP7 hR9 K
  obtain ⟨q₀, q₁, hq₀, hq₁, HD⟩ := hD1 K
  refine ⟨min p₀ q₀, min p₁ q₁, lt_min hp₀ hq₀, lt_min hp₁ hq₁, fun χ a b => ?_⟩
  obtain ⟨b₀, H⟩ := H χ a b
  refine ⟨b₀, fun D β θ R hW wB Pw pw η hcal hcb φ _ => ?_⟩
  obtain ⟨b₁, -, H⟩ := H D β θ R (hW.mono (min_le_left _ _) (min_le_left _ _)) wB Pw pw η hcal hcb φ
  obtain ⟨bD, cD, -, -, -, HD⟩ := HD a b (|χ a| + √(2 * d) * (b - a))
  refine ⟨b₁ + 1, fun p hp z₀ R₀ w Pl hw z r hr q δ' H' k' hδ' => ?_⟩
  obtain ⟨w₀, W, hw₀, hW1, htube, hwW⟩ := exists_tube hw hr
  have hW0 : 0 < W := by linarith
  obtain ⟨C₁, c₁, Φ₁, hC₁, hc₁, hΦ₁, HD⟩ := HD χ D β θ R (hW.mono (min_le_right _ _) (min_le_right _ _)) (chi_bound hd (hB7 K) hW) .sph φ (‖z‖ + |r| + 1) (2 * |r|) w₀ (by positivity) (by positivity) hw₀
  obtain ⟨Λ, Φ, Φ', C, c₀, hΛ, hΦ, hΦ', hC, hc₀, H⟩ := H (Metric.ball z₀ R₀) w p Pl (Metric.closedBall z r) ⟨Or.inl ⟨z₀, R₀, hw.pos, rfl⟩, hw.weight, isCompact_closedBall _ _, hr.trans hw.subset⟩ (by linarith)
  -- the regularity data
  set δ := min δ' 1 with hδdef
  have hδ : 0 < δ := lt_min hδ' one_pos
  have hδ1 : δ ≤ 1 := min_le_right _ _
  set Hp := max H' 0 with hHp
  have hHp0 : 0 ≤ Hp := le_max_right _ _
  set kp := max k' 0 with hkp
  have hkp0 : 0 ≤ kp := le_max_right _ _
  -- the cost of all pairs, one parameter
  have cost : ∀ {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} (S : Setup K P), ∀ t ∈ parI χ (Icc a b) q, ∀ N : ℝ, 1 ≤ N → Off P (C₁ * Real.exp (-(c₁ * N))) fun ω =>
      ∀ x ∈ Reg φ (S.h ω) q δ' H' k' (Metric.closedBall z r), ∀ y ∈ Reg φ (S.h ω) q δ' H' k' (Metric.closedBall z r),
        Mloc D w (Metric.ball z₀ R₀) (S.h ω) t x y ≤ ENNReal.ofReal (W * Real.exp (C₁ * (N + (kp + Hp)) + Φ₁ (1 / δ))) := fun S t ht N hN =>
    (HD S t ht.1 N hN).mono fun ω h x hx y hy => by
      have := cost_le hW0 htube hwW h hδ' ht.2 hx hy
      rwa [add_assoc N] at this
  -- the numbers
  set G := Real.log W + C₁ * (kp + Hp) + Φ₁ (1 / δ) with hG
  have hΦδ : 1 ≤ Φ (1 / δ) := hΦ.one_le _ ((one_le_div hδ).2 hδ1)
  have hΦ₁δ : 1 ≤ Φ₁ (1 / δ) := hΦ₁.one_le _ ((one_le_div hδ).2 hδ1)
  have hG0 : 0 ≤ G := by have := Real.log_nonneg hW1; positivity
  set B : ℝ := 8 + (Hp + kp + Φ (1 / δ)) + 2 * G + 2 * C₁ with hB
  have hB8 : 8 ≤ B := by rw [hB]; linarith
  have hB1 : 1 ≤ B := by linarith
  set c := min (min (c₀ * δ) (c₁ / (2 * C₁))) 1 with hcdef
  have hc : 0 < c := lt_min (lt_min (by positivity) (by positivity)) one_pos
  have hc1 : c ≤ 1 := min_le_right _ _
  have hcδ : c ≤ c₀ * δ := (min_le_left _ _).trans (min_le_left _ _)
  have hcD : c ≤ c₁ / (2 * C₁) := (min_le_left _ _).trans (min_le_right _ _)
  have hcc : c ≤ c₀ := hcδ.trans (mul_le_of_le_one_right hc₀.le hδ1)
  set A₀ : ℝ := 2 * B ^ 2 / c ^ 2 with hA₀
  have hA₀p : 0 < A₀ := by positivity
  obtain ⟨Θ, hΨ, hΘ⟩ := S1.exists_growth hΛ hΦ hΦ' (A := A₀ + 2 * (C + C₁) + 1) (by linarith) hB1
  refine ⟨_, hΨ, fun {Ω _ P} S => ⟨fun u hu hu4 s hsI t htI hne hst => ?_, fun t ht => ?_⟩⟩
  · set x : ℝ := 1 / u with hx
    have hx1 : 1 ≤ x := by rw [hx, le_div_iff₀ hu]; linarith
    have hx4 : 4 < x := by rw [hx, lt_div_iff₀ hu]; linarith
    obtain ⟨hΘ1, hΛ1, hΛΘ, hΦΘ, hΦ'Θ⟩ := hΘ x hx1
    have hxx : 1 ≤ x * x := one_le_mul_of_one_le_of_one_le hx1 hx1
    have hX : 1 ≤ x * x * Θ x := one_le_mul_of_one_le_of_one_le hxx hΘ1
    have hΘX : Θ x ≤ x * x * Θ x := le_mul_of_one_le_left (by linarith) hxx
    set X := x * x * Θ x with hXdef
    set Ψ := (A₀ + 2 * (C + C₁) + 1) * X with hΨdef
    have hA₀Ψ : A₀ * X ≤ Ψ := by rw [hΨdef]; gcongr; linarith
    have hXΨ : X ≤ Ψ := le_mul_of_one_le_left (by linarith) (by linarith)
    have hCΨ : 2 * (C + C₁) ≤ Ψ := (by linarith : 2 * (C + C₁) ≤ (A₀ + 2 * (C + C₁) + 1) * 1).trans (by rw [hΨdef]; gcongr)
    have hΨ0 : 0 < Ψ := by linarith
    set τ : ℝ := |s - t| with hτ
    have hτ0 : 0 < τ := abs_pos.2 (sub_ne_zero.2 hne)
    have hΨτ : Ψ ≤ 1 / τ := (le_one_div hτ0 hΨ0).1 hst
    obtain ⟨n, hn, hnτ, hk, hkΨ⟩ := S1.choice hc hc1 hB1 hx1 hτ0 hΛ1 hΛΘ (hA₀Ψ.trans hΨτ)
    have hBx : B ≤ B * x := le_mul_of_one_le_right (by linarith) hx1
    have hy1 : 4 < B * x := by linarith
    set ε : ℝ := 1 / (B * x) with hε
    have hε0 : 0 < ε := by positivity
    have hε4 : ε < 1 / 4 := one_div_lt_one_div_of_lt (by norm_num) hy1
    have hε1 : 1 / ε = B * x := by rw [hε, one_div_one_div]
    set k : ℝ := n / Λ (B * x) with hkdef
    have hk0 : 0 ≤ k := by positivity
    have hkB : B ≤ k := (hBx.trans hk).trans (mul_le_of_le_one_left hk0 hc1)
    have hkδ : B * x ≤ c₀ * δ * k := hk.trans (by gcongr)
    -- the error
    have hηε : Real.exp (-(c₀ * δ * k)) ≤ ε := by
      rw [Real.exp_neg, ← one_div]
      exact one_div_le_one_div_of_le (by linarith) (by linarith [Real.add_one_le_exp (c₀ * δ * k)])
    have hεu : 2 * ε + Real.exp (-(c₀ * δ * k)) ≤ u := by
      have h1 : ε ≤ 1 / (8 * x) := one_div_le_one_div_of_le (by positivity) (by gcongr)
      have h2 : 1 / (8 * x) = u / 8 := by rw [hx]; field_simp
      linarith
    -- the costs, at both parameters
    have hN1 : 1 ≤ k / (2 * C₁) := (one_le_div (by positivity)).2 (by linarith)
    have hcost : W * Real.exp (C₁ * (k / (2 * C₁) + (kp + Hp)) + Φ₁ (1 / δ)) ≤ Real.exp k := cost_num hW1 hC₁ (by linarith)
    have dirC : ∀ t' ∈ parI χ (Icc a b) q, Off P (C₁ * Real.exp (-(c * k))) fun ω => ∀ x ∈ Reg φ (S.h ω) q δ' H' k' (Metric.closedBall z r), ∀ y ∈ Reg φ (S.h ω) q δ' H' k' (Metric.closedBall z r),
        Mloc D w (Metric.ball z₀ R₀) (S.h ω) t' x y ≤ ENNReal.ofReal (Real.exp k) := fun t' ht' => by
      refine ((cost S t' ht' _ hN1).mono fun ω h x hx y hy => (h x hx y hy).trans (ENNReal.ofReal_le_ofReal hcost)).le ?_
      have h1 : c * k ≤ c₁ * (k / (2 * C₁)) := by
        calc c * k ≤ c₁ / (2 * C₁) * k := by gcongr
          _ = _ := by ring
      gcongr
    -- one direction, for both ordered pairs
    have dir : ∀ t' ∈ parI χ (Icc a b) q, ∀ s' ∈ parI χ (Icc a b) q, |t' - s'| = τ → Off P (C * Real.exp (-(c * k)) + C₁ * Real.exp (-(c * k))) fun ω =>
        ∀ x ∈ Reg φ (S.h ω) q δ' H' k' (Metric.closedBall z r), ∀ y ∈ Reg φ (S.h ω) q δ' H' k' (Metric.closedBall z r),
          Mloc D w (Metric.ball z₀ R₀) (S.h ω) s' x y ≤ ENNReal.ofReal (1 + ε + ε) * Mloc D w (Metric.ball z₀ R₀) (S.h ω) t' x y + ENNReal.ofReal (Real.exp (-(c₀ * δ * k))) := by
      intro t' ht' s' hs' hd'
      have h1 := H t' ht'.1 s' hs'.1 ε hε0 hε4 (by rw [hd', hε1]; exact (le_one_div hτ0 (by linarith [hΦ'.one_le (B * x) (by linarith)])).2 (by linarith))
        n (by rw [hε1]; linarith) (by rw [hd']; exact hnτ.trans (by gcongr)) S
      rw [hε1, ← hkdef] at h1
      have h1' : Off P (C * Real.exp (-(c * k))) _ := h1.le (by gcongr)
      refine (h1'.and (dirC t' ht') (by positivity) (by positivity)).mono fun ω h2 x hx y hy => ?_
      exact h2.1 x hx.1 y hy.1 (h2.2 x hx y hy) δ Hp kp hδ hδ1 hHp0 hkp0 (by linarith) (regPt hx hs'.2) (regPt hy hs'.2)
    have hp0 : 0 ≤ C * Real.exp (-(c * k)) + C₁ * Real.exp (-(c * k)) := by positivity
    have both := (dir s hsI t htI rfl).and (dir t htI s hsI (abs_sub_comm t s)) hp0 hp0
    refine (measure_mono fun ω hω => ?_).trans (both.trans (ENNReal.ofReal_le_ofReal ?_))
    · rintro ⟨h1, h2⟩
      refine absurd (show ENNReal.ofReal u < _ from hω) (not_lt.2 ?_)
      exact iSup₂_le fun x hx => iSup₂_le fun y hy => ldist_le hε0.le (Real.exp_pos _).le hεu (h2 x hx y hy) (h1 x hx y hy)
    · have h1 : 1 / (Ψ * τ) ≤ c * k := (one_div_le_one_div_of_le (by positivity) (by gcongr)).trans hkΨ
      calc C * Real.exp (-(c * k)) + C₁ * Real.exp (-(c * k)) + (C * Real.exp (-(c * k)) + C₁ * Real.exp (-(c * k))) = 2 * (C + C₁) * Real.exp (-(c * k)) := by ring
        _ ≤ Ψ * Real.exp (-(1 / (Ψ * τ))) := by gcongr
  · -- one parameter: a bound for all pairs, almost surely
    have hlim : Tendsto (fun N : ℕ => ENNReal.ofReal (C₁ * Real.exp (-(c₁ * N)))) atTop (𝓝 0) := by
      have h1 : Tendsto (fun N : ℕ => C₁ * Real.exp (-(c₁ * N))) atTop (𝓝 (C₁ * 0)) :=
        (Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_natCast_atTop_atTop.const_mul_atTop hc₁)).const_mul C₁
      rw [mul_zero] at h1
      simpa using ENNReal.tendsto_ofReal h1
    refine le_antisymm (ge_of_tendsto hlim ?_) zero_le
    filter_upwards [eventually_ge_atTop 1] with N hN
    exact (cost S t ht N (by exact_mod_cast hN)).mono fun ω h => ⟨_, h⟩

end ChargeContinuity.S2
