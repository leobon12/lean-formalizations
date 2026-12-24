import ChargeContinuity.D3Evt
import ChargeContinuity.D3Tube
import ChargeContinuity.A4Pin
import ChargeContinuity.B3
import ChargeContinuity.B5Main
import ChargeContinuity.B6Main
import ChargeContinuity.B7

/-!
# Routes in cones and tubes, Remark 4.2

`main : 2 ≤ d → StD1 d → StD2 d → StD3 d`. One event: `join`, `avg` of `StD1` and both clauses of `StD2` in the region `B̄(0,ρ+2)`, and `D_t` locally regular (almost surely, `StA7`). `c₁ = c₁(D1) δ_*/4`. The bound `Λ` of `|χ|` on `[a,b]`, which `StD1` needs, is from `StB7`(a).
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory TopologicalSpace Set Filter Topology
open PositiveQMetric StrongConfluence
open NonposCharge (Setup intDist)
open AllChargeCovariance (IsAdmissible)
open ChargeContinuity.Skel
open scoped Distributions ENNReal NNReal

namespace ChargeContinuity.D3
open A1 (InT)

variable {d : ℕ} [NeZero d] {K : NoiseKernel d}

/-- the working fields are admissible -/
theorem isAdmissible_nf (hd : 2 ≤ d) {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} (S : Setup K P) (ν : Nm d) : IsAdmissible (E := Space d) (nf S ν) P := by
  have h : IsAdmissible (E := Space d) S.h P := ST.isAdmissible_of_field (A2.isSpherePinnedField_h hd S).field
  cases ν with
  | sph => exact h
  | pin η => exact A4.isAdmissible_pinF η 0 one_pos h

/-- a bound of `|χ|` on `[a,b]`, from `StB7`(a) -/
theorem chi_bound (hd : 2 ≤ d) {χ : ℝ → ℝ} {D : ℝ → Distr d → LSCMetric (Space d)} (hD : IsFam K χ D) {a b : ℝ} (ha : 0 < a) : ∀ t ∈ Icc a b, |χ t| ≤ |χ a| + √(2 * d) * (b - a) := fun t ht => by
  have h7 : StB7 d K := B7.main (B5.main (B3.main K)) (B6.main (B5.main (B3.main K)))
  have h3 := (h7 hd χ D hD).1 a t ha (ha.trans_le ht.1)
  rw [abs_of_nonneg (sub_nonneg.2 ht.1)] at h3
  have h4 : √(2 * (d : ℝ)) * (t - a) ≤ √(2 * d) * (b - a) := mul_le_mul_of_nonneg_left (by linarith [ht.2]) (Real.sqrt_nonneg _)
  linarith [abs_sub_abs_le_abs_sub (χ t) (χ a)]

/-- **`StD3`, Remark 4.2**, from the statements of `StD1` and `StD2` -/
theorem main (hd : 2 ≤ d) (hD1 : StD1 d) (hD2 : StD2 d) : StD3 d := by
  intro K
  obtain ⟨p₀, p₁, hp₀, hp₁, h1⟩ := hD1 K
  obtain ⟨p₀', p₁', hp₀', hp₁', h2⟩ := hD2 K
  refine ⟨min p₀ p₀', min p₁ p₁', lt_min hp₀ hp₀', lt_min hp₁ hp₁', fun χ D a b β θ R hW => ?_⟩
  have ha := hW.pos
  have hab := hW.le
  have hb : 0 < b := ha.trans_le hab
  set Λ : ℝ := |χ a| + √(2 * d) * (b - a) with hΛ
  have hΛ0 : 0 ≤ Λ := add_nonneg (abs_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (sub_nonneg.2 hab))
  have hχ : ∀ t ∈ Icc a b, |χ t| ≤ Λ := chi_bound hd hW.fam ha
  obtain ⟨b₁, c₁, -, hc₁, hc₁1, h1⟩ := h1 a b Λ
  obtain ⟨δs, c₂, hδs, hδs1, hc₂, h2⟩ := h2 χ D a b β θ R (hW.mono (min_le_right _ _) (min_le_right _ _))
  have hcs : c₁ * δs / 4 ≤ 1 / 4 := by gcongr; exact (mul_le_of_le_one_left hδs.le hc₁1).trans hδs1.le
  have hcs0 : 0 < c₁ * δs / 4 := by positivity
  refine ⟨c₁ * δs / 4, hcs0, by linarith, fun ν φ ρ hρ => ?_⟩
  obtain ⟨C₁, e₁, Φ₁, hC₁, he₁, hΦ₁, h1⟩ := h1 χ D β θ R (hW.mono (min_le_left _ _) (min_le_left _ _)) hχ ν φ (ρ + 2) 0 1 (by linarith) le_rfl one_pos
  obtain ⟨C₂, e₂, Φ₂, hC₂, he₂, hΦ₂, h2⟩ := h2 ν φ (ρ + 2) (by linarith)
  set qb : ℝ := Λ / a with hqb
  have hqb0 : 0 ≤ qb := by positivity
  have hA := phiA_inT (cs := c₁ * δs / 4) hb.le hC₁.le hC₂.le hcs0 (by linarith) hδs hδs1.le hΦ₁ hΦ₂
  have hB := phiB_inT (G := C₁ + qb + 2) hb.le hC₁.le hC₂.le hδs hδs1.le (by linarith) hΦ₁ hΦ₂
  refine ⟨C₁ * (1 + C₂) + C₂, min e₁ e₂, fun X => PhiA b C₁ C₂ (c₁ * δs / 4) δs Φ₁ Φ₂ X + PhiB b C₁ C₂ δs (C₁ + qb + 2) Φ₁ Φ₂ X, by positivity, lt_min he₁ he₂, hA.add hB, fun {Ω _ P} S t ht N hN => ?_⟩
  have := S.isProbabilityMeasure
  have ht0 : 0 < t := ha.trans_le ht.1
  have hN0 : 0 ≤ N := by linarith
  refine (((h1 S t ht N hN).and (h2 S t ht N hN) (by positivity) (by positivity)).le ?_).of_ae ?_
  · have f1 : Real.exp (-(e₁ * N)) ≤ Real.exp (-(min e₁ e₂ * N)) := Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_right (min_le_left _ _) hN0))
    have f2 : Real.exp (-(e₂ * N)) ≤ Real.exp (-(min e₁ e₂ * N)) := Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_right (min_le_right _ _) hN0))
    calc _ ≤ C₁ * Real.exp (-(min e₁ e₂ * N)) + C₂ * Real.exp (-(min e₁ e₂ * N)) := by gcongr
      _ = (C₁ + C₂) * Real.exp (-(min e₁ e₂ * N)) := by ring
      _ ≤ _ := by gcongr; nlinarith [mul_pos hC₁ hC₂]
  · filter_upwards [A7.ae_reg (hW.fam t ht0) P (nf S ν) (isAdmissible_nf hd S ν)] with ω hreg ⟨hL, hP1, hP2⟩
    have hlev : ∀ (y : Space d) (k : ℕ), LevFn y k fun z => z 0 := fun y k => Or.inl ⟨0, rfl⟩
    have hq : |chg χ t| ≤ qb := by
      rw [chg, abs_div, abs_of_pos ht0]; exact div_le_div₀ hΛ0 (hχ t ht) ha ht.1
    have p1 : Pts1 φ (nf S ν ω) (chg χ t) (ρ + 2) δs N C₂ Φ₂ := fun k hk y hy => by
      obtain ⟨v, hv, hv'⟩ := exists_of_bad (hP1 1 one_pos le_rfl k (by rwa [one_div_one]) y hy _ (hlev y k))
      exact ⟨v, hv, fun l => by simpa only [one_mul] using hv' l t ht (by rw [sub_self, abs_zero]; exact hc₂.le)⟩
    have p2 : Pts2 φ (nf S ν ω) (chg χ t) (ρ + 2) δs N C₂ Φ₂ := fun δ H k₀ C₀ hδ hδ1 hk₀ hC₀ k hk x hx hr y hy hyx =>
      exists_of_bad (hP2 δ H k₀ C₀ hδ hδ1 hk₀ hC₀ k hk x hx hr y hy hyx _ (hlev y k))
    refine ⟨fun δ H k₀ κ hδ hδ1 hk₀ hκ0 hκ x hx hr e he => ?_, fun δ H k₀ L w₀ hδ hδ1 hk₀ hL0 hw₀ σ hσ hσρ hr0 hr1 => ?_⟩
    · exact part_a hreg ht0 ht.2 hc₁ hc₁1 hδs hδs1.le hC₁ hC₂ hΦ₁ hΦ₂ hN hL p2 le_rfl (fun X hX => le_add_of_nonneg_right (hB.pos hX).le) hδ hδ1 hk₀ hκ0 hκ hx hr he
    · refine (part_b ht0 ht.2 hc₁ hδs hδs1.le hC₁ hC₂ hΦ₁ hΦ₂ hN hq hL p1 hδ hδ1 hk₀ hL0 hw₀ hσ hσρ hr0 hr1).trans (ENNReal.ofReal_le_ofReal (le_add_of_nonneg_left (hA.pos ?_).le))
      have q1 : 0 < 1 / δ := by positivity
      have q2 : 0 < 1 / w₀ := by positivity
      linarith [abs_nonneg H]

end ChargeContinuity.D3
