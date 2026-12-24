import AllChargeCovariance.CerNoise
import AllChargeCovariance.CerLabel
import NonposCharge.Proofs.S14Sys
import NonposCharge.Proofs.S10Sys

/-!
# From the unit certificate to a scale family

For a strong metric `X` with charge of any sign, the law of `(W, D̄, D̄)` is a scale family in the sense of `NonposCharge`, if the label `(0,0)` is certified with probability close to `1`.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology TopologicalSpace
open PositiveQMetric PositiveQMetric.S01 HigherDimLQGMetric
open HigherDimLFPP.DGZ (cbox obox latPt)
open NonposCharge NonposCharge.Proofs
open scoped NNReal ENNReal

namespace AllChargeCovariance.Cer
open NonposCharge.Proofs.Sys14 S10Loc S10Lim S10Can S10Scl S10Lcl

variable {d : ℕ} [NeZero d] {K : NoiseKernel d} {ξ : ℝ} {X : Distribution d → LSCMetric (Space d)}
  {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {S : Setup K P} {B : Noise d → ExtMetric (Space d)}

/-- `lev S` as levels of the setup on the space of noises. -/
theorem levels_setup₀ (S : Setup K P) (w : Noise d) : (setup₀ S).levels w = fun i => (lev S w i : Space d → ℝ) := by
  funext i x; simp [lev, Setup.levels]

/-- **(S6)** for `(D̄, D̄)`. -/
theorem bounds_self (hd : 3 ≤ d) (hξ : 0 < ξ) (hX : IsStrongExpMetric ξ (charge K ξ) X) (hB : IsBar S X B) :
    ∃ Cs : ℝ, 0 < Cs ∧ ∀ K' : ℝ, 1 ≤ K' → ∃ C : ℝ, 0 < C ∧ ∀ b J : ℕ, 1 ≤ J →
      noiseLaw S {w | ¬ ∀ l : ℕ, J ≤ l → FieldReg ξ (Cs * √K') (labelEta (fun i => (lev S w i : Space d → ℝ)) 0 b) l ∧
        ∀ x ∈ cbox (0 : Space d) 16, ∀ y, y ∉ obox x ((2 : ℝ) ^ (2 - (l : ℝ))) →
          ENNReal.ofReal (C⁻¹ * uFun ξ (charge K ξ) (labelEta (fun i => (lev S w i : Space d → ℝ)) 0 b) l x) ≤
              labelMet ξ (fun j => twoPow (chi K ξ * j)) (fun i => (lev S w i : Space d → ℝ)) (B w) 0 b (x, y) ∧
            ENNReal.ofReal (C⁻¹ * uFun ξ (charge K ξ) (labelEta (fun i => (lev S w i : Space d → ℝ)) 0 b) l x) ≤
              labelMet ξ (fun j => twoPow (chi K ξ * j)) (fun i => (lev S w i : Space d → ℝ)) (B w) 0 b (x, y)} ≤ ENNReal.ofReal (C * (2 : ℝ) ^ (-(K' * J))) := by
  obtain ⟨Cs, hCs, h⟩ := fieldReg_tail hd K hξ
  refine ⟨Cs, hCs, fun K' hK' => ?_⟩
  obtain ⟨C₁, hC₁, h1⟩ := h K' hK'
  obtain ⟨C₂, hC₂, h2⟩ := tail_noise hd hξ hX hB (zero_le_one.trans hK')
  refine ⟨C₁ + C₂ + 1, by positivity, fun b J hJ => ?_⟩
  have h3 := (measure_union_le (μ := noiseLaw S) _ _).trans (add_le_add (h1 (setup₀ S) 0 b J hJ) (h2 b J))
  have hp : 0 < (2 : ℝ) ^ (-(K' * J)) := Real.rpow_pos_of_pos two_pos _
  rw [← ENNReal.ofReal_add (by positivity) (by positivity), ← add_mul] at h3
  refine (measure_mono fun w hw => ?_).trans (h3.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (by linarith) hp.le)))
  by_contra hno
  rw [mem_union, not_or] at hno
  have g1 := not_not.1 hno.1
  have g2 := not_not.1 hno.2
  rw [levels_setup₀] at g1
  have i2 : (C₁ + C₂ + 1)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
  refine hw fun l hl => ⟨g1 l hl, fun x hx y hy => ?_⟩
  have key := (ENNReal.ofReal_le_ofReal (mul_le_of_le_one_left (uFun_nonneg ξ (charge K ξ) (labelEta (fun i => (lev S w i : Space d → ℝ)) 0 b) l x) i2)).trans
    (lower_det hξ (q := charge K ξ) rfl (hB.regular w) (lev S w) (g1 l hl).2.1 (g2 l hl) hx hy)
  exact ⟨key, key⟩

/-- The certificate at every label `(z,b)`, from the one at `(0,0)`. -/
theorem cert_label (hd : 3 ≤ d) (hξ : 0 < ξ) (hX : IsStrongExpMetric ξ (charge K ξ) X) (hU : UnitCertificate K ξ X) {p₀ : ℝ} (hp₀ : 0 < p₀) :
    ∃ L : ℕ, ∀ {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} (S : Setup K P) (z : Space d) (b : ℕ),
      P {ω | ¬ LabelCertified ξ (charge K ξ) (kapX K ξ) (kapX K ξ) (S.levels ω) (S.barMet X ω) (S.barMet X ω) L ⊤ z b} ≤ ENNReal.ofReal p₀ := by
  obtain ⟨L, hL⟩ := hU (p₀ / 2) (half_pos hp₀)
  obtain ⟨c, C, hc, hC, hcrs⟩ := Proofs.coarse_field_at_label hd K
  have ht : Tendsto (fun v : ℝ => C * Real.exp (-c * v ^ 2)) atTop (𝓝 0) := by
    have h := (Real.tendsto_exp_atBot.comp ((tendsto_pow_atTop (two_ne_zero)).const_mul_atTop_of_neg (neg_lt_zero.2 hc) : Tendsto (fun v : ℝ => -c * v ^ 2) atTop atBot)).const_mul C
    simpa using h
  obtain ⟨M, hM, hMt⟩ := ((eventually_ge_atTop (0 : ℝ)).and (ht.eventually (eventually_lt_nhds (half_pos hp₀)))).exists
  obtain ⟨C', -, hst⟩ := Proofs.certificate_stable hd hξ (charge K ξ)
  obtain ⟨L', hL'⟩ := exists_nat_ge (C' * 1 ^ 2 * Real.exp (2 * ξ * M) * (L + M + 1))
  refine ⟨L', fun {Ω _ P} S z b => ?_⟩
  have := S.isProbabilityMeasure
  obtain ⟨S', hS'⟩ := label_eq hd hξ hX S z b
  have h3 := (measure_union_le (μ := P) _ _).trans (add_le_add (hL S') ((((hcrs S).1 z b).2 M hM).trans (ENNReal.ofReal_le_ofReal hMt.le)))
  rw [← ENNReal.ofReal_add (half_pos hp₀).le (half_pos hp₀).le, add_halves] at h3
  refine (measure_mono_ae ?_).trans h3
  filter_upwards [hS', ae_isLocallyRegular_barMet hd hξ hX S'] with ω h1 h2 hw
  by_contra hno
  rw [mem_union, not_or] at hno
  have g1 : LabelCertified _ _ _ _ _ _ _ _ _ _ _ := not_not.1 hno.1
  have g2 := not_not.1 hno.2
  have e0 : (S'.levels ω 0 0 : ℝ) = 0 := by simpa [Setup.levels] using S'.band_self 0 0 ω
  have e1 : labelEta (S'.levels ω) 0 0 = S'.levels ω := by
    funext l x; simp only [labelEta, e0, CharP.cast_eq_zero, neg_zero, Real.rpow_zero, one_smul, zero_add, sub_zero]
  have e2 : labelMet ξ (kapX K ξ) (S'.levels ω) (S'.barMet X ω) 0 0 = S'.barMet X ω := by
    refine ExtMetric.ext fun ⟨x, y⟩ => ?_
    have hk : ((kapX K ξ 0 : PosReal) : ℝ) = 1 := by change (2 : ℝ) ^ (chi K ξ * ((0 : ℕ) : ℝ)) = 1; simp
    rw [labelMet_apply, e0, hk]; simp
  rw [LabelCertified, e1, e2] at g1
  refine hw ?_
  change Certified _ _ _ _ _ _ _
  rw [h1.1, h1.2]
  have h := (hst L 1 M le_rfl hM L' hL' ⊤ (S'.levels ω) (S'.barMet X ω) (S'.barMet X ω) (fun l => S'.continuous_H l.cast_nonneg ω) h2 h2
    (fun x => S.coarseAt z b x ω) (Apx.continuous_coarseAt S z b ω) 1 (by simp) 1 (by simp)).1
    (fun x hx => (g2 x (fun i => (hx.1 i).trans (by norm_num))).1) g1
  simpa only [one_mul] using h

/-- The law of `(W, D̄, D̄)` is a scale family. -/
theorem family_self (hd : 3 ≤ d) (hξ : 0 < ξ) (hX : IsStrongExpMetric ξ (charge K ξ) X) (hU : UnitCertificate K ξ X) (hB : IsBar S X B) :
    IsScaleFamily K ξ (data K ξ S B B) where
  noise _ := ax_noise hB hB
  regular _ := ax_regular hB hB
  cocycle k hk := ax_cocycle K ξ k (by rcases hk with rfl | rfl <;> rfl)
  cameronMartin _ v := ax_cameronMartin hd hξ hX hX hB hB v
  scaling _ V j z hz := ax_scaling hd hξ hX hX hB hB V.1 V.2 j z hz
  local_indep _ V R hR m U j hU hdis := ax_local hd hξ hX hX hB hB V.1 V.2 R hR m U j hU hdis
  certified p₀ hp₀ := by
    obtain ⟨L, hL⟩ := cert_label hd hξ hX hU hp₀
    refine ⟨L, fun _ V b => law_le hB hB V.1 V.2 (fun f D E => LabelCertified ξ (charge K ξ) (fun j => twoPow (chi K ξ * j)) (fun j => twoPow (chi K ξ * j)) f D E L ⊤ 0 b) ?_⟩
    refine (measure_mono_ae ?_).trans (hL (setup₀ S) 0 b)
    filter_upwards [hB.ae_eq] with w hw h1 h2
    refine h1 ?_
    rw [levels_setup₀, ← hw] at h2
    exact h2
  bounds := by
    obtain ⟨Cs, hCs, h⟩ := bounds_self hd hξ hX hB
    refine ⟨Cs, hCs, fun K' hK' => ?_⟩
    obtain ⟨C, hC, h⟩ := h K' hK'
    exact ⟨C, hC, fun _ V b J hJ => law_le hB hB V.1 V.2 (fun f D E => ∀ l : ℕ, J ≤ l → FieldReg ξ (Cs * √K') (labelEta f 0 b) l ∧
      ∀ x ∈ cbox (0 : Space d) 16, ∀ y, y ∉ obox x ((2 : ℝ) ^ (2 - (l : ℝ))) →
        ENNReal.ofReal (C⁻¹ * uFun ξ (charge K ξ) (labelEta f 0 b) l x) ≤ labelMet ξ (fun j => twoPow (chi K ξ * j)) f D 0 b (x, y) ∧
          ENNReal.ofReal (C⁻¹ * uFun ξ (charge K ξ) (labelEta f 0 b) l x) ≤ labelMet ξ (fun j => twoPow (chi K ξ * j)) f E 0 b (x, y)) (h b J hJ)⟩

end AllChargeCovariance.Cer
