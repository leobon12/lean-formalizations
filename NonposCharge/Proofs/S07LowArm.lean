import NonposCharge.Proofs.S07LowPath
import NonposCharge.Proofs.S07LowBar
import NonposCharge.Proofs.S03Env
import NonposCharge.Proofs.S02LipMargins

/-!
# Proposition 7.6 (`prop:lowevent`): one outcome

`IsGood` collects the properties of one outcome which Steps 2 and 4 give. For such an outcome every crossing of a slab by a cheap path gives a target with a small `U^𝗐`.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Filter Topology Set
open PositiveQMetric HigherDimLQGMetric
open HigherDimLFPP.DGZ (cbox obox latPt)
open HigherDimLQGMetric.DGZ
open HigherDimLFPP.Perc (Zd)
open scoped NNReal ENNReal

namespace NonposCharge.Proofs.S07Low

variable {d : ℕ} [NeZero d] {K : NoiseKernel d} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- The rescaled field `Ĥ_l(v) = H_{m,m+l}(z + 2^{-m} v)`, where `z` is the point of `2^{-m}/8 ℤ^d` with index `p`. -/
def hatH (S : Setup K P) (m : ℕ) (p : Zd d) (l : ℕ) (ω : Ω) (v : Space d) : ℝ :=
  S.H m (m + l : ℕ) (latPt ((2 : ℝ) ^ (-(m : ℝ)) / 8) p + (2 : ℝ) ^ (-(m : ℝ)) • v) ω

/-- The good outcomes of Steps 2 and 4. `k₀` is the depth from which the level inequality holds for all rescaled fields. -/
structure IsGood (S : Setup K P) (ξ δ ε₁ : ℝ) (m N k₀ : ℕ) (ω : Ω) : Prop where
  osc : ∀ x ∈ cbox (0 : Space d) 4, ∀ y ∈ cbox (0 : Space d) 4, (∀ i, |x i - y i| ≤ 4 * (2 : ℝ) ^ (-(m : ℝ))) →
    |S.H 0 m x ω - S.H 0 m y ω| ≤ δ * m
  esc : ENNReal.ofReal ((2 : ℝ) ^ (-((chi K ξ + δ) * m))) ≤ escape ξ (S.sharp m ω) (cbox 0 3) (1 / 16)
  split : ∀ l ≤ N, ∀ x, S.H 0 (m + l : ℕ) x ω = S.H 0 m x ω + S.H m (m + l : ℕ) x ω
  small : ∀ p : Zd d, latPt ((2 : ℝ) ^ (-(m : ℝ)) / 8) p ∈ cbox (0 : Space d) (5 / 2) → ∀ l < k₀, l ≤ N → ∀ v ∈ cbox (0 : Space d) 2,
    |hatH S m p l ω v| ≤ ε₁ * m
  level : ∀ p : Zd d, latPt ((2 : ℝ) ^ (-(m : ℝ)) / 8) p ∈ cbox (0 : Space d) (5 / 2) →
    ∀ (φ : Space d → ℝ) (Q : ℝ → Space d) (q q' : Space d) (x : ℝ → Space d), HigherDimLFPP.IsPcwC1Path Q q q' →
      IsSection φ Q (1 / 16) (1 / 8) (7 / 8) x → (∀ τ ∈ Icc (1 / 8 : ℝ) (7 / 8), x τ ∈ cbox (0 : Space d) 2) → ∀ k, k₀ ≤ k → k ≤ N →
        ∫⁻ τ in Icc (1 / 8 : ℝ) (7 / 8), ENNReal.ofReal ((2 : ℝ) ^ (-((k : ℝ) / 100)) * S.a ξ ((N - k : ℕ) : ℝ≥0) * Real.exp (ξ * hatH S m p k ω (x τ))) ≤
          5 ^ d * weightedLength ξ (hatH S m p N ω) Q

theorem continuous_hatH (S : Setup K P) (m : ℕ) (p : Zd d) (l : ℕ) (ω : Ω) : Continuous (hatH S m p l ω) :=
  (S.continuous_H (s := m) (t := (m + l : ℕ)) (by push_cast; linarith [(Nat.cast_nonneg l : (0 : ℝ) ≤ l)]) ω).comp (by fun_prop)

omit [NeZero d] in
/-- Rescaled paths. -/
theorem isPcwC1Path_resc {Q : ℝ → Space d} {q q' : Space d} (hQ : HigherDimLFPP.IsPcwC1Path Q q q') (z : Space d) (c : ℝ) :
    HigherDimLFPP.IsPcwC1Path (fun s => c • (Q s - z)) (c • (q - z)) (c • (q' - z)) := by
  obtain ⟨k, t, h1, h2, h3, h4⟩ := hQ.piecewise_contDiff
  exact ⟨by rw [hQ.source], by rw [hQ.target], (hQ.continuousOn.sub continuousOn_const).const_smul c, k, t, h1, h2, h3, fun i =>
    ((h4 i).sub contDiffOn_const).const_smul c⟩

omit [NeZero d] in
/-- The length of a rescaled path, for comparable fields. -/
theorem weightedLength_resc_le {ξ : ℝ} (hξ : 0 < ξ) {f g : Space d → ℝ} (z : Space d) {r : ℝ} (hr : 0 < r) {Q : ℝ → Space d} {M : ℝ}
    (h : ∀ s ∈ Icc (0 : ℝ) 1, g (r⁻¹ • (Q s - z)) ≤ f (Q s) + M) :
    weightedLength ξ g (fun s => r⁻¹ • (Q s - z)) ≤ ENNReal.ofReal (r⁻¹ * Real.exp (ξ * M)) * weightedLength ξ f Q := by
  rw [weightedLength_eq_lenDensity, weightedLength_eq_lenDensity, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine setLIntegral_mono' measurableSet_Icc fun s hs => ?_
  have hder : deriv (fun s => r⁻¹ • (Q s - z)) s = r⁻¹ • deriv Q s := by
    have h1 : (fun s => r⁻¹ • (Q s - z)) = r⁻¹ • fun s => Q s - z := rfl
    rw [h1, deriv_const_smul_field, deriv_sub_const]
  rw [lenDensity, lenDensity, hder, norm_smul, norm_inv, Real.norm_of_nonneg hr.le, ← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have h2 : Real.exp (ξ * g (r⁻¹ • (Q s - z))) ≤ Real.exp (ξ * M) * Real.exp (ξ * f (Q s)) := by
    rw [← Real.exp_add]
    exact Real.exp_le_exp.2 (by nlinarith [h s hs])
  calc _ ≤ (Real.exp (ξ * M) * Real.exp (ξ * f (Q s))) * (r⁻¹ * ‖deriv Q s‖) := by gcongr
    _ = _ := by ring

/-- The constant in the level sums of Step 4: `A = 5^d · 6√d Λ e^{3ξδm} 2^{(δ+η)m}`. -/
def levA (d : ℕ) (ξ δ η Λ : ℝ) (m : ℕ) : ℝ := 5 ^ d * (6 * Real.sqrt d) * Λ * Real.exp (3 * ξ * δ * m) * (2 : ℝ) ^ ((δ + η) * m)

theorem one_le_levA {ξ δ η Λ : ℝ} (hξ : 0 < ξ) (hδ : 0 < δ) (hη : 0 < η) (hΛ : 1 ≤ Λ) (m : ℕ) : 1 ≤ levA d ξ δ η Λ m := by
  have hd : (1 : ℝ) ≤ Real.sqrt d := Real.one_le_sqrt.2 (by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne d))
  have h1 : (1 : ℝ) ≤ 5 ^ d := one_le_pow₀ (by norm_num)
  have h2 : 1 ≤ Real.exp (3 * ξ * δ * m) := Real.one_le_exp (by positivity)
  have h3 : (1 : ℝ) ≤ (2 : ℝ) ^ ((δ + η) * m) := Real.one_le_rpow one_le_two (by positivity)
  exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le h1 (by linarith)) hΛ) h2) h3

/-- The level inequality in the form (7.6), for one `k`. -/
theorem level_bar {ξ : ℝ} (hd : 3 ≤ d) (hξ : 0 < ξ) (hq : charge K ξ ≤ 0) (S : Setup K P) {δ η Λ : ℝ} (hη : η ≤ 1 / 200) (hΛ : 1 ≤ Λ)
    {m N k : ℕ} (hkN : k ≤ N) (hdef : S.a ξ ((m + N : ℕ) : ℝ≥0) ≤ Λ * S.envC ξ η (m + N)) {h : ℝ → ℝ}
    (hlev : ∫⁻ τ in Icc (1 / 8 : ℝ) (7 / 8), ENNReal.ofReal ((2 : ℝ) ^ (-((k : ℝ) / 100)) * S.a ξ ((N - k : ℕ) : ℝ≥0) * Real.exp (ξ * h τ)) ≤
      5 ^ d * ENNReal.ofReal (6 * Real.sqrt d * S.a ξ ((m + N : ℕ) : ℝ≥0) * Real.exp (3 * ξ * δ * m) * (2 : ℝ) ^ ((chi K ξ + δ) * m))) :
    ∫⁻ τ in Icc (1 / 8 : ℝ) (7 / 8), ENNReal.ofReal (Real.exp (ξ * (h τ - alphaPar K ξ * k * Real.log 2))) ≤
      ENNReal.ofReal (levA d ξ δ η Λ m * (2 : ℝ) ^ (-((k : ℝ) / 2))) := by
  have hmar := (parameter_margins hd K hξ hq).2.2.2.2.2.2.2.2.1
  have hχ : chi K ξ + ξ * alphaPar K ξ = 3 / 4 := by unfold chi; linarith
  set χ := chi K ξ
  set an := S.a ξ ((m + N : ℕ) : ℝ≥0) with han
  have han0 : 0 < an := S.a_pos hξ _
  have hak0 : 0 < S.a ξ ((N - k : ℕ) : ℝ≥0) := S.a_pos hξ _
  -- the ratio of the normalizers
  have hratio : (2 : ℝ) ^ ((χ - η) * (m + k)) * an ≤ Λ * S.a ξ ((N - k : ℕ) : ℝ≥0) := by
    have h1 : S.envC ξ η (m + N) ≤ S.a ξ ((N - k : ℕ) : ℝ≥0) * (2 : ℝ) ^ (-(χ - η) * (((m + N : ℕ) : ℝ) - (N - k : ℕ))) := envC_le S ξ η (by omega)
    have h2 : ((m + N : ℕ) : ℝ) - ((N - k : ℕ) : ℝ) = m + k := by push_cast [hkN]; ring
    rw [h2] at h1
    have h3 : (2 : ℝ) ^ ((χ - η) * (m + k)) * (2 : ℝ) ^ (-(χ - η) * ((m : ℝ) + k)) = 1 := by
      rw [← Real.rpow_add two_pos, show (χ - η) * ((m : ℝ) + k) + -(χ - η) * ((m : ℝ) + k) = 0 by ring, Real.rpow_zero]
    have hp : (0 : ℝ) < (2 : ℝ) ^ ((χ - η) * (m + k)) := Real.rpow_pos_of_pos two_pos _
    calc _ ≤ (2 : ℝ) ^ ((χ - η) * (m + k)) * (Λ * (S.a ξ ((N - k : ℕ) : ℝ≥0) * (2 : ℝ) ^ (-(χ - η) * ((m : ℝ) + k)))) := by
          refine mul_le_mul_of_nonneg_left (hdef.trans (mul_le_mul_of_nonneg_left h1 (by linarith))) hp.le
      _ = Λ * S.a ξ ((N - k : ℕ) : ℝ≥0) * ((2 : ℝ) ^ ((χ - η) * (m + k)) * (2 : ℝ) ^ (-(χ - η) * ((m : ℝ) + k))) := by ring
      _ = _ := by rw [h3, mul_one]
  set ak := S.a ξ ((N - k : ℕ) : ℝ≥0)
  set c : ℝ := (2 : ℝ) ^ (-(ξ * alphaPar K ξ * k)) * (2 : ℝ) ^ ((k : ℝ) / 100) * ak⁻¹ with hc
  have hc0 : 0 < c := by
    have := Real.rpow_pos_of_pos two_pos (-(ξ * alphaPar K ξ * k))
    have := Real.rpow_pos_of_pos two_pos ((k : ℝ) / 100)
    positivity
  have hpt : ∀ τ, Real.exp (ξ * (h τ - alphaPar K ξ * k * Real.log 2)) = c * ((2 : ℝ) ^ (-((k : ℝ) / 100)) * ak * Real.exp (ξ * h τ)) := fun τ => by
    have h1 : (2 : ℝ) ^ ((k : ℝ) / 100) * (2 : ℝ) ^ (-((k : ℝ) / 100)) = 1 := by
      rw [← Real.rpow_add two_pos, add_neg_cancel, Real.rpow_zero]
    have h2 : Real.exp (ξ * (h τ - alphaPar K ξ * k * Real.log 2)) = (2 : ℝ) ^ (-(ξ * alphaPar K ξ * k)) * Real.exp (ξ * h τ) := by
      rw [Real.rpow_def_of_pos two_pos, ← Real.exp_add]; congr 1; ring
    rw [h2, hc]
    calc _ = (2 : ℝ) ^ (-(ξ * alphaPar K ξ * k)) * Real.exp (ξ * h τ) * ((2 : ℝ) ^ ((k : ℝ) / 100) * (2 : ℝ) ^ (-((k : ℝ) / 100))) * (ak⁻¹ * ak) := by
          rw [h1, inv_mul_cancel₀ hak0.ne', mul_one, mul_one]
      _ = _ := by ring
  simp_rw [hpt, ENNReal.ofReal_mul hc0.le]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine (mul_le_mul' le_rfl hlev).trans ?_
  rw [show (5 : ℝ≥0∞) ^ d = ENNReal.ofReal (5 ^ d) by rw [ENNReal.ofReal_pow (by norm_num)]; norm_num, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul hc0.le]
  refine ENNReal.ofReal_le_ofReal ?_
  set E := Real.exp (3 * ξ * δ * m)
  have hE : 0 < E := Real.exp_pos _
  have hratio' : ak⁻¹ * an ≤ Λ * (2 : ℝ) ^ (-((χ - η) * (m + k))) := by
    have hp : (0 : ℝ) < (2 : ℝ) ^ ((χ - η) * (m + k)) := Real.rpow_pos_of_pos two_pos _
    rw [Real.rpow_neg two_pos.le, ← div_eq_inv_mul, ← div_eq_mul_inv, div_le_div_iff₀ hak0 hp]
    linarith
  have hexp : (2 : ℝ) ^ (-(ξ * alphaPar K ξ * k)) * (2 : ℝ) ^ ((k : ℝ) / 100) * ((2 : ℝ) ^ (-((χ - η) * (m + k))) * (2 : ℝ) ^ ((χ + δ) * m)) ≤
      (2 : ℝ) ^ ((δ + η) * m) * (2 : ℝ) ^ (-((k : ℝ) / 2)) := by
    simp only [← Real.rpow_add two_pos]
    refine Real.rpow_le_rpow_of_exponent_le one_le_two ?_
    have hk : (0 : ℝ) ≤ k := k.cast_nonneg
    have : ξ * alphaPar K ξ = 3 / 4 - χ := by linarith
    rw [this]
    nlinarith
  have hp1 := Real.rpow_pos_of_pos two_pos (-(ξ * alphaPar K ξ * k))
  have hp2 := Real.rpow_pos_of_pos two_pos ((k : ℝ) / 100)
  have hp3 := Real.rpow_pos_of_pos two_pos ((χ + δ) * m)
  calc _ = 5 ^ d * (6 * Real.sqrt d) * E * ((2 : ℝ) ^ (-(ξ * alphaPar K ξ * k)) * (2 : ℝ) ^ ((k : ℝ) / 100) * (2 : ℝ) ^ ((χ + δ) * m)) * (ak⁻¹ * an) := by rw [hc]; ring
    _ ≤ 5 ^ d * (6 * Real.sqrt d) * E * ((2 : ℝ) ^ (-(ξ * alphaPar K ξ * k)) * (2 : ℝ) ^ ((k : ℝ) / 100) * (2 : ℝ) ^ ((χ + δ) * m)) *
        (Λ * (2 : ℝ) ^ (-((χ - η) * (m + k)))) := mul_le_mul_of_nonneg_left hratio' (by positivity)
    _ = 5 ^ d * (6 * Real.sqrt d) * Λ * E * ((2 : ℝ) ^ (-(ξ * alphaPar K ξ * k)) * (2 : ℝ) ^ ((k : ℝ) / 100) * ((2 : ℝ) ^ (-((χ - η) * (m + k))) * (2 : ℝ) ^ ((χ + δ) * m))) := by ring
    _ ≤ 5 ^ d * (6 * Real.sqrt d) * Λ * E * ((2 : ℝ) ^ ((δ + η) * m) * (2 : ℝ) ^ (-((k : ℝ) / 2))) := mul_le_mul_of_nonneg_left hexp (by positivity)
    _ = _ := by rw [levA]; ring

end NonposCharge.Proofs.S07Low
