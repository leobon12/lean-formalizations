import NonposCharge.Proofs.S10SavD
import NonposCharge.Proofs.S10Sys
import NonposCharge.Proofs.S09CertLow
import NonposCharge.Proofs.S07Lip

/-!
# Proposition 10.11 (`prop:saving`): savings along geodesics

The choice of the constants (Step 1), the null sets, and the target `savings_along_geodesics`.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology TopologicalSpace
open PositiveQMetric HigherDimLQGMetric LQGMetric.MetricGeometry
open HigherDimLFPP.DGZ (cbox obox)
open scoped NNReal ENNReal

namespace NonposCharge.Proofs

variable {d : ℕ}

namespace Sav

/-- `C Λ² 2^{-9ℓ/10}` is small for large `ℓ = m + 20`. -/
theorem exists_level (B : ℝ) {η : ℝ} (hη : 0 < η) (L : ℕ) : ∃ m : ℕ, L ≤ m ∧ B * (2 : ℝ) ^ (-(9 / 10 : ℝ) * (m + 20 : ℕ)) ≤ η := by
  have h1 : Tendsto (fun m : ℕ => ((2 : ℝ) ^ (-(9 / 10 : ℝ))) ^ (m + 20)) atTop (𝓝 0) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one (Real.rpow_nonneg two_pos.le _)
      (Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by norm_num))).comp (tendsto_add_atTop_nat 20)
  have h2 := h1.const_mul B
  rw [mul_zero] at h2
  obtain ⟨m, hm1, hm2⟩ := ((h2.eventually_lt_const hη).and (eventually_ge_atTop L)).exists
  refine ⟨m, hm2, ?_⟩
  rw [Real.rpow_mul two_pos.le, Real.rpow_natCast]
  exact hm1.le

/-- Borel-Cantelli for the bounds of Corollary 10.3 with `R = J`, `B = 1`. -/
theorem ae_eventually_of_bound {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {A : ℕ → Set Ω} {C : ℝ} {Js : ℕ}
    (h : ∀ J : ℕ, 1 ≤ J → Js ≤ J → P (A J) ≤ ENNReal.ofReal (C * J ^ d * (2 : ℝ) ^ (-(1 * (J : ℝ))))) : ∀ᵐ ω ∂P, ∀ᶠ J : ℕ in atTop, ω ∉ A J := by
  set N := max 1 Js with hN
  have hhalf : ‖(1 / 2 : ℝ)‖ < 1 := by norm_num
  have hsum0 : Summable fun J : ℕ => (J : ℝ) ^ d * (1 / 2 : ℝ) ^ J := summable_pow_mul_geometric_of_norm_lt_one d hhalf
  have hsum : Summable fun J : ℕ => |C| * ((J : ℝ) ^ d * (1 / 2 : ℝ) ^ J) := hsum0.mul_left |C|
  have h1 : ∀ J : ℕ, P (A (J + N)) ≤ ENNReal.ofReal (|C| * (((J + N : ℕ) : ℝ) ^ d * (1 / 2 : ℝ) ^ (J + N))) := fun J => by
    refine (h (J + N) (by omega) (by omega)).trans (ENNReal.ofReal_le_ofReal ?_)
    have e : (2 : ℝ) ^ (-(1 * ((J + N : ℕ) : ℝ))) = (1 / 2 : ℝ) ^ (J + N) := by
      rw [one_mul, Real.rpow_neg two_pos.le, Real.rpow_natCast, one_div, inv_pow]
    rw [e, mul_assoc]
    exact mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity)
  have h2 : ∑' J, P (A (J + N)) ≠ ∞ := by
    refine ne_top_of_le_ne_top ?_ (ENNReal.tsum_le_tsum h1)
    have hsum1 : Summable fun J : ℕ => |C| * (((J + N : ℕ) : ℝ) ^ d * (1 / 2 : ℝ) ^ (J + N)) :=
      (summable_nat_add_iff (f := fun J : ℕ => |C| * ((J : ℝ) ^ d * (1 / 2 : ℝ) ^ J)) N).2 hsum
    exact hsum1.tsum_ofReal_ne_top
  filter_upwards [ae_eventually_notMem h2] with ω hω
  obtain ⟨J₀, hJ₀⟩ := eventually_atTop.1 hω
  refine eventually_atTop.2 ⟨J₀ + N, fun J hJ => ?_⟩
  have := hJ₀ (J - N) (by omega)
  rwa [Nat.sub_add_cancel (by omega)] at this

end Sav

variable [NeZero d] {K : NoiseKernel d} {ξ : ℝ} {O : Type*}

/-- **Proposition 10.11** (`prop:saving`), savings along geodesics. -/
theorem savings_along_geodesics (hd : 3 ≤ d) (hξ : 0 < ξ) (hq : charge K ξ ≤ 0) (A : ScaleData d O)
    (hA : IsScaleFamily K ξ A) :
    ∃ AQ : ℝ, 1 ≤ AQ ∧ ∀ (ω : O) (V : A.Field K ω) (c₀ δ : ℝ), 0 < c₀ → 0 < δ → (∀ᵐ p ∂A.law ω, LeMul c₀ p) →
      (∀ᵐ p ∂A.law ω, ∀ R : ℕ, ∃ᶠ J : ℕ in atTop, ∀ x ∈ cbox (0 : Space d) R,
        (J : ℝ) / 4 ≤ Set.ncard {j : ℕ | J ≤ j ∧ j ≤ 2 * J ∧ (A.kE j ω : ℝ) / A.kD j ω ≤ c₀ ∧
          ¬ NoSaving AQ ((A.kE j ω : ℝ) / A.kD j ω) c₀ δ
            (labelMet ξ (A.kD · ω) (V.1.levels p) p.2.1 (centerAt j x) j)
            (labelMet ξ (A.kE · ω) (V.1.levels p) p.2.2 (centerAt j x) j)}) →
      ∃ c ∈ Ioo (0 : ℝ) 1, ∀ᵐ p ∂A.law ω, LeMul ((1 - c) * c₀) p := by
  obtain ⟨L, Js, C', hcert⟩ := certified_labels_scaleFamily hd hξ hq A hA (1 / 100) (by norm_num) 1
  obtain ⟨c₂, hc₂, hlow⟩ := uniform_lower_bound hd hξ hq A hA
  obtain ⟨C, hC, hshort⟩ := Sav.shortcut hd hξ (charge K ξ)
  set θ : ℝ := (2 : ℝ) ^ (-(1000 * (c₂ + 1))) with hθ
  have hθ0 : 0 < θ := Real.rpow_pos_of_pos two_pos _
  have hθ1 : θ ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos one_le_two (by linarith)
  obtain ⟨m, hLm, hm⟩ := Sav.exists_level (C * L ^ 2) (show 0 < θ / 16 by positivity) L
  set e : ℝ := C * L ^ 2 * (2 : ℝ) ^ (-(9 / 10 : ℝ) * (m + 20 : ℕ)) with he
  have he0 : 0 ≤ e := mul_nonneg (by positivity) (Real.rpow_nonneg two_pos.le _)
  set H : ℝ := (2 : ℝ) ^ ((L : ℝ) * (m + 20 : ℕ)) with hH
  have hH1 : 1 ≤ H := Real.one_le_rpow one_le_two (by positivity)
  have hAQ : 1 ≤ 4 * θ⁻¹ * H := one_le_mul_of_one_le_of_one_le (by linarith [(one_le_inv₀ hθ0).2 hθ1]) hH1
  refine ⟨4 * θ⁻¹ * H, hAQ, fun ω V c₀ δ hc₀ hδ hle hfreq => ?_⟩
  set AQ := 4 * θ⁻¹ * H with hAQdef
  have hAQ0 : 0 < AQ := one_pos.trans_le hAQ
  have hc0 : 0 < min (1 / 2) (δ / (c₀ * AQ)) := lt_min (by norm_num) (by positivity)
  have hc1 : min (1 / 2) (δ / (c₀ * AQ)) ≤ 1 / 2 := min_le_left _ _
  have hc2 : min (1 / 2) (δ / (c₀ * AQ)) ≤ δ / (c₀ * AQ) := min_le_right _ _
  refine ⟨_, ⟨hc0, by linarith⟩, ?_⟩
  set c := min (1 / 2) (δ / (c₀ * AQ)) with hc
  have hm1 : c₀ / 2 ≤ (1 - c) * c₀ := by nlinarith
  have hm2 : c₀ - δ / AQ ≤ (1 - c) * c₀ := by
    have h1 := mul_le_mul_of_nonneg_right hc2 hc₀.le
    have h2 : δ / (c₀ * AQ) * c₀ = δ / AQ := by field_simp
    linarith
  have hBC := Sav.ae_eventually_of_bound (d := d) (P := A.law ω) fun J h1 h2 => hcert ω V 0 J J h1 h2
  filter_upwards [hle, hfreq, hA.regular ω, hlow ω, hBC] with p h1 h2 h3 h4 h5
  have hO : Sav.Outcome ξ (charge K ξ) c₀ δ c₂ H e L (A.kD · ω) (A.kE · ω) (V.1.levels p) p.2.1 p.2.2 :=
    { regD := h3.1
      le := h1
      cont := continuous_levels V.1 p
      short := fun η sD sE r z hη hc Γ l hΓ => hshort L m hLm η _ _ sD sE r z hη h3.1 h3.2 hc Γ l hΓ
      cert := h5.mono fun J hJ x hx => by
        have h6 := not_not.1 hJ x (by simpa using hx)
        simpa only [zero_add] using h6
      low := fun W hW => by
        obtain ⟨l₀, hl⟩ := h4 W hW
        exact ⟨l₀, fun k hk x hx y hy => (hl k hk x hx y hy).1⟩
      freq := h2 }
  have hmpos : 0 < (1 - c) * c₀ := mul_pos (by linarith) hc₀
  exact Sav.le_of_geodesics h3.1 hmpos fun Γ l R hΓ hR => Sav.geodesic_saving h1 hc₀ hmpos hΓ fun t ht ε hε =>
    Sav.geodesic_interval (by omega) hO hc₀ hδ hc₂ (one_pos.trans_le hH1) he0 (by linarith) hm1 hm2 hΓ hR ht hε

end NonposCharge.Proofs
