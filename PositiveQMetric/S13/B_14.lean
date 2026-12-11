import PositiveQMetric.S13.B_Inputs
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# SV-13.14: the explicit logarithmic-square lower tail

Paper Lemma 13.2, text lines 2831–2843 (PDF p. 53). The Peierls crossing
estimate is the exact SV-13.13 input. Gaussian concentration is the separate
§2 provider for the full smooth correction, including the pinning scalar.
The scale is selected by the proved Archimedean dyadic bracketing lemma;
this is the same floor-of-log scale as in the blueprint.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal

namespace PositiveQMetric.S13

/-- Dyadically bracket `(log T)^2`. In particular the selected depth plus
one is bounded by a deterministic constant times `log(log T)`. -/
theorem exists_loglog_scale {T : ℝ} (hT : Real.exp (Real.exp 1) ≤ T) :
    ∃ m : ℕ, (2 : ℝ) ^ m ≤ (Real.log T) ^ 2 ∧
      (Real.log T) ^ 2 < 2 * (2 : ℝ) ^ m ∧
      (m : ℝ) * Real.log 2 ≤ 2 * Real.log (Real.log T) ∧
      (m : ℝ) + 1 ≤ (2 / Real.log 2 + 1) * Real.log (Real.log T) := by
  have hT0 : 0 < T := (Real.exp_pos _).trans_le hT
  have hL : Real.exp 1 ≤ Real.log T := by
    have hh := Real.log_le_log (Real.exp_pos _) hT
    rwa [Real.log_exp] at hh
  have hL1 : 1 ≤ Real.log T := (Real.one_le_exp (by norm_num : (0 : ℝ) ≤ 1)).trans hL
  have hL0 : 0 < Real.log T := zero_lt_one.trans_le hL1
  have hll : 1 ≤ Real.log (Real.log T) := by
    have hh := Real.log_le_log (Real.exp_pos 1) hL
    rwa [Real.log_exp] at hh
  have hsquare : 1 ≤ (Real.log T) ^ 2 := by nlinarith
  obtain ⟨m, hmlo, hmhi⟩ := exists_nat_pow_near hsquare (by norm_num : (1 : ℝ) < 2)
  have hmlog : (m : ℝ) * Real.log 2 ≤ 2 * Real.log (Real.log T) := by
    have hh := Real.log_le_log (by positivity : (0 : ℝ) < 2 ^ m) hmlo
    simpa only [Real.log_pow, Nat.cast_ofNat] using hh
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hm : (m : ℝ) ≤ 2 / Real.log 2 * Real.log (Real.log T) := by
    simpa only [div_mul_eq_mul_div] using (le_div_iff₀ hl2).mpr hmlog
  refine ⟨m, hmlo, ?_, hmlog, ?_⟩
  · simpa only [pow_succ, mul_comm] using hmhi
  · nlinarith

/-- The finite-dimensional depth and the fixed scale-one prefactor cost
only `O(log(log T))`; they fit into half of `log T` eventually. -/
theorem eventually_loglog_budget {K : ℝ} (hK : 0 < K) (a : ℝ) :
    ∀ᶠ T : ℝ in atTop,
      K * Real.log (Real.log T) + |a| ≤ Real.log T / 2 := by
  have hsmall := Real.tendsto_log_atTop.eventually
    (Real.isLittleO_log_id_atTop.def (show 0 < 1 / (4 * K) by positivity))
  filter_upwards [hsmall,
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop (4 * |a|)),
    Real.tendsto_log_atTop.eventually (eventually_gt_atTop (1 : ℝ))] with T hs ha hL
  have hL0 : 0 < Real.log T := zero_lt_one.trans hL
  have hll : 0 < Real.log (Real.log T) := Real.log_pos hL
  simp only [Real.norm_eq_abs, abs_of_pos hL0, abs_of_pos hll, id_eq] at hs
  have hmul : K * Real.log (Real.log T) ≤ Real.log T / 4 := by
    calc
      _ ≤ K * (1 / (4 * K) * Real.log T) := mul_le_mul_of_nonneg_left hs hK.le
      _ = _ := by field_simp
  linarith

theorem peierls_loglog_exponent {d m : ℕ} {c L : ℝ} (hc : 0 < c)
    (hL : 0 < L) (hlarge : 8 * (d : ℝ) / c ≤ L)
    (hdepth : (m : ℝ) * Real.log 2 ≤ 2 * Real.log L)
    (hmesh : L ^ 2 < 2 * (2 : ℝ) ^ m) :
    (d : ℝ) * m * Real.log 2 - c * (2 : ℝ) ^ m ≤ -(c / 4) * L ^ 2 := by
  have hlog : Real.log L ≤ L := (Real.log_le_sub_one_of_pos hL).trans (by linarith)
  have hdepth' := mul_le_mul_of_nonneg_left hdepth (Nat.cast_nonneg d)
  have hlog' := mul_le_mul_of_nonneg_left hlog (by positivity : 0 ≤ 2 * (d : ℝ))
  have hlarge' : 8 * (d : ℝ) ≤ c * L := by
    exact (div_le_iff₀ hc).mp hlarge |>.trans_eq (mul_comm _ _)
  have hpoly := mul_le_mul_of_nonneg_right hlarge' hL.le
  nlinarith

theorem gaussian_loglog_exponent {m : ℕ} {ξ C₂ B L : ℝ}
    (hξ : 0 < ξ) (hC₂ : 0 < C₂) (hB : 0 < B) (hll : 0 < Real.log L)
    (hm : (m : ℝ) + 1 ≤ B * Real.log L) :
    -(L / (2 * ξ)) ^ 2 / (C₂ * ((m : ℝ) + 1)) ≤
      -(1 / (4 * ξ ^ 2 * C₂ * B)) * L ^ 2 / Real.log L := by
  have hden : C₂ * ((m : ℝ) + 1) ≤ C₂ * (B * Real.log L) :=
    mul_le_mul_of_nonneg_left hm hC₂.le
  have hratio := div_le_div_of_nonneg_left (sq_nonneg (L / (2 * ξ)))
    (by positivity : 0 < C₂ * ((m : ℝ) + 1)) hden
  calc
    _ ≤ -((L / (2 * ξ)) ^ 2 / (C₂ * (B * Real.log L))) := by
      simpa only [neg_div] using neg_le_neg hratio
    _ = _ := by field_simp; ring

theorem loglog_exponent_weaken {c k L l : ℝ} (hk : 0 ≤ k)
    (hkc : k ≤ c) (hl : 1 ≤ l) :
    -c * L ^ 2 ≤ -k * L ^ 2 / l := by
  have hdiv : L ^ 2 / l ≤ L ^ 2 := div_le_self (sq_nonneg L) hl
  have h₁ := mul_le_mul_of_nonneg_left hdiv hk
  have h₂ := mul_le_mul_of_nonneg_right hkc (sq_nonneg L)
  rw [← mul_div_assoc] at h₁
  rw [neg_mul, neg_mul, neg_div]
  linarith

/-- Absorb the bounded range below an eventual cutoff without changing
the source's `exp(exp 1)` lower limit or its logarithmic denominator. -/
theorem loglog_tail_of_eventual {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (X : Ω → ℝ≥0∞)
    {c C : ℝ} (hc : 0 < c) (hC : 0 < C)
    (htail : ∀ᶠ T : ℝ in atTop, P {ω | X ω < ENNReal.ofReal T⁻¹} ≤
      ENNReal.ofReal (C * Real.exp (-c * (Real.log T) ^ 2 / Real.log (Real.log T)))) :
    SV13_14Input P X := by
  obtain ⟨R₀, hR₀⟩ := eventually_atTop.mp htail
  let R := max R₀ (Real.exp (Real.exp 1))
  have hRpos : 0 < R := (Real.exp_pos _).trans_le (le_max_right _ _)
  refine ⟨c, C + Real.exp (c * (Real.log R) ^ 2), hc, by positivity, ?_⟩
  intro T hT
  have hTpos : 0 < T := (Real.exp_pos _).trans_le hT
  have hL : Real.exp 1 ≤ Real.log T := by
    have hh := Real.log_le_log (Real.exp_pos _) hT
    rwa [Real.log_exp] at hh
  have hLpos : 0 < Real.log T := (Real.exp_pos _).trans_le hL
  have hll : 1 ≤ Real.log (Real.log T) := by
    have hh := Real.log_le_log (Real.exp_pos 1) hL
    rwa [Real.log_exp] at hh
  by_cases hlarge : R ≤ T
  · exact (hR₀ T ((le_max_left _ _).trans hlarge)).trans
      (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
        (le_add_of_nonneg_right (Real.exp_pos _).le) (Real.exp_pos _).le))
  · have hTR : T ≤ R := (lt_of_not_ge hlarge).le
    have hlogTR := Real.log_le_log hTpos hTR
    have hbound : (Real.log T) ^ 2 / Real.log (Real.log T) ≤ (Real.log R) ^ 2 :=
      (div_le_self (sq_nonneg _) hll).trans (pow_le_pow_left₀ hLpos.le hlogTR 2)
    have hbig : 1 ≤ (C + Real.exp (c * (Real.log R) ^ 2)) *
        Real.exp (-c * (Real.log T) ^ 2 / Real.log (Real.log T)) := by
      calc
        (1 : ℝ) ≤ Real.exp (c * (Real.log R) ^ 2) *
            Real.exp (-c * (Real.log T) ^ 2 / Real.log (Real.log T)) := by
          rw [← Real.exp_add]
          apply Real.one_le_exp
          have hh := mul_le_mul_of_nonneg_left hbound hc.le
          rw [← mul_div_assoc] at hh
          rw [neg_mul, neg_div]
          linarith
        _ ≤ _ := mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hC.le) (Real.exp_pos _).le
    exact prob_le_one.trans (by simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal hbig)

/-- SV-13.14: the exact logarithmic-square lower tail, conditional on the
earlier microscopic-shell estimate and the full-coarse Gaussian estimate.
The two bad events may be dependent. -/
theorem lowerTail_of_goodShell_and_coarse_inputs {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (X : Ω → ℝ≥0∞)
    (d : ℕ) (ξ Q : ℝ) (hξ : 0 < ξ) (hQ : 0 < Q) (g : ℕ → Ω → ℝ)
    (h13 : SV13_13Input P X d ξ Q g) (hG : CoarseGaussianInput P g) :
    SV13_14Input P X := by
  obtain ⟨a, c, C, ha, hc, hC, m₀, F, hF⟩ := h13
  obtain ⟨C₀, C₂, hC₀, hC₂, hGauss⟩ := hG
  let B := 2 / Real.log 2 + 1
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hB : 0 < B := by dsimp [B]; positivity
  let K := 2 * ξ * Q + ξ * C₀ * B
  have hK : 0 < K := by dsimp [K]; positivity
  let cg := 1 / (4 * ξ ^ 2 * C₂ * B)
  have hcg : 0 < cg := by dsimp [cg]; positivity
  let k := min (c / 4) cg
  have hk : 0 < k := lt_min (by positivity) hcg
  apply loglog_tail_of_eventual P X hk (by positivity : 0 < C + 2)
  filter_upwards [eventually_ge_atTop (Real.exp (Real.exp 1)),
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop
      (max ((2 : ℝ) ^ (m₀ + 1)) (8 * (d : ℝ) / c))),
    eventually_loglog_budget hK (Real.log a)] with T hT hLlarge hbudget
  let L := Real.log T
  have hTpos : 0 < T := (Real.exp_pos _).trans_le hT
  have hLexp : Real.exp 1 ≤ L := by
    have hh := Real.log_le_log (Real.exp_pos _) hT
    rwa [Real.log_exp] at hh
  have hL1 : 1 ≤ L := (Real.one_le_exp (by norm_num : (0 : ℝ) ≤ 1)).trans hLexp
  have hLpos : 0 < L := zero_lt_one.trans_le hL1
  have hll1 : 1 ≤ Real.log L := by
    have hh := Real.log_le_log (Real.exp_pos 1) hLexp
    rwa [Real.log_exp] at hh
  have hllpos : 0 < Real.log L := zero_lt_one.trans_le hll1
  obtain ⟨m, hmlo, hmhi, hmlog, hmB⟩ := exists_loglog_scale hT
  have hm₀ : m₀ ≤ m := by
    by_contra hn
    have hpow : 2 * (2 : ℝ) ^ m ≤ (2 : ℝ) ^ (m₀ + 1) := by
      simpa only [pow_succ, mul_comm] using
        (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega : m + 1 ≤ m₀ + 1))
    have hLpow : (2 : ℝ) ^ (m₀ + 1) ≤ L := (le_max_left _ _).trans hLlarge
    have hLs : L ≤ L ^ 2 := by nlinarith
    exact not_lt_of_ge (hpow.trans (hLpow.trans hLs)) hmhi
  obtain ⟨hFprob, hFlower⟩ := hF m hm₀
  let u := L / (2 * ξ)
  have hu : 0 ≤ u := by dsimp [u]; positivity
  let Gbad : Set Ω := {ω | g m ω < -C₀ * ((m : ℝ) + 1) - u}
  have hinc : {ω | X ω < ENNReal.ofReal T⁻¹} ⊆ F m ∪ Gbad := by
    intro ω hω
    by_cases hf : ω ∈ F m
    · exact Or.inl hf
    by_cases hg : ω ∈ Gbad
    · exact Or.inr hg
    exfalso
    have hg' : -C₀ * ((m : ℝ) + 1) - u ≤ g m ω := le_of_not_gt hg
    have h₁ := mul_le_mul_of_nonneg_left hmlog (mul_pos hξ hQ).le
    have h₂ := mul_le_mul_of_nonneg_left hmB (mul_pos hξ hC₀).le
    have huξ : ξ * u = L / 2 := by dsimp [u]; field_simp
    have hloglower : -L ≤ Real.log a + Real.log 2 * (-(m : ℝ) * ξ * Q) + ξ * g m ω := by
      change K * Real.log L + |Real.log a| ≤ L / 2 at hbudget
      change (m : ℝ) + 1 ≤ B * Real.log L at hmB
      change ξ * C₀ * ((m : ℝ) + 1) ≤ ξ * C₀ * (B * Real.log L) at h₂
      dsimp [K] at hbudget
      have hgξ := mul_le_mul_of_nonneg_left hg' hξ.le
      nlinarith [neg_abs_le (Real.log a)]
    have hreal : T⁻¹ ≤ a * (2 : ℝ) ^ (-(m : ℝ) * ξ * Q) * Real.exp (ξ * g m ω) := by
      calc
        T⁻¹ = Real.exp (-L) := by dsimp [L]; rw [Real.exp_neg, Real.exp_log hTpos]
        _ ≤ Real.exp (Real.log a + Real.log 2 * (-(m : ℝ) * ξ * Q) + ξ * g m ω) :=
          Real.exp_le_exp.mpr hloglower
        _ = _ := by rw [Real.exp_add, Real.exp_add, Real.exp_log ha,
          Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
    exact not_lt_of_ge ((ENNReal.ofReal_le_ofReal hreal).trans (hFlower ω hf)) hω
  have hpeierls : (d : ℝ) * m * Real.log 2 - c * (2 : ℝ) ^ m ≤ -(c / 4) * L ^ 2 :=
    peierls_loglog_exponent hc hLpos ((le_max_right _ _).trans hLlarge) hmlog hmhi
  have hpeierls' : (d : ℝ) * m * Real.log 2 - c * (2 : ℝ) ^ m ≤
      -k * L ^ 2 / Real.log L :=
    hpeierls.trans (loglog_exponent_weaken hk.le (min_le_left _ _) hll1)
  have hFp : P (F m) ≤ ENNReal.ofReal (C * Real.exp (-k * L ^ 2 / Real.log L)) := by
    apply hFprob.trans
    apply ENNReal.ofReal_le_ofReal
    have hexp : Real.exp ((d : ℝ) * m * Real.log 2) = (2 : ℝ) ^ (d * m) := by
      simpa only [Nat.cast_mul, Real.exp_log (by norm_num : (0 : ℝ) < 2)] using
        Real.exp_nat_mul (Real.log 2) (d * m)
    rw [← hexp, mul_assoc, ← Real.exp_add]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by simpa only [sub_eq_add_neg, neg_mul] using hpeierls')) hC.le
  have hgaussian : -u ^ 2 / (C₂ * ((m : ℝ) + 1)) ≤ -cg * L ^ 2 / Real.log L :=
    gaussian_loglog_exponent hξ hC₂ hB hllpos hmB
  have hgaussian' : -u ^ 2 / (C₂ * ((m : ℝ) + 1)) ≤ -k * L ^ 2 / Real.log L := by
    apply hgaussian.trans
    apply div_le_div_of_nonneg_right _ hllpos.le
    have hh := mul_le_mul_of_nonneg_right (min_le_right (c / 4) cg) (sq_nonneg L)
    nlinarith
  have hGp : P Gbad ≤ ENNReal.ofReal (2 * Real.exp (-k * L ^ 2 / Real.log L)) :=
    (hGauss m u hu).trans (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hgaussian') (by norm_num)))
  calc
    _ ≤ P (F m ∪ Gbad) := measure_mono hinc
    _ ≤ P (F m) + P Gbad := measure_union_le _ _
    _ ≤ ENNReal.ofReal (C * Real.exp (-k * L ^ 2 / Real.log L)) +
        ENNReal.ofReal (2 * Real.exp (-k * L ^ 2 / Real.log L)) := add_le_add hFp hGp
    _ = _ := by rw [← ENNReal.ofReal_add (by positivity) (by positivity)]; congr 1; ring

end PositiveQMetric.S13

#print axioms PositiveQMetric.S13.lowerTail_of_goodShell_and_coarse_inputs
