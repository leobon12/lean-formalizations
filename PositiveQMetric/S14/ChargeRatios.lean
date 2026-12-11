import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Topology.MetricSpace.Bounded
import Mathlib.Tactic

/-!
# Upper and lower mesh-charge algebra

SV-14.12, paper Lemma 13.7, (13.6), (13.8), (13.9), text lines
3014–3016, 3073, 3089–3104. The full coarse value cancels exactly; the
polynomial, shell-threshold, oscillation and profile losses remain explicit.
-/
set_option autoImplicit false
noncomputable section
open Filter Topology

namespace PositiveQMetric.S14

/-- Every fixed polynomial is bounded by a small dyadic exponential with
a constant uniform in the mesh level. -/
theorem polynomial_le_dyadic_exponential (k : ℕ) {τ : ℝ} (hτ : 0 < τ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ n : ℕ, (1 + (n : ℝ)) ^ k ≤ C * (2 : ℝ) ^ (τ * n) := by
  let b := τ * Real.log 2
  have hb : 0 < b := mul_pos hτ (Real.log_pos (by norm_num))
  let f : ℕ → ℝ := fun n => (1 + (n : ℝ)) ^ k / (2 : ℝ) ^ (τ * n)
  have ht : Tendsto f atTop (𝓝 0) := by
    have hshift : Tendsto (fun n : ℕ => 1 + (n : ℝ)) atTop atTop :=
      tendsto_const_nhds.add_atTop tendsto_natCast_atTop_atTop
    have h := ((tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (k : ℝ) b hb).comp
      hshift).mul_const (Real.exp b)
    simp only [zero_mul, Real.rpow_natCast] at h
    convert h using 1
    funext n
    dsimp [f]
    rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), div_eq_mul_inv,
      ← Real.exp_neg, mul_assoc, ← Real.exp_add]
    congr 1
    dsimp [b]
    ring
  obtain ⟨C, hC⟩ := (Metric.isBounded_range_of_tendsto f ht).bddAbove
  refine ⟨max 1 C, le_max_left _ _, fun n => ?_⟩
  have hle : f n ≤ max 1 C := (hC (Set.mem_range_self n)).trans (le_max_right _ _)
  exact (div_le_iff₀ (Real.rpow_pos_of_pos (by norm_num) _)).mp hle

/-- The literal upper charge (13.8), evaluated at one cell center. -/
def upperLinkCharge (d ℓ : ℕ) (C cE ξ G O : ℝ) : ℝ :=
  C * (1 + (ℓ : ℝ)) ^ (2*d) * cE * Real.exp (ξ*G + ξ*O)

/-- The literal lower charge (13.9), for either metric. -/
def lowerShellCharge (ℓ : ℕ) (τ cM ξ G O : ℝ) : ℝ :=
  (2 : ℝ) ^ (-τ * ℓ) * cM * Real.exp (ξ*G - ξ*O)

/-- Exact cancellation of the common coarse value. -/
theorem upper_div_lower_charge (d ℓ : ℕ) (C τ cE cM ξ G O : ℝ)
    (hcM : 0 < cM) :
    upperLinkCharge d ℓ C cE ξ G O / lowerShellCharge ℓ τ cM ξ G O =
      C * (1+(ℓ : ℝ))^(2*d) * (cE/cM) *
        (2 : ℝ)^(τ*ℓ) * Real.exp (2*ξ*O) := by
  dsimp [upperLinkCharge, lowerShellCharge]
  rw [show -τ * (ℓ : ℝ) = -(τ*ℓ) by ring, Real.rpow_neg (by norm_num)]
  have hpow : (2 : ℝ) ^ (τ*ℓ) ≠ 0 := (Real.rpow_pos_of_pos (by norm_num) _).ne'
  have hexp : Real.exp (ξ*G - ξ*O) ≠ 0 := (Real.exp_pos _).ne'
  have he : Real.exp (ξ*G + ξ*O) =
      Real.exp (ξ*G - ξ*O) * Real.exp (2*ξ*O) := by
    rw [← Real.exp_add]
    congr 1
    ring
  rw [he]
  field_simp

/-- (13.6), with the profile-ratio and oscillation losses separated. The
constant absorbs `2^(2τ)` from the fine level `σ=ρ_(ℓ+1)`. -/
theorem upper_lower_charge_ratios (d : ℕ) (C Cprof : ℝ)
    (hC : 0 ≤ C) (hCprof : 1 ≤ Cprof) {τ : ℝ} (hτ : 0 < τ) :
    ∃ Cτ : ℝ, 0 < Cτ ∧ ∀ (ℓ : ℕ) (cD cE R ξ G O : ℝ),
      0 < cD → 0 < cE → 0 < R →
      cE / cD ≤ Cprof * R * (2 : ℝ) ^ (2*τ*((ℓ : ℝ)+1)) →
      2*ξ*O ≤ τ*ℓ*Real.log 2 →
      upperLinkCharge d ℓ C cE ξ G O ≤
        Cτ * R * (2 : ℝ) ^ (5*τ*ℓ) * lowerShellCharge ℓ τ cD ξ G O ∧
      upperLinkCharge d ℓ C cE ξ G O ≤
        Cτ * (2 : ℝ) ^ (5*τ*ℓ) * lowerShellCharge ℓ τ cE ξ G O := by
  obtain ⟨P, hP, hpoly⟩ := polynomial_le_dyadic_exponential (2*d) hτ
  let Cτ := (C+1)*P*Cprof*(2 : ℝ)^(2*τ)
  have hp : 0 < P := lt_of_lt_of_le zero_lt_one hP
  have hcprof : 0 < Cprof := lt_of_lt_of_le zero_lt_one hCprof
  refine ⟨Cτ, by dsimp [Cτ]; positivity, ?_⟩
  intro ℓ cD cE R ξ G O hcD hcE hR hratio hosc
  have he : Real.exp (2*ξ*O) ≤ (2 : ℝ)^(τ*ℓ) := by
    rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
    exact Real.exp_le_exp.mpr (by nlinarith [hosc])
  have hbase : 0 < (2 : ℝ)^(τ*ℓ) := Real.rpow_pos_of_pos (by norm_num) _
  have hpowEq : (2 : ℝ)^(τ*ℓ) * (2 : ℝ)^(2*τ*((ℓ : ℝ)+1)) *
      (2 : ℝ)^(τ*ℓ) * (2 : ℝ)^(τ*ℓ) =
      (2 : ℝ)^(2*τ) * (2 : ℝ)^(5*τ*ℓ) := by
    rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2),
      ← Real.rpow_add (by norm_num : (0 : ℝ) < 2),
      ← Real.rpow_add (by norm_num : (0 : ℝ) < 2),
      ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
    congr 1
    ring
  have key (cM S : ℝ) (hcM : 0 < cM) (hS : 0 < S)
      (hR : cE/cM ≤ Cprof*S*(2 : ℝ)^(2*τ*((ℓ : ℝ)+1))) :
      upperLinkCharge d ℓ C cE ξ G O ≤
        Cτ * S * (2 : ℝ)^(5*τ*ℓ) * lowerShellCharge ℓ τ cM ξ G O := by
    have hlow : 0 < lowerShellCharge ℓ τ cM ξ G O := by
      dsimp [lowerShellCharge]; positivity
    apply (div_le_iff₀ hlow).mp
    rw [upper_div_lower_charge _ _ _ _ _ _ _ _ _ hcM]
    calc
      _ ≤ C * (P*(2 : ℝ)^(τ*ℓ)) *
          (Cprof*S*(2 : ℝ)^(2*τ*((ℓ : ℝ)+1))) *
          (2 : ℝ)^(τ*ℓ) * (2 : ℝ)^(τ*ℓ) := by
        gcongr
        exact hpoly ℓ
      _ = C * P * Cprof * S *
          ((2 : ℝ)^(τ*ℓ) * (2 : ℝ)^(2*τ*((ℓ : ℝ)+1)) *
            (2 : ℝ)^(τ*ℓ) * (2 : ℝ)^(τ*ℓ)) := by ring
      _ = C * P * Cprof * S * ((2 : ℝ)^(2*τ) * (2 : ℝ)^(5*τ*ℓ)) := by rw [hpowEq]
      _ ≤ Cτ * S * (2 : ℝ)^(5*τ*ℓ) := by
        have hfac : 0 ≤ P*Cprof*S*((2 : ℝ)^(2*τ)*(2 : ℝ)^(5*τ*ℓ)) := by positivity
        have h := mul_le_mul_of_nonneg_right (show C ≤ C+1 by linarith) hfac
        dsimp [Cτ]
        nlinarith [h]
  refine ⟨key cD R hcD hR hratio, ?_⟩
  have hratio' : cE/cE ≤ Cprof * 1 * (2 : ℝ)^(2*τ*((ℓ : ℝ)+1)) := by
    rw [div_self hcE.ne']
    have hpw : 1 ≤ (2 : ℝ)^(2*τ*((ℓ : ℝ)+1)) :=
      Real.one_le_rpow (by norm_num) (by positivity)
    nlinarith
  simpa only [mul_one] using key cE 1 hcE zero_lt_one hratio'

end PositiveQMetric.S14

#print axioms PositiveQMetric.S14.polynomial_le_dyadic_exponential
#print axioms PositiveQMetric.S14.upper_div_lower_charge
#print axioms PositiveQMetric.S14.upper_lower_charge_ratios
