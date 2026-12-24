import ChargeContinuity.SkelPJoin
import ChargeContinuity.A6Main

/-!
# `StP6`, part 2: the induction (5.8), deterministic

The depths are `m_i = M·Lg^i`, `i = J, …, 0`. `base` is (5.8) for `j = 0` at the depth `M·Lg^J` (`StP2`), `near` is `StD1`(b), `far` is the conclusion of `StP5`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory PositiveQMetric StrongConfluence
open NonposCharge (intDist)
open ChargeContinuity.Skel
open scoped ENNReal NNReal

namespace ChargeContinuity.P6

variable {d : ℕ} {D E : ExtMetric (Space d)} {U : Set (Space d)} {w : Space d → ℝ} {P : ℝ → Space d} {p m₀ b₁ ℓ : ℝ} {Pl : Set (Space d)}

/-- **(5.8) at every stage.** `ρ i = 4A^{-m_i}`. -/
theorem amplify (hD : Tkt.Reg D) (hE : A6.Std E U w p Pl m₀ b₁) (hP : A6.IsCS D w U P ℓ) {u' v' b' ε C₀ cS κ C₁₃ : ℝ} {M Lg J : ℕ} {ρ : ℕ → ℝ} (hu : 0 ≤ u') (hv : v' ≤ 1)
    (hb' : 1 ≤ b') (hε : 0 < ε) (hC₀ : 0 ≤ C₀) (hcS : 0 < cS) (hcS1 : cS < 1) (hκ : C₁₃ + 1 ≤ κ * Lg) (hLg : 1 ≤ Lg) (hM : Real.exp (-(M : ℝ)) ≤ cS * ε / 12)
    (base : ∀ q e, u' ≤ q → q ≤ e → e ≤ v' → wdist E w U (P q) (P e) ≤ ENNReal.ofReal C₀ * wlen D w P q e + ENNReal.ofReal (Real.exp (-(κ * ((M * Lg ^ J : ℕ) : ℝ)))))
    (near : ∀ i < J, ∀ q e, u' ≤ q → q ≤ e → e ≤ v' → ‖P q - P e‖ ≤ ρ i → wdist E w U (P q) (P e) ≤ ENNReal.ofReal (Real.exp (-(κ * ((M * Lg ^ i : ℕ) : ℝ))) / 2))
    (far : ∀ i < J, ∀ q e, u' ≤ q → q ≤ e → e ≤ v' → ρ i < ‖P q - P e‖ → ∃ q₁ s₁ s₂, q ≤ s₁ ∧ s₁ ≤ s₂ ∧ s₂ ≤ q₁ ∧ q₁ ≤ e ∧ ENNReal.ofReal (Real.exp (-(C₁₃ * ((M * Lg ^ i : ℕ) : ℝ)))) ≤ wlen D w P q q₁ ∧
      ENNReal.ofReal cS * wlen D w P q q₁ ≤ wlen D w P s₁ s₂ ∧ wdist E w U (P s₁) (P s₂) ≤ ENNReal.ofReal (b' + ε / 6) * wlen D w P s₁ s₂) :
    ∀ j ≤ J, ∀ q e, u' ≤ q → q ≤ e → e ≤ v' → wdist E w U (P q) (P e) ≤ ENNReal.ofReal (b' + ε / 3 + C₀ * (1 - cS / 2) ^ j) * wlen D w P q e + ENNReal.ofReal (Real.exp (-(κ * ((M * Lg ^ (J - j) : ℕ) : ℝ)))) := by
  have hcont : ContinuousOn P (Icc 0 1) := NonposCharge.Proofs.isCurve_continuousOn hD hP.toIsPath.curve
  intro j
  induction j with
  | zero =>
    intro _ q e hq hqe he
    refine (base q e hq hqe he).trans ?_
    rw [Nat.sub_zero]
    gcongr
    rw [pow_zero, mul_one]; linarith
  | succ j ih =>
    intro hj q e hq hqe he
    have hi : J - (j + 1) < J := by omega
    have hii : J - j = J - (j + 1) + 1 := by omega
    set i := J - (j + 1)
    have hsub : Icc q e ⊆ Icc 0 1 := Icc_subset_Icc (hu.trans hq) (he.trans hv)
    have hPU : ∀ r ∈ Icc q e, P r ∈ U := fun r hr => hP.mapsTo (hsub hr)
    refine PJoin.improve_of_P5 (len := fun r => ℓ * r) (ρ := ρ i) (C₀ := C₀) (cS := cS) (b' := b') (ε := ε) (c₀ := b' + ε / 3 + C₀ * (1 - cS / 2) ^ j) (e₀ := Real.exp (-(κ * ((M * Lg ^ (J - j) : ℕ) : ℝ))))
      (l₀ := Real.exp (-(C₁₃ * ((M * Lg ^ i : ℕ) : ℝ)))) hqe (fun q' e' h1 h2 h3 => ?_) (by fun_prop) (A6.wdist_self E w (hPU q (left_mem_Icc.2 hqe))) (A6.wdist_triangle hE.reg hE.cont hE.wpos) ?_ hb' hε hC₀ hcS hcS1
      (Real.exp_pos _).le (Real.exp_pos _).le (Real.exp_pos _) rfl ?_ (fun q' e' h1 h2 h3 => ih (by omega) q' e' (hq.trans h1) h2 (h3.trans he)) (fun q' h1 h2 h3 => near i hi q' e (hq.trans h1) h2 he h3)
      (fun q' e' h1 h2 h3 h4 => far i hi q' e' (hq.trans h1) h2 (h3.trans he) h4)
    · refine ⟨mul_le_mul_of_nonneg_left h2 hP.nonneg, ?_⟩
      rw [hP.speed q' e' (hu.trans (hq.trans h1)) h2 (h3.trans (he.trans hv)), mul_sub]
    · have h1 : ContinuousOn (fun r => (P q, P r)) (Icc q e) := continuousOn_const.prodMk (hcont.mono hsub)
      have h2 : ∀ r ∈ Icc q e, (P q, P r) ∈ U ×ˢ U := fun r hr => ⟨hPU q (left_mem_Icc.2 hqe), hPU r hr⟩
      exact fun r hr y hy => ((h1 r hr).tendsto_nhdsWithin h2).eventually (hE.lsc _ (h2 r hr) y hy)
    · have h1 : (1 : ℝ) ≤ Lg ^ i := one_le_pow₀ (by exact_mod_cast hLg)
      have h2 : (M : ℝ) ≤ M * Lg ^ i := le_mul_of_one_le_right (Nat.cast_nonneg _) h1
      rw [hii]
      push_cast
      have h3 : -(κ * (M * Lg ^ (i + 1))) ≤ -(M : ℝ) + -(C₁₃ * (M * (Lg : ℝ) ^ i)) := by
        have h4 : (C₁₃ + 1) * (M * (Lg : ℝ) ^ i) ≤ κ * Lg * (M * (Lg : ℝ) ^ i) := mul_le_mul_of_nonneg_right hκ (by positivity)
        rw [pow_succ]; nlinarith
      calc 2 * Real.exp (-(κ * (M * (Lg : ℝ) ^ (i + 1)))) ≤ 2 * (Real.exp (-(M : ℝ)) * Real.exp (-(C₁₃ * (M * (Lg : ℝ) ^ i)))) := by rw [← Real.exp_add]; gcongr
        _ ≤ 2 * (cS * ε / 12 * Real.exp (-(C₁₃ * (M * (Lg : ℝ) ^ i)))) := by gcongr
        _ = _ := by ring

end ChargeContinuity.P6
