import AllChargeCovariance.CoaTail
import AllChargeCovariance.CoaPush
import NonposCharge.Proofs.S10LocC
import NonposCharge.Proofs.S14Str

/-!
# The whole-space metric with the normalization `⟨·, ρ₀⟩ = 0`

`nz ρ₀ T = T - ⟨T, ρ₀⟩`. The law of `nz ρ₀ g` is the same for all whole-space fields `g`, so the escape tail of `X(nz ρ₀ g)` follows from the inverse tail on the space of a setup, where `nz ρ₀ h = H_{0,∞} + G - ⟨h, ρ₀⟩`.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology TopologicalSpace
open PositiveQMetric HigherDimLQGMetric NonposCharge NonposCharge.Proofs
open HigherDimLFPP.DGZ (cbox obox)
open HigherDimLQGMetric.DGZ (lsph)
open scoped NNReal ENNReal Distributions

namespace AllChargeCovariance.Coa

variable {d : ℕ}

/-- The field with average zero against `ρ₀`. -/
def nz (ρ₀ : Test d) (T : Distribution d) : Distribution d := addConst T (-(T ρ₀))

theorem nz_apply (ρ₀ : Test d) (T : Distribution d) (ψ : Test d) : nz ρ₀ T ψ = T (Adm.cen ρ₀ ψ) := by
  rw [nz, addConst_apply, Adm.cen, map_sub, map_smul, smul_eq_mul]; ring

theorem addFun_nz (ρ₀ : Test d) (T : Distribution d) (f : C(Space d, ℝ)) : addFun (nz ρ₀ T) f = addFun T (ContinuousMap.const _ (-(T ρ₀)) + f) := by
  rw [nz, HigherDimLQGMetric.addConst, addFun, addFun, addFun, add_assoc, ← ofCont_add]

theorem measurable_nz (ρ₀ : Test d) : Measurable (nz ρ₀) :=
  ST.measurable_cylinder_iff.2 fun ψ => by
    simp only [nz_apply]
    exact ST.measurable_cylinder_iff.1 measurable_id _

/-- The law of a whole-space field modulo constants. -/
theorem map_nz {ρ₀ : Test d} (h1 : ∫ x, ρ₀ x = 1) {Ω Ω' : Type} [MeasurableSpace Ω] [MeasurableSpace Ω'] {P : Measure Ω} {P' : Measure Ω'} {g : Ω → Distribution d} {g' : Ω' → Distribution d}
    (hg : IsWholeSpaceField (E := Space d) g P) (hg' : IsWholeSpaceField (E := Space d) g' P') : P.map (fun ω => nz ρ₀ (g ω)) = P'.map fun ω => nz ρ₀ (g' ω) := by
  refine Adm.map_eq_of_pairings ((measurable_nz ρ₀).comp hg.measurable) ((measurable_nz ρ₀).comp hg'.measurable) ?_
  simp only [nz_apply]
  let a : Test d → {ψ : Test d // ∫ z, ψ z = 0} := fun ψ => ⟨Adm.cen ρ₀ ψ, Adm.integral_cen h1 ψ⟩
  exact Adm.map_eq_of_cov (X := fun ψ ω => g ω (a ψ).1) (Y := fun ψ ω => g' ω (a ψ).1) (hg.gaussian.comp_right a) (hg'.gaussian.comp_right a)
    (fun ψ => ST.measurable_cylinder_iff.1 hg.measurable _) (fun ψ => ST.measurable_cylinder_iff.1 hg'.measurable _)
    (fun ψ => (hg.centered (a ψ)).trans (hg'.centered (a ψ)).symm) fun ψ χ => (hg.covariance_eq (a ψ) (a χ)).trans (hg'.covariance_eq (a ψ) (a χ)).symm

theorem isLGF_nz {ρ₀ : Test d} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {g : Ω → Distribution d} (hg : IsWholeSpaceField (E := Space d) g P) :
    IsLGFPlusCont (fun ω => nz ρ₀ (g ω)) P := by
  have h := (ST.isAdmissible_iff_LGF g P).1 (Adm.isAdmissible_of_field hg)
  exact h.addConst (ST.measurable_cylinder_iff.1 hg.measurable ρ₀).neg

section Pair
variable [NeZero d] {K : NoiseKernel d}

/-- The average of the normalized field `h = H_{0,∞} + G` against a bump at `0`. -/
theorem h_pair {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} (S : Setup K P) {A : ℝ} {χ : Test d} (hχ : IsBumpAt A 1 0 χ) {ω : Ω} {s : ℝ}
    (hG : ∀ x ∈ cbox (0 : Space d) (A + 5), |S.G ω x| ≤ s) : |S.h ω χ| ≤ |S.Hfine ω χ| + A * s := by
  have e : S.h ω χ = S.Hfine ω χ + ∫ x, χ x * S.G ω x := by
    rw [← ofCont_apply]; rfl
  have hs : 0 ≤ s := (abs_nonneg _).trans (hG 0 fun i => by
    have : 0 ≤ A := (integral_nonneg fun _ => abs_nonneg _).trans hχ.mass
    simpa using by linarith)
  have hi : Integrable fun x => |χ x| := (χ.continuous.integrable_of_hasCompactSupport χ.hasCompactSupport).abs
  have h1 : |∫ x, χ x * S.G ω x| ≤ A * s := by
    refine (norm_integral_le_of_norm_le (f := fun x => χ x * S.G ω x) (hi.mul_const s) (ae_of_all _ fun x => ?_)).trans ?_
    · rw [Real.norm_eq_abs, abs_mul]
      by_cases hx : χ x = 0
      · rw [hx, abs_zero, zero_mul, zero_mul]
      · refine mul_le_mul_of_nonneg_left (hG x (Cha.mem_cbox_of_norm ?_)) (abs_nonneg _)
        have := hχ.supp x hx; linarith
    · rw [integral_mul_const]; exact mul_le_mul_of_nonneg_right hχ.mass hs
  rw [e]
  exact (abs_add_le _ _).trans (by linarith)

theorem prob_le_three {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {E E₁ E₂ E₃ : Set Ω} (h : ∀ᵐ ω ∂P, ω ∈ E → ω ∈ E₁ ∨ ω ∈ E₂ ∨ ω ∈ E₃) {a₁ a₂ a₃ t : ℝ} (h0 : 0 ≤ t)
    (p₁ : 0 ≤ a₁) (p₂ : 0 ≤ a₂) (p₃ : 0 ≤ a₃) (h₁ : P E₁ ≤ ENNReal.ofReal (a₁ * t)) (h₂ : P E₂ ≤ ENNReal.ofReal (a₂ * t)) (h₃ : P E₃ ≤ ENNReal.ofReal (a₃ * t)) :
    P E ≤ ENNReal.ofReal ((a₁ + a₂ + a₃) * t) := by
  rw [add_mul, add_mul, ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_add (by positivity) (by positivity)]
  calc P E ≤ P (E₁ ∪ E₂ ∪ E₃) := measure_mono_ae (by
        filter_upwards [h] with ω h1 h2
        rcases h1 h2 with h3 | h3 | h3
        exacts [Or.inl (Or.inl h3), Or.inl (Or.inr h3), Or.inr h3])
    _ ≤ _ := (measure_union_le _ _).trans (add_le_add ((measure_union_le _ _).trans (add_le_add h₁ h₂)) h₃)

/-- **Escape tail of `X(nz ρ₀ g)`** for every whole-space field `g`. -/
theorem esc_nz_tail (hd : 3 ≤ d) {ξ : ℝ} (hξ : 0 < ξ) {X : Distribution d → LSCMetric (Space d)} {q : ℝ} (hX : IsStrongExpMetric ξ q X) (E0 : Cer.InverseTail K X)
    {A : ℝ} {ρ₀ : Test d} (hρ : IsBumpAt A 1 0 ρ₀) {a : ℝ} (ha : 0 ≤ a) : ∃ C : ℝ, 0 < C ∧ ∀ {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} (_ : Setup K P) {Ω' : Type} [MeasurableSpace Ω']
      {Q : Measure Ω'} [IsProbabilityMeasure Q] (g : Ω' → Distribution d), IsWholeSpaceField (E := Space d) g Q → ∀ v : ℝ, 0 ≤ v →
        Q {ω | ⨅ x ∈ cbox (0 : Space d) 4, ⨅ y ∈ (obox x (1 / 8))ᶜ, X (nz ρ₀ (g ω)) (x, y) < ENNReal.ofReal (Real.exp (-v))} ≤ ENNReal.ofReal (C * Real.exp (-(a * v))) := by
  have hA : 0 ≤ A := (integral_nonneg fun _ => abs_nonneg _).trans hρ.mass
  have hk : 0 < 2 * ξ * (2 + A) := by positivity
  obtain ⟨C₁, hC₁, h₁⟩ := bar_tail (d := d) E0 (isCompact_cbox (0 : Space d) 4).isBounded (ϱ := 1 / 8) (by norm_num) (a := 2 * a) (by positivity)
  obtain ⟨C₂, hC₂, h₂⟩ := fine_tail K hA (a := a * (2 * ξ * (2 + A))) (by positivity)
  obtain ⟨C₃, hC₃, h₃⟩ := G_tail hd K (isCompact_cbox (0 : Space d) (A + 5)) (a := a * (2 * ξ * (2 + A))) (by positivity)
  refine ⟨C₁ + C₂ + C₃, by positivity, fun {Ω _ P} S {Ω' _ Q _} g hg v hv => ?_⟩
  have := S.isProbabilityMeasure
  have hh : IsWholeSpaceField (E := Space d) S.h P := (ST.isWholeSpaceField_iff_LGF _ _).2 (S.isNormalizedLGF_h hd).1
  set c := ENNReal.ofReal (Real.exp (-v)) with hc
  set B : Set (Distribution d) := {T | ⨅ p ∈ shellSet (cbox (0 : Space d) 4) (1 / 8), X T p < c} with hB
  have hBm : MeasurableSet B := measurableSet_lt ((measurable_iInf_compact (isCompact_shellSet 4 (1 / 8))).comp hX.measurable) measurable_const
  have hm1 : Measurable fun ω => nz ρ₀ (g ω) := (measurable_nz ρ₀).comp hg.measurable
  have hm2 : Measurable fun ω => nz ρ₀ (S.h ω) := (measurable_nz ρ₀).comp hh.measurable
  have step1 : Q {ω | ⨅ x ∈ cbox (0 : Space d) 4, ⨅ y ∈ (obox x (1 / 8))ᶜ, X (nz ρ₀ (g ω)) (x, y) < c} ≤ P {ω | nz ρ₀ (S.h ω) ∈ B} := by
    have e : Q {ω | nz ρ₀ (g ω) ∈ B} = P {ω | nz ρ₀ (S.h ω) ∈ B} := by
      have h := congrArg (fun μ => μ B) (map_nz hρ.integral hg hh)
      exact (Measure.map_apply hm1 hBm).symm.trans (h.trans (Measure.map_apply hm2 hBm))
    rw [← e]
    refine measure_mono_ae ?_
    filter_upwards [axioms_locallyRegular hd hξ hX Q _ (isLGF_nz (ρ₀ := ρ₀) hg)] with ω hr h
    change ⨅ x ∈ cbox (0 : Space d) 4, ⨅ y ∈ (obox x (1 / 8))ᶜ, X (nz ρ₀ (g ω)) (x, y) < c at h
    simp only [iInf_lt_iff, exists_prop] at h
    obtain ⟨x, hx, y, hy, h⟩ := h
    obtain ⟨y', hy', h⟩ := exists_shell hr (by norm_num) hy h
    have h3 : X (nz ρ₀ (g ω)) (x, y') < c := (Plane.le_intDist_self _ _ _ _).trans_lt h
    have h4 : (x, y') ∈ shellSet (cbox (0 : Space d) 4) (1 / 8) := ⟨hx, hy'⟩
    change ⨅ p ∈ shellSet (cbox (0 : Space d) 4) (1 / 8), X (nz ρ₀ (g ω)) p < c
    exact (iInf₂_le (f := fun p (_ : p ∈ shellSet (cbox (0 : Space d) 4) (1 / 8)) => X (nz ρ₀ (g ω)) p) (x, y') h4).trans_lt h3
  refine step1.trans ?_
  have hs0 : 0 ≤ v / (2 * ξ * (2 + A)) := by positivity
  have r1 : 2 * a * (v / 2) = a * v := by ring
  have r2 : a * (2 * ξ * (2 + A)) * (v / (2 * ξ * (2 + A))) = a * v := by field_simp
  have k1 := h₁ S (v / 2) (by positivity)
  have k2 := h₂ S ρ₀ hρ _ hs0
  have k3 := h₃ S (v / (2 * ξ * (2 + A)))
  rw [r1] at k1
  rw [r2] at k2 k3
  refine prob_le_three ?_ (Real.exp_pos _).le hC₁.le hC₂.le hC₃.le k1 k2 k3
  filter_upwards [ae_weylMet hd hξ hX S, ae_isLocallyRegular_barMet hd hξ hX S] with ω hw hreg hω
  by_contra hno
  simp only [not_or, not_lt, not_not] at hno
  obtain ⟨n1, n2, n3⟩ := hno
  set s := v / (2 * ξ * (2 + A)) with hs
  have hh1 := h_pair S hρ n3
  have hsv : ξ * (2 + A) * s = v / 2 := by rw [hs]; field_simp
  have hω' : ⨅ p ∈ shellSet (cbox (0 : Space d) 4) (1 / 8), X (nz ρ₀ (S.h ω)) p < c := hω
  refine absurd hω' (not_lt.2 (le_iInf₂ fun p hp => ?_))
  obtain ⟨x, y⟩ := p
  set f : C(Space d, ℝ) := S.G ω + ContinuousMap.const _ (-(S.h ω ρ₀)) with hf
  have e1 : nz ρ₀ (S.h ω) = addFun (S.Hfine ω) f := by
    rw [nz, HigherDimLQGMetric.addConst, addFun, addFun, hf, ofCont_add, ← add_assoc]; rfl
  have e2 := hw f
  rw [← e1] at e2
  have hy : y ∉ obox x (1 / 8) := not_mem_obox_of_lsph hp.2
  have key := weylMet_exit hreg (w := fun x => Real.exp (ξ * f x)) (by fun_prop) (fun _ => Real.exp_pos _) (x := x) (ϱ := 1 / 8) (m := Real.exp (-(v / 2))) (by norm_num)
    (fun z hz => Real.exp_le_exp.2 ?_) (c := ENNReal.ofReal (Real.exp (-(v / 2)))) (fun y' hy' => n1.trans ((iInf₂_le x hp.1).trans (iInf₂_le y' hy'))) hy
  · rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add, show -(v / 2) + -(v / 2) = -v by ring] at key
    exact key.trans_eq (congrArg (fun D : ExtMetric (Space d) => D (x, y)) e2.symm)
  · have hz5 : z ∈ cbox (0 : Space d) (A + 5) := fun i => by
      have := abs_sub_le (z i) (x i) ((0 : Space d) i); have := hz i; have := hp.1 i; linarith
    have g1 := (abs_le.1 (n3 z hz5)).1
    have g2 := le_abs_self (S.h ω ρ₀)
    have g3 : -((2 + A) * s) ≤ f z := by
      change _ ≤ S.G ω z + -(S.h ω ρ₀); linarith
    have := mul_le_mul_of_nonneg_left g3 hξ.le
    linarith

end Pair
end AllChargeCovariance.Coa
