import NonposCharge.Proofs.S11ConPro
import NonposCharge.Proofs.S11ConCpt
import NonposCharge.Proofs.S11Bind

/-!
# Proposition 11.14 (`prop:contract`), uniform contract

`contract_of_good`: the deterministic statement for a good outcome. If no `M` had the property, there would be `g_n ∈ 𝔹_a` and `(T_n,P_n) ∈ 𝒦(D^{g_n},A_P)` for which no profile with index `≤ n + 2` can be used with the constant `M = n + 2`.
Along a subsequence `g_n → g₀` and `P_n → P₀`; the profile given by Proposition 11.13 for `(g₀,T₀,P₀)` can be used for large `n`.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology TopologicalSpace
open PositiveQMetric HigherDimLQGMetric
open HigherDimLFPP.DGZ (cbox obox)
open HigherDimLQGMetric.DGZ
open scoped NNReal ENNReal

namespace NonposCharge.Proofs

variable {d : ℕ} [NeZero d] {K : NoiseKernel d} {ξ : ℝ}

namespace Con

theorem contract_of_good (hd : 3 ≤ d) (hξ : 0 < ξ) (hq : charge K ξ ≤ 0) {b₀ : ℕ} (hb₀ : IsBaseShift K b₀) {v : ℕ → TestNoise d}
    (hv : IsProfileList K ξ b₀ v) {L₁ L : ℕ} {a AP ell0 ε₀ : ℝ} (ha : 1 ≤ a) (hAP : 1 ≤ AP) (hL : IsStableLevel d ξ (charge K ξ) L₁ a L)
    (hell : IsCrossConst d ξ (charge K ξ) L ell0) (hε₀ : ε₀ ∈ Ioo (0 : ℝ) 1) {C₇ : ℝ} (hC₇ : 1 ≤ C₇) {κ : ℕ → PosReal} {η : ℕ → Space d → ℝ}
    {D E : ExtMetric (Space d)} {L₃ : ℕ} (hgood : IsGood ξ (charge K ξ) C₇ κ η D E L₃) (hcert : Certified ξ (charge K ξ) L₁ ⊤ η D E) :
    ∃ M : ℕ, 1 ≤ M ∧ ∀ g : Space d → ℝ, IsCoarseFn a g → IsContracted K ξ v AP ell0 ε₀ M (tiltMet ξ g D) (tiltMet ξ g E) := by
  have ha0 : 0 ≤ a := by linarith
  have hD := hgood.regular_D
  have hE := hgood.regular_E
  by_contra hno
  push Not at hno
  have hno' : ∀ n : ℕ, ∃ (g : Space d → ℝ) (T : ℝ) (P : ℝ → Space d), IsCoarseFn a g ∧ InLevelClass (tiltMet ξ g D) AP T P ∧
      ∀ i ≤ n + 2, IsBinding ξ ((v i).T K) (1 - 1 / ((n + 2 : ℕ) : ℝ)) (1 / ((n + 2 : ℕ) : ℝ)) ε₀ (tiltMet ξ g D) (tiltMet ξ g E) →
        ¬ 1 / 2 * ell0 ≤ ∫ s in (0 : ℝ)..T, (1 - Real.exp (-ξ * (v i).T K (P s))) := fun n => by
    obtain ⟨g, hg, h⟩ := hno (n + 2) (by omega)
    unfold IsContracted at h
    push Not at h
    obtain ⟨T, P, hP, h⟩ := h
    exact ⟨g, T, P, hg, hP, fun i hi hb => not_le.2 (h i hi hb)⟩
  choose g T P hg hP hbad using hno'
  have hcertg : ∀ g : Space d → ℝ, IsCoarseFn a g → Certified ξ (charge K ξ) L ⊤ (fun l x => η l x + g x) (tiltMet ξ g D) (tiltMet ξ g E) := fun g hg =>
    hL η D E hgood.continuous hD hE g (coarse_continuous ha0 hg) (fun x _ => coarse_bdd hg x) hcert
  have hTl : ∀ n, ell0 ≤ T n := fun n => hell.2 _ _ _ (fun l => (hgood.continuous l).add (coarse_continuous ha0 (hg n)))
    (tilt_regular hD (coarse_continuous ha0 (hg n))) (tilt_regular hE (coarse_continuous ha0 (hg n))) (hcertg _ (hg n)) AP (T n) (P n) (hP n)
  -- the limit
  obtain ⟨φ, g₀, ε, hφ, hg₀, hε0, hε⟩ := exists_coarse_limit ha0 hg
  have hg₀c := coarse_continuous ha0 hg₀
  have hhc : ∀ n, Continuous fun x => g (φ n) x - g₀ x := fun n => (coarse_continuous ha0 (hg _)).sub hg₀c
  have hD₀ := tilt_regular (ξ := ξ) hD hg₀c
  have hE₀ := tilt_regular (ξ := ξ) hE hg₀c
  have hback : ∀ (X : ExtMetric (Space d)), IsLocallyRegular X → ∀ n, tiltMet ξ (fun x => g (φ n) x - g₀ x) (tiltMet ξ g₀ X) = tiltMet ξ (g (φ n)) X := fun X hX n => by
    rw [tilt_tilt hg₀c (hhc n) hX]
    congr 1; funext x; ring
  obtain ⟨ψ, T₀, Q, hψ, hQ, hgain⟩ := exists_path_limit hξ hD₀ hhc hε hε0 (AP := AP) hell.1.1 (T := fun n => T (φ n)) (P := fun n => P (φ n))
    (fun n => by rw [hback D hD]; exact hP _) fun n => hTl _
  -- the profile of the limit
  obtain ⟨L₅, J₅, hreg⟩ := hgood.regular hd hξ ha hg₀
  obtain ⟨i, c, b, hc, hb, hbind, As, Ap, Vs, Vp, lam, mu, hdata, hprof, hvol, hlam⟩ :=
    exists_binding_profile hd hξ hq hb₀ hv hC₇ κ _ _ _ hreg (hcertg _ hg₀) hAP hε₀ hell hQ
  have hf := hbind.bump
  have hg1 : 1 / 2 * ell0 < ∫ s in (0 : ℝ)..T₀, (1 - Real.exp (-ξ * (v i).T K (Q s))) :=
    gain_limit hξ hf hQ.pos.le hell.1.1 (isCurve_continuousOn hD₀ hQ.curve) isOpen_interior (fun x hx => hprof.on_core x (interior_subset hx)) hlam hvol
  have e1 := hgain (fun x => 1 - Real.exp (-ξ * (v i).T K x)) (continuous_const.sub (Bind.continuous_wt hf))
    (fun x => ⟨sub_nonneg.2 (Bind.wt_le_one hξ hf x), by linarith [Real.exp_pos (-ξ * (v i).T K x)]⟩) _ hg1
  -- the constants for large `n`
  have hθ : Tendsto (fun n => φ (ψ n)) atTop atTop := hφ.tendsto_atTop.comp hψ.tendsto_atTop
  have hM : Tendsto (fun n => Real.exp (ξ * ε (ψ n))) atTop (𝓝 1) := by
    have := (Real.continuous_exp.tendsto _).comp ((hε0.comp hψ.tendsto_atTop).const_mul ξ)
    simpa [Function.comp_def] using this
  have hN : Tendsto (fun n => 1 / ((φ (ψ n) + 2 : ℕ) : ℝ)) atTop (𝓝 0) :=
    (tendsto_const_div_atTop_nhds_zero_nat (1 : ℝ)).comp ((tendsto_add_atTop_nat 2).comp hθ)
  have e2 : ∀ᶠ n in atTop, Real.exp (ξ * ε (ψ n)) * Real.exp (ξ * ε (ψ n)) * c < 1 - 1 / ((φ (ψ n) + 2 : ℕ) : ℝ) := by
    have h1 := (hM.mul hM).mul_const c
    have h2 := hN.const_sub 1
    simp only [one_mul, sub_zero] at h1 h2
    exact h1.eventually_lt h2 hc.2
  have e3 : ∀ᶠ n in atTop, Real.exp (ξ * ε (ψ n)) * (1 / ((φ (ψ n) + 2 : ℕ) : ℝ)) < b := by
    have h1 := hM.mul hN
    rw [mul_zero] at h1
    exact h1.eventually (gt_mem_nhds hb)
  have e4 : ∀ᶠ n in atTop, Real.exp (ξ * ε (ψ n)) * (1 / 2 * ε₀) < ε₀ := by
    have h1 := hM.mul_const (1 / 2 * ε₀)
    rw [one_mul] at h1
    exact h1.eventually (gt_mem_nhds (by linarith [hε₀.1]))
  obtain ⟨n, h1, h2, h3, h4, h5⟩ := (e1.and (e2.and (e3.and (e4.and (hθ.eventually_ge_atTop i))))).exists
  have hn2 : (2 : ℝ) ≤ ((φ (ψ n) + 2 : ℕ) : ℝ) := by push_cast; linarith [(Nat.cast_nonneg (φ (ψ n)) : (0 : ℝ) ≤ _)]
  have hn0 : 0 < 1 / ((φ (ψ n) + 2 : ℕ) : ℝ) := by positivity
  have hn1 : 1 / ((φ (ψ n) + 2 : ℕ) : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le two_pos hn2
  refine hbad (φ (ψ n)) i (by omega) ?_ h1.le
  have := binding_tilt hξ hD₀ hE₀ (hhc (ψ n)) (hε (ψ n)) hbind (c' := 1 - 1 / ((φ (ψ n) + 2 : ℕ) : ℝ)) ⟨by linarith, by linarith⟩ hn0 h2.le h3.le h4.le
  rwa [hback D hD, hback E hE] at this

end Con

variable {O : Type*} [MeasurableSpace O] {A : ScaleData d O} {Pi : Measure O}

set_option linter.unusedVariables false in
/-- **Proposition 11.14** (`prop:contract`), uniform contract, under the assumption (11.1). `1 ≤ L₁` is not used. -/
theorem uniform_contract (hd : 3 ≤ d) (hξ : 0 < ξ) (hq : charge K ξ ≤ 0) (hS : IsScaleSystem K ξ A Pi) (hN : IsNormalized A Pi)
    (hne : IsUnequal A Pi) {b₀ : ℕ} (hb₀ : IsBaseShift K b₀) {v : ℕ → TestNoise d} (hv : IsProfileList K ξ b₀ v) {L₁ L : ℕ} {a AP ell0 ε₀ : ℝ}
    (hL₁ : 1 ≤ L₁) (ha : 1 ≤ a) (hAP : 1 ≤ AP) (hL : IsStableLevel d ξ (charge K ξ) L₁ a L) (hell : IsCrossConst d ξ (charge K ξ) L ell0)
    (hε₀ : ε₀ ∈ Ioo (0 : ℝ) 1) :
    ∀ᵐ ω ∂Pi, ∀ V : A.Field K ω, ∀ᵐ p ∂A.law ω, Certified ξ (charge K ξ) L₁ ⊤ (V.1.levels p) p.2.1 p.2.2 →
      ∃ M : ℕ, 1 ≤ M ∧ ∀ g : Space d → ℝ, IsCoarseFn a g → IsContracted K ξ v AP ell0 ε₀ M (tiltMet ξ g p.2.1) (tiltMet ξ g p.2.2) := by
  obtain ⟨C₇, L₃, hC₇, h⟩ := Con.ae_good hd hξ hq hS hN hne
  filter_upwards [h] with ω hω V
  filter_upwards [hω V] with p hp hcert
  exact Con.contract_of_good hd hξ hq hb₀ hv ha hAP hL hell hε₀ hC₇ hp hcert

end NonposCharge.Proofs
