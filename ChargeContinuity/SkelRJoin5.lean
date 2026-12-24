import ChargeContinuity.SkelRJoin4

/-!
# The derivation of `StR8` from `StR1`, `StR2`, `StR2b`, `StR3`, `StR4`, `StR5`, `StR6` (Proposition 7.1)

`StR7a`, `StR7b` are proved in `SkelRCount.lean`. The failures: `p/4` (hypothesis `𝓖(c')`), `p/20` each for `StR1`, `StR2`, `StR2b`, `StR3` and for the tail `C e^{-cn}` of `StR2`, and `p/20` for the counts of all pairs and bins.

Constants: `U₀ = M+1`; `StR2` `(U₀,p/20)`, `StR1` `(M,p/20)` with `Bx = B₁+1`, `StR3` `(p/20)`, `StR2b` `(U₀,p/20)`; `W` bounds them all; `k`, `n` from `exists_numbers`; `Γ = 2^{-B₁n}/(2 U₀ x Y₂)`, `x = 1/v`, `Y₂ = Φ₂(x)`; at last `Y = Φ(x)`, `ε_v = g_v = 1/Y`.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory TopologicalSpace Set Filter Topology
open PositiveQMetric StrongConfluence
open NonposCharge (Setup intDist intSetDist)
open HigherDimLQGMetric (IsCMBounded)
open scoped Distributions ENNReal NNReal

namespace ChargeContinuity.SkelR
open ChargeContinuity.Skel

theorem off_fin {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {m : ℕ} {β : ℝ} {A : Fin m → Ω → Prop} (h : ∀ i, Off μ β (A i)) : Off μ (m * β) fun ω => ∀ i, A i ω := by
  have h1 : {ω | ¬ ∀ i, A i ω} ⊆ ⋃ i, {ω | ¬ A i ω} := fun ω hω => by
    obtain ⟨i, hi⟩ := not_forall.1 hω
    exact mem_iUnion.2 ⟨i, hi⟩
  refine (measure_mono h1).trans ((measure_iUnion_fintype_le _ _).trans ((Finset.sum_le_sum fun i _ => h i).trans ?_))
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]

/-! ### Radii -/

theorem rad_le_inv {A : ℝ} (hA : 2 ≤ A) {i j : ℕ} (h : j ≤ i) : rad A i ≤ ((2 : ℝ) ^ j)⁻¹ := by
  rw [rad, zpow_neg, zpow_natCast]
  exact inv_anti₀ (by positivity) ((pow_le_pow_left₀ (by norm_num) hA j).trans (pow_le_pow_right₀ (by linarith) h))

/-- `12 r ≤ ρ ≤ 1/20`, `r ≤ 1/240` for `n ≥ 10` -/
theorem radii {A : ℝ} (hA : 2 ≤ A) {n i : ℕ} (hn : 10 ≤ n) (hi : n ≤ i) : 0 < rad A i ∧ 12 * rad A i ≤ Skel.rho A n ∧ Skel.rho A n ≤ 1 / 20 ∧ rad A i ≤ 1 / 240 := by
  have hA0 : 0 < A := by linarith
  have h1 := rad_le_inv hA (show 5 ≤ n / 2 by omega)
  have h2 : 12 * rad A i ≤ Skel.rho A n := by
    have h3 : rad A i = rad A (n / 2) * rad A (i - n / 2) := by
      rw [rad, rad, rad, ← zpow_add₀ hA0.ne']; congr 1; omega
    have h4 := rad_le_inv hA (show 4 ≤ i - n / 2 by omega)
    have h5 := rad_pos hA0 (n / 2)
    rw [h3, Skel.rho]
    calc 12 * (rad A (n / 2) * rad A (i - n / 2)) ≤ 12 * (rad A (n / 2) * ((2 : ℝ) ^ 4)⁻¹) := by gcongr
      _ ≤ rad A (n / 2) := by norm_num; linarith
  have h3 : Skel.rho A n ≤ 1 / 20 := h1.trans (by norm_num)
  exact ⟨rad_pos hA0 i, h2, h3, by linarith⟩

variable {d : ℕ} [NeZero d]

/-- the choice of `StR5` is right at the output fields of all labelled sets -/
theorem ae_selOk (hd : 2 ≤ d) {K : NoiseKernel d} {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} (S : Setup K μ) {D : ℝ → Distr d → LSCMetric (Space d)} {w₀ : Space d → ℝ} {t r a b lam M : ℝ} (hr : 0 < r) (hr' : r ≤ 1 / 240) {X Y : Distr d → Space d}
    (hinv : ∀ g (f : C(Space d, ℝ)), (∀ x, f x ≠ 0 → 6 / 5 < ‖x‖ ∧ ‖x‖ < 9 / 5) → X (addF g f) = X g ∧ Y (addF g f) = Y g) {sel : Distr d → ℝ → Space d}
    (h : ∀ᵐ g ∂μ.map S.h, wdist (dz D t g) w₀ (annA d) (X g) (Y g) ≠ ∞ → IsMin (dz D t g) w₀ (annA d) (sel g) 0 1 ∧ sel g 0 = X g ∧ sel g 1 = Y g) (cen : Finset (Space d)) {𝓛 : Finset C(Space d, ℝ)} (hL : IsList a b lam M 𝓛) :
    ∀ᵐ ω ∂μ, ∀ Z, IsLbl r Z → Z ⊆ cen ×ˢ 𝓛 → SelOk D w₀ t X Y sel (S.h ω) (fsum Z r) := by
  have := S.isProbabilityMeasure
  have h1 : ∀ Z ∈ (cen ×ˢ 𝓛).powerset, ∀ᵐ ω ∂μ, IsLbl r Z → SelOk D w₀ t X Y sel (S.h ω) (fsum Z r) := fun Z hZ => by
    by_cases hl : IsLbl r Z
    · have h2 := A3.ae_shift_of_law hd (A3.keepsPin_h hd S fun x hx => hl.unit hr hr' x hx) (isCM_fsum hr fun p hp => hL.cm _ (Finset.mem_product.1 (Finset.mem_powerset.1 hZ hp)).2) h
      filter_upwards [h2] with ω hω _
      obtain ⟨e1, e2⟩ := hinv (S.h ω) (fsum Z r) fun x hx => hl.supp hr hr' hx
      rw [e1, e2] at hω
      exact hω
    · exact ae_of_all _ fun ω h2 => absurd h2 hl
  filter_upwards [(ae_ball_iff (Finset.countable_toSet _)).2 h1] with ω hω Z hl hZ
  exact hω Z (Finset.mem_powerset.2 hZ) hl

end ChargeContinuity.SkelR
