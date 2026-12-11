import ConformalDimension.Radial.PB12Geometry
import ConformalDimension.Radial.PB12Product
import ConformalDimension.Radial.DecayProduct

/-!
# Pointwise and expectation bounds of blueprint B §B11 (packet PB-12, part 6)

* `ofReal_prod_vWeight_rpow_le` (deterministic): if at least `m` indices `j ≤ n` are good (`F_*^{(b)}(0, j)` and both
  envelope values `≤ e^{εK}`), then `(∏_{j ≤ n} v_j)^p ≤ Σ_{|G| = m} ∏_{j ∈ G} (2^p η^p + 2^p c₁^p e^{−p(t⁺_j − t⁻_j)})`,
  `c₁ = 128 e^{2c_E}` (geometry at a good index, `vWeight_le_of_good`; first `m` good factors; convexity);
* `lintegral_sum_prod_le`: with the decay estimate B3.5 (`decay_product`, as a hypothesis on the constant) for disjoint
  intervals `[u⁻_j, u⁺_j]` of common length `ℓ ≥ 1`,
  `E Σ_{|G| = m} ∏_{j ∈ G} (A₀ + B₀ e^{−p(t(u⁺_j) − t(u⁻_j))}) ≤ 2^n (A₀ + B₀ C_* e^{−λ'ℓ})^m`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace ConformalDimension.Radial.PB12

open HigherDimLQGMetric
open HigherDimLFPP (Rd)
open ConformalDimension.Hull ConformalDimension.Graph

variable {d : ℕ}

/-- `v^p ≤ 2^p η^p + 2^p c^p e^{−pΔ}` from `v ≤ η + c e^{−Δ}`. -/
theorem rpow_le_of_le_add_exp {v η c Δ p : ℝ} (hv : 0 ≤ v) (hη : 0 ≤ η) (hc : 0 ≤ c) (hp : 0 ≤ p)
    (h : v ≤ η + c * Real.exp (-Δ)) :
    v ^ p ≤ 2 ^ p * η ^ p + 2 ^ p * c ^ p * Real.exp (-p * Δ) := by
  have hce : 0 ≤ c * Real.exp (-Δ) := mul_nonneg hc (Real.exp_pos _).le
  calc v ^ p ≤ (η + c * Real.exp (-Δ)) ^ p := Real.rpow_le_rpow hv h hp
    _ ≤ 2 ^ p * (η ^ p + (c * Real.exp (-Δ)) ^ p) := rpow_add_le_two_rpow hη hce hp
    _ = 2 ^ p * η ^ p + 2 ^ p * c ^ p * Real.exp (-p * Δ) := by
        rw [Real.mul_rpow hc (Real.exp_pos _).le, ← Real.exp_mul]
        ring_nf

open Classical in
/-- **Pointwise bound of the product** (deterministic). -/
theorem ofReal_prod_vWeight_rpow_le (hd0 : 0 < d) {M : ContMetric d} [ProperSpace M.Space]
    {α ζ η R₀ b ξ κ cE εK p : ℝ} (hη : 0 ≤ η) (hp : 0 ≤ p) {n m : ℕ} {uM uP tM tP : ℕ → ℝ}
    {RM RP : ℕ → ℝ≥0∞}
    (hb1 : ∀ j ∈ Finset.Icc 1 n, ∀ q : Rd d, Real.exp (tM j + cE) ≤ ‖q‖ →
      ENNReal.ofReal (Real.exp (ξ * uM j)) ≤ ENNReal.ofReal (Real.exp κ) * RM j * ENNReal.ofReal (M.1 (0, q)))
    (hb2 : ∀ j ∈ Finset.Icc 1 n, ∀ ρ : ℝ,
      ENNReal.ofReal (Real.exp κ) * ENNReal.ofReal (Real.exp (ξ * uP j)) * RP j ≤ ENNReal.ofReal ρ →
        Metric.ball (0 : Rd d) (Real.exp (tP j - cE)) ⊆ hullClosed M 0 ρ)
    (hout : ∀ j ∈ Finset.Icc 1 n, 64 * b * rScale α R₀ (j : ℤ) < Real.exp (ξ * uM j - κ - εK))
    (hin : ∀ j ∈ Finset.Icc 1 n, Real.exp κ * Real.exp (ξ * uP j) * Real.exp εK < uScale α ζ R₀ (j : ℤ) / 2)
    (hm : m ≤ ((Finset.Icc 1 n).filter fun j : ℕ => FStarB M α ζ R₀ b (j : ℤ) 0 ∧
      RM j ≤ ENNReal.ofReal (Real.exp εK) ∧ RP j ≤ ENNReal.ofReal (Real.exp εK)).card) :
    ENNReal.ofReal ((∏ j ∈ Finset.Icc 1 n, vWeight M α ζ η R₀ b (j : ℤ) 0) ^ p) ≤
      ∑ G ∈ (Finset.Icc 1 n).powersetCard m, ∏ j ∈ G,
        ENNReal.ofReal (2 ^ p * η ^ p + 2 ^ p * (128 * Real.exp (2 * cE)) ^ p * Real.exp (-p * (tP j - tM j))) := by
  refine ofReal_prod_rpow_le_sum (Finset.filter_subset _ _) hm hp (fun j _ => vWeight_nonneg hη _ _)
    (fun j _ => vWeight_le_one _ _) (fun j _ => by positivity) fun j hj => ?_
  obtain ⟨hjI, hF, hRM, hRP⟩ : j ∈ Finset.Icc 1 n ∧ _ := by
    simpa only [Finset.mem_filter] using hj
  have hv := vWeight_le_of_good (η := η) hd0 hF (hb1 j hjI) (hb2 j hjI) hRM hRP (hout j hjI) (hin j hjI)
  refine rpow_le_of_le_add_exp (vWeight_nonneg hη _ _) hη (by positivity) hp (hv.trans_eq ?_)
  rw [mul_div_assoc, ← Real.exp_sub, mul_assoc, ← Real.exp_add]
  ring_nf

/-- **Expectation of the sum over index sets** (blueprint B §B11 "Expectation over a fixed set" and "Assembly"), from
the decay estimate as a hypothesis on its constant `C_*`. -/
theorem lintegral_sum_prod_le {μ : Measure (envSpace d)} {ξ a p lam Cst A₀ B₀ ℓ : ℝ} (hξ : 0 < ξ) (ha : 0 < a)
    (hA₀ : 0 ≤ A₀) (hB₀ : 0 ≤ B₀) (hCst : 0 ≤ Cst) {uM uP : ℕ → ℝ} (hℓ : ∀ j, uP j - uM j = ℓ) (hℓ1 : 1 ≤ ℓ)
    (hdisj : ∀ i j, i < j → uP j ≤ uM i)
    (hdec : ∀ (S : Finset ℕ) (b c : ℕ → ℝ), (∀ i ∈ S, b i + 1 ≤ c i) →
      (∀ i ∈ S, ∀ j ∈ S, i ≠ j → c i ≤ b j ∨ c j ≤ b i) →
      ∫⁻ ω, ENNReal.ofReal (Real.exp (-p * ∑ i ∈ S, (tClock ξ a ω (c i) - tClock ξ a ω (b i)))) ∂μ ≤
        ∏ i ∈ S, ENNReal.ofReal (Cst * Real.exp (-(lam * (c i - b i)))))
    (n m : ℕ) :
    ∫⁻ e, ∑ G ∈ (Finset.Icc 1 n).powersetCard m, ∏ j ∈ G,
        ENNReal.ofReal (A₀ + B₀ * Real.exp (-p * (tClock ξ a e (uP j) - tClock ξ a e (uM j)))) ∂μ ≤
      2 ^ n * ENNReal.ofReal (A₀ + B₀ * (Cst * Real.exp (-(lam * ℓ)))) ^ m := by
  have hT : ∀ u : ℝ, Measurable fun e : envSpace d => tClock ξ a e u := fun u =>
    (measurable_tClock_uncurry hξ ha).comp (measurable_const.prodMk measurable_id)
  set B : ℕ → envSpace d → ℝ≥0∞ :=
    fun j e => ENNReal.ofReal (B₀ * Real.exp (-p * (tClock ξ a e (uP j) - tClock ξ a e (uM j)))) with hBdef
  have hBm : ∀ j, Measurable (B j) := fun j =>
    ENNReal.measurable_ofReal.comp (measurable_const.mul (Real.measurable_exp.comp
      (measurable_const.mul ((hT (uP j)).sub (hT (uM j))))))
  have hsplit : ∀ e (j : ℕ), ENNReal.ofReal (A₀ + B₀ * Real.exp (-p * (tClock ξ a e (uP j) - tClock ξ a e (uM j)))) =
      ENNReal.ofReal A₀ + B j e := fun e j =>
    ENNReal.ofReal_add hA₀ (mul_nonneg hB₀ (Real.exp_pos _).le)
  simp_rw [hsplit]
  have hmG : ∀ G : Finset ℕ, Measurable fun e => ∏ j ∈ G, (ENNReal.ofReal A₀ + B j e) := fun G =>
    Finset.measurable_prod G fun j _ => measurable_const.add (hBm j)
  rw [lintegral_finsetSum _ (fun G _ => hmG G)]
  have hE : 0 ≤ Cst * Real.exp (-(lam * ℓ)) := mul_nonneg hCst (Real.exp_pos _).le
  set bb := ENNReal.ofReal (B₀ * (Cst * Real.exp (-(lam * ℓ)))) with hbb
  have hb : ∀ H : Finset ℕ, ∫⁻ e, ∏ j ∈ H, B j e ∂μ ≤ bb ^ H.card := by
    intro H
    have hprod : ∀ e, ∏ j ∈ H, B j e = ENNReal.ofReal (B₀ ^ H.card) *
        ENNReal.ofReal (Real.exp (-p * ∑ j ∈ H, (tClock ξ a e (uP j) - tClock ξ a e (uM j)))) := by
      intro e
      rw [hBdef]
      simp only
      rw [← ENNReal.ofReal_prod_of_nonneg (fun j _ => mul_nonneg hB₀ (Real.exp_pos _).le),
        ← ENNReal.ofReal_mul (pow_nonneg hB₀ _), Finset.prod_mul_distrib, Finset.prod_const,
        ← Real.exp_sum, Finset.mul_sum]
    simp_rw [hprod]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    have hgap : ∀ i ∈ H, uM i + 1 ≤ uP i := fun i _ => by linarith [hℓ i]
    have hdj : ∀ i ∈ H, ∀ j ∈ H, i ≠ j → uP i ≤ uM j ∨ uP j ≤ uM i := fun i _ j _ hij => by
      rcases lt_or_gt_of_ne hij with h | h
      · exact Or.inr (hdisj i j h)
      · exact Or.inl (hdisj j i h)
    calc ENNReal.ofReal (B₀ ^ H.card) *
          ∫⁻ e, ENNReal.ofReal (Real.exp (-p * ∑ j ∈ H, (tClock ξ a e (uP j) - tClock ξ a e (uM j)))) ∂μ
        ≤ ENNReal.ofReal (B₀ ^ H.card) * ∏ i ∈ H, ENNReal.ofReal (Cst * Real.exp (-(lam * (uP i - uM i)))) :=
          mul_le_mul_right (hdec H uM uP hgap hdj) _
      _ = bb ^ H.card := by
          simp_rw [hℓ]
          rw [Finset.prod_const, hbb, ENNReal.ofReal_mul hB₀, mul_pow, ENNReal.ofReal_pow hB₀]
  calc ∑ G ∈ (Finset.Icc 1 n).powersetCard m, ∫⁻ e, ∏ j ∈ G, (ENNReal.ofReal A₀ + B j e) ∂μ
      ≤ ∑ G ∈ (Finset.Icc 1 n).powersetCard m, (ENNReal.ofReal A₀ + bb) ^ m := by
        refine Finset.sum_le_sum fun G hG => ?_
        have hc := (Finset.mem_powersetCard.1 hG).2
        refine (lintegral_prod_add_le G hBm _ bb fun H _ => hb H).trans_eq ?_
        rw [hc]
    _ = ((n.choose m : ℕ) : ℝ≥0∞) * (ENNReal.ofReal A₀ + bb) ^ m := by
        rw [Finset.sum_const, Finset.card_powersetCard, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
    _ ≤ 2 ^ n * ENNReal.ofReal (A₀ + B₀ * (Cst * Real.exp (-(lam * ℓ)))) ^ m := by
        rw [hbb, ← ENNReal.ofReal_add hA₀ (mul_nonneg hB₀ hE)]
        refine mul_le_mul_left ?_ _
        exact_mod_cast Nat.choose_le_two_pow n m

end ConformalDimension.Radial.PB12
