import ChargeContinuity.SkelR
import ChargeContinuity.SkelR2

/-!
# Tools for the derivation of `StR8` from `StR1`, …, `SkelRCount`

* `RNode.and`, `RNode.imp`: steps with the frame of Section 7 are combined (minimum of `p₀`, `p₁`, maximum of `b₀`, `b₁`).
* `fsum`: support, one term at a time, Cameron–Martin norm.
* `isCnd_of_isSup`: supplied sites (`StR2`) satisfy the hypotheses of `StR3`.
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

variable {d : ℕ}

theorem isCal_mono {b₁ b₁' : ℝ} {w : Space d → ℝ} {Pw p : ℝ} {η : PinDensity (Space d)} (h : IsCal b₁ w Pw p η) (hb : b₁' ≤ b₁) : IsCal b₁' w Pw p η :=
  { h with lower := by linarith [h.lower] }

section Frame
variable [NeZero d]

theorem rnode_and {B B' : NoiseKernel d → (ℝ → ℝ) → (ℝ → Distr d → LSCMetric (Space d)) → ℝ → ℝ → PinDensity (Space d) → (Space d → ℝ) → Prop} (h : RNode d B) (h' : RNode d B') :
    RNode d fun K χ D a b φ w₀ => B K χ D a b φ w₀ ∧ B' K χ D a b φ w₀ := by
  intro K
  obtain ⟨p₀, p₁, h0, h1, h⟩ := h K
  obtain ⟨p₀', p₁', h0', h1', h'⟩ := h' K
  refine ⟨min p₀ p₀', min p₁ p₁', lt_min h0 h0', lt_min h1 h1', fun χ a b => ?_⟩
  obtain ⟨b₀, h⟩ := h χ a b
  obtain ⟨b₀', h'⟩ := h' χ a b
  refine ⟨max b₀ b₀', fun D β θ R hW wB Pw pw η hc hC φ => ?_⟩
  obtain ⟨b₁, h⟩ := h D β θ R (hW.mono (min_le_left _ _) (min_le_left _ _)) wB Pw pw η (isCal_mono hc (le_max_left _ _)) hC φ
  obtain ⟨b₁', h'⟩ := h' D β θ R (hW.mono (min_le_right _ _) (min_le_right _ _)) wB Pw pw η (isCal_mono hc (le_max_right _ _)) hC φ
  exact ⟨max b₁ b₁', fun w₀ p hp hw => ⟨h w₀ p ((le_max_left _ _).trans_lt hp) hw, h' w₀ p ((le_max_right _ _).trans_lt hp) hw⟩⟩

theorem rnode_imp {B B' : NoiseKernel d → (ℝ → ℝ) → (ℝ → Distr d → LSCMetric (Space d)) → ℝ → ℝ → PinDensity (Space d) → (Space d → ℝ) → Prop} (h : RNode d B)
    (hB : ∀ K χ D a b φ w₀ (β θ R p₀ p₁ : ℝ), IsWork K χ D a b β θ R p₀ p₁ → B K χ D a b φ w₀ → B' K χ D a b φ w₀) : RNode d B' := by
  intro K
  obtain ⟨p₀, p₁, h0, h1, h⟩ := h K
  refine ⟨p₀, p₁, h0, h1, fun χ a b => ?_⟩
  obtain ⟨b₀, h⟩ := h χ a b
  refine ⟨b₀, fun D β θ R hW wB Pw pw η hc hC φ => ?_⟩
  obtain ⟨b₁, h⟩ := h D β θ R hW wB Pw pw η hc hC φ
  exact ⟨b₁, fun w₀ p hp hw => hB K χ D a b φ w₀ β θ R p₀ p₁ hW (h w₀ p hp hw)⟩

end Frame

/-! ### The sum of the shifts -/

theorem fsum_apply (Z : Finset (Space d × C(Space d, ℝ))) (r : ℝ) (x : Space d) : fsum Z r x = ∑ p ∈ Z, p.2 (r⁻¹ • (x - p.1)) := by
  rw [fsum, ContinuousMap.sum_apply]; rfl

/-- shifts of the list, centres of one bin: every centre carries at most one shift -/
structure IsLbl (r : ℝ) (Z : Finset (Space d × C(Space d, ℝ))) : Prop where
  shell : ∀ p ∈ Z, 139 / 100 ≤ ‖p.1‖ ∧ ‖p.1‖ ≤ 161 / 100
  apart : ∀ p ∈ Z, ∀ p' ∈ Z, p ≠ p' → 24 * r < ‖p.1 - p'.1‖
  support : ∀ p ∈ Z, ∀ x, p.2 x ≠ 0 → 1 / 20 < ‖x‖ ∧ ‖x‖ < 1

theorem lt_of_ne {f : C(Space d, ℝ)} (hf : ∀ x, f x ≠ 0 → 1 / 20 < ‖x‖ ∧ ‖x‖ < 1) {r : ℝ} (hr : 0 < r) {x z : Space d} (h : f (r⁻¹ • (x - z)) ≠ 0) : ‖x - z‖ < r := by
  have := (hf _ h).2
  rwa [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hr), inv_mul_lt_iff₀ hr, mul_one] at this

/-- at every point at most one term of `f_Z` is not zero -/
theorem IsLbl.one_term {r : ℝ} {Z : Finset (Space d × C(Space d, ℝ))} (h : IsLbl r Z) (hr : 0 < r) (x : Space d) :
    fsum Z r x = 0 ∨ ∃ p ∈ Z, ‖x - p.1‖ < r ∧ fsum Z r x = p.2 (r⁻¹ • (x - p.1)) := by
  classical
  rw [fsum_apply]
  by_cases h0 : ∀ p ∈ Z, p.2 (r⁻¹ • (x - p.1)) = 0
  · exact Or.inl (Finset.sum_eq_zero h0)
  · push Not at h0
    obtain ⟨p, hp, hne⟩ := h0
    have h1 := lt_of_ne (h.support p hp) hr hne
    refine Or.inr ⟨p, hp, h1, Finset.sum_eq_single p (fun p' hp' hpp => ?_) fun hp' => absurd hp hp'⟩
    by_contra h2
    have h3 := lt_of_ne (h.support p' hp') hr h2
    have h4 := h.apart p' hp' p hp hpp
    have h5 : ‖p'.1 - p.1‖ ≤ ‖x - p.1‖ + ‖x - p'.1‖ := by
      rw [show p'.1 - p.1 = (x - p.1) - (x - p'.1) by abel]; exact norm_sub_le _ _
    linarith

theorem IsLbl.supp {r : ℝ} {Z : Finset (Space d × C(Space d, ℝ))} (h : IsLbl r Z) (hr : 0 < r) (hr' : r ≤ 1 / 240) {x : Space d} (hx : fsum Z r x ≠ 0) : 6 / 5 < ‖x‖ ∧ ‖x‖ < 9 / 5 := by
  rcases h.one_term hr x with h0 | ⟨p, hp, h1, -⟩
  · exact absurd h0 hx
  · obtain ⟨h2, h3⟩ := h.shell p hp
    have h4 := norm_sub_norm_le p.1 x
    have h5 := norm_sub_norm_le x p.1
    rw [norm_sub_rev] at h4
    constructor <;> linarith

theorem IsLbl.unit {r : ℝ} {Z : Finset (Space d × C(Space d, ℝ))} (h : IsLbl r Z) (hr : 0 < r) (hr' : r ≤ 1 / 240) (x : Space d) (hx : ‖x‖ = 1) : fsum Z r x = 0 := by
  by_contra h0
  have := (h.supp hr hr' h0).1
  rw [hx] at this; norm_num at this

theorem IsLbl.exp_mem {r t lam : ℝ} {Z : Finset (Space d × C(Space d, ℝ))} (h : IsLbl r Z) (hr : 0 < r) (h0 : 0 < lam) (h1 : lam ≤ 1) (hf : ∀ p ∈ Z, ∀ x, lam ≤ Real.exp (t * p.2 x) ∧ Real.exp (t * p.2 x) ≤ lam⁻¹) (x : Space d) :
    lam ≤ Real.exp (t * fsum Z r x) ∧ Real.exp (t * fsum Z r x) ≤ lam⁻¹ := by
  rcases h.one_term hr x with h2 | ⟨p, hp, -, h2⟩
  · rw [h2, mul_zero, Real.exp_zero]; exact ⟨h1, (one_le_inv₀ h0).2 h1⟩
  · rw [h2]; exact hf p hp _

theorem isCM_fsum {r M : ℝ} (hr : 0 < r) {Z : Finset (Space d × C(Space d, ℝ))} (h : ∀ p ∈ Z, IsCMBounded p.2 M) : IsCMBounded (d := d) (fsum Z r) (Z.card * M) := by
  have h1 := IsCMBounded.sum (d := d) Z (F := fun p x => p.2 (r⁻¹ • (x - p.1))) (C := fun _ => M) (fun p _ => by fun_prop) fun p hp => (h p hp).comp_affine p.2.continuous hr p.1
  rw [Finset.sum_const, nsmul_eq_mul] at h1
  rwa [show (⇑(fsum Z r) : Space d → ℝ) = fun x => ∑ p ∈ Z, p.2 (r⁻¹ • (x - p.1)) from funext (fsum_apply Z r)]

/-! ### Supplied sites are candidates for `StR3` -/

theorem isCnd_of_isSup {D E : ℝ → Distr d → LSCMetric (Space d)} {t s : ℝ} {g : Distr d} {w₀ : Space d → ℝ} {F : Fix} {v bv ρ r u u₁ u₂ : ℝ} {P : ℝ → Space d} {𝒩 : Finset (Space d)} (hA : 0 ≤ F.A₀) (ha : 0 ≤ F.a₀) (hρ : ρ ≤ 1 / 20)
    (hP : IsMin (dz D t g) w₀ (annA d) P u₁ u₂) (hc : Collars (P u₁) (P u₂)) (hU : wlen (dz D t g) w₀ P u₁ u₂ ≤ ENNReal.ofReal F.U₀) (hap : ∀ z ∈ 𝒩, ∀ z' ∈ 𝒩, z ≠ z' → 24 * r < ‖z - z'‖)
    (h : ∀ z ∈ 𝒩, ∃ f : C(Space d, ℝ), IsSup (dm D t g) (dm E s g) w₀ F v bv ρ r u P u₁ u₂ z f) : IsCnd (dz D t g) F r u P u₁ u₂ 𝒩 where
  shell z hz := by obtain ⟨f, σ, -, -, h1, -⟩ := h z hz; exact h1.shell
  apart := hap
  visit z hz := by obtain ⟨f, σ, -, -, -, h1, -⟩ := h z hz; exact h1
  cross z hz := by
    obtain ⟨f, σ, h1, -, h2, -⟩ := h z hz
    have h3 := h2.cross
    rw [dm_zero] at h3
    exact (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left h1 ha)).trans h3
  span z hz := by
    obtain ⟨f, σ, -, h1, h2, -⟩ := h z hz
    have h3 := h2.span 0 (fun _ _ _ => rfl) offShell_zero P u₁ u₂
    rw [dm_zero] at h3
    have h4 := abs_le.1 hc.1
    have h5 := abs_le.1 hc.2
    have h6 := norm_sub_norm_le z (P u₁)
    have h7 := norm_sub_norm_le (P u₂) z
    rw [norm_sub_rev] at h6
    refine (h3 hP (by linarith [h2.shell.1]) (by linarith [h2.shell.2]) hU).trans (ENNReal.ofReal_le_ofReal ?_)
    nlinarith

end ChargeContinuity.SkelR
