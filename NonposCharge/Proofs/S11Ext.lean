import NonposCharge.Proofs.S11ExtC
import NonposCharge.Proofs.S11WinE

/-!
# Lemma 11.15 (`lem:extremal`), near-extremal paths

`window_good`: the event `WinGood` has probability at least `1 - 2^{-(B+1)m}`, by Lemma 11.3(c) with `B + 2` and the property of `C_7`. With `extremal_det` this gives the target
`near_extremal_paths` is the statement of the text.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology TopologicalSpace
open PositiveQMetric HigherDimLQGMetric
open HigherDimLFPP.DGZ (cbox obox)
open scoped NNReal ENNReal

namespace NonposCharge.Proofs

variable {d : ℕ} [NeZero d] {K : NoiseKernel d} {ξ : ℝ} {O : Type*} [MeasurableSpace O] {A : ScaleData d O} {Pi : Measure O}

namespace Ext

theorem window_good (hd : 3 ≤ d) (hξ : 0 < ξ) (hq : charge K ξ ≤ 0) (hS : IsScaleSystem K ξ A Pi) (hN : IsNormalized A Pi)
    {C₇ : ℝ} (hC₇ : IsWindowExponent K ξ A Pi C₇) {B : ℝ} (hB : 1 ≤ B) :
    ∃ L m₀ : ℕ, 1 ≤ L ∧ ∀ᵐ ω ∂Pi, ∀ (V : A.Field K ω) (b m : ℕ), m₀ ≤ m →
      V.windowLaw b {p | ¬ WinGood V ξ (C₇ * √B) L m p} ≤ ENNReal.ofReal ((2 : ℝ) ^ (-((B + 1) * m))) := by
  have hA := hS.toIsScaleFamily
  obtain ⟨-, 𝔊, h𝔊, hG⟩ := hC₇
  obtain ⟨JB, hJB⟩ := hG B hB
  obtain ⟨L, Js, hc⟩ := Win.part_c hd hξ hq hA (ϑ := 1 / 100) ⟨by norm_num, by norm_num⟩ (B + 2)
  refine ⟨max L 1, max 1 (max JB Js), le_max_right _ _, ?_⟩
  filter_upwards [Win.goodO_mem hS hN, h𝔊, hN] with ω h1 h2 h3 V b m hm
  have hm1 : 1 ≤ m := (le_max_left _ _).trans hm
  have e1 := hJB m (((le_max_left _ _).trans (le_max_right _ _)).trans hm) ω h2 V b
  have e2 := hc ω h1 V b m (((le_max_right _ _).trans (le_max_right _ _)).trans hm)
  set S₁ := {p : C(Space d, ℝ) × Triple d | ¬ ∀ l : ℕ, m ≤ l → ∀ x ∈ cbox (0 : Space d) 12, ∀ y, y ∉ obox x ((2 : ℝ) ^ (2 - (l : ℝ))) →
      ENNReal.ofReal ((2 : ℝ) ^ (-(C₇ * √B * l))) ≤ V.winD ξ p (x, y) ∧
        ENNReal.ofReal ((2 : ℝ) ^ (-(C₇ * √B * l))) ≤ V.winE ξ p (x, y)} with hS₁
  set S₂ := {p : C(Space d, ℝ) × Triple d | ¬ ∀ x ∈ cbox (0 : Space d) 12,
      (Set.ncard {j : ℕ | m ≤ j ∧ j ≤ 2 * m ∧ ¬ V.SubCertified ξ L p (centerAt j x) j} : ℝ) ≤ 1 / 100 * m} with hS₂
  have hae : {p | ¬ WinGood V ξ (C₇ * √B) (max L 1) m p} ≤ᵐ[V.windowLaw b] (S₁ ∪ S₂ : Set _) := by
    filter_upwards [Win.ae_window hA V b (hA.regular ω), Win.ae_window hA V b h3.2.1] with p hr hl hp
    by_contra hcon
    obtain ⟨n1, n2⟩ := not_or.1 hcon
    have hw : Continuous fun x => Real.exp (ξ * p.1 x) := Real.continuous_exp.comp (continuous_const.mul p.1.continuous)
    refine hp ⟨weylMet_isLocallyRegular hr.1 hw fun _ => Real.exp_pos _, weylMet_isLocallyRegular hr.2 hw fun _ => Real.exp_pos _, ?_,
      fun l => Win.continuous_winEta V p l, fun x hx => ?_, not_not.1 n1⟩
    · refine Nor.weylMet_mono hr.1 hr.2 (fun x y => ?_) hw fun _ => Real.exp_pos _
      have := hl x y
      rwa [ENNReal.ofReal_one, one_mul] at this
    · refine le_trans (Nat.cast_le.2 (Set.ncard_le_ncard ?_ ((Set.finite_Icc m (2 * m)).subset fun j hj => ⟨hj.1, hj.2.1⟩))) (not_not.1 n2 x hx)
      rintro j ⟨h4, h5, h6⟩
      refine ⟨h4, h5, fun h7 => h6 ?_⟩
      have h8 : 1 ≤ L := h7.one_le
      rwa [max_eq_left h8]
  refine (measure_mono_ae hae).trans ((measure_union_le _ _).trans ((add_le_add e1 e2).trans ?_))
  rw [← ENNReal.ofReal_add (tpos _).le (tpos _).le]
  refine ENNReal.ofReal_le_ofReal ?_
  have hm1' : (1 : ℝ) ≤ m := by exact_mod_cast hm1
  calc (2 : ℝ) ^ (-((B + 2) * m)) + (2 : ℝ) ^ (-((B + 2) * m)) = (2 : ℝ) ^ (1 + -((B + 2) * m)) := by
        rw [Real.rpow_add (by norm_num), Real.rpow_one]; ring
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)

end Ext

/-- **Lemma 11.15** (`lem:extremal`), near-extremal paths, with `γ = C_7 √B`. -/
theorem near_extremal_paths (hd : 3 ≤ d) (hξ : 0 < ξ) (hq : charge K ξ ≤ 0) (hS : IsScaleSystem K ξ A Pi) (hN : IsNormalized A Pi)
    {C₇ : ℝ} (hC₇ : IsWindowExponent K ξ A Pi C₇) {B AQ : ℝ} (hB : 1 ≤ B) (hAQ : 1 ≤ AQ) :
    ∃ (L : ℕ) (Ac θ₁ b₂ : ℝ) (m₀ : ℕ), ExtremalBound K ξ A Pi C₇ B AQ L Ac θ₁ b₂ m₀ := by
  obtain ⟨L, m₁, hL, h⟩ := Ext.window_good hd hξ hq hS hN hC₇ hB
  have hγ : 1 ≤ C₇ * √B := one_le_mul_of_one_le_of_one_le hC₇.1 (Real.one_le_sqrt.2 hB)
  obtain ⟨Ac, θ₁, b₂, m₂, hAc, hθ, hb, h'⟩ := Ext.extremal_det hd hξ K A L hγ hAQ
  refine ⟨L, Ac, θ₁, b₂, max m₁ m₂, hL, hAc, hθ, hb, ?_⟩
  filter_upwards [h] with ω hω V b m hm
  have hsub : {p | ¬ V.ExtremalPaths ξ (C₇ * √B) AQ L Ac θ₁ b₂ m p} ⊆ {p | ¬ Ext.WinGood V ξ (C₇ * √B) L m p} := fun p hp hg =>
    hp (h' ω V p m ((le_max_right _ _).trans hm) hg)
  exact (measure_mono hsub).trans (hω V b m ((le_max_left _ _).trans hm))

end NonposCharge.Proofs
