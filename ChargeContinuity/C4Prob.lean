import ChargeContinuity.SkelPJoinB
import ChargeContinuity.B10

/-!
# `StC4`, part 3: many good bands

`many_good` (from `StB9` and `StB10`): for the field `X` and one parameter `t ∈ [a,b]` with (low) for `θ = 1` and (up) for `R`: off probability `Ce^{-n}`, about every point `x` of a bounded region at least half of the scales `r_j = A^{-j}`, `n < j ≤ 2n`, `A = 2^{J₀}`, carry a site `z`, `|z - x| ≤ r_j/4`, whose band `r_j ≤ |·-z| ≤ 2r_j` has the
joining property at the relative cost `C₀R`. `C₀`, `C`, `A`, `n₀` do not depend on `R`, `t` or the noise. (`PJoin.bad_events` cannot be used: there `R` comes before `B`, `b₀`.)
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology
open PositiveQMetric StrongConfluence
open NonposCharge (Setup)
open HigherDimLQGMetric (ann)
open ChargeContinuity.Skel
open scoped Distributions ENNReal NNReal

namespace ChargeContinuity.C4
variable {d : ℕ}

/-- any two arms of the band `[r,2r]` about `z` are joined in the buffer `(r/2,3r)` at the relative cost `q` -/
def Good (D : ExtMetric (Space d)) (q : ℝ) (z : Space d) (r : ℝ) : Prop := ∀ (P : ℝ → Space d) (u v : ℝ) (P' : ℝ → Space d) (u' v' : ℝ), IsArm .round D z r 1 2 P u v → IsArm .round D z r 1 2 P' u' v' →
  Join D (oband .round z r (1 / 2) 3) P u v P' u' v' (ENNReal.ofReal q * (D.len P u v + D.len P' u' v'))

theorem many_good [NeZero d] {K : NoiseKernel d} (h9 : StB9 d K) (hd : 2 ≤ d) : ∃ pm : ℝ, 0 < pm ∧ ∀ (χ : ℝ → ℝ) (D : ℝ → Distr d → LSCMetric (Space d)) (a b β ρ : ℝ), IsFam K χ D → 0 < a → a ≤ b → 0 ≤ β → β < √(2 * d) → 0 ≤ ρ →
    ∃ (J₀ n₀ : ℕ) (C₀ C : ℝ), 2 ≤ J₀ ∧ 0 < C₀ ∧ 0 < C ∧ ∀ t R : ℝ, IsSimData K χ D β (Icc a b) {t} 1 R pm pm → ∀ {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} (S : Setup K P) (n : ℕ), n₀ ≤ n → Off P (C * Real.exp (-n)) fun ω =>
      ∀ x : Space d, ‖x‖ ≤ ρ → ∃ (J : Finset ℤ) (z : ℤ → Space d), J ⊆ Finset.Icc ((n : ℤ) + 1) (2 * n) ∧ (n : ℝ) / 2 ≤ J.card ∧ ∀ j ∈ J, ‖z j - x‖ ≤ ((2 : ℝ) ^ J₀) ^ (-j) / 4 ∧ Good (D t (S.Hfine ω)).toExtMetric (R * C₀) (z j) (((2 : ℝ) ^ J₀) ^ (-j)) := by
  classical
  obtain ⟨pm, hpm, h9⟩ := h9 hd
  refine ⟨pm, hpm, fun χ D a b β ρ hD ha hab hβ hβ' hρ => ?_⟩
  have hd0 : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  obtain ⟨s₀, A₀, hs₀, hA₀, h10⟩ := B10.main K hd (1 / 200) 12 (by norm_num) (by norm_num)
  obtain ⟨J₁, hJ₁⟩ := pow_unbounded_of_one_lt A₀ (one_lt_two (α := ℝ))
  set J₀ : ℕ := max J₁ 2
  set A : ℝ := (2 : ℝ) ^ J₀ with hA
  have hAA : A₀ ≤ A := hJ₁.le.trans (pow_le_pow_right₀ one_le_two (le_max_left _ _))
  have hA1 : 1 < A := hA₀.trans_le hAA
  have hA0 : 0 < A := by linarith
  set s : ℝ := min s₀ (1 / (4 * d))
  have hs : 0 < s := lt_min hs₀ (by positivity)
  obtain ⟨p, hp, h10⟩ := h10 s A hs (min_le_left _ _) hAA (1 / 2) 1 (by norm_num) zero_le_one
  obtain ⟨C, n₀, hC, -, h10⟩ := h10 ρ hρ
  obtain ⟨cI, hcI, h9⟩ := h9 χ D a b hD ha hab
  have hV : IsOpen (ann (0 : Space d) (1 / 200) 12) :=
    (isOpen_lt continuous_const (continuous_norm.comp (continuous_id.sub continuous_const))).inter (isOpen_lt (continuous_norm.comp (continuous_id.sub continuous_const)) continuous_const)
  have hb : oband .round (0 : Space d) 1 (1 / 2) 3 ⊆ ann 0 (1 / 200) 12 := fun x hx => by
    have h1 : 1 * (1 / 2) < ‖x - 0‖ ∧ ‖x - 0‖ < 1 * 3 := hx
    exact ⟨by linarith [h1.1], by linarith [h1.2]⟩
  have hη : tsupport (pinA d).toFun ⊆ ann 0 (1 / 200) 12 := (tsupport_pinA (by omega)).trans fun x hx => by
    have h1 : 31 / 10 < ‖x - 0‖ ∧ ‖x - 0‖ < 33 / 10 := hx
    exact ⟨by linarith [h1.1], by linarith [h1.2]⟩
  obtain ⟨B, b₀, hB, hb₀, h9⟩ := h9 .round (1 / 2) 1 2 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (pinA d) _ hV hb hη 1 p 1 one_pos hp one_pos le_rfl
  refine ⟨J₀, n₀, 1 + B / b₀, C, le_max_right _ _, by positivity, hC, fun t R hdat Ω _ P S n hn => ?_⟩
  have := S.isProbabilityMeasure
  have hR : 0 ≤ R := zero_le_one.trans hdat.one_le_R
  let E : Space d → ℤ → Set Ω := fun z j => {ω | ¬ Good (D t (S.Hfine ω)).toExtMetric (R * (1 + B / b₀)) z (A ^ (-j))}
  -- the exceptional sets are contained, up to null sets, in events of `StB9`; `StB10` is used with these events
  have hex : ∀ (z : Space d) (j : ℤ), j ∈ Finset.Icc (1 : ℤ) (2 * n) → ∃ E' : Set Ω, Sep.Loc P (restrictionSigma S.Hfine (ann z (1 / 200 * A ^ (-j)) (12 * A ^ (-j)))) E' ∧ P E' ≤ ENNReal.ofReal p ∧ E z j ⊆ E' := fun z j hj => by
    have hr : 0 < A ^ (-j) := zpow_pos hA0 _
    have hr1 : A ^ (-j) ≤ 1 := zpow_le_one_of_nonpos₀ hA1.le (by have := (Finset.mem_Icc.1 hj).1; omega)
    obtain ⟨G, ⟨F, hF, hGF⟩, hG, hgood⟩ := h9 β {t} {t} R R hβ hβ' hdat hdat P S.Hfine z _ hr (Or.inr ⟨hr1, S, rfl⟩)
    have hsub : ∀ᵐ ω ∂P, ω ∈ G → ω ∉ E z j := by
      filter_upwards [hgood] with ω h1 hω
      exact not_not.2 fun P₁ u v P₂ u' v' hP hP' => (h1 hω).same rfl rfl hcI.le (unitS_pos _ _ _ _ _ hr) zero_le_one hB.le hb₀ hR hP hP'
    refine ⟨Gᶜ ∪ E z j, ⟨Fᶜ, (restrictionSigma_mono S.Hfine (PJoin.mv_ann_subset z hr) _ hF).compl, ?_⟩, ?_, subset_union_right⟩
    · refine EventuallyEq.trans ?_ hGF.compl
      filter_upwards [hsub] with ω h1
      refine propext ⟨fun h => h.elim id fun h2 h3 => h1 h3 h2, Or.inl⟩
    · refine (measure_mono_ae ?_).trans hG
      filter_upwards [hsub] with ω h1 h
      exact h.elim id fun h2 h3 => h1 h3 h2
  choose! E' hE1 hE2 hE3 using hex
  have h := h10 P S.Hfine (Or.inr ⟨le_rfl, S, rfl⟩) n E' hn fun j hj z => ⟨hE1 z j hj, hE2 z j hj⟩
  rw [neg_one_mul] at h
  refine h.mono fun ω hω x hx => ?_
  have hcard : (Finset.Icc ((n : ℤ) + 1) (2 * n)).card = n := by rw [Int.card_Icc]; omega
  have h1 := hω x hx (n + 1) (2 * n) (by omega) le_rfl (by rw [hcard]; linarith [Nat.cast_nonneg (α := ℝ) n])
  rw [B10.natCard_eq, hcard] at h1
  refine ⟨(Finset.Icc ((n : ℤ) + 1) (2 * n)).filter fun j => ω ∉ E' (Sep.site s A (2 * n) j x) j, fun j => Sep.site s A (2 * n) j x, Finset.filter_subset _ _, ?_, fun j hj => ?_⟩
  · have h2 := Finset.card_filter_add_card_filter_not (s := Finset.Icc ((n : ℤ) + 1) (2 * n)) (fun j => ω ∈ E' (Sep.site s A (2 * n) j x) j)
    rw [hcard] at h2
    have h3 : ((Finset.filter (fun j => ω ∈ E' (Sep.site s A (2 * n) j x) j) (Finset.Icc ((n : ℤ) + 1) (2 * n))).card : ℝ) + (Finset.filter (fun j => ω ∉ E' (Sep.site s A (2 * n) j x) j) (Finset.Icc ((n : ℤ) + 1) (2 * n))).card = n := by exact_mod_cast h2
    linarith
  · obtain ⟨hj1, hj2⟩ := Finset.mem_filter.1 hj
    have hj3 := Finset.mem_Icc.1 hj1
    refine ⟨(Sep.norm_site_sub_le hs hA1.le hj3.2 x).trans ?_, not_not.1 fun h => hj2 (hE3 _ j (Finset.mem_Icc.2 ⟨by omega, hj3.2⟩) h)⟩
    have h4 : d * s ≤ 1 / 4 := by
      calc d * s ≤ d * (1 / (4 * d)) := mul_le_mul_of_nonneg_left (min_le_right _ _) hd0.le
        _ = 1 / 4 := by field_simp
    have h5 : 0 < A ^ (-j) := zpow_pos hA0 _
    nlinarith

end ChargeContinuity.C4
