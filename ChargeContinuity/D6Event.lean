import ChargeContinuity.SkelD2
import ChargeContinuity.SkelPJoinB
import ChargeContinuity.P2Lev
import ChargeContinuity.B10

/-!
# `StD6`: the crossings of a finite list of bands, from `StB9`

`arm_event`: one band `e₁ < |x-z|/r < e₂` in the window `1/200, 12`. `list_event`: a finite list; the number `bs` depends on the list and on the failure probability.
`count`: from the conclusion of `StB10`(ii) on the window `[1,2n]` to levels in `ℕ`.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter
open PositiveQMetric StrongConfluence
open NonposCharge (Setup)
open HigherDimLQGMetric (ann)
open ChargeContinuity.Skel
open scoped ENNReal

namespace ChargeContinuity.D6
variable {d : ℕ}

theorem isOpen_win : IsOpen (ann (0 : Space d) (1 / 200) 12) :=
  (isOpen_lt continuous_const (continuous_norm.comp (continuous_id.sub continuous_const))).inter (isOpen_lt (continuous_norm.comp (continuous_id.sub continuous_const)) continuous_const)

theorem pin_win (hd : 0 < d) : tsupport (pinA d).toFun ⊆ ann 0 (1 / 200) 12 := (tsupport_pinA hd).trans fun x hx => by
  have h1 : 31 / 10 < ‖x - 0‖ ∧ ‖x - 0‖ < 33 / 10 := hx
  exact ⟨by linarith [h1.1], by linarith [h1.2]⟩

/-- **the crossings of a list of bands** at one place: off an event `E` of the window of probability `≤ p'`, each costs `≥ bs·s_t` -/
theorem list_event [NeZero d] {K : NoiseKernel d} (h9 : StB9 d K) (hd : 2 ≤ d) : ∃ pm : ℝ, 0 < pm ∧ ∀ (χ : ℝ → ℝ) (D : ℝ → Distr d → LSCMetric (Space d)) (a b β θ R : ℝ), IsWork K χ D a b β θ R pm pm →
    ∀ lst : Finset (ℝ × ℝ), (∀ e ∈ lst, 1 / 200 < e.1 ∧ e.1 < e.2 ∧ e.2 < 12) → ∀ p' : ℝ, 0 < p' → ∃ bs : ℝ, 0 < bs ∧ ∀ t ∈ Icc a b,
      ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (g : Ω → Distr d) (z : Space d) (r : ℝ), 0 < r → IsFld K P g r →
        ∃ E : Set Ω, Sep.Loc P (restrictionSigma g (ann z (1 / 200 * r) (12 * r))) E ∧ P E ≤ ENNReal.ofReal p' ∧
          ∀ᵐ ω ∂P, ω ∉ E → ∀ e ∈ lst, ENNReal.ofReal (bs * unitS (pinA d) χ t (g ω) z r) ≤ armCost .round (D t (g ω)).toExtMetric z r e.1 e.2 := by
  classical
  obtain ⟨pm, hpm, h⟩ := h9 hd
  refine ⟨pm, hpm, fun χ D a b β θ R hW => ?_⟩
  obtain ⟨cI, hcI, h⟩ := h χ D a b hW.fam hW.pos hW.le
  have hda := hW.data a (left_mem_Icc.2 hW.le)
  intro lst
  induction lst using Finset.induction_on with
  | empty =>
    refine fun _ p' _ => ⟨1, one_pos, fun t _ Ω _ P _ g z r _ _ => ⟨∅, ⟨∅, @MeasurableSet.empty _ (_), EventuallyEq.rfl⟩, by simp, ae_of_all _ fun ω _ e he => absurd he (Finset.notMem_empty e)⟩⟩
  | insert e lst _ ih =>
    intro hl p' hp'
    obtain ⟨bs, hbs, ih⟩ := ih (fun e' he' => hl e' (Finset.mem_insert_of_mem he')) (p' / 2) (by positivity)
    obtain ⟨e1, e2, e3⟩ := hl e (Finset.mem_insert_self _ _)
    have hb : oband .round (0 : Space d) 1 ((1 / 200 + e.1) / 2) ((e.2 + 12) / 2) ⊆ ann 0 (1 / 200) 12 := fun x hx => by
      have h1 : 1 * ((1 / 200 + e.1) / 2) < ‖x - 0‖ ∧ ‖x - 0‖ < 1 * ((e.2 + 12) / 2) := hx
      exact ⟨by linarith [h1.1], by linarith [h1.2]⟩
    obtain ⟨B, b₀, -, hb₀, h⟩ := h .round ((1 / 200 + e.1) / 2) e.1 e.2 ((e.2 + 12) / 2) (by linarith) (by linarith) e2 (by linarith) (pinA d) _ isOpen_win hb (pin_win (by omega)) 1 (p' / 2) θ one_pos (by positivity) hda.theta_pos hda.theta_le
    refine ⟨min bs b₀, lt_min hbs hb₀, fun t ht Ω _ P _ g z r hr hg => ?_⟩
    obtain ⟨E, hE, hE', hE2⟩ := ih t ht P g z r hr hg
    obtain ⟨G, ⟨F, hF, hGF⟩, hG, hgood⟩ := h β {t} {t} R R hW.beta_nonneg hW.beta_lt (hW.data t ht) (hW.data t ht) P g z r hr hg
    refine ⟨E ∪ Gᶜ, P2.loc_union hE ⟨Fᶜ, (restrictionSigma_mono g (PJoin.mv_ann_subset z hr) _ hF).compl, hGF.compl⟩, (measure_union_le _ _).trans ((add_le_add hE' hG).trans_eq (by rw [← ENNReal.ofReal_add (by positivity) (by positivity), add_halves])), ?_⟩
    filter_upwards [hE2, hgood] with ω h1 h2 h3 e' he'
    have hu := (unitS_pos (pinA d) χ t (g ω) z hr).le
    rcases Finset.mem_insert.1 he' with rfl | he'
    · refine le_iInf₂ fun Q u => le_iInf₂ fun v hQ => ?_
      exact (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (min_le_right _ _) hu)).trans ((h2 (by_contra fun h4 => h3 (Or.inr h4))).arm t (Or.inl rfl) Q u v hQ)
    · exact (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (min_le_left _ _) hu)).trans (h1 (fun h4 => h3 (Or.inl h4)) e' he')

open Classical in
/-- counting on `[1,2n]`: a fraction `1/16` of the levels -/
theorem count {n : ℕ} {Bad : ℤ → Prop} (h : (Nat.card {j : ℤ // j ∈ Finset.Icc (1 : ℤ) (2 * n) ∧ Bad j} : ℝ) ≤ 1 / 16 * (Finset.Icc (1 : ℤ) (2 * n)).card) :
    (((Finset.Icc 1 (2 * n)).filter fun j : ℕ => Bad (j : ℤ)).card : ℝ) ≤ 1 / 8 * n := by
  have e : ((Finset.Icc (1 : ℤ) (2 * n)).card : ℝ) = 2 * n := by rw [Int.card_Icc, show ((2 * n : ℤ) + 1 - 1).toNat = 2 * n by omega]; push_cast; ring
  rw [e, B10.natCard_eq] at h
  refine le_trans (Nat.cast_le.2 (Finset.card_le_card_of_injOn (fun i : ℕ => (i : ℤ)) (fun i hi => ?_) fun i _ j _ hij => Int.ofNat_inj.1 hij)) (h.trans_eq (by ring))
  have h2 := Finset.mem_filter.1 hi
  have h3 := Finset.mem_Icc.1 h2.1
  exact Finset.mem_filter.2 ⟨Finset.mem_Icc.2 ⟨show (1 : ℤ) ≤ (i : ℤ) by omega, show (i : ℤ) ≤ 2 * n by omega⟩, h2.2⟩

end ChargeContinuity.D6
