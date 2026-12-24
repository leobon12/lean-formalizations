import ChargeContinuity.SkelB2

/-!
# Derivations between the steps of Section 5 with `StB9` and `StB10`

`StB9` is used in `StP2` and `StP7` for the round band `6r, 7r` with the buffer `5.5r, 8r`, the pin `pinA` and `T = {t}`, `T' = {s}`.
* `mixed_of_bandGood`: `StB9` for the pair gives the mixed level of `StP1`, (H1): cost `≤ η ℓ_E + B' ℓ_D` with `η = R'ζe`, `B' = R'e(ζ + B/b₀)`, if `s_s ≤ e·s_t`. (H2) is `BandGood.same` of `SkelB2`.
* `bad_events`: the exceptional events of `StB9` are events as `StB10` asks for them (windows `α = 1/200`, `α' = 12`).
* `isFld_of_work`: the work fields of Section 5 are fields in the sense of `StB9`, `StB10`.
The words `MixLvl`, `IsWork` of `SkelPDef` are not used here. With the weight `w ≤ 2w(p)`, `w ≥ w(p)/2` near the band the numbers get a factor `4`.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory TopologicalSpace Set Filter Topology
open PositiveQMetric StrongConfluence
open HigherDimLQGMetric (ann)
open scoped Distributions ENNReal NNReal

namespace ChargeContinuity.Skel.PJoin

variable {d : ℕ}

/-- **`StB9` → (H1) of `StP1`**, without weight -/
theorem mixed_of_bandGood {E : ℝ → ExtMetric (Space d)} {s : ℝ → ℝ} {t t' cI ζ B b₀ R' κ : ℝ} {σ : Sh} {z : Space d} {r b₁' b₁ b₂ b₂' : ℝ} (h : BandGood E s {t} {t'} cI ζ B b₀ R' σ z r b₁' b₁ b₂ b₂') (hc : |t - t'| ≤ cI) (hs : 0 < s t) (hs' : 0 < s t')
    (hκ : s t' ≤ Real.exp κ * s t) (hζ : 0 ≤ ζ) (hB : 0 ≤ B) (hb : 0 < b₀) (hR : 0 ≤ R') {Q : ℝ → Space d} {u v : ℝ} {Q' : ℝ → Space d} {u' v' : ℝ} (hQ : IsArm σ (E t) z r b₁ b₂ Q u v) (hQ' : IsArm σ (E t') z r b₁ b₂ Q' u' v') :
    Join (E t') (oband σ z r b₁' b₂') Q u v Q' u' v' (ENNReal.ofReal (R' * ζ) * (E t').len Q' u' v' + ENNReal.ofReal (R' * Real.exp κ * (ζ + B / b₀)) * (E t).len Q u v) := by
  obtain ⟨x, hx, y, hy, h1⟩ := h.join t rfl t' rfl hc Q u v Q' u' v' hQ hQ'
  refine ⟨x, hx, y, hy, h1.trans ?_⟩
  have h2 := h.arm t (Or.inl rfl) Q u v hQ
  have hp0 : 0 ≤ ((E t).len Q u v).toReal := ENNReal.toReal_nonneg
  have hq0 : 0 ≤ ((E t').len Q' u' v').toReal := ENNReal.toReal_nonneg
  rw [← ENNReal.ofReal_toReal hQ.finite] at h2 ⊢
  rw [← ENNReal.ofReal_toReal hQ'.finite]
  generalize ((E t).len Q u v).toReal = p at *
  generalize ((E t').len Q' u' v').toReal = q at *
  rw [ENNReal.ofReal_le_ofReal_iff hp0] at h2
  have he := Real.exp_pos κ
  rw [← ENNReal.ofReal_div_of_pos hs, ← ENNReal.ofReal_div_of_pos hs', ← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_mul hζ, ← ENNReal.ofReal_add (by positivity) hB, ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have h3 : s t' * (p / s t) ≤ Real.exp κ * p := by
    rw [mul_div_assoc', div_le_iff₀ hs]
    nlinarith [mul_le_mul_of_nonneg_right hκ hp0]
  have h4 : s t' * B ≤ Real.exp κ * (B / b₀) * p := by
    have h5 : s t ≤ p / b₀ := by rw [le_div_iff₀ hb]; linarith
    calc s t' * B ≤ Real.exp κ * (p / b₀) * B := mul_le_mul_of_nonneg_right (hκ.trans (mul_le_mul_of_nonneg_left h5 he.le)) hB
      _ = Real.exp κ * (B / b₀) * p := by ring
  have h6 : s t' * R' * (ζ * (p / s t + q / s t') + B) = R' * (ζ * (s t' * (p / s t)) + ζ * q + s t' * B) := by field_simp
  rw [h6, show R' * ζ * q + R' * Real.exp κ * (ζ + B / b₀) * p = R' * (ζ * (Real.exp κ * p) + ζ * q + Real.exp κ * (B / b₀) * p) by ring]
  exact mul_le_mul_of_nonneg_left (by linarith [mul_le_mul_of_nonneg_left h3 hζ]) hR

/-- the window of `StB10` at `(z,r)` as an image of the window at `(0,1)` -/
theorem mv_ann_subset (z : Space d) {r : ℝ} (hr : 0 < r) : mv z r (ann 0 (1 / 200) 12) ⊆ ann z (1 / 200 * r) (12 * r) := by
  rintro _ ⟨x, hx, rfl⟩
  have h1 : 1 / 200 < ‖x - 0‖ ∧ ‖x - 0‖ < 12 := hx
  rw [sub_zero] at h1
  change 1 / 200 * r < ‖z + r • x - z‖ ∧ ‖z + r • x - z‖ < 12 * r
  rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hr.le]
  constructor <;> nlinarith [h1.1, h1.2]

/-- **`StB9` → `StB10`.** The numbers `B`, `b₀` come after `ζ`, `p'` and before `t`, `s`, the field, the place and the scale; the exceptional event `E` at `(z,r)` has probability `≤ p'` and lies in the window of `StB10`. -/
theorem bad_events [NeZero d] {K : NoiseKernel d} (h9 : StB9 d K) (hd : 2 ≤ d) : ∃ pm : ℝ, 0 < pm ∧ ∀ (χ : ℝ → ℝ) (D : ℝ → Distr d → LSCMetric (Space d)) (a b β θ R : ℝ), IsFam K χ D → 0 < a → a ≤ b → 0 ≤ β → β < √(2 * d) → 0 < θ → θ ≤ 1 →
    (∀ t ∈ Icc a b, IsSimData K χ D β (Icc a b) {t} θ R pm pm) → ∃ cI : ℝ, 0 < cI ∧ ∀ ζ p' : ℝ, 0 < ζ → 0 < p' → ∃ B b₀ : ℝ, 0 < B ∧ 0 < b₀ ∧ ∀ t ∈ Icc a b, ∀ s ∈ Icc a b,
      ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (g : Ω → Distr d) (z : Space d) (r : ℝ), 0 < r → IsFld K P g r →
        ∃ E : Set Ω, Sep.Loc P (restrictionSigma g (ann z (1 / 200 * r) (12 * r))) E ∧ P E ≤ ENNReal.ofReal p' ∧
          ∀ᵐ ω ∂P, ω ∉ E → BandGood (fun t => (D t (g ω)).toExtMetric) (fun t => unitS (pinA d) χ t (g ω) z r) {t} {s} cI ζ B b₀ R .round z r (11 / 2) 6 7 8 := by
  obtain ⟨pm, hpm, h⟩ := h9 hd
  refine ⟨pm, hpm, fun χ D a b β θ R hD ha hab hβ hβ' hθ hθ' hdat => ?_⟩
  obtain ⟨cI, hcI, h⟩ := h χ D a b hD ha hab
  refine ⟨cI, hcI, fun ζ p' hζ hp => ?_⟩
  have hV : IsOpen (ann (0 : Space d) (1 / 200) 12) :=
    (isOpen_lt continuous_const (continuous_norm.comp (continuous_id.sub continuous_const))).inter (isOpen_lt (continuous_norm.comp (continuous_id.sub continuous_const)) continuous_const)
  have hb : oband .round (0 : Space d) 1 (11 / 2) 8 ⊆ ann 0 (1 / 200) 12 := fun x hx => by
    have h1 : 1 * (11 / 2) < ‖x - 0‖ ∧ ‖x - 0‖ < 1 * 8 := hx
    exact ⟨by linarith [h1.1], by linarith [h1.2]⟩
  have hη : tsupport (pinA d).toFun ⊆ ann 0 (1 / 200) 12 := (tsupport_pinA (by omega)).trans fun x hx => by
    have h1 : 31 / 10 < ‖x - 0‖ ∧ ‖x - 0‖ < 33 / 10 := hx
    exact ⟨by linarith [h1.1], by linarith [h1.2]⟩
  obtain ⟨B, b₀, hB, hb₀, h⟩ := h .round (11 / 2) 6 7 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (pinA d) _ hV hb hη ζ p' θ hζ hp hθ hθ'
  refine ⟨B, b₀, hB, hb₀, fun t ht s hs Ω _ P _ g z r hr hg => ?_⟩
  obtain ⟨G, ⟨F, hF, hGF⟩, hG, hgood⟩ := h β {t} {s} R R hβ hβ' (hdat t ht) (hdat s hs) P g z r hr hg
  exact ⟨Gᶜ, ⟨Fᶜ, (restrictionSigma_mono g (mv_ann_subset z hr) _ hF).compl, hGF.compl⟩, hG, by filter_upwards [hgood] with ω h1 h2 using h1 (not_notMem.1 h2)⟩

/-- **the work fields are fields in the sense of `StB9`, `StB10`** at every scale (the hypothesis is `IsWorkField S g` of `SkelPDef`, written out) -/
theorem isFld_of_work [NeZero d] (hd : 2 ≤ d) {K : NoiseKernel d} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} (S : NonposCharge.Setup K P) {g : Ω → Distr d} (hg : g = S.h ∨ g = fun ω => pinF (pinA d) (S.h ω) 0 1) (r : ℝ) : IsFld K P g r := by
  have h : AllChargeCovariance.IsWholeSpaceField S.h P := (A2.isSpherePinnedField_h hd S).field
  rcases hg with rfl | rfl
  · exact Or.inl h
  · exact Or.inl (Pin.isPinnedField_repin (pinA d) (Pin.field_iff.2 ((Pin.field_iff.1 h).affineComp one_pos 0))).field

end ChargeContinuity.Skel.PJoin
