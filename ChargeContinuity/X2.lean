import ChargeContinuity.X2Med
import ChargeContinuity.B3
import ChargeContinuity.B5Main
import ChargeContinuity.B6Main
import ChargeContinuity.SkelCB
import ChargeContinuity.SkelSU

/-!
# Uniform joining on compact sets of parameters

`main (hd) (hB9 : ∀ K, StB9 d K) (hC11 : StC11 d) : StX2 d`. The other steps which are used (`StA2`, `StA4u`, `StB1` to `StB7`) are imported.

The pin of `StB9` is arbitrary, so it is taken to be the density `Nrm.rho0 d` of the average in `Nrm.unit`. Then the two units are equal (`unitS_rho0`).
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory TopologicalSpace Set Filter Topology
open PositiveQMetric StrongConfluence
open NonposCharge (Setup intDist intSetDist)
open ChargeContinuity.Skel
open scoped Distributions ENNReal NNReal

namespace ChargeContinuity.X2

variable {d : ℕ} [NeZero d] {K : NoiseKernel d}

/-! ### The units -/

omit [NeZero d] in
/-- the unit of `StB9` for the pin `ρ₀` is the unit of the statement -/
theorem unitS_rho0 (χ : ℝ → ℝ) {ξ : ℝ} (hξ : 0 < ξ) (g : Distr d) (z : Space d) (r : ℝ) : unitS (Nrm.rho0 d) χ ξ g z r = Nrm.unit ξ (χ ξ / ξ) g r z := by
  rw [unitS, Nrm.unit, mul_div_cancel₀ _ hξ.ne']; rfl

/-- **The factor between the units of Section 2 and (N)** is bounded above and below, uniformly in the parameter: `L ≤ κ ≤ M`. -/
theorem factor (hd : 2 ≤ d) : ∃ pm : ℝ, 0 < pm ∧ ∀ b Λ R : ℝ, 1 ≤ R → ∃ L M : ℝ, 0 < L ∧ 0 < M ∧
    ∀ (χ : ℝ → ℝ) (D : ℝ → Distr d → LSCMetric (Space d)) (κ : ℝ → ℝ) (hκ : ∀ t, 0 < κ t) (β t : ℝ), IsMetricAssignment K t (χ t) (D t) → IsNormalized (D t) →
      IsPar K χ (fun t g => ST.smul (κ t) (hκ t) (D t g)) b Λ {t} → 0 ≤ β → β < √(2 * d) → Low K (fun t g => ST.smul (κ t) (hκ t) (D t g)) {t} 1 pm → Up K χ (fun t g => ST.smul (κ t) (hκ t) (D t g)) β {t} R pm →
        L ≤ κ t ∧ κ t ≤ M := by
  obtain ⟨p₂, hp₂, h2⟩ := low (B2.main (B1.main K)) hd
  obtain ⟨p₅, hp₅, h5⟩ := upp (B5.main (B3.main K)) hd
  refine ⟨min p₂ p₅, by positivity, fun b Λ R hR => ?_⟩
  obtain ⟨L, hL, h2⟩ := h2 b Λ
  obtain ⟨M, hM, h5⟩ := h5 b Λ R hR
  refine ⟨L, M, hL, hM, fun χ D κ hκ β t hD hN hpar hβ0 hβ1 hlow hup => ?_⟩
  obtain ⟨Ω, _, _, P, _, S, -⟩ := A2.exists_noise hd K
  have hh := A2.isSpherePinnedField_h hd S
  have hmed := hN P S.h hh
  have hm := (CanNo.measurable_crossing hD.measurable hh.field.measurable).aemeasurable (μ := P)
  have h3 := h2 χ _ t hpar (hlow.mono Subset.rfl le_rfl (min_le_left _ _)) S
  have h6 := h5 χ _ β t hpar hβ0 hβ1 (hup.mono Subset.rfl le_rfl (min_le_right _ _)) S
  simp only [ST.shellCrossing_smul] at h3 h6
  constructor
  · have h7 := ST.lowerMedian_spec P hm
    rw [hmed] at h7
    obtain ⟨ω, h8, h9⟩ := B7.exists_of_off (q := 1 / 2) (by rw [ENNReal.ofReal_div_of_pos two_pos]; simpa using h7) h3 (by norm_num) (by norm_num)
    have h10 := h9.trans (mul_le_of_le_one_right' h8)
    exact (ENNReal.ofReal_le_ofReal_iff (hκ t).le).1 h10
  · have h7 : Off P (1 / 2) fun ω => 1 ≤ shellCrossing (D t (S.h ω)) := by
      have h8 := ST.lowerMedian_lt P fun ω => shellCrossing (D t (S.h ω))
      rw [hmed] at h8
      rw [Off, ENNReal.ofReal_div_of_pos two_pos]
      simpa using h8
    obtain ⟨ω, -, h8, h9⟩ := B7.exists_of_off (P := P) (A := fun _ => True) (q := 1) (by simp) (h7.and h6 (by norm_num) (by norm_num)) one_pos (by norm_num)
    have h10 := (le_mul_of_one_le_right' h8).trans h9
    exact (ENNReal.ofReal_le_ofReal_iff hM.le).1 h10

/-! ### From `StB9` to the statement, one realization -/

omit [NeZero d] in
/-- a crossing for `D` is an arm for `cD` -/
theorem isArm_smul {D : LSCMetric (Space d)} {c : ℝ} (hc : 0 < c) {z : Space d} {r a b : ℝ} (ha : 0 < r * a) (hb : 0 < r * b) {Q : ℝ → Space d} {u v : ℝ}
    (h : Tkt.ShCrossing D.toExtMetric z r a b Q u v) : IsArm .cubic (ST.smul c hc D).toExtMetric z r a b Q u v := by
  have h1 := IsArm.of_shCrossing ha hb h
  exact ⟨⟨(A4u.isCurve_smul c hc D Q u v).2 h1.curve, by rw [A4u.len_smul]; exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top h1.finite⟩, h1.mapsTo, h1.ends⟩

omit [NeZero d] in
/-- a lower bound for all crossings is one for the crossing cost -/
theorem le_shCross {D : ExtMetric (Space d)} {z : Space d} {r a b : ℝ} {y : ℝ≥0∞} (h : ∀ (Q : ℝ → Space d) (u v : ℝ), Tkt.ShCrossing D z r a b Q u v → y ≤ D.len Q u v) : y ≤ Tkt.shCross D z r a b := by
  refine le_of_forall_gt fun c hc => ?_
  unfold Tkt.shCross Tkt.cross intSetDist at hc
  simp only [iInf_lt_iff] at hc
  obtain ⟨x, hx, w, hw, hc⟩ := hc
  obtain ⟨Q, l, hQ, h0, h1, hl⟩ := Tkt.exists_arc_lt hc
  refine (h Q 0 l (hQ.isCrossing (h0 ▸ hx) (h1 ▸ hw))).trans_lt ?_
  rw [hQ.len]; exact hl

omit [NeZero d] in
/-- **The conclusion of `StB9` for `κD`, `ζ = τ/R`, gives the statement for `D`**: `H = RB/L`, `c = b₀/M`. -/
theorem of_bandGood {D : ℝ → LSCMetric (Space d)} {κ s : ℝ → ℝ} (hκ : ∀ t, 0 < κ t) {ξ L M R B b₀ τ cI : ℝ} {z : Space d} {r a' a b b' : ℝ} (hr : 0 < r) (ha' : 0 < a') (ha : a' < a) (hab : a < b) (hb : b < b')
    (hL : 0 < L) (hLκ : L ≤ κ ξ) (hκM : κ ξ ≤ M) (hR : 0 < R) (hB : 0 < B) (hb₀ : 0 < b₀) (hτ : 0 < τ) (hcI : 0 < cI) (hs : 0 < s ξ)
    (h : BandGood (fun t => (ST.smul (κ t) (hκ t) (D t)).toExtMetric) s {ξ} {ξ} cI (τ / R) B b₀ R .cubic z r a' a b b') :
    JoinsIn (D ξ).toExtMetric z r a' a b b' τ (ENNReal.ofReal (R * B / L * s ξ)) ∧ ENNReal.ofReal (b₀ / M * s ξ) ≤ Tkt.shCross (D ξ).toExtMetric z r a b := by
  have hk := hκ ξ
  have hM := hk.trans_le hκM
  have ha0 := ha'.trans ha
  have hra : 0 < r * a := mul_pos hr ha0
  have hrb : 0 < r * b := mul_pos hr (ha0.trans hab)
  constructor
  · intro P₁ u₁ v₁ P₂ u₂ v₂ h₁ h₂
    obtain ⟨q₁, hq₁, q₂, hq₂, hj⟩ := h.join ξ (mem_singleton ξ) ξ (mem_singleton ξ) (by simpa using hcI.le) P₁ u₁ v₁ P₂ u₂ v₂ (isArm_smul hk hra hrb h₁) (isArm_smul hk hra hrb h₂)
    refine ⟨q₁, hq₁, q₂, hq₂, ?_⟩
    rw [oband_cubic z (mul_pos hr ha').le (mul_pos hr (ha0.trans (hab.trans hb)))] at hj
    rw [← intDist_eq_acc]
    have hc0 : ENNReal.ofReal (κ ξ) ≠ 0 := (ENNReal.ofReal_pos.2 hk).ne'
    simp only [A4u.len_smul] at hj
    replace hj := (A4u.intDist_smul (κ ξ) hk (D ξ) _ _ _).symm.le.trans hj
    refine (ENNReal.mul_le_mul_iff_right hc0 ENNReal.ofReal_ne_top).1 (hj.trans ?_)
    have hp0 : 0 ≤ ((D ξ).toExtMetric.len P₁ u₁ v₁).toReal := ENNReal.toReal_nonneg
    have hq0 : 0 ≤ ((D ξ).toExtMetric.len P₂ u₂ v₂).toReal := ENNReal.toReal_nonneg
    rw [← ENNReal.ofReal_toReal h₁.finite, ← ENNReal.ofReal_toReal h₂.finite]
    generalize ((D ξ).toExtMetric.len P₁ u₁ v₁).toReal = p at *
    generalize ((D ξ).toExtMetric.len P₂ u₂ v₂).toReal = q at *
    rw [← ENNReal.ofReal_mul hk.le, ← ENNReal.ofReal_mul hk.le, ← ENNReal.ofReal_div_of_pos hs, ← ENNReal.ofReal_div_of_pos hs, ← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_add (by positivity) hB.le, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add hp0 hq0, ← ENNReal.ofReal_mul hτ.le, ← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_mul hk.le]
    refine ENNReal.ofReal_le_ofReal ?_
    have h3 : s ξ * R * (τ / R * (κ ξ * p / s ξ + κ ξ * q / s ξ) + B) = κ ξ * (τ * (p + q)) + R * B * s ξ := by field_simp
    have h4 : R * B * s ξ ≤ κ ξ * (R * B / L * s ξ) := by
      have h5 : R * B * s ξ = L * (R * B / L * s ξ) := by field_simp
      rw [h5]; exact mul_le_mul_of_nonneg_right hLκ (by positivity)
    rw [h3, mul_add]; linarith
  · refine le_shCross fun Q u v hQ => ?_
    have h1 := h.arm ξ (Or.inl (mem_singleton ξ)) Q u v (isArm_smul hk hra hrb hQ)
    simp only [A4u.len_smul] at h1
    refine (ENNReal.mul_le_mul_iff_right (ENNReal.ofReal_pos.2 hk).ne' ENNReal.ofReal_ne_top).1 (le_trans ?_ h1)
    rw [← ENNReal.ofReal_mul hk.le]
    refine ENNReal.ofReal_le_ofReal ?_
    have h2 : b₀ * s ξ = M * (b₀ / M * s ξ) := by field_simp
    rw [h2]; exact mul_le_mul_of_nonneg_right hκM (by positivity)

/-! ### The step -/

/-- **`StX2`**, from the statements of `StB9` and `StC11` -/
theorem main (hd : 2 ≤ d) (hB9 : ∀ K : NoiseKernel d, StB9 d K) (hC11 : StC11 d) : StX2 d := by
  intro K χ D hD hN ξ₁ ξ₂ a' a b b' τ p h₁ ha' ha hab hb hτ hp
  rcases lt_or_ge ξ₂ ξ₁ with h12 | h12
  · exact ⟨1, 1, one_pos, one_pos, fun ξ hξ => absurd (hξ.1.trans hξ.2) (not_le.2 h12)⟩
  have hB7 : StB7 d K := B7.main (B5.main (B3.main K)) (B6.main (B5.main (B3.main K)))
  obtain ⟨p₉, hp₉, h9⟩ := hB9 K hd
  obtain ⟨p₃, hp₃, h3⟩ := hC11 hd K
  obtain ⟨p₂, hp₂, h2⟩ := factor (K := K) hd
  -- one allowance
  set pm : ℝ := min (min p₉ p₃) (min p₂ (1 / 2))
  have hpm : 0 < pm := by positivity
  have hm9 : pm ≤ p₉ := (min_le_left _ _).trans (min_le_left _ _)
  have hm3 : pm ≤ p₃ := (min_le_left _ _).trans (min_le_right _ _)
  have hm2 : pm ≤ p₂ := (min_le_right _ _).trans (min_le_left _ _)
  have hm1 : pm < 1 := ((min_le_right _ _).trans (min_le_right _ _)).trans_lt (by norm_num)
  -- the units of Section 2
  obtain ⟨κ, hκ, hD', hU⟩ := (A4u.main K hd).2 χ D hD pm hpm hm1
  set D' : ℝ → Distr d → LSCMetric (Space d) := fun t g => ST.smul (κ t) (hκ t) (D t g)
  have hpos : ∀ t ∈ Icc ξ₁ ξ₂, 0 < t := fun t ht => h₁.trans_le ht.1
  have hU' : IsUnit2 K D' (Icc ξ₁ ξ₂) pm := ⟨fun t ht => hU.low t (hpos t ht), fun t ht => hU.upp t (hpos t ht)⟩
  -- Proposition 3.1
  obtain ⟨β, δ, hβ0, hβ1, hδ, hβ, -⟩ := ((hB7 hd χ D' hD').2.2 ξ₁ ξ₂ h₁ h12).1
  obtain ⟨R, hR1, hup⟩ := h3 χ D' ξ₁ ξ₂ β pm pm h₁ h12 hpm hm3 hpm hm3 hD' hU' hβ0 hβ1 ⟨δ, hδ, hβ⟩
  have hR : 0 < R := by linarith
  -- the factor
  obtain ⟨L, M, hL, hM, h2⟩ := h2 ξ₂ (|χ ξ₁| + √(2 * d) * (ξ₂ - ξ₁)) R hR1
  -- Lemma 2.3
  obtain ⟨cI, hcI, h9⟩ := h9 χ D' ξ₁ ξ₂ hD' h₁ h12
  obtain ⟨B, b₀, hB, hb₀, h9⟩ := h9 .cubic a' a b b' ha' ha hab hb (Nrm.rho0 d) univ isOpen_univ (subset_univ _) (subset_univ _) (τ / R) (1 - p) 1 (by positivity) (by linarith) one_pos le_rfl
  refine ⟨R * B / L, b₀ / M, by positivity, by positivity, fun ξ hξ {Ω _} P _ h hh z r hr => ?_⟩
  have hξ0 := hpos ξ hξ
  have hsim : ∀ q : ℝ, pm ≤ q → IsSimData K χ D' β (Icc ξ₁ ξ₂) {ξ} 1 R q q := fun q hq =>
    ⟨countable_singleton ξ, singleton_subset_iff.2 hξ, one_pos, le_rfl, hR1, Low.mono (hU'.low ξ hξ) Subset.rfl le_rfl hq, Up.mono (hup ξ hξ) Subset.rfl le_rfl hq⟩
  obtain ⟨hLκ, hκM⟩ := h2 χ D κ hκ β ξ (hD ξ hξ0) (hN ξ hξ0) ((hsim pm le_rfl).isPar hB7 hd hD' h₁) hβ0.le hβ1 (hsim p₂ hm2).low (hsim p₂ hm2).up
  obtain ⟨G, -, hG, hgood⟩ := h9 β {ξ} {ξ} R R hβ0.le hβ1 (hsim p₉ hm9) (hsim p₉ hm9) P h z r hr (Or.inl hh.field)
  refine (measure_mono_ae ?_).trans hG
  filter_upwards [hgood] with ω hω hbad hωG
  refine hbad ?_
  have h5 := of_bandGood (D := fun t => D t (h ω)) (s := fun t => unitS (Nrm.rho0 d) χ t (h ω) z r) hκ hr ha' ha hab hb hL hLκ hκM hR hB hb₀ hτ hcI (unitS_pos _ χ ξ (h ω) z hr) (hω hωG)
  rw [unitS_rho0 χ hξ0] at h5
  exact h5

end ChargeContinuity.X2
