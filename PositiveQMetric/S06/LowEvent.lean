import PositiveQMetric.S06.ArmPresentation
import PositiveQMetric.S06.Inputs

/-!
# The low event (6.5) for deterministic target data

SV-06.12 of `blueprint/SV-06.md`; proof of Proposition 6.2, paper p. 27, text lines 1443–1450:
"A reference crossing of cost at most `2Cₙ` exists with a fixed positive probability. [...]
Apply Lemmas 5.3 and 5.4. There are at most `C2^{2dm}` pairs of target centers, and only
finitely many coordinate and interval choices for each pair. Pigeonholing gives deterministic
target data, depending on `m,n`, [...] for which `P[F_{n,m,λ} ≤ 4Cₙe^{λεm}] ≥ e^{-c₀m}` (6.5) for
all sufficiently large `m`. The chosen path and its arms are legitimate competitors by
Lemma 6.1."

`s06_low_event`: the datum `T` (from the deterministic menu of Lemma 5.3) and the constants
`m₀, c₀` are chosen before `λ`; the bound holds for every `λ ≥ 1`. The proof:

* on the crossing event of the contact (input `S05ContactCrossingInput`) intersected with the
  cheap-arm event of Lemmas 5.3–5.4 (input `S05CheapArmsInput`, with `L = 3/2`), the cheap path and
  its two arms form a rectifiable marked presentation (`exists_presentation_of_arms`); its cost is
  at most the LFPP cost of the path (`metricWeightedLength_le_lfppLen`), and its penalties are at
  most the barrier averages along the measurable first-hit sections
  (`exists_measurable_coordinate_section`, `sectionPenalty_le_section_average`), hence `≤ εm`;
* SV-06.6 for rectifiable competitors (`networkF_le_cost_add_penalties`) then gives
  `F ≤ 3Cₙ/2 + 2Cₙe^{λεm} ≤ 4Cₙe^{λεm}` simultaneously for every `λ ≥ 1`;
* a finite union bound over the menu (at most `A·2^{2dm}` data) selects one datum.

SIMPLER (recorded in the report): the events `E_T = {∀λ ≥ 1, F_{n,m,λ}(T) ≤ 4Cₙe^{λεm}}` need
not be shown measurable: the union bound and monotonicity hold for the outer measure, and the
final event `{F ≤ 4Cₙe^{λεm}}` is measurable by SV-06.7. Hence the strict margins `3Cₙ/2`,
`ε/2` of the blueprint are not needed either.
-/

set_option autoImplicit false

noncomputable section

open Set MeasureTheory Filter Topology
open scoped ENNReal
open HigherDimLQGMetric LQGMetric.MetricGeometry

namespace PositiveQMetric

/-- Pigeonhole for a finite union of (not necessarily measurable) events. -/
theorem s06_exists_large_of_biUnion {Ω β : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] (s : Finset β) (E : β → Set Ω) {p : ℝ} (hp : 0 < p)
    (h : p ≤ P.real (⋃ T ∈ s, E T)) :
    ∃ T ∈ s, p / s.card ≤ P.real (E T) := by
  classical
  have hsum := h.trans (measureReal_biUnion_finset_le s E)
  have hne : s.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    simp [hemp] at hsum
    linarith
  have hcard : (0 : ℝ) < s.card := by exact_mod_cast hne.card_pos
  have hconst : (∑ _T ∈ s, p / s.card) = p := by
    rw [Finset.sum_const, nsmul_eq_mul]; field_simp
  exact Finset.exists_le_of_sum_le hne (hconst.le.trans hsum)

/-- **SV-06.12, the low event (6.5).** -/
theorem s06_low_event {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (ξ α ε : ℝ) (hε : 0 < ε)
    (H X : ℕ → Ω → C(Space d, ℝ)) (U Kwork : Set (Space d))
    (Crosses : (ℝ → Space d) → Prop) (Cn : ℕ → ℝ) (hCn : ∀ n, 0 < Cn n) (N : ℕ → ℕ)
    (Menu : ℕ → Finset (NetworkGeometry d)) (A CW cI : ℝ) (C₀ : ℕ)
    (hmenu : S05TargetMenuInput U Kwork Menu A CW cI)
    (hcross : S05ContactCrossingInput P ξ X U Crosses Cn N)
    (harms : S05CheapArmsInput P ξ α ε (3 / 2) H X U Crosses Cn Menu C₀) :
    ∃ m₀ : ℕ, ∃ c₀ : ℝ, 0 ≤ c₀ ∧ ∀ j m : ℕ, m₀ ≤ m → m + C₀ ≤ N j →
      ∃ T ∈ Menu m, ∀ lam : NetworkPenaltyParameter,
        Real.exp (-c₀ * m) ≤ P.real {ω | s06_fieldF T ξ α (fun k => H k ω) (X (N j) ω) m (N j)
          ⟨Cn (N j), hCn (N j)⟩ lam ≤ 4 * Cn (N j) * Real.exp (lam.val * ε * m)} := by
  classical
  obtain ⟨p₀, hp₀, hS⟩ := hcross
  obtain ⟨hA, hmenu'⟩ := hmenu
  obtain ⟨M, hM⟩ := harms (p₀ / 2) (by positivity)
  set κ : ℝ := max 0 (Real.log (2 * A / p₀)) with hκ
  have hκ0 : 0 ≤ κ := le_max_left _ _
  refine ⟨max M 1, 2 * d * Real.log 2 + κ, by positivity, ?_⟩
  intro j m hm hmn
  have hmM : M ≤ m := le_of_max_le_left hm
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast le_of_max_le_right hm
  obtain ⟨G, hGm, hGp, hG⟩ := hM m (N j) hmM hmn
  have hC := hCn (N j)
  -- the deterministic core: crossing ∩ cheap arms ⊆ ⋃ low events
  let E : NetworkGeometry d → Set Ω := fun T => {ω | ∀ lam : NetworkPenaltyParameter,
    s06_fieldF T ξ α (fun k => H k ω) (X (N j) ω) m (N j) ⟨Cn (N j), hC⟩ lam ≤
      4 * Cn (N j) * Real.exp (lam.val * ε * m)}
  let S : Set Ω := {ω | ∃ (γ : ℝ → Space d) (x y : Space d),
    Crosses γ ∧ HigherDimLQGMetric.IsPiecewiseC1Path γ x y ∧ MapsTo γ (Icc 0 1) U ∧
    weightedLength ξ (X (N j) ω) γ < ENNReal.ofReal (3 / 2 * Cn (N j))}
  have hcore : S ∩ G ⊆ ⋃ T ∈ Menu m, E T := by
    rintro ω ⟨⟨γ, x, y, hCr, hγpc, hγU, hcost⟩, hωG⟩
    obtain ⟨T, hT, harm⟩ := hG ω hωG γ x y hCr hγpc hγU hcost.le
    obtain ⟨hTU, -, -, -⟩ := (hmenu' m).2 T hT
    choose u u' hu0 huu hu1 hmap hcov hsec using harm
    have hγc : ContinuousOn γ (Icc 0 1) := hγpc.continuousOn
    -- the weighted length of the path is at most its LFPP cost
    have hbridge := metricWeightedLength_le_lfppLen hγpc ξ (X (N j) ω)
    have hwfin : HigherDimLQGMetric.weightedLength (fun z => Real.exp (ξ * X (N j) ω z)) γ 0 1
        ≠ ⊤ := ne_top_of_le_ne_top (ne_top_of_lt hcost) hbridge
    have hlen : curveLength γ 0 1 ≠ ⊤ :=
      curveLength_ne_top_of_weightedLength_ne_top (U := univ)
        (Real.continuous_exp.comp (continuous_const.mul (X (N j) ω).continuous)).continuousOn
        (fun _ _ => Real.exp_pos _) hγc (mapsTo_univ _ _) hwfin
    obtain ⟨ι, _, Apres, hcostA, hmarkA⟩ := exists_presentation_of_arms T hγc hlen
      (hTU ▸ hγU) u u' hu0 huu hu1 hmap hcov
    refine mem_iUnion₂.mpr ⟨T, hT, ?_⟩
    intro lam
    have hlam : 0 ≤ lam.val := zero_le_one.trans lam.property
    -- the presented penalties are at most `εm`
    have hpen (i : Fin 2) : Apres.penalty
        (s06_fieldBarrier (fun k => H k ω) m (N j) (T.center i) α) i ≤ ε * m := by
      obtain ⟨σ, hσm, hσ⟩ := exists_measurable_coordinate_section (huu i).le
        (hγc.mono (Icc_subset_Icc (hu0 i) (hu1 i))) (T.continuous_coord i) (hcov i)
      have hcpt : IsCompact (Apres.markTrace i) := by
        rw [hmarkA i]
        exact isCompact_Icc.image_of_continuousOn (hγc.mono (Icc_subset_Icc (hu0 i) (hu1 i)))
      have hle := sectionPenalty_le_section_average (T.interval_pos i) hcpt
        (T.continuous_coord i)
        (s06_fieldBarrier (fun k => H k ω) m (N j) (T.center i) α).val.continuous
        (Apres.covers i) hσm (fun t ht => ⟨by rw [hmarkA i]; exact (hσ t ht).1, (hσ t ht).2⟩)
      exact hle.trans (hsec i σ hσm hσ)
    have hF := Apres.networkF_le_cost_add_penalties (s06_fieldDensity ξ (X (N j) ω))
      (fun i => s06_fieldBarrier (fun k => H k ω) m (N j) (T.center i) α) ⟨Cn (N j), hC⟩ lam
    have hcostR : (Apres.cost (s06_fieldDensity ξ (X (N j) ω)).val).toReal ≤ 3 / 2 * Cn (N j) := by
      have h1 : Apres.cost (s06_fieldDensity ξ (X (N j) ω)).val ≤
          ENNReal.ofReal (3 / 2 * Cn (N j)) := by
        rw [hcostA]
        exact hbridge.trans hcost.le
      have := ENNReal.toReal_mono ENNReal.ofReal_ne_top h1
      rwa [ENNReal.toReal_ofReal (by positivity)] at this
    have hexp (i : Fin 2) : Cn (N j) * Real.exp (lam.val * Apres.penalty
        (s06_fieldBarrier (fun k => H k ω) m (N j) (T.center i) α) i) ≤
          Cn (N j) * Real.exp (lam.val * ε * m) := by
      apply mul_le_mul_of_nonneg_left _ hC.le
      apply Real.exp_le_exp.mpr
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (hpen i) hlam
    have hone : 1 ≤ Real.exp (lam.val * ε * m) :=
      Real.one_le_exp (by positivity)
    have h0 := hexp 0
    have h1 := hexp 1
    change networkF T _ _ _ lam ≤ _
    have hCe : 3 / 2 * Cn (N j) ≤ 2 * (Cn (N j) * Real.exp (lam.val * ε * m)) := by
      have := mul_le_mul_of_nonneg_left hone hC.le
      linarith
    change networkF T (s06_fieldDensity ξ (X (N j) ω))
      (fun i => s06_fieldBarrier (fun k => H k ω) m (N j) (T.center i) α) ⟨Cn (N j), hC⟩ lam ≤ _ at hF
    linarith
  -- probability of the intersection
  have hSreal : p₀ ≤ P.real S := by
    have := ENNReal.toReal_mono (measure_ne_top P S) (hS j)
    rwa [ENNReal.toReal_ofReal hp₀.le] at this
  have hGc : P.real Gᶜ ≤ p₀ / 2 := by
    rw [measureReal_compl hGm, probReal_univ]; linarith
  have hSG : p₀ / 2 ≤ P.real (S ∩ G) := by
    have hsub : S ⊆ (S ∩ G) ∪ Gᶜ := by
      intro ω hω
      by_cases hωG : ω ∈ G
      · exact Or.inl ⟨hω, hωG⟩
      · exact Or.inr hωG
    have := (measureReal_mono hsub (measure_ne_top P _)).trans (measureReal_union_le (S ∩ G) Gᶜ)
    linarith
  obtain ⟨T, hT, hTp⟩ := s06_exists_large_of_biUnion (Menu m) E (by positivity : 0 < p₀ / 2)
    (hSG.trans (measureReal_mono hcore (measure_ne_top P _)))
  refine ⟨T, hT, fun lam => ?_⟩
  -- the counting bound `p₀/(2 card) ≥ e^{-c₀ m}`
  have hcard := (hmenu' m).1
  have hcardpos : (0 : ℝ) < (Menu m).card := by
    have : (Menu m).Nonempty := ⟨T, hT⟩
    exact_mod_cast this.card_pos
  have hpow : (0 : ℝ) < (2 : ℝ) ^ (2 * d * m) := by positivity
  have hexpc : Real.exp (-(2 * d * Real.log 2 + κ) * m) ≤ p₀ / 2 / (Menu m).card := by
    have h1 : Real.exp (-(2 * d * Real.log 2 + κ) * m) =
        ((2 : ℝ) ^ (2 * d * m))⁻¹ * Real.exp (-κ * m) := by
      rw [show -(2 * d * Real.log 2 + κ) * m = -((2 * d * m : ℕ) * Real.log 2) + -κ * m by
        push_cast; ring, Real.exp_add, Real.exp_neg, ← Real.rpow_natCast,
        Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), mul_comm (Real.log 2)]
    have h2 : Real.exp (-κ * m) ≤ p₀ / (2 * A) := by
      have hle : -κ * m ≤ -Real.log (2 * A / p₀) := by
        have : Real.log (2 * A / p₀) ≤ κ := le_max_right _ _
        nlinarith
      calc Real.exp (-κ * m) ≤ Real.exp (-Real.log (2 * A / p₀)) := Real.exp_le_exp.mpr hle
        _ = p₀ / (2 * A) := by
          rw [Real.exp_neg, Real.exp_log (by positivity)]; field_simp
    have h3 : p₀ / (2 * A) * ((2 : ℝ) ^ (2 * d * m))⁻¹ ≤ p₀ / 2 / (Menu m).card := by
      have e : p₀ / (2 * A) * ((2 : ℝ) ^ (2 * d * m))⁻¹ =
          p₀ / 2 / (A * (2 : ℝ) ^ (2 * d * m)) := by field_simp
      rw [e]
      exact div_le_div_of_nonneg_left (by positivity) hcardpos hcard
    rw [h1]
    calc ((2 : ℝ) ^ (2 * d * m))⁻¹ * Real.exp (-κ * m)
        ≤ ((2 : ℝ) ^ (2 * d * m))⁻¹ * (p₀ / (2 * A)) :=
          mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = p₀ / (2 * A) * ((2 : ℝ) ^ (2 * d * m))⁻¹ := mul_comm _ _
      _ ≤ _ := h3
  refine hexpc.trans (hTp.trans (measureReal_mono (fun ω hω => hω lam) (measure_ne_top P _)))

end PositiveQMetric

#print axioms PositiveQMetric.s06_exists_large_of_biUnion
#print axioms PositiveQMetric.s06_low_event
