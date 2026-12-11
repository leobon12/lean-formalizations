import PositiveQMetric.S10.CommonCore
import PositiveQMetric.S10.B_Inputs

/-!
# SV-10.14 for an arbitrary core vocabulary, and its concrete-field form

Blueprint step SV-10.14 (Proposition 11.2, text lines 2125–2147). The proof of
`s10_capped_core` (`S10/CommonCore.lean`) uses nothing about the core except its
budget, the locations of its eligible vertices and a monotone attachment
predicate. `s10_capped_core_generic` records that proof for any core type, and
`s10_cappedMenuInput` instantiates it with the concrete field cores and arms of
the second prover's vocabulary (`S10BFieldCore`, `S10BIsArm`, the shared
`weightedLength`/`weightedDistanceIn`), proving exactly `S10BCappedMenuInput`,
the input on which the SV-10.16 assembly `s10b_local_metric_event`
(`S10/B_16.lean`) is conditional.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Filter Topology Set
open scoped ENNReal

namespace PositiveQMetric

/-- **SV-10.14, generic core vocabulary.** -/
theorem s10_capped_core_generic
    {Ω E : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (Core : ℝ → Ω → Type*) (budget : ∀ {t : ℝ} {ω : Ω}, Core t ω → ℝ≥0∞)
    (elig : ∀ {t : ℝ} {ω : Ω}, Core t ω → Set E)
    (Attach : ∀ {t : ℝ} {ω : Ω}, Core t ω → ℝ → Prop)
    (hAmono : ∀ t ω (K : Core t ω) (κ κ' : ℝ), κ ≤ κ' → Attach K κ → Attach K κ')
    (cross : ℝ → Ω → ℝ) (hcrossm : ∀ t, Measurable (cross t))
    (b : ℝ → ℝ) (hb : ∀ t, 0 ≤ t → 0 < b t)
    {L₀ : ℕ} {C c : ℝ} (hc : 0 < c)
    (Y : ℝ → ℕ → Ω → ℝ≥0∞) (hYm : ∀ t L, Measurable (Y t L))
    (hYmom : ∀ L : ℕ, L₀ ≤ L → ∃ K : ℝ, 0 ≤ K ∧ ∀ t : ℝ, 0 ≤ t →
      (∫⁻ ω, Y t L ω ∂μ) ≤ ENNReal.ofReal K)
    (Mdep : ℝ → ℕ → Ω → ℕ) (hMm : ∀ t L, Measurable (Mdep t L))
    (hMtail : ∀ L : ℕ, L₀ ≤ L → ∃ Cm cm : ℝ, 0 < Cm ∧ 0 < cm ∧ ∀ t : ℝ, 0 ≤ t →
      ∀ m : ℕ, L ≤ m → μ.real {ω | m < Mdep t L ω} ≤
        Cm * Real.exp (-cm * (m : ℝ) ^ 2 / Real.log (m + 2)))
    (S : ℕ → ℕ → Set E) (hS : ∀ L M, (S L M).Finite)
    (hcore : ∀ L : ℕ, L₀ ≤ L → ∀ t : ℝ, 0 ≤ t → ∀ ω, ∃ K : Core t ω,
      budget K ≤ ENNReal.ofReal (b t) * Y t L ω ∧
      (∀ M : ℕ, Mdep t L ω ≤ M → (M : ℝ) < t → elig K ⊆ S L M) ∧
      Attach K (C * (2 : ℝ) ^ (-c * L)))
    (hcross : ∀ ε' : ℝ, 0 < ε' → ∃ a : ℝ, 0 < a ∧ ∀ t : ℝ, 0 ≤ t →
      μ {ω | cross t ω < a * b t} ≤ ENNReal.ofReal ε')
    {ε pStar : ℝ} (hε : 0 < ε) (hp0 : 0 < pStar) :
    ∃ (L M₀ : ℕ) (t₀ T a : ℝ), L₀ ≤ L ∧ L ≤ M₀ ∧ (M₀ : ℝ) < t₀ ∧
      (S L M₀).Finite ∧ 0 < T ∧ 0 < a ∧ ∀ t : ℝ, t₀ ≤ t →
        ∃ Gt : Set Ω, MeasurableSet Gt ∧ ENNReal.ofReal (1 - 3 * pStar / 4) ≤ μ Gt ∧
          ∀ ω ∈ Gt, ∃ K : Core t ω, elig K ⊆ S L M₀ ∧
            budget K ≤ ENNReal.ofReal (T * b t) ∧ a * b t ≤ cross t ω ∧ Attach K ε := by
  classical
  set q := pStar / 4 with hq
  have hqpos : 0 < q := by positivity
  -- the fixed mesh depth `L` with `C 2^{-cL} ≤ ε`
  obtain ⟨L₁, hL₁⟩ := s10_pow2_coeff_small (C := C) hc hε
  set L := max L₀ L₁ with hLdef
  have hL₀L : L₀ ≤ L := le_max_left _ _
  -- the cap of the first good depth, (8.3)
  obtain ⟨Cm, cm, hCm, hcm, hMt⟩ := hMtail L hL₀L
  obtain ⟨M₁, hM₁⟩ := s10_nat_stretched_small hCm hcm hqpos
  set M₀ := max L M₁ with hM₀def
  have hLM₀ : L ≤ M₀ := le_max_left _ _
  -- the core-mass threshold, by Markov
  obtain ⟨K, hK, hYK⟩ := hYmom L hL₀L
  obtain ⟨T, hT, hYT⟩ := s10_markov_cutoff (ι := {t : ℝ // 0 ≤ t}) (μ := μ)
    (fun t => Y t.1 L) (fun t => (hYm t.1 L).aemeasurable) hK (fun t => hYK t.1 t.2) hqpos
  -- the crossing threshold, SV-10.11
  obtain ⟨a, ha, hcr⟩ := hcross q hqpos
  refine ⟨L, M₀, (M₀ : ℝ) + 1, T, a, hL₀L, hLM₀, by linarith, hS L M₀, hT, ha,
    fun t ht => ?_⟩
  have ht0 : 0 ≤ t := le_trans (by positivity) ht
  set Gt := {ω | Y t L ω ≤ ENNReal.ofReal T} ∩ {ω | Mdep t L ω ≤ M₀} ∩
    {ω | a * b t ≤ cross t ω} with hGt
  have hGm : MeasurableSet Gt :=
    ((measurableSet_le (hYm t L) measurable_const).inter
      (measurableSet_le (hMm t L) measurable_const)).inter
      (measurableSet_le measurable_const (hcrossm t))
  have hcompl : Gtᶜ ⊆ {ω | ENNReal.ofReal T < Y t L ω} ∪ {ω | M₀ < Mdep t L ω} ∪
      {ω | cross t ω < a * b t} := by
    intro ω hω
    simp only [hGt, mem_compl_iff, mem_inter_iff, mem_ofPred_eq, not_and_or, not_le] at hω
    simp only [mem_union, mem_ofPred_eq]
    tauto
  have hMprob : μ {ω | M₀ < Mdep t L ω} ≤ ENNReal.ofReal q := by
    rw [← ofReal_measureReal]
    exact ENNReal.ofReal_le_ofReal ((hMt t ht0 M₀ hLM₀).trans (hM₁ M₀ (le_max_right _ _)))
  have hbad : μ Gtᶜ ≤ ENNReal.ofReal (3 * pStar / 4) := by
    calc μ Gtᶜ ≤ μ ({ω | ENNReal.ofReal T < Y t L ω} ∪ {ω | M₀ < Mdep t L ω} ∪
          {ω | cross t ω < a * b t}) := measure_mono hcompl
      _ ≤ μ {ω | ENNReal.ofReal T < Y t L ω} + μ {ω | M₀ < Mdep t L ω} +
          μ {ω | cross t ω < a * b t} :=
          (measure_union_le _ _).trans (by gcongr; exact measure_union_le _ _)
      _ ≤ ENNReal.ofReal q + ENNReal.ofReal q + ENNReal.ofReal q :=
          add_le_add (add_le_add (hYT ⟨t, ht0⟩) hMprob) (hcr t ht0)
      _ = ENNReal.ofReal (3 * pStar / 4) := by
          rw [← ENNReal.ofReal_add hqpos.le hqpos.le,
            ← ENNReal.ofReal_add (by positivity) hqpos.le, hq]
          ring_nf
  refine ⟨Gt, hGm, ?_, fun ω hω => ?_⟩
  · have h1 : μ Gt = 1 - μ Gtᶜ := by
      rw [prob_compl_eq_one_sub hGm, ENNReal.sub_sub_cancel ENNReal.one_ne_top prob_le_one]
    rw [h1]
    calc ENNReal.ofReal (1 - 3 * pStar / 4) = 1 - ENNReal.ofReal (3 * pStar / 4) := by
          rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ (by positivity)]
      _ ≤ 1 - μ Gtᶜ := tsub_le_tsub_left hbad 1
  obtain ⟨⟨hYω, hMω⟩, hcω⟩ := hω
  simp only [mem_ofPred_eq] at hYω hMω hcω
  obtain ⟨Kc, hbud, hvert, hatt⟩ := hcore L hL₀L t ht0 ω
  refine ⟨Kc, hvert M₀ hMω (by linarith), ?_, hcω, hAmono t ω Kc _ _ (hL₁ L (le_max_right _ _)) hatt⟩
  calc budget Kc ≤ ENNReal.ofReal (b t) * Y t L ω := hbud
    _ ≤ ENNReal.ofReal (b t) * ENNReal.ofReal T := by gcongr
    _ = ENNReal.ofReal (T * b t) := by
        rw [← ENNReal.ofReal_mul (hb t ht0).le, mul_comm]


/-- **SV-10.14, concrete form**: `S10BCappedMenuInput` (the input of the SV-10.16
assembly in `S10/B_16.lean`) from the real-cutoff uncapped core of SV-10.13 in
the concrete vocabulary (`hcore`, with the grid-union vertex witness), the core
moment, the depth tail (8.3) and the inverse crossing tail SV-10.11 (`hcross`),
where every crossing arm is at least as long as the crossing variable (`hlen`)
and the grid unions lie in the buffer (`hSV`). -/
theorem s10_cappedMenuInput {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] (ξ : ℝ) (φ : ℝ → Ω → Space d → ℝ) (V Bin Bout : Set (Space d))
    (b : ℝ → ℝ) (hb : ∀ t, 0 ≤ t → 0 < b t)
    (cross : ℝ → Ω → ℝ) (hcrossm : ∀ t, Measurable (cross t))
    (hlen : ∀ t ω (P : ℝ → Space d), S10BIsArm V Bin Bout P →
      ENNReal.ofReal (cross t ω) ≤ weightedLength ξ (φ t ω) P)
    {L₀ : ℕ} {C c : ℝ} (hc : 0 < c)
    (Y : ℝ → ℕ → Ω → ℝ≥0∞) (hYm : ∀ t L, Measurable (Y t L))
    (hYmom : ∀ L : ℕ, L₀ ≤ L → ∃ K : ℝ, 0 ≤ K ∧ ∀ t : ℝ, 0 ≤ t →
      (∫⁻ ω, Y t L ω ∂μ) ≤ ENNReal.ofReal K)
    (Mdep : ℝ → ℕ → Ω → ℕ) (hMm : ∀ t L, Measurable (Mdep t L))
    (hMtail : ∀ L : ℕ, L₀ ≤ L → ∃ Cm cm : ℝ, 0 < Cm ∧ 0 < cm ∧ ∀ t : ℝ, 0 ≤ t →
      ∀ m : ℕ, L ≤ m → μ.real {ω | m < Mdep t L ω} ≤
        Cm * Real.exp (-cm * (m : ℝ) ^ 2 / Real.log (m + 2)))
    (S : ℕ → ℕ → Set (Space d)) (hS : ∀ L M, (S L M).Finite) (hSV : ∀ L M, S L M ⊆ V)
    (hcore : ∀ L : ℕ, L₀ ≤ L → ∀ t : ℝ, 0 ≤ t → ∀ ω, ∃ G : S10BFieldCore ξ (φ t ω) V,
      G.mass ≤ ENNReal.ofReal (b t) * Y t L ω ∧
      (∀ M : ℕ, Mdep t L ω ≤ M → (M : ℝ) < t → ∀ v ∈ G.eligible, G.vertex v ∈ S L M) ∧
      ∀ P, S10BIsArm V Bin Bout P → ∃ v ∈ G.eligible, ∃ s ∈ Icc (0 : ℝ) 1,
        weightedDistanceIn ξ (φ t ω) V (P s) (G.vertex v) ≤
          ENNReal.ofReal (C * (2 : ℝ) ^ (-c * L)) * weightedLength ξ (φ t ω) P)
    (hcross : ∀ ε' : ℝ, 0 < ε' → ∃ a : ℝ, 0 < a ∧ ∀ t : ℝ, 0 ≤ t →
      μ {ω | cross t ω < a * b t} ≤ ENNReal.ofReal ε') :
    S10BCappedMenuInput μ ξ φ V Bin Bout b := by
  classical
  intro ε pStar hε hp0 _hp1
  obtain ⟨L, M₀, t₀, T, a, -, -, -, hfin, hT, ha, hev⟩ := s10_capped_core_generic (μ := μ)
    (fun t ω => S10BFieldCore ξ (φ t ω) V) (fun G => G.mass)
    (fun G => G.vertex '' (G.eligible : Set _))
    (fun {t ω} G κ => ∀ P, S10BIsArm V Bin Bout P → ∃ v ∈ G.eligible, ∃ s ∈ Icc (0 : ℝ) 1,
        weightedDistanceIn ξ (φ t ω) V (P s) (G.vertex v) ≤
          ENNReal.ofReal κ * weightedLength ξ (φ t ω) P)
    (fun t ω G κ κ' hκ hA P hP => by
      obtain ⟨v, hv, s, hs, hd⟩ := hA P hP
      exact ⟨v, hv, s, hs, hd.trans (mul_le_mul_of_nonneg_right
        (ENNReal.ofReal_le_ofReal hκ) bot_le)⟩)
    cross hcrossm b hb hc Y hYm hYmom Mdep hMm hMtail S hS
    (fun L hL t ht ω => by
      obtain ⟨G, hm, hv, hA⟩ := hcore L hL t ht ω
      exact ⟨G, hm, fun M hM hMt => by
        rintro _ ⟨v, hvE, rfl⟩
        exact hv M hM hMt v hvE, hA⟩)
    hcross hε hp0
  refine ⟨hfin.toFinset, t₀, T, a, by simpa using hSV L M₀, hT, ha, fun t ht => ?_⟩
  obtain ⟨Gt, hGm, hGp, hG⟩ := hev t ht
  refine ⟨Gt, hGm, hGp, fun ω hω => ?_⟩
  obtain ⟨G, helig, hmass, hcr, hatt⟩ := hG ω hω
  refine ⟨G, fun v hv => ?_, hmass, fun P hP => ?_, hatt⟩
  · simpa using helig ⟨v, hv, rfl⟩
  · exact (ENNReal.ofReal_le_ofReal hcr).trans (hlen t ω P hP)

end PositiveQMetric

#print axioms PositiveQMetric.s10_capped_core_generic
#print axioms PositiveQMetric.s10_cappedMenuInput
