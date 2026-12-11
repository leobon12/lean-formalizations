import PositiveQMetric.S18.T18TA
import PositiveQMetric.S18.T18D1R4Fine
import PositiveQMetric.S18.AssemblyTrial

/-!
# O1-Placed, part 1: protected marks in every prescribed box (the amplification of Lemma 13.28)

Paper: Lemma 13.28's proof, text 4132–4140 (PDF p. 78): "Amplify those witnesses in finitely many
disjoint interior trial boxes. Split the field at scale `L` times the trial radius … Fine fields in
disjoint enlarged footprints are independent … First choose the number of trials for the desired
failure probability, then choose `L`, then choose a fixed microscopic ratio small enough that the
footprints fit … Every prescribed interior box therefore contains a protected mark with the desired
high probability." Blueprint SV-18.11.

**Proved here, with no hypothesis beyond the rules' standing properties** (`o1p_outer_marks`): for
canonical `PreStrong` rules with a.s. bounded balls, a reserve `ρ ∈ (0,1)`, a threshold `b₂`, any
finite list of box centres `cen i z J` (given in absolute coordinates, so any placement relative to
the label is allowed) and one positive box radius `θb` in label units, for every `η > 0` there is a
microscopic threshold `σ₁` such that for every `σ ≥ σ₁`, every capped good level `j` of `b₂` and
every label centre `z`: outside probability `η`, **every** box `B(cen i z (j+σ), θb·64^{j+σ})`
contains a trial centre `x` with the relaxed reverse witness `T18D1R4DistRW … ρ b₂ x j` at the trial
radius `64^j`. The marks event `o1pMarks` is an uncountable union, so the statement is in the
outer form "for every null-measurable `S`, `P(S) ≤ P(S ∩ Marks) + η`" — which is exactly what a
consumer with a null-measurable working event needs (`o1p_marginal_of_boxRestore`).

The proof is T18-TA's (`t18ta_goodLevels`) with `m` boxes instead of one, and with no restoration
step: D1-R4's proved fine transfer (`t18d1r4_fineTransfer`), the white-noise split of
HigherDimLQGMetric (`whiteNoiseSplit`), T18-TA's placement and independence lemmas
(`t18ta_line_placement`, `t18ta_iIndepSet_of_split`), PR-SV-18's union over boxes
(`marks_in_all_boxes`), and translation invariance of the capped event
(`s18_cappedEvent_eq_cappedProbability`).

**Consequence** (`o1p_marginal_of_boxRestore`): a restoration statement on the event "a mark in every
box" (the paper's form of Proposition 13.19's use in Lemma 13.28) gives the marginal bound
`P(¬ Work) ≤ 2η`, for **any** null-measurable working event — in particular for C5's and C6's.
No constant of the label contract enters this file (C6-proof: `ρc`, the band, `wm` are not used).
-/

set_option autoImplicit false
noncomputable section
open Set MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace PositiveQMetric

open HigherDimLQGMetric Assembly Interfaces

/-- **Protected marks in prescribed boxes**: every box `i` (centre `cen i z (j+σ)`, radius
`θb·64^{j+σ}`) contains a trial centre `x` carrying the relaxed reverse witness at the trial radius
`64^j` (D1-R4's `T18D1R4DistRW`, reserve `ρ`, threshold `b₂`). -/
def o1pMarks (p : Parameters) (D E : Rule p) (c : ℝ → ℝ) (ARev ρ b₂ : ℝ) {m : ℕ}
    (cen : Fin m → Space p.d → ℤ → Space p.d) (θb : ℝ) (σ : ℤ) (z : Space p.d) (j : ℤ) :
    Set (Distribution p.d) :=
  ⋂ i : Fin m, ⋃ x ∈ Metric.closedBall (cen i z (j + σ)) (θb * (64 : ℝ) ^ (j + σ)),
    T18D1R4DistRW p D E c ARev ρ b₂ x j

/-- With no box the marks event is everything. -/
theorem o1pMarks_zero (p : Parameters) (D E : Rule p) (c : ℝ → ℝ) (ARev ρ b₂ : ℝ)
    (cen : Fin 0 → Space p.d → ℤ → Space p.d) (θb : ℝ) (σ : ℤ) (z : Space p.d) (j : ℤ) :
    o1pMarks p D E c ARev ρ b₂ cen θb σ z j = univ := by
  simp [o1pMarks]

/-- The trial-centre form of the marks event: in box `i` one of the `n` listed trial centres
`zc i k` carries the relaxed reverse witness at radius `64^j`. -/
def o1pTrialMarks (p : Parameters) (D E : Rule p) (c : ℝ → ℝ) (ARev ρ b₂ : ℝ) {m n : ℕ}
    (zc : Fin m → Fin n → Space p.d) (j : ℤ) : Set (Distribution p.d) :=
  ⋂ i : Fin m, ⋃ k : Fin n, T18D1R4DistRW p D E c ARev ρ b₂ (zc i k) j

/-- **Lemma 13.28's amplification with the trials exposed** (outer form). The number `n` of trials
per box depends only on `pRev`, `η` and the number `m` of boxes (it is chosen before the reserve,
the threshold, the boxes and the shift — the paper's order: "first choose the number of trials for
the desired failure probability, then choose `L`, then … the microscopic ratio"). For all large
shifts, every capped good level and every centre there are `n` trial centres in every box such that,
outside probability `η`, every box has a trial centre carrying the relaxed witness. -/
theorem o1p_outer_trials (p : Parameters) {D E : Rule p} (hD : Canonical p D) (hE : Canonical p E)
    (hDpre : PreStrong p D) (hEpre : PreStrong p E)
    (hBD : ∀ᵐ h ∂i11Law p, MetricBallsBoundedInput (D h).toExtMetric)
    (hBE : ∀ᵐ h ∂i11Law p, MetricBallsBoundedInput (E h).toExtMetric) (c : ℝ → ℝ)
    {ARev pRev : ℝ} (hp : 0 < pRev) (hp1 : pRev ≤ 1) (m : ℕ) {η : ℝ} (hη : 0 < η) :
    ∃ n : ℕ, 0 < n ∧ ∀ (ρ : ℝ), 0 < ρ → ρ < 1 → ∀ (b₂ : ℝ)
      (cen : Fin m → Space p.d → ℤ → Space p.d) (θb : ℝ), 0 < θb →
      ∃ σ₁ : ℤ, ∀ σ : ℤ, σ₁ ≤ σ → ∀ j ∈ t18pdaCapLevels p D E c ARev pRev b₂, ∀ z : Space p.d,
        ∃ zc : Fin m → Fin n → Space p.d,
          (∀ i k, zc i k ∈ Metric.closedBall (cen i z (j + σ)) (θb * (64 : ℝ) ^ (j + σ))) ∧
          ∀ S : Set (Distribution p.d), NullMeasurableSet S (i11Law p) →
            i11Law p S ≤ i11Law p (S ∩ o1pTrialMarks p D E c ARev ρ b₂ zc j) +
              ENNReal.ofReal η := by
  -- no box: nothing to prove
  rcases Nat.eq_zero_or_pos m with hm0 | hm
  · subst hm0
    refine ⟨1, one_pos, fun ρ _ _ b₂ cen θb _ => ⟨0, fun σ _ j _ z => ⟨fun i => i.elim0,
      fun i => i.elim0, fun S _ => ?_⟩⟩⟩
    have : o1pTrialMarks p D E c ARev ρ b₂ (fun i : Fin 0 => i.elim0 : Fin 0 → Fin 1 → Space p.d)
        j = univ := by simp [o1pTrialMarks]
    rw [this, inter_univ]
    exact le_self_add
  have hd : 2 ≤ p.d := by have := p.dimension; omega
  have hd0 : 0 < p.d := by omega
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  -- the number of trials per box
  obtain ⟨n, hn, htr⟩ := exists_trials (p := pRev / 2) (ζ := η / m) (by positivity)
    (by linarith) (by positivity)
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  refine ⟨n, hn, fun ρ hρ0 hρ1 b₂ cen θb hθb => ?_⟩
  -- the per-trial failure budget of the oscillation and exceptional events
  set η' : ℝ := min (η / (8 * m * n)) (pRev / 4) with hη'def
  have hη' : 0 < η' := lt_min (by positivity) (by positivity)
  have hη'1 : η' ≤ η / (8 * m * n) := min_le_left _ _
  have hη'2 : η' ≤ pRev / 4 := min_le_right _ _
  -- the fine transfer (D1-R4), the split and its ratio `L`
  obtain ⟨δ, hδ, hrest⟩ := t18d1r4_fineTransfer p hDpre hEpre hBD hBE c ARev pRev {b₂} hρ0 hρ1
    η' hη'
  obtain ⟨Ω₀, mΩ₀, P₀, hP₀, 𝒢, Rk, F, g, hRk, hwhole, hrange, hindep, hosc⟩ := whiteNoiseSplit hd
  obtain ⟨L₀, hL₀, hoscL⟩ := hosc η' δ hη' hδ
  set L : ℝ := max L₀ 1 with hLdef
  have hL : L₀ ≤ L := le_max_left _ _
  have hLpos : 0 < L := lt_of_lt_of_le one_pos (le_max_right _ _)
  -- the placement and the microscopic threshold
  have : Nonempty (Fin p.d) := ⟨⟨0, hd0⟩⟩
  obtain ⟨e, he⟩ := exists_norm_eq (Space p.d) zero_le_one
  set κ : ℝ := Real.sqrt p.d with hκdef
  have hκ : 0 < κ := Real.sqrt_pos.2 (by exact_mod_cast hd0)
  set A : ℝ := (5 + Rk * L) * κ with hAdef
  have hA : 0 < A := by positivity
  obtain ⟨σ₁, hσ₁⟩ := pow_unbounded_of_one_lt (2 * A * n / θb) (by norm_num : (1 : ℝ) < 64)
  refine ⟨σ₁, fun σ hσ j hj z => ?_⟩
  have h64σ : 2 * A * n / θb ≤ (64 : ℝ) ^ σ := by
    refine hσ₁.le.trans ?_
    rw [← zpow_natCast]
    exact zpow_le_zpow_right₀ (by norm_num) hσ
  -- scales at level `j`
  set s : ℝ := κ * (64 : ℝ) ^ j with hsdef
  set b : ℝ := L * s with hbdef
  set ρ' : ℝ := 5 * s + Rk * b with hρ'def
  have h64j : 0 < (64 : ℝ) ^ j := zpow_pos (by norm_num) j
  have hs : 0 < s := mul_pos hκ h64j
  have hb : 0 < b := mul_pos hLpos hs
  have hρ' : 0 ≤ ρ' := by positivity
  have hρ'A : ρ' = A * (64 : ℝ) ^ j := by simp only [hρ'def, hbdef, hsdef, hAdef]; ring
  obtain ⟨hFm, hgm, hFg⟩ := hwhole b hb
  set X : Ω₀ → Distribution p.d := fun ω => t18taNorm (F b ω + ofCont (g b ω)) with hXdef
  have hXm : AEMeasurable X P₀ := (t18ta_measurable_norm hFg.measurable).aemeasurable
  have hXlaw : P₀.map X = i11Law p := t18ta_wn_law p P₀ _ hFg
  -- the trial centres: `n` trials on a line in every box
  set zc : Fin m → Fin n → Space p.d :=
    fun i k => cen i z (j + σ) + (2 * ρ' * ((k : ℕ) : ℝ)) • e with hzcdef
  have hzc : ∀ i k, zc i k ∈ Metric.closedBall (cen i z (j + σ)) (θb * (64 : ℝ) ^ (j + σ)) := by
    intro i k
    rw [Metric.mem_closedBall, dist_eq_norm]
    refine ((t18ta_line_placement he hρ' (cen i z (j + σ))).1 k).trans ?_
    rw [hρ'A, zpow_add₀ (by norm_num : (64 : ℝ) ≠ 0)]
    have : 2 * A * n ≤ θb * (64 : ℝ) ^ σ := by
      have := (div_le_iff₀ hθb).1 h64σ; linarith
    nlinarith
  refine ⟨zc, hzc, fun S hS => ?_⟩
  -- the fine and exceptional events at every trial
  have hex : ∀ (i : Fin m) (k : Fin n), ∃ Wf Bad : Set Ω₀,
      MeasurableSet[fieldSigmaOn (F b) (Metric.ball (zc i k) (5 * (κ * (64 : ℝ) ^ j)))] Wf ∧
      P₀ Bad ≤ ENNReal.ofReal η' ∧
      X ⁻¹' t18d1r4CappedSW p D E c ARev b₂ (zc i k) j ∩
          t18taOscGood (g b) (zc i k) (5 * (κ * (64 : ℝ) ^ j)) δ ⊆ Wf ∪ Bad ∧
      Wf ∩ t18taOscGood (g b) (zc i k) (5 * (κ * (64 : ℝ) ^ j)) δ ⊆
          X ⁻¹' T18D1R4DistRW p D E c ARev ρ b₂ (zc i k) j ∪ Bad :=
    fun i k => hrest Ω₀ P₀ (F b) (g b) hFm hgm hFg b₂ (mem_singleton b₂) j hj (zc i k)
  choose Wf Bad hWf hBad hWfSW hWfRW using hex
  let O : Fin m → Fin n → Set Ω₀ := fun i k =>
    t18taOscGood (g b) (zc i k) (5 * s) δ ∩ (Bad i k)ᶜ
  have hOc : ∀ i k, P₀ (O i k)ᶜ ≤ ENNReal.ofReal (2 * η') := by
    intro i k
    have hosc' : P₀ (t18taOscGood (g b) (zc i k) (5 * s) δ)ᶜ ≤ ENNReal.ofReal η' := by
      rw [t18ta_oscGood_compl]
      exact hoscL L hL s hs (zc i k)
    calc P₀ (O i k)ᶜ
        = P₀ ((t18taOscGood (g b) (zc i k) (5 * s) δ)ᶜ ∪ Bad i k) := by
          simp only [O, Set.compl_inter, compl_compl]
      _ ≤ P₀ (t18taOscGood (g b) (zc i k) (5 * s) δ)ᶜ + P₀ (Bad i k) := measure_union_le _ _
      _ ≤ ENNReal.ofReal η' + ENNReal.ofReal η' := add_le_add hosc' (hBad i k)
      _ = ENNReal.ofReal (2 * η') := by
          rw [← ENNReal.ofReal_add hη'.le hη'.le]; ring_nf
  -- the fine witness has probability `≥ pRev / 2` at every trial
  have hfine : ∀ i k, ENNReal.ofReal (pRev / 2) ≤ P₀ (Wf i k) := by
    intro i k
    have hcap : ENNReal.ofReal pRev ≤ P₀ (X ⁻¹' t18d1r4CappedSW p D E c ARev b₂ (zc i k) j) := by
      show ENNReal.ofReal pRev ≤
        P₀ (X ⁻¹' s18CappedEvent p E D c (zc i k) ((64 : ℝ) ^ j) b₂ ARev)
      rw [← t18ta_map_apply hXm hXlaw
        (e24_nullMeasurable_cappedEvent p hEpre.borel hDpre.borel c (zc i k) _ b₂ ARev)]
      show ENNReal.ofReal pRev ≤
        i11Law p (s18CappedEvent p E D c (zc i k) ((64 : ℝ) ^ j) b₂ ARev)
      rw [s18_cappedEvent_eq_cappedProbability p hE hD c (zc i k) h64j b₂ ARev]
      exact hj
    refine fine_witness_prob P₀ _ (O i k) _ hp.le hcap ((hOc i k).trans
      (ENNReal.ofReal_le_ofReal (by linarith))) fun ω hωO => ?_
    rcases hWfSW i k ⟨hωO.1, hωO.2.1⟩ with h | h
    · exact h
    · exact absurd h hωO.2.2
  -- independence of the fine blocks within every box
  have hind : ∀ i, iIndepSet (Wf i) P₀ := fun i =>
    t18ta_iIndepSet_of_split 𝒢 Rk b (F b) (hrange b hb) (hindep b hb) (zc i) (ρ := 5 * s)
      (by positivity) (t18ta_line_placement he hρ' (cen i z (j + σ))).2 (Wf i) (hWf i)
  have hWfm : ∀ i k, MeasurableSet (Wf i k) := fun i k => t18ta_fieldSigmaOn_le hFm _ _ (hWf i k)
  -- amplification in every box (PR-SV-18's union over the boxes)
  have hcard : ((Finset.univ : Finset (Fin m)).card : ℝ) = m := by
    rw [Finset.card_univ, Fintype.card_fin]
  have hamp := marks_in_all_boxes P₀ (Finset.univ : Finset (Fin m))
    (Finset.univ_nonempty_iff.2 ⟨⟨0, hm⟩⟩) hn Wf O (fun i k => Wf i k ∩ O i k)
    (fun i => ⋃ k, Wf i k ∩ O i k) (fun i k => hWfm i k) (fun i _ => hind i)
    (p := pRev / 2) (ζ := η) (by positivity) (by linarith) hη (fun i _ k => hfine i k)
    (fun i _ k => (hOc i k).trans (ENNReal.ofReal_le_ofReal (by
      rw [hcard]
      have he1 : η / m / (4 * n) = η / (8 * m * n) * 2 := by field_simp; ring
      rw [he1]; linarith)))
    (fun _ _ _ => le_rfl) (fun i _ k => subset_iUnion (fun k => Wf i k ∩ O i k) k)
    (by rw [hcard]; exact htr.le)
  -- on the good event every box carries a mark
  set G : Set Ω₀ := ⋂ i, ⋃ k, Wf i k ∩ O i k with hGdef
  have hGc : Gᶜ = ⋃ i ∈ (Finset.univ : Finset (Fin m)), (⋃ k, Wf i k ∩ O i k)ᶜ := by
    simp only [hGdef, compl_iInter, Finset.mem_univ, iUnion_true]
  have hGmarks : G ⊆ X ⁻¹' o1pTrialMarks p D E c ARev ρ b₂ zc j := by
    intro ω hω
    simp only [mem_preimage, o1pTrialMarks, mem_iInter, mem_iUnion]
    intro i
    obtain ⟨k, hk⟩ := mem_iUnion.1 (mem_iInter.1 hω i)
    obtain ⟨hkW, hkO⟩ := hk
    rcases hWfRW i k ⟨hkW, hkO.1⟩ with h | h
    · exact ⟨k, h⟩
    · exact absurd h hkO.2
  -- back to the field law
  calc i11Law p S = P₀ (X ⁻¹' S) := t18ta_map_apply hXm hXlaw hS
    _ ≤ P₀ (X ⁻¹' S ∩ G) + P₀ Gᶜ := by
        refine (measure_mono fun ω hω => ?_).trans (measure_union_le _ _)
        by_cases hG : ω ∈ G
        · exact Or.inl ⟨hω, hG⟩
        · exact Or.inr hG
    _ ≤ i11Law p (S ∩ o1pTrialMarks p D E c ARev ρ b₂ zc j) + ENNReal.ofReal η := by
        refine add_le_add ?_ ?_
        · have hsub : X ⁻¹' S ∩ G ⊆
              X ⁻¹' (S ∩ o1pTrialMarks p D E c ARev ρ b₂ zc j) :=
            fun ω hω => ⟨hω.1, hGmarks hω.2⟩
          refine (measure_mono hsub).trans ?_
          rw [← hXlaw]
          exact Measure.le_map_apply hXm _
        · rw [hGc]
          exact hamp.trans (ENNReal.ofReal_le_ofReal (by linarith))

/-- The listed trial marks lie in the box marks event when the trial centres lie in the boxes. -/
theorem o1pTrialMarks_subset (p : Parameters) (D E : Rule p) (c : ℝ → ℝ) (ARev ρ b₂ : ℝ)
    {m n : ℕ} (cen : Fin m → Space p.d → ℤ → Space p.d) (θb : ℝ) (σ : ℤ) (z : Space p.d) (j : ℤ)
    (zc : Fin m → Fin n → Space p.d)
    (hzc : ∀ i k, zc i k ∈ Metric.closedBall (cen i z (j + σ)) (θb * (64 : ℝ) ^ (j + σ))) :
    o1pTrialMarks p D E c ARev ρ b₂ zc j ⊆ o1pMarks p D E c ARev ρ b₂ cen θb σ z j := by
  intro h hh
  simp only [o1pTrialMarks, o1pMarks, mem_iInter, mem_iUnion] at hh ⊢
  intro i
  obtain ⟨k, hk⟩ := hh i
  exact ⟨zc i k, hzc i k, hk⟩

/-- **Lemma 13.28's amplification: a protected mark in every prescribed box, outside probability
`η`** (outer form; `o1p_outer_trials` with the trial centres forgotten). See the module docstring. -/
theorem o1p_outer_marks (p : Parameters) {D E : Rule p} (hD : Canonical p D) (hE : Canonical p E)
    (hDpre : PreStrong p D) (hEpre : PreStrong p E)
    (hBD : ∀ᵐ h ∂i11Law p, MetricBallsBoundedInput (D h).toExtMetric)
    (hBE : ∀ᵐ h ∂i11Law p, MetricBallsBoundedInput (E h).toExtMetric) (c : ℝ → ℝ)
    {ARev pRev ρ : ℝ} (hp : 0 < pRev) (hp1 : pRev ≤ 1) (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (b₂ : ℝ)
    {m : ℕ} (cen : Fin m → Space p.d → ℤ → Space p.d) {θb : ℝ} (hθb : 0 < θb)
    {η : ℝ} (hη : 0 < η) :
    ∃ σ₁ : ℤ, ∀ σ : ℤ, σ₁ ≤ σ → ∀ j ∈ t18pdaCapLevels p D E c ARev pRev b₂, ∀ z : Space p.d,
      ∀ S : Set (Distribution p.d), NullMeasurableSet S (i11Law p) →
        i11Law p S ≤ i11Law p (S ∩ o1pMarks p D E c ARev ρ b₂ cen θb σ z j) +
          ENNReal.ofReal η := by
  obtain ⟨n, -, hn⟩ := o1p_outer_trials p hD hE hDpre hEpre hBD hBE c hp hp1 m hη
  obtain ⟨σ₁, hσ₁⟩ := hn ρ hρ0 hρ1 b₂ cen θb hθb
  refine ⟨σ₁, fun σ hσ j hj z S hS => ?_⟩
  obtain ⟨zc, hzc, hS'⟩ := hσ₁ σ hσ j hj z
  refine (hS' S hS).trans (add_le_add (measure_mono (inter_subset_inter_right _ ?_)) le_rfl)
  exact o1pTrialMarks_subset p D E c ARev ρ b₂ cen θb σ z j zc hzc

/-- **Restoration from one trial witness at one failure level gives the marginal bound** (the
single-`η` form of T18-TA's amplification, for any null-measurable working event): for every
`q > 0` there is `η > 0` (depending only on `q` and `pRev`) such that a per-trial restoration bound
`P(RW_x ∩ ¬Work) ≤ η` (trial centres within `θa·64^{j+σ}` of the label centre `z`) gives
`P(¬Work) ≤ q` for all large shifts. -/
theorem o1p_marginal_of_trialRestore (p : Parameters) {D E : Rule p} (hD : Canonical p D)
    (hE : Canonical p E) (hDpre : PreStrong p D) (hEpre : PreStrong p E)
    (hBD : ∀ᵐ h ∂i11Law p, MetricBallsBoundedInput (D h).toExtMetric)
    (hBE : ∀ᵐ h ∂i11Law p, MetricBallsBoundedInput (E h).toExtMetric) (c : ℝ → ℝ)
    {ARev pRev : ℝ} (hp : 0 < pRev) (hp1 : pRev ≤ 1) {q : ℝ} (hq : 0 < q) :
    ∃ η : ℝ, 0 < η ∧ ∀ (ρ : ℝ), 0 < ρ → ρ < 1 → ∀ (b₂ : ℝ)
      (Work : ℤ → Distribution p.d → Space p.d → ℤ → Prop),
      (∀ σ z J, NullMeasurableSet {h | Work σ h z J} (i11Law p)) →
      ∀ (θa : ℝ), 0 < θa → ∀ σR : ℤ,
      (∀ σ : ℤ, σR ≤ σ → ∀ j ∈ t18pdaCapLevels p D E c ARev pRev b₂, ∀ z x : Space p.d,
        ‖x - z‖ ≤ θa * (64 : ℝ) ^ (j + σ) →
        i11Law p (T18D1R4DistRW p D E c ARev ρ b₂ x j ∩ {h | ¬ Work σ h z (j + σ)}) ≤
          ENNReal.ofReal η) →
      ∃ σ₀ : ℤ, ∀ σ : ℤ, σ₀ ≤ σ → ∀ j ∈ t18pdaCapLevels p D E c ARev pRev b₂, ∀ z : Space p.d,
        i11Law p {h | ¬ Work σ h z (j + σ)} ≤ ENNReal.ofReal q := by
  obtain ⟨n, hn, hT⟩ := o1p_outer_trials p hD hE hDpre hEpre hBD hBE c hp hp1 1 (half_pos hq)
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  refine ⟨q / 2 / n, by positivity, fun ρ hρ0 hρ1 b₂ Work hWork θa hθa σR hR => ?_⟩
  obtain ⟨σ₁, hσ₁⟩ := hT ρ hρ0 hρ1 b₂ (fun _ z _ => z) θa hθa
  refine ⟨max σR σ₁, fun σ hσ j hj z => ?_⟩
  obtain ⟨zc, hzc, hS⟩ := hσ₁ σ (le_trans (le_max_right _ _) hσ) j hj z
  have h1 := hS {h | ¬ Work σ h z (j + σ)} (hWork σ z (j + σ)).compl
  have hsub : {h | ¬ Work σ h z (j + σ)} ∩ o1pTrialMarks p D E c ARev ρ b₂ zc j ⊆
      ⋃ k : Fin n, (T18D1R4DistRW p D E c ARev ρ b₂ (zc 0 k) j ∩ {h | ¬ Work σ h z (j + σ)}) := by
    intro h ⟨hW, hM⟩
    simp only [o1pTrialMarks, mem_iInter, mem_iUnion] at hM
    obtain ⟨k, hk⟩ := hM 0
    exact mem_iUnion.2 ⟨k, hk, hW⟩
  have hk : ∀ k : Fin n, i11Law p (T18D1R4DistRW p D E c ARev ρ b₂ (zc 0 k) j ∩
      {h | ¬ Work σ h z (j + σ)}) ≤ ENNReal.ofReal (q / 2 / n) := by
    intro k
    refine hR σ (le_trans (le_max_left _ _) hσ) j hj z (zc 0 k) ?_
    have := hzc 0 k
    rwa [Metric.mem_closedBall, dist_eq_norm] at this
  calc i11Law p {h | ¬ Work σ h z (j + σ)}
      ≤ i11Law p ({h | ¬ Work σ h z (j + σ)} ∩ o1pTrialMarks p D E c ARev ρ b₂ zc j) +
          ENNReal.ofReal (q / 2) := h1
    _ ≤ (∑ _k : Fin n, ENNReal.ofReal (q / 2 / n)) + ENNReal.ofReal (q / 2) := by
        refine add_le_add ((measure_mono hsub).trans ((measure_iUnion_fintype_le _ _).trans
          (Finset.sum_le_sum fun k _ => hk k))) le_rfl
    _ = ENNReal.ofReal q := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _),
          ← ENNReal.ofReal_add (by positivity) (by positivity)]
        congr 1
        field_simp
        ring

/-- **Box restoration gives the marginal bound** (for any null-measurable working event): if a
working event `Work` fails on the marks event with probability `≤ η` at every large shift, then it
fails with probability `≤ 2η` at every large shift. This is Lemma 13.28's amplification step in
the consumer's form; the working event is arbitrary (C5's `t18pdc3bWork`, C6's `t18WorkC6`, …). -/
theorem o1p_marginal_of_boxRestore (p : Parameters) {D E : Rule p} (hD : Canonical p D)
    (hE : Canonical p E) (hDpre : PreStrong p D) (hEpre : PreStrong p E)
    (hBD : ∀ᵐ h ∂i11Law p, MetricBallsBoundedInput (D h).toExtMetric)
    (hBE : ∀ᵐ h ∂i11Law p, MetricBallsBoundedInput (E h).toExtMetric) (c : ℝ → ℝ)
    {ARev pRev ρ : ℝ} (hp : 0 < pRev) (hp1 : pRev ≤ 1) (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (b₂ : ℝ)
    (Work : ℤ → Distribution p.d → Space p.d → ℤ → Prop)
    (hWork : ∀ σ z J, NullMeasurableSet {h | Work σ h z J} (i11Law p))
    {m : ℕ} (cen : Fin m → Space p.d → ℤ → Space p.d) {θb : ℝ} (hθb : 0 < θb)
    {η : ℝ} (hη : 0 < η) (σR : ℤ)
    (H : ∀ σ : ℤ, σR ≤ σ → ∀ j ∈ t18pdaCapLevels p D E c ARev pRev b₂, ∀ z : Space p.d,
      i11Law p (o1pMarks p D E c ARev ρ b₂ cen θb σ z j ∩ {h | ¬ Work σ h z (j + σ)}) ≤
        ENNReal.ofReal η) :
    ∃ σ₀ : ℤ, ∀ σ : ℤ, σ₀ ≤ σ → ∀ j ∈ t18pdaCapLevels p D E c ARev pRev b₂, ∀ z : Space p.d,
      i11Law p {h | ¬ Work σ h z (j + σ)} ≤ ENNReal.ofReal (2 * η) := by
  obtain ⟨σ₁, hσ₁⟩ := o1p_outer_marks p hD hE hDpre hEpre hBD hBE c hp hp1 hρ0 hρ1 b₂ cen hθb hη
  refine ⟨max σR σ₁, fun σ hσ j hj z => ?_⟩
  have h1 := hσ₁ σ (le_trans (le_max_right _ _) hσ) j hj z {h | ¬ Work σ h z (j + σ)}
    (hWork σ z (j + σ)).compl
  have h2 := H σ (le_trans (le_max_left _ _) hσ) j hj z
  rw [inter_comm] at h1
  calc i11Law p {h | ¬ Work σ h z (j + σ)} ≤ ENNReal.ofReal η + ENNReal.ofReal η :=
        h1.trans (add_le_add h2 le_rfl)
    _ = ENNReal.ofReal (2 * η) := by rw [← ENNReal.ofReal_add hη.le hη.le]; ring_nf

end PositiveQMetric

#print axioms PositiveQMetric.o1pMarks_zero
#print axioms PositiveQMetric.o1p_outer_trials
#print axioms PositiveQMetric.o1pTrialMarks_subset
#print axioms PositiveQMetric.o1p_outer_marks
#print axioms PositiveQMetric.o1p_marginal_of_boxRestore
#print axioms PositiveQMetric.o1p_marginal_of_trialRestore
