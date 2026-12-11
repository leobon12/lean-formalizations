import PositiveQMetric.S20.S20CoreCompact
import PositiveQMetric.S20.S20CoreCatalog
import PositiveQMetric.S20.S20CoreUSC
import PositiveQMetric.S20.S20CoreMeas

/-!
# S20-CoreSplit: Lemma 13.39's construction core from five pieces

Target: `S20L1339ACore p` (`S20/S20L1339A.lean:52`), the named hypothesis of route A, equivalently
route B's `T20BFiberDetourTemplateInput` (both reduce to `S20NormalizedLocalDetourTemplateInput`).

Paper: Lemma 13.39's proof, p. 89–90, text 4718–4777.

**Verdict: CONDITIONAL** on three of the five pieces:
* piece 1, `S20cObstacleClassInput` (`S20CoreCompact.lean`): the compact obstacle class with the
  moduli event — OPEN;
* piece 2, `S20cMissedBoxInput` (`S20CoreCatalog.lean`): the missed-box catalog with its
  amplified marks — OPEN; its deterministic half (the finite catalog of closed balls missed by
  every obstacle of the class, `s20c_exists_missed_ball_catalog`) is proved, and it reduces to
  `S20cBallMarksInput` (a protected mark in each catalog ball, `s20cMissedBoxInput_of_ballMarks`);
* piece 3, `S20cConnectorInput` (`S20CoreConnect.lean`): the connectors — PROVED
  (`s20cConnectorInput_holds`);
* piece 4, `S20cUSCInput` (`S20CoreUSC.lean`): upper semicontinuity of the certified cost —
  PROVED (`s20cUSCInput_holds`);
* piece 5, `S20cSupMeasurableInput` (`S20CoreMeas.lean`): measurability of the supremum — OPEN;
  its locality half is proved (`s20c_costLE_fiberConst`), and it reduces to
  `S20cSupNullMeasInput` (null-measurability of the sublevel events,
  `s20cSupMeasurableInput_of_nullMeas`), which follows from the Borel joint relation
  `S20cSupBorelInput` (`s20cSupNullMeasInput_of_borel`).

Proved here:
* `s20L1339ACore_of_pieces`: the target from the five pieces;
* `s20L1339ACore_of_open_pieces`: the target from pieces 1, 2, 5;
* `s20c_normalizedLocalDetourTemplateInput`: `S20NormalizedLocalDetourTemplateInput p` (Lemma 13.39
  in local form, field 3's consumer) from pieces 1, 2, 5, through route A's reduction
  `s20NormalizedLocalDetourTemplateInput_of_core`;
* `s20L1339ACore_of_residuals`: the target from the three residuals `S20cObstacleClassInput`,
  `S20cBallMarksInput`, `S20cSupBorelInput`.

See `planning/reports/S20-CoreSplit.md`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal
open LQGMetric.MetricGeometry
open HigherDimLFPP.DGZ (obox)

namespace PositiveQMetric

open Assembly Interfaces HigherDimLQGMetric

variable {p : Parameters}

/-- A completed-local event at `ann 0 a b` (`a < 1 < b`) has a `restrictionSigma` version. -/
theorem s20c_CL_version {a b : ℝ} (ha1 : a < 1) (hb1 : 1 < b) {Ev : Set (Distribution p.d)}
    (h : S20cCL p a b Ev) :
    ∃ F : Set (Distribution p.d),
      MeasurableSet[restrictionSigma (id : Distribution p.d → Distribution p.d) (ann 0 a b)] F ∧
      Ev =ᵐ[normLGFLaw p.d] F := by
  obtain ⟨V, Good, hV, hEv, hGood, hfib⟩ := h
  let J : TopologicalSpace.Opens (Space p.d) := ⟨ann 0 a b, isOpen_ann 0 a b⟩
  have hS : Metric.sphere (0 : Space p.d) 1 ⊆ J := by
    intro y hy
    have hy1 : ‖y‖ = 1 := by simpa using hy
    change a < ‖y - 0‖ ∧ ‖y - 0‖ < b
    rw [sub_zero, hy1]
    exact ⟨ha1, hb1⟩
  exact e24_localVersion_of_fiber p (J := J) (V := V) hV 0 one_pos hS Ev hEv Good hGood hfib

/-- A `restrictionSigma` event of `ann 0 a b` is completed-local. -/
theorem s20c_CL_of_measurable {a b : ℝ} {F : Set (Distribution p.d)}
    (hF : MeasurableSet[restrictionSigma (id : Distribution p.d → Distribution p.d) (ann 0 a b)]
      F) : S20cCL p a b F := by
  let J : TopologicalSpace.Opens (Space p.d) := ⟨ann 0 a b, isOpen_ann 0 a b⟩
  refine ⟨J, fun _ => True, subset_rfl, ?_, ae_of_all _ (fun _ => trivial),
    fun h h' _ _ heq => t20b_fiber_const_of_restrictionSigma (V := J) hF 0 1 heq⟩
  exact (restrictionSigma_le_ambient measurable_id (ann 0 a b) F hF).nullMeasurableSet

/-- **S20-CoreSplit: Lemma 13.39's construction core from its five pieces.**
Fix `ε`. Piece 1 (at `ε/3`) gives the frame, its annulus `ann 0 a' b'` and the moduli event `G₁`;
piece 2 (at `ε/3`) gives the mark slots and the catalog event `G₂`. Almost surely on `G₁ ∩ G₂`
every obstacle of the (compact) window fibre misses a filled mark, has an admissible certificate
(piece 3) and the certified cost is upper semicontinuous (piece 4), so the cost supremum is finite.
Piece 5 makes its sublevel events completed-local; continuity of measure gives a deterministic
`n` with failure `≤ ε/3` on `G₁ ∩ G₂` (the quantile, text 4775). On the success event
`G₁ ∩ G₂ ∩ {sup ≤ n}` every relevant geodesic piece is covered by an obstacle (piece 1), whose
certificate of cost `< n + 1` gives a replacement of cost `≤ n + 3` (piece 3). The three
completed-local events are intersected through their `restrictionSigma` versions on the fixed
annulus (Lemma A.8, `e24_localVersion_of_fiber`). -/
theorem s20L1339ACore_of_pieces (p : Parameters) (h1 : S20cObstacleClassInput p)
    (h2 : S20cMissedBoxInput p) (h3 : S20cConnectorInput p) (h4 : S20cUSCInput p)
    (h5 : S20cSupMeasurableInput p) : S20L1339ACore p := by
  intro Ecan hCan hE hNorm Dcomp hD q₁ q₂ c c'' a ρin ρout x₀ a₀ b₀ L hM c₀ hc₀
  have hd2 : 2 ≤ p.d := le_trans (by norm_num) p.dimension
  obtain ⟨hprob, -, -⟩ := s21_normLGFLaw_isLGFPlusCont hd2
  set μ := normLGFLaw p.d with hμ
  obtain ⟨a', b', ha', ha1, hb1, hfr⟩ := h1 Ecan hCan hE hNorm
  refine ⟨a', b', ha', ha1, hb1, fun ε hε => ?_⟩
  have hε3 : 0 < ε / 3 := by positivity
  obtain ⟨Fr, hval, hloc, G₁, hG₁, hG₁P, hG₁ae⟩ := hfr (ε / 3) hε3
  obtain ⟨Mk, hMloc, G₂, hG₂, hG₂P, hG₂ae⟩ :=
    h2 Ecan hCan hE hNorm Dcomp hD q₁ q₂ c c'' a ρin ρout x₀ a₀ b₀ L hM c₀ hc₀ a' b' Fr hval hloc
      (ε / 3) hε3
  have hconn := h3 Ecan hCan hE Dcomp c₀ Fr Mk hval
  have husc := h4 Ecan hCan hE Dcomp c₀ Fr Mk hval
  have hmeas : ∀ K : ℝ, S20cCL p a' b' {g | S20cCostLE Fr Mk g K} := fun K =>
    h5 Ecan hCan hE hNorm Dcomp hD c₀ a' b' Fr Mk hval hloc hMloc K
  -- on `G₁ ∩ G₂`, the cost supremum is finite (compactness, connectors, upper semicontinuity)
  have hfin : ∀ᵐ g ∂μ, g ∈ G₁ → g ∈ G₂ → ∃ n : ℕ, S20cCostLE Fr Mk g n := by
    filter_upwards [hG₁ae, hG₂ae, hconn, husc] with g h1g h2g h3g h4g hg1 hg2
    obtain ⟨hcpt, -⟩ := h1g hg1
    have hFM : ∀ o ∈ Fr.Fib g, o ∈ S20cFibM Fr Mk g := fun o ho =>
      ⟨ho, h2g hg2 o (Fr.Fib_sub g ho)⟩
    have hEq : S20cFibM Fr Mk g = Fr.Fib g :=
      Subset.antisymm (s20cFibM_sub Fr Mk g) hFM
    have hcptM : IsCompact (S20cFibM Fr Mk g) := hEq ▸ hcpt
    obtain ⟨B, hB⟩ := h4g.bddAbove_of_isCompact hcptM
    obtain ⟨n, hn⟩ := exists_nat_ge B
    exact ⟨n, fun o ho => ⟨hFM o ho, h3g.1 o (hFM o ho),
      (hB ⟨o, hFM o ho, rfl⟩).trans hn⟩⟩
  -- the quantile: some `n` leaves failure `≤ ε/3` on `G₁ ∩ G₂`
  have hG₁m : NullMeasurableSet G₁ μ := by
    obtain ⟨-, -, -, h, -⟩ := hG₁; exact h
  have hG₂m : NullMeasurableSet G₂ μ := by
    obtain ⟨-, -, -, h, -⟩ := hG₂; exact h
  have hHm : ∀ n : ℕ, NullMeasurableSet {g | S20cCostLE Fr Mk g n} μ := fun n => by
    obtain ⟨-, -, -, h, -⟩ := hmeas n; exact h
  set s : ℕ → Set (Distribution p.d) := fun n => G₁ ∩ G₂ ∩ {g | S20cCostLE Fr Mk g n}ᶜ with hs
  have hsm : ∀ n, NullMeasurableSet (s n) μ := fun n => (hG₁m.inter hG₂m).inter (hHm n).compl
  have hanti : Antitone s := by
    intro n n' hnn' g hg
    exact ⟨hg.1, fun hH => hg.2 (s20cCostLE_mono (by exact_mod_cast hnn') hH)⟩
  have h0 : μ (⋂ n, s n) = 0 := by
    rw [measure_eq_zero_iff_ae_notMem]
    filter_upwards [hfin] with g hg hgs
    simp only [mem_iInter] at hgs
    obtain ⟨n, hn⟩ := hg (hgs 0).1.1 (hgs 0).1.2
    exact (hgs n).2 hn
  have hlim : Tendsto (fun n => μ (s n)) atTop (𝓝 0) := by
    have ht := tendsto_measure_iInter_atTop (μ := μ) (s := s) hsm hanti ⟨0, measure_ne_top _ _⟩
    rw [h0] at ht
    exact ht
  obtain ⟨n, hn⟩ := (hlim.eventually (gt_mem_nhds (ENNReal.ofReal_pos.2 hε3))).exists
  -- the success event and its `restrictionSigma` version
  obtain ⟨F₁, hF₁, hF₁e⟩ := s20c_CL_version ha1 hb1 hG₁
  obtain ⟨F₂, hF₂, hF₂e⟩ := s20c_CL_version ha1 hb1 hG₂
  obtain ⟨F₃, hF₃, hF₃e⟩ := s20c_CL_version ha1 hb1 (hmeas n)
  set Ev : Set (Distribution p.d) := G₁ ∩ G₂ ∩ {g | S20cCostLE Fr Mk g n} with hEv
  set F : Set (Distribution p.d) := F₁ ∩ F₂ ∩ F₃ with hF
  have hFm : MeasurableSet[restrictionSigma (id : Distribution p.d → Distribution p.d)
      (ann 0 a' b')] F := (hF₁.inter hF₂).inter hF₃
  have hFe : Ev =ᵐ[μ] F := (hF₁e.inter hF₂e).inter hF₃e
  obtain ⟨V, Good, hV, hFn, hGood, hfib⟩ := s20c_CL_of_measurable (p := p) hFm
  refine ⟨(n : ℝ) + 3, by positivity, V, F, Good, hV, hFn, hGood, hfib, ?_, ?_⟩
  · -- failure probability
    have hc : Fᶜ =ᵐ[μ] Evᶜ := hFe.symm.compl
    rw [measureReal_def, measure_congr hc]
    have hsub : Evᶜ ⊆ G₁ᶜ ∪ G₂ᶜ ∪ s n := by
      intro g hg
      by_cases h1 : g ∈ G₁
      · by_cases h2 : g ∈ G₂
        · exact Or.inr ⟨⟨h1, h2⟩, fun h3 => hg ⟨⟨h1, h2⟩, h3⟩⟩
        · exact Or.inl (Or.inr h2)
      · exact Or.inl (Or.inl h1)
    have hle : μ Evᶜ ≤ μ G₁ᶜ + μ G₂ᶜ + μ (s n) :=
      (measure_mono hsub).trans ((measure_union_le _ _).trans
        (add_le_add (measure_union_le _ _) le_rfl))
    have h1' : μ G₁ᶜ ≤ ENNReal.ofReal (ε / 3) := by
      rw [← ENNReal.ofReal_toReal (measure_ne_top μ G₁ᶜ)]
      exact ENNReal.ofReal_le_ofReal hG₁P
    have h2' : μ G₂ᶜ ≤ ENNReal.ofReal (ε / 3) := by
      rw [← ENNReal.ofReal_toReal (measure_ne_top μ G₂ᶜ)]
      exact ENNReal.ofReal_le_ofReal hG₂P
    have htot : μ Evᶜ ≤ ENNReal.ofReal ε := by
      refine hle.trans ?_
      calc μ G₁ᶜ + μ G₂ᶜ + μ (s n)
          ≤ ENNReal.ofReal (ε / 3) + ENNReal.ofReal (ε / 3) + ENNReal.ofReal (ε / 3) :=
            add_le_add (add_le_add h1' h2') hn.le
        _ = ENNReal.ofReal ε := by
            rw [← ENNReal.ofReal_add hε3.le hε3.le, ← ENNReal.ofReal_add (by positivity) hε3.le]
            congr 1; ring
    exact ENNReal.toReal_le_of_le_ofReal hε.le htot
  · -- the detours on the success event
    filter_upwards [hG₁ae, hconn, hFe] with g h1g h3g hgF hgFm
    have hgEv : g ∈ Ev := by rw [hgF]; exact hgFm
    obtain ⟨⟨hg1, -⟩, hgH⟩ := hgEv
    obtain ⟨-, hcov⟩ := h1g hg1
    rw [s20c_localDetours_iff]
    intro J c' e t hrel
    obtain ⟨o, ho, hco⟩ := hcov J c' e t hrel
    obtain ⟨hoM, -, hcost⟩ := hgH o ho
    have := h3g.2 o hoM ((n : ℝ) + 1) (by linarith) J c' e t hrel hco
    have h3 : (n : ℝ) + 1 + 2 = (n : ℝ) + 3 := by ring
    rwa [h3] at this

/-- **S20-CoreSplit (CONDITIONAL on pieces 1, 2, 5).** Pieces 3 and 4 are proved. -/
theorem s20L1339ACore_of_open_pieces (p : Parameters) (h1 : S20cObstacleClassInput p)
    (h2 : S20cMissedBoxInput p) (h5 : S20cSupMeasurableInput p) : S20L1339ACore p :=
  s20L1339ACore_of_pieces p h1 h2 (s20cConnectorInput_holds p) (s20cUSCInput_holds p) h5

/-- **Lemma 13.39 in local form** (`S20NormalizedLocalDetourTemplateInput`, consumed by §20's
Proposition 13.42 at labels) from pieces 1, 2, 5, through route A's reduction. -/
theorem s20c_normalizedLocalDetourTemplateInput (p : Parameters) (h1 : S20cObstacleClassInput p)
    (h2 : S20cMissedBoxInput p) (h5 : S20cSupMeasurableInput p) :
    S20NormalizedLocalDetourTemplateInput p :=
  s20NormalizedLocalDetourTemplateInput_of_core p (s20L1339ACore_of_open_pieces p h1 h2 h5)

/-- The same, in route B's form. -/
theorem s20c_fiberDetourTemplateInput (p : Parameters) (h1 : S20cObstacleClassInput p)
    (h2 : S20cMissedBoxInput p) (h5 : S20cSupMeasurableInput p) :
    T20BFiberDetourTemplateInput p :=
  (t20b_fiberDetourTemplateInput_iff p).2 (s20c_normalizedLocalDetourTemplateInput p h1 h2 h5)

/-- **S20-CoreSplit, the sharpest form**: the target from the three residuals — piece 1, the
mark-in-ball input behind piece 2 (`s20cMissedBoxInput_of_ballMarks`), and the Borel joint
relation behind piece 5 (`s20cSupMeasurableInput_of_borel`: locality proved,
null-measurability by Lusin). -/
theorem s20L1339ACore_of_residuals (p : Parameters) (h1 : S20cObstacleClassInput p)
    (h2 : S20cBallMarksInput p) (h5 : S20cSupBorelInput p) : S20L1339ACore p :=
  s20L1339ACore_of_open_pieces p h1 (s20cMissedBoxInput_of_ballMarks p h2)
    (s20cSupMeasurableInput_of_borel h5)

#print axioms s20L1339ACore_of_pieces
#print axioms s20L1339ACore_of_open_pieces
#print axioms s20c_normalizedLocalDetourTemplateInput
#print axioms s20c_fiberDetourTemplateInput
#print axioms s20cConnectorInput_holds
#print axioms s20cUSCInput_holds
#print axioms s20c_subarc_len
#print axioms s20c_localDetours_iff
#print axioms s20L1339ACore_of_residuals
#print axioms s20c_costLE_fiberConst
#print axioms s20cSupMeasurableInput_of_nullMeas
#print axioms s20cSupMeasurableInput_of_borel
#print axioms s20c_exists_missed_ball_catalog
#print axioms s20cMissedBoxInput_of_ballMarks

end PositiveQMetric
