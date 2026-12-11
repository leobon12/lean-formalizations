import PositiveQMetric.S20.S20I1I2Annular

/-!
# S20-Annular (2/4): §20's corrected span cap with the tested shortcut read in the annulus

Copy-and-change (generator `planning/drafts/S20-Annular/mkspanA.py`) of

* `S20/S20ChainSpanCap.lean:119–249` (`ThinShellSpanCapInputR`, `S20LocalQuantilesR`,
  `exists_baseline_and_local_quantilesR`): the definitions get a separate read region `Wi`
  (new parameter after `W`) for the tested shortcut `E.internal Wi (P a, P t)`; the path
  quantifier keeps `P 0, P 1 ∉ W`. The proof of SV-20.15 is unchanged.
* `S20/S20SpanCapR.lean:112–389` (`s20scr_spanCap_det`, `s20scr_input_of_ae`,
  `thinShellSpanCapInputR_holds`, `_of_optimal`): field 3's instance with `Wi = s20i2Wi d`
  (`{1/2 < ‖·‖_∞ < 4}`). The paper's proof of Lemma 13.37 (2) tests the no-shortcut premise only at
  contact intervals whose endpoints lie on the thin shells `{16/5 ≤ ‖·‖_∞ < 15/4}` and whose
  connector runs in an open shell `{R_j < ‖·‖_∞ < R_{j+1}} ⊆ Wi`; so the internal metric of `Wi`
  bounds the connector exactly as that of `W` did (the only proof edits: the two memberships `hW`,
  `hγW` now also check `1/2 < ‖·‖_∞`).

The annular premise is weaker than the ball premise (`E.internal W ≤ E.internal Wi`), so these
statements are stronger than the originals. Names carry the suffix `RA` / `scra`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal NNReal
open HigherDimLQGMetric.DGZ (linfDist)

namespace PositiveQMetric

open Assembly HigherDimLQGMetric

/-- SV-20.15's span-cap input in corrected form: the paths of Lemma 13.37 (2) start and end
outside the working region `W` (as the contract's paths do), so that the shell contacts
bracket the collector span. Otherwise identical to `ThinShellSpanCapInput`. -/
def ThinShellSpanCapInputRA {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (ℙ : MeasureTheory.Measure Ω) (E D : Ω → ExtMetric (Space d))
    (collector W Wi shells ends : Set (Space d)) (c ε : ℝ) : Prop :=
  ∃ H : Ω → ℝ≥0∞, AEMeasurable H ℙ ∧ (∀ᵐ ω ∂ℙ, H ω < ∞) ∧
    ∀ (ω : Ω) (P : ℝ → Space d) (μ : MeasureTheory.Measure ℝ),
      ContinuousOn P (Icc (0 : ℝ) 1) → P 0 ∉ W → P 1 ∉ W →
      MeasureTheory.IsFiniteMeasure μ →
      MeasureTheory.NullSingletonClass μ →
      (∀ a b : ℝ, 0 ≤ a → a ≤ b → b ≤ 1 → MapsTo P (Icc a b) shells →
        (D ω).len P a b ≤ μ (Icc a b)) →
      ∀ b ∈ Ioc (0 : ℝ) 1,
        (¬ ∃ a t : ℝ, 0 ≤ a ∧ a < t ∧ t ≤ 1 ∧ P a ∈ ends ∧ P t ∈ ends ∧
            (∃ u ∈ Icc a t, P u ∈ collector) ∧
            ∃ ha : P a ∈ Wi, ∃ ht : P t ∈ Wi,
            ENNReal.ofReal b ≤ μ (Icc a t) ∧
            (E ω).internal Wi (⟨P a, ha⟩, ⟨P t, ht⟩) <
              ENNReal.ofReal c * μ (Icc a t)) →
        ∀ s t : ℝ, 0 ≤ s → s ≤ t → t ≤ 1 → P s ∈ collector → P t ∈ collector →
          μ (Icc s t) ≤ ENNReal.ofReal (1 / (1 - ε / (c + ε))) +
            H ω / ENNReal.ofReal (c + ε)

/-- The data of SV-20.15 that hold on the local event, for one sample. `Kin i` and
`Kout i` are the two faces of the `i`-th untouched crossing (gap, inner and outer exit
strips, collector shell, and the baseline plateau). -/
structure S20LocalQuantilesRA {d : ℕ} {ι : Type*} (E D : ExtMetric (Space d))
    (Kin Kout : ι → Set (Space d)) (lower : ι → ℝ)
    (collector W Wi shells ends : Set (Space d)) (c : ℝ) (A : ℝ) : Prop where
  /-- Positive original lower crossing bounds. -/
  crossing : ∀ i, ∀ x ∈ Kin i, ∀ y ∈ Kout i, ENNReal.ofReal (lower i) ≤ D (x, y)
  /-- The depth-independent collector span cap, uniform over thresholds `0<b≤1`. -/
  spanCap : ∀ (P : ℝ → Space d) (μ : Measure ℝ),
      ContinuousOn P (Icc (0 : ℝ) 1) → P 0 ∉ W → P 1 ∉ W →
      IsFiniteMeasure μ → NullSingletonClass μ →
      (∀ a b : ℝ, 0 ≤ a → a ≤ b → b ≤ 1 → MapsTo P (Icc a b) shells →
        D.len P a b ≤ μ (Icc a b)) →
      ∀ b ∈ Ioc (0 : ℝ) 1,
        (¬ ∃ a t : ℝ, 0 ≤ a ∧ a < t ∧ t ≤ 1 ∧ P a ∈ ends ∧ P t ∈ ends ∧
            (∃ u ∈ Icc a t, P u ∈ collector) ∧
            ∃ ha : P a ∈ Wi, ∃ ht : P t ∈ Wi,
            ENNReal.ofReal b ≤ μ (Icc a t) ∧
            E.internal Wi (⟨P a, ha⟩, ⟨P t, ht⟩) < ENNReal.ofReal c * μ (Icc a t)) →
        ∀ s t : ℝ, 0 ≤ s → s ≤ t → t ≤ 1 → P s ∈ collector → P t ∈ collector →
          μ (Icc s t) ≤ ENNReal.ofReal A

/-- SV-20.15: given `p < 1`, there are deterministic positive lower crossing bounds,
one finite span cap `A`, and a null-measurable event of probability `> p` on which all
hold. The baseline gain follows on this event from `s20_baseline_insertionGain` with
the plateau crossing bound. Inputs: positivity of compact crossings is proved
(Lemma 12.4, `LSCMetric.compact_set_distance_pos`); measurability of the crossing
distances (`CompactDistanceMeasurableInput`) and the span cap of Lemma 13.37
(`ThinShellSpanCapInputRA`, applied at the thin-shell ratio `c`) are named inputs. -/
theorem exists_baseline_and_local_quantilesRA {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {ℙ : Measure Ω} [IsProbabilityMeasure ℙ] (E : Ω → ExtMetric (Space d))
    (D : Ω → LSCMetric (Space d))
    (hmeas : CompactDistanceMeasurableInput ℙ (fun ω => (D ω).toExtMetric))
    {collector W Wi shells ends : Set (Space d)} {c ε : ℝ} (hc : 0 < c) (hε : 0 < ε)
    (hspan : ThinShellSpanCapInputRA ℙ E (fun ω => (D ω).toExtMetric) collector W Wi
      shells ends c ε)
    {ι : Type*} [Fintype ι] (Kin Kout : ι → Set (Space d))
    (hKin : ∀ i, IsCompact (Kin i)) (hKout : ∀ i, IsCompact (Kout i))
    (hdisj : ∀ i, Disjoint (Kin i) (Kout i)) {p : ℝ} (hp0 : 0 ≤ p) (hp : p < 1) :
    ∃ (lower : ι → ℝ) (A : ℝ) (ev : Set Ω), (∀ i, 0 < lower i) ∧ 0 ≤ A ∧
      NullMeasurableSet ev ℙ ∧ ENNReal.ofReal p < ℙ ev ∧
      ∀ ω ∈ ev, S20LocalQuantilesRA (E ω) (D ω).toExtMetric Kin Kout lower collector W
        Wi shells ends c A := by
  classical
  obtain ⟨H, hHm, hHfin, hHcap⟩ := hspan
  -- split the failure allowance
  set n : ℕ := Fintype.card ι with hn
  set δ : ℝ := (1 - p) / ((n : ℝ) + 2) with hδ
  have hδpos : 0 < δ := div_pos (by linarith) (by positivity)
  let X : ι → Ω → ℝ≥0∞ := fun i ω => ⨅ (x ∈ Kin i) (y ∈ Kout i), D ω (x, y)
  have hXpos : ∀ i ω, 0 < X i ω := fun i ω =>
    (D ω).compact_set_distance_pos (hKin i) (hKout i) (hdisj i)
  have hlow : ∀ i, ∃ a : ℝ, 0 < a ∧ ℙ {ω | X i ω ≤ ENNReal.ofReal a} < ENNReal.ofReal δ :=
    fun i => s20_exists_lower_quantile (hmeas _ _ (hKin i) (hKout i))
      (Eventually.of_forall (hXpos i)) hδpos
  choose a ha hafail using hlow
  obtain ⟨AH, hAH, hAHfail⟩ := s20_exists_upper_quantile hHm hHfin hδpos
  let A : ℝ := 1 / (1 - ε / (c + ε)) + AH / (c + ε)
  have hq : ε / (c + ε) < 1 := (div_lt_one (by linarith)).mpr (by linarith)
  have hA : 0 ≤ A := add_nonneg (le_of_lt (one_div_pos.mpr (by linarith)))
    (div_nonneg hAH (by linarith))
  let bad : Set Ω := (⋃ i, {ω | X i ω ≤ ENNReal.ofReal (a i)}) ∪
    {ω | ENNReal.ofReal AH < H ω}
  let ev : Set Ω := badᶜ
  have hbadm : NullMeasurableSet bad ℙ :=
    (NullMeasurableSet.iUnion fun i => nullMeasurableSet_le (hmeas _ _ (hKin i) (hKout i))
      aemeasurable_const).union (nullMeasurableSet_lt aemeasurable_const hHm)
  have hbad : ℙ bad ≤ ENNReal.ofReal (((n : ℝ) + 1) * δ) := by
    calc ℙ bad ≤ ∑ i, ℙ {ω | X i ω ≤ ENNReal.ofReal (a i)} +
          ℙ {ω | ENNReal.ofReal AH < H ω} :=
          (measure_union_le _ _).trans (add_le_add (measure_iUnion_fintype_le _ _) le_rfl)
      _ ≤ ∑ _i : ι, ENNReal.ofReal δ + ENNReal.ofReal δ :=
          add_le_add (Finset.sum_le_sum fun i _ => (hafail i).le) hAHfail.le
      _ = ENNReal.ofReal (((n : ℝ) + 1) * δ) := by
          rw [Finset.sum_const, Finset.card_univ, ← hn, nsmul_eq_mul,
            ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity),
            ← ENNReal.ofReal_add (by positivity) hδpos.le]
          congr 1
          ring
  have hsmall : ((n : ℝ) + 1) * δ < 1 - p := by
    rw [hδ, mul_div_assoc', div_lt_iff₀ (by positivity)]
    nlinarith
  refine ⟨a, A, ev, ha, hA, hbadm.compl, ?_, ?_⟩
  · have hle : ℙ ev = 1 - ℙ bad := by
      rw [measure_compl₀ hbadm (measure_ne_top _ _), measure_univ]
    rw [hle]
    have h1 : ℙ bad < ENNReal.ofReal (1 - p) := hbad.trans_lt
      ((ENNReal.ofReal_lt_ofReal_iff (by linarith)).mpr hsmall)
    have hbad1 : ℙ bad ≤ 1 := prob_le_one
    have hbr : (ℙ bad).toReal < 1 - p := by
      have := (ENNReal.toReal_lt_toReal (measure_ne_top _ _) ENNReal.ofReal_ne_top).mpr h1
      rwa [ENNReal.toReal_ofReal (by linarith)] at this
    rw [← ENNReal.ofReal_toReal (measure_ne_top ℙ bad), ← ENNReal.ofReal_one,
      ← ENNReal.ofReal_sub _ ENNReal.toReal_nonneg]
    exact (ENNReal.ofReal_lt_ofReal_iff (by linarith)).mpr (by linarith)
  · intro ω hω
    simp only [ev, bad, mem_compl_iff, mem_union, mem_iUnion, mem_ofPred_eq, not_or,
      not_exists, not_le, not_lt] at hω
    obtain ⟨hcross, hHω⟩ := hω
    refine ⟨fun i x hx y hy => ?_, ?_⟩
    · exact (hcross i).le.trans (iInf₂_le_of_le x hx (iInf₂_le_of_le y hy le_rfl))
    · intro P μ hP hP0 hP1 hfinμ hnull hdom b hb hno s t hs hst ht hPs hPt
      have h := hHcap ω P μ hP hP0 hP1 hfinμ hnull hdom b hb hno s t hs hst ht hPs hPt
      apply h.trans
      rw [ENNReal.ofReal_add (le_of_lt (one_div_pos.mpr (by linarith)))
        (div_nonneg hAH (by linarith)), ENNReal.ofReal_div_of_pos (show 0 < c + ε by linarith)]
      exact add_le_add le_rfl (ENNReal.div_le_div_right hHω _)

section Det

variable {d : ℕ}

/-- **Lemma 13.37 (2) at one outcome, for paths starting and ending outside `W`.** Let `R_j ↑` be
cubical shell radii about `0` inside `[16/5, 15/4)` (so the closed shells lie in the shell region
`s20scrShells`), and assume Lemma 13.36's connector conclusion (13.33) with unit `1` and costs `H_j`.
For every continuous path `P` on `[0,1]` with `P 0, P 1 ∉ W`, every finite atomless measure `μ`
dominating `D`-length on the shell region, and every threshold `0 < b ≤ 1`: if no interval with
contact endpoints, a collector visit, mass `≥ b` and an internal `E`-shortcut in the annulus
`Wi = s20i2Wi d` (S20-Annular; in place of `W`) of ratio `< c`
exists, the mass between two collector visits is at most `1/(1−q) + (Σ q^j H_j)/(c+ε)`. -/
theorem s20scra_spanCap_det {D E : ExtMetric (Space d)} {R : ℕ → ℝ} (hR : StrictMono R)
    (hR0 : 16 / 5 ≤ R 0) {Rb : ℝ} (hRb : ∀ j, R j ≤ Rb) (hRb' : Rb < 15 / 4)
    {c ε : ℝ} (hc : 0 < c) (hε : 0 < ε) {H : ℕ → ℝ≥0∞}
    (hconn : S19.B2ShellConnectors D E 0 R ε 1 H)
    {P : ℝ → Space d} {μ : Measure ℝ} (hP : ContinuousOn P (Icc (0 : ℝ) 1))
    (hP0 : P 0 ∉ s20W d) (hP1 : P 1 ∉ s20W d) [IsFiniteMeasure μ] [NullSingletonClass μ]
    (hdom : ∀ a b : ℝ, 0 ≤ a → a ≤ b → b ≤ 1 → MapsTo P (Icc a b) (s20scrShells d) →
      D.len P a b ≤ μ (Icc a b))
    {b : ℝ} (hb : 0 < b) (hb1 : b ≤ 1)
    (hno : ¬ ∃ a t : ℝ, 0 ≤ a ∧ a < t ∧ t ≤ 1 ∧ P a ∈ s20scrShells d ∧ P t ∈ s20scrShells d ∧
        (∃ u ∈ Icc a t, P u ∈ s20chColl d) ∧
        ∃ ha : P a ∈ s20i2Wi d, ∃ ht : P t ∈ s20i2Wi d,
        ENNReal.ofReal b ≤ μ (Icc a t) ∧
        E.internal (s20i2Wi d) (⟨P a, ha⟩, ⟨P t, ht⟩) < ENNReal.ofReal c * μ (Icc a t))
    {t₁ t₂ : ℝ} (ht₁ : 0 ≤ t₁) (ht₁₂ : t₁ ≤ t₂) (ht₂ : t₂ ≤ 1)
    (hP₁ : P t₁ ∈ s20chColl d) (hP₂ : P t₂ ∈ s20chColl d) :
    μ (Icc t₁ t₂) ≤ ENNReal.ofReal (1 / (1 - ε / (c + ε))) +
      (∑' j, ENNReal.ofReal ((ε / (c + ε)) ^ j) * H j) / ENNReal.ofReal (c + ε) := by
  classical
  have hd : 0 < c + ε := by linarith
  have hq : 0 < ε / (c + ε) := div_pos hε hd
  -- an infinite discounted series makes the bound trivial
  by_cases hsum : ∑' j, ENNReal.ofReal ((ε / (c + ε)) ^ j) * H j = ∞
  · rw [hsum, ENNReal.top_div_of_ne_top ENNReal.ofReal_ne_top, add_top]
    exact le_top
  replace hsum := lt_top_iff_ne_top.mpr hsum
  -- the radial function and the nested collector intervals of the shells
  set f : ℝ → ℝ := fun t => linfDist 0 (P t) with hfdef
  have hf : ∀ t, f t = s20Rad (P t) := fun t => s20scr_linfDist_zero (P t)
  have hfc : ContinuousOn f (Icc 0 1) :=
    (HigherDimLQGMetric.DGZ.continuous_linfDist 0).comp_continuousOn hP
  have hRinf : ∀ j, R j < 15 / 4 := fun j => (hRb j).trans_lt hRb'
  have h0 : (15 / 4 : ℝ) < f 0 := by
    rw [hf]; have : ¬ s20Rad (P 0) < 4 := hP0; linarith [not_lt.mp this]
  have hT : (15 / 4 : ℝ) < f 1 := by
    rw [hf]; have : ¬ s20Rad (P 1) < 4 := hP1; linarith [not_lt.mp this]
  have hcol₁ : f t₁ ≤ 3 := by rw [hf]; exact hP₁
  have hcol₂ : f t₂ ≤ 3 := by rw [hf]; exact hP₂
  have hR3 : ∀ j, (3 : ℝ) < R j := fun j =>
    lt_of_lt_of_le (by norm_num) (hR0.trans (hR.monotone (Nat.zero_le j)))
  have ht₁I : t₁ ∈ Icc (0 : ℝ) 1 := ⟨ht₁, ht₁₂.trans ht₂⟩
  have ht₂I : t₂ ∈ Icc (0 : ℝ) 1 := ⟨ht₁.trans ht₁₂, ht₂⟩
  obtain ⟨a, b', u, v, hmain, -, hmass, hmassT, hbr⟩ :=
    s19_exists_nested_collector_shells μ R zero_le_one hfc hR hRinf h0 hT
      ⟨t₁, ht₁I, hcol₁.trans (hR3 0).le⟩
  have hRle : ∀ j, R j ≤ R (j + 1) := fun j => (hR (Nat.lt_succ_self j)).le
  have hRj0 : ∀ j, R 0 ≤ R j := fun j => hR.monotone (Nat.zero_le j)
  -- the two untouched arms lie in the closed shell, hence in the shell region
  have hclm : ∀ j, ∀ t ∈ Icc (u j) (a j), R j ≤ f t ∧ f t ≤ R (j + 1) := by
    intro j
    obtain ⟨-, -, -, -, -, hfa, -, hfu, -, hin, -, -⟩ := hmain j
    exact S19.b2_Icc_bounds ⟨by rw [hfu]; exact hRle j, by rw [hfu]⟩
      ⟨by rw [hfa], by rw [hfa]; exact hRle j⟩ hin
  have hclp : ∀ j, ∀ t ∈ Icc (b' j) (v j), R j ≤ f t ∧ f t ≤ R (j + 1) := by
    intro j
    obtain ⟨-, -, -, -, -, -, hfb, -, hfv, -, hout, -⟩ := hmain j
    exact S19.b2_Icc_bounds ⟨by rw [hfb], by rw [hfb]; exact hRle j⟩
      ⟨by rw [hfv]; exact hRle j, by rw [hfv]⟩ hout
  have hinsh : ∀ j t, R j ≤ f t → f t ≤ R (j + 1) → P t ∈ s20scrShells d := by
    intro j t h1 h2
    rw [hf] at h1 h2
    exact ⟨hR0.trans ((hRj0 j).trans h1), h2.trans_lt (hRinf (j + 1))⟩
  have hu0 : ∀ j, 0 ≤ u j := fun j => (hmain j).1
  have haT : ∀ j, a j ≤ 1 := fun j =>
    (hmain j).2.2.1.trans ((hmain j).2.2.2.1.le.trans (hmain j).2.2.2.2.1)
  have hb0 : ∀ j, 0 ≤ b' j := fun j =>
    ((hmain j).1.trans (hmain j).2.1.le).trans (hmain j).2.2.1
  have hvT : ∀ j, v j ≤ 1 := fun j => (hmain j).2.2.2.2.1
  have hdomm : ∀ j a₁ b₁, u j ≤ a₁ → a₁ ≤ b₁ → b₁ ≤ a j → D.len P a₁ b₁ ≤ μ (Icc a₁ b₁) :=
    fun j a₁ b₁ h1 h2 h3 => hdom a₁ b₁ ((hu0 j).trans h1) h2 (h3.trans (haT j)) fun t ht =>
      hinsh j t (hclm j t ⟨h1.trans ht.1, ht.2.trans h3⟩).1
        (hclm j t ⟨h1.trans ht.1, ht.2.trans h3⟩).2
  have hdomp : ∀ j a₁ b₁, b' j ≤ a₁ → a₁ ≤ b₁ → b₁ ≤ v j → D.len P a₁ b₁ ≤ μ (Icc a₁ b₁) :=
    fun j a₁ b₁ h1 h2 h3 => hdom a₁ b₁ ((hb0 j).trans h1) h2 (h3.trans (hvT j)) fun t ht =>
      hinsh j t (hclp j t ⟨h1.trans ht.1, ht.2.trans h3⟩).1
        (hclp j t ⟨h1.trans ht.1, ht.2.trans h3⟩).2
  have hlm : ∀ j, D.len P (u j) (a j) ≤ μ (Icc (u j) (a j)) := fun j =>
    hdomm j _ _ le_rfl (hmain j).2.1.le le_rfl
  have hlp : ∀ j, D.len P (b' j) (v j) ≤ μ (Icc (b' j) (v j)) := fun j =>
    hdomp j _ _ le_rfl (hmain j).2.2.2.1.le le_rfl
  have hcm : ∀ j, D.IsCurve P (u j) (a j) := fun j =>
    s20scr_isCurve_of_dom D (hmain j).2.1.le fun a₁ b₁ h1 h2 h3 => hdomm j a₁ b₁ h1 h2 h3
  have hcp : ∀ j, D.IsCurve P (b' j) (v j) := fun j =>
    s20scr_isCurve_of_dom D (hmain j).2.2.2.1.le fun a₁ b₁ h1 h2 h3 => hdomp j a₁ b₁ h1 h2 h3
  have harmm : ∀ j, S19.b2ShellArm 0 R j P (u j) (a j) := by
    intro j
    obtain ⟨-, hua, -, -, -, hfa, -, hfu, -, -, -, -⟩ := hmain j
    exact ⟨hua, hP.mono (Icc_subset_Icc (hu0 j) (haT j)), hclm j, Or.inl ⟨hfu, hfa⟩⟩
  have harmp : ∀ j, S19.b2ShellArm 0 R j P (b' j) (v j) := by
    intro j
    obtain ⟨-, -, -, hbv, -, -, hfb, -, hfv, -, -, -⟩ := hmain j
    exact ⟨hbv, hP.mono (Icc_subset_Icc (hb0 j) (hvT j)), hclp j, Or.inr ⟨hfb, hfv⟩⟩
  have hfinm : ∀ j, D.len P (u j) (a j) < ∞ := fun j => (hlm j).trans_lt (measure_lt_top _ _)
  have hfinp : ∀ j, D.len P (b' j) (v j) < ∞ := fun j => (hlp j).trans_lt (measure_lt_top _ _)
  -- Lemma 13.36's connectors between selected contacts
  choose tm htm tp htp γ c₀ c₁ hγ hγ0 hγ1 hγS hγlen using fun j =>
    hconn j P P (u j) (a j) (b' j) (v j) (harmm j) (harmp j) (hcm j) (hcp j) (hfinm j) (hfinp j)
  set arm : ℕ → ℝ≥0∞ := fun j => D.len P (u j) (a j) + D.len P (b' j) (v j) with harmdef
  have harm : ∀ j, arm j + μ (Icc (a j) (b' j)) ≤ μ (Icc (a (j + 1)) (b' (j + 1))) := fun j =>
    (add_le_add (add_le_add (hlm j) (hlp j)) le_rfl).trans (hmass j)
  have hq' : 0 < ε / (c + ε) := hq
  have hHfin := S19.b2_term_lt_top hq' hsum
  obtain ⟨hHsum, hHeq⟩ := S19.b2_tsum_toReal hq' hsum
  obtain ⟨hTnn, hTL, hTJ, hTarm, hcfin, hcost⟩ :=
    S19.b2_real_recurrence (μ := μ) (T := 1) (a := a) (b := b') (tm := tm) (tp := tp)
      (arm := arm) (Hj := H) (cost := fun j => E.len (γ j) (c₀ j) (c₁ j)) hε.le
      ENNReal.one_lt_top hHfin (fun j => (hbr j (tm j) (tp j) (htm j) (htp j)).1) hmassT harm
      (fun j => hγlen j)
  -- the no-shortcut premise at each contact interval
  have hnoj : ∀ j, b * (1 : ℝ≥0∞).toReal ≤ (μ (Icc (tm j) (tp j))).toReal →
      c * (μ (Icc (tm j) (tp j))).toReal ≤ (E.len (γ j) (c₀ j) (c₁ j)).toReal := by
    intro j hbig
    rw [ENNReal.toReal_one, mul_one] at hbig
    by_contra hlt
    push Not at hlt
    apply hno
    have ht₁J := (hmain j).2.2.2.2.2.2.2.2.2.2.2 t₁ ht₁I (hcol₁.trans (hR3 j).le)
    have hat₁ : a j < t₁ := lt_of_le_of_ne ht₁J.1 (by
      rintro rfl; rw [(hmain j).2.2.2.2.2.1] at hcol₁; linarith [hR3 j])
    have htmS : P (tm j) ∈ s20scrShells d := hinsh j _ (hclm j _ (htm j)).1 (hclm j _ (htm j)).2
    have htpS : P (tp j) ∈ s20scrShells d := hinsh j _ (hclp j _ (htp j)).1 (hclp j _ (htp j)).2
    have hW : ∀ x ∈ s20scrShells d, x ∈ s20i2Wi d := fun x hx =>
      show 1 / 2 < s20Rad x ∧ s20Rad x < 4 from
        ⟨lt_of_lt_of_le (by norm_num) hx.1, hx.2.trans (by norm_num)⟩
    have hγW : MapsTo (γ j) (Icc (c₀ j) (c₁ j)) (s20i2Wi d) := fun t ht => by
      have hx := hγS j ht
      show 1 / 2 < s20Rad (γ j t) ∧ s20Rad (γ j t) < 4
      rw [← s20scr_linfDist_zero]
      exact ⟨by linarith [hR0, hRj0 j, hx.1], hx.2.trans ((hRinf (j + 1)).trans (by norm_num))⟩
    refine ⟨tm j, tp j, (hu0 j).trans (htm j).1,
      ((htm j).2.trans_lt hat₁).trans_le (ht₁J.2.trans (htp j).1), (htp j).2.trans (hvT j),
      htmS, htpS, ⟨t₁, ⟨(htm j).2.trans ht₁J.1, ht₁J.2.trans (htp j).1⟩, hP₁⟩,
      hW _ htmS, hW _ htpS, ?_, ?_⟩
    · rw [← ENNReal.ofReal_toReal (measure_ne_top μ (Icc (tm j) (tp j)))]
      exact ENNReal.ofReal_le_ofReal hbig
    · have hint := E.internal_le_len (s20i2Wi d) (hγ j) hγW
      have heq : ((⟨P (tm j), hW _ htmS⟩, ⟨P (tp j), hW _ htpS⟩) : s20i2Wi d × s20i2Wi d) =
          (⟨γ j (c₀ j), hγW (left_mem_Icc.mpr (hγ j).1)⟩,
            ⟨γ j (c₁ j), hγW (right_mem_Icc.mpr (hγ j).1)⟩) := by
        ext <;> simp [hγ0 j, hγ1 j]
      rw [heq]
      refine hint.trans_lt ?_
      have hpos : 0 < c * (μ (Icc (tm j) (tp j))).toReal :=
        mul_pos hc (lt_of_lt_of_le hb hbig)
      calc E.len (γ j) (c₀ j) (c₁ j)
          = ENNReal.ofReal (E.len (γ j) (c₀ j) (c₁ j)).toReal :=
            (ENNReal.ofReal_toReal (hcfin j).ne).symm
        _ < ENNReal.ofReal (c * (μ (Icc (tm j) (tp j))).toReal) :=
            (ENNReal.ofReal_lt_ofReal_iff hpos).mpr hlt
        _ = ENNReal.ofReal c * μ (Icc (tm j) (tp j)) := by
            rw [ENNReal.ofReal_mul hc.le, ENNReal.ofReal_toReal (measure_ne_top _ _)]
  have hcap := s19_collector_span_of_no_shortcut hc hε ENNReal.toReal_nonneg hb hb1
    (fun j => (μ (Icc (a j) (b' j))).toReal) (fun j => (μ (Icc (tm j) (tp j))).toReal)
    (fun j => (arm j).toReal) (fun j => (E.len (γ j) (c₀ j) (c₁ j)).toReal)
    (fun j => (H j).toReal) hTnn hTL (fun j => ENNReal.toReal_nonneg) hTJ hTarm hcost hnoj
    hHsum
  rw [hHeq, ENNReal.toReal_one, mul_one] at hcap
  -- both collector visits lie in the first collector interval
  have hcol0 := (hmain 0).2.2.2.2.2.2.2.2.2.2.2
  have hsub : Icc t₁ t₂ ⊆ Icc (a 0) (b' 0) :=
    Icc_subset_Icc (hcol0 t₁ ht₁I (hcol₁.trans (hR3 0).le)).1
      (hcol0 t₂ ht₂I (hcol₂.trans (hR3 0).le)).2
  have h1q : 0 < 1 / (1 - ε / (c + ε)) :=
    one_div_pos.mpr (sub_pos.mpr ((div_lt_one hd).mpr (by linarith)))
  calc μ (Icc t₁ t₂) ≤ μ (Icc (a 0) (b' 0)) := measure_mono hsub
    _ = ENNReal.ofReal (μ (Icc (a 0) (b' 0))).toReal :=
        (ENNReal.ofReal_toReal (measure_ne_top _ _)).symm
    _ ≤ ENNReal.ofReal (1 / (1 - ε / (c + ε)) +
          (∑' j, ENNReal.ofReal ((ε / (c + ε)) ^ j) * H j).toReal / (c + ε)) :=
        ENNReal.ofReal_le_ofReal hcap
    _ = _ := by
        rw [ENNReal.ofReal_add h1q.le (div_nonneg ENNReal.toReal_nonneg hd.le),
          ENNReal.ofReal_div_of_pos hd, ENNReal.ofReal_toReal hsum.ne]

/-- **From the almost sure connectors to `ThinShellSpanCapInputRA`.** If the discounted series
`Σ q^j H_j` of Lemma 13.36's shell costs is a.e.-measurable and, almost surely, finite with the
connectors (13.33) in unit `1` for nested shells `R_j ↑` inside `[16/5, 15/4)`, then the corrected
span cap holds with `H = Σ q^j H_j` on the good event and `H = ∞` off it. -/
theorem s20scra_input_of_ae {Ω : Type*} [MeasurableSpace Ω] {ℙ : Measure Ω}
    {E D : Ω → ExtMetric (Space d)} {R : ℕ → ℝ} (hR : StrictMono R) (hR0 : 16 / 5 ≤ R 0)
    {Rb : ℝ} (hRb : ∀ j, R j ≤ Rb) (hRb' : Rb < 15 / 4) {c ε : ℝ} (hc : 0 < c) (hε : 0 < ε)
    (Hj : ℕ → Ω → ℝ≥0∞) (hHm : AEMeasurable (S19.b2Discounted (ε / (c + ε)) Hj) ℙ)
    (hae : ∀ᵐ ω ∂ℙ, S19.b2Discounted (ε / (c + ε)) Hj ω < ⊤ ∧
      S19.B2ShellConnectors (D ω) (E ω) 0 R ε (ENNReal.ofReal 1) (fun j => Hj j ω)) :
    ThinShellSpanCapInputRA ℙ E D (s20chColl d) (s20W d) (s20i2Wi d) (s20scrShells d) (s20scrShells d) c ε := by
  classical
  let G : Set Ω := {ω | S19.B2ShellConnectors (D ω) (E ω) 0 R ε (ENNReal.ofReal 1) (fun j => Hj j ω)}
  let H' : Ω → ℝ≥0∞ := fun ω => if ω ∈ G then S19.b2Discounted (ε / (c + ε)) Hj ω else ⊤
  have hHeq : S19.b2Discounted (ε / (c + ε)) Hj =ᵐ[ℙ] H' := by
    filter_upwards [hae] with ω hω
    have hωG : ω ∈ G := hω.2
    simp only [H', hωG, ↓reduceIte]
  refine ⟨H', hHm.congr hHeq, ?_, ?_⟩
  · filter_upwards [hae] with ω hω
    have hωG : ω ∈ G := hω.2
    simp only [H', hωG, ↓reduceIte]
    exact hω.1
  · intro ω P μ hP hP0 hP1 hfin hnull hdom b hb hno s t hs hst ht hPs hPt
    by_cases hω : ω ∈ G
    · have hconn : S19.B2ShellConnectors (D ω) (E ω) 0 R ε 1 (fun j => Hj j ω) := by
        have h : S19.B2ShellConnectors (D ω) (E ω) 0 R ε (ENNReal.ofReal 1)
            (fun j => Hj j ω) := hω
        rwa [ENNReal.ofReal_one] at h
      have h := s20scra_spanCap_det hR hR0 hRb hRb' hc hε hconn hP hP0 hP1 hdom hb.1 hb.2 hno
        hs hst ht hPs hPt
      simp only [H', hω, ↓reduceIte]
      exact h
    · simp only [H', hω, ↓reduceIte]
      rw [ENNReal.top_div_of_ne_top ENNReal.ofReal_ne_top, add_top]
      exact le_top

end Det

/-! ### The corrected span cap for field 3's pair -/

/-- **S20-Annular (copy of S20-SpanCapR's theorem): Lemma 13.37 (2) for paths starting and ending
outside `W`, with the tested shortcut read in the annulus `s20i2Wi`, for field 3's pair.** For a canonical strong rule `Ecan`, a strong competitor `Dcomp` with the consumer's almost
sure upper comparison (`S21UpperComparisonInput`, as in `s20_prop1342_atLabels`), and every
thin-shell ratio `c > 0`, there is an arm charge `ε > 0` (Lemma 13.37's, `q = ε/(c+ε)`) such that
`ThinShellSpanCapInputRA` holds for the pinned law with the collector `s20chColl`, the working region
`s20W`, and `shells = ends = s20scrShells = {16/5 ≤ |x|_∞ < 15/4}` (inside the consumer windows:
`s20scrShells_sub_shells`, `s20scrShells_sub_ends`). Route: Lemmas 13.36–13.37 at `(0, 1)` for the
explicit shell family `t4spR (16/5)` (`s19_lemma13_37_of_shellMesh`, inputs `t4sc_inputsAt_holds`),
the unit `fieldUnit … 1 0 = 1` a.s. (normalized field), and `s20scra_input_of_ae`. -/
theorem thinShellSpanCapInputRA_holds (p : Parameters) {Ecan Dcomp : Rule p}
    (hcan : Canonical p Ecan) (hE : Strong p Ecan)
    (hcmp : S21UpperComparisonInput (normLGFLaw p.d) (fun g => (Dcomp g).toExtMetric)
      (fun g => (Ecan g).toExtMetric))
    {c : ℝ} (hc : 0 < c) :
    ∃ ε : ℝ, 0 < ε ∧ ThinShellSpanCapInputRA (normLGFLaw p.d) (fun g => (Ecan g).toExtMetric)
      (fun g => (Dcomp g).toExtMetric) (s20chColl p.d) (s20W p.d) (s20i2Wi p.d)
      (s20scrShells p.d)
      (s20scrShells p.d) c ε := by
  obtain ⟨C, hC, hEC⟩ := hcmp
  have hd2 : 2 ≤ p.d := le_trans (by norm_num) p.dimension
  obtain ⟨hprob, hnorm, -⟩ := s21_normLGFLaw_isLGFPlusCont hd2
  have := hprob
  have h0 : (0 : ℝ) ≤ 16 / 5 := by norm_num
  have h1 : (16 / 5 : ℝ) < 15 / 4 := by norm_num
  obtain ⟨⟨L, _, _, _, _, loc, Rl, hU3⟩, Y, hcore, hpt⟩ :=
    t4sc_inputsAt_holds p Ecan hcan hE (t4spR (16 / 5)) (t4spN (16 / 5)) (t4spR_pos h0 h1)
      (t4spR_mono h1) (t4spR_gap _) (t4spN_spec h1)
  obtain ⟨pm, B, ε, hp, hp1, hB, hε, hsmall, -, -, hHm, -, hae⟩ :=
    s19_lemma13_37_of_shellMesh (t4spR (16 / 5)) (t4spN (16 / 5)) (t4spR_pos h0 h1)
      (t4spR_mono h1) (t4spR_le h1) (t4spR_gap _) (t4spN_spec h1) p.dimension (normLGFLaw p.d)
      hnorm.1 (fun g => (Dcomp g).toExtMetric) (fun g => (Ecan g).toExtMetric) ⟨hC, hEC⟩ loc Rl
      hU3 p.ξ.2 hE.1 0 one_pos Y hcore hpt hc
  have hsm : StrictMono (t4spR (16 / 5)) := by
    refine strictMono_nat_of_lt_succ fun j => ?_
    have h1' := t4spR_gap (16 / 5 : ℝ) j
    have h2 : 0 < t4spA (16 / 5 : ℝ) * (1 / 2 : ℝ) ^ j := mul_pos (t4spA_pos h1) (by positivity)
    linarith
  have hr1 : (fun j => (1 : ℝ) * t4spR (16 / 5) j) = t4spR (16 / 5) := funext fun j => one_mul _
  refine ⟨ε, hε, s20scra_input_of_ae hsm (t4spR_gt h1 0).le (t4spR_le h1) (t4spRb_lt h1) hc hε _
    hHm ?_⟩
  filter_upwards [hae, hnorm.2] with g hg hg0
  refine ⟨hg.1, ?_⟩
  have hunit : S19.fieldUnit p.ξ.1 (Q p) (id g) 1 0 = ENNReal.ofReal 1 := by
    have hg0' : sphereAvg g 1 0 = 0 := hg0
    simp only [S19.fieldUnit, id, hg0', mul_zero, Real.exp_zero, Real.one_rpow, mul_one]
  have h2 := hg.2.1
  rw [hunit, hr1] at h2
  exact h2

/-- `thinShellSpanCapInputRA_holds` with the comparison taken from field 3's premise, the optimal
constant `I15OptimalConstant p Ecan Dcomp C` (as in `s20_prop1342_atLabels_of_optimal`). -/
theorem thinShellSpanCapInputRA_holds_of_optimal (p : Parameters) {Ecan Dcomp : Rule p}
    (hcan : Canonical p Ecan) (hE : Strong p Ecan) {C : ℝ}
    (hC : Interfaces.I15OptimalConstant p Ecan Dcomp C) {c : ℝ} (hc : 0 < c) :
    ∃ ε : ℝ, 0 < ε ∧ ThinShellSpanCapInputRA (normLGFLaw p.d) (fun g => (Ecan g).toExtMetric)
      (fun g => (Dcomp g).toExtMetric) (s20chColl p.d) (s20W p.d) (s20i2Wi p.d)
      (s20scrShells p.d)
      (s20scrShells p.d) c ε :=
  thinShellSpanCapInputRA_holds p hcan hE ⟨C, hC.1, hC.2.1⟩ hc

end PositiveQMetric

#print axioms PositiveQMetric.exists_baseline_and_local_quantilesRA
#print axioms PositiveQMetric.s20scra_spanCap_det
#print axioms PositiveQMetric.s20scra_input_of_ae
#print axioms PositiveQMetric.thinShellSpanCapInputRA_holds
#print axioms PositiveQMetric.thinShellSpanCapInputRA_holds_of_optimal
