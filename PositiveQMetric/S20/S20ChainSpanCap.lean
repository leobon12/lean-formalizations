import PositiveQMetric.S20.Baseline
import PositiveQMetric.S20.DepthAssembly

/-!
# §20's span cap (Lemma 13.37 (2)): false as typed, and the corrected form

* `s20ch_spanCap_refute`: a span cap quantified over **all** continuous paths, as in
  `ThinShellSpanCapInput`, `S20LocalQuantiles.spanCap`, `S20FixedData.hspan` and
  `S20BracketData.hspan`, is false as soon as the collector has a point outside `ends`
  and the bound is finite: the constant path at that point carries any finite atomless mass,
  meets neither the shells' domination nor a tested interval, and its collector span is the
  whole mass.
* Consequences: `s20ch_thinShellSpanCapInput_false` (for every nonzero law and `0 < c + ε`),
  `s20ch_localQuantiles_false`, `s20ch_fixedData_false` and `s20ch_bracketData_false` (every
  fixed datum with `0 ≤ ρc` is contradictory: the origin is in the collector, not in the ends).
* Paper (Lemma 13.37, text lines 4659–4688): "the shell contacts bracket an interval `J_j`
  with `µ(J_j) ≥ T_j`" holds only for paths that start and end outside the thin shells, which
  is the case for the contract's paths (endpoints outside `W`). The corrected input
  `ThinShellSpanCapInputR` carries `P 0 ∉ W`, `P 1 ∉ W`; `S20LocalQuantilesR` and
  `exists_baseline_and_local_quantilesR` repeat SV-20.15 verbatim with it.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal NNReal

namespace PositiveQMetric

/-- A constant path has zero length. -/
theorem s20ch_len_const {d : ℕ} (D : ExtMetric (Space d)) (x : Space d) (a b : ℝ) :
    D.len (fun _ => x) a b = 0 :=
  eVariationOn.constant_on (by
    rintro _ ⟨s, -, rfl⟩ _ ⟨t, -, rfl⟩
    rfl)

/-- **The span cap over all paths is false.** For any finite bound `B`, a collector point
`x ∉ ends` refutes it: the constant path at `x` with the mass `(B+1)·Leb|[0,1]`. -/
theorem s20ch_spanCap_refute {d : ℕ} {E D : ExtMetric (Space d)}
    {collector W shells ends : Set (Space d)} {c : ℝ} {B : ℝ≥0∞} (hB : B ≠ ∞)
    {x : Space d} (hx : x ∈ collector) (hxe : x ∉ ends)
    (hcap : ∀ (P : ℝ → Space d) (μ : Measure ℝ),
      ContinuousOn P (Icc (0 : ℝ) 1) → IsFiniteMeasure μ → NullSingletonClass μ →
      (∀ a b : ℝ, 0 ≤ a → a ≤ b → b ≤ 1 → MapsTo P (Icc a b) shells →
        D.len P a b ≤ μ (Icc a b)) →
      ∀ b ∈ Ioc (0 : ℝ) 1,
        (¬ ∃ a t : ℝ, 0 ≤ a ∧ a < t ∧ t ≤ 1 ∧ P a ∈ ends ∧ P t ∈ ends ∧
            (∃ u ∈ Icc a t, P u ∈ collector) ∧
            ∃ ha : P a ∈ W, ∃ ht : P t ∈ W,
            ENNReal.ofReal b ≤ μ (Icc a t) ∧
            E.internal W (⟨P a, ha⟩, ⟨P t, ht⟩) < ENNReal.ofReal c * μ (Icc a t)) →
        ∀ s t : ℝ, 0 ≤ s → s ≤ t → t ≤ 1 → P s ∈ collector → P t ∈ collector →
          μ (Icc s t) ≤ B) : False := by
  have hμ : ∀ s, MeasurableSet s →
      ((volume.restrict (Icc (0 : ℝ) 1)).withDensity (fun _ => B + 1)) s =
        (B + 1) * volume (s ∩ Icc (0 : ℝ) 1) := by
    intro s hs
    rw [withDensity_apply _ hs, setLIntegral_const, Measure.restrict_apply hs]
  have hB1 : B + 1 ≠ ∞ := ENNReal.add_ne_top.mpr ⟨hB, ENNReal.one_ne_top⟩
  have hfin : IsFiniteMeasure
      ((volume.restrict (Icc (0 : ℝ) 1)).withDensity (fun _ => B + 1)) := ⟨by
    rw [hμ _ MeasurableSet.univ, univ_inter, Real.volume_Icc]
    exact ENNReal.mul_lt_top hB1.lt_top ENNReal.ofReal_lt_top⟩
  have h := hcap (fun _ => x) _ continuousOn_const hfin inferInstance
    (fun a b _ _ _ _ => by rw [s20ch_len_const]; exact bot_le) 1 ⟨one_pos, le_rfl⟩
    (fun ⟨_, _, _, _, _, ha, _⟩ => hxe ha) 0 1 le_rfl zero_le_one le_rfl hx hx
  rw [hμ _ measurableSet_Icc, inter_self, Real.volume_Icc, sub_zero, ENNReal.ofReal_one,
    mul_one] at h
  exact absurd h (not_le.mpr (ENNReal.lt_add_right hB one_ne_zero))

/-- `ThinShellSpanCapInput` (SV-20.15's input for Lemma 13.37 (2)) is **false** for every
nonzero law, every pair of metric families and every `0 < c + ε`, once the collector has a
point outside `ends`. -/
theorem s20ch_thinShellSpanCapInput_false {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {ℙ : Measure Ω} (hℙ : ℙ ≠ 0) {E D : Ω → ExtMetric (Space d)}
    {collector W shells ends : Set (Space d)} {c ε : ℝ} (hcε : 0 < c + ε)
    {x : Space d} (hx : x ∈ collector) (hxe : x ∉ ends) :
    ¬ ThinShellSpanCapInput ℙ E D collector W shells ends c ε := by
  rintro ⟨H, -, hHfin, hcap⟩
  have : (ae ℙ).NeBot := ae_neBot.mpr hℙ
  obtain ⟨ω, hω⟩ := hHfin.exists
  exact s20ch_spanCap_refute (ENNReal.add_ne_top.mpr ⟨ENNReal.ofReal_ne_top,
    ENNReal.div_ne_top hω.ne (ENNReal.ofReal_pos.mpr hcε).ne'⟩) hx hxe (hcap ω)

/-- The local quantile data of SV-20.15 are contradictory once the collector has a point
outside `ends`. -/
theorem s20ch_localQuantiles_false {d : ℕ} {ι : Type*} {E D : ExtMetric (Space d)}
    {Kin Kout : ι → Set (Space d)} {lower : ι → ℝ}
    {collector W shells ends : Set (Space d)} {c A : ℝ}
    (hq : S20LocalQuantiles E D Kin Kout lower collector W shells ends c A)
    {x : Space d} (hx : x ∈ collector) (hxe : x ∉ ends) : False :=
  s20ch_spanCap_refute ENNReal.ofReal_ne_top hx hxe hq.spanCap

theorem s20ch_rad_zero (d : ℕ) : s20Rad (0 : Space d) = 0 := by
  simp [s20Rad]

/-- Every `S20FixedData` with a nonnegative collector radius is contradictory (its field
`hspan`): `exists_fixed_depth_contract` is vacuous at every geometry used by §20. -/
theorem s20ch_fixedData_false {d : ℕ} (F : S20FixedData d) (hρ : 0 ≤ F.ρc) : False := by
  have hce : F.ρc < F.ρe := F.hr.2.2.2.2.2.1
  refine s20ch_spanCap_refute (E := F.E) (D := F.D) (W := s20W d) (shells := F.shells)
    (c := F.csh) ENNReal.ofReal_ne_top (x := 0) (show s20Rad (0 : Space d) ≤ F.ρc by
      rw [s20ch_rad_zero]; exact hρ) (fun h => ?_) F.hspan
  have := F.hends h
  simp only [mem_ofPred_eq, s20ch_rad_zero] at this
  linarith

/-- Every `S20BracketData` with a nonnegative collector radius is contradictory (its field
`hspan`). -/
theorem s20ch_bracketData_false {d : ℕ} (K : S20BracketData d) (hρ : 0 ≤ K.ρc) : False := by
  have hce : K.ρc < K.ρe := K.hr.2.2.2.2.2.1
  refine s20ch_spanCap_refute (E := K.E) (D := K.D) (W := s20W d) (shells := K.shells)
    (c := K.csh) ENNReal.ofReal_ne_top (x := 0) (show s20Rad (0 : Space d) ≤ K.ρc by
      rw [s20ch_rad_zero]; exact hρ) (fun h => ?_) K.hspan
  have := K.hends h
  simp only [mem_ofPred_eq, s20ch_rad_zero] at this
  linarith

/-- SV-20.15's span-cap input in corrected form: the paths of Lemma 13.37 (2) start and end
outside the working region `W` (as the contract's paths do), so that the shell contacts
bracket the collector span. Otherwise identical to `ThinShellSpanCapInput`. -/
def ThinShellSpanCapInputR {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (ℙ : MeasureTheory.Measure Ω) (E D : Ω → ExtMetric (Space d))
    (collector W shells ends : Set (Space d)) (c ε : ℝ) : Prop :=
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
            ∃ ha : P a ∈ W, ∃ ht : P t ∈ W,
            ENNReal.ofReal b ≤ μ (Icc a t) ∧
            (E ω).internal W (⟨P a, ha⟩, ⟨P t, ht⟩) <
              ENNReal.ofReal c * μ (Icc a t)) →
        ∀ s t : ℝ, 0 ≤ s → s ≤ t → t ≤ 1 → P s ∈ collector → P t ∈ collector →
          μ (Icc s t) ≤ ENNReal.ofReal (1 / (1 - ε / (c + ε))) +
            H ω / ENNReal.ofReal (c + ε)

/-- The data of SV-20.15 that hold on the local event, for one sample. `Kin i` and
`Kout i` are the two faces of the `i`-th untouched crossing (gap, inner and outer exit
strips, collector shell, and the baseline plateau). -/
structure S20LocalQuantilesR {d : ℕ} {ι : Type*} (E D : ExtMetric (Space d))
    (Kin Kout : ι → Set (Space d)) (lower : ι → ℝ)
    (collector W shells ends : Set (Space d)) (c : ℝ) (A : ℝ) : Prop where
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
            ∃ ha : P a ∈ W, ∃ ht : P t ∈ W,
            ENNReal.ofReal b ≤ μ (Icc a t) ∧
            E.internal W (⟨P a, ha⟩, ⟨P t, ht⟩) < ENNReal.ofReal c * μ (Icc a t)) →
        ∀ s t : ℝ, 0 ≤ s → s ≤ t → t ≤ 1 → P s ∈ collector → P t ∈ collector →
          μ (Icc s t) ≤ ENNReal.ofReal A

/-- SV-20.15: given `p < 1`, there are deterministic positive lower crossing bounds,
one finite span cap `A`, and a null-measurable event of probability `> p` on which all
hold. The baseline gain follows on this event from `s20_baseline_insertionGain` with
the plateau crossing bound. Inputs: positivity of compact crossings is proved
(Lemma 12.4, `LSCMetric.compact_set_distance_pos`); measurability of the crossing
distances (`CompactDistanceMeasurableInput`) and the span cap of Lemma 13.37
(`ThinShellSpanCapInputR`, applied at the thin-shell ratio `c`) are named inputs. -/
theorem exists_baseline_and_local_quantilesR {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {ℙ : Measure Ω} [IsProbabilityMeasure ℙ] (E : Ω → ExtMetric (Space d))
    (D : Ω → LSCMetric (Space d))
    (hmeas : CompactDistanceMeasurableInput ℙ (fun ω => (D ω).toExtMetric))
    {collector W shells ends : Set (Space d)} {c ε : ℝ} (hc : 0 < c) (hε : 0 < ε)
    (hspan : ThinShellSpanCapInputR ℙ E (fun ω => (D ω).toExtMetric) collector W shells ends c ε)
    {ι : Type*} [Fintype ι] (Kin Kout : ι → Set (Space d))
    (hKin : ∀ i, IsCompact (Kin i)) (hKout : ∀ i, IsCompact (Kout i))
    (hdisj : ∀ i, Disjoint (Kin i) (Kout i)) {p : ℝ} (hp0 : 0 ≤ p) (hp : p < 1) :
    ∃ (lower : ι → ℝ) (A : ℝ) (ev : Set Ω), (∀ i, 0 < lower i) ∧ 0 ≤ A ∧
      NullMeasurableSet ev ℙ ∧ ENNReal.ofReal p < ℙ ev ∧
      ∀ ω ∈ ev, S20LocalQuantilesR (E ω) (D ω).toExtMetric Kin Kout lower collector W
        shells ends c A := by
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


#print axioms s20ch_spanCap_refute
#print axioms s20ch_thinShellSpanCapInput_false
#print axioms s20ch_localQuantiles_false
#print axioms s20ch_fixedData_false
#print axioms s20ch_bracketData_false
#print axioms exists_baseline_and_local_quantilesR

end PositiveQMetric
