import PositiveQMetric.S09.BridgedConvSection

/-!
# The penalty-section clauses of the active-cell block data (bridged)

For a measurably selected network `Gs (idx p)` and jointly measurable old barriers `Fb i p`, the affected
fraction of cell `S = some z` is
`selXf i S p = |{t ∈ I_i | minSection(mark i, Fb i p)(t) ∈ obox(centre z, 2^{-K} r)}| / |I_i|`
(`0` at the outer cell), and `selDd i S p = ddMaj Cent D (selXf i S p) (Pc i S p)` on the copies whose
coefficient slice is integrable (`0` elsewhere, a null set). `selected_penalty_clauses` proves every
`xf`/`dd` clause of `S09ConvBlockDataActiveSel` and that `selDd` dominates the penalty term `dpen` of
`conv_active_increment_sec` (whose section is exactly this `minSection`).
-/

noncomputable section

open Set MeasureTheory
open scoped ENNReal NNReal

namespace PositiveQMetric

variable {d : ℕ}

/-- The affected fraction of mark `i` at cell `S`. -/
def selXf {α : Type*} {K Mb : ℕ} (T : NetworkGeometry d) (Gs : ℕ → MarkedPolygonalNetwork T)
    (idx : α → ℕ) (Fb : Fin 2 → α → Space d → ℝ) (r : ℝ) (i : Fin 2) :
    CellIdx d K Mb → α → ℝ
  | none => fun _ => 0
  | some z => fun p => volume.real {t | t ∈ Icc (T.left i) (T.right i) ∧
      ((Gs (idx p)).mark i).minSection (T.coordinate i) (Fb i p) t ∈
        HigherDimLFPP.DGZ.obox (cellCenter K z.1) ((dyadicScale (K : ℝ≥0)).1 * r)} /
      (T.right i - T.left i)

open Classical in
/-- The penalty majorant, truncated to the copies with integrable coefficient slice. -/
def selDd {α β : Type*} [MeasurableSpace α] (μ : Measure α) {K Mb : ℕ} (T : NetworkGeometry d)
    (Gs : ℕ → MarkedPolygonalNetwork T) (idx : α × β → ℕ) (Fb : Fin 2 → α × β → Space d → ℝ)
    (r Cent D : ℝ) (Pc : Fin 2 → CellIdx d K Mb → α × β → ℝ) (M : α × β → ℝ) (i : Fin 2)
    (S : CellIdx d K Mb) (p : α × β) : ℝ :=
  if p.2 ∈ sliceGood μ M then ddMaj Cent D (selXf (K := K) (Mb := Mb) T Gs idx Fb r i S p) (Pc i S p)
  else 0

/-- **The `xf`/`dd` clauses of the active-cell block data.** -/
theorem selected_penalty_clauses {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} [IsFiniteMeasure μ] {K Mb : ℕ} (T : NetworkGeometry d)
    (Gs : ℕ → MarkedPolygonalNetwork T) {idx : α × β → ℕ} (hidx : Measurable idx)
    {Fb : Fin 2 → α × β → Space d → ℝ}
    (hFb : ∀ i, Measurable (fun q : (α × β) × Space d => Fb i q.1 q.2)) {r Cent D : ℝ} (hr : 0 ≤ r)
    (hC : 0 ≤ Cent) (hD : ∀ i, 2 * ((dyadicScale (K : ℝ≥0)).1 * r) ≤ D * (T.right i - T.left i))
    {Pc : Fin 2 → CellIdx d K Mb → α × β → ℝ} {M : α × β → ℝ} (hPm : ∀ i S, Measurable (Pc i S))
    (hMm : Measurable M) (hP1 : ∀ p i S, 1 ≤ Pc i S p) (hPM : ∀ p i S, Pc i S p ≤ M p) :
    let xf : Fin 2 → CellIdx d K Mb → α × β → ℝ := fun i S => selXf T Gs idx Fb r i S
    let dd : Fin 2 → CellIdx d K Mb → α × β → ℝ := selDd μ T Gs idx Fb r Cent D Pc M
    (∀ i S, Measurable (xf i S)) ∧ (∀ i S, Measurable (dd i S)) ∧
    (∀ S ω, Integrable (fun h => dd 0 S (h, ω) + dd 1 S (h, ω)) μ) ∧
    (∀ p i S, 0 ≤ xf i S p) ∧ (∀ p i S, xf i S p ≤ D) ∧
    (∀ p i, ∑ S, xf i S p ≤ (((⌈2 * r⌉₊ + 1) ^ d : ℕ) : ℝ)) ∧ (∀ p i S, 0 ≤ dd i S p) ∧
    (∀ p i S, xf i S p = 0 → dd i S p = 0) ∧
    (∀ p i S, 0 < xf i S p → dd i S p ≤ Cent * xf i S p * (Pc i S p + Real.log (D / xf i S p))) ∧
    ∀ p, p.2 ∈ sliceGood μ M → ∀ i S {δ Mi dpen : ℝ}, 1 ≤ Cent → δ ≤ D → 1 + Mi ≤ Pc i S p →
      xf i S p ≤ δ → 0 ≤ dpen → (xf i S p = 0 → dpen = 0) →
      (0 < xf i S p → dpen ≤ (1 : ℝ)⁻¹ * xf i S p *
        ((1 + Real.log (Real.exp Mi)) + Real.log (δ / xf i S p))) →
      dpen ≤ dd i S p := by
  intro xf dd
  classical
  have hI : ∀ i, 0 < T.right i - T.left i := fun i => sub_pos.2 (T.interval_pos i)
  have hs : 0 < (dyadicScale (K : ℝ≥0)).1 := (dyadicScale (K : ℝ≥0)).2
  -- measurability of the fractions
  have hxm : ∀ i S, Measurable (xf i S) := by
    intro i S
    cases S with
    | none => exact measurable_const
    | some z =>
      exact measurable_selected_fraction T Gs hidx i (hFb i)
        (HigherDimLFPP.DGZ.isOpen_obox _ _).measurableSet
  -- range of the fractions
  have hx0 : ∀ p i S, 0 ≤ xf i S p := by
    intro p i S
    cases S with
    | none => exact le_rfl
    | some z => exact div_nonneg measureReal_nonneg (hI i).le
  have hxD : ∀ p i S, xf i S p ≤ D := by
    intro p i S
    have hD0 : 0 ≤ D := by
      have := hD i
      have h2 : 0 ≤ 2 * ((dyadicScale (K : ℝ≥0)).1 * r) := by positivity
      by_contra hneg
      have hneg' := lt_of_not_ge hneg
      nlinarith [hI i]
    cases S with
    | none => exact hD0
    | some z =>
      set c := cellCenter K z.1
      set j := T.coordinate i
      set w := (dyadicScale (K : ℝ≥0)).1 * r
      have hsub : {t | t ∈ Icc (T.left i) (T.right i) ∧
          ((Gs (idx p)).mark i).minSection j (Fb i p) t ∈ HigherDimLFPP.DGZ.obox c w} ⊆
          Ioo (c j - w) (c j + w) := by
        rintro t ⟨ht, hto⟩
        have hcoord := (((Gs (idx p)).mark i).minSection_spec j (Fb i p) ((Gs (idx p)).covers i)).1 t ht
        have h1 := hto j
        rw [hcoord] at h1
        rw [abs_lt] at h1
        exact ⟨by linarith [h1.1], by linarith [h1.2]⟩
      have hvol := measureReal_mono (μ := (volume : Measure ℝ)) hsub measure_Ioo_lt_top.ne
      have hw : 0 ≤ w := by positivity
      rw [Real.volume_real_Ioo_of_le (by linarith)] at hvol
      show volume.real _ / (T.right i - T.left i) ≤ D
      rw [div_le_iff₀ (hI i)]
      have := hD i
      linarith
  -- the majorant clauses
  have hdd_eq : ∀ i S p, dd i S p = if p.2 ∈ sliceGood μ M then ddMaj Cent D (xf i S p) (Pc i S p)
      else 0 := fun _ _ _ => rfl
  have hcl : ∀ p i S, _ := fun p i S => ddMaj_clauses hC (hx0 p i S) (hxD p i S) (hP1 p i S)
  refine ⟨hxm, fun i S => ?_, fun S ω => ?_, hx0, hxD, fun p i => ?_, fun p i S => ?_,
    fun p i S hz => ?_, fun p i S hpos => ?_, fun p hp i S δ Mi dpen hC1 hδD hMP hxδ hd0 hdz hdb => ?_⟩
  · have hg : MeasurableSet {p : α × β | p.2 ∈ sliceGood μ M} :=
      (measurableSet_sliceGood (μ := μ) hMm).preimage measurable_snd
    exact Measurable.ite (p := {p : α × β | p.2 ∈ sliceGood μ M}) hg
      (measurable_ddMaj Cent D (hxm i S) (hPm i S)) measurable_const
  · exact (integrable_ddMaj_slice hC (hxm 0 S) (hPm 0 S) hMm (fun p => hx0 p 0 S)
      (fun p => hxD p 0 S) (fun p => hP1 p 0 S) (fun p => hPM p 0 S) ω).add
      (integrable_ddMaj_slice hC (hxm 1 S) (hPm 1 S) hMm (fun p => hx0 p 1 S)
      (fun p => hxD p 1 S) (fun p => hP1 p 1 S) (fun p => hPM p 1 S) ω)
  · rw [Fintype.sum_option]
    have hsum := sum_cell_fraction_le K Mb r (T.interval_pos i).le
      (fun t => ((Gs (idx p)).mark i).minSection (T.coordinate i) (Fb i p) t)
      (fun z => ((Gs (idx p)).mark i).measurableSet_minSection _
        ((hFb i).comp (measurable_const.prodMk measurable_id)) _ _
        (HigherDimLFPP.DGZ.isOpen_obox _ _).measurableSet)
    have : ∑ z : {z : Fin d → ℤ // z ∈ fineBlockBox d K Mb}, xf i (some z) p =
        (∑ z : {z : Fin d → ℤ // z ∈ fineBlockBox d K Mb}, volume.real {t | t ∈ Icc (T.left i) (T.right i) ∧
          ((Gs (idx p)).mark i).minSection (T.coordinate i) (Fb i p) t ∈
            HigherDimLFPP.DGZ.obox (cellCenter K z.1) ((dyadicScale (K : ℝ≥0)).1 * r)}) /
          (T.right i - T.left i) := by
      rw [Finset.sum_div]; rfl
    rw [this, show xf i none p = 0 from rfl, zero_add, div_le_iff₀ (hI i)]
    exact hsum
  · rw [hdd_eq]; split_ifs
    · exact (hcl p i S).1
    · exact le_rfl
  · rw [hdd_eq]; split_ifs
    · exact (hcl p i S).2.1 hz
    · rfl
  · rw [hdd_eq]; split_ifs
    · exact (hcl p i S).2.2.1 hpos
    · have hlog : 0 ≤ Real.log (D / xf i S p) :=
        Real.log_nonneg ((one_le_div hpos).2 (hxD p i S))
      have := hP1 p i S
      positivity
  · rw [hdd_eq, ite_eq_left hp]
    exact dpen_le_ddMaj hC1 hδD hMP (hx0 p i S) hxδ (hP1 p i S) hd0 hdz hdb

namespace PolygonalTrace

theorem minSection_coord (P : PolygonalTrace (Space d)) (j : Fin d) (f : Space d → ℝ) (t : ℝ) :
    P.minSection j f t j = t := by
  classical
  unfold minSection
  split_ifs with h
  · exact edgePoint_coord P j _ t (Fin.find_spec h).1.1
  · simp

/-- Pointwise form of `minSection_spec`. -/
theorem minSection_spec_pt (P : PolygonalTrace (Space d)) (j : Fin d) (f : Space d → ℝ) {t : ℝ}
    (ht : ∃ y ∈ P.trace, y j = t) (hflat : t ∉ P.flatLevels j) :
    P.minSection j f t ∈ P.trace ∧ ∀ y ∈ P.trace, y j = t → f (P.minSection j f t) ≤ f y := by
  have hcov : Icc t t ⊆ (fun x : Space d => x j) '' P.trace := by
    intro t' ht'
    obtain ⟨y, hy, hyt⟩ := ht
    rw [Icc_self, mem_singleton_iff] at ht'
    exact ⟨y, hy, hyt.trans ht'.symm⟩
  exact (P.minSection_spec j f hcov).2 t ⟨le_rfl, le_rfl⟩ hflat

theorem measurable_minSection_fixed (P : PolygonalTrace (Space d)) (j : Fin d) {f : Space d → ℝ}
    (hf : Measurable f) : Measurable (P.minSection j f) := by
  have h := P.measurable_minSection (Ω := Unit) j (F := fun _ => f) (hf.comp measurable_snd)
  exact h.comp (measurable_const.prodMk measurable_id : Measurable (fun t : ℝ => ((), t)))

end PolygonalTrace

open Classical in
/-- **Crossing-barrier data from a level tail along any section of the core** (the format of
`conv_active_increment_cross`): `Zc` is the barrier on the minimizing section of the core (its sup at the
finitely many flat levels); a level tail for any section `s` of the core (for instance SV-09.5's first-hit
section, `crossing_barrier_level_tail`) transfers to `Zc`. -/
theorem penalty_data_section (Kc : PolygonalTrace (Space d)) (j : Fin d) {f : Space d → ℝ}
    (hf : Continuous f) (hf0 : ∀ x, 0 ≤ f x) {J : Set ℝ} (hJfin : volume J < ⊤)
    (hJcov : J ⊆ (fun x : Space d => x j) '' Kc.trace)
    {s : ℝ → Space d} (hs : ∀ t ∈ J, s t ∈ Kc.trace ∧ s t j = t) {A cp : ℝ}
    (htail : ∀ u ≥ 0, volume.real {t | t ∈ J ∧ u < f (s t)} ≤
      volume.real J * min 1 (A * Real.exp (-cp * u))) :
    let Zc : ℝ → ℝ := fun t =>
      if t ∈ Kc.flatLevels j then sSup (f '' Kc.trace) else f (Kc.minSection j f t)
    Measurable Zc ∧ (∀ t ∈ J, 0 ≤ Zc t) ∧
    (∀ u ≥ 0, volume.real {t | t ∈ J ∧ u < Zc t} ≤
      volume.real J * min 1 (A * Real.exp (-cp * u))) ∧
    (∀ t ∈ J, ∃ y ∈ Kc.trace, y j = t ∧ f y ≤ Zc t) := by
  intro Zc
  have hbdd : BddAbove (f '' Kc.trace) := (Kc.isCompact_trace.image hf).bddAbove
  have hflatm : MeasurableSet (Kc.flatLevels j) := (Kc.flatLevels_finite j).measurableSet
  have hflat0 : volume (Kc.flatLevels j) = 0 := (Kc.flatLevels_finite j).measure_zero _
  refine ⟨?_, fun t _ => ?_, fun u hu => ?_, fun t ht => ?_⟩
  · exact Measurable.ite hflatm measurable_const
      (hf.measurable.comp (Kc.measurable_minSection_fixed j hf.measurable))
  · show 0 ≤ (if t ∈ Kc.flatLevels j then sSup (f '' Kc.trace) else f (Kc.minSection j f t))
    split_ifs
    · exact Real.sSup_nonneg (by rintro _ ⟨y, -, rfl⟩; exact hf0 y)
    · exact hf0 _
  · have hsub : {t | t ∈ J ∧ u < Zc t} ⊆ {t | t ∈ J ∧ u < f (s t)} ∪ Kc.flatLevels j := by
      rintro t ⟨htJ, hut⟩
      by_cases hfl : t ∈ Kc.flatLevels j
      · exact Or.inr hfl
      · left
        refine ⟨htJ, ?_⟩
        have hZ : Zc t = f (Kc.minSection j f t) := by
          show (if t ∈ Kc.flatLevels j then sSup (f '' Kc.trace) else f (Kc.minSection j f t)) = _
          rw [ite_eq_right hfl]
        have hspec := Kc.minSection_spec_pt j f (hJcov htJ) hfl
        have := hspec.2 (s t) (hs t htJ).1 (hs t htJ).2
        linarith [hZ ▸ hut]
    have hfinA : volume {t | t ∈ J ∧ u < f (s t)} < ⊤ :=
      (measure_mono (fun t (ht : t ∈ {t | t ∈ J ∧ u < f (s t)}) => ht.1)).trans_lt hJfin
    have hfinU := measure_union_lt_top hfinA (hflat0.trans_lt ENNReal.zero_lt_top)
    calc volume.real {t | t ∈ J ∧ u < Zc t}
        ≤ volume.real ({t | t ∈ J ∧ u < f (s t)} ∪ Kc.flatLevels j) := measureReal_mono hsub hfinU.ne
      _ ≤ volume.real {t | t ∈ J ∧ u < f (s t)} + volume.real (Kc.flatLevels j) :=
          measureReal_union_le _ _
      _ = volume.real {t | t ∈ J ∧ u < f (s t)} := by
          have h0 : volume.real (Kc.flatLevels j) = 0 := by simp [Measure.real, hflat0]
          rw [h0, add_zero]
      _ ≤ _ := htail u hu
  · by_cases hfl : t ∈ Kc.flatLevels j
    · obtain ⟨y, hy, hyt⟩ := hJcov ht
      refine ⟨y, hy, hyt, ?_⟩
      show f y ≤ (if t ∈ Kc.flatLevels j then sSup (f '' Kc.trace) else f (Kc.minSection j f t))
      rw [ite_eq_left hfl]
      exact le_csSup hbdd ⟨y, hy, rfl⟩
    · refine ⟨Kc.minSection j f t, (Kc.minSection_spec_pt j f (hJcov ht) hfl).1,
        Kc.minSection_coord j f t, ?_⟩
      show _ ≤ (if t ∈ Kc.flatLevels j then sSup (f '' Kc.trace) else f (Kc.minSection j f t))
      rw [ite_eq_right hfl]

/-- **The penalty bound of `conv_active_increment_cross` (general amplitude and rate) is dominated by the
majorant**, once `cp⁻¹ ≤ Cent`, `1 + log A ≤ P` and `δ ≤ D`. -/
theorem dpen_le_ddMaj_amp {Cent D x P δ A cp dpen : ℝ} (hcp : 0 < cp) (hC : cp⁻¹ ≤ Cent)
    (hδD : δ ≤ D) (hA : 1 ≤ A) (hAP : 1 + Real.log A ≤ P) (hx0 : 0 ≤ x) (hxδ : x ≤ δ)
    (hz : x = 0 → dpen = 0)
    (hb : 0 < x → dpen ≤ cp⁻¹ * x * ((1 + Real.log A) + Real.log (δ / x))) :
    dpen ≤ ddMaj Cent D x P := by
  unfold ddMaj
  by_cases hx : 0 < x
  · rw [ite_eq_left hx]
    have hlogδ : Real.log (δ / x) ≤ Real.log (D / x) :=
      Real.log_le_log (div_pos (hx.trans_le hxδ) hx) (div_le_div_of_nonneg_right hδD hx.le)
    have hlogδ0 : 0 ≤ Real.log (δ / x) := Real.log_nonneg ((one_le_div hx).2 hxδ)
    have hlogA : 0 ≤ Real.log A := Real.log_nonneg hA
    have hY0 : 0 ≤ (1 + Real.log A) + Real.log (δ / x) := by linarith
    have hYY : (1 + Real.log A) + Real.log (δ / x) ≤ P + Real.log (D / x) := by linarith
    have hcp0 : 0 ≤ cp⁻¹ := inv_nonneg.2 hcp.le
    calc dpen ≤ cp⁻¹ * x * ((1 + Real.log A) + Real.log (δ / x)) := hb hx
      _ ≤ Cent * x * ((1 + Real.log A) + Real.log (δ / x)) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC hx.le) hY0
      _ ≤ Cent * x * (P + Real.log (D / x)) :=
          mul_le_mul_of_nonneg_left hYY (mul_nonneg (hcp0.trans hC) hx.le)
  · rw [ite_eq_right hx]
    exact le_of_eq (hz (le_antisymm (not_lt.1 hx) hx0))

end PositiveQMetric

#print axioms PositiveQMetric.selected_penalty_clauses
#print axioms PositiveQMetric.penalty_data_section
#print axioms PositiveQMetric.dpen_le_ddMaj_amp
