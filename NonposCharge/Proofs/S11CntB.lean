import NonposCharge.Proofs.S11CntA

/-!
# Proposition 11.17 (`prop:count`), part A2: projections of Borel sets, conditions on paths

`RP d` is the space of pairs of locally regular metrics with the topology of `annPair`; `um_proj`: projections of Borel sets of `RP d × Y` are universally measurable conditions on `annPair D E`.
`meas_ex`, `isClosed_vol`, `meas_act`: conditions "there are times `s₁, s₂` with …" on a path are Borel conditions.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology TopologicalSpace
open PositiveQMetric HigherDimLQGMetric LQGMetric.MetricGeometry
open HigherDimLFPP.DGZ (cbox obox latPt)
open HigherDimLFPP.Perc (Zd)
open scoped NNReal ENNReal

namespace NonposCharge.Proofs.Cnt
open NonposCharge.Proofs.Sys NonposCharge.Proofs.Den

variable {d : ℕ}

/-! ### The space of pairs -/

/-- Pairs of locally regular metrics. -/
def RP (d : ℕ) := {s : ExtMetric (Space d) × ExtMetric (Space d) // IsLocallyRegular s.1 ∧ IsLocallyRegular s.2}

/-- The internal metrics of a pair in `𝐀`. -/
def pA (s : RP d) : FamA d := annPair s.1.1 s.1.2

instance : TopologicalSpace (RP d) := TopologicalSpace.induced pA inferInstance
instance : MeasurableSpace (RP d) := MeasurableSpace.comap pA inferInstance
instance : PolishSpace (FamA d) := inferInstance
instance : BorelSpace (FamA d) := inferInstance
instance : BorelSpace (RP d) := ⟨by
  change MeasurableSpace.comap pA _ = _
  rw [BorelSpace.measurable_eq (α := FamA d), borel_comap]⟩
instance : SecondCountableTopology (RP d) := (IsInducing.mk rfl : IsInducing (pA : RP d → FamA d)).secondCountableTopology

theorem continuous_pA : Continuous (pA : RP d → FamA d) := continuous_induced_dom

theorem continuous_famA_fst : Continuous fun s : RP d => famA s.1.1 :=
  continuous_pi fun F => continuous_fst.comp ((continuous_apply F).comp continuous_pA)

theorem continuous_famA_snd : Continuous fun s : RP d => famA s.1.2 :=
  continuous_pi fun F => continuous_snd.comp ((continuous_apply F).comp continuous_pA)

/-- **Projections of Borel sets** are universally measurable conditions on the internal metrics in `𝐀`. -/
theorem um_proj {Y : Type*} [TopologicalSpace Y] [PolishSpace Y] [MeasurableSpace Y] [BorelSpace Y] {B : Set (RP d × Y)} (hB : MeasurableSet B) :
    ∃ S : Set (FamA d), IsUniversallyMeasurable S ∧ ∀ s : RP d, pA s ∈ S ↔ ∃ y, (s, y) ∈ B := by
  have h1 : (inferInstance : MeasurableSpace (RP d × Y)) = MeasurableSpace.comap (Prod.map pA id) (inferInstance : MeasurableSpace (FamA d × Y)) := by
    rw [Prod.instMeasurableSpace, Prod.instMeasurableSpace, MeasurableSpace.comap_prodMap, MeasurableSpace.comap_id]; rfl
  obtain ⟨B', hB', rfl⟩ : ∃ B', MeasurableSet B' ∧ Prod.map pA id ⁻¹' B' = B := h1.le B hB
  refine ⟨Prod.fst '' B', fun μ _ => ((Appendix.lemmaA8_borel_projection hB').2 μ inferInstance).1, fun s => ⟨?_, ?_⟩⟩
  · rintro ⟨⟨a, y⟩, h, he⟩
    obtain rfl : a = pA s := he
    exact ⟨y, h⟩
  · rintro ⟨y, h⟩
    exact ⟨_, h, rfl⟩

/-! ### Times on a path -/

variable {T : Type*} [TopologicalSpace T]

theorem isClosed_ex_box {Y : Type*} [TopologicalSpace Y] {C : Set (T × Y)} (hC : IsClosed C) {K : Set Y} (hK : IsCompact K) :
    IsClosed {t | ∃ y ∈ K, (t, y) ∈ C} := by
  have : CompactSpace K := isCompact_iff_compactSpace.1 hK
  have h1 : IsClosed {q : T × K | (q.1, (q.2 : Y)) ∈ C} := hC.preimage (by fun_prop)
  convert isClosedMap_fst_of_compactSpace _ h1 using 1
  ext t
  constructor
  · rintro ⟨y, hy, h⟩; exact ⟨(t, ⟨y, hy⟩), h, rfl⟩
  · rintro ⟨⟨t', y⟩, h, rfl⟩; exact ⟨y, y.2, h⟩

theorem meas_ex [MeasurableSpace T] [BorelSpace T] {Y : Type*} [TopologicalSpace Y] [SigmaCompactSpace Y] {C : ℕ → Set (T × Y)}
    (hC : ∀ n, IsClosed (C n)) : MeasurableSet {t | ∃ n, ∃ y ∈ compactCovering Y n, (t, y) ∈ C n} := by
  have h : {t | ∃ n, ∃ y ∈ compactCovering Y n, (t, y) ∈ C n} = ⋃ n, {t | ∃ y ∈ compactCovering Y n, (t, y) ∈ C n} := by
    ext t; simp
  rw [h]
  exact MeasurableSet.iUnion fun n => (isClosed_ex_box (hC n) (isCompact_compactCovering Y n)).measurableSet

/-- The measure of the sections of a closed set with bounded sections is usc. -/
theorem isClosed_vol {G : Set (T × ℝ)} (hG : IsClosed G) {n : ℝ} (hn : ∀ t s, (t, s) ∈ G → s ∈ Icc (-n) n) (a : ℝ≥0∞) :
    IsClosed {t | a ≤ volume {s | (t, s) ∈ G}} := by
  rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
  intro t ht
  obtain ⟨U, hU, hUo, hUa⟩ := Set.exists_isOpen_lt_of_lt _ _ (not_le.1 ht)
  have h1 : IsClosed {t | ∃ s ∈ Icc (-n) n, (t, s) ∈ G ∩ univ ×ˢ Uᶜ} :=
    isClosed_ex_box (hG.inter (isClosed_univ.prod hUo.isClosed_compl)) isCompact_Icc
  refine mem_of_superset (h1.isOpen_compl.mem_nhds fun ⟨s, _, hs, _, h3⟩ => h3 (hU hs)) fun t' ht' => ?_
  refine not_le.2 ((measure_mono fun s hs => ?_).trans_lt hUa)
  by_contra hs'
  exact ht' ⟨s, hn _ _ hs, hs, mem_univ _, hs'⟩

/-- "There are `s₁ ≤ s₂` in `[0,l]` with `δ(P(s₁),P(s₂)) ≤ c(s₂ - s₁)`, and `P` spends at least the time `b` in `R` between them" is a Borel condition. -/
theorem meas_act [MeasurableSpace T] [BorelSpace T] {P : T → C(ℝ, Space d)} (hP : Continuous P) {l : T → ℝ} (hl : Continuous l)
    {δ : T × (Space d × Space d) → ℝ≥0∞} (hδ : LowerSemicontinuous δ) {R : Set (Space d)} (hR : IsClosed R) (c : ℝ) (b : ℝ≥0∞) :
    MeasurableSet {t | ∃ s₁ s₂ : ℝ, 0 ≤ s₁ ∧ s₁ ≤ s₂ ∧ s₂ ≤ l t ∧ δ (t, P t s₁, P t s₂) ≤ ENNReal.ofReal (c * (s₂ - s₁)) ∧
      b ≤ volume {s | s ∈ Icc s₁ s₂ ∧ P t s ∈ R}} := by
  have hev : Continuous fun q : T × (ℝ × ℝ) => (P q.1 q.2.1, P q.1 q.2.2) := by
    have h : Continuous fun q : C(ℝ, Space d) × ℝ => q.1 q.2 := ContinuousEval.continuous_eval
    exact (h.comp ((hP.comp continuous_fst).prodMk (continuous_fst.comp continuous_snd))).prodMk
      (h.comp ((hP.comp continuous_fst).prodMk (continuous_snd.comp continuous_snd)))
  let C : ℕ → Set (T × (ℝ × ℝ)) := fun n => {q | 0 ≤ q.2.1 ∧ q.2.1 ≤ q.2.2 ∧ q.2.2 ≤ l q.1 ∧ δ (q.1, P q.1 q.2.1, P q.1 q.2.2) ≤ ENNReal.ofReal (c * (q.2.2 - q.2.1)) ∧
    b ≤ volume {s | (q, s) ∈ {r : (T × (ℝ × ℝ)) × ℝ | r.1.2.2 ≤ n ∧ 0 ≤ r.1.2.1 ∧ r.1.2.1 ≤ r.2 ∧ r.2 ≤ r.1.2.2 ∧ P r.1.1 r.2 ∈ R}}}
  have hC : ∀ n, IsClosed (C n) := fun n => by
    refine IsClosed.and (isClosed_le (by fun_prop) (by fun_prop)) (IsClosed.and (isClosed_le (by fun_prop) (by fun_prop))
      (IsClosed.and (isClosed_le (by fun_prop) (by fun_prop)) (IsClosed.and ?_ ?_)))
    · refine isClosed_lsc_le (hδ.comp (g := fun q : T × (ℝ × ℝ) => (q.1, P q.1 q.2.1, P q.1 q.2.2)) (continuous_fst.prodMk hev)) (ENNReal.continuous_ofReal.comp (by fun_prop))
    · refine isClosed_vol (n := n) ?_ (fun t s hs => ⟨?_, hs.2.2.2.1.trans hs.1⟩) b
      · refine IsClosed.and (isClosed_le (by fun_prop) (by fun_prop)) (IsClosed.and (isClosed_le (by fun_prop) (by fun_prop))
          (IsClosed.and (isClosed_le (by fun_prop) (by fun_prop)) (IsClosed.and (isClosed_le (by fun_prop) (by fun_prop)) (hR.preimage ?_))))
        have h : Continuous fun q : C(ℝ, Space d) × ℝ => q.1 q.2 := ContinuousEval.continuous_eval
        exact h.comp ((hP.comp (continuous_fst.comp continuous_fst)).prodMk continuous_snd)
      · have h1 : (0 : ℝ) ≤ s := hs.2.1.trans hs.2.2.1
        have h2 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
        linarith
  convert meas_ex hC using 1
  ext t
  constructor
  · rintro ⟨s₁, s₂, h1, h2, h3, h4, h5⟩
    obtain ⟨m, hm⟩ := mem_iUnion.1 ((iUnion_compactCovering (ℝ × ℝ)).ge (mem_univ (s₁, s₂)))
    obtain ⟨k, hk⟩ := exists_nat_ge s₂
    refine ⟨max m k, (s₁, s₂), compactCovering_subset _ (le_max_left _ _) hm, h1, h2, h3, h4, h5.trans (measure_mono fun s hs => ?_)⟩
    exact ⟨hk.trans (by exact_mod_cast le_max_right m k), h1, hs.1.1, hs.1.2, hs.2⟩
  · rintro ⟨n, ⟨s₁, s₂⟩, -, h1, h2, h3, h4, h5⟩
    exact ⟨s₁, s₂, h1, h2, h3, h4, h5.trans (measure_mono fun s hs => ⟨⟨hs.2.2.1, hs.2.2.2.1⟩, hs.2.2.2.2⟩)⟩

/-- "There are `s₁ ∈ [0,t⁻]` and `s₂ ∈ [t⁺,l]` with `δ(P(s₁),P(s₂)) ≤ ε`" is a Borel condition. -/
theorem meas_byp [MeasurableSpace T] [BorelSpace T] {P : T → C(ℝ, Space d)} (hP : Continuous P) {l tm tp : T → ℝ} (hl : Continuous l) (htm : Continuous tm)
    (htp : Continuous tp) {δ : T × (Space d × Space d) → ℝ≥0∞} (hδ : LowerSemicontinuous δ) (ε : ℝ≥0∞) :
    MeasurableSet {t | ∃ s₁ s₂ : ℝ, 0 ≤ s₁ ∧ s₁ ≤ tm t ∧ tp t ≤ s₂ ∧ s₂ ≤ l t ∧ δ (t, P t s₁, P t s₂) ≤ ε} := by
  have hev : Continuous fun q : T × (ℝ × ℝ) => (P q.1 q.2.1, P q.1 q.2.2) := by
    have h : Continuous fun q : C(ℝ, Space d) × ℝ => q.1 q.2 := ContinuousEval.continuous_eval
    exact (h.comp ((hP.comp continuous_fst).prodMk (continuous_fst.comp continuous_snd))).prodMk
      (h.comp ((hP.comp continuous_fst).prodMk (continuous_snd.comp continuous_snd)))
  let C : Set (T × (ℝ × ℝ)) := {q | 0 ≤ q.2.1 ∧ q.2.1 ≤ tm q.1 ∧ tp q.1 ≤ q.2.2 ∧ q.2.2 ≤ l q.1 ∧ δ (q.1, P q.1 q.2.1, P q.1 q.2.2) ≤ ε}
  have hC : IsClosed C := by
    refine IsClosed.and (isClosed_le (by fun_prop) (by fun_prop)) (IsClosed.and (isClosed_le (by fun_prop) (by fun_prop))
      (IsClosed.and (isClosed_le (by fun_prop) (by fun_prop)) (IsClosed.and (isClosed_le (by fun_prop) (by fun_prop)) ?_)))
    exact isClosed_lsc_le (hδ.comp (g := fun q : T × (ℝ × ℝ) => (q.1, P q.1 q.2.1, P q.1 q.2.2)) (continuous_fst.prodMk hev)) continuous_const
  convert meas_ex (C := fun _ => C) (fun _ => hC) using 1
  ext t
  constructor
  · rintro ⟨s₁, s₂, h⟩
    obtain ⟨m, hm⟩ := mem_iUnion.1 ((iUnion_compactCovering (ℝ × ℝ)).ge (mem_univ (s₁, s₂)))
    exact ⟨m, (s₁, s₂), hm, h⟩
  · rintro ⟨n, ⟨s₁, s₂⟩, -, h⟩
    exact ⟨s₁, s₂, h⟩

/-- Partition sums of an lsc function along a path are lsc, and so is their supremum. -/
theorem lsc_len {P : T → C(ℝ, Space d)} (hP : Continuous P) {δ : T × (Space d × Space d) → ℝ≥0∞} (hδ : LowerSemicontinuous δ) (a b : ℝ) :
    LowerSemicontinuous fun t => partitionSup (fun u v => δ (t, P t u, P t v)) a b := by
  refine lowerSemicontinuous_iSup fun p => ?_
  refine lowerSemicontinuous_sum fun i _ => hδ.comp (g := fun t => (t, P t (p.t i), P t (p.t (i + 1)))) ?_
  have h : ∀ s : ℝ, Continuous fun t => P t s := fun s => (continuous_eval_const s).comp hP
  exact continuous_id.prodMk ((h _).prodMk (h _))

end NonposCharge.Proofs.Cnt
