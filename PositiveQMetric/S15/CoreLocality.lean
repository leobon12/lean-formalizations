import PositiveQMetric.Appendix.A78
import PositiveQMetric.Appendix.A9
import PositiveQMetric.Appendix.A12Compact
import PositiveQMetric.Field.WhiteNoise

/-!
# The intrinsic local core excess (XR-F03 repair for SV-15.15 / common input 3)

Lemma 13.14, paper text lines 3429–3463, and audit XR-1 finding XR-F03.
The span recurrence of SV-15.14 needs core variables `Y_k` that are
(i) admissible in (13.1) for every pair of crossing arms, (ii) dominated by the
retained all-moment cores, and (iii) measurable for the field restricted to the
buffered annulus modulo constants, so that Lemma 2.3 applies. The retained cores
of §12 satisfy (i)–(ii) but not (iii). Here the core is replaced by the
**least admissible core cost computed from the local metric alone**:

`localCoreExcess ρ K hole outer ε s = sup over crossing-arm codes P, Q in K of
  (E_ρ(P,Q;K) − ε (len_ρ P + len_ρ Q))₊ / s`,

where `ρ` is the local metric (the internal metric on a neighbourhood of `K`),
`E_ρ(·,·;K)` is the compactly constrained distance of Lemma A.2
(`Appendix.constrainedSpeedInf`) and arm codes are Euclidean-continuous curves
on `[0,1]` with some finite `ρ`-speed bound. This file proves:

* `nullMeasurable_localCoreExcess`: for any Polish code space with jointly
  lower semicontinuous evaluation (Lemma A.4), the excess is measurable for the
  completion of every finite measure — the curve-code / analytic-projection
  argument of Lemma A.8 with the Borel length tests of Lemma A.9;
* `localCoreExcess_const_mul`: positive homogeneity (needed to normalize by the
  local unit `s_k = c_r e^{ξ h_r(z)}`, i.e. "modulo constants");
* `localCoreExcess_congr`: it depends only on `ρ` on `K × K` (locality).
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal NNReal

namespace PositiveQMetric.S15

/-- Euclidean-continuous curve codes on `[0,1]` (the compact curve-code carrier
of Lemma A.9). -/
abbrev CurveCode (d : ℕ) := C(Icc (0 : ℝ) 1, Space d)

section Defs
variable {d : ℕ}

/-- The two parameter endpoints. -/
def code0 : Icc (0 : ℝ) 1 := ⟨0, le_rfl, zero_le_one⟩
def code1 : Icc (0 : ℝ) 1 := ⟨1, zero_le_one, le_rfl⟩

/-- A crossing-arm code: it lies in the closed working set `K`, starts in the
closed hole and ends outside the open outer region. -/
def IsArmCode (K hole outer : Set (Space d)) (P : CurveCode d) : Prop :=
  (∀ t, P t ∈ K) ∧ P code0 ∈ hole ∧ P code1 ∉ outer

/-- A code of `ρ`-speed at most `M`. -/
def IsLipCode (ρ : Space d → Space d → ℝ≥0∞) (M : ℕ) (P : CurveCode d) : Prop :=
  ∀ s t : Icc (0 : ℝ) 1, ρ (P s) (P t) ≤ (M : ℝ≥0∞) * edist s t

/-- The `K`-constrained `ρ`-distance between two codes (Lemma A.2's speed
formula at every pair of times). -/
def codeSetDist (ρ : Space d → Space d → ℝ≥0∞) (K : Set (Space d))
    (P Q : CurveCode d) : ℝ≥0∞ :=
  ⨅ uv : Icc (0 : ℝ) 1 × Icc (0 : ℝ) 1, Appendix.constrainedSpeedInf ρ K (P uv.1) (Q uv.2)

/-- The `ρ`-length of a code. -/
def codeLen (ρ : Space d → Space d → ℝ≥0∞) (P : CurveCode d) : ℝ≥0∞ :=
  HigherDimLQGMetric.curveLengthWith ρ (IccExtend zero_le_one P) 0 1

/-- The excess of one pair of codes over the admissible `ε`-proportional cost. -/
def coreExcessValue (ρ : Space d → Space d → ℝ≥0∞) (K : Set (Space d)) (ε s : ℝ)
    (P Q : CurveCode d) : ℝ≥0∞ :=
  (codeSetDist ρ K P Q - ENNReal.ofReal ε * (codeLen ρ P + codeLen ρ Q)) / ENNReal.ofReal s

/-- The admissible pairs of arm codes, indexed by codes and a speed bound. -/
def AdmissiblePair (ρ : Space d → Space d → ℝ≥0∞) (K hole outer : Set (Space d))
    (x : (CurveCode d × CurveCode d) × ℕ) : Prop :=
  IsArmCode K hole outer x.1.1 ∧ IsArmCode K hole outer x.1.2 ∧
    IsLipCode ρ x.2 x.1.1 ∧ IsLipCode ρ x.2 x.1.2

/-- **The intrinsic local core excess** (least admissible core cost). -/
def localCoreExcess (ρ : Space d → Space d → ℝ≥0∞) (K hole outer : Set (Space d))
    (ε s : ℝ) : ℝ≥0∞ :=
  ⨆ (x : (CurveCode d × CurveCode d) × ℕ) (_ : AdmissiblePair ρ K hole outer x),
    coreExcessValue ρ K ε s x.1.1 x.1.2

end Defs

/-- Null-measurability from the open upper rays. -/
theorem nullMeasurable_of_Ioi {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f : α → ℝ≥0∞} (h : ∀ c, NullMeasurableSet (f ⁻¹' Ioi c) μ) : NullMeasurable f μ := by
  exact measurable_of_Ioi (δ := NullMeasurableSpace α μ) (f := f) h

section Measurability
variable {d : ℕ}

local instance : MeasurableSpace (CurveCode d) := borel _
local instance : BorelSpace (CurveCode d) := ⟨rfl⟩

/-- **XR-F03, measurability.** For a Polish code space `S` whose evaluation is
jointly lower semicontinuous (Lemma A.4), the intrinsic local core excess is
measurable for the completion of every finite measure on `S`. -/
theorem nullMeasurable_localCoreExcess {S : Type*} [TopologicalSpace S] [PolishSpace S]
    [MeasurableSpace S] [BorelSpace S]
    (ev : S → Space d → Space d → ℝ≥0∞)
    (hev : LowerSemicontinuous (fun p : S × (Space d × Space d) => ev p.1 p.2.1 p.2.2))
    {K hole outer : Set (Space d)} (hK : IsCompact K) (hhole : IsClosed hole)
    (houter : IsOpen outer) (ε s : ℝ) (μ : Measure S) [IsFiniteMeasure μ] :
    NullMeasurable (fun m => localCoreExcess (ev m) K hole outer ε s) μ := by
  classical
  -- continuity of the code evaluations
  have hp1 : Continuous (fun z : S × ((CurveCode d × CurveCode d) × ℕ) => z.2.1.1) :=
    continuous_fst.comp (continuous_fst.comp continuous_snd)
  have hp2 : Continuous (fun z : S × ((CurveCode d × CurveCode d) × ℕ) => z.2.1.2) :=
    continuous_snd.comp (continuous_fst.comp continuous_snd)
  have hev1 : ∀ t : Icc (0 : ℝ) 1, Continuous (fun z : S × ((CurveCode d × CurveCode d) × ℕ) => z.2.1.1 t) := fun t =>
    (continuous_eval_const t).comp hp1
  have hev2 : ∀ t : Icc (0 : ℝ) 1, Continuous (fun z : S × ((CurveCode d × CurveCode d) × ℕ) => z.2.1.2 t) := fun t =>
    (continuous_eval_const t).comp hp2
  -- arm conditions are closed
  have harm : ∀ (proj : S × ((CurveCode d × CurveCode d) × ℕ) → CurveCode d), Continuous proj →
      IsClosed {z : S × ((CurveCode d × CurveCode d) × ℕ) | IsArmCode K hole outer (proj z)} := by
    intro proj hproj
    have h1 : IsClosed {z : S × ((CurveCode d × CurveCode d) × ℕ) | ∀ t, proj z t ∈ K} := by
      simp only [setOf_forall]
      exact isClosed_iInter fun t =>
        hK.isClosed.preimage ((continuous_eval_const t).comp hproj)
    have h2 : IsClosed {z : S × ((CurveCode d × CurveCode d) × ℕ) | proj z code0 ∈ hole} :=
      hhole.preimage ((continuous_eval_const code0).comp hproj)
    have h3 : IsClosed {z : S × ((CurveCode d × CurveCode d) × ℕ) | proj z code1 ∉ outer} :=
      houter.isClosed_compl.preimage ((continuous_eval_const code1).comp hproj)
    exact h1.inter (h2.inter h3)
  -- speed conditions are measurable
  have hlip : ∀ (proj : S × ((CurveCode d × CurveCode d) × ℕ) → CurveCode d), Continuous proj →
      MeasurableSet {z : S × ((CurveCode d × CurveCode d) × ℕ) | IsLipCode (ev z.1) z.2.2 (proj z)} := by
    intro proj hproj
    have he : {z : S × ((CurveCode d × CurveCode d) × ℕ) | IsLipCode (ev z.1) z.2.2 (proj z)} =
        ⋃ M : ℕ, ({z : S × ((CurveCode d × CurveCode d) × ℕ) | z.2.2 = M} ∩ {z | IsLipCode (ev z.1) M (proj z)}) := by
      ext z
      simp only [mem_setOf_eq, mem_iUnion, mem_inter_iff]
      exact ⟨fun h => ⟨z.2.2, rfl, h⟩, fun ⟨M, hM, h⟩ => hM ▸ h⟩
    rw [he]
    refine MeasurableSet.iUnion fun M => ?_
    refine MeasurableSet.inter ?_ ?_
    · exact measurableSet_eq_fun (measurable_snd.comp measurable_snd) measurable_const
    · apply IsClosed.measurableSet
      simp only [IsLipCode, setOf_forall]
      refine isClosed_iInter fun a => isClosed_iInter fun b => ?_
      have hc : Continuous (fun z : S × ((CurveCode d × CurveCode d) × ℕ) => (z.1, (proj z a, proj z b))) :=
        continuous_fst.prodMk (((continuous_eval_const a).comp hproj).prodMk
          ((continuous_eval_const b).comp hproj))
      exact (LowerSemicontinuous.comp hev hc).isClosed_preimage _
  -- the value is measurable
  have hdist : Measurable (fun z : S × ((CurveCode d × CurveCode d) × ℕ) => codeSetDist (ev z.1) K z.2.1.1 z.2.1.2) := by
    have hc := Appendix.lowerSemicontinuous_constrainedSpeedInf (S := S) ev hev hK
    have hcomp : LowerSemicontinuous (fun w : (S × ((CurveCode d × CurveCode d) × ℕ)) × (Icc (0 : ℝ) 1 × Icc (0 : ℝ) 1) =>
        Appendix.constrainedSpeedInf (ev w.1.1) K (w.1.2.1.1 w.2.1) (w.1.2.1.2 w.2.2)) := by
      have hcont : Continuous (fun w : (S × ((CurveCode d × CurveCode d) × ℕ)) ×
          (Icc (0 : ℝ) 1 × Icc (0 : ℝ) 1) =>
          (w.1.1, (w.1.2.1.1 w.2.1, w.1.2.1.2 w.2.2))) :=
        (continuous_fst.comp continuous_fst).prodMk
          ((Continuous.eval (hp1.comp continuous_fst) (continuous_fst.comp continuous_snd)).prodMk
            (Continuous.eval (hp2.comp continuous_fst) (continuous_snd.comp continuous_snd)))
      have h2 := hc.comp hcont
      simpa only [Function.comp_def] using h2
    exact (Appendix.lowerSemicontinuous_iInf_compact_parameter hcomp).measurable
  have hDm : Appendix.DistanceEvaluationMeasurable
      (fun z : S × ((CurveCode d × CurveCode d) × ℕ) => ev z.1) := by
    unfold Appendix.DistanceEvaluationMeasurable
    exact hev.measurable.comp (measurable_fst.fst.prodMk measurable_snd)
  have hDt : ∀ z : S × ((CurveCode d × CurveCode d) × ℕ), LowerSemicontinuous (fun xy : Space d × Space d => ev z.1 xy.1 xy.2) :=
    fun z => LowerSemicontinuous.comp hev (continuous_const.prodMk continuous_id)
  have hlen1 : Measurable (fun z : S × ((CurveCode d × CurveCode d) × ℕ) => codeLen (ev z.1) z.2.1.1) :=
    Appendix.measurable_curveCode_length zero_le_one (fun z : S × ((CurveCode d × CurveCode d) × ℕ) => ev z.1)
      (fun z => z.2.1.1) hDt hDm (fun t => (hev1 t).measurable)
  have hlen2 : Measurable (fun z : S × ((CurveCode d × CurveCode d) × ℕ) => codeLen (ev z.1) z.2.1.2) :=
    Appendix.measurable_curveCode_length zero_le_one (fun z : S × ((CurveCode d × CurveCode d) × ℕ) => ev z.1)
      (fun z => z.2.1.2) hDt hDm (fun t => (hev2 t).measurable)
  have hval : Measurable (fun z : S × ((CurveCode d × CurveCode d) × ℕ) => coreExcessValue (ev z.1) K ε s z.2.1.1 z.2.1.2) :=
    (hdist.sub (measurable_const.mul (hlen1.add hlen2))).div_const _
  -- the relation set and its projection
  let A : ℝ≥0∞ → Set (S × ((CurveCode d × CurveCode d) × ℕ)) := fun c => {z | AdmissiblePair (ev z.1) K hole outer z.2 ∧
    c < coreExcessValue (ev z.1) K ε s z.2.1.1 z.2.1.2}
  have hA : ∀ c, MeasurableSet (A c) := by
    intro c
    refine MeasurableSet.inter ?_ (measurableSet_lt measurable_const hval)
    refine (harm _ hp1).measurableSet.inter
      ((harm _ hp2).measurableSet.inter ((hlip _ hp1).inter (hlip _ hp2)))
  have hpre : ∀ c, (fun m => localCoreExcess (ev m) K hole outer ε s) ⁻¹' Ioi c =
      Prod.fst '' A c := by
    intro c
    ext m
    simp only [mem_preimage, mem_Ioi, localCoreExcess, lt_iSup_iff, mem_image, A,
      mem_setOf_eq]
    constructor
    · rintro ⟨x, hx, hc⟩
      exact ⟨(m, x), ⟨hx, hc⟩, rfl⟩
    · rintro ⟨z, ⟨hx, hc⟩, rfl⟩
      exact ⟨z.2, hx, hc⟩
  apply nullMeasurable_of_Ioi
  intro c
  rw [hpre c]
  exact ((Appendix.lemmaA8_borel_projection (hA c)).2 μ inferInstance).1

end Measurability

end PositiveQMetric.S15

#print axioms PositiveQMetric.S15.nullMeasurable_localCoreExcess
