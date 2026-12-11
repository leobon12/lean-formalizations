import PositiveQMetric.S19.B_14
import PositiveQMetric.S12.WeightedRecovery
import PositiveQMetric.Appendix.A12Distance
import PositiveQMetric.Appendix.A9
import PositiveQMetric.Field.WhiteNoise
import LQGMetric.Prob.PolishContinuousMap
import Mathlib.Tactic

/-!
# SV-19.15: completed-local measurability of the intrinsic excess

Lemma 13.36, paper p. 88, text lines 4650–4656: "Use actual local infima,
with an added unit of slack, to make these costs local functions of the
canonical metric. ... Its strict superlevel events are analytic projections of
Borel curve tests. Hence it is measurable in the completed local field sigma
field". Blueprint SV-19.15, first paragraph.

Arms on `[a,b]` are coded affinely by Euclidean continuous codes
`C(unitInterval, X)` (the arm predicate `codeArm` is the pull-back of a Borel set
of codes). Metric continuity of a Euclidean continuous code is a countable
rational-time test, by lower semicontinuity of the metric; lengths are Borel by
A.9; the compact-constrained curve-to-anchor distance is Borel by A.2. The
intrinsic excess of SV-19.14 is then a supremum of a jointly Borel function
over the Polish code space, hence measurable for the completion of every finite
law of the local metric coordinate (A.8, `iSup_codes_nullMeasurable`).
-/

set_option autoImplicit false
noncomputable section
open Set MeasureTheory Filter Topology
open scoped ENNReal

namespace PositiveQMetric.S19

variable {X : Type*} [TopologicalSpace X]

/-- The real-line extension of a code. -/
def ext (P : C(unitInterval, X)) : ℝ → X := IccExtend zero_le_one P

theorem ext_apply_mem (P : C(unitInterval, X)) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    ext P t = P ⟨t, ht⟩ := IccExtend_of_mem zero_le_one P ht

theorem continuous_ext (P : C(unitInterval, X)) : Continuous (ext P) :=
  P.continuous.Icc_extend'

theorem affCode_ext (P : C(unitInterval, X)) :
    affCode (ext P) (zero_le_one' ℝ) (continuous_ext P).continuousOn = P := by
  ext t
  simp only [affCode, ContinuousMap.coe_mk, zero_add, sub_zero, mul_one]
  exact ext_apply_mem P t.2

theorem codeArm_ext {AC : Set C(unitInterval, X)} {P : C(unitInterval, X)} (hP : P ∈ AC) :
    codeArm AC (ext P) 0 1 :=
  ⟨zero_lt_one, (continuous_ext P).continuousOn, by rwa [affCode_ext]⟩

/-- The affine map `[0,1] → [a,b]`. -/
def affMap (a b : ℝ) (t : ℝ) : ℝ := a + t * (b - a)

theorem affMap_monotoneOn {a b : ℝ} (hab : a ≤ b) : MonotoneOn (affMap a b) (Icc 0 1) :=
  fun s _ t _ hst => by simp only [affMap]; nlinarith

theorem affMap_image {a b : ℝ} (hab : a ≤ b) : affMap a b '' Icc 0 1 = Icc a b := by
  have hc : ContinuousOn (affMap a b) (Icc 0 1) := by unfold affMap; fun_prop
  have := hc.image_Icc_of_monotoneOn zero_le_one (affMap_monotoneOn hab)
  simpa [affMap] using this

theorem ext_affCode_eqOn (A : ℝ → X) {a b : ℝ} (hab : a ≤ b) (hc : ContinuousOn A (Icc a b)) :
    EqOn (ext (affCode A hab hc)) (A ∘ affMap a b) (Icc 0 1) := by
  intro t ht
  rw [ext_apply_mem _ ht]
  rfl

variable {Y : Type*}

theorem len_affCode (D : ExtMetric X) (A : ℝ → X) {a b : ℝ} (hab : a ≤ b)
    (hc : ContinuousOn A (Icc a b)) :
    D.len (ext (affCode A hab hc)) 0 1 = D.len A a b := by
  unfold ExtMetric.len
  rw [LQGMetric.MetricGeometry.curveLength_congr (P := D.pt ∘ ext (affCode A hab hc))
      (Q := (D.pt ∘ A) ∘ affMap a b) (fun t ht => by
        simp only [Function.comp_apply]; rw [ext_affCode_eqOn A hab hc ht]; rfl)]
  exact LQGMetric.MetricGeometry.curveLength_comp_of_monotoneOn _ (affMap_monotoneOn hab)
    (affMap_image hab)

theorem isCurve_affCode (D : ExtMetric X) {A : ℝ → X} {a b : ℝ} (hab : a ≤ b)
    (hc : ContinuousOn A (Icc a b)) (hD : D.IsCurve A a b) :
    D.IsCurve (ext (affCode A hab hc)) 0 1 := by
  refine ⟨zero_le_one, ?_⟩
  have h1 : ContinuousOn ((D.pt ∘ A) ∘ affMap a b) (Icc 0 1) :=
    hD.2.comp (by unfold affMap; fun_prop) (fun t ht => (affMap_image hab) ▸ mem_image_of_mem _ ht)
  refine h1.congr fun t ht => ?_
  simp only [Function.comp_apply]
  rw [ext_affCode_eqOn A hab hc ht]
  rfl

theorem curvePointInternal_affCode (E : ExtMetric X) (U : Set X) (A : ℝ → X) {a b : ℝ}
    (hab : a ≤ b) (hc : ContinuousOn A (Icc a b)) (u : X) :
    curvePointInternal E U (ext (affCode A hab hc)) 0 1 u = curvePointInternal E U A a b u := by
  unfold curvePointInternal
  apply le_antisymm
  · refine le_iInf₂ fun s hs => ?_
    rw [← affMap_image hab] at hs
    obtain ⟨t, ht, rfl⟩ := hs
    refine iInf₂_le_of_le t ht (le_of_eq ?_)
    rw [ext_affCode_eqOn A hab hc ht]
    rfl
  · refine le_iInf₂ fun t ht => ?_
    refine iInf₂_le_of_le (affMap a b t) ((affMap_image hab) ▸ mem_image_of_mem _ ht)
      (le_of_eq ?_)
    rw [ext_affCode_eqOn A hab hc ht]
    rfl

/-- The excess integrand on one code. -/
def codeExcessTerm (E : ExtMetric X) (K : Set X) (AC : Set C(unitInterval, X)) (u : X)
    (θ : ℝ) (sl : ℝ≥0∞) (P : C(unitInterval, X)) : ℝ≥0∞ :=
  ⨆ (_ : P ∈ AC) (_ : E.IsCurve (ext P) 0 1) (_ : E.len (ext P) 0 1 < ∞),
    (curvePointInternal E K (ext P) 0 1 u - ENNReal.ofReal θ * E.len (ext P) 0 1) / sl

/-- The intrinsic excess of SV-19.14 for code-defined arms is the supremum over
the Polish code space. -/
theorem anchoredExcess_eq_iSup_codes (E : ExtMetric X) (K : Set X)
    (AC : Set C(unitInterval, X)) (u : X) (θ : ℝ) (sl : ℝ≥0∞) :
    anchoredExcess E K (codeArm AC) u θ sl = ⨆ P, codeExcessTerm E K AC u θ sl P := by
  apply le_antisymm
  · refine iSup_le fun A => iSup_le fun a => iSup_le fun b => iSup_le fun hA =>
      iSup_le fun hc => iSup_le fun hlen => ?_
    obtain ⟨hab, hcont, hmem⟩ := hA
    refine le_iSup_of_le (affCode A hab.le hcont) ?_
    refine le_iSup_of_le hmem <| le_iSup_of_le (isCurve_affCode E hab.le hcont hc) <|
      le_iSup_of_le (by rwa [len_affCode]) (le_of_eq ?_)
    rw [len_affCode, curvePointInternal_affCode]
  · exact iSup_le fun P => iSup_le fun hP => iSup_le fun hc => iSup_le fun hlen =>
      le_iSup_of_le (ext P) <| le_iSup_of_le 0 <| le_iSup_of_le 1 <|
        le_iSup_of_le (codeArm_ext hP) <| le_iSup_of_le hc <| le_iSup_of_le hlen le_rfl

/-- Rational density: a lower semicontinuous two-time cost bounded at all rational
pairs of a strip of `[0,1]²` is bounded on the whole strip. -/
theorem le_of_rational_le {g : ℝ × ℝ → ℝ≥0∞} (hg : LowerSemicontinuous g) {c : ℝ≥0∞}
    {δ : ℝ} (h : ∀ s t : ℚ, (s : ℝ) ∈ Icc (0 : ℝ) 1 → (t : ℝ) ∈ Icc (0 : ℝ) 1 →
      |(s : ℝ) - t| < δ → g (s, t) ≤ c)
    {s t : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (ht : t ∈ Icc (0 : ℝ) 1) (hst : |s - t| < δ) :
    g (s, t) ≤ c := by
  by_contra hlt
  rw [not_le] at hlt
  have h1 := hg (s, t) c hlt
  have h2 : ∀ᶠ p : ℝ × ℝ in 𝓝 (s, t), |p.1 - p.2| < δ :=
    (continuous_abs.comp (continuous_fst.sub continuous_snd)).continuousAt.eventually_lt
      continuousAt_const hst
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.mp (h1.and h2)
  have hrat : ∀ x ∈ Icc (0 : ℝ) 1, ∃ q : ℚ, (q : ℝ) ∈ Icc (0 : ℝ) 1 ∧ |(q : ℝ) - x| < ε := by
    intro x hx
    obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (show max (x - ε) 0 < min (x + ε) 1 by
      rw [max_lt_iff, lt_min_iff, lt_min_iff]
      exact ⟨⟨by linarith, by linarith [hx.2]⟩, by linarith [hx.1], one_pos⟩)
    rw [max_lt_iff] at hq1
    rw [lt_min_iff] at hq2
    refine ⟨q, ⟨hq1.2.le, hq2.2.le⟩, abs_sub_lt_iff.mpr ⟨by linarith, by linarith⟩⟩
  obtain ⟨q₁, hq₁, hd₁⟩ := hrat s hs
  obtain ⟨q₂, hq₂, hd₂⟩ := hrat t ht
  have hd : dist ((q₁ : ℝ), (q₂ : ℝ)) (s, t) < ε := by
    rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]
    exact max_lt hd₁ hd₂
  obtain ⟨hc, hδ⟩ := hball hd
  exact absurd (h q₁ q₂ hq₁ hq₂ hδ) (not_le.mpr hc)

/-- Metric continuity of a Euclidean continuous code is the countable rational
uniform-continuity test, for a metric that is lower semicontinuous on `X × X`. -/
theorem isCurve_ext_iff (D : ExtMetric X) (hD : LowerSemicontinuous (fun p : X × X => D p))
    (P : C(unitInterval, X)) :
    D.IsCurve (ext P) 0 1 ↔ ∀ n : ℕ, ∃ k : ℕ, ∀ s t : ℚ, (s : ℝ) ∈ Icc (0 : ℝ) 1 →
      (t : ℝ) ∈ Icc (0 : ℝ) 1 → |(s : ℝ) - t| < 1 / ((k : ℝ) + 1) →
        D (ext P s, ext P t) ≤ ((n : ℝ≥0∞) + 1)⁻¹ := by
  constructor
  · rintro ⟨-, hcont⟩ n
    have huc := isCompact_Icc.uniformContinuousOn_of_continuous hcont
    obtain ⟨δ, hδ, hδu⟩ := EMetric.uniformContinuousOn_iff.mp huc ((n : ℝ≥0∞) + 1)⁻¹
      (ENNReal.inv_pos.mpr (by simp))
    obtain ⟨k, hk⟩ := ENNReal.exists_inv_nat_lt hδ.ne'
    refine ⟨k, fun s t hs ht hst => ?_⟩
    refine (hδu hs ht ?_).le
    rw [edist_dist, Real.dist_eq]
    refine lt_of_le_of_lt ?_ hk
    calc ENNReal.ofReal |(s : ℝ) - t| ≤ ENNReal.ofReal (1 / ((k : ℝ) + 1)) :=
          ENNReal.ofReal_le_ofReal hst.le
      _ = ((k : ℝ≥0∞) + 1)⁻¹ := by
          rw [one_div, ENNReal.ofReal_inv_of_pos (by positivity)]
          congr 1
          rw [ENNReal.ofReal_add (by positivity) zero_le_one]
          simp
      _ ≤ (k : ℝ≥0∞)⁻¹ := ENNReal.inv_le_inv.mpr le_self_add
  · intro h
    refine ⟨zero_le_one, EMetric.continuousOn_iff.mpr fun s hs ε hε => ?_⟩
    obtain ⟨n, hn⟩ := ENNReal.exists_inv_nat_lt hε.ne'
    obtain ⟨k, hk⟩ := h n
    refine ⟨ENNReal.ofReal (1 / ((k : ℝ) + 1)), ENNReal.ofReal_pos.mpr (by positivity),
      fun t ht hts => ?_⟩
    have hts' : |t - s| < 1 / ((k : ℝ) + 1) := by
      rw [edist_dist, Real.dist_eq] at hts
      exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mp hts
    have hg : LowerSemicontinuous (fun p : ℝ × ℝ => D (ext P p.1, ext P p.2)) :=
      hD.comp (((continuous_ext P).comp continuous_fst).prodMk
        ((continuous_ext P).comp continuous_snd))
    have hle := le_of_rational_le hg (fun s' t' hs' ht' h' => hk s' t' hs' ht' h') ht hs hts'
    refine lt_of_le_of_lt hle (lt_of_le_of_lt ?_ hn)
    exact ENNReal.inv_le_inv.mpr le_self_add


omit [TopologicalSpace X] in
/-- Dividing by the local unit commutes with the supremum. -/
theorem anchoredExcess_div (E : ExtMetric X) (K : Set X) (Arms : (ℝ → X) → ℝ → ℝ → Prop)
    (u : X) (θ : ℝ) (sl : ℝ≥0∞) :
    anchoredExcess E K Arms u θ sl = anchoredExcess E K Arms u θ 1 / sl := by
  simp only [anchoredExcess, ENNReal.iSup_div, div_one]

/-! ### Borel coordinates and completed-local measurability -/

/-- The extended metric's own metric structure on the points (the tested model of A.2). -/
@[reducible] def emOf (E : ExtMetric X) : EMetricSpace X := (inferInstance : EMetricSpace E.Space)

omit [TopologicalSpace X] in
theorem pairInternal_eq_tested (E : ExtMetric X) (K : Set X) (x y : X) :
    pairInternal E K x y = Appendix.testedInternalDistance (emOf E) K x y := by
  by_cases h : x ∈ K ∧ y ∈ K
  · simp only [pairInternal, h.1, h.2, and_self, dite_true]
    unfold ExtMetric.internal Appendix.testedInternalDistance
    have hK : E.pt '' K = K := Set.image_id K
    rw [hK]
    rfl
  · simp only [pairInternal, h, dite_false]
    refine (le_antisymm le_top (le_iInf fun γ => ?_)).symm
    exfalso
    apply h
    have h0 := γ.2 0
    have h1 := γ.2 1
    rw [γ.1.source] at h0
    rw [γ.1.target] at h1
    exact ⟨h0, h1⟩

theorem codeExcessTerm_eq_ite (E : ExtMetric X) (K : Set X) (AC : Set C(unitInterval, X))
    (u : X) (θ : ℝ) (sl : ℝ≥0∞) (P : C(unitInterval, X)) :
    codeExcessTerm E K AC u θ sl P =
      ({P | P ∈ AC ∧ E.IsCurve (ext P) 0 1 ∧ E.len (ext P) 0 1 < ∞} : Set _).indicator
        (fun P => (curvePointInternal E K (ext P) 0 1 u -
          ENNReal.ofReal θ * E.len (ext P) 0 1) * sl⁻¹) P := by
  unfold codeExcessTerm
  by_cases h1 : P ∈ AC
  · by_cases h2 : E.IsCurve (ext P) 0 1
    · by_cases h3 : E.len (ext P) 0 1 < ∞
      · rw [indicator_of_mem (show P ∈ {P | P ∈ AC ∧ E.IsCurve (ext P) 0 1 ∧
          E.len (ext P) 0 1 < ∞} from ⟨h1, h2, h3⟩)]
        simp only [h1, h2, h3, iSup_pos, div_eq_mul_inv]
      · rw [indicator_of_notMem (fun h => h3 h.2.2)]
        simp [h3]
    · rw [indicator_of_notMem (fun h => h2 h.2.1)]
      simp [h2]
  · rw [indicator_of_notMem (fun h => h1 h.1)]
    simp [h1]

section Borel

variable {d : ℕ} {L : Type*} [TopologicalSpace L] [MeasurableSpace L] [OpensMeasurableSpace L]

local instance : PolishSpace C(unitInterval, Space d) :=
  LQGMetric.polishSpace_continuousMap _ _

theorem measurable_codePointInternal (R : L → ExtMetric (Space d))
    (hR : LowerSemicontinuous (fun p : L × (Space d × Space d) => R p.1 p.2))
    {K : Set (Space d)} (hK : IsCompact K) (u : Space d) :
    Measurable (fun s : L × C(unitInterval, Space d) =>
      curvePointInternal (R s.1) K (ext s.2) 0 1 u) := by
  have hm : LowerSemicontinuous (fun p : (L × C(unitInterval, Space d)) × (Space d × Space d) =>
      Appendix.testedDistance (emOf (R p.1.1)) p.2.1 p.2.2) :=
    hR.comp (continuous_fst.fst.prodMk continuous_snd)
  have hA2 := Appendix.lemmaA2_compact_curve_measurable (T := unitInterval) (V := Unit)
    (fun s : L × C(unitInterval, Space d) => emOf (R s.1)) hm hK
    (fun q => q.1.2 q.2) (fun _ => u)
    (continuous_eval.comp (continuous_fst.snd.prodMk continuous_snd))
    continuous_const
  convert hA2 using 1
  funext s
  unfold curvePointInternal
  rw [iInf_subtype']
  refine iInf_congr fun t => ?_
  rw [iInf_const, pairInternal_eq_tested, ext_apply_mem s.2 t.2]

theorem measurable_codeLen (R : L → ExtMetric (Space d))
    (hR : LowerSemicontinuous (fun p : L × (Space d × Space d) => R p.1 p.2)) :
    Measurable (fun s : L × C(unitInterval, Space d) => (R s.1).len (ext s.2) 0 1) := by
  simp_rw [ExtMetric.len_eq_curveLengthWith]
  refine Appendix.measurable_curveLength
    (fun (s : L × C(unitInterval, Space d)) (x y : Space d) => R s.1 (x, y))
    (fun (s : L × C(unitInterval, Space d)) => ext s.2) 0 1
    (fun z => (hR.comp (continuous_const.prodMk continuous_id :
      Continuous fun xy : Space d × Space d => (z.1, xy)) :)) ?_
    (fun z => continuous_ext z.2) (fun t => ?_)
  · exact hR.measurable.comp (measurable_fst.fst.prodMk measurable_snd)
  · exact (continuous_eval_const _).measurable.comp measurable_snd

theorem measurableSet_isCurve_codes (R : L → ExtMetric (Space d))
    (hR : LowerSemicontinuous (fun p : L × (Space d × Space d) => R p.1 p.2)) :
    MeasurableSet {s : L × C(unitInterval, Space d) | (R s.1).IsCurve (ext s.2) 0 1} := by
  have hRl : ∀ l, LowerSemicontinuous (fun p : Space d × Space d => R l p) :=
    fun l => hR.comp (continuous_const.prodMk continuous_id)
  have hset : {s : L × C(unitInterval, Space d) | (R s.1).IsCurve (ext s.2) 0 1} =
      ⋂ n : ℕ, ⋃ k : ℕ, ⋂ a : ℚ, ⋂ b : ℚ, {s : L × C(unitInterval, Space d) |
        (a : ℝ) ∈ Icc (0 : ℝ) 1 → (b : ℝ) ∈ Icc (0 : ℝ) 1 → |(a : ℝ) - b| < 1 / ((k : ℝ) + 1) →
          R s.1 (ext s.2 a, ext s.2 b) ≤ ((n : ℝ≥0∞) + 1)⁻¹} := by
    ext s
    simp only [Set.mem_ofPred_eq, mem_iInter, mem_iUnion]
    exact isCurve_ext_iff (R s.1) (hRl s.1) s.2
  rw [hset]
  refine MeasurableSet.iInter fun n => MeasurableSet.iUnion fun k =>
    MeasurableSet.iInter fun a => MeasurableSet.iInter fun b => ?_
  by_cases hc : (a : ℝ) ∈ Icc (0 : ℝ) 1 ∧ (b : ℝ) ∈ Icc (0 : ℝ) 1 ∧ |(a : ℝ) - b| < 1 / ((k : ℝ) + 1)
  · simp only [hc.1, hc.2.1, hc.2.2, true_implies]
    refine measurableSet_le ?_ measurable_const
    have hev : ∀ t : ℝ, Measurable (fun s : L × C(unitInterval, Space d) => ext s.2 t) :=
      fun t => (continuous_eval_const _).measurable.comp measurable_snd
    exact hR.measurable.comp (measurable_fst.prodMk ((hev a).prodMk (hev b)))
  · have : {s : L × C(unitInterval, Space d) | (a : ℝ) ∈ Icc (0 : ℝ) 1 →
        (b : ℝ) ∈ Icc (0 : ℝ) 1 → |(a : ℝ) - b| < 1 / ((k : ℝ) + 1) →
          R s.1 (ext s.2 a, ext s.2 b) ≤ ((n : ℝ≥0∞) + 1)⁻¹} = univ := by
      ext s
      simp only [Set.mem_ofPred_eq, mem_univ, iff_true]
      intro h1 h2 h3
      exact absurd ⟨h1, h2, h3⟩ hc
    rw [this]
    exact MeasurableSet.univ

theorem measurable_codeExcessTerm (R : L → ExtMetric (Space d))
    (hR : LowerSemicontinuous (fun p : L × (Space d × Space d) => R p.1 p.2))
    {K : Set (Space d)} (hK : IsCompact K) (AC : Set C(unitInterval, Space d))
    (hAC : MeasurableSet AC) (u : Space d) (θ : ℝ) (sl : L → ℝ≥0∞) (hsl : Measurable sl) :
    Measurable (fun q : L × C(unitInterval, Space d) =>
      codeExcessTerm (R q.1) K AC u θ (sl q.1) q.2) := by
  have hset : MeasurableSet {q : L × C(unitInterval, Space d) | q.2 ∈ AC ∧
      (R q.1).IsCurve (ext q.2) 0 1 ∧ (R q.1).len (ext q.2) 0 1 < ∞} :=
    (hAC.preimage measurable_snd).inter ((measurableSet_isCurve_codes R hR).inter
      (measurableSet_lt (measurable_codeLen R hR) measurable_const))
  have hval : Measurable (fun q : L × C(unitInterval, Space d) =>
      (curvePointInternal (R q.1) K (ext q.2) 0 1 u -
        ENNReal.ofReal θ * (R q.1).len (ext q.2) 0 1) * (sl q.1)⁻¹) :=
    ((measurable_codePointInternal R hR hK u).sub
      ((measurable_codeLen R hR).const_mul _)).mul (hsl.comp measurable_fst).inv
  suffices hFeq : (fun q : L × C(unitInterval, Space d) =>
      codeExcessTerm (R q.1) K AC u θ (sl q.1) q.2) =
      {q : L × C(unitInterval, Space d) | q.2 ∈ AC ∧
        (R q.1).IsCurve (ext q.2) 0 1 ∧ (R q.1).len (ext q.2) 0 1 < ∞}.indicator
        (fun q : L × C(unitInterval, Space d) =>
          (curvePointInternal (R q.1) K (ext q.2) 0 1 u -
            ENNReal.ofReal θ * (R q.1).len (ext q.2) 0 1) * (sl q.1)⁻¹) by
    rw [hFeq]; exact hval.indicator hset
  funext q
  simp only [codeExcessTerm_eq_ite]
  by_cases hq : q ∈ {q : L × C(unitInterval, Space d) | q.2 ∈ AC ∧
      (R q.1).IsCurve (ext q.2) 0 1 ∧ (R q.1).len (ext q.2) 0 1 < ∞}
  · rw [indicator_of_mem hq, indicator_of_mem (show q.2 ∈ {P | P ∈ AC ∧
      (R q.1).IsCurve (ext P) 0 1 ∧ (R q.1).len (ext P) 0 1 < ∞} from hq)]
  · rw [indicator_of_notMem hq, indicator_of_notMem (show q.2 ∉ {P | P ∈ AC ∧
      (R q.1).IsCurve (ext P) 0 1 ∧ (R q.1).len (ext P) 0 1 < ∞} from hq)]

/-- **SV-19.15, completed-local measurability of the intrinsic excess.** If the
canonical metric is `E ω = R (loc ω)` for a measurable local coordinate `loc`
with values in a Polish space `L` (the restriction of the field to `U_data`
followed by the local canonical reconstruction, U3) and `R` is jointly lower
semicontinuous, then SV-19.14's intrinsic excess on a compact patch buffer, for
arms whose affine codes lie in a Borel set of codes, is a.e.-measurable; it is
measurable for the completion of the law of `loc` (A.8). -/
theorem anchoredExcess_local_aemeasurable [PolishSpace L] [BorelSpace L] {Ω : Type*}
    [MeasurableSpace Ω] (P : Measure Ω) [IsFiniteMeasure P] (loc : Ω → L)
    (hloc : Measurable loc) (R : L → ExtMetric (Space d))
    (hR : LowerSemicontinuous (fun p : L × (Space d × Space d) => R p.1 p.2))
    (E : Ω → ExtMetric (Space d)) (hE : ∀ ω, E ω = R (loc ω))
    {K : Set (Space d)} (hK : IsCompact K) (AC : Set C(unitInterval, Space d))
    (hAC : MeasurableSet AC) (u : Space d) (θ : ℝ) (sl : L → ℝ≥0∞) (hsl : Measurable sl) :
    AEMeasurable (fun ω => anchoredExcess (E ω) K (codeArm AC) u θ (sl (loc ω))) P := by
  have h := iSup_codes_comp_aemeasurable P loc hloc _
    (measurable_codeExcessTerm R hR hK AC hAC u θ sl hsl)
  refine h.congr (ae_of_all _ fun ω => ?_)
  simp only [hE ω, anchoredExcess_eq_iSup_codes]

/-- The factorization form: the excess with unit `1` is `g ∘ R`-coordinate for a
function `g` on the local coordinate space that is measurable for the completion
of every finite measure (universally measurable). -/
theorem anchoredExcess_local_factor [PolishSpace L] [BorelSpace L]
    (R : L → ExtMetric (Space d))
    (hR : LowerSemicontinuous (fun p : L × (Space d × Space d) => R p.1 p.2))
    {K : Set (Space d)} (hK : IsCompact K) (AC : Set C(unitInterval, Space d))
    (hAC : MeasurableSet AC) (u : Space d) (θ : ℝ) :
    ∃ g : L → ℝ≥0∞, (∀ μ : Measure L, IsFiniteMeasure μ → NullMeasurable g μ) ∧
      ∀ l, anchoredExcess (R l) K (codeArm AC) u θ 1 = g l := by
  refine ⟨fun l => ⨆ P, codeExcessTerm (R l) K AC u θ 1 P, fun μ _ => ?_,
    fun l => anchoredExcess_eq_iSup_codes _ _ _ _ _ _⟩
  exact iSup_codes_nullMeasurable _
    (measurable_codeExcessTerm R hR hK AC hAC u θ (fun _ => 1) measurable_const) μ

/-- A compact-box internal distance between fixed points is a Borel function of
the local metric coordinate (A.2): the mesh-edge costs of SV-19.15. -/
theorem measurable_pairInternal_compact (R : L → ExtMetric (Space d))
    (hR : LowerSemicontinuous (fun p : L × (Space d × Space d) => R p.1 p.2))
    {K : Set (Space d)} (hK : IsCompact K) (x y : Space d) :
    Measurable (fun l => pairInternal (R l) K x y) := by
  have hm : LowerSemicontinuous (fun p : L × (Space d × Space d) =>
      Appendix.testedDistance (emOf (R p.1)) p.2.1 p.2.2) := hR.comp continuous_id
  have h := Appendix.lemmaA2_compact_internal_measurable (S := L) (X := Space d)
    (fun l => emOf (R l)) hm hK
  have heq : (fun l => pairInternal (R l) K x y) =
      (fun p : L × (Space d × Space d) =>
        Appendix.testedInternalDistance (emOf (R p.1)) K p.2.1 p.2.2) ∘ (fun l => (l, (x, y))) := by
    funext l
    exact pairInternal_eq_tested (R l) K x y
  rw [heq]
  exact h.comp (measurable_id.prodMk measurable_const)

end Borel

end PositiveQMetric.S19

#print axioms PositiveQMetric.S19.anchoredExcess_eq_iSup_codes
#print axioms PositiveQMetric.S19.isCurve_ext_iff
#print axioms PositiveQMetric.S19.anchoredExcess_local_aemeasurable
#print axioms PositiveQMetric.S19.anchoredExcess_local_factor
#print axioms PositiveQMetric.S19.measurable_pairInternal_compact
