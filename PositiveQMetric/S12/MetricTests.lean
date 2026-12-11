import PositiveQMetric.S12.EnvelopePair
import PositiveQMetric.S12.RationalCube
import PositiveQMetric.Metric.LowerSemicontinuous

/-!
# Countable metric-validity tests and the infinite discrete fallback

SV-12.20, Proposition 12.18, paper text lines 2712–2730. Both short-side
inequalities are tested at one common triple. The thresholds are nonnegative
rationals and subtraction is ENNReal truncated subtraction.
-/

noncomputable section
open Set Filter Topology TopologicalSpace MeasureTheory
open scoped ENNReal NNReal
namespace PositiveQMetric
namespace S12

/-- The fallback prescribed in Proposition 12.18, on all rejected inputs. -/
def infiniteDiscrete {X : Type*} (p : X × X) : ℝ≥0∞ := by
  classical
  exact if p.1 = p.2 then 0 else ⊤

theorem isExtMetric_infiniteDiscrete (X : Type*) :
    SupercriticalLQGUniqueness.IsExtMetric (infiniteDiscrete (X := X)) := by
  classical
  refine ⟨fun x => by simp [infiniteDiscrete], ?_, ?_, ?_⟩
  · intro x y h
    by_contra hxy
    simp [infiniteDiscrete, hxy] at h
  · intro x y
    by_cases hxy : x = y
    · subst y; rfl
    · simp [infiniteDiscrete, hxy, Ne.symm hxy]
  · intro x y z
    by_cases hxy : x = y
    · subst y; simp [infiniteDiscrete]
    · by_cases hyz : y = z
      · subst z; simp [infiniteDiscrete]
      · simp [infiniteDiscrete, hxy, hyz]

theorem lowerSemicontinuous_infiniteDiscrete
    {X : Type*} [TopologicalSpace X] [T2Space X] :
    LowerSemicontinuous (infiniteDiscrete (X := X)) := by
  classical
  apply lowerSemicontinuous_iff_isClosed_preimage.mpr
  intro r
  by_cases hr : r = ⊤
  · subst r; simp
  · have heq : infiniteDiscrete ⁻¹' Iic r = {p : X × X | p.1 = p.2} := by
      ext p
      by_cases hp : p.1 = p.2 <;> simp [infiniteDiscrete, hp, hr]
    rw [heq]
    exact isClosed_eq continuous_fst continuous_snd

/-- The fallback is an actual V-0 ambient-lsc extended metric. -/
def infiniteDiscreteMetric (X : Type*) [TopologicalSpace X] [T2Space X] : LSCMetric X :=
  ⟨infiniteDiscrete, isExtMetric_infiniteDiscrete X, lowerSemicontinuous_infiniteDiscrete⟩

/-- The compact separated-pair constraints in the paper; the test uses m≥1. -/
def separatedPairs {X : Type*} [NormedAddCommGroup X] (m : ℕ) : Set (X × X) :=
  {p | ‖p.1‖ ≤ m ∧ ‖p.2‖ ≤ m ∧ (1 : ℝ) / m ≤ dist p.1 p.2}

theorem isCompact_separatedPairs
    {X : Type*} [NormedAddCommGroup X] [ProperSpace X] (m : ℕ) :
    IsCompact (separatedPairs (X := X) m) := by
  have heq : separatedPairs (X := X) m =
      (Metric.closedBall 0 m ×ˢ Metric.closedBall 0 m) ∩
        {p : X × X | (1 : ℝ) / m ≤ dist p.1 p.2} := by
    ext p
    simp [separatedPairs, Metric.mem_closedBall, dist_zero_right, and_assoc]
  rw [heq]
  exact ((isCompact_closedBall (0 : X) m).prod (isCompact_closedBall (0 : X) m)).inter_right
    (isClosed_le continuous_const continuous_dist)

theorem exists_mem_separatedPairs
    {X : Type*} [NormedAddCommGroup X] {x y : X} (hxy : x ≠ y) :
    ∃ m : ℕ, 1 ≤ m ∧ (x, y) ∈ separatedPairs m := by
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt (dist_pos.mpr hxy)
  obtain ⟨k, hk⟩ := exists_nat_gt (max ‖x‖ ‖y‖)
  let m := max (n + 1) k
  have hm : 1 ≤ m := (Nat.succ_le_succ (Nat.zero_le n)).trans (le_max_left _ _)
  refine ⟨m, hm, ?_, ?_, ?_⟩
  · exact (le_max_left _ _).trans (hk.le.trans (by exact_mod_cast (le_max_right (n + 1) k)))
  · exact (le_max_right _ _).trans (hk.le.trans (by exact_mod_cast (le_max_right (n + 1) k)))
  · apply (one_div_le_one_div_of_le (by positivity : (0 : ℝ) < n + 1)
      (by exact_mod_cast (le_max_left (n + 1) k))).trans hn.le

/-- Exactly the countable separation test of Proposition 12.18. -/
def separationTests {X : Type*} [NormedAddCommGroup X]
    (F : X × X → ℝ≥0∞) : Prop :=
  ∀ m : ℕ, 1 ≤ m → 0 < ⨅ p ∈ separatedPairs m, F p

theorem separationTests_iff
    {X : Type*} [NormedAddCommGroup X] [ProperSpace X]
    {F : X × X → ℝ≥0∞} (hF : LowerSemicontinuous F) :
    separationTests F ↔ ∀ x y, F (x, y) = 0 → x = y := by
  constructor
  · intro h x y hzero
    by_contra hxy
    obtain ⟨m, hm, hmem⟩ := exists_mem_separatedPairs hxy
    have hpos := (h m hm).trans_le (iInf₂_le (x, y) hmem)
    simp [hzero] at hpos
  · intro h m hm
    rcases (separatedPairs (X := X) m).eq_empty_or_nonempty with hKe | hne
    · simp [hKe]
    obtain ⟨p, hp, hmin⟩ := hF.lowerSemicontinuousOn (separatedPairs m)
      |>.exists_isMinOn hne (isCompact_separatedPairs m)
    have hxy : p.1 ≠ p.2 := by
      intro heq
      have hdist := hp.2.2
      simp only [heq, dist_self] at hdist
      have hmpos : (0 : ℝ) < m := by exact_mod_cast hm
      exact (div_pos zero_lt_one hmpos).not_ge hdist
    have hpos : 0 < F p := bot_lt_iff_ne_bot.mpr (fun hz => hxy (h _ _ hz))
    exact hpos.trans_le (le_iInf₂ fun q hq => hmin hq)

/-- The simultaneous short-side test, at a single endpoint triple. -/
def shortSideExcess {X : Type*} (F : X × X → ℝ≥0∞) (a b : ℝ≥0∞)
    (p : X × X × X) : ℝ≥0∞ := max (F (p.1, p.2.1) - a) (F (p.2.1, p.2.2) - b)

theorem lowerSemicontinuous_shortSideExcess
    {X : Type*} [TopologicalSpace X] {F : X × X → ℝ≥0∞}
    (hF : LowerSemicontinuous F) (a b : ℝ≥0∞) :
    LowerSemicontinuous (shortSideExcess F a b) := by
  apply LowerSemicontinuous.sup
  · exact (ENNReal.continuous_sub_right a).comp_lowerSemicontinuous
      (hF.comp (continuous_fst.prodMk (continuous_fst.comp continuous_snd)))
      (fun _ _ h => tsub_le_tsub_right h a)
  · exact (ENNReal.continuous_sub_right b).comp_lowerSemicontinuous
      (hF.comp ((continuous_fst.comp continuous_snd).prodMk
        (continuous_snd.comp continuous_snd)))
      (fun _ _ h => tsub_le_tsub_right h b)

/-- A rational closed-cube witness of a triangle violation. -/
def triangleWitness {d : ℕ} (F : Space d × Space d → ℝ≥0∞)
    (Qx Qy Qz : RationalCube d) (a b c : ℚ) : Prop :=
  0 ≤ a ∧ 0 ≤ b ∧ 0 ≤ c ∧ a + b < c ∧
  ENNReal.ofReal (c : ℝ) < ⨅ p ∈ Qx.closedSet ×ˢ Qz.closedSet, F p ∧
  (⨅ p ∈ Qx.closedSet ×ˢ (Qy.closedSet ×ˢ Qz.closedSet),
    shortSideExcess F (ENNReal.ofReal (a : ℝ)) (ENNReal.ofReal (b : ℝ)) p) ≤ 0

/-- The countable triangle test, including infinite distances. -/
def triangleTests {d : ℕ} (F : Space d × Space d → ℝ≥0∞) : Prop :=
  ∀ Qx Qy Qz : RationalCube d, ∀ a b c : ℚ, ¬ triangleWitness F Qx Qy Qz a b c

private theorem rational_sum_lt_ofReal {a b c : ℚ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (habc : a + b < c) :
    ENNReal.ofReal (a : ℝ) + ENNReal.ofReal (b : ℝ) < ENNReal.ofReal (c : ℝ) := by
  rw [← ENNReal.ofReal_add (by exact_mod_cast ha) (by exact_mod_cast hb)]
  exact ENNReal.ofReal_lt_ofReal_iff (by exact_mod_cast (lt_of_le_of_lt (add_nonneg ha hb) habc))
    |>.mpr (by exact_mod_cast habc)

/-- A witness forces both short sides to be small at the same minimizing
triple, and therefore violates the triangle inequality. -/
theorem not_triangle_of_triangleWitness {d : ℕ}
    {F : Space d × Space d → ℝ≥0∞} (hF : LowerSemicontinuous F)
    {Qx Qy Qz : RationalCube d} {a b c : ℚ}
    (hw : triangleWitness F Qx Qy Qz a b c) :
    ¬ ∀ x y z, F (x, z) ≤ F (x, y) + F (y, z) := by
  rcases hw with ⟨ha, hb, hc, habc, hlong, hshort⟩
  let K := Qx.closedSet ×ˢ (Qy.closedSet ×ˢ Qz.closedSet)
  have hK : IsCompact K := Qx.isCompact_closedSet.prod
    (Qy.isCompact_closedSet.prod Qz.isCompact_closedSet)
  have hne : K.Nonempty := Qx.closedSet_nonempty.prod
    (Qy.closedSet_nonempty.prod Qz.closedSet_nonempty)
  have hlower := lowerSemicontinuous_shortSideExcess hF
    (ENNReal.ofReal (a : ℝ)) (ENNReal.ofReal (b : ℝ))
  obtain ⟨p, hp, hmin⟩ := (hlower.lowerSemicontinuousOn K).exists_isMinOn hne hK
  have hcost : shortSideExcess F (ENNReal.ofReal (a : ℝ)) (ENNReal.ofReal (b : ℝ)) p ≤ 0 :=
    (le_iInf₂ fun q hq => hmin hq).trans hshort
  have hxy : F (p.1, p.2.1) ≤ ENNReal.ofReal (a : ℝ) := by
    have h := (max_le_iff.mp hcost).1
    simpa using (tsub_le_iff_right.mp h)
  have hyz : F (p.2.1, p.2.2) ≤ ENNReal.ofReal (b : ℝ) := by
    have h := (max_le_iff.mp hcost).2
    simpa using (tsub_le_iff_right.mp h)
  intro htriangle
  have hlong' := hlong.trans_le (iInf₂_le (p.1, p.2.2) ⟨hp.1, hp.2.2⟩)
  have hsmall := (htriangle p.1 p.2.1 p.2.2).trans (add_le_add hxy hyz)
  exact (not_lt_of_ge hsmall) ((rational_sum_lt_ofReal ha hb habc).trans hlong')

/-- Any failed triangle has the literal rational-cube witness of the paper.
The two long-side cubes come from one product neighborhood in {F>c}. -/
theorem exists_triangleWitness_of_not_triangle {d : ℕ}
    {F : Space d × Space d → ℝ≥0∞} (hF : LowerSemicontinuous F)
    (htriangle : ¬ ∀ x y z, F (x, z) ≤ F (x, y) + F (y, z)) :
    ∃ Qx Qy Qz : RationalCube d, ∃ a b c : ℚ, triangleWitness F Qx Qy Qz a b c := by
  push Not at htriangle
  obtain ⟨x, y, z, hfail⟩ := htriangle
  obtain ⟨s, hs, t, ht, hst⟩ := ENNReal.exists_add_lt_of_add_lt hfail
  obtain ⟨a, ha, hxa, has⟩ := ENNReal.lt_iff_exists_rat_btwn.mp hs
  obtain ⟨b, hb, hyb, hbt⟩ := ENNReal.lt_iff_exists_rat_btwn.mp ht
  have hab : ENNReal.ofReal (a : ℝ) + ENNReal.ofReal (b : ℝ) < F (x, z) :=
    (add_le_add has.le hbt.le).trans_lt hst
  obtain ⟨c, hc, habc, hcxz⟩ := ENNReal.lt_iff_exists_rat_btwn.mp hab
  have habcRat : a + b < c := by
    rw [← ENNReal.ofReal_add (by exact_mod_cast ha) (by exact_mod_cast hb)] at habc
    have hreal := (ENNReal.ofReal_lt_ofReal_iff_of_nonneg
      (add_nonneg (by exact_mod_cast ha) (by exact_mod_cast hb))).mp habc
    exact_mod_cast hreal
  obtain ⟨U, V, hU, hxU, hV, hzV, hUV⟩ :=
    mem_nhds_prod_iff'.mp ((hF.isOpen_preimage (ENNReal.ofReal (c : ℝ))).mem_nhds hcxz)
  obtain ⟨Qx, hxQ, hQx⟩ := exists_rationalCube_closedSubset hU hxU
  obtain ⟨Qz, hzQ, hQz⟩ := exists_rationalCube_closedSubset hV hzV
  obtain ⟨Qy, hyQ, _⟩ := exists_rationalCube_closedSubset isOpen_univ (mem_univ y)
  have hxcl : x ∈ Qx.closedSet := Qx.closure_subset_closedSet (subset_closure hxQ)
  have hycl : y ∈ Qy.closedSet := Qy.closure_subset_closedSet (subset_closure hyQ)
  have hzcl : z ∈ Qz.closedSet := Qz.closure_subset_closedSet (subset_closure hzQ)
  refine ⟨Qx, Qy, Qz, a, b, c, ha, hb, hc, habcRat, ?_, ?_⟩
  · obtain ⟨p, hp, hmin⟩ := hF.lowerSemicontinuousOn (Qx.closedSet ×ˢ Qz.closedSet)
      |>.exists_isMinOn (Qx.closedSet_nonempty.prod Qz.closedSet_nonempty)
        (Qx.isCompact_closedSet.prod Qz.isCompact_closedSet)
    exact (hUV ⟨hQx hp.1, hQz hp.2⟩).trans_le (le_iInf₂ fun q hq => hmin hq)
  · apply (iInf₂_le (x, y, z) ⟨hxcl, hycl, hzcl⟩).trans
    exact max_le (tsub_eq_zero_of_le hxa.le).le (tsub_eq_zero_of_le hyb.le).le

theorem triangleTests_iff {d : ℕ} {F : Space d × Space d → ℝ≥0∞}
    (hF : LowerSemicontinuous F) :
    triangleTests F ↔ ∀ x y z, F (x, z) ≤ F (x, y) + F (y, z) := by
  constructor
  · intro ht
    by_contra hf
    obtain ⟨Qx, Qy, Qz, a, b, c, hw⟩ := exists_triangleWitness_of_not_triangle hF hf
    exact ht Qx Qy Qz a b c hw
  · intro ht Qx Qy Qz a b c hw
    exact not_triangle_of_triangleWitness hF hw ht

/-- All validity tests. Symmetry and diagonal zero are already imposed on
rational arrays, exactly as in the paper. -/
def metricTests {d : ℕ} (F : Space d × Space d → ℝ≥0∞) : Prop :=
  separationTests F ∧ triangleTests F

/-- The deterministic characterization underlying the Borel fallback. -/
theorem isExtMetric_iff_countableTests {d : ℕ}
    {F : Space d × Space d → ℝ≥0∞} (hF : LowerSemicontinuous F)
    (hdiag : ∀ x, F (x, x) = 0) (hsym : ∀ x y, F (x, y) = F (y, x)) :
    SupercriticalLQGUniqueness.IsExtMetric F ↔ metricTests F := by
  rw [metricTests, separationTests_iff hF, triangleTests_iff hF]
  constructor
  · intro h
    exact ⟨h.2.1, h.2.2.2⟩
  · rintro ⟨hsep, htri⟩
    exact ⟨hdiag, hsep, hsym, htri⟩

/-- Both excess terms use the same increasing regularizer index. Thus the
compact minimum in the triangle test is Borel without projecting triples. -/
theorem measurable_shortSideExcess_compactMinimum {d : ℕ}
    {K : Set (Space d × Space d × Space d)} (hK : IsCompact K) (a b : ℝ≥0∞) :
    Measurable (fun A : RationalPairArray d =>
      ⨅ p ∈ K, shortSideExcess (rationalEnvelope A) a b p) := by
  let f : RationalPairArray d → ℕ → (Space d × Space d × Space d) → ℝ≥0∞ :=
    fun A k p => shortSideExcess (pairLipschitzEnvelope A k) a b p
  have heq : (fun A : RationalPairArray d =>
      ⨅ p ∈ K, shortSideExcess (rationalEnvelope A) a b p) =
      (fun A => ⨅ p ∈ K, ⨆ k, f A k p) := by
    funext A
    congr 1
    funext p
    congr 1
    funext hp
    simp only [shortSideExcess, rationalEnvelope_eq_iSup, ENNReal.iSup_sub]
    exact iSup_sup_eq.symm
  rw [heq]
  apply measurable_compact_iInf_iSup hK f
  · intro A k
    exact ((ENNReal.continuous_sub_right a).comp
      ((continuous_pairLipschitzEnvelope A k).comp
        (continuous_fst.prodMk (continuous_fst.comp continuous_snd)))).max
      ((ENNReal.continuous_sub_right b).comp
        ((continuous_pairLipschitzEnvelope A k).comp
          ((continuous_fst.comp continuous_snd).prodMk
            (continuous_snd.comp continuous_snd))))
  · intro k p
    exact ((measurable_pairLipschitzEnvelope k (p.1, p.2.1)).sub measurable_const).max
      ((measurable_pairLipschitzEnvelope k (p.2.1, p.2.2)).sub measurable_const)
  · intro A p k l hkl
    exact max_le_max
      (tsub_le_tsub_right (monotone_pairLipschitzEnvelope A (p.1, p.2.1) hkl) a)
      (tsub_le_tsub_right (monotone_pairLipschitzEnvelope A (p.2.1, p.2.2) hkl) b)

theorem measurableSet_separationTests {d : ℕ} :
    MeasurableSet {A : RationalPairArray d | separationTests (rationalEnvelope A)} := by
  simp only [separationTests, Set.ofPred_forall]
  apply MeasurableSet.iInter
  intro m
  apply MeasurableSet.iInter
  intro hm
  exact measurableSet_lt measurable_const
    (measurable_rationalEnvelope_compactMinimum (isCompact_separatedPairs m))

theorem measurableSet_triangleWitness {d : ℕ}
    (Qx Qy Qz : RationalCube d) (a b c : ℚ) :
    MeasurableSet {A : RationalPairArray d | triangleWitness (rationalEnvelope A) Qx Qy Qz a b c} := by
  unfold triangleWitness
  apply MeasurableSet.inter (MeasurableSet.const _) -- nonnegativity of a
  apply MeasurableSet.inter (MeasurableSet.const _) -- nonnegativity of b
  apply MeasurableSet.inter (MeasurableSet.const _) -- nonnegativity of c
  apply MeasurableSet.inter (MeasurableSet.const _) -- strict rational gap
  apply MeasurableSet.inter
  · exact measurableSet_lt measurable_const (measurable_rationalEnvelope_compactMinimum
      (Qx.isCompact_closedSet.prod Qz.isCompact_closedSet))
  · exact measurableSet_le (measurable_shortSideExcess_compactMinimum
      (Qx.isCompact_closedSet.prod (Qy.isCompact_closedSet.prod Qz.isCompact_closedSet)) _ _)
      measurable_const

theorem measurableSet_triangleTests {d : ℕ} :
    MeasurableSet {A : RationalPairArray d | triangleTests (rationalEnvelope A)} := by
  simp only [triangleTests, Set.ofPred_forall]
  apply MeasurableSet.iInter
  intro Qx
  apply MeasurableSet.iInter
  intro Qy
  apply MeasurableSet.iInter
  intro Qz
  apply MeasurableSet.iInter
  intro a
  apply MeasurableSet.iInter
  intro b
  apply MeasurableSet.iInter
  intro c
  exact (measurableSet_triangleWitness Qx Qy Qz a b c).compl

/-- SV-12.20: all the literal metric validity tests are Borel. -/
theorem measurableSet_metricTests {d : ℕ} :
    MeasurableSet {A : RationalPairArray d | metricTests (rationalEnvelope A)} :=
  measurableSet_separationTests.inter measurableSet_triangleTests

/-- The exact characterization for the concrete rational-pair array. -/
theorem rationalEnvelope_isExtMetric_iff {d : ℕ} (A : RationalPairArray d) :
    SupercriticalLQGUniqueness.IsExtMetric (rationalEnvelope A) ↔
      metricTests (rationalEnvelope A) :=
  isExtMetric_iff_countableTests (lowerSemicontinuous_rationalEnvelope A)
    (rationalEnvelope_self A) (fun x y => (rationalEnvelope_swap A (x, y)).symm)

/-- A valid separating lsc extended metric on every array, with precisely the
infinite discrete fallback on failed countable tests. -/
def borelMetricOfArray {d : ℕ} (A : RationalPairArray d) : LSCMetric (Space d) := by
  classical
  exact if h : metricTests (rationalEnvelope A) then
    ⟨rationalEnvelope A, (rationalEnvelope_isExtMetric_iff A).mpr h,
      lowerSemicontinuous_rationalEnvelope A⟩
  else infiniteDiscreteMetric (Space d)

/-- Successful tests leave every endpoint value of the envelope unchanged. -/
theorem borelMetricOfArray_eq_of_tests {d : ℕ} (A : RationalPairArray d)
    (h : metricTests (rationalEnvelope A)) :
    (borelMetricOfArray A : Space d × Space d → ℝ≥0∞) = rationalEnvelope A := by
  classical
  have heq : borelMetricOfArray A =
      (⟨rationalEnvelope A, (rationalEnvelope_isExtMetric_iff A).mpr h,
        lowerSemicontinuous_rationalEnvelope A⟩ : LSCMetric (Space d)) := by
    exact dite_eq_left h
  exact congrArg (fun D : LSCMetric (Space d) => (D : Space d × Space d → ℝ≥0∞)) heq

/-- Rejected arrays receive the literal source fallback. -/
theorem borelMetricOfArray_eq_fallback {d : ℕ} (A : RationalPairArray d)
    (h : ¬ metricTests (rationalEnvelope A)) :
    borelMetricOfArray A = infiniteDiscreteMetric (Space d) := by
  classical
  exact dite_eq_right h

/-- Read the constructed metric in the approved A.4 epigraph carrier. -/
def borelMetricAsEpigraph {d : ℕ} (A : RationalPairArray d) :
    Appendix.EpigraphFun (Space d × Space d) :=
  ⟨borelMetricOfArray A, (borelMetricOfArray A).lowerSemicontinuous⟩

/-- The complete off-good-input convention is Borel in the epigraph topology. -/
theorem measurable_borelMetricOfArray {d : ℕ} :
    @Measurable (RationalPairArray d) (Appendix.EpigraphFun (Space d × Space d))
      _ (borel _) borelMetricAsEpigraph := by
  classical
  let : MeasurableSpace (Appendix.EpigraphFun (Space d × Space d)) := borel _
  have heq : borelMetricAsEpigraph (d := d) = fun A =>
      if metricTests (rationalEnvelope A) then rationalEnvelopeAsEpigraph A else
        ⟨infiniteDiscrete, lowerSemicontinuous_infiniteDiscrete⟩ := by
    funext A
    by_cases h : metricTests (rationalEnvelope A)
    · have hb : borelMetricAsEpigraph A = rationalEnvelopeAsEpigraph A :=
        Subtype.ext (borelMetricOfArray_eq_of_tests A h)
      exact hb.trans (ite_eq_left h).symm
    · have hb : borelMetricAsEpigraph A =
          (⟨infiniteDiscrete, lowerSemicontinuous_infiniteDiscrete⟩ :
            Appendix.EpigraphFun (Space d × Space d)) :=
        Subtype.ext (congrArg
          (fun D : LSCMetric (Space d) => (D : Space d × Space d → ℝ≥0∞))
          (borelMetricOfArray_eq_fallback A h))
      exact hb.trans (ite_eq_right h).symm

  rw [heq]
  exact Measurable.ite measurableSet_metricTests measurable_rationalEnvelope measurable_const

end S12
end PositiveQMetric

#print axioms PositiveQMetric.S12.isExtMetric_iff_countableTests
#print axioms PositiveQMetric.S12.measurableSet_metricTests
#print axioms PositiveQMetric.S12.measurable_borelMetricOfArray
#print axioms PositiveQMetric.S12.isExtMetric_infiniteDiscrete
#print axioms PositiveQMetric.S12.lowerSemicontinuous_infiniteDiscrete
