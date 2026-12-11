import PositiveQMetric.S12.EnvelopeBorel
import PositiveQMetric.S12.RationalCube
import PositiveQMetric.Metric.LowerSemicontinuous

/-!
# Countable validity tests for extended metrics

SV-12.20 of `blueprint/SV-12.md`, Proposition 12.18, paper pp. 50–51,
text lines 2712–2730. Compact triangle tests use one common minimizing
triple for both short sides. All distances, minima and subtractions are
extended nonnegative reals.
-/

noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal NNReal
namespace PositiveQMetric.S12.Backward

/-- The compact separated-pair set appearing in the paper's first test. -/
def separatedPairs (d m : ℕ) : Set (Space d × Space d) :=
  {p | ‖p.1‖ ≤ (m : ℝ) ∧ ‖p.2‖ ≤ (m : ℝ) ∧ 1 / (m : ℝ) ≤ dist p.1 p.2}

theorem isCompact_separatedPairs (d m : ℕ) : IsCompact (separatedPairs d m) := by
  apply ((isCompact_closedBall (0 : Space d) m).prod
    (isCompact_closedBall (0 : Space d) m)).of_isClosed_subset
  · exact (isClosed_le (continuous_fst.norm) continuous_const).inter
      ((isClosed_le (continuous_snd.norm) continuous_const).inter
        (isClosed_le continuous_const (continuous_dist (α := Space d))))
  · intro p hp
    exact ⟨by simpa only [Metric.mem_closedBall, dist_zero_right] using hp.1,
      by simpa only [Metric.mem_closedBall, dist_zero_right] using hp.2.1⟩

/-- Every distinct pair belongs to one of the positive-integer tests. -/
theorem exists_mem_separatedPairs {d : ℕ} {x y : Space d} (hxy : x ≠ y) :
    ∃ m : ℕ, 0 < m ∧ (x, y) ∈ separatedPairs d m := by
  obtain ⟨n, hn⟩ := exists_nat_gt (max (max ‖x‖ ‖y‖) (1 / dist x y))
  let m := n + 1
  have hnm : (n : ℝ) ≤ (m : ℝ) := by exact_mod_cast Nat.le_succ n
  have hm : (0 : ℝ) < (m : ℝ) := by positivity
  have hd : 0 < dist x y := dist_pos.mpr hxy
  refine ⟨m, Nat.succ_pos n, ?_, ?_, ?_⟩
  · exact ((le_max_left _ _).trans (le_max_left _ _)).trans (hn.le.trans hnm)
  · exact ((le_max_right _ _).trans (le_max_left _ _)).trans (hn.le.trans hnm)
  · have hrecip : 1 / dist x y < (m : ℝ) := (lt_of_le_of_lt (le_max_right _ _) hn).trans_le hnm
    exact (div_le_iff₀ hm).mpr (by nlinarith [(div_lt_iff₀ hd).mp hrecip])

/-- For lsc functions the countable compact-minimum tests are exactly separation. -/
theorem separates_iff_positive_compactMinima {d : ℕ}
    (F : Space d × Space d → ℝ≥0∞) (hF : LowerSemicontinuous F) :
    (∀ x y, F (x, y) = 0 → x = y) ↔
      ∀ m : ℕ, 0 < m → 0 < ⨅ p ∈ separatedPairs d m, F p := by
  constructor
  · intro hsep m hm
    rcases (separatedPairs d m).eq_empty_or_nonempty with he | hne
    · simp [he]
    obtain ⟨p, hp, hmin⟩ := hF.lowerSemicontinuousOn _ |>.exists_isMinOn hne
      (isCompact_separatedPairs d m)
    have hne' : p.1 ≠ p.2 := by
      intro h
      have hpos : (0 : ℝ) < 1 / (m : ℝ) := by positivity
      have := hp.2.2
      simp only [h, dist_self] at this
      exact (not_le_of_gt hpos) this
    have hpos : 0 < F p := pos_iff_ne_zero.mpr (fun h => hne' (hsep _ _ h))
    exact hpos.trans_le (le_iInf₂ fun q hq => hmin hq)
  · intro htest x y hzero
    by_contra hxy
    obtain ⟨m, hm, hmem⟩ := exists_mem_separatedPairs hxy
    have h := (htest m hm).trans_le (iInf₂_le (x, y) hmem)
    simpa only [hzero, lt_self_iff_false] using h

/-- Cubical triple constraint; it is a subset of E × (E × E). -/
def cubeTriples {d : ℕ} (Qx Qy Qz : RationalCube d) :
    Set (Space d × Space d × Space d) := Qx.closedSet ×ˢ (Qy.closedSet ×ˢ Qz.closedSet)

theorem isCompact_cubeTriples {d : ℕ} (Qx Qy Qz : RationalCube d) :
    IsCompact (cubeTriples Qx Qy Qz) :=
  Qx.isCompact_closedSet.prod (Qy.isCompact_closedSet.prod Qz.isCompact_closedSet)

theorem nonempty_cubeTriples {d : ℕ} (Qx Qy Qz : RationalCube d) :
    (cubeTriples Qx Qy Qz).Nonempty :=
  Qx.closedSet_nonempty.prod (Qy.closedSet_nonempty.prod Qz.closedSet_nonempty)

/-- Both short-side bounds are tested at the same triple. -/
def shortSideDefect {X : Type*} (F : X × X → ℝ≥0∞) (a b : ℝ≥0∞)
    (p : X × X × X) : ℝ≥0∞ := max (F (p.1, p.2.1) - a) (F (p.2.1, p.2.2) - b)

theorem lowerSemicontinuous_shortSideDefect {X : Type*} [TopologicalSpace X]
    (F : X × X → ℝ≥0∞) (hF : LowerSemicontinuous F) (a b : ℝ≥0∞) :
    LowerSemicontinuous (shortSideDefect F a b) := by
  exact ((ENNReal.continuous_sub_right a).comp_lowerSemicontinuous
    (hF.comp (continuous_fst.prodMk continuous_snd.fst))
    (fun _ _ h => tsub_le_tsub_right h a)).sup
    ((ENNReal.continuous_sub_right b).comp_lowerSemicontinuous
      (hF.comp (continuous_snd.fst.prodMk continuous_snd.snd))
      (fun _ _ h => tsub_le_tsub_right h b))

/-- A literal rational-cube witness from the paper's countable test. -/
def TriangleWitness {d : ℕ} (F : Space d × Space d → ℝ≥0∞)
    (Qx Qy Qz : RationalCube d) (a b c : ℚ≥0) : Prop :=
  a + b < c ∧
    (c : ℝ≥0∞) < (⨅ p ∈ Qx.closedSet ×ˢ Qz.closedSet, F p) ∧
    (⨅ p ∈ cubeTriples Qx Qy Qz, shortSideDefect F a b p) ≤ 0

/-- Absence of all the countably indexed triangle witnesses. -/
def TriangleTests {d : ℕ} (F : Space d × Space d → ℝ≥0∞) : Prop :=
  ∀ Qx Qy Qz : RationalCube d, ∀ a b c : ℚ≥0, ¬ TriangleWitness F Qx Qy Qz a b c

/-- A witnessed failure contradicts the triangle inequality, including at infinity. -/
theorem not_triangleWitness_of_triangle {d : ℕ}
    (F : Space d × Space d → ℝ≥0∞) (hF : LowerSemicontinuous F)
    (htri : ∀ x y z, F (x, z) ≤ F (x, y) + F (y, z))
    (Qx Qy Qz : RationalCube d) (a b c : ℚ≥0) :
    ¬ TriangleWitness F Qx Qy Qz a b c := by
  rintro ⟨habc, hlong, hshort⟩
  obtain ⟨p, hp, hmin⟩ := (lowerSemicontinuous_shortSideDefect F hF a b).lowerSemicontinuousOn _
    |>.exists_isMinOn (nonempty_cubeTriples Qx Qy Qz) (isCompact_cubeTriples Qx Qy Qz)
  have hpzero : shortSideDefect F a b p ≤ 0 :=
    (le_iInf₂ fun q hq => hmin hq).trans hshort
  have hxy : F (p.1, p.2.1) ≤ a := tsub_eq_zero_iff_le.mp
    (le_antisymm ((le_max_left _ _).trans hpzero) bot_le)
  have hyz : F (p.2.1, p.2.2) ≤ b := tsub_eq_zero_iff_le.mp
    (le_antisymm ((le_max_right _ _).trans hpzero) bot_le)
  have hlong' := hlong.trans_le (iInf₂_le (p.1, p.2.2) ⟨hp.1, hp.2.2⟩)
  have hcast : (a : ℝ≥0∞) + b < c := by
    change ((a : ℝ≥0) : ℝ≥0∞) + ((b : ℝ≥0) : ℝ≥0∞) < ((c : ℝ≥0) : ℝ≥0∞)
    rw [← ENNReal.coe_add, ENNReal.coe_lt_coe]
    exact_mod_cast habc
  exact (not_lt_of_ge ((htri _ _ _).trans (add_le_add hxy hyz)))
    (hcast.trans hlong')

/-- Density of the nonnegative rational thresholds, also below infinity. -/
private theorem exists_nnrat_btwn {a b : ℝ≥0∞} (h : a < b) :
    ∃ q : ℚ≥0, a < q ∧ (q : ℝ≥0∞) < b := by
  obtain ⟨q, hq, haq, hqb⟩ := ENNReal.lt_iff_exists_rat_btwn.mp h
  let r : ℚ≥0 := ⟨q, hq⟩
  have he : (r : ℝ≥0∞) = (Real.toNNReal (q : ℝ) : ℝ≥0∞) := by
    change ((r : ℝ≥0) : ℝ≥0∞) = _
    congr 1
    apply Subtype.ext
    change (q : ℝ) = max (q : ℝ) 0
    exact (max_eq_left (by exact_mod_cast hq)).symm
  exact ⟨r, he ▸ haq, he ▸ hqb⟩

/-- Every triangle violation has the literal rational-cube witness. -/
theorem exists_triangleWitness_of_not_triangle {d : ℕ}
    (F : Space d × Space d → ℝ≥0∞) (hF : LowerSemicontinuous F)
    {x y z : Space d} (hbad : F (x, y) + F (y, z) < F (x, z)) :
    ∃ (Qx Qy Qz : RationalCube d) (a b c : ℚ≥0), TriangleWitness F Qx Qy Qz a b c := by
  obtain ⟨u, hu, v, hv, huv⟩ := ENNReal.exists_add_lt_of_add_lt hbad
  obtain ⟨a, hxa, hau⟩ := exists_nnrat_btwn hu
  obtain ⟨b, hyb, hbv⟩ := exists_nnrat_btwn hv
  have hab : (a : ℝ≥0∞) + b < F (x, z) :=
    (add_le_add hau.le hbv.le).trans_lt huv
  obtain ⟨c, habc, hcz⟩ := exists_nnrat_btwn hab
  have habc' : a + b < c := by
    change ((a : ℝ≥0) : ℝ≥0∞) + ((b : ℝ≥0) : ℝ≥0∞) < ((c : ℝ≥0) : ℝ≥0∞) at habc
    rw [← ENNReal.coe_add, ENNReal.coe_lt_coe] at habc
    exact_mod_cast habc
  obtain ⟨Ux, Uz, hUx, hx, hUz, hz, hprod⟩ := mem_nhds_prod_iff'.mp
    ((hF.isOpen_preimage c).mem_nhds hcz)
  obtain ⟨Qx, hxQ, hQx⟩ := exists_rationalCube_closedSubset hUx hx
  obtain ⟨Qz, hzQ, hQz⟩ := exists_rationalCube_closedSubset hUz hz
  obtain ⟨Qy, hyQ, _⟩ := exists_rationalCube_closedSubset isOpen_univ (mem_univ y)
  have hpos : (c : ℝ≥0∞) < ⨅ p ∈ Qx.closedSet ×ˢ Qz.closedSet, F p := by
    have hK := Qx.isCompact_closedSet.prod Qz.isCompact_closedSet
    obtain ⟨p, hp, hmin⟩ := hF.lowerSemicontinuousOn _ |>.exists_isMinOn
      (Qx.closedSet_nonempty.prod Qz.closedSet_nonempty) hK
    exact (hprod ⟨hQx hp.1, hQz hp.2⟩).trans_le (le_iInf₂ fun q hq => hmin hq)
  refine ⟨Qx, Qy, Qz, a, b, c, habc', hpos, ?_⟩
  apply (iInf₂_le (x, y, z) ?_).trans
  · change max (F (x, y) - a) (F (y, z) - b) ≤ 0
    simp only [tsub_eq_zero_of_le hxa.le, tsub_eq_zero_of_le hyb.le, max_self, le_refl]
  · exact ⟨Qx.closure_subset_closedSet (subset_closure hxQ),
      Qy.closure_subset_closedSet (subset_closure hyQ),
      Qz.closure_subset_closedSet (subset_closure hzQ)⟩

/-- The countable cubical tests detect exactly every triangle violation. -/
theorem triangle_iff_triangleTests {d : ℕ}
    (F : Space d × Space d → ℝ≥0∞) (hF : LowerSemicontinuous F) :
    (∀ x y z, F (x, z) ≤ F (x, y) + F (y, z)) ↔ TriangleTests F := by
  constructor
  · exact fun h => not_triangleWitness_of_triangle F hF h
  · intro h x y z
    by_contra hbad
    obtain ⟨Qx, Qy, Qz, a, b, c, hw⟩ :=
      exists_triangleWitness_of_not_triangle F hF (lt_of_not_ge hbad)
    exact h Qx Qy Qz a b c hw

/-- The literal separation and triangle tests; symmetry and diagonal zero
are imposed on the rational array before these tests are used. -/
def MetricTests {d : ℕ} (F : Space d × Space d → ℝ≥0∞) : Prop :=
  (∀ m : ℕ, 0 < m → 0 < ⨅ p ∈ separatedPairs d m, F p) ∧ TriangleTests F

/-- SV-12.20: the tests characterize separating extended metrics. -/
theorem isExtMetric_iff_countableTests {d : ℕ}
    (F : Space d × Space d → ℝ≥0∞) (hF : LowerSemicontinuous F)
    (hdiag : ∀ x, F (x, x) = 0) (hsym : ∀ x y, F (x, y) = F (y, x)) :
    SupercriticalLQGUniqueness.IsExtMetric F ↔ MetricTests F := by
  constructor
  · rintro ⟨_, hsep, _, htri⟩
    exact ⟨(separates_iff_positive_compactMinima F hF).mp hsep,
      (triangle_iff_triangleTests F hF).mp htri⟩
  · rintro ⟨hsep, htri⟩
    exact ⟨hdiag, (separates_iff_positive_compactMinima F hF).mpr hsep,
      hsym, (triangle_iff_triangleTests F hF).mpr htri⟩

/-- The second compact minimum is Borel. Both defects use the same
increasing approximant before the common compact minimum is taken. -/
theorem measurable_shortSideDefect_compactMinimum
    {Ω X : Type*} [MeasurableSpace Ω] [TopologicalSpace X]
    [SecondCountableTopology X] [T2Space X]
    (Fk : Ω → ℕ → X × X → ℝ≥0∞)
    (hc : ∀ ω k, Continuous (Fk ω k))
    (hm : ∀ k p, Measurable (fun ω => Fk ω k p))
    (hmono : ∀ ω p, Monotone (fun k => Fk ω k p))
    {K : Set (X × X × X)} (hK : IsCompact K) (a b : ℝ≥0∞) :
    Measurable (fun ω => ⨅ p ∈ K,
      shortSideDefect (fun q => ⨆ k, Fk ω k q) a b p) := by
  have heq : ∀ ω p, shortSideDefect (fun q => ⨆ k, Fk ω k q) a b p =
      ⨆ k, shortSideDefect (Fk ω k) a b p := by
    intro ω p
    simp only [shortSideDefect, ENNReal.iSup_sub, ← iSup_sup_eq]
  simp_rw [heq]
  apply measurable_compact_iInf_iSup hK
  · intro ω k
    exact ((ENNReal.continuous_sub_right a).comp
      ((hc ω k).comp (continuous_fst.prodMk continuous_snd.fst))).max
      ((ENNReal.continuous_sub_right b).comp
        ((hc ω k).comp (continuous_snd.fst.prodMk continuous_snd.snd)))
  · intro k p
    exact ((hm k (p.1, p.2.1)).sub_const a).max ((hm k (p.2.1, p.2.2)).sub_const b)
  · intro ω p k l hkl
    exact max_le_max (tsub_le_tsub_right (hmono ω _ hkl) a)
      (tsub_le_tsub_right (hmono ω _ hkl) b)

/-- All validity tests are Borel for increasing continuous envelopes. -/
theorem measurableSet_metricTests_of_continuous_approximants
    {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    (Fk : Ω → ℕ → Space d × Space d → ℝ≥0∞)
    (hc : ∀ ω k, Continuous (Fk ω k))
    (hm : ∀ k p, Measurable (fun ω => Fk ω k p))
    (hmono : ∀ ω p, Monotone (fun k => Fk ω k p)) :
    MeasurableSet {ω | MetricTests (fun p => ⨆ k, Fk ω k p)} := by
  have hmin : ∀ K : Set (Space d × Space d), IsCompact K →
      Measurable (fun ω => ⨅ p ∈ K, ⨆ k, Fk ω k p) := fun K hK =>
    measurable_compact_iInf_iSup hK Fk hc hm hmono
  have hdef : ∀ (Qx Qy Qz : RationalCube d) (a b : ℚ≥0),
      Measurable (fun ω => ⨅ p ∈ cubeTriples Qx Qy Qz,
        shortSideDefect (fun q => ⨆ k, Fk ω k q) a b p) := fun Qx Qy Qz a b =>
    measurable_shortSideDefect_compactMinimum Fk hc hm hmono
      (isCompact_cubeTriples Qx Qy Qz) a b
  change MeasurableSet ({ω | ∀ m : ℕ, 0 < m →
    0 < ⨅ p ∈ separatedPairs d m, ⨆ k, Fk ω k p} ∩
      {ω | TriangleTests (fun p => ⨆ k, Fk ω k p)})
  apply MeasurableSet.inter
  · simp only [ofPred_forall]
    exact MeasurableSet.iInter fun m => MeasurableSet.iInter fun _ =>
      measurableSet_lt measurable_const (hmin _ (isCompact_separatedPairs d m))
  · unfold TriangleTests
    simp only [ofPred_forall]
    apply MeasurableSet.iInter fun Qx => ?_
    apply MeasurableSet.iInter fun Qy => ?_
    apply MeasurableSet.iInter fun Qz => ?_
    apply MeasurableSet.iInter fun a => ?_
    apply MeasurableSet.iInter fun b => ?_
    apply MeasurableSet.iInter fun c => ?_
    have hconst : MeasurableSet {ω : Ω | a + b < c} := by
      by_cases h : a + b < c <;> simp [h]
    exact (hconst.inter
      ((measurableSet_lt measurable_const
        (hmin _ (Qx.isCompact_closedSet.prod Qz.isCompact_closedSet))).inter
        (measurableSet_le (hdef Qx Qy Qz a b) measurable_const))).compl

/-- The paper's explicit convention on arrays which fail a validity test. -/
def infiniteDiscrete {X : Type*} (p : X × X) : ℝ≥0∞ := by
  classical
  exact if p.1 = p.2 then 0 else ⊤

theorem isExtMetric_infiniteDiscrete (X : Type*) :
    SupercriticalLQGUniqueness.IsExtMetric (infiniteDiscrete (X := X)) := by
  refine ⟨fun x => by simp [infiniteDiscrete], ?_, ?_, ?_⟩
  · intro x y h
    by_contra hxy
    simpa [infiniteDiscrete, hxy] using h
  · intro x y
    by_cases h : x = y
    · subst y; rfl
    · simp [infiniteDiscrete, h, Ne.symm h]
  · intro x y z
    by_cases hxy : x = y
    · subst y; simp [infiniteDiscrete]
    · simp [infiniteDiscrete, hxy]

theorem lowerSemicontinuous_infiniteDiscrete
    (X : Type*) [TopologicalSpace X] [T2Space X] :
    LowerSemicontinuous (infiniteDiscrete (X := X)) := by
  rw [lowerSemicontinuous_iff_isOpen_preimage]
  intro r
  by_cases hr : r = ⊤
  · subst r; simp
  · have heq : infiniteDiscrete ⁻¹' Ioi r = {p : X × X | p.1 ≠ p.2} := by
      ext p
      by_cases hp : p.1 = p.2 <;> simp [infiniteDiscrete, hp, hr, lt_top_iff_ne_top]
    rw [heq]
    exact (isClosed_eq continuous_fst continuous_snd).isOpen_compl

/-- The fallback is an actual lsc separating extended metric. -/
def infiniteDiscreteMetric (X : Type*) [TopologicalSpace X] [T2Space X] : LSCMetric X :=
  ⟨infiniteDiscrete, isExtMetric_infiniteDiscrete X, lowerSemicontinuous_infiniteDiscrete X⟩

end PositiveQMetric.S12.Backward
