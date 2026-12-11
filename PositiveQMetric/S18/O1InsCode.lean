import PositiveQMetric.S18.O1InsLsc
import PositiveQMetric.S18.O1MeasChart

/-!
# O1-Ins, part 2: the insertion clause through speed-bounded codes is a Borel relation

The insertion clause of a certificate (`O1MeasIns`) asks, for each eligible contact pair `(x, y)`, for ports
`p, q` and three actual `E`-paths `x → p`, `y → q`, `p → q` with finite lengths, the tree length at most `L_T`, both
legs of weighted length at most `η₀`, the tree in `upperTube`, all three in `Ui` (`O1InsPair`). Quantified over
all eligible pairs, an existential over actual paths is in general not measurable. This file proves that the
pair relation is **Borel** in (metric, x, y) (an `F_σ`):

* `o1ins_code_of_path`: an actual path of finite length has a constant-speed code `I → B` (any `B` containing its
  trace) with the same ends, speed equal to its length and the **same weighted length** (length
  parametrization; `weightedLength_eq_lengthParam`);
* `o1ins_path_of_code`: conversely a `c`-speed code is an actual path of length `≤ c` with the same weighted
  length;
* `o1ins_pair_iff`: for an open `Ui` and an open `upperTube ∩ Ui` and a metric with continuous coordinate map,
  `O1InsPair cert E x y ↔ ∃ n, (E, (x, y)) ∈ o1insRel cert n`, where `o1insRel cert n` asks for three codes into
  the `n`-th compact exhaustion sets (`o1measExh`), speeds `n, n, L_T`, the two weighted bounds;
* `o1ins_isClosed_rel`: each `o1insRel cert n` is **closed** in `LSCMetric × (ℝ^d × ℝ^d)` (projection along the
  compact code space `(I → K)³` of a closed set; closedness of the weighted bounds is O1-Ins (1),
  `o1ins_isClosed_weightedSpeed`).
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory
open scoped ENNReal NNReal
open LQGMetric.MetricGeometry

namespace PositiveQMetric

open Assembly Interfaces HigherDimLQGMetric S17

local instance o1insLSCSC (d : ℕ) : SecondCountableTopology (LSCMetric (Space d)) :=
  TopologicalSpace.secondCountableTopology_induced _ _ _

/-! ## §1. The pair predicate -/

/-- **The insertion pair predicate**: the body of `O1MeasIns` at a contact pair `(x, y)`. -/
def O1InsPair {X : Type*} [MetricSpace X] (cert : WallCertificate X) (E : LSCMetric X) (x y : X) : Prop :=
  ∃ (p q : X) (left : Path (E.toExtMetric.pt x) (E.toExtMetric.pt p))
      (right : Path (E.toExtMetric.pt y) (E.toExtMetric.pt q))
      (tree : Path (E.toExtMetric.pt p) (E.toExtMetric.pt q)),
      pathLength left ≠ ∞ ∧ pathLength right ≠ ∞ ∧ pathLength tree ≤ ENNReal.ofReal cert.LT ∧
      HigherDimLQGMetric.pathWeightedLength (cert.weight ∘ E.toExtMetric.val) left ≤
        ENNReal.ofReal cert.η₀ ∧
      HigherDimLQGMetric.pathWeightedLength (cert.weight ∘ E.toExtMetric.val) right ≤
        ENNReal.ofReal cert.η₀ ∧
      (∀ t, E.toExtMetric.val (tree t) ∈ cert.upperTube) ∧
      (∀ t, E.toExtMetric.val (left t) ∈ cert.Ui) ∧ (∀ t, E.toExtMetric.val (right t) ∈ cert.Ui) ∧
      (∀ t, E.toExtMetric.val (tree t) ∈ cert.Ui)

/-- The insertion clause is the pair predicate on every contact pair. -/
theorem o1ins_ins_iff {X : Type*} [MetricSpace X] (cert : WallCertificate X) (E : LSCMetric X)
    (eX : Set (X × X)) : O1MeasIns cert E eX ↔ ∀ x y, (x, y) ∈ eX → O1InsPair cert E x y :=
  Iff.rfl

/-- **Insertion for some contact set containing the contacts of a family is insertion on the family itself**
(the clause is antitone in the contact set). -/
theorem o1ins_exists_iff {X : Type*} [MetricSpace X] (cert : WallCertificate X) (E : LSCMetric X)
    {ι : Type*} (el : ι → Prop) (f : ι → X × X) :
    (∃ eX : Set (X × X), O1MeasIns cert E eX ∧ ∀ i, el i → f i ∈ eX) ↔
      ∀ i, el i → O1InsPair cert E (f i).1 (f i).2 := by
  constructor
  · rintro ⟨eX, hins, hel⟩ i hi
    exact hins (f i).1 (f i).2 (hel i hi)
  · intro H
    refine ⟨{xy | ∃ i, el i ∧ f i = xy}, fun x y hxy => ?_, fun i hi => ⟨i, hi, rfl⟩⟩
    obtain ⟨i, hi, hfi⟩ := hxy
    have h := H i hi
    rw [hfi] at h
    exact h

/-- The weighted length (weight `w ∘ D.val`) of an actual path is the extended metric's weighted length of the
path read in ambient coordinates. -/
theorem o1ins_pathWeightedLength_eq {α : Type*} (D : ExtMetric α) (w : α → ℝ) {x y : α}
    (γ : Path (D.pt x) (D.pt y)) :
    HigherDimLQGMetric.pathWeightedLength (w ∘ D.val) γ =
      D.weightedLen w (fun τ => D.val (γ.extend τ)) 0 1 :=
  rfl

/-! ## §2. Paths and codes -/

section Codes

variable {X : Type*} [MetricSpace X]

omit [MetricSpace X] in
/-- **Codes of actual paths.** An actual path of finite length whose trace lies in `B` has a constant-speed code
`I → B` with the same ends, speed bounded by its length, and the same weighted length (any weight). -/
theorem o1ins_code_of_path (E : ExtMetric X) (w : X → ℝ) {x y : X} (γ : Path (E.pt x) (E.pt y))
    (hfin : pathLength γ ≠ ∞) {B : Set X} (hB : ∀ t, E.val (γ t) ∈ B) :
    ∃ P : unitInterval → B, (P 0 : X) = x ∧ (P 1 : X) = y ∧
      (∀ s t, E ((P s : X), (P t : X)) ≤ pathLength γ * edist s t) ∧
      E.weightedLen w (S17.unitPath P) 0 1 = HigherDimLQGMetric.pathWeightedLength (w ∘ E.val) γ := by
  set Q : ℝ → E.Space := ⇑γ.extend with hQdef
  have hQc : ContinuousOn Q (Icc 0 1) := γ.extend.continuous.continuousOn
  have hfin' : curveLength Q 0 1 ≠ ⊤ := hfin
  have hQS : MapsTo Q (Icc 0 1) {z : E.Space | E.val z ∈ B} := fun τ _ =>
    show E.val (γ (projIcc 0 1 zero_le_one τ)) ∈ B from hB _
  set L : ℝ := (curveLength Q 0 1).toReal with hL
  have hL0 : 0 ≤ L := ENNReal.toReal_nonneg
  obtain ⟨-, -, hR0, hRL, hRS⟩ := lengthParam_props zero_le_one hQc hfin' hQS
  have hRlip := lipschitzOnWith_lengthParam zero_le_one hQc hfin'
  set R := lengthParam Q 0 1 with hRdef
  have hmem : ∀ t : unitInterval, L * (t : ℝ) ∈ Icc 0 L := fun t =>
    ⟨mul_nonneg hL0 t.2.1, by nlinarith [t.2.1, t.2.2]⟩
  let P : unitInterval → B := fun t => ⟨E.val (R (L * t)), hRS (hmem t)⟩
  have hLeq : ENNReal.ofReal L = pathLength γ := by
    rw [hL, ENNReal.ofReal_toReal hfin']
    rfl
  refine ⟨P, ?_, ?_, ?_, ?_⟩
  · show E.val (R (L * ((0 : unitInterval) : ℝ))) = x
    rw [Set.Icc.coe_zero, mul_zero, hR0]
    show E.val (γ.extend 0) = x
    rw [Path.extend_zero]
    rfl
  · show E.val (R (L * ((1 : unitInterval) : ℝ))) = y
    rw [Set.Icc.coe_one, mul_one, hRL]
    show E.val (γ.extend 1) = y
    rw [Path.extend_one]
    rfl
  · intro s t
    show edist (R (L * (s : ℝ))) (R (L * (t : ℝ))) ≤ _
    calc edist (R (L * (s : ℝ))) (R (L * (t : ℝ))) ≤ (1 : ℝ≥0) * edist (L * (s : ℝ)) (L * t) :=
          hRlip (hmem s) (hmem t)
      _ = ENNReal.ofReal L * edist s t := by
          rw [ENNReal.coe_one, one_mul, edist_dist, edist_dist, Real.dist_eq, ← mul_sub,
            abs_mul, abs_of_nonneg hL0, ENNReal.ofReal_mul hL0]
          rfl
      _ = pathLength γ * edist s t := by rw [hLeq]
  · have heq : EqOn (E.pt ∘ S17.unitPath P) (fun s => R (0 + s * (L - 0))) (Icc 0 1) := by
      intro s hs
      show E.pt (E.val (R (L * ((projIcc (0 : ℝ) 1 zero_le_one s : unitInterval) : ℝ)))) =
        R (0 + s * (L - 0))
      rw [projIcc_of_mem _ hs]
      show R (L * s) = R (0 + s * (L - 0))
      congr 1
      ring
    calc E.weightedLen w (S17.unitPath P) 0 1 =
          HigherDimLQGMetric.weightedLength (w ∘ E.val) (E.pt ∘ S17.unitPath P) 0 1 := rfl
      _ = HigherDimLQGMetric.weightedLength (w ∘ E.val) (fun s => R (0 + s * (L - 0))) 0 1 :=
          HigherDimLQGMetric.weightedLength_congr heq
      _ = HigherDimLQGMetric.weightedLength (w ∘ E.val) R 0 L :=
          HigherDimLQGMetric.weightedLength_affine hL0
      _ = HigherDimLQGMetric.weightedLength (w ∘ E.val) Q 0 1 :=
          (HigherDimLQGMetric.weightedLength_eq_lengthParam zero_le_one hQc hfin').symm
      _ = HigherDimLQGMetric.pathWeightedLength (w ∘ E.val) γ := rfl

/-- **Actual paths of codes.** A `c`-speed code `I → K` from `x` to `y` is an actual path of length at most `c`,
with trace the code's values and the same weighted length (any weight). -/
theorem o1ins_path_of_code (E : ExtMetric X) {K : Set X} {c : ℝ≥0} (P : unitInterval → K)
    (hP : ∀ s t, E ((P s : X), (P t : X)) ≤ c * edist s t) {x y : X} (h0 : (P 0 : X) = x)
    (h1 : (P 1 : X) = y) :
    ∃ γ : Path (E.pt x) (E.pt y), (∀ t, E.val (γ t) = P t) ∧ pathLength γ ≤ c ∧
      ∀ w : X → ℝ, HigherDimLQGMetric.pathWeightedLength (w ∘ E.val) γ =
        E.weightedLen w (S17.unitPath P) 0 1 := by
  have hlip : LipschitzWith c (fun t : unitInterval => E.pt (P t : X)) := fun s t => hP s t
  let γ : Path (E.pt x) (E.pt y) :=
    { toFun := fun t => E.pt (P t : X)
      continuous_toFun := hlip.continuous
      source' := by
        show E.pt (P 0 : X) = E.pt x
        rw [h0]
      target' := by
        show E.pt (P 1 : X) = E.pt y
        rw [h1] }
  refine ⟨γ, fun t => rfl, ?_, fun w => rfl⟩
  exact S17.curveLength_unitPath_le E hP

end Codes

/-! ## §3. The code relation and its closedness -/

section Rel

variable {d : ℕ}

/-- The exhaustion sets increase. -/
theorem o1ins_exh_mono (B : Set (Space d)) {n m : ℕ} (hnm : n ≤ m) : o1measExh B n ⊆ o1measExh B m := by
  rintro x ⟨hx1, hx2⟩
  refine ⟨Metric.closedBall_subset_closedBall (by exact_mod_cast hnm) hx1, ?_⟩
  refine (Metric.ball_subset_ball ?_).trans hx2
  have h1 : (n : ℝ) + 1 ≤ (m : ℝ) + 1 := by exact_mod_cast Nat.add_le_add_right hnm 1
  exact one_div_le_one_div_of_le (by positivity) h1

/-- The metric parameter of the code relations. -/
abbrev o1insMet (d : ℕ) : LSCMetric (Space d) → ExtMetric (Space d) := fun M => M.toExtMetric

/-- **The insertion code relation at level `n`**: three codes into the `n`-th compact exhaustion sets of `Ui`
(legs) and `upperTube ∩ Ui` (tree), with the prescribed ends, speeds `n`, `n`, `L_T`, and both legs of weighted
length at most `η₀`. -/
def o1insRel (cert : WallCertificate (Space d)) (n : ℕ) : Set (LSCMetric (Space d) × (Space d × Space d)) :=
  {q | ∃ (Pl Pr : unitInterval → o1measExh cert.Ui n)
      (Pt : unitInterval → o1measExh (cert.upperTube ∩ cert.Ui) n),
    (Pl 0 : Space d) = q.2.1 ∧ (Pr 0 : Space d) = q.2.2 ∧ (Pt 0 : Space d) = Pl 1 ∧
      (Pt 1 : Space d) = Pr 1 ∧
    ((q.1, Pl) ∈ o1insSpeed (o1insMet d) (o1measExh cert.Ui n) (n : ℝ≥0) ∧
      q.1.toExtMetric.weightedLen cert.weight (S17.unitPath Pl) 0 1 ≤ ENNReal.ofReal cert.η₀) ∧
    ((q.1, Pr) ∈ o1insSpeed (o1insMet d) (o1measExh cert.Ui n) (n : ℝ≥0) ∧
      q.1.toExtMetric.weightedLen cert.weight (S17.unitPath Pr) 0 1 ≤ ENNReal.ofReal cert.η₀) ∧
    (q.1, Pt) ∈ o1insSpeed (o1insMet d) (o1measExh (cert.upperTube ∩ cert.Ui) n) cert.LT.toNNReal}

/-- The certificate weight `e^{-ξ f}` is continuous. -/
theorem o1ins_weight_continuous (cert : WallCertificate (Space d)) : Continuous cert.weight :=
  Real.continuous_exp.comp (continuous_const.mul cert.profile_continuous)

/-- **Each level of the insertion code relation is closed**: projection along the compact code space of a closed
set (ends, A.2's closed speed conditions, and the closed weighted bounds of O1-Ins (1)). -/
theorem o1ins_isClosed_rel (cert : WallCertificate (Space d)) (n : ℕ) : IsClosed (o1insRel cert n) := by
  set KU := o1measExh cert.Ui n with hKU
  set KT := o1measExh (cert.upperTube ∩ cert.Ui) n with hKT
  have hKUc : IsCompact KU := o1meas_isCompact_exh _ n
  have hKTc : IsCompact KT := o1meas_isCompact_exh _ n
  have : CompactSpace KU := isCompact_iff_compactSpace.mp hKUc
  have : CompactSpace KT := isCompact_iff_compactSpace.mp hKTc
  have hD : LowerSemicontinuous (fun p : LSCMetric (Space d) × (Space d × Space d) => o1insMet d p.1 p.2) :=
    S17.lowerSemicontinuous_lscMetric_eval
  have hw := o1ins_weight_continuous cert
  have hWU := o1ins_isClosed_weightedSpeed (o1insMet d) hD hw hKUc (n : ℝ≥0) (ENNReal.ofReal cert.η₀)
  have hST := o1ins_isClosed_speed (o1insMet d) hD KT cert.LT.toNNReal
  let A : Set ((LSCMetric (Space d) × (Space d × Space d)) ×
      (((unitInterval → KU) × (unitInterval → KU)) × (unitInterval → KT))) :=
    {w | (w.2.1.1 0 : Space d) = w.1.2.1 ∧ (w.2.1.2 0 : Space d) = w.1.2.2 ∧
      (w.2.2 0 : Space d) = w.2.1.1 1 ∧ (w.2.2 1 : Space d) = w.2.1.2 1 ∧
      (w.1.1, w.2.1.1) ∈ {q : LSCMetric (Space d) × (unitInterval → KU) |
        q ∈ o1insSpeed (o1insMet d) KU (n : ℝ≥0) ∧
          (o1insMet d q.1).weightedLen cert.weight (S17.unitPath q.2) 0 1 ≤ ENNReal.ofReal cert.η₀} ∧
      (w.1.1, w.2.1.2) ∈ {q : LSCMetric (Space d) × (unitInterval → KU) |
        q ∈ o1insSpeed (o1insMet d) KU (n : ℝ≥0) ∧
          (o1insMet d q.1).weightedLen cert.weight (S17.unitPath q.2) 0 1 ≤ ENNReal.ofReal cert.η₀} ∧
      (w.1.1, w.2.2) ∈ o1insSpeed (o1insMet d) KT cert.LT.toNNReal}
  have hA : IsClosed A := by
    refine (isClosed_eq (by fun_prop) (by fun_prop)).inter ((isClosed_eq (by fun_prop) (by fun_prop)).inter
      ((isClosed_eq (by fun_prop) (by fun_prop)).inter ((isClosed_eq (by fun_prop) (by fun_prop)).inter
        ((hWU.preimage (by fun_prop)).inter ((hWU.preimage (by fun_prop)).inter
          (hST.preimage (by fun_prop)))))))
  have e : o1insRel cert n = Prod.fst '' A := by
    ext q
    constructor
    · rintro ⟨Pl, Pr, Pt, h1, h2, h3, h4, h5, h6, h7⟩
      exact ⟨(q, ((Pl, Pr), Pt)), ⟨h1, h2, h3, h4, h5, h6, h7⟩, rfl⟩
    · rintro ⟨⟨q', ⟨⟨Pl, Pr⟩, Pt⟩⟩, ⟨h1, h2, h3, h4, h5, h6, h7⟩, rfl⟩
      exact ⟨Pl, Pr, Pt, h1, h2, h3, h4, h5, h6, h7⟩
  rw [e]
  exact isClosedMap_fst_of_compactSpace A hA

/-- **The insertion code relation (all levels) is Borel.** -/
theorem o1ins_measurableSet_rel (cert : WallCertificate (Space d)) :
    MeasurableSet (⋃ n : ℕ, o1insRel cert n) :=
  MeasurableSet.iUnion fun n => (o1ins_isClosed_rel cert n).measurableSet

/-- **The code form of the insertion pair predicate.** For an open insertion region `Ui`, an open
`upperTube ∩ Ui`, and a metric with continuous coordinate map, a contact pair satisfies the insertion clause iff it
lies in some level of the code relation. (`→` uses the continuity and the openness; `←` holds for every
certificate and metric.) -/
theorem o1ins_pair_iff (cert : WallCertificate (Space d)) (hUi : IsOpen cert.Ui)
    (hT : IsOpen (cert.upperTube ∩ cert.Ui)) (E : LSCMetric (Space d))
    (hval : Continuous E.toExtMetric.val) (x y : Space d) :
    O1InsPair cert E x y ↔ ∃ n : ℕ, (E, (x, y)) ∈ o1insRel cert n := by
  constructor
  · rintro ⟨p, q, left, right, tree, hl, hr, ht, hwl, hwr, htube, hlU, hrU, htU⟩
    -- compact traces
    have hCl : IsCompact (range fun t => E.toExtMetric.val (left t)) :=
      isCompact_range (hval.comp left.continuous)
    have hCr : IsCompact (range fun t => E.toExtMetric.val (right t)) :=
      isCompact_range (hval.comp right.continuous)
    have hCt : IsCompact (range fun t => E.toExtMetric.val (tree t)) :=
      isCompact_range (hval.comp tree.continuous)
    have hClU : (range fun t => E.toExtMetric.val (left t)) ∪ (range fun t => E.toExtMetric.val (right t))
        ⊆ cert.Ui := by
      rintro _ (⟨t, rfl⟩ | ⟨t, rfl⟩)
      · exact hlU t
      · exact hrU t
    have hCtT : (range fun t => E.toExtMetric.val (tree t)) ⊆ cert.upperTube ∩ cert.Ui := by
      rintro _ ⟨t, rfl⟩
      exact ⟨htube t, htU t⟩
    obtain ⟨n₁, hn₁⟩ := o1meas_exists_exh hUi (hCl.union hCr) hClU
    obtain ⟨n₂, hn₂⟩ := o1meas_exists_exh hT hCt hCtT
    obtain ⟨n₃, hn₃⟩ := exists_nat_ge ((pathLength left).toReal + (pathLength right).toReal)
    set n := max n₁ (max n₂ n₃) with hn
    have h1n : n₁ ≤ n := le_max_left _ _
    have h2n : n₂ ≤ n := (le_max_left _ _).trans (le_max_right _ _)
    have h3n : n₃ ≤ n := (le_max_right _ _).trans (le_max_right _ _)
    have hlenl : pathLength left ≤ ((n : ℝ≥0) : ℝ≥0∞) := by
      rw [← ENNReal.ofReal_toReal hl, ENNReal.coe_natCast, ← ENNReal.ofReal_natCast]
      refine ENNReal.ofReal_le_ofReal ?_
      have : (n₃ : ℝ) ≤ n := by exact_mod_cast h3n
      linarith [ENNReal.toReal_nonneg (a := pathLength right)]
    have hlenr : pathLength right ≤ ((n : ℝ≥0) : ℝ≥0∞) := by
      rw [← ENNReal.ofReal_toReal hr, ENNReal.coe_natCast, ← ENNReal.ofReal_natCast]
      refine ENNReal.ofReal_le_ofReal ?_
      have : (n₃ : ℝ) ≤ n := by exact_mod_cast h3n
      linarith [ENNReal.toReal_nonneg (a := pathLength left)]
    have hlent : pathLength tree ≤ ((cert.LT.toNNReal : ℝ≥0) : ℝ≥0∞) := ht
    have hBl : ∀ t, E.toExtMetric.val (left t) ∈ o1measExh cert.Ui n := fun t =>
      o1ins_exh_mono _ h1n (hn₁ (Or.inl ⟨t, rfl⟩))
    have hBr : ∀ t, E.toExtMetric.val (right t) ∈ o1measExh cert.Ui n := fun t =>
      o1ins_exh_mono _ h1n (hn₁ (Or.inr ⟨t, rfl⟩))
    have hBt : ∀ t, E.toExtMetric.val (tree t) ∈ o1measExh (cert.upperTube ∩ cert.Ui) n := fun t =>
      o1ins_exh_mono _ h2n (hn₂ ⟨t, rfl⟩)
    obtain ⟨Pl, hPl0, hPl1, hPls, hPlw⟩ := o1ins_code_of_path E.toExtMetric cert.weight left hl hBl
    obtain ⟨Pr, hPr0, hPr1, hPrs, hPrw⟩ := o1ins_code_of_path E.toExtMetric cert.weight right hr hBr
    obtain ⟨Pt, hPt0, hPt1, hPts, -⟩ :=
      o1ins_code_of_path E.toExtMetric cert.weight tree (ne_top_of_le_ne_top ENNReal.ofReal_ne_top ht) hBt
    refine ⟨n, Pl, Pr, Pt, hPl0, hPr0, hPt0.trans hPl1.symm, hPt1.trans hPr1.symm, ⟨fun s t => ?_, ?_⟩,
      ⟨fun s t => ?_, ?_⟩, fun s t => ?_⟩
    · exact (hPls s t).trans (mul_le_mul' hlenl le_rfl)
    · rw [hPlw]; exact hwl
    · exact (hPrs s t).trans (mul_le_mul' hlenr le_rfl)
    · rw [hPrw]; exact hwr
    · exact (hPts s t).trans (mul_le_mul' hlent le_rfl)
  · rintro ⟨n, Pl, Pr, Pt, h0l, h0r, h0t, h1t, ⟨hsl, hwl⟩, ⟨hsr, hwr⟩, hst⟩
    obtain ⟨left, hlv, hll, hlw⟩ := o1ins_path_of_code E.toExtMetric Pl hsl h0l rfl
    obtain ⟨right, hrv, hrl, hrw⟩ := o1ins_path_of_code E.toExtMetric Pr hsr h0r rfl
    obtain ⟨tree, htv, htl, -⟩ := o1ins_path_of_code E.toExtMetric Pt hst h0t h1t
    refine ⟨(Pl 1 : Space d), (Pr 1 : Space d), left, right, tree,
      ne_top_of_le_ne_top ENNReal.coe_ne_top hll, ne_top_of_le_ne_top ENNReal.coe_ne_top hrl, htl, ?_, ?_,
      fun t => ?_, fun t => ?_, fun t => ?_, fun t => ?_⟩
    · rw [hlw]; exact hwl
    · rw [hrw]; exact hwr
    · rw [htv]; exact (o1meas_exh_subset _ n (Pt t).2).1
    · rw [hlv]; exact o1meas_exh_subset _ n (Pl t).2
    · rw [hrv]; exact o1meas_exh_subset _ n (Pr t).2
    · rw [htv]; exact (o1meas_exh_subset _ n (Pt t).2).2

end Rel

end PositiveQMetric

#print axioms PositiveQMetric.o1ins_exists_iff
#print axioms PositiveQMetric.o1ins_code_of_path
#print axioms PositiveQMetric.o1ins_path_of_code
#print axioms PositiveQMetric.o1ins_isClosed_rel
#print axioms PositiveQMetric.o1ins_measurableSet_rel
#print axioms PositiveQMetric.o1ins_pair_iff
