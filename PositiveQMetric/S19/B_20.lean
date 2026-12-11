import PositiveQMetric.S19.B_Inputs
import HigherDimLQGMetric.Metric.Reparam
import Mathlib.MeasureTheory.Measure.Stieltjes
import Mathlib.Tactic

/-!
# SV-19.20: chronological arclength and the hybrid restoration ledger

The unnumbered bookkeeping paragraph after Lemma 13.37, paper pp. 88–89,
text lines 4683–4697. Lengths are the shared `ExtMetric.len`. Measures live
on the chronological real parameter, so a spatial self-intersection does
not identify or collapse times. Inserted paths need only finite E-length.
-/

noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal
open LQGMetric.MetricGeometry

namespace PositiveQMetric.S19

variable {X : Type*}

/-- The cumulative actual metric length, extended constantly beyond the
parameter interval. This is used only for a finite continuous metric curve. -/
def arcFunction (D : ExtMetric X) (P : ℝ → X) {a b : ℝ}
    (hP : D.IsCurve P a b) (hfin : D.len P a b < ∞) : StieltjesFunction ℝ where
  toFun t := variationOnFromTo (D.pt ∘ P) (Icc a b) a (projIcc a b hP.1 t)
  mono' := fun s t hst =>
    variationOnFromTo.monotoneOn
      (boundedVariationOn_of_curveLength_ne_top hfin.ne).locallyBoundedVariationOn
      (left_mem_Icc.mpr hP.1) (projIcc a b hP.1 s).2
      (projIcc a b hP.1 t).2 (monotone_projIcc hP.1 hst)
  right_continuous' _ :=
    ((HigherDimLQGMetric.continuousOn_variationOnFromTo hP.1 hP.2 hfin.ne).comp_continuous
      (continuous_subtype_val.comp continuous_projIcc)
      (fun u => (projIcc a b hP.1 u).2)).continuousAt.continuousWithinAt

theorem arcFunction_continuous (D : ExtMetric X) (P : ℝ → X) {a b : ℝ}
    (hP : D.IsCurve P a b) (hfin : D.len P a b < ∞) :
    Continuous (arcFunction D P hP hfin) :=
  (HigherDimLQGMetric.continuousOn_variationOnFromTo hP.1 hP.2 hfin.ne).comp_continuous
    (continuous_subtype_val.comp continuous_projIcc)
    (fun u => (projIcc a b hP.1 u).2)

theorem arcFunction_eq (D : ExtMetric X) (P : ℝ → X) {a b t : ℝ}
    (hP : D.IsCurve P a b) (hfin : D.len P a b < ∞) (ht : t ∈ Icc a b) :
    arcFunction D P hP hfin t = (D.len P a t).toReal := by
  change variationOnFromTo (D.pt ∘ P) (Icc a b) a (projIcc a b hP.1 t) = _
  rw [projIcc_of_mem hP.1 ht, variationOnFromTo.eq_of_le _ _ ht.1]
  rw [inter_eq_right.mpr (Icc_subset_Icc le_rfl ht.2)]
  rfl

/-- Actual metric arclength on the parameter interval. Restriction makes
its chronological support explicit; the endpoint masses are zero. -/
def arcMeasure (D : ExtMetric X) (P : ℝ → X) {a b : ℝ}
    (hP : D.IsCurve P a b) (hfin : D.len P a b < ∞) : Measure ℝ :=
  (arcFunction D P hP hfin).measure.restrict (Icc a b)

instance arcMeasure_noAtoms (D : ExtMetric X) (P : ℝ → X) {a b : ℝ}
    (hP : D.IsCurve P a b) (hfin : D.len P a b < ∞) :
    NullSingletonClass (arcMeasure D P hP hfin) := by
  have hna : NullSingletonClass (arcFunction D P hP hfin).measure := by
    constructor
    intro t
    rw [StieltjesFunction.measure_singleton,
      (arcFunction_continuous D P hP hfin).continuousAt.continuousWithinAt.leftLim_eq, sub_self,
      ENNReal.ofReal_zero]
  exact inferInstanceAs (NullSingletonClass ((arcFunction D P hP hfin).measure.restrict (Icc a b)))

theorem arcMeasure_Icc (D : ExtMetric X) (P : ℝ → X) {a b u v : ℝ}
    (hP : D.IsCurve P a b) (hfin : D.len P a b < ∞)
    (hau : a ≤ u) (huv : u ≤ v) (hvb : v ≤ b) :
    arcMeasure D P hP hfin (Icc u v) = D.len P u v := by
  have hlen : D.len P a u + D.len P u v = D.len P a v := D.len_add P hau huv
  have hvfin : D.len P a v < ∞ := by
    have hh := D.len_add P (hau.trans huv) hvb
    exact (le_add_right (le_refl (D.len P a v))).trans_lt (hh ▸ hfin)
  have hufin : D.len P a u < ∞ :=
    (le_add_right (le_refl (D.len P a u))).trans_lt (hlen ▸ hvfin)
  have huvfin : D.len P u v < ∞ :=
    (le_add_left (le_refl (D.len P u v))).trans_lt (hlen ▸ hvfin)
  rw [arcMeasure, Measure.restrict_apply measurableSet_Icc,
    inter_eq_left.mpr (Icc_subset_Icc hau hvb), StieltjesFunction.measure_Icc,
    (arcFunction_continuous D P hP hfin).continuousAt.continuousWithinAt.leftLim_eq,
    arcFunction_eq D P hP hfin ⟨hau.trans huv, hvb⟩,
    arcFunction_eq D P hP hfin ⟨hau, huv.trans hvb⟩]
  have ht : (D.len P a u).toReal + (D.len P u v).toReal = (D.len P a v).toReal := by
    rw [← ENNReal.toReal_add hufin.ne huvfin.ne, hlen]
  rw [show (D.len P a v).toReal - (D.len P a u).toReal = (D.len P u v).toReal by linarith]
  exact ENNReal.ofReal_toReal huvfin.ne

theorem arcMeasure_univ (D : ExtMetric X) (P : ℝ → X) {a b : ℝ}
    (hP : D.IsCurve P a b) (hfin : D.len P a b < ∞) :
    arcMeasure D P hP hfin univ = D.len P a b := by
  rw [← arcMeasure_Icc D P hP hfin le_rfl hP.1 le_rfl]
  simp only [arcMeasure, Measure.restrict_apply_univ, Measure.restrict_apply
    measurableSet_Icc, inter_self]

instance arcMeasure_finite (D : ExtMetric X) (P : ℝ → X) {a b : ℝ}
    (hP : D.IsCurve P a b) (hfin : D.len P a b < ∞) :
    IsFiniteMeasure (arcMeasure D P hP hfin) :=
  ⟨by rw [arcMeasure_univ]; exact hfin⟩

/-- A finite list of deletions acts on time, with endpoints retained.
Every such domain is a finite union of closed intervals (possibly points). -/
def retainedTimes (a b : ℝ) (deleted : List (ℝ × ℝ)) : Set ℝ :=
  Icc a b \ ⋃ J ∈ deleted, Ioo J.1 J.2

theorem retainedTimes_measurable (a b : ℝ) (deleted : List (ℝ × ℝ)) :
    MeasurableSet (retainedTimes a b deleted) := by
  exact measurableSet_Icc.diff (isOpen_biUnion (fun _ _ => isOpen_Ioo)).measurableSet

theorem retainedTimes_erase (a b u v : ℝ) (deleted : List (ℝ × ℝ)) :
    retainedTimes a b ((u, v) :: deleted) = retainedTimes a b deleted \ Ioo u v := by
  ext t
  simp only [retainedTimes, Set.mem_sdiff, mem_Icc, mem_iUnion, List.mem_cons,
    exists_prop]
  aesop

/-- The original competitor path, with exactly the source arclength
parametrization. No geodesic assumption is made. -/
structure OriginalPath (D : ExtMetric X) [TopologicalSpace X] where
  duration : ℝ
  duration_nonneg : 0 ≤ duration
  curve : ℝ → X
  metric_curve : D.IsCurve curve 0 duration
  continuous : ContinuousOn curve (Icc 0 duration)
  arclength : ∀ u v, 0 ≤ u → u ≤ v → v ≤ duration →
    D.len curve u v = ENNReal.ofReal (v - u)

/-- One insertion records a genuine E-rectifiable curve and its working
region. Later deletions restrict its chronological arclength measure. -/
structure Insertion (E : ExtMetric X) [TopologicalSpace X] where
  left : ℝ
  right : ℝ
  curve : ℝ → X
  metric_curve : E.IsCurve curve left right
  continuous : ContinuousOn curve (Icc left right)
  finite_length : E.len curve left right < ∞
  region : Set X
  confined : MapsTo curve (Icc left right) region
  deleted : List (ℝ × ℝ)

namespace Insertion

variable [TopologicalSpace X] {E : ExtMetric X}

def live (p : Insertion E) : Set ℝ := retainedTimes p.left p.right p.deleted

def cost (p : Insertion E) : Measure ℝ :=
  (arcMeasure E p.curve p.metric_curve p.finite_length).restrict p.live

instance (p : Insertion E) : IsFiniteMeasure p.cost := by
  dsimp [cost]
  infer_instance

instance (p : Insertion E) : NullSingletonClass p.cost := by
  dsimp [cost]
  infer_instance

def erase (p : Insertion E) (a b : ℝ) : Insertion E :=
  { p with deleted := (a, b) :: p.deleted }

theorem live_erase (p : Insertion E) (a b : ℝ) :
    (p.erase a b).live = p.live \ Ioo a b := retainedTimes_erase _ _ _ _ _

theorem cost_erase (p : Insertion E) (a b : ℝ) :
    (p.erase a b).cost = p.cost.restrict (Ioo a b)ᶜ := by
  simp only [cost, live_erase, sdiff_eq, Measure.restrict_restrict
    measurableSet_Ioo.compl, inter_comm]
  rfl

end Insertion

/-- Finite E-cost, counting each retained chronological traversal. -/
def insertionCost [TopologicalSpace X] {E : ExtMetric X} : List (Insertion E) → Measure ℝ
  | [] => 0
  | p :: ps => p.cost + insertionCost ps

instance insertionCost_finite [TopologicalSpace X] {E : ExtMetric X}
    (ps : List (Insertion E)) : IsFiniteMeasure (insertionCost ps) := by
  induction ps with
  | nil => exact inferInstanceAs (IsFiniteMeasure (0 : Measure ℝ))
  | cons p ps ih =>
      have := ih
      exact inferInstanceAs (IsFiniteMeasure (p.cost + insertionCost ps))

instance insertionCost_noAtoms [TopologicalSpace X] {E : ExtMetric X}
    (ps : List (Insertion E)) : NullSingletonClass (insertionCost ps) := by
  induction ps with
  | nil => exact ⟨fun _ => rfl⟩
  | cons p ps ih =>
      have := ih
      exact ⟨fun t => by simp [insertionCost]⟩

theorem insertionCost_erase [TopologicalSpace X] {E : ExtMetric X}
    (ps : List (Insertion E)) (a b : ℝ) :
    insertionCost (ps.map (fun p => p.erase a b)) =
      (insertionCost ps).restrict (Ioo a b)ᶜ := by
  induction ps with
  | nil => simp [insertionCost]
  | cons p ps ih => simp [insertionCost, Insertion.cost_erase, ih, Measure.restrict_add]

theorem insertionCost_append [TopologicalSpace X] {E : ExtMetric X}
    (ps qs : List (Insertion E)) :
    insertionCost (ps ++ qs) = insertionCost ps + insertionCost qs := by
  induction ps with
  | nil => simp [insertionCost]
  | cons p ps ih => simp [insertionCost, ih, add_assoc]

/-- Finite labelled concatenation data on the *current* curve. Each live
piece is a finite union of time intervals obtained by finitely many cuts.
Countable overlaps allow shared endpoints and have zero arclength mass.
The actual global curve and the agreements, rather than an original-path
deletion ledger, determine its present contacts. -/
structure HybridCurve [TopologicalSpace X] {D : ExtMetric X}
    (O : OriginalPath D) (E : ExtMetric X) where
  curve : ℝ → X
  continuous : ContinuousOn curve (Icc 0 O.duration)
  original_deleted : List (ℝ × ℝ)
  insertions : List (Insertion E)
  original_eq : EqOn curve O.curve (retainedTimes 0 O.duration original_deleted)
  insertion_eq : ∀ p ∈ insertions, EqOn curve p.curve p.live
  insertion_bounds : ∀ p ∈ insertions, 0 ≤ p.left ∧ p.right ≤ O.duration
  covers : ∀ t ∈ Icc (0 : ℝ) O.duration,
    t ∈ retainedTimes 0 O.duration original_deleted ∨ ∃ p ∈ insertions, t ∈ p.live
  original_overlap : ∀ p ∈ insertions,
    (retainedTimes 0 O.duration original_deleted ∩ p.live).Countable
  insertion_overlap : insertions.Pairwise (fun p r => (p.live ∩ r.live).Countable)
  regions_disjoint : insertions.Pairwise (fun p r => Disjoint p.region r.region)

namespace HybridCurve

variable [TopologicalSpace X] {D E : ExtMetric X} {O : OriginalPath D}

def initial (O : OriginalPath D) (E : ExtMetric X) : HybridCurve O E where
  curve := O.curve
  continuous := O.continuous
  original_deleted := []
  insertions := []
  original_eq := fun _ _ => rfl
  insertion_eq := by simp
  insertion_bounds := by simp
  covers := by intro t ht; exact Or.inl (by simpa [retainedTimes] using ht)
  original_overlap := by simp
  insertion_overlap := .nil
  regions_disjoint := .nil

def originalTime (h : HybridCurve O E) : Measure ℝ :=
  volume.restrict (retainedTimes 0 O.duration h.original_deleted)

def canonicalCost (h : HybridCurve O E) : Measure ℝ := insertionCost h.insertions

instance (h : HybridCurve O E) : IsFiniteMeasure h.originalTime := by
  apply isFiniteMeasure_of_le (μ := volume.restrict (Icc (0 : ℝ) O.duration))
  exact Measure.restrict_mono (fun _ ht => ht.1) le_rfl

instance (h : HybridCurve O E) : NullSingletonClass h.originalTime := by
  dsimp [originalTime]
  infer_instance

instance (h : HybridCurve O E) : IsFiniteMeasure h.canonicalCost :=
  insertionCost_finite h.insertions

instance (h : HybridCurve O E) : NullSingletonClass h.canonicalCost :=
  insertionCost_noAtoms h.insertions

/-- The source's chronological measure: original D time plus E cost/c. -/
def chronology (h : HybridCurve O E) (c : ℝ) : Measure ℝ :=
  h.originalTime + (ENNReal.ofReal c)⁻¹ • h.canonicalCost

instance chronology_finite (h : HybridCurve O E) (c : ℝ) [hc : Fact (0 < c)] :
    IsFiniteMeasure (h.chronology c) := by
  have he : (ENNReal.ofReal c)⁻¹ ≠ ∞ :=
    ENNReal.inv_ne_top.mpr ((ENNReal.ofReal_pos.mpr hc.out).ne')
  have : IsFiniteMeasure ((ENNReal.ofReal c)⁻¹ • h.canonicalCost) :=
    h.canonicalCost.smul_finite he
  exact inferInstanceAs (IsFiniteMeasure
    (h.originalTime + (ENNReal.ofReal c)⁻¹ • h.canonicalCost))

instance chronology_noAtoms (h : HybridCurve O E) (c : ℝ) :
    NullSingletonClass (h.chronology c) := by
  constructor
  intro t
  simp [chronology, Measure.add_apply, Measure.smul_apply]

/-- The comparison ledger is literal retained original time times C, plus
retained actual E cost; no D length of an insertion occurs in it. -/
def ledger (h : HybridCurve O E) (C : ℝ) : ℝ :=
  C * (h.originalTime univ).toReal + (h.canonicalCost univ).toReal

def Fresh (h : HybridCurve O E) (U : Set X) : Prop :=
  ∀ p ∈ h.insertions, Disjoint p.region U

theorem fresh_original (h : HybridCurve O E) {U : Set X} (hf : h.Fresh U)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) O.duration) (hU : h.curve t ∈ U) :
    t ∈ retainedTimes 0 O.duration h.original_deleted ∧ h.curve t = O.curve t := by
  have horig : t ∈ retainedTimes 0 O.duration h.original_deleted := by
    rcases h.covers t ht with ho | ⟨p, hp, hl⟩
    · exact ho
    · have hin : h.curve t ∈ p.region := by
        rw [h.insertion_eq p hp hl]
        exact p.confined hl.1
      exact False.elim (Set.disjoint_left.mp (hf p hp) hin hU)
  exact ⟨horig, h.original_eq horig⟩

/-- Replace precisely the selected interval of the current curve. -/
def spliceCurve (P γ : ℝ → X) (a b : ℝ) : ℝ → X :=
  (Icc a b).piecewise γ P

omit [TopologicalSpace X] in
theorem spliceCurve_on {P γ : ℝ → X} {a b : ℝ} :
    EqOn (spliceCurve P γ a b) γ (Icc a b) := by
  intro t ht
  exact Set.piecewise_eq_of_mem _ _ _ ht

omit [TopologicalSpace X] in
theorem spliceCurve_off {P γ : ℝ → X} {a b : ℝ}
    (ha : γ a = P a) (hb : γ b = P b) :
    EqOn (spliceCurve P γ a b) P (Ioo a b)ᶜ := by
  intro t ht
  by_cases hi : t ∈ Icc a b
  · rw [spliceCurve_on hi]
    have he : t = a ∨ t = b := by
      simp only [mem_compl_iff, mem_Ioo, not_and_or, not_lt] at ht
      rcases ht with ht | ht
      · exact Or.inl (le_antisymm ht hi.1)
      · exact Or.inr (le_antisymm hi.2 ht)
    rcases he with rfl | rfl
    · exact ha
    · exact hb
  · exact Set.piecewise_eq_of_notMem _ _ _ hi

theorem spliceCurve_continuous {P γ : ℝ → X} {a b T : ℝ}
    (hab : a ≤ b) (hP : ContinuousOn P (Icc (0 : ℝ) T))
    (hγ : ContinuousOn γ (Icc a b)) (ha : γ a = P a) (hb : γ b = P b) :
    ContinuousOn (spliceCurve P γ a b) (Icc 0 T) := by
  apply ContinuousOn.piecewise
  · intro t ht
    rw [frontier_Icc hab] at ht
    rcases ht.2 with rfl | rfl
    · exact ha
    · exact hb
  · rw [IsClosed.closure_eq isClosed_Icc]
    exact hγ.mono inter_subset_right
  · exact hP.mono inter_subset_left

/-- Update the finite concatenation and every retained time domain. Old
measures are restricted, and the new path is inserted on the current
contact interval. Shared endpoint times remain harmless null sets. -/
def splice (h : HybridCurve O E) {a b : ℝ} (ha : 0 ≤ a) (hab : a < b)
    (hb : b ≤ O.duration) (γ : ℝ → X) (hγ : E.IsCurve γ a b)
    (hγcont : ContinuousOn γ (Icc a b)) (hγfin : E.len γ a b < ∞)
    (hγa : γ a = h.curve a) (hγb : γ b = h.curve b)
    (U : Set X) (hγU : MapsTo γ (Icc a b) U) (hf : h.Fresh U) : HybridCurve O E := by
  let p : Insertion E := ⟨a, b, γ, hγ, hγcont, hγfin, U, hγU, []⟩
  let ps := h.insertions.map (fun p => p.erase a b)
  have hpLive : p.live = Icc a b := by simp [p, Insertion.live, retainedTimes]
  have hnew_overlap (S : Set ℝ) : ((S \ Ioo a b) ∩ p.live).Countable := by
    apply (Set.to_countable ({a, b} : Set ℝ)).mono
    intro t ht
    rw [hpLive] at ht
    simp only [mem_insert_iff, mem_singleton_iff]
    have h1 := ht.1.2
    simp only [mem_Ioo, not_and_or, not_lt] at h1
    rcases h1 with h1 | h1
    · exact Or.inl (le_antisymm h1 ht.2.1)
    · exact Or.inr (le_antisymm ht.2.2 h1)
  refine {
    curve := spliceCurve h.curve γ a b
    continuous := spliceCurve_continuous hab.le h.continuous hγcont hγa hγb
    original_deleted := (a, b) :: h.original_deleted
    insertions := ps ++ [p]
    original_eq := ?_
    insertion_eq := ?_
    insertion_bounds := ?_
    covers := ?_
    original_overlap := ?_
    insertion_overlap := ?_
    regions_disjoint := ?_ }
  · rw [retainedTimes_erase]
    intro t ht
    exact (spliceCurve_off hγa hγb ht.2).trans (h.original_eq ht.1)
  · intro r hr t ht
    rcases List.mem_append.mp hr with hr | hr
    · obtain ⟨old, hold, heq⟩ := (List.mem_map (f := fun p : Insertion E => p.erase a b)).mp hr
      subst r
      rw [Insertion.live_erase] at ht
      exact (spliceCurve_off hγa hγb ht.2).trans (h.insertion_eq old hold ht.1)
    · have hrp : r = p := by simpa using hr
      subst r
      exact spliceCurve_on (hpLive ▸ ht)
  · intro r hr
    rcases List.mem_append.mp hr with hr | hr
    · obtain ⟨old, hold, heq⟩ := (List.mem_map (f := fun p : Insertion E => p.erase a b)).mp hr
      subst r
      exact h.insertion_bounds old hold
    · have hrp : r = p := by simpa using hr
      subst r
      exact ⟨ha, hb⟩
  · intro t ht
    by_cases habt : t ∈ Ioo a b
    · exact Or.inr ⟨p, List.mem_append_right _ (by simp), hpLive ▸ ⟨habt.1.le, habt.2.le⟩⟩
    · rcases h.covers t ht with ho | ⟨r, hr, hl⟩
      · exact Or.inl (retainedTimes_erase _ _ _ _ _ ▸ ⟨ho, habt⟩)
      · refine Or.inr ⟨r.erase a b, List.mem_append_left _ (List.mem_map.mpr ⟨r, hr, rfl⟩), ?_⟩
        rw [Insertion.live_erase]
        exact ⟨hl, habt⟩
  · intro r hr
    rw [retainedTimes_erase]
    rcases List.mem_append.mp hr with hr | hr
    · obtain ⟨old, hold, heq⟩ := (List.mem_map (f := fun p : Insertion E => p.erase a b)).mp hr
      subst r
      rw [Insertion.live_erase]
      exact (h.original_overlap old hold).mono (show (retainedTimes 0 O.duration h.original_deleted \ Ioo a b) ∩
          (old.live \ Ioo a b) ⊆ retainedTimes 0 O.duration h.original_deleted ∩ old.live from
        fun t ht => ⟨ht.1.1, ht.2.1⟩)
    · have hrp : r = p := by simpa using hr
      subst r
      exact hnew_overlap _
  · rw [List.pairwise_append]
    refine ⟨?_, by simp, ?_⟩
    · apply h.insertion_overlap.map (fun r : Insertion E => r.erase a b)
      intro r r' hh
      rw [Insertion.live_erase, Insertion.live_erase]
      exact hh.mono (show (r.live \ Ioo a b) ∩ (r'.live \ Ioo a b) ⊆ r.live ∩ r'.live from
        fun t ht => ⟨ht.1.1, ht.2.1⟩)
    · intro r hr r' hr'
      have hrp : r' = p := by simpa using hr'
      subst r'
      obtain ⟨old, hold, heq⟩ := (List.mem_map (f := fun p : Insertion E => p.erase a b)).mp hr
      subst r
      rw [Insertion.live_erase]
      exact hnew_overlap _
  · rw [List.pairwise_append]
    refine ⟨?_, by simp, ?_⟩
    · exact h.regions_disjoint.map (fun r : Insertion E => r.erase a b) (fun _ _ hh => hh)
    · intro r hr r' hr'
      have hrp : r' = p := by simpa using hr'
      subst r'
      obtain ⟨old, hold, heq⟩ := (List.mem_map (f := fun p : Insertion E => p.erase a b)).mp hr
      subst r
      exact hf old hold

/-- The original-time measure is unchanged off the deleted interval. -/
theorem splice_originalTime (h : HybridCurve O E) {a b : ℝ}
    (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ O.duration)
    (γ : ℝ → X) (hγ : E.IsCurve γ a b) (hγcont : ContinuousOn γ (Icc a b))
    (hγfin : E.len γ a b < ∞) (hγa : γ a = h.curve a) (hγb : γ b = h.curve b)
    (U : Set X) (hγU : MapsTo γ (Icc a b) U) (hf : h.Fresh U) :
    (h.splice ha hab hb γ hγ hγcont hγfin hγa hγb U hγU hf).originalTime =
      h.originalTime.restrict (Ioo a b)ᶜ := by
  change volume.restrict (retainedTimes 0 O.duration ((a, b) :: h.original_deleted)) = _
  rw [retainedTimes_erase]
  simp only [originalTime, sdiff_eq, Measure.restrict_restrict measurableSet_Ioo.compl,
    inter_comm]

/-- Previous inserted costs are retained exactly outside the current
deletion; the new inserted cost is precisely the new curve's E arclength. -/
theorem splice_canonicalCost (h : HybridCurve O E) {a b : ℝ}
    (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ O.duration)
    (γ : ℝ → X) (hγ : E.IsCurve γ a b) (hγcont : ContinuousOn γ (Icc a b))
    (hγfin : E.len γ a b < ∞) (hγa : γ a = h.curve a) (hγb : γ b = h.curve b)
    (U : Set X) (hγU : MapsTo γ (Icc a b) U) (hf : h.Fresh U) :
    (h.splice ha hab hb γ hγ hγcont hγfin hγa hγb U hγU hf).canonicalCost =
      h.canonicalCost.restrict (Ioo a b)ᶜ + arcMeasure E γ hγ hγfin := by
  change insertionCost (h.insertions.map (fun p => p.erase a b) ++
    [⟨a, b, γ, hγ, hγcont, hγfin, U, hγU, []⟩]) = _
  rw [insertionCost_append, insertionCost_erase]
  simp only [insertionCost, add_zero, canonicalCost]
  congr 1
  simp [Insertion.cost, Insertion.live, retainedTimes, arcMeasure,
    Measure.restrict_restrict measurableSet_Icc]

theorem chronology_mass (h : HybridCurve O E) {c : ℝ} (hc : 0 < c) (J : Set ℝ) :
    (h.chronology c J).toReal =
      (h.originalTime J).toReal + (h.canonicalCost J).toReal / c := by
  have hcn : ENNReal.ofReal c ≠ 0 := (ENNReal.ofReal_pos.mpr hc).ne'
  rw [chronology, Measure.add_apply, Measure.smul_apply, smul_eq_mul,
    ENNReal.toReal_add (measure_ne_top _ _)
      (ENNReal.mul_ne_top (ENNReal.inv_ne_top.mpr hcn) (measure_ne_top _ _)),
    ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_ofReal hc.le]
  ring

theorem finite_mass_partition (μ : Measure ℝ) [IsFiniteMeasure μ] {J : Set ℝ}
    (hJ : MeasurableSet J) :
    (μ univ).toReal = (μ J).toReal + (μ Jᶜ).toReal := by
  rw [← measure_add_measure_compl hJ, ENNReal.toReal_add
    (measure_ne_top _ _) (measure_ne_top _ _)]

/-- Exact cancellation of previously inserted cost, before using the
restoration budget. The swallowed cost `e` is actual retained E length. -/
theorem splice_ledger (h : HybridCurve O E) {a b : ℝ}
    (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ O.duration)
    (γ : ℝ → X) (hγ : E.IsCurve γ a b) (hγcont : ContinuousOn γ (Icc a b))
    (hγfin : E.len γ a b < ∞) (hγa : γ a = h.curve a) (hγb : γ b = h.curve b)
    (U : Set X) (hγU : MapsTo γ (Icc a b) U) (hf : h.Fresh U) (C : ℝ) :
    (h.splice ha hab hb γ hγ hγcont hγfin hγa hγb U hγU hf).ledger C =
      h.ledger C - C * (h.originalTime (Ioo a b)).toReal -
        (h.canonicalCost (Ioo a b)).toReal + (E.len γ a b).toReal := by
  have ho := finite_mass_partition h.originalTime (J := Ioo a b) measurableSet_Ioo
  have he := finite_mass_partition h.canonicalCost (J := Ioo a b) measurableSet_Ioo
  rw [ledger, splice_originalTime, splice_canonicalCost,
    Measure.restrict_apply_univ, Measure.add_apply,
    ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _),
    Measure.restrict_apply_univ, arcMeasure_univ, ledger]
  rw [ho, he]
  ring

/-- On an untouched arm in a fresh region the constructed measure is
exactly original D arclength, including both contact times. -/
theorem fresh_arm (h : HybridCurve O E) {U : Set X} (hf : h.Fresh U)
    {u v : ℝ} (hu : 0 ≤ u) (huv : u ≤ v) (hv : v ≤ O.duration)
    (hU : MapsTo h.curve (Icc u v) U) (c : ℝ) :
    D.IsCurve h.curve u v ∧
      D.len h.curve u v = ENNReal.ofReal (v - u) ∧
      h.chronology c (Icc u v) = D.len h.curve u v := by
  have horig (t : ℝ) (ht : t ∈ Icc u v) :=
    h.fresh_original hf ⟨hu.trans ht.1, ht.2.trans hv⟩ (hU ht)
  have hsame : EqOn h.curve O.curve (Icc u v) := fun t ht => (horig t ht).2
  have hlen : D.len h.curve u v = ENNReal.ofReal (v - u) := by
    calc
      D.len h.curve u v = D.len O.curve u v :=
        curveLength_congr (fun t ht => congrArg D.pt (hsame ht))
      _ = _ := O.arclength u v hu huv hv
  refine ⟨⟨huv, (O.metric_curve.2.mono (Icc_subset_Icc hu hv)).congr
    (fun t ht => congrArg D.pt (hsame ht))⟩, hlen, ?_⟩
  have ho : h.originalTime (Icc u v) = volume (Icc u v) :=
    Measure.restrict_eq_self _ (fun t ht => (horig t ht).1)
  have he : h.canonicalCost (Icc u v) = 0 := by
    have hzero : ∀ p ∈ h.insertions, p.cost (Icc u v) = 0 := by
      intro p hp
      rw [Insertion.cost, Measure.restrict_apply measurableSet_Icc]
      have hi : Icc u v ∩ p.live = ∅ := by
        apply Set.eq_empty_iff_forall_notMem.mpr
        intro t ht
        have hr : h.curve t ∈ p.region := by
          rw [h.insertion_eq p hp ht.2]
          exact p.confined ht.2.1
        exact Set.disjoint_left.mp (hf p hp) hr (hU ht.1)
      rw [hi, measure_empty]
    suffices hh : ∀ ps : List (Insertion E), (∀ p ∈ ps, p.cost (Icc u v) = 0) →
        insertionCost ps (Icc u v) = 0 from hh h.insertions hzero
    intro ps hh
    induction ps with
    | nil => rfl
    | cons p ps ih =>
        rw [insertionCost, Measure.add_apply, hh p (by simp), zero_add]
        exact ih (fun r hr => hh r (by simp [hr]))
  rw [chronology, Measure.add_apply, Measure.smul_apply, ho, he, smul_zero, add_zero,
    hlen, Real.volume_Icc]

/-- Actual selected contacts and replacement curve on the current hybrid.
The restoration cost bounds are proved below, not fields of this object. -/
structure Restoration (h : HybridCurve O E) (U support : Set X) where
  left : ℝ
  right : ℝ
  left_nonneg : 0 ≤ left
  ordered : left < right
  right_le : right ≤ O.duration
  connector : ℝ → X
  metric_curve : E.IsCurve connector left right
  continuous : ContinuousOn connector (Icc left right)
  finite_length : E.len connector left right < ∞
  match_left : connector left = h.curve left
  match_right : connector right = h.curve right
  inside : MapsTo connector (Icc left right) U
  avoids : ∀ t ∈ Icc left right, connector t ∉ support
  covers_visits : ∀ t ∈ Icc (0 : ℝ) O.duration,
    h.curve t ∈ support → t ∈ Icc left right

namespace Restoration

variable {h : HybridCurve O E} {U support : Set X}

def apply (r : Restoration h U support) (hf : h.Fresh U) : HybridCurve O E :=
  h.splice r.left_nonneg r.ordered r.right_le r.connector r.metric_curve r.continuous
    r.finite_length r.match_left r.match_right U r.inside hf

/-- The swallowed original time. -/
def swallowedTime (r : Restoration h U support) : ℝ :=
  (h.originalTime (Ioo r.left r.right)).toReal

/-- The swallowed retained cost of previous canonical insertions. -/
def swallowedCost (r : Restoration h U support) : ℝ :=
  (h.canonicalCost (Ioo r.left r.right)).toReal

theorem removes_visits (r : Restoration h U support) (hf : h.Fresh U) :
    ∀ t ∈ Icc (0 : ℝ) O.duration, (r.apply hf).curve t ∉ support := by
  intro t ht hs
  change spliceCurve h.curve r.connector r.left r.right t ∈ support at hs
  by_cases hi : t ∈ Icc r.left r.right
  · rw [spliceCurve_on (P := h.curve) (γ := r.connector) hi] at hs
    exact r.avoids t hi hs
  · have he : spliceCurve h.curve r.connector r.left r.right t = h.curve t :=
      Set.piecewise_eq_of_notMem _ _ _ hi
    exact hi (r.covers_visits t ht (he ▸ hs))

theorem ledger_eq (r : Restoration h U support) (hf : h.Fresh U) (C : ℝ) :
    (r.apply hf).ledger C = h.ledger C - C * r.swallowedTime - r.swallowedCost +
      (E.len r.connector r.left r.right).toReal :=
  h.splice_ledger r.left_nonneg r.ordered r.right_le r.connector r.metric_curve
    r.continuous r.finite_length r.match_left r.match_right U r.inside hf C

end Restoration

/-- SV-19.20: the full hybrid restoration ledger, conditional only on the
explicit earlier-step restoration input. It produces the actual replacement
curve, preserves the finite chronological invariant, removes all support
visits, and retains the precise saving `-(C-c)t`. -/
theorem hybrid_restoration_ledger (h : HybridCurve O E) {U support : Set X}
    (hf : h.Fresh U) {c C q H s : ℝ} (hc : 0 < c) (hcC : c < C)
    (hq : q < 1) (hH : 0 ≤ H) (hs : 0 < s)
    (hinput : SV19_19RestorationInput E h.curve (h.chronology c)
      O.duration c q H s U support) :
    ∃ r : Restoration h U support,
      (E.len r.connector r.left r.right).toReal ≤
        c * r.swallowedTime + r.swallowedCost + (1 + (1 - q) * H) * s ∧
      (r.apply hf).ledger C ≤ h.ledger C - (C - c) * r.swallowedTime +
        (1 + (1 - q) * H) * s ∧
      (r.apply hf).ledger C ≤ h.ledger C + (1 + (1 - q) * H) * s ∧
      (∀ t ∈ Icc (0 : ℝ) O.duration, (r.apply hf).curve t ∉ support) ∧
      EqOn (r.apply hf).curve h.curve (Ioo r.left r.right)ᶜ := by
  have : Fact (0 < c) := ⟨hc⟩
  obtain ⟨a, b, ha, hab, hb, hcover, γ, hcont, hγ, hγa, hγb, hU, hcost⟩ := hinput
  have hμ : h.chronology c (Icc a b) ≠ ∞ := measure_ne_top _ _
  have hbound : ENNReal.ofReal c * h.chronology c (Icc a b) +
      ENNReal.ofReal ((1 + (1 - q) * H) * s) < ∞ :=
    ENNReal.add_lt_top.mpr ⟨ENNReal.mul_lt_top ENNReal.ofReal_lt_top (lt_top_iff_ne_top.mpr hμ),
      ENNReal.ofReal_lt_top⟩
  have hfin : E.len γ a b < ∞ := hcost.trans_lt hbound
  let r : Restoration h U support := ⟨a, b, ha, hab, hb, γ, hγ, hcont, hfin,
    hγa, hγb, fun t ht => (hU ht).1, fun t ht => (hU ht).2, hcover⟩
  have hδ : 0 ≤ (1 + (1 - q) * H) * s :=
    mul_nonneg (by positivity) hs.le
  have hreal := (ENNReal.toReal_le_toReal hfin.ne hbound.ne).mpr hcost
  rw [ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hμ)
      ENNReal.ofReal_ne_top, ENNReal.toReal_mul, ENNReal.toReal_ofReal hc.le,
    ENNReal.toReal_ofReal hδ, chronology_mass h hc] at hreal
  have hi_o : h.originalTime (Icc a b) = h.originalTime (Ioo a b) :=
    (measure_congr Ioo_ae_eq_Icc).symm
  have hi_e : h.canonicalCost (Icc a b) = h.canonicalCost (Ioo a b) :=
    (measure_congr Ioo_ae_eq_Icc).symm
  rw [hi_o, hi_e] at hreal
  have hr : (E.len r.connector r.left r.right).toReal ≤
      c * r.swallowedTime + r.swallowedCost + (1 + (1 - q) * H) * s := by
    change (E.len γ a b).toReal ≤ _
    dsimp [Restoration.swallowedTime, Restoration.swallowedCost, r]
    convert hreal using 1
    field_simp
  refine ⟨r, hr, ?_, ?_, r.removes_visits hf, ?_⟩
  · rw [r.ledger_eq hf C]
    linarith [hr]
  · rw [r.ledger_eq hf C]
    have ht : 0 ≤ r.swallowedTime := ENNReal.toReal_nonneg
    nlinarith [hr]
  · exact spliceCurve_off r.match_left r.match_right

end HybridCurve

#print axioms arcMeasure_Icc
#print axioms HybridCurve.splice
#print axioms HybridCurve.fresh_arm
#print axioms HybridCurve.splice_ledger
#print axioms HybridCurve.hybrid_restoration_ledger

end PositiveQMetric.S19
