import ReflectedWalk.SojournRegularity
import ReflectedWalk.MarkovProperty
import ReflectedWalk.ExistenceStrongMarkov

/-!
# Lemma 3.11 of Gwynne–Sung (arXiv:2506.18827, p. 26) for an arbitrary process satisfying the
printed properties (i)–(vi): it is false — the justification for completing property (ii)

> **Lemma 3.11.** Almost surely, the following is true for each finite set of vertices `A ⊂ VG`.
> 1. For each `t > 0`, the set `X⁻¹(A) ∩ [0,t)` is a finite union of left-closed, right-open
>    intervals on which `X` is constant.
> 2. For each `t > 0` such that `X_t = ∞`, there exists `ε > 0` such that `X_s ∉ A` for each
>    `s ∈ [t−ε, t]`.

The paper states the lemma for "the continuous time random walk on `G` reflected off of `∞` as
in Theorem 1.6", i.e. for the process it constructs, and for that process it is proved in
`RightContinuityAtInfty.lean` (deterministically, from the index-set structure).  The
uniqueness half of Theorem 1.6 needs it — in the right-hand form `RightContinuousAtInfty`,
which follows from Assertion 1 (§1) — for an **arbitrary** process family satisfying the
properties of Theorem 1.6, because the uniqueness argument applies Lemma 3.10 to such a family,
and Lemma 3.10 (`StrongMarkov.lean`) needs the paths to be right continuous into `VG ∪ {∞}`.

**This file proves that the printed properties (i)–(vi) do not imply it** (`not_hR`, §7): for
every countably infinite connected `G` and every energy minimiser there is a process family
satisfying (i)–(vi) exactly as printed — the class `IsReflectedWalkWeak` of §0, which is
`IsReflectedWalk` without its `RightContinuousAtInfty` conjunct — which is not right continuous
at `∞`, and for which Assertion 1 of Lemma 3.11 fails (the visit set of a vertex contains a
left-open interval).

**Consequence for the statement of Theorem 1.6.**  Before the repair recorded in
`Theorem16Statement.lean`, `IsReflectedWalk` *was* `IsReflectedWalkWeak`, and the capstone
`theorem16` carried Lemma 3.11 for an arbitrary member of that class as a hypothesis `hR`;
`not_hR` shows that hypothesis to be false, so the capstone as then routed was vacuous, and the
paper's Lemma 3.11 does not hold for the class cut out by the printed clauses.  The approved
repair completes property (ii): the printed (ii) constrains the path only at times where
`X_t ∈ VG`, and right continuity into the state space `VG ∪ {∞}` additionally requires
`RightContinuousAtInfty` at the times where `X_t = ∞`.  `IsReflectedWalk` now carries that
clause (`IsReflectedWalk.weak` is the forgetful direction), and this file is the proof that the
clause is not redundant: `IsReflectedWalkWeak` is strictly larger than `IsReflectedWalk`
(`not_forall_isReflectedWalkWeak_isReflectedWalk`).

## The counterexample

Take any family `X` satisfying (i)–(vi) and a measurable random time `m` which is
* **atomless**: `m ≠ t` a.s. for every fixed `t`;
* **after the first exit**: `exitTime X z < m` a.s. under `P_z`;
* **the start of a sojourn at a vertex already visited**: a.s. `X_m = y` with `X = y` on
  `[m, m + δ)`, and `X_s = y` for some `s < m`.

Set `X'_t := X_t` for `t ≠ m` and `X'_m := ∞` (`killAt`, §5).  Then `X'` satisfies the printed
(i)–(vi) (`isReflectedWalkWeak_killFamily`, §6):
* (i), (iv) and the path-space law are statements about finitely many *fixed* times, at which
  `X' = X` a.s. (§4, the π-system argument on vertex cylinders);
* (ii) says nothing at times where the process is at `∞`, and at every other time the right
  constancy interval of `X` can be cut at `m`;
* (iii) sees only the first exit and the position there, both before `m`;
* (vi) sees only the first hit of a finite `A` and the position there: if `y ∈ A` the first hit
  is before `m`, if `y ∉ A` the hitting set is unchanged;
* (v) survives, since a single time is changed.

But `X'_m = ∞` and `X' = y` on `(m, m + δ)`, so `RightContinuousAtInfty` fails at `m`
(`not_rightContinuousAtInfty_killAt`), and `(m, m + δ)` is a left-open component of the visit
set of `y`, so Assertion 1 fails as well.  Such an `m` exists on the constructed process: the
start of the first return sojourn to the starting vertex (§7; `m` is atomless because the path
is not locally constant there, by property (i) at fixed times).

## Where the paper's argument uses more than (i)–(vi)

The proof of Lemma 3.11 (p. 27) defines `τ_k(x)` as "the smallest `s ≥ σ_{k-1}(x)` for which
`X_s = x`" and applies Lemma 3.10 on `{X_{τ_k(x)} = x}` to get i.i.d. exponential sojourn
lengths.  For the killed process and `x = y`, the infimum `τ_1(y) = m` is **not attained**:
`X'_m = ∞`, the event `{X'_{τ_1} = y}` is empty, and the "sojourn" `[τ_1, σ_1)` has length `0`.
Attainment of these infima is exactly the left-closedness asserted by Assertion 1, so for an
arbitrary process the argument presupposes its conclusion.  Removing `RightContinuousAtInfty`
from the hypotheses of Lemma 3.10 would not help: the lemma is being applied at a time where
the process is not at a vertex.  The same defect appears in Step 1 of the uniqueness proof
(p. 25: "by Property (iii) and the strong Markov property, necessarily `X̃_{tⁿ_{j+1}} ∈ B₁Gₙ`"
is false for the killed process).

## What is *not* refuted

* **Uniqueness in law.**  The killed family has the same path-space laws as the original
  (`map_trajectory_eq_of_ae_eq`), so the conclusion of Theorem 1.6 is untouched; what fails is
  the proof for pathological members of the printed class (i)–(vi).  A path-regularity clause
  beyond the printed (i)–(vi) — `RightContinuousAtInfty` itself, i.e. right continuity into the
  one-point compactification `VG ∪ {∞}` — restores the paper's argument; it is not implied by
  the printed (i)–(vi), and `IsReflectedWalk` now carries it as the `∞`-side of (ii).
* **`PathAlmostEverywhereDefined`** (`SojournRegularity.lean`): the killed process still spends
  Lebesgue-null time at `∞`, so that clause is not refuted here; its status for an arbitrary
  process remains open, but it does not rescue Step 1, which needs the full clause.

## Contents

* §0 `IsReflectedWalkWeak`, the class cut out by the printed clauses, and `IsReflectedWalk.weak`.
* §1 Assertion 1 ⟹ `RightContinuousAtInfty` (`rightContinuousAtInfty_of_visitSetIcoDecomp`):
  the attribution of the clause inside Lemma 3.11.
* §2 What (iii) says pathwise about the first sojourn.
* §3 Vertex cylinders on an arbitrary index type (π-system, generation).
* §4 Transfer of the path-space law and of property (iv) along a fixed-time modification.
* §5 `killAt`: (i), (ii), (iii), (v), (vi) survive the kill; `RightContinuousAtInfty` does not.
* §6 `killFamily` and `isReflectedWalkWeak_killFamily`.
* §7 The counterexample on the constructed process:
  `exists_isReflectedWalkWeak_not_rightContinuousAtInfty`, `not_hR` and
  `not_forall_isReflectedWalkWeak_isReflectedWalk`.

There is no `sorry` and no axiom in this file.
-/

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped NNReal ENNReal

universe u

namespace ReflectedWalk

/-! ## 0.  The class cut out by the printed clauses

`IsReflectedWalkWeak` is `IsReflectedWalk` as it read before the repair of property (ii): the
conjunction of `X_0 = z` and the printed properties (i)–(vi), without the `∞`-side
`RightContinuousAtInfty` of (ii).  §5–§7 are stated for this class, which is the class the
refutation is about; `IsReflectedWalk.weak` embeds the repaired class into it. -/

/-- `𝓧` satisfies `X_0 = z` and the printed properties (i)–(vi) of Theorem 1.6 under every
`P z`, property (iv) referring to the family's own laws — i.e. `IsReflectedWalk` **without** its
`RightContinuousAtInfty` conjunct.  This is the class the counterexample of this file lives in;
it is *not* the class Theorem 1.6 is stated for (`IsReflectedWalk`, which contains the clause).
Conjunct order: `X_0 = z`, (i), (ii), (iii), (iv), (v), (vi). -/
def IsReflectedWalkWeak {V : Type u} (G : ConductanceGraph V) (w : V → ℝ)
    (hmin : G.EnergyMinimizer) (𝓧 : ProcessFamily V) : Prop :=
  ∀ z : V,
    (∀ᵐ ω ∂𝓧.P z, 𝓧.X 0 ω = some z) ∧
    Theorem16.AlmostEverywhereDefined (𝓧.P z) 𝓧.X ∧
    Theorem16.RightContinuous (𝓧.P z) 𝓧.X ∧
    Theorem16.ExponentialFirstStep G w z (𝓧.P z) 𝓧.X ∧
    Theorem16.MarkovProperty 𝓧.law (𝓧.P z) 𝓧.X ∧
    Theorem16.Recurrent z (𝓧.P z) 𝓧.X ∧
    Theorem16.HarmonicHitting G hmin z (𝓧.P z) 𝓧.X

/-- The repaired class is contained in the printed one: forget the `RightContinuousAtInfty`
conjunct. -/
theorem IsReflectedWalk.weak {V : Type u} {G : ConductanceGraph V} {w : V → ℝ}
    {hmin : G.EnergyMinimizer} {𝓧 : ProcessFamily V} (h : IsReflectedWalk G w hmin 𝓧) :
    IsReflectedWalkWeak G w hmin 𝓧 :=
  fun z => ⟨(h z).1, (h z).2.1, (h z).2.2.1, (h z).2.2.2.2.1, (h z).2.2.2.2.2.1,
    (h z).2.2.2.2.2.2.1, (h z).2.2.2.2.2.2.2⟩

namespace Theorem16

variable {V : Type u} {Ω : Type u} [mΩ : MeasurableSpace Ω]
variable {X : ℝ≥0 → Ω → Option V} {P : Measure Ω}

/-! ## 1.  The deterministic core: Assertion 1 implies right continuity at `∞`

Assertion 1 of Lemma 3.11 says that for each finite `A ⊆ VG` and each horizon `t`, the visit
set `X⁻¹(A) ∩ [0,t)` is a finite union of left-closed right-open intervals on which `X` is
constant.  A finite union of left-closed right-open intervals misses a right neighbourhood of
each point of its complement, and that is exactly `RightContinuousAtInfty`.  This settles the
attribution: `RightContinuousAtInfty` is the **right**-sided statement and follows from Assertion 1, not from the
left-sided Assertion 2. -/

/-- A finite union of left-closed right-open intervals misses a right neighbourhood
`(t, t + ε)` of every point `t` of its complement. -/
lemma exists_Ioo_disjoint_iUnion_Ico {n : ℕ} (a b : Fin n → ℝ≥0) {t : ℝ≥0}
    (ht : t ∉ ⋃ i, Set.Ico (a i) (b i)) :
    ∃ ε : ℝ≥0, 0 < ε ∧ ∀ s ∈ Set.Ioo t (t + ε), s ∉ ⋃ i, Set.Ico (a i) (b i) := by
  classical
  simp only [Set.mem_iUnion, Set.mem_Ico, not_exists, not_and, not_lt] at ht
  set J : Finset (Fin n) := Finset.univ.filter (fun i => t < a i) with hJ
  set ε : ℝ≥0 := if h : J.Nonempty then J.inf' h (fun i => a i - t) else 1 with hε
  have hεpos : 0 < ε := by
    rw [hε]
    split_ifs with h
    · rw [Finset.lt_inf'_iff]
      intro i hi
      have : t < a i := by
        rw [hJ, Finset.mem_filter] at hi
        exact hi.2
      exact tsub_pos_of_lt this
    · exact one_pos
  have hεle : ∀ i ∈ J, ε ≤ a i - t := by
    intro i hi
    rw [hε]
    split_ifs with h
    · exact Finset.inf'_le _ hi
    · exact absurd ⟨i, hi⟩ h
  refine ⟨ε, hεpos, fun s hs => ?_⟩
  simp only [Set.mem_iUnion, Set.mem_Ico, not_exists, not_and, not_lt]
  intro i hai
  by_cases hta : t < a i
  · -- then `s < a i`, contradicting `a i ≤ s`
    exfalso
    have hiJ : i ∈ J := by rw [hJ, Finset.mem_filter]; exact ⟨Finset.mem_univ i, hta⟩
    have hεle' : ε ≤ a i - t := hεle i hiJ
    have : s < a i := by
      have h1 : s < t + ε := hs.2
      have h2 : t + (a i - t) = a i := add_tsub_cancel_of_le hta.le
      calc s < t + ε := h1
        _ ≤ t + (a i - t) := by gcongr
        _ = a i := h2
    exact absurd hai (not_le.2 this)
  · -- then `b i ≤ t < s`
    have hbt : b i ≤ t := ht i (not_lt.1 hta)
    exact le_trans hbt hs.1.le

/-- **Assertion 1 of Lemma 3.11**, pathwise and in the weakest form that implies `RightContinuousAtInfty`: for
every finite set of vertices `A` and every horizon `t`, the visit set
`{s < t : X_s ∈ A}` is a finite union of left-closed right-open intervals.

The paper's Assertion 1 adds that `X` is constant on each of those intervals; that extra
clause is not used below, so the implication proved here is the strongest one available. -/
def VisitSetIcoDecomp (X : ℝ≥0 → Ω → Option V) (ω : Ω) : Prop :=
  ∀ (A : Finset V) (t : ℝ≥0), ∃ (n : ℕ) (a b : Fin n → ℝ≥0),
    {s : ℝ≥0 | s < t ∧ X s ω ∈ Option.some '' (A : Set V)} = ⋃ i, Set.Ico (a i) (b i)

omit mΩ in
/-- **Assertion 1 of Lemma 3.11 gives `RightContinuousAtInfty`** — the `∞`-side of (ii) in
`IsReflectedWalk`, formerly the hypothesis `hR` of `theorem16`.  This is the correct attribution
of the clause inside Lemma 3.11: it is Assertion 1 (the
decomposition of the visit set into finitely many left-closed right-open intervals on a compact
time window), not the left-sided Assertion 2, that produces the right-sided clause.

Pointwise at one outcome, so no measure theory enters. -/
theorem rightContinuousAtInfty_of_visitSetIcoDecomp_at {ω : Ω} (h : VisitSetIcoDecomp X ω)
    (t : ℝ≥0) (ht : X t ω = none) (y : V) :
    ∃ ε : ℝ≥0, 0 < ε ∧ ∀ s ∈ Set.Ioo t (t + ε), X s ω ≠ some y := by
  obtain ⟨n, a, b, hdecomp⟩ := h {y} (t + 1)
  have htmem : t ∉ ⋃ i, Set.Ico (a i) (b i) := by
    rw [← hdecomp]
    simp only [Set.mem_ofPred_eq, not_and]
    intro _
    rw [ht]
    simp
  obtain ⟨ε, hε, hεdisj⟩ := exists_Ioo_disjoint_iUnion_Ico a b htmem
  refine ⟨min ε 1, lt_min hε one_pos, fun s hs hsy => ?_⟩
  have hs1 : s < t + 1 := lt_of_lt_of_le hs.2 (by gcongr; exact min_le_right _ _)
  have hmem : s ∈ {s : ℝ≥0 | s < t + 1 ∧ X s ω ∈ Option.some '' (({y} : Finset V) : Set V)} := by
    refine ⟨hs1, ?_⟩
    exact ⟨y, by simp, hsy.symm⟩
  rw [hdecomp] at hmem
  exact hεdisj s ⟨hs.1, lt_of_lt_of_le hs.2 (by gcongr; exact min_le_left _ _)⟩ hmem

/-- `RightContinuousAtInfty` from Assertion 1, almost surely. -/
theorem rightContinuousAtInfty_of_visitSetIcoDecomp
    (h : ∀ᵐ ω ∂P, VisitSetIcoDecomp X ω) : RightContinuousAtInfty P X := by
  filter_upwards [h] with ω hω
  exact fun t ht y => rightContinuousAtInfty_of_visitSetIcoDecomp_at hω t ht y

/-! ## 2.  What property (iii) says pathwise about the first sojourn

Property (iii) is the only one of (i)–(vi) that carries *pathwise* information, and it carries
it only about the initial sojourn: by the very definition of `exitTime` as an infimum, the
process sits at `z` at every time before `exitTime`. -/

omit mΩ in
/-- **Before the first exit, the process is at its starting vertex** — pointwise, from the
definition of `exitTime` as an infimum.  No hypothesis at all. -/
lemma eq_start_of_lt_exitTime {z : V} {ω : Ω} {s : ℝ≥0}
    (h : (s : WithTop ℝ≥0) < exitTime X z ω) : X s ω = some z := by
  have h' := notMem_of_lt_hittingAfter (u := X) (s := {v : Option V | v ≠ some z}) (n := 0)
    (ω := ω) h (by simp : (0:ℝ≥0) ≤ s)
  simpa using h'

omit mΩ in
/-- The first exit time is at most any time at which the process is not at `z`. -/
lemma exitTime_le_of_ne {z : V} {ω : Ω} {s : ℝ≥0} (h : X s ω ≠ some z) :
    exitTime X z ω ≤ (s : WithTop ℝ≥0) :=
  hittingAfter_le_of_mem (u := X) (s := {v : Option V | v ≠ some z})
    (by simp : (0:ℝ≥0) ≤ s) h

/-! ## 3.  Vertex cylinders on an arbitrary path space

`StrongMarkov.lean` provides the vertex cylinders of `Trajectory V = ℝ≥0 → Option V`.  Property
(iv) also involves the *past* space `Set.Iic t → Option V`, so the same π-system is needed for an
arbitrary index type.  These are verbatim generalisations of
`StrongMarkov.vertexCylinder`–`StrongMarkov.generateFrom_vertexCylinders`. -/

/-- The cylinder `{f : f(i) = g(i) ∈ VG for all i ∈ I}` in the path space `ι → VG ∪ {∞}`. -/
def piVertexCylinder {ι : Type*} (I : Finset ι) (g : ι → V) : Set (ι → Option V) :=
  {f | ∀ i ∈ I, f i = some (g i)}

/-- The family of all vertex cylinders of `ι → VG ∪ {∞}`. -/
def piVertexCylinders (ι : Type*) (V : Type u) : Set (Set (ι → Option V)) :=
  {B | ∃ (I : Finset ι) (g : ι → V), B = piVertexCylinder I g}

lemma measurableSet_piVertexCylinder {ι : Type*} (I : Finset ι) (g : ι → V) :
    MeasurableSet (piVertexCylinder I g) := by
  have h : piVertexCylinder I g = ⋂ i ∈ I, (fun f : ι → Option V => f i) ⁻¹' {some (g i)} := by
    ext f; simp [piVertexCylinder]
  rw [h]
  exact MeasurableSet.biInter I.countable_toSet fun i _ =>
    measurable_pi_apply i (measurableSet_option _)

lemma univ_mem_piVertexCylinders {ι : Type*} (x : V) :
    (Set.univ : Set (ι → Option V)) ∈ piVertexCylinders ι V :=
  ⟨∅, fun _ => x, by ext f; simp [piVertexCylinder]⟩

lemma isPiSystem_piVertexCylinders {ι : Type*} : IsPiSystem (piVertexCylinders ι V) := by
  classical
  rintro _ ⟨I, g, rfl⟩ _ ⟨I', g', rfl⟩ ⟨f₀, hf₀, hf₀'⟩
  refine ⟨I ∪ I', fun i => if i ∈ I then g i else g' i, ?_⟩
  ext f
  simp only [piVertexCylinder, mem_inter_iff, mem_ofPred_eq, Finset.mem_union]
  constructor
  · rintro ⟨h, h'⟩ i hi
    by_cases hiI : i ∈ I
    · simp [hiI, h i hiI]
    · simp [hiI, h' i (hi.resolve_left hiI)]
  · intro h
    refine ⟨fun i hi => ?_, fun i hi => ?_⟩
    · simpa [hi] using h i (Or.inl hi)
    · have hf := h i (Or.inr hi)
      by_cases hiI : i ∈ I
      · have e : some (g i) = some (g' i) := (hf₀ i hiI).symm.trans (hf₀' i hi)
        simpa [hiI, Option.some_inj.1 e] using hf
      · simpa [hiI] using hf

lemma generateFrom_piVertexCylinders {ι : Type*} [Countable V] :
    MeasurableSpace.generateFrom (piVertexCylinders ι V) =
      (MeasurableSpace.pi : MeasurableSpace (ι → Option V)) := by
  refine le_antisymm
    (MeasurableSpace.generateFrom_le fun B ⟨I, g, hB⟩ =>
      hB ▸ measurableSet_piVertexCylinder I g) ?_
  show (⨆ i : ι, MeasurableSpace.comap (fun f : ι → Option V => f i)
    (⊤ : MeasurableSpace (Option V))) ≤ _
  refine iSup_le fun i => MeasurableSpace.comap_le_iff_le_map.2 fun s _ => ?_
  show MeasurableSet[MeasurableSpace.generateFrom (piVertexCylinders ι V)]
    ((fun f : ι → Option V => f i) ⁻¹' s)
  have hsingle : ∀ y : V, MeasurableSet[MeasurableSpace.generateFrom (piVertexCylinders ι V)]
      ((fun f : ι → Option V => f i) ⁻¹' {some y}) := fun y =>
    MeasurableSpace.measurableSet_generateFrom
      ⟨{i}, fun _ => y, by ext f; simp [piVertexCylinder]⟩
  have hs : (fun f : ι → Option V => f i) ⁻¹' s =
      ⋃ a ∈ s, (fun f : ι → Option V => f i) ⁻¹' {a} := by ext f; simp
  rw [hs]
  refine MeasurableSet.biUnion s.to_countable fun a _ => ?_
  cases a with
  | none =>
    have h : (fun f : ι → Option V => f i) ⁻¹' {none} =
        (⋃ y : V, (fun f : ι → Option V => f i) ⁻¹' {some y})ᶜ := by
      ext f
      simp only [mem_preimage, mem_singleton_iff, mem_compl_iff, mem_iUnion, not_exists]
      cases f i <;> simp
    rw [h]
    exact (MeasurableSet.iUnion hsingle).compl
  | some y => exact hsingle y

/-- Every finite measure on `ι → VG ∪ {∞}` has the trivial finite spanning family inside the
vertex cylinders (the constant family `univ`). -/
def finiteSpanningSetsIn_piVertexCylinders {ι : Type*} (x : V)
    (ν : Measure (ι → Option V)) [IsFiniteMeasure ν] :
    ν.FiniteSpanningSetsIn (piVertexCylinders ι V) where
  set := fun _ => Set.univ
  set_mem := fun _ => univ_mem_piVertexCylinders x
  finite := fun _ => measure_lt_top ν _
  spanning := Set.eq_univ_of_univ_subset
    (Set.subset_iUnion (fun _ : ℕ => (Set.univ : Set (ι → Option V))) 0)

/-! ## 4.  Transfer of the law and of property (iv) along a fixed-time modification

A process `Y` on a possibly larger sample space which agrees, almost surely and **at each fixed
time**, with `X` read through a measure-preserving map `φ` has the same law on path space and
inherits property (iv).  Both facts are the usual π-system argument on the vertex cylinders: every
set involved is determined by finitely many times, and at finitely many times the two processes
agree almost surely. -/

variable {Ω' : Type u} [mΩ' : MeasurableSpace Ω']

omit mΩ in
/-- Simultaneous almost-sure agreement at the finitely many times of a `Finset`. -/
lemma ae_forall_mem_eq_of_ae_eq {P' : Measure Ω'} {Y : ℝ≥0 → Ω' → Option V} {φ : Ω' → Ω}
    (hmod : ∀ s, ∀ᵐ p ∂P', Y s p = X s (φ p)) (T : Finset ℝ≥0) :
    ∀ᵐ p ∂P', ∀ u ∈ (T : Set ℝ≥0), Y u p = X u (φ p) :=
  (ae_ball_iff T.countable_toSet).2 fun u _ => hmod u

/-- The event prescribing the values of `X` at the finitely many times `σ i`, `i ∈ I`. -/
lemma measurableSet_timeConstraint {ι : Type*} (hX : ∀ s, Measurable (X s)) (I : Finset ι)
    (σ : ι → ℝ≥0) (c : ι → Option V) :
    MeasurableSet {ω | ∀ i ∈ I, X (σ i) ω = c i} := by
  have h : {ω | ∀ i ∈ I, X (σ i) ω = c i} = ⋂ i ∈ I, X (σ i) ⁻¹' {c i} := by
    ext ω; simp
  rw [h]
  exact MeasurableSet.biInter I.countable_toSet fun i _ => hX (σ i) (measurableSet_option _)

/-- Two time constraints and one value prescription at `t`. -/
lemma measurableSet_twoConstraints {ι κ : Type*} (hX : ∀ s, Measurable (X s)) (I : Finset ι)
    (σ : ι → ℝ≥0) (c : ι → Option V) (J : Finset κ) (τ : κ → ℝ≥0) (d : κ → Option V)
    (t : ℝ≥0) (x : V) :
    MeasurableSet {ω | (∀ i ∈ I, X (σ i) ω = c i) ∧ (∀ j ∈ J, X (τ j) ω = d j) ∧
      X t ω = some x} := by
  have h1 := measurableSet_timeConstraint hX I σ c
  have h2 := measurableSet_timeConstraint hX J τ d
  have h3 : MeasurableSet (X t ⁻¹' {some x}) := hX t (measurableSet_option _)
  exact h1.inter (h2.inter h3)

/-- One time constraint and one value prescription at `t`. -/
lemma measurableSet_oneConstraint {ι : Type*} (hX : ∀ s, Measurable (X s)) (I : Finset ι)
    (σ : ι → ℝ≥0) (c : ι → Option V) (t : ℝ≥0) (x : V) :
    MeasurableSet {ω | (∀ i ∈ I, X (σ i) ω = c i) ∧ X t ω = some x} := by
  have h1 := measurableSet_timeConstraint hX I σ c
  have h3 : MeasurableSet (X t ⁻¹' {some x}) := hX t (measurableSet_option _)
  exact h1.inter h3

/-- **Equal laws on path space.**  A fixed-time modification has the same law as the process. -/
theorem map_trajectory_eq_of_ae_eq [Countable V] [Nonempty V]
    {P' : Measure Ω'} [IsFiniteMeasure P'] {Y : ℝ≥0 → Ω' → Option V}
    (hY : ∀ s, Measurable (Y s)) (hX : ∀ s, Measurable (X s))
    {φ : Ω' → Ω} (hφ : Measurable φ) (hpush : P'.map φ = P)
    (hmod : ∀ s, ∀ᵐ p ∂P', Y s p = X s (φ p)) :
    P'.map (fun p => (fun s => Y s p : Trajectory V)) =
      P.map (fun ω => (fun s => X s ω : Trajectory V)) := by
  classical
  have hmY : Measurable (fun p => (fun s => Y s p : Trajectory V)) := measurable_pi_iff.2 hY
  have hmX : Measurable (fun ω => (fun s => X s ω : Trajectory V)) := measurable_pi_iff.2 hX
  have hPfin : IsFiniteMeasure P := by rw [← hpush]; infer_instance
  have key : ∀ B ∈ piVertexCylinders ℝ≥0 V,
      (P'.map (fun p => (fun s => Y s p : Trajectory V))) B =
        (P.map (fun ω => (fun s => X s ω : Trajectory V))) B := by
    rintro _ ⟨I, g, rfl⟩
    rw [Measure.map_apply hmY (measurableSet_piVertexCylinder I g),
      Measure.map_apply hmX (measurableSet_piVertexCylinder I g)]
    have hpreX : (fun ω => (fun s => X s ω : Trajectory V)) ⁻¹' piVertexCylinder I g =
        {ω | ∀ i ∈ I, X i ω = some (g i)} := rfl
    have hpreY : (fun p => (fun s => Y s p : Trajectory V)) ⁻¹' piVertexCylinder I g =
        {p | ∀ i ∈ I, Y i p = some (g i)} := rfl
    rw [hpreX, hpreY, ← hpush, Measure.map_apply hφ
      (measurableSet_timeConstraint hX I (fun i => i) (fun i => some (g i)))]
    refine measure_congr (Filter.eventuallyEqSet_iff.2 ?_)
    filter_upwards [ae_forall_mem_eq_of_ae_eq (X := X) hmod I] with p hp
    simp only [mem_ofPred_eq, mem_preimage]
    exact ⟨fun hq i hi => (hp i hi).symm.trans (hq i hi),
      fun hq i hi => (hp i hi).trans (hq i hi)⟩
  exact ext_of_generate_finite (piVertexCylinders ℝ≥0 V)
    (generateFrom_piVertexCylinders (ι := ℝ≥0) (V := V)).symm isPiSystem_piVertexCylinders
    key (key _ (univ_mem_piVertexCylinders (Classical.arbitrary V)))

/-- **Property (iv) transfers to a fixed-time modification.**  The family of laws `μ` is
unchanged; `map_trajectory_eq_of_ae_eq` says that it is also the family of laws of `Y`. -/
theorem markovProperty_of_ae_eq [Countable V] [Nonempty V]
    {P' : Measure Ω'} [IsFiniteMeasure P'] {Y : ℝ≥0 → Ω' → Option V}
    (hY : ∀ s, Measurable (Y s)) (hX : ∀ s, Measurable (X s))
    {φ : Ω' → Ω} (hφ : Measurable φ) (hpush : P'.map φ = P)
    (hmod : ∀ s, ∀ᵐ p ∂P', Y s p = X s (φ p))
    {μ : V → Measure (Trajectory V)} [∀ x, IsFiniteMeasure (μ x)]
    (hM : MarkovProperty μ P X) : MarkovProperty μ P' Y := by
  classical
  intro t x
  have hPfin : IsFiniteMeasure P := by rw [← hpush]; infer_instance
  have hpastY : Measurable (pastPath Y t) := measurable_pi_iff.2 fun s => hY s
  have hshiftY : Measurable (shiftedPath Y t) := measurable_pi_iff.2 fun s => hY (s + t)
  have hpastX : Measurable (pastPath X t) := measurable_pi_iff.2 fun s => hX s
  have hshiftX : Measurable (shiftedPath X t) := measurable_pi_iff.2 fun s => hX (s + t)
  have hEY : MeasurableSet {p : Ω' | Y t p = some x} := by
    have h : MeasurableSet (Y t ⁻¹' {some x}) := hY t (measurableSet_option _)
    exact h
  symm
  refine Measure.prod_eq_generateFrom
    (generateFrom_piVertexCylinders (ι := Set.Iic t) (V := V))
    (generateFrom_piVertexCylinders (ι := ℝ≥0) (V := V))
    isPiSystem_piVertexCylinders isPiSystem_piVertexCylinders
    (finiteSpanningSetsIn_piVertexCylinders (Classical.arbitrary V) _)
    (finiteSpanningSetsIn_piVertexCylinders (Classical.arbitrary V) _) ?_
  rintro _ ⟨I, g, rfl⟩ _ ⟨J, h, rfl⟩
  have hc1 : MeasurableSet (piVertexCylinder I g) := measurableSet_piVertexCylinder I g
  have hc2 : MeasurableSet (piVertexCylinder J h) := measurableSet_piVertexCylinder J h
  -- almost-sure agreement of the three constraints
  have hagree : ∀ᵐ p ∂P',
      ((∀ i ∈ I, Y (i : ℝ≥0) p = some (g i)) ↔ (∀ i ∈ I, X (i : ℝ≥0) (φ p) = some (g i))) ∧
      ((∀ j ∈ J, Y (j + t) p = some (h j)) ↔ (∀ j ∈ J, X (j + t) (φ p) = some (h j))) ∧
      (Y t p = some x ↔ X t (φ p) = some x) := by
    filter_upwards [ae_forall_mem_eq_of_ae_eq (X := X) hmod
      (insert t ((I.image Subtype.val) ∪ (J.image (· + t))))] with p hp
    have hmemI : ∀ i ∈ I, (i : ℝ≥0) ∈
        ((insert t ((I.image Subtype.val) ∪ (J.image (· + t))) : Finset ℝ≥0) : Set ℝ≥0) := by
      intro i hi
      refine Finset.mem_coe.2 (Finset.mem_insert_of_mem (Finset.mem_union_left _ ?_))
      exact Finset.mem_image_of_mem _ hi
    have hmemJ : ∀ j ∈ J, j + t ∈
        ((insert t ((I.image Subtype.val) ∪ (J.image (· + t))) : Finset ℝ≥0) : Set ℝ≥0) := by
      intro j hj
      refine Finset.mem_coe.2 (Finset.mem_insert_of_mem (Finset.mem_union_right _ ?_))
      exact Finset.mem_image_of_mem _ hj
    have hmemt : t ∈
        ((insert t ((I.image Subtype.val) ∪ (J.image (· + t))) : Finset ℝ≥0) : Set ℝ≥0) :=
      Finset.mem_coe.2 (Finset.mem_insert_self _ _)
    refine ⟨⟨fun hq i hi => (hp _ (hmemI i hi)).symm.trans (hq i hi),
      fun hq i hi => (hp _ (hmemI i hi)).trans (hq i hi)⟩,
      ⟨fun hq j hj => (hp _ (hmemJ j hj)).symm.trans (hq j hj),
        fun hq j hj => (hp _ (hmemJ j hj)).trans (hq j hj)⟩, ?_⟩
    rw [hp t hmemt]
  -- the left-hand side, rewritten over `X`
  have hLHS : ((P'.restrict {p : Ω' | Y t p = some x}).map
        (fun p => (pastPath Y t p, shiftedPath Y t p)))
          (piVertexCylinder I g ×ˢ piVertexCylinder J h) =
      P {ω | (∀ i ∈ I, X (i : ℝ≥0) ω = some (g i)) ∧ (∀ j ∈ J, X (j + t) ω = some (h j)) ∧
        X t ω = some x} := by
    rw [Measure.map_apply (hpastY.prodMk hshiftY) (hc1.prod hc2),
      Measure.restrict_apply ((hpastY.prodMk hshiftY) (hc1.prod hc2))]
    have hpre : ((fun p => (pastPath Y t p, shiftedPath Y t p)) ⁻¹'
        (piVertexCylinder I g ×ˢ piVertexCylinder J h)) ∩ {p : Ω' | Y t p = some x} =
        {p | (∀ i ∈ I, Y (i : ℝ≥0) p = some (g i)) ∧ (∀ j ∈ J, Y (j + t) p = some (h j)) ∧
          Y t p = some x} := by
      ext p
      simp only [mem_inter_iff, mem_preimage, mem_prod, mem_ofPred_eq, piVertexCylinder,
        pastPath, shiftedPath]
      tauto
    rw [hpre, ← hpush, Measure.map_apply hφ (measurableSet_twoConstraints hX I
      (fun i => (i : ℝ≥0)) (fun i => some (g i)) J (fun j => j + t) (fun j => some (h j)) t x)]
    refine measure_congr (Filter.eventuallyEqSet_iff.2 ?_)
    filter_upwards [hagree] with p hp
    simp only [mem_ofPred_eq, mem_preimage]
    rw [hp.1, hp.2.1, hp.2.2]
  -- the first factor of the right-hand side, rewritten over `X`
  have hRHS : ((P'.restrict {p : Ω' | Y t p = some x}).map (pastPath Y t))
        (piVertexCylinder I g) =
      P {ω | (∀ i ∈ I, X (i : ℝ≥0) ω = some (g i)) ∧ X t ω = some x} := by
    rw [Measure.map_apply hpastY hc1, Measure.restrict_apply (hpastY hc1)]
    have hpre : (pastPath Y t ⁻¹' piVertexCylinder I g) ∩ {p : Ω' | Y t p = some x} =
        {p | (∀ i ∈ I, Y (i : ℝ≥0) p = some (g i)) ∧ Y t p = some x} := rfl
    rw [hpre, ← hpush, Measure.map_apply hφ (measurableSet_oneConstraint hX I
      (fun i => (i : ℝ≥0)) (fun i => some (g i)) t x)]
    refine measure_congr (Filter.eventuallyEqSet_iff.2 ?_)
    filter_upwards [hagree] with p hp
    simp only [mem_ofPred_eq, mem_preimage]
    rw [hp.1, hp.2.2]
  -- the rectangle identity for `X`, read off property (iv)
  have hrectX : P {ω | (∀ i ∈ I, X (i : ℝ≥0) ω = some (g i)) ∧
        (∀ j ∈ J, X (j + t) ω = some (h j)) ∧ X t ω = some x} =
      P {ω | (∀ i ∈ I, X (i : ℝ≥0) ω = some (g i)) ∧ X t ω = some x} *
        μ x (piVertexCylinder J h) := by
    have hm : ((P.restrict {ω : Ω | X t ω = some x}).map
        (fun ω => (pastPath X t ω, shiftedPath X t ω)))
          (piVertexCylinder I g ×ˢ piVertexCylinder J h) =
        (((P.restrict {ω : Ω | X t ω = some x}).map (pastPath X t)).prod (μ x))
          (piVertexCylinder I g ×ˢ piVertexCylinder J h) := by rw [hM t x]
    rw [Measure.map_apply (hpastX.prodMk hshiftX) (hc1.prod hc2),
      Measure.restrict_apply ((hpastX.prodMk hshiftX) (hc1.prod hc2)), Measure.prod_prod,
      Measure.map_apply hpastX hc1, Measure.restrict_apply (hpastX hc1)] at hm
    have e1 : ((fun ω => (pastPath X t ω, shiftedPath X t ω)) ⁻¹'
        (piVertexCylinder I g ×ˢ piVertexCylinder J h)) ∩ {ω : Ω | X t ω = some x} =
        {ω | (∀ i ∈ I, X (i : ℝ≥0) ω = some (g i)) ∧ (∀ j ∈ J, X (j + t) ω = some (h j)) ∧
          X t ω = some x} := by
      ext ω
      simp only [mem_inter_iff, mem_preimage, mem_prod, mem_ofPred_eq, piVertexCylinder,
        pastPath, shiftedPath]
      tauto
    have e2 : (pastPath X t ⁻¹' piVertexCylinder I g) ∩ {ω : Ω | X t ω = some x} =
        {ω | (∀ i ∈ I, X (i : ℝ≥0) ω = some (g i)) ∧ X t ω = some x} := rfl
    rw [e1, e2] at hm
    exact hm
  rw [hLHS, hRHS, hrectX]


/-! ## 5.  Killing the process at one random time preserves the printed (i)–(vi) and destroys
`RightContinuousAtInfty`

The paper's proof of Lemma 3.11 (p. 27) defines `τ_k(x)` as "the smallest `s ≥ σ_{k-1}(x)` for
which `X_s = x`" and applies Lemma 3.10 on the event `{X_{τ_k(x)} = x}`.  That the infimum is
attained — that the visit set to `x` is *left-closed* — is precisely the content of
Assertion 1, and for a process known only through (i)–(vi) it is not available: (ii)
constrains the path only at vertex times, (i) and (iv) are fixed-time statements, and (iii)
and (vi) see only the first exit and the first hits.

This section makes the obstruction precise.  Given a process satisfying (i)–(vi) and a
measurable random time `m` which is **atomless** (`m ≠ t` a.s. for every fixed `t`), lies
**after the first exit**, and **starts a sojourn at a vertex that was already visited before
`m`**, the process `killAt X m` — equal to `X` except that its value at time `m` is `∞` —
still satisfies the printed (i)–(vi) (`isReflectedWalkWeak_killFamily`), but `RightContinuousAtInfty` fails
for it (`not_rightContinuousAtInfty_killAt`), and with it Assertion 1 of Lemma 3.11: the
visit set of the vertex `X_m` contains the left-open interval `(m, m + δ)`.
§7 exhibits such an `m` on the constructed process. -/

section killAt

variable {m : Ω → ℝ≥0}

/-- The process `X` sent to `∞` at the random time `m` and unchanged elsewhere. -/
noncomputable def killAt (X : ℝ≥0 → Ω → Option V) (m : Ω → ℝ≥0) (t : ℝ≥0) (ω : Ω) :
    Option V :=
  if m ω = t then none else X t ω

omit mΩ in
lemma killAt_of_ne {t : ℝ≥0} {ω : Ω} (h : m ω ≠ t) : killAt X m t ω = X t ω := ite_eq_right h

omit mΩ in
lemma killAt_self (ω : Ω) : killAt X m (m ω) ω = none := ite_eq_left rfl

lemma measurable_killAt (hX : ∀ t, Measurable (X t)) (hm : Measurable m) (t : ℝ≥0) :
    Measurable (killAt X m t) :=
  Measurable.ite (hm (measurableSet_singleton t)) measurable_const (hX t)

omit mΩ in
/-- Two processes agreeing at all times before `m` have the same hitting time (from `0`) as
soon as one of them hits before `m`. -/
lemma hittingAfter_eq_of_agree_lt {β : Type*} {u u' : ℝ≥0 → Ω → β} {s : Set β} {ω : Ω}
    {m : ℝ≥0} (hagree : ∀ t < m, u t ω = u' t ω)
    (hlt : hittingAfter u s 0 ω < (m : WithTop ℝ≥0)) :
    hittingAfter u' s 0 ω = hittingAfter u s 0 ω := by
  have key : ∀ {v v' : ℝ≥0 → Ω → β}, (∀ t < m, v t ω = v' t ω) →
      hittingAfter v s 0 ω < (m : WithTop ℝ≥0) →
      ¬ hittingAfter v' s 0 ω < hittingAfter v s 0 ω := by
    intro v v' hvv' hv hlt'
    obtain ⟨b, hb⟩ := WithTop.ne_top_iff_exists.1 (ne_top_of_lt hv)
    rw [← hb] at hlt' hv
    obtain ⟨j, hj, hjs⟩ := hittingAfter_lt_iff.1 hlt'
    have hjm : j < m := lt_trans hj.2 (WithTop.coe_lt_coe.1 hv)
    have h1 : hittingAfter v s 0 ω ≤ j :=
      hittingAfter_le_of_mem hj.1 (by rw [hvv' j hjm]; exact hjs)
    rw [← hb] at h1
    exact absurd (lt_of_le_of_lt h1 (WithTop.coe_lt_coe.2 hj.2)) (lt_irrefl _)
  have hlt' : hittingAfter u' s 0 ω < (m : WithTop ℝ≥0) := by
    obtain ⟨j, hj, hjs⟩ := hittingAfter_lt_iff.1 hlt
    exact lt_of_le_of_lt (hittingAfter_le_of_mem hj.1 (by rw [← hagree j hj.2]; exact hjs))
      (WithTop.coe_lt_coe.2 hj.2)
  rcases lt_trichotomy (hittingAfter u' s 0 ω) (hittingAfter u s 0 ω) with h | h | h
  · exact absurd h (key hagree hlt)
  · exact h
  · exact absurd h (key (fun t ht => (hagree t ht).symm) hlt')

omit mΩ in
/-- Processes with the same hitting set have the same hitting time. -/
lemma hittingAfter_congr_mem {β : Type*} {u u' : ℝ≥0 → Ω → β} {s : Set β} {n : ℝ≥0} {ω : Ω}
    (h : ∀ t, u t ω ∈ s ↔ u' t ω ∈ s) : hittingAfter u s n ω = hittingAfter u' s n ω := by
  have e : (∃ j, n ≤ j ∧ u j ω ∈ s) ↔ (∃ j, n ≤ j ∧ u' j ω ∈ s) :=
    exists_congr fun j => and_congr_right fun _ => h j
  have e2 : {i : ℝ≥0 | n ≤ i ∧ u i ω ∈ s} = {i | n ≤ i ∧ u' i ω ∈ s} := by
    ext i
    exact and_congr_right fun _ => h i
  unfold hittingAfter
  rw [e2]
  by_cases hex : ∃ j, n ≤ j ∧ u j ω ∈ s
  · rw [ite_eq_left hex, ite_eq_left (e.1 hex)]
  · rw [ite_eq_right hex, ite_eq_right (mt e.2 hex)]

/-- **(i) survives the kill**: at a fixed time `t`, a.s. `m ≠ t`, so `killAt X m` agrees with
`X` on a neighbourhood of `t`. -/
theorem almostEverywhereDefined_killAt (hi : AlmostEverywhereDefined P X)
    (h1 : ∀ t, ∀ᵐ ω ∂P, m ω ≠ t) : AlmostEverywhereDefined P (killAt X m) := by
  intro t
  filter_upwards [hi t, h1 t] with ω hω hmt
  obtain ⟨⟨x, hx⟩, ε, hε, hball⟩ := hω
  refine ⟨⟨x, by rw [killAt_of_ne hmt]; exact hx⟩, min ε (dist (m ω) t),
    lt_min hε (dist_pos.2 hmt), fun s hs => ?_⟩
  have hs' : dist s t < min ε (dist (m ω) t) := Metric.mem_ball.1 hs
  have hms : m ω ≠ s := by
    rintro rfl
    exact absurd (lt_of_lt_of_le hs' (min_le_right _ _)) (lt_irrefl _)
  rw [killAt_of_ne hms, killAt_of_ne hmt]
  exact hball s (Metric.mem_ball.2 (lt_of_lt_of_le hs' (min_le_left _ _)))

/-- **(ii) survives the kill**: (ii) says nothing at the time `m`, where the killed process is
at `∞`, and at every other time the right constancy interval can be cut at `m`. -/
theorem rightContinuous_killAt (hii : RightContinuous P X) :
    RightContinuous P (killAt X m) := by
  filter_upwards [hii] with ω hω
  rintro t ⟨x, hx⟩
  have hmt : m ω ≠ t := by
    rintro rfl
    simp [killAt_self] at hx
  rw [killAt_of_ne hmt] at hx
  obtain ⟨ε, hε, hIco⟩ := hω t ⟨x, hx⟩
  rcases lt_or_gt_of_ne hmt with hlt | hgt
  · refine ⟨ε, hε, fun s hs => ?_⟩
    have hms : m ω ≠ s := ne_of_lt (lt_of_lt_of_le hlt hs.1)
    rw [killAt_of_ne hms, killAt_of_ne hmt]
    exact hIco s hs
  · refine ⟨min ε (m ω - t), lt_min hε (tsub_pos_of_lt hgt), fun s hs => ?_⟩
    have hs' : s ∈ Set.Ico t (t + ε) :=
      ⟨hs.1, lt_of_lt_of_le hs.2 (by gcongr; exact min_le_left _ _)⟩
    have hsm : s < m ω := by
      have h : s < t + (m ω - t) :=
        lt_of_lt_of_le hs.2 (by gcongr; exact min_le_right _ _)
      rwa [add_tsub_cancel_of_le hgt.le] at h
    rw [killAt_of_ne (ne_of_gt hsm), killAt_of_ne hmt]
    exact hIco s hs'

/-- **(v) survives the kill**: only one time is changed. -/
theorem recurrent_killAt {z : V} (hv : Recurrent z P X) : Recurrent z P (killAt X m) := by
  filter_upwards [hv] with ω hω
  intro T
  obtain ⟨t, hTt, hzt⟩ := hω (max T (m ω + 1))
  refine ⟨t, le_trans (le_max_left _ _) hTt, ?_⟩
  have hmt : m ω ≠ t :=
    ne_of_lt (lt_of_lt_of_le (lt_add_one (m ω)) (le_trans (le_max_right _ _) hTt))
  rw [killAt_of_ne hmt]
  exact hzt

omit mΩ in
/-- The first exit time is unchanged when the kill happens after it. -/
lemma exitTime_killAt {z : V} {ω : Ω} (h2 : exitTime X z ω < (m ω : WithTop ℝ≥0)) :
    exitTime (killAt X m) z ω = exitTime X z ω :=
  hittingAfter_eq_of_agree_lt (fun _ ht => (killAt_of_ne (ne_of_gt ht)).symm) h2

omit mΩ in
/-- The position at the first exit time is unchanged when the kill happens after it. -/
lemma stoppedValue_exitTime_killAt {z : V} {ω : Ω}
    (h2 : exitTime X z ω < (m ω : WithTop ℝ≥0)) :
    stoppedValue (killAt X m) (exitTime (killAt X m) z) ω =
      stoppedValue X (exitTime X z) ω := by
  obtain ⟨τ, hτ⟩ := WithTop.ne_top_iff_exists.1 (ne_top_of_lt h2)
  rw [stoppedValue_of_eq ((exitTime_killAt h2).trans hτ.symm), stoppedValue_of_eq hτ.symm]
  rw [← hτ] at h2
  exact killAt_of_ne (ne_of_gt (WithTop.coe_lt_coe.1 h2))

/-- **(iii) survives the kill** when the kill happens after the first exit: `τ` and `X_τ` are
a.s. the same random variables. -/
theorem exponentialFirstStep_killAt {G : ConductanceGraph V} {w : V → ℝ} {z : V}
    (h3 : ExponentialFirstStep G w z P X)
    (h2 : ∀ᵐ ω ∂P, exitTime X z ω < (m ω : WithTop ℝ≥0)) :
    ExponentialFirstStep G w z P (killAt X m) := by
  obtain ⟨hτ, hXτ, hind, hlaw, hstep⟩ := h3
  have e1 : exitTime X z =ᵐ[P] exitTime (killAt X m) z :=
    h2.mono fun ω h => (exitTime_killAt h).symm
  have e2 : stoppedValue X (exitTime X z) =ᵐ[P]
      stoppedValue (killAt X m) (exitTime (killAt X m) z) :=
    h2.mono fun ω h => (stoppedValue_exitTime_killAt h).symm
  refine ⟨hτ.congr e1, hXτ.congr e2, hind.congr e1 e2, ?_, fun x => ?_⟩
  · rw [← Measure.map_congr e1]; exact hlaw
  · rw [← hstep x]
    refine measure_congr ?_
    filter_upwards [e2] with ω h
    show (stoppedValue (killAt X m) (exitTime (killAt X m) z) ω = some x) =
      (stoppedValue X (exitTime X z) ω = some x)
    rw [h]

omit mΩ in
/-- Killing at `m` changes neither the first hitting time of a finite set `A` nor the position
there, provided `m` starts a sojourn at a vertex `y` that was already visited before `m`: if
`y ∈ A` the first hit of `A` is before `m`; if `y ∉ A` the hitting set is unchanged. -/
lemma hittingTime_killAt {A : Finset V} {ω : Ω} {y : V} (hy : X (m ω) ω = some y)
    (hprev : ∃ s < m ω, X s ω = some y)
    (hatt : hittingTime X A ω ≠ ⊤ ∧
      stoppedValue X (hittingTime X A) ω ∈ some '' (A : Set V)) :
    hittingTime (killAt X m) A ω = hittingTime X A ω ∧
      stoppedValue (killAt X m) (hittingTime (killAt X m) A) ω =
        stoppedValue X (hittingTime X A) ω := by
  obtain ⟨h, hτ⟩ := WithTop.ne_top_iff_exists.1 hatt.1
  by_cases hyA : y ∈ A
  · obtain ⟨s, hs, hXs⟩ := hprev
    have hlt : hittingTime X A ω < (m ω : WithTop ℝ≥0) :=
      lt_of_le_of_lt (hittingAfter_le_of_mem zero_le (by rw [hXs]; exact ⟨y, hyA, rfl⟩))
        (WithTop.coe_lt_coe.2 hs)
    have he : hittingTime (killAt X m) A ω = hittingTime X A ω :=
      hittingAfter_eq_of_agree_lt (fun _ ht => (killAt_of_ne (ne_of_gt ht)).symm) hlt
    refine ⟨he, ?_⟩
    rw [stoppedValue_of_eq (he.trans hτ.symm), stoppedValue_of_eq hτ.symm]
    rw [← hτ] at hlt
    exact killAt_of_ne (ne_of_gt (WithTop.coe_lt_coe.1 hlt))
  · have hmem : ∀ t, killAt X m t ω ∈ some '' (A : Set V) ↔ X t ω ∈ some '' (A : Set V) := by
      intro t
      by_cases hmt : m ω = t
      · subst hmt
        rw [killAt_self, hy]
        simp [hyA]
      · rw [killAt_of_ne hmt]
    have he : hittingTime (killAt X m) A ω = hittingTime X A ω :=
      hittingAfter_congr_mem hmem
    refine ⟨he, ?_⟩
    rw [stoppedValue_of_eq (he.trans hτ.symm), stoppedValue_of_eq hτ.symm]
    have hmh : m ω ≠ h := by
      rintro rfl
      have h2 := hatt.2
      rw [stoppedValue_of_eq hτ.symm, hy] at h2
      exact hyA (Finset.mem_coe.1 ((Option.some_injective V).mem_set_image.1 h2))
    exact killAt_of_ne hmh

/-- **(vi) survives the kill** when `m` starts a sojourn at a vertex already visited before
`m`. -/
theorem harmonicHitting_killAt {G : ConductanceGraph V} {hmin : G.EnergyMinimizer} {z : V}
    (h6 : HarmonicHitting G hmin z P X)
    (h3 : ∀ᵐ ω ∂P, ∃ y : V, X (m ω) ω = some y ∧ ∃ s < m ω, X s ω = some y) :
    HarmonicHitting G hmin z P (killAt X m) := by
  intro A hA
  obtain ⟨hatt, hint⟩ := h6 A hA
  have key : ∀ᵐ ω ∂P, hittingTime (killAt X m) A ω = hittingTime X A ω ∧
      stoppedValue (killAt X m) (hittingTime (killAt X m) A) ω =
        stoppedValue X (hittingTime X A) ω := by
    filter_upwards [hatt, h3] with ω h1 h2
    obtain ⟨y, hy, hprev⟩ := h2
    exact hittingTime_killAt hy hprev h1
  refine ⟨?_, fun φ => ?_⟩
  · filter_upwards [hatt, key] with ω h1 h2
    rw [h2.1, h2.2]
    exact h1
  · obtain ⟨hI, hEq⟩ := hint φ
    have e : (fun ω => (stoppedValue X (hittingTime X A) ω).elim 0 φ) =ᵐ[P]
        fun ω => (stoppedValue (killAt X m) (hittingTime (killAt X m) A) ω).elim 0 φ :=
      key.mono fun ω h => by
        show (stoppedValue X (hittingTime X A) ω).elim 0 φ =
          (stoppedValue (killAt X m) (hittingTime (killAt X m) A) ω).elim 0 φ
        rw [h.2]
    exact ⟨hI.congr e, by rw [hEq]; exact integral_congr_ae e⟩

/-- **`RightContinuousAtInfty` fails for the killed process**, at the time `m`: the killed
process is at `∞` there, while `X` — hence the killed process — sits at a vertex on
`(m, m + δ)`. -/
theorem not_rightContinuousAtInfty_killAt [IsProbabilityMeasure P]
    (h3 : ∀ᵐ ω ∂P, ∃ (y : V) (δ : ℝ≥0), 0 < δ ∧
      ∀ s ∈ Set.Ico (m ω) (m ω + δ), X s ω = some y) :
    ¬ RightContinuousAtInfty P (killAt X m) := by
  intro hR
  have hfalse : ∀ᵐ ω ∂P, False := by
    filter_upwards [hR, h3] with ω h1 h2
    obtain ⟨y, δ, hδ, hIco⟩ := h2
    obtain ⟨ε, hε, hne⟩ := h1 (m ω) (killAt_self ω) y
    have hmin : 0 < min ε δ := lt_min hε hδ
    have hpos : 0 < min ε δ / 2 := half_pos hmin
    have hhalf : min ε δ / 2 < min ε δ := half_lt_self_iff.2 hmin
    have hs1 : m ω < m ω + min ε δ / 2 := lt_add_of_pos_right _ hpos
    have hs2 : m ω + min ε δ / 2 < m ω + ε := by
      gcongr
      exact lt_of_lt_of_le hhalf (min_le_left _ _)
    have hs3 : m ω + min ε δ / 2 < m ω + δ := by
      gcongr
      exact lt_of_lt_of_le hhalf (min_le_right _ _)
    have h := hne _ ⟨hs1, hs2⟩
    rw [killAt_of_ne (ne_of_lt hs1)] at h
    exact h (hIco _ ⟨hs1.le, hs3⟩)
  have hP : P = 0 := ae_eq_bot.1 (Filter.eventually_false_iff_eq_bot.1 hfalse)
  have h1 : P Set.univ = 1 := measure_univ
  rw [hP] at h1
  simp at h1

/-- **A random time at which the path is not locally constant is atomless**, by property (i):
at a fixed time `t` the path is a.s. constant on a neighbourhood of `t`. -/
theorem ae_ne_of_not_locallyConstant (hi : AlmostEverywhereDefined P X)
    (hnc : ∀ᵐ ω ∂P, ∀ ε : ℝ, 0 < ε → ∃ s ∈ Metric.ball (m ω) ε, X s ω ≠ X (m ω) ω)
    (t : ℝ≥0) : ∀ᵐ ω ∂P, m ω ≠ t := by
  filter_upwards [hi t, hnc] with ω h1 h2
  rintro rfl
  obtain ⟨-, ε, hε, hball⟩ := h1
  obtain ⟨s, hs, hne⟩ := h2 ε hε
  exact hne (hball s hs)

end killAt

/-! ## 6.  The killed family satisfies the printed (i)–(vi)

`killFamily 𝓨 m hm` is the family `𝓨` with its process killed at `m`.  Under the three
hypotheses on `m` — atomless, after the first exit, starting a sojourn at a vertex visited
before — it is again an `IsReflectedWalkWeak`, with the *same* path-space laws.  Together with
`not_rightContinuousAtInfty_killAt` this shows that `RightContinuousAtInfty` is not a
consequence of the printed (i)–(vi) for any family admitting such an `m`; §7 shows that the
constructed family admits one, for every countably infinite connected `G`. -/

/-- The family `𝓨` with its process sent to `∞` at the random time `m`. -/
noncomputable def killFamily (𝓨 : ProcessFamily V) (m : 𝓨.Ω → ℝ≥0) (hm : Measurable m) :
    ProcessFamily V where
  Ω := 𝓨.Ω
  X := killAt 𝓨.X m
  measurable_X := measurable_killAt 𝓨.measurable_X hm
  P := 𝓨.P

/-- **Killing at an atomless time after the first exit, at the start of a sojourn at a vertex
already visited, preserves the printed (i)–(vi)** (the class `IsReflectedWalkWeak`; for a
repaired `IsReflectedWalk` input use `IsReflectedWalk.weak`). -/
theorem isReflectedWalkWeak_killFamily [Countable V] [Nonempty V] {G : ConductanceGraph V}
    {w : V → ℝ} {hmin : G.EnergyMinimizer} {𝓨 : ProcessFamily V}
    (h : IsReflectedWalkWeak G w hmin 𝓨) {m : 𝓨.Ω → ℝ≥0} (hm : Measurable m)
    (h1 : ∀ z t, ∀ᵐ ω ∂𝓨.P z, m ω ≠ t)
    (h2 : ∀ z, ∀ᵐ ω ∂𝓨.P z, exitTime 𝓨.X z ω < (m ω : WithTop ℝ≥0))
    (h3 : ∀ z, ∀ᵐ ω ∂𝓨.P z, ∃ y : V, 𝓨.X (m ω) ω = some y ∧ ∃ s < m ω, 𝓨.X s ω = some y) :
    IsReflectedWalkWeak G w hmin (killFamily 𝓨 m hm) := by
  have hmod : ∀ z s, ∀ᵐ ω ∂𝓨.P z, killAt 𝓨.X m s ω = 𝓨.X s (id ω) :=
    fun z s => (h1 z s).mono fun ω hω => killAt_of_ne hω
  have hlaw : (killFamily 𝓨 m hm).law = 𝓨.law := by
    funext x
    exact map_trajectory_eq_of_ae_eq (measurable_killAt 𝓨.measurable_X hm) 𝓨.measurable_X
      measurable_id Measure.map_id (hmod x)
  intro z
  obtain ⟨h0, hi, hii, hiii, hiv, hv, hvi⟩ := h z
  refine ⟨?_, almostEverywhereDefined_killAt hi (h1 z), rightContinuous_killAt hii,
    exponentialFirstStep_killAt hiii (h2 z), ?_, recurrent_killAt hv,
    harmonicHitting_killAt hvi (h3 z)⟩
  · have h0' : ∀ᵐ ω ∂𝓨.P z, killAt 𝓨.X m 0 ω = some z := by
      filter_upwards [h0, h1 z 0] with ω hω hm0
      rw [killAt_of_ne hm0]
      exact hω
    exact h0'
  · show MarkovProperty (killFamily 𝓨 m hm).law (𝓨.P z) (killAt 𝓨.X m)
    rw [hlaw]
    exact markovProperty_of_ae_eq (measurable_killAt 𝓨.measurable_X hm) 𝓨.measurable_X
      measurable_id Measure.map_id (hmod z) hiv

/-- **`RightContinuousAtInfty` fails for the killed family.** -/
theorem not_rightContinuousAtInfty_killFamily {𝓨 : ProcessFamily V} {m : 𝓨.Ω → ℝ≥0}
    (hm : Measurable m) (z : V)
    (h3 : ∀ᵐ ω ∂𝓨.P z, ∃ (y : V) (δ : ℝ≥0), 0 < δ ∧
      ∀ s ∈ Set.Ico (m ω) (m ω + δ), 𝓨.X s ω = some y) :
    ¬ RightContinuousAtInfty ((killFamily 𝓨 m hm).P z) (killFamily 𝓨 m hm).X :=
  not_rightContinuousAtInfty_killAt h3

end Theorem16

/-! ## 7.  The counterexample on the constructed process

§5–6 show that killing a family satisfying (i)–(vi) at a random time `m` which is atomless,
later than the first exit, and the start of a sojourn at a vertex visited before `m`, yields a
family that still satisfies (i)–(vi) but is not right continuous at `∞`.  This section exhibits
such an `m` on the constructed process of `Existence.lean`:

  `m := τ_{[(0,k)]}`, the left endpoint of the holding interval of the **first return** of the
  level-`0` chain `Y⁰` to its starting point (`k := min{j ≥ 1 : Y⁰_j = Y⁰₀}`).

Under `P_z`:
* `X_m = z` and `X = z` on `[m, m + T_{[(0,k)]})` (the holding interval), so `m` starts a
  sojourn at `z`, and `z` was visited at time `0`;
* the first exit time is `T_{ξ₀} = τ_{[(0,1)]} < m`, because `k ≥ 2` (`Y⁰₁ ≠ z`: no self-loops);
* on `[τ_{[(0,1)]}, m)` the process is never at `z` — every visit to `z ∈ VG_{n_z}` is a
  level-`0` holding interval `[(0,j)]` with `Y⁰_j = z`, and `1 ≤ j < k` contradicts the
  minimality of `k` — so the path is **not locally constant at `m`**, and property (i) at a
  fixed time `t` forces `m ≠ t` a.s.: `m` is atomless.

The upshot (`not_hR`): for every countably infinite connected `G` and every energy minimiser,
Lemma 3.11's right-hand clause for an *arbitrary* family satisfying the printed (i)–(vi)
(`IsReflectedWalkWeak`) — the former hypothesis `hR` of `theorem16` — is **false**.  This is
why `IsReflectedWalk` carries the clause (`not_forall_isReflectedWalkWeak_isReflectedWalk`). -/

open IndexSet

variable {V : Type u}

namespace Existence

/-! ### The return index -/

/-- The index `k ≥ 1` of the first return of a path `p : ℕ → V` to its starting point `p 0`
(junk value `1` if it never returns). -/
noncomputable def returnIndex (p : ℕ → V) : ℕ :=
  MarkovChain.hitIndex {p 0} (fun j => p (j + 1)) + 1

lemma one_le_returnIndex (p : ℕ → V) : 1 ≤ returnIndex p := Nat.le_add_left 1 _

/-- If the path returns to its starting point, `returnIndex` is the first return. -/
lemma returnIndex_spec {p : ℕ → V} (h : ∃ j, 0 < j ∧ p j = p 0) :
    p (returnIndex p) = p 0 ∧ ∀ j, 0 < j → j < returnIndex p → p j ≠ p 0 := by
  have hne : MarkovChain.hitTime {p 0} (fun j => p (j + 1)) ≠ ⊤ := by
    rw [Ne, MarkovChain.hitTime_eq_top_iff]
    push Not
    obtain ⟨j, hj, hjp⟩ := h
    obtain ⟨i, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero hj.ne'
    exact ⟨i, hjp⟩
  obtain ⟨n, hn⟩ := WithTop.ne_top_iff_exists.1 hne
  have hidx : MarkovChain.hitIndex {p 0} (fun j => p (j + 1)) = n :=
    MarkovChain.hitIndex_eq_of_eq hn.symm
  obtain ⟨hmem, hlt⟩ := MarkovChain.hitTime_eq_coe_iff.1 hn.symm
  refine ⟨?_, fun j hj hjk => ?_⟩
  · rw [returnIndex, hidx]
    exact hmem
  · rw [returnIndex, hidx] at hjk
    obtain ⟨i, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero hj.ne'
    exact hlt i (Nat.lt_of_succ_lt_succ hjk)

lemma measurable_returnIndex [MeasurableSpace V] [Countable V] [MeasurableSingletonClass V] :
    Measurable (returnIndex (V := V)) := by
  have h1 : Measurable fun p : ℕ → V => (p 0, fun j => p (j + 1)) :=
    (measurable_pi_apply 0).prodMk (measurable_pi_iff.2 fun j => measurable_pi_apply (j + 1))
  have h2 : Measurable fun q : V × (ℕ → V) => MarkovChain.hitIndex {q.1} q.2 :=
    measurable_from_prod_countable_right fun v => MarkovChain.measurable_hitIndex {v}
  exact (measurable_of_countable (fun n : ℕ => n + 1)).comp (h2.comp h1)

/-! ### The deterministic core -/

section deterministic

variable (Gs : ℕ → Set V) (Y : ℕ → ℕ → V) (w : V → ℝ) (E : (ℕ →₀ ℕ) → ℝ)

/-- The return time of one sample: the clock (3.25) at the first-return address `[(0, k)]`. -/
noncomputable def retTime : ℝ≥0 :=
  (tau Gs Y w E (addr Gs Y 0 (returnIndex (Y 0)))).toNNReal

/-- **The deterministic core of the counterexample.**  For a sample with (3.12), positive unit
holding times, `Y⁰₀ ∈ G_0`, `Y⁰₁ ≠ Y⁰₀`, summable holding times (3.16), and a return of `Y⁰` to
its start, the return time `m = τ_{[(0,k)]}` satisfies: `X_m = Y⁰₀`; `X = Y⁰₀` on a right
neighbourhood `[m, m + δ)`; the first exit time `T_{ξ₀}` is `< m`; and the path is not locally
constant at `m`. -/
theorem retTime_spec (h : Consistent Gs Y) (hG : Monotone Gs) (hcov : ∀ x, ∃ n, x ∈ Gs n)
    (hE : ∀ a, 0 < E a) (hw : ∀ x, 0 < w x) (h0 : Y 0 0 ∈ Gs 0) (h1 : Y 0 1 ≠ Y 0 0)
    (hsum : HoldingTimesSummable Gs Y w E) (hrec : ∃ j, 0 < j ∧ Y 0 j = Y 0 0) :
    X Gs Y w E (retTime Gs Y w E) = some (Y 0 0) ∧
    (∃ δ : ℝ≥0, 0 < δ ∧ ∀ s ∈ Set.Ico (retTime Gs Y w E) (retTime Gs Y w E + δ),
      X Gs Y w E s = some (Y 0 0)) ∧
    (E 0 / w (Y 0 0)).toNNReal < retTime Gs Y w E ∧
    ∀ ε : ℝ, 0 < ε → ∃ s ∈ Metric.ball (retTime Gs Y w E) ε,
      X Gs Y w E s ≠ X Gs Y w E (retTime Gs Y w E) := by
  set k := returnIndex (Y 0) with hkdef
  set m : ℝ≥0 := retTime Gs Y w E with hmdef
  have hm : m = (tau Gs Y w E (addr Gs Y 0 k)).toNNReal := rfl
  have hk := returnIndex_spec hrec
  rw [← hkdef] at hk
  have htauk : tau Gs Y w E (addr Gs Y 0 k) ≠ ⊤ := (hsum.2 _ (realized_addr Gs Y 0 k)).ne
  have hτ1ne : tau Gs Y w E (addr Gs Y 0 1) ≠ ⊤ := (hsum.2 _ (realized_addr Gs Y 0 1)).ne
  -- `k ≥ 2`
  have hk2 : 1 < k := by
    rcases lt_or_eq_of_le (one_le_returnIndex (Y 0)) with hlt | heq
    · exact hlt
    · exfalso
      apply h1
      rw [← hk.1, hkdef, ← heq]
  -- `X_m = Y⁰₀`
  have hin : InInterval Gs Y w E (addr Gs Y 0 k) (m : ℝ≥0∞) := by
    refine ⟨realized_addr Gs Y 0 k, ?_, ?_⟩
    · rw [hm, ENNReal.coe_toNNReal htauk]
    · rw [hm, ENNReal.coe_toNNReal htauk,
        PathProperties.tau_succ Gs Y w E h hG hcov (realized_addr Gs Y 0 k)]
      exact ENNReal.lt_add_right htauk (holding_pos Gs Y w E hw (hE _)).ne'
  have hXm : X Gs Y w E m = some (Y 0 0) := by
    rw [h.X_eq_of_inInterval Gs Y w E hG hcov hin, h.Yxi_addr, hk.1]
  -- the first exit time and `τ_{[(0,1)]}` are `< m`
  have hcoe : ((E 0 / w (Y 0 0)).toNNReal : ℝ≥0∞) = holding Gs Y w E 0 := by
    rw [holding, Yxi_zero]
    rfl
  have hτ1 : tau Gs Y w E (addr Gs Y 0 1) = holding Gs Y w E 0 := by
    rw [← succ_zero_eq Gs Y h hG h0,
      PathProperties.tau_succ Gs Y w E h hG hcov (realized_zero Gs Y), PathProperties.tau_zero,
      zero_add]
  have hτ2 : tau Gs Y w E (addr Gs Y 0 1) + holding Gs Y w E (addr Gs Y 0 1) ≤
      tau Gs Y w E (addr Gs Y 0 k) := by
    rw [← PathProperties.tau_succ Gs Y w E h hG hcov (realized_addr Gs Y 0 1)]
    exact h.tau_succ_le Gs Y w E hG hcov (realized_addr Gs Y 0 1) (realized_addr Gs Y 0 k)
      ((addr_lt_addr_iff Gs Y).2 hk2)
  have hlt1 : tau Gs Y w E (addr Gs Y 0 1) < tau Gs Y w E (addr Gs Y 0 k) :=
    lt_of_lt_of_le (ENNReal.lt_add_right hτ1ne (holding_pos Gs Y w E hw (hE _)).ne') hτ2
  have hexit : (E 0 / w (Y 0 0)).toNNReal < m := by
    rw [← ENNReal.coe_lt_coe, hcoe, hm, ENNReal.coe_toNNReal htauk, ← hτ1]
    exact hlt1
  have hτ1m : (tau Gs Y w E (addr Gs Y 0 1)).toNNReal < m := by
    rw [← ENNReal.coe_lt_coe, ENNReal.coe_toNNReal hτ1ne, hm, ENNReal.coe_toNNReal htauk]
    exact hlt1
  -- no visit to `Y⁰₀` on `[τ_{[(0,1)]}, m)`
  have hnv : ∀ s : ℝ≥0, (tau Gs Y w E (addr Gs Y 0 1)).toNNReal ≤ s → s < m →
      X Gs Y w E s ≠ some (Y 0 0) := by
    intro s hs1 hs2 hXs
    obtain ⟨η, hη, hηy⟩ := exists_inInterval_of_X_eq_some Gs Y w E hXs
    obtain ⟨j, rfl⟩ := h.exists_addr_eq_of_mem Gs Y hG hη.1 (by rw [hηy]; exact h0)
    have hjk : j < k := by
      by_contra hle
      have h1' : tau Gs Y w E (addr Gs Y 0 k) ≤ (s : ℝ≥0∞) :=
        (tau_mono Gs Y w E ((addr_le_addr_iff Gs Y).2 (not_lt.1 hle))).trans hη.2.1
      have h2' : (s : ℝ≥0∞) < tau Gs Y w E (addr Gs Y 0 k) := by
        rw [← ENNReal.coe_toNNReal htauk, ← hm]
        exact ENNReal.coe_lt_coe.2 hs2
      exact absurd (lt_of_le_of_lt h1' h2') (lt_irrefl _)
    have hj0 : 0 < j := by
      rcases Nat.eq_zero_or_pos j with rfl | hpos
      · exfalso
        have h3 := hη.2.2
        rw [addr_zero_eq_zero, succ_zero_eq Gs Y h hG h0] at h3
        have h4 : tau Gs Y w E (addr Gs Y 0 1) ≤ (s : ℝ≥0∞) := by
          rw [← ENNReal.coe_toNNReal hτ1ne]
          exact ENNReal.coe_le_coe.2 hs1
        exact absurd (lt_of_le_of_lt h4 h3) (lt_irrefl _)
      · exact hpos
    refine hk.2 j hj0 hjk ?_
    rw [← h.Yxi_addr Gs Y 0 j]
    exact hηy
  refine ⟨hXm, ⟨(holding Gs Y w E (addr Gs Y 0 k)).toNNReal, ?_, fun s hs => ?_⟩, hexit, ?_⟩
  · -- the holding time is positive
    rw [← ENNReal.coe_pos, ENNReal.coe_toNNReal (holding_ne_top Gs Y w E _)]
    exact holding_pos Gs Y w E hw (hE _)
  · -- the right neighbourhood `[m, m + T_{[(0,k)]})` lies in the holding interval
    have hin' : InInterval Gs Y w E (addr Gs Y 0 k) (s : ℝ≥0∞) := by
      refine ⟨realized_addr Gs Y 0 k, ?_, ?_⟩
      · rw [← ENNReal.coe_toNNReal htauk, ← hm]
        exact ENNReal.coe_le_coe.2 hs.1
      · have h5 : (s : ℝ≥0∞) < ((m + (holding Gs Y w E (addr Gs Y 0 k)).toNNReal : ℝ≥0) : ℝ≥0∞) :=
          ENNReal.coe_lt_coe.2 hs.2
        rw [ENNReal.coe_add, hm, ENNReal.coe_toNNReal htauk,
          ENNReal.coe_toNNReal (holding_ne_top Gs Y w E _)] at h5
        rw [PathProperties.tau_succ Gs Y w E h hG hcov (realized_addr Gs Y 0 k)]
        exact h5
    rw [h.X_eq_of_inInterval Gs Y w E hG hcov hin', h.Yxi_addr, hk.1]
  · -- not locally constant at `m`
    intro ε hε
    set t₁ : ℝ≥0 := (tau Gs Y w E (addr Gs Y 0 1)).toNNReal with ht₁
    set d : ℝ≥0 := min (m - t₁) (ε.toNNReal / 2) with hd
    have hd0 : 0 < d := lt_min (tsub_pos_of_lt hτ1m) (half_pos (Real.toNNReal_pos.2 hε))
    have hdm : d ≤ m := le_trans (min_le_left _ _) tsub_le_self
    have hm0 : 0 < m := lt_of_le_of_lt zero_le hτ1m
    refine ⟨m - d, ?_, ?_⟩
    · rw [Metric.mem_ball, NNReal.dist_eq, NNReal.coe_sub hdm, sub_sub_cancel_left, abs_neg,
        abs_of_nonneg d.coe_nonneg]
      calc (d : ℝ) ≤ ((ε.toNNReal / 2 : ℝ≥0) : ℝ) := by exact_mod_cast min_le_right _ _
        _ = ε / 2 := by rw [NNReal.coe_div, Real.coe_toNNReal ε hε.le]; norm_num
        _ < ε := half_lt_self hε
    · rw [hXm]
      refine hnv (m - d) ?_ (tsub_lt_self hm0 hd0)
      calc t₁ = m - (m - t₁) := (tsub_tsub_cancel_of_le hτ1m.le).symm
        _ ≤ m - d := tsub_le_tsub_left (min_le_left _ _) m

end deterministic

/-! ### The return time as a random variable on the sample space -/

section family

variable [MeasurableSpace V] [Countable V] [MeasurableSingletonClass V]
  {G : ConductanceGraph V} (E : G.Exhaustion) (w : V → ℝ)

/-- **The random time `m`** of the counterexample: the left endpoint of the holding interval of
the first return of the level-`0` chain to its starting vertex, read off the sample with the
base level `n_{Y⁰₀}` as in `Existence.process`. -/
noncomputable def returnTime (ω : Sample V) : ℝ≥0 :=
  retTime (E.levelSets (E.nz (ω.1 0 0))) ω.1 w ω.2

omit [MeasurableSpace V] [Countable V] [MeasurableSingletonClass V] in
lemma returnTime_eq_of_start {z : V} {ω : Sample V} (h0 : ω.1 0 0 = z) :
    returnTime E w ω = retTime (E.levelSets (E.nz z)) ω.1 w ω.2 := by
  rw [returnTime, h0]

/-- `m` is a random variable: decompose along the countably many values of the starting vertex
and of the return index; for fixed values it is `τ_η` at a fixed address `η`, which is
measurable (`PathProperties.measurable_tau`). -/
lemma measurable_returnTime : Measurable (returnTime E w) := by
  let F : Sample V × (V × ℕ) → ℝ≥0 := fun q =>
    (tau (E.levelSets (E.nz q.2.1)) q.1.1 w q.1.2
      (addr (E.levelSets (E.nz q.2.1)) q.1.1 0 q.2.2)).toNNReal
  let g : Sample V → Sample V × (V × ℕ) := fun ω => (ω, (ω.1 0 0, returnIndex (ω.1 0)))
  have e : returnTime E w = F ∘ g := rfl
  have hg : Measurable g :=
    measurable_id.prodMk ((measurable_Y 0 0).prodMk
      (measurable_returnIndex.comp ((measurable_pi_apply 0).comp measurable_fst)))
  have hF : Measurable F := by
    refine measurable_from_prod_countable_left fun vk => ?_
    exact ENNReal.measurable_toNNReal.comp
      (PathProperties.measurable_tau (E.levelSets (E.nz vk.1)) w measurable_fst measurable_snd
        (Finsupp.single 0 vk.2))
  rw [e]
  exact hF.comp hg

end family

/-! ### The almost-sure properties of `m` under `P_z` -/

section probabilistic

variable [MeasurableSpace V] [Countable V] [MeasurableSingletonClass V] [Nontrivial V]
  {G : ConductanceGraph V} (E : G.Exhaustion) (hG : G.toSimpleGraph.Connected) (w : V → ℝ)

/-- `Y⁰₁ ≠ z` a.s. under `P_z`: the first step of the random walk leaves `z` (no self-loops). -/
lemma sampleLaw_ae_level_one_ne (z : V) : ∀ᵐ ω ∂sampleLaw E hG z, ω.1 0 1 ≠ z := by
  rw [ae_iff]
  have e : {ω : Sample V | ¬ ω.1 0 1 ≠ z} = {ω | ω.1 0 1 = z} := by
    ext ω
    simp
  rw [e, sampleLaw_level_one, G.c_self, zero_div, ENNReal.ofReal_zero]

/-- **The three properties of `m` under `P_z`** (plus the failure of local constancy at `m`,
which makes `m` atomless by property (i)). -/
theorem ae_returnTime_spec (hw : ∀ x, 0 < w x) (z : V)
    (hsum : ∀ᵐ ω ∂sampleLaw E hG z, HoldingTimesSummable (E.levelSets (E.nz z)) ω.1 w ω.2) :
    ∀ᵐ ω ∂sampleLaw E hG z,
      process E w (returnTime E w ω) ω = some z ∧
      (∃ δ : ℝ≥0, 0 < δ ∧ ∀ s ∈ Set.Ico (returnTime E w ω) (returnTime E w ω + δ),
        process E w s ω = some z) ∧
      Theorem16.exitTime (process E w) z ω < (returnTime E w ω : WithTop ℝ≥0) ∧
      process E w 0 ω = some z ∧ 0 < returnTime E w ω ∧
      ∀ ε : ℝ, 0 < ε → ∃ s ∈ Metric.ball (returnTime E w ω) ε,
        process E w s ω ≠ process E w (returnTime E w ω) ω := by
  filter_upwards [sampleLaw_ae_consistent E hG z, sampleLaw_ae_start E hG z,
    sampleLaw_ae_pos E hG z, hsum, sampleLaw_ae_level_one_ne E hG z, sampleLaw_ae_rec E hG z,
    ae_process_zero E hG w hw z] with ω hc h0 hpos hs hn hrec hX0
  have hu : ∀ t, process E w t ω = X (E.levelSets (E.nz z)) ω.1 w ω.2 t :=
    process_eq E w (h0 0) hc
  have hz0 : ω.1 0 0 ∈ E.levelSets (E.nz z) 0 := by
    rw [h0 0]
    exact Finset.mem_coe.mpr (E.mem_Gsub_nz z)
  have hn' : ω.1 0 1 ≠ ω.1 0 0 := by
    rw [h0 0]
    exact hn
  have hrec' : ∃ j, 0 < j ∧ ω.1 0 j = ω.1 0 0 := by
    obtain ⟨j, hj, hjz⟩ := hrec 0
    exact ⟨j, hj, by rw [hjz, h0 0]⟩
  have hm : returnTime E w ω = retTime (E.levelSets (E.nz z)) ω.1 w ω.2 :=
    returnTime_eq_of_start E w (h0 0)
  obtain ⟨hXm, ⟨δ, hδ, hIco⟩, hexit, hnc⟩ := retTime_spec (E.levelSets (E.nz z)) ω.1 w ω.2 hc
    (E.levelSets_mono _) (E.exists_mem_levelSets _) hpos hw hz0 hn' hs hrec'
  obtain ⟨he1, -⟩ := exitTime_eq_of (E.levelSets (E.nz z)) ω.1 w ω.2 hu hc
    (E.levelSets_mono _) (E.exists_mem_levelSets _) hpos hw hz0 hn'
  rw [h0 0] at he1 hXm hIco hexit
  refine ⟨?_, ⟨δ, hδ, fun s hs' => ?_⟩, ?_, hX0, ?_, ?_⟩
  · rw [hu, hm]
    exact hXm
  · rw [hm] at hs'
    rw [hu]
    exact hIco s hs'
  · show hittingAfter (process E w) {s | s ≠ some z} 0 ω < _
    rw [he1, Theorem16.toWithTop, hm]
    exact WithTop.coe_lt_coe.2 hexit
  · rw [hm]
    exact lt_of_le_of_lt zero_le hexit
  · intro ε hε
    obtain ⟨s, hs', hne⟩ := hnc ε hε
    refine ⟨s, by rw [hm]; exact hs', ?_⟩
    rw [hu, hu, hm]
    exact hne

/-- **The constructed family, killed at the return time, satisfies the printed (i)–(vi) and is
not right continuous at `∞`** (under every `P_z`). -/
theorem isReflectedWalkWeak_killed (hw : ∀ x, 0 < w x) (hmin : G.EnergyMinimizer)
    (hsum : ∀ z, ∀ᵐ ω ∂sampleLaw E hG z,
      HoldingTimesSummable (E.levelSets (E.nz z)) ω.1 w ω.2) :
    IsReflectedWalkWeak G w hmin
        (Theorem16.killFamily (processFamily E hG w) (returnTime E w)
          (measurable_returnTime E w)) ∧
      ∀ z, ¬ Theorem16.RightContinuousAtInfty
        ((Theorem16.killFamily (processFamily E hG w) (returnTime E w)
          (measurable_returnTime E w)).P z)
        (Theorem16.killFamily (processFamily E hG w) (returnTime E w)
          (measurable_returnTime E w)).X := by
  have hbase : IsReflectedWalk G w hmin (processFamily E hG w) :=
    isReflectedWalk E hG w hw hmin hsum (markovProperty E hG w hw hsum)
  have hspec := fun z => ae_returnTime_spec E hG w hw z (hsum z)
  refine ⟨Theorem16.isReflectedWalkWeak_killFamily hbase.weak (measurable_returnTime E w) ?_ ?_ ?_,
    fun z => ?_⟩
  · intro z t
    exact Theorem16.ae_ne_of_not_locallyConstant (hbase z).2.1
      ((hspec z).mono fun ω h => h.2.2.2.2.2) t
  · intro z
    exact (hspec z).mono fun ω h => h.2.2.1
  · intro z
    exact (hspec z).mono fun ω h => ⟨z, h.1, 0, h.2.2.2.2.1, h.2.2.2.1⟩
  · exact Theorem16.not_rightContinuousAtInfty_killFamily _ z
      ((hspec z).mono fun ω h => ⟨z, h.2.1⟩)

end probabilistic

end Existence

/-! ### The headline statements -/

/-- **A family satisfying the printed (i)–(vi) that is not right continuous at `∞`**, for every
countably infinite connected `G` and every energy minimiser: the constructed family with rate
function `w*` of Lemma 3.5, killed at the first-return time. -/
theorem exists_isReflectedWalkWeak_not_rightContinuousAtInfty (G : ConductanceGraph V)
    (hmin : G.EnergyMinimizer) :
    Countable V → Infinite V → G.toSimpleGraph.Connected →
      ∃ w : V → ℝ, (∀ x, 0 < w x) ∧ ∃ 𝓨 : ProcessFamily V, IsReflectedWalkWeak G w hmin 𝓨 ∧
        ∀ x : V, ¬ Theorem16.RightContinuousAtInfty (𝓨.P x) 𝓨.X := by
  intro hV hinf hG
  let _ : MeasurableSpace V := ⊤
  have _ : MeasurableSingletonClass V := ⟨fun _ => trivial⟩
  obtain ⟨E⟩ := Existence.exists_exhaustion hG
  obtain ⟨wstar, hpos, h⟩ := E.exists_rateFunction_forall hG
  have hsum : ∀ z, ∀ᵐ ω ∂Existence.sampleLaw E hG z,
      HoldingTimesSummable (E.levelSets (E.nz z)) ω.1 wstar ω.2 :=
    fun z => h wstar hpos (fun _ => le_rfl) (E.nz z) z (E.mem_Gsub_nz z)
  obtain ⟨h1, h2⟩ := Existence.isReflectedWalkWeak_killed E hG wstar hpos hmin hsum
  exact ⟨wstar, hpos, _, h1, h2⟩

/-- **Lemma 3.11 is false for the class cut out by the printed clauses** — the former hypothesis
`hR` of `theorem16`, in exactly the shape in which `theorem16` took it, with `IsReflectedWalk`
as it then read (`IsReflectedWalkWeak`): for every countably infinite connected `G` and every
energy minimiser `hmin`, it is *not* the case that every family satisfying the printed (i)–(vi)
is right continuous at `∞`.  Hence Lemma 3.11 of the paper (Assertion 1, and its right-hand
consequence `RightContinuousAtInfty`) does not hold for an arbitrary process satisfying the
printed properties (i)–(vi) of Theorem 1.6; this is the justification for completing property
(ii) in `IsReflectedWalk` (`Theorem16Statement.lean`). -/
theorem not_hR (G : ConductanceGraph V) (hmin : G.EnergyMinimizer) (hV : Countable V)
    (hinf : Infinite V) (hG : G.toSimpleGraph.Connected) :
    ¬ ∀ (w : V → ℝ) (𝓨 : ProcessFamily V), IsReflectedWalkWeak G w hmin 𝓨 →
      ∀ x : V, Theorem16.RightContinuousAtInfty (𝓨.P x) 𝓨.X := by
  intro hR
  obtain ⟨w, -, 𝓨, h𝓨, hnot⟩ :=
    exists_isReflectedWalkWeak_not_rightContinuousAtInfty G hmin hV hinf hG
  exact hnot (Classical.arbitrary V) (hR w 𝓨 h𝓨 _)

/-- **The `RightContinuousAtInfty` conjunct of `IsReflectedWalk` is not redundant**: the class
`IsReflectedWalkWeak` cut out by the printed clauses is strictly larger than `IsReflectedWalk`,
for every countably infinite connected `G` and every energy minimiser (`IsReflectedWalk.weak`
gives the inclusion, and it is not an equality).  This is the justification for the approved
completion of property (ii) in `Theorem16Statement.lean`. -/
theorem not_forall_isReflectedWalkWeak_isReflectedWalk (G : ConductanceGraph V)
    (hmin : G.EnergyMinimizer) (hV : Countable V) (hinf : Infinite V)
    (hG : G.toSimpleGraph.Connected) :
    ¬ ∀ (w : V → ℝ) (𝓨 : ProcessFamily V), IsReflectedWalkWeak G w hmin 𝓨 →
      IsReflectedWalk G w hmin 𝓨 :=
  fun h => not_hR G hmin hV hinf hG fun w 𝓨 h𝓨 x => (h w 𝓨 h𝓨 x).2.2.2.1

end ReflectedWalk
