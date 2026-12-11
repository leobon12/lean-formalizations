import PositiveQMetric.S14.ArmEvents
import PositiveQMetric.S14.DenseBlocks
import PositiveQMetric.S12.CompactMinimum

/-!
# INDEP-1, repair F1: the intrinsic mixed-success tests and their measurability

Proposition 13.8's proof, paper text lines 3189–3212: "A curve in A is encoded in the
Polish space of Euclidean-continuous maps on [0, 1]. Its `D[A]`-Lipschitz bound N is
expressed by the countable inequalities … Their lengths are suprema over rational
partitions by Lemma A.9 … For two arms P, R the open-buffer connection cost is
`inf_j inf_{s,t∈[0,1]} E[K_j](P(s), R(t))` … For a seed use a minimum over the finite
menu and one time parameter. Hence a violating arm or pair of arms is the projection of a
Borel set in the curve/metric product space. Lemma A.8 makes the failure event analytic and
the universal success event measurable in the completion of the local block law. The strict
reserve above ensures that the intrinsic success tests, with slightly smaller constants,
imply actual paths with the displayed bounds."

The literal `S14.MixedSuccess` quantifies over all rectifiable arms and asks for attained
connector paths and a globally nonsingular seed; its measurability is not available
(finding F1). Lemma 2.9 is therefore applied, as in the paper, to the **intrinsic test**
`IntrinsicSuccess`, a predicate on *local data*:

* `dA`, `eA : X → X → [0,∞]`: the constrained metrics `D[A]`, `E[A]` on the closed test band
  `A = testBand z r` (arms are coded by Euclidean-continuous maps `unitInterval → X` with a
  rational `dA`-Lipschitz bound, `ArmOK`; their lengths are `armLen`);
* `eK j n`: continuous approximants increasing in `n` to the constrained metric `E[K_j]` on
  the `j`-th compact set of an exhaustion of the working annulus (`eKlim`);
* connectors: `inf_j inf_{t,u} E[K_j](R t, P u) < ε len_E(R) + A len_D(P)`; seeds: a point
  of `closedBall z (C r)` at internal distance `< A len_D(P)` from the D-arm and at a
  Euclidean distance `≥ 1/(n+1)` from the contact (`sepPen`), which certifies
  nonsingularity.

`uMeasurableSet_intrinsicSuccess`: for local data that are measurable functions of a code in a
standard Borel space (lower semicontinuous constrained arm metrics, continuous increasing
approximants for `E[K_j]`), the success set is **universally measurable** in the code.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

namespace PositiveQMetric.Bridges

open S14

/-- Arm codes: Euclidean-continuous maps of the unit interval. -/
abbrev ArmCodeSpace (d : ℕ) : Type := C(unitInterval, Fin d → ℝ)

/-- The arm code as a curve on `ℝ` (constant outside `[0,1]`). -/
def armPath {d : ℕ} (P : ArmCodeSpace d) : ℝ → (Fin d → ℝ) := IccExtend zero_le_one P

/-- The Borel arm test: literal endpoints, containment in the closed test band and a rational
Lipschitz bound for the constrained metric `δ` (S14's `ArmCode`). -/
def ArmOK {d : ℕ} (δ : (Fin d → ℝ) → (Fin d → ℝ) → ℝ≥0∞) (z : Fin d → ℝ) (r : ℝ)
    (P : ArmCodeSpace d) : Prop :=
  ArmCode δ {x | ‖x - z‖ = r} {x | ‖x - z‖ = 2 * r} P ∧ ∀ t, P t ∈ testBand z r

/-- The length of an arm code measured with `δ`. -/
def armLen {d : ℕ} (δ : (Fin d → ℝ) → (Fin d → ℝ) → ℝ≥0∞) (P : ArmCodeSpace d) : ℝ≥0∞ :=
  HigherDimLQGMetric.curveLengthWith δ (armPath P) 0 1

/-- The lower semicontinuous limit of the increasing approximants. -/
def eKlim {d : ℕ} (eK : ℕ → ℕ → (Fin d → ℝ) → (Fin d → ℝ) → ℝ≥0∞) (j : ℕ)
    (x y : Fin d → ℝ) : ℝ≥0∞ :=
  ⨆ n, eK j n x y

/-- Separation penalty: `⊤` when the two points are closer than `1/(n+1)`. -/
def sepPen {d : ℕ} (n : ℕ) (x y : Fin d → ℝ) : ℝ≥0∞ :=
  if ‖x - y‖ < 1 / ((n : ℝ) + 1) then ⊤ else 0

/-- Continuous approximants of the separation penalty. -/
def sepPenApprox {d : ℕ} (n k : ℕ) (x y : Fin d → ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal ((k : ℝ) * (1 / ((n : ℝ) + 1) - ‖x - y‖))

/-- **The intrinsic mixed-success test** with coefficients `(ε, A)` and seed range `C` at the
annulus `(z, r)`, on local data `(dA, eA, eK)`. -/
def IntrinsicSuccess {d : ℕ} (dA eA : (Fin d → ℝ) → (Fin d → ℝ) → ℝ≥0∞)
    (eK : ℕ → ℕ → (Fin d → ℝ) → (Fin d → ℝ) → ℝ≥0∞) (ε A C : ℝ) (z : Fin d → ℝ) (r : ℝ) :
    Prop :=
  (∀ P R : ArmCodeSpace d, ArmOK dA z r P → ArmOK eA z r R →
    ∃ j : ℕ, ∃ t u : unitInterval, eKlim eK j (R t) (P u) <
      ENNReal.ofReal ε * armLen eA R + ENNReal.ofReal A * armLen dA P) ∧
  (∀ P : ArmCodeSpace d, ArmOK dA z r P →
    ∃ j n : ℕ, ∃ q ∈ Metric.closedBall z (C * r), ∃ u : unitInterval,
      eKlim eK j q (P u) + sepPen n q (P u) < ENNReal.ofReal A * armLen dA P)

/-! ### Elementary facts about the penalty -/

theorem continuous_sepPenApprox {d : ℕ} (n k : ℕ) :
    Continuous (fun xy : (Fin d → ℝ) × (Fin d → ℝ) => sepPenApprox n k xy.1 xy.2) := by
  unfold sepPenApprox
  exact ENNReal.continuous_ofReal.comp (continuous_const.mul
    (continuous_const.sub (continuous_norm.comp (continuous_fst.sub continuous_snd))))

theorem continuous_sepPenApprox_comp {d : ℕ} {α : Type*} [TopologicalSpace α] (n k : ℕ)
    {f g : α → (Fin d → ℝ)} (hf : Continuous f) (hg : Continuous g) :
    Continuous (fun a => sepPenApprox n k (f a) (g a)) := by
  unfold sepPenApprox
  exact ENNReal.continuous_ofReal.comp (continuous_const.mul
    (continuous_const.sub (continuous_norm.comp (hf.sub hg))))

theorem measurable_sepPenApprox_comp {d : ℕ} {α : Type*} [MeasurableSpace α] (n k : ℕ)
    {f g : α → (Fin d → ℝ)} (hf : Measurable f) (hg : Measurable g) :
    Measurable (fun a => sepPenApprox n k (f a) (g a)) := by
  unfold sepPenApprox
  exact ENNReal.measurable_ofReal.comp (measurable_const.mul
    (measurable_const.sub (measurable_norm.comp (hf.sub hg))))

theorem monotone_sepPenApprox {d : ℕ} (n : ℕ) (x y : Fin d → ℝ) :
    Monotone (fun k => sepPenApprox n k x y) := by
  intro k l hkl
  dsimp only [sepPenApprox]
  by_cases h : 0 ≤ 1 / ((n : ℝ) + 1) - ‖x - y‖
  · exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (by exact_mod_cast hkl) h)
  · push Not at h
    rw [ENNReal.ofReal_of_nonpos (mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) h.le)]
    exact bot_le

theorem iSup_sepPenApprox {d : ℕ} (n : ℕ) (x y : Fin d → ℝ) :
    ⨆ k, sepPenApprox n k x y = sepPen n x y := by
  unfold sepPenApprox sepPen
  split_ifs with h
  · have hpos : 0 < 1 / ((n : ℝ) + 1) - ‖x - y‖ := sub_pos.mpr h
    refine top_unique (le_of_forall_lt fun c hc => ?_)
    obtain ⟨k, hk⟩ := exists_nat_gt (c.toReal / (1 / ((n : ℝ) + 1) - ‖x - y‖))
    refine lt_of_lt_of_le ?_ (le_iSup _ k)
    have hct : c ≠ ⊤ := hc.ne
    rw [← ENNReal.ofReal_toReal hct]
    apply (ENNReal.ofReal_lt_ofReal_iff_of_nonneg ENNReal.toReal_nonneg).mpr
    rwa [div_lt_iff₀ hpos] at hk
  · push Not at h
    refine le_antisymm (iSup_le fun k => ?_) bot_le
    rw [ENNReal.ofReal_of_nonpos]
    exact mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) (sub_nonpos.mpr h)

theorem sepPen_eq_zero_iff {d : ℕ} (n : ℕ) (x y : Fin d → ℝ) :
    sepPen n x y = 0 ↔ 1 / ((n : ℝ) + 1) ≤ ‖x - y‖ := by
  unfold sepPen
  split_ifs with h
  · simp only [ENNReal.top_ne_zero, false_iff, not_le]
    exact h
  · simp only [true_iff]
    exact not_lt.mp h

/-! ### Universal measurability -/

variable {d : ℕ}

/-- The arm test is Borel jointly in the code of the local data and the arm code. -/
theorem measurableSet_armOK {S : Type*} [MeasurableSpace S]
    (δ : S → (Fin d → ℝ) → (Fin d → ℝ) → ℝ≥0∞)
    (hδt : ∀ s, LowerSemicontinuous (fun xy : (Fin d → ℝ) × (Fin d → ℝ) => δ s xy.1 xy.2))
    (hδm : Measurable (fun p : S × ((Fin d → ℝ) × (Fin d → ℝ)) => δ p.1 p.2.1 p.2.2))
    (z : Fin d → ℝ) (r : ℝ) :
    MeasurableSet {p : S × ArmCodeSpace d | ArmOK (δ p.1) z r p.2} := by
  have h1 := measurableSet_armCode (X := Fin d → ℝ) δ hδt hδm {x | ‖x - z‖ = r}
    {x | ‖x - z‖ = 2 * r}
    (measurableSet_eq_fun (continuous_norm.comp (continuous_id.sub continuous_const)).measurable
      measurable_const)
    (measurableSet_eq_fun (continuous_norm.comp (continuous_id.sub continuous_const)).measurable
      measurable_const)
  have hband : IsClosed (testBand z r) := by
    unfold testBand
    exact (isClosed_le continuous_const (continuous_norm.comp (continuous_id.sub
      continuous_const))).inter (isClosed_le (continuous_norm.comp (continuous_id.sub
        continuous_const)) continuous_const)
  have hcl : IsClosed {P : ArmCodeSpace d | ∀ t, P t ∈ testBand z r} := by
    have : {P : ArmCodeSpace d | ∀ t, P t ∈ testBand z r} =
        ⋂ t, (fun P : ArmCodeSpace d => P t) ⁻¹' testBand z r := by
      ext P; simp only [mem_ofPred_eq, mem_iInter, mem_preimage]
    rw [this]
    exact isClosed_iInter fun t => hband.preimage (continuous_eval_const t)
  have h2 : MeasurableSet {p : S × ArmCodeSpace d | ∀ t, p.2 t ∈ testBand z r} :=
    measurable_snd hcl.measurableSet
  have heq : {p : S × ArmCodeSpace d | ArmOK (δ p.1) z r p.2} =
      {p : S × ArmCodeSpace d | ArmCode (δ p.1) {x | ‖x - z‖ = r} {x | ‖x - z‖ = 2 * r} p.2} ∩
        {p : S × ArmCodeSpace d | ∀ t, p.2 t ∈ testBand z r} := rfl
  rw [heq]
  exact h1.inter h2

/-- Arm lengths are Borel jointly in the code and the arm. -/
theorem measurable_armLen {S : Type*} [MeasurableSpace S]
    (δ : S → (Fin d → ℝ) → (Fin d → ℝ) → ℝ≥0∞)
    (hδt : ∀ s, LowerSemicontinuous (fun xy : (Fin d → ℝ) × (Fin d → ℝ) => δ s xy.1 xy.2))
    (hδm : Measurable (fun p : S × ((Fin d → ℝ) × (Fin d → ℝ)) => δ p.1 p.2.1 p.2.2)) :
    Measurable (fun p : S × ArmCodeSpace d => armLen (δ p.1) p.2) :=
  measurable_armCode_length (X := Fin d → ℝ) δ hδt hδm

/-- The connector relation is Borel jointly in the code and the two arm codes. -/
theorem measurableSet_connect {S : Type*} [MeasurableSpace S]
    (dA eA : S → (Fin d → ℝ) → (Fin d → ℝ) → ℝ≥0∞)
    (eK : S → ℕ → ℕ → (Fin d → ℝ) → (Fin d → ℝ) → ℝ≥0∞)
    (hdAt : ∀ s, LowerSemicontinuous (fun xy : (Fin d → ℝ) × (Fin d → ℝ) => dA s xy.1 xy.2))
    (hdAm : Measurable (fun p : S × ((Fin d → ℝ) × (Fin d → ℝ)) => dA p.1 p.2.1 p.2.2))
    (heAt : ∀ s, LowerSemicontinuous (fun xy : (Fin d → ℝ) × (Fin d → ℝ) => eA s xy.1 xy.2))
    (heAm : Measurable (fun p : S × ((Fin d → ℝ) × (Fin d → ℝ)) => eA p.1 p.2.1 p.2.2))
    (heKt : ∀ s j n, Continuous (fun xy : (Fin d → ℝ) × (Fin d → ℝ) => eK s j n xy.1 xy.2))
    (heKm : ∀ j n, Measurable (fun p : S × ((Fin d → ℝ) × (Fin d → ℝ)) =>
      eK p.1 j n p.2.1 p.2.2))
    (heKmono : ∀ s j x y, Monotone (fun n => eK s j n x y)) (ε A : ℝ) :
    MeasurableSet {p : S × (ArmCodeSpace d × ArmCodeSpace d) |
      ∃ j : ℕ, ∃ t u : unitInterval, eKlim (eK p.1) j (p.2.2 t) (p.2.1 u) <
        ENNReal.ofReal ε * armLen (eA p.1) p.2.2 + ENNReal.ofReal A * armLen (dA p.1) p.2.1} := by
  have hev : ∀ t : unitInterval, Measurable (fun P : ArmCodeSpace d => P t) :=
    fun t => (continuous_eval_const t).measurable
  have hLD := measurable_armLen dA hdAt hdAm
  have hLE := measurable_armLen eA heAt heAm
  have hcost : Measurable (fun p : S × (ArmCodeSpace d × ArmCodeSpace d) =>
      ENNReal.ofReal ε * armLen (eA p.1) p.2.2 + ENNReal.ofReal A * armLen (dA p.1) p.2.1) :=
    (measurable_const.mul (hLE.comp (measurable_fst.prodMk measurable_snd.snd))).add
      (measurable_const.mul (hLD.comp (measurable_fst.prodMk measurable_snd.fst)))
  have hinf : ∀ j : ℕ, Measurable (fun p : S × (ArmCodeSpace d × ArmCodeSpace d) =>
      ⨅ x ∈ (univ : Set (unitInterval × unitInterval)),
        ⨆ n, eK p.1 j n (p.2.2 x.1) (p.2.1 x.2)) := by
    intro j
    let F : S × (ArmCodeSpace d × ArmCodeSpace d) → ℕ → unitInterval × unitInterval → ℝ≥0∞ :=
      fun p n x => eK p.1 j n (p.2.2 x.1) (p.2.1 x.2)
    have hc : ∀ p n, Continuous (F p n) := fun p n =>
      (heKt p.1 j n).comp ((p.2.2.continuous.comp continuous_fst).prodMk
        (p.2.1.continuous.comp continuous_snd))
    have hm : ∀ n x, Measurable (fun p => F p n x) := fun n x =>
      (heKm j n).comp (measurable_fst.prodMk
        (((hev x.1).comp measurable_snd.snd).prodMk ((hev x.2).comp measurable_snd.fst)))
    have hmono : ∀ p x, Monotone (fun n => F p n x) := fun p x => heKmono p.1 j _ _
    exact measurable_compact_iInf_iSup isCompact_univ F hc hm hmono
  have hset : {p : S × (ArmCodeSpace d × ArmCodeSpace d) |
      ∃ j : ℕ, ∃ t u : unitInterval, eKlim (eK p.1) j (p.2.2 t) (p.2.1 u) <
        ENNReal.ofReal ε * armLen (eA p.1) p.2.2 + ENNReal.ofReal A * armLen (dA p.1) p.2.1} =
      ⋃ j : ℕ, {p | (⨅ x ∈ (univ : Set (unitInterval × unitInterval)),
        ⨆ n, eK p.1 j n (p.2.2 x.1) (p.2.1 x.2)) <
          ENNReal.ofReal ε * armLen (eA p.1) p.2.2 +
            ENNReal.ofReal A * armLen (dA p.1) p.2.1} := by
    ext p
    simp only [mem_ofPred_eq, mem_iUnion, eKlim, mem_univ, iInf_pos, iInf_lt_iff, Prod.exists]
  rw [hset]
  exact MeasurableSet.iUnion fun j => measurableSet_lt (hinf j) hcost

/-- The seed relation is Borel jointly in the code and the arm code. -/
theorem measurableSet_seed {S : Type*} [MeasurableSpace S]
    (dA : S → (Fin d → ℝ) → (Fin d → ℝ) → ℝ≥0∞)
    (eK : S → ℕ → ℕ → (Fin d → ℝ) → (Fin d → ℝ) → ℝ≥0∞)
    (hdAt : ∀ s, LowerSemicontinuous (fun xy : (Fin d → ℝ) × (Fin d → ℝ) => dA s xy.1 xy.2))
    (hdAm : Measurable (fun p : S × ((Fin d → ℝ) × (Fin d → ℝ)) => dA p.1 p.2.1 p.2.2))
    (heKt : ∀ s j n, Continuous (fun xy : (Fin d → ℝ) × (Fin d → ℝ) => eK s j n xy.1 xy.2))
    (heKm : ∀ j n, Measurable (fun p : S × ((Fin d → ℝ) × (Fin d → ℝ)) =>
      eK p.1 j n p.2.1 p.2.2))
    (heKmono : ∀ s j x y, Monotone (fun n => eK s j n x y)) (A C : ℝ) (z : Fin d → ℝ) (r : ℝ) :
    MeasurableSet {p : S × ArmCodeSpace d |
      ∃ j n : ℕ, ∃ q ∈ Metric.closedBall z (C * r), ∃ u : unitInterval,
        eKlim (eK p.1) j q (p.2 u) + sepPen n q (p.2 u) <
          ENNReal.ofReal A * armLen (dA p.1) p.2} := by
  have hev : ∀ t : unitInterval, Measurable (fun P : ArmCodeSpace d => P t) :=
    fun t => (continuous_eval_const t).measurable
  have hcost : Measurable (fun p : S × ArmCodeSpace d => ENNReal.ofReal A * armLen (dA p.1) p.2) :=
    measurable_const.mul (measurable_armLen dA hdAt hdAm)
  have hK : IsCompact (Metric.closedBall z (C * r) ×ˢ (univ : Set unitInterval)) :=
    (isCompact_closedBall z (C * r)).prod isCompact_univ
  have hinf : ∀ j n : ℕ, Measurable (fun p : S × ArmCodeSpace d =>
      ⨅ x ∈ Metric.closedBall z (C * r) ×ˢ (univ : Set unitInterval),
        ⨆ k, (eK p.1 j k x.1 (p.2 x.2) + sepPenApprox n k x.1 (p.2 x.2))) := by
    intro j n
    have hc : ∀ (p : S × ArmCodeSpace d) (k : ℕ), Continuous (fun x : (Fin d → ℝ) × unitInterval =>
        eK p.1 j k x.1 (p.2 x.2) + sepPenApprox n k x.1 (p.2 x.2)) := by
      intro p k
      have hcp : Continuous (fun x : (Fin d → ℝ) × unitInterval => (x.1, p.2 x.2)) :=
        continuous_fst.prodMk (p.2.continuous.comp continuous_snd)
      have h1 : Continuous (fun x : (Fin d → ℝ) × unitInterval => eK p.1 j k x.1 (p.2 x.2)) :=
        (heKt p.1 j k).comp hcp
      have h2 : Continuous (fun x : (Fin d → ℝ) × unitInterval =>
          sepPenApprox n k x.1 (p.2 x.2)) :=
        continuous_sepPenApprox_comp n k continuous_fst (p.2.continuous.comp continuous_snd)
      exact h1.add h2
    have hm : ∀ (k : ℕ) (x : (Fin d → ℝ) × unitInterval), Measurable (fun p : S × ArmCodeSpace d =>
        eK p.1 j k x.1 (p.2 x.2) + sepPenApprox n k x.1 (p.2 x.2)) := by
      intro k x
      have hx2 : Measurable (fun p : S × ArmCodeSpace d => p.2 x.2) := (hev x.2).comp measurable_snd
      have hmp : Measurable (fun p : S × ArmCodeSpace d => (p.1, (x.1, p.2 x.2))) :=
        measurable_fst.prodMk (measurable_const.prodMk hx2)
      have h1 : Measurable (fun p : S × ArmCodeSpace d => eK p.1 j k x.1 (p.2 x.2)) :=
        (heKm j k).comp hmp
      have h2 : Measurable (fun p : S × ArmCodeSpace d => sepPenApprox n k x.1 (p.2 x.2)) :=
        measurable_sepPenApprox_comp n k measurable_const hx2
      exact h1.add h2
    have hmono : ∀ (p : S × ArmCodeSpace d) (x : (Fin d → ℝ) × unitInterval),
        Monotone (fun k => eK p.1 j k x.1 (p.2 x.2) + sepPenApprox n k x.1 (p.2 x.2)) :=
      fun p x => (heKmono p.1 j _ _).add (monotone_sepPenApprox n _ _)
    have key := measurable_compact_iInf_iSup (Ω := S × ArmCodeSpace d)
      (X := (Fin d → ℝ) × unitInterval) hK
      (fun p k x => eK p.1 j k x.1 (p.2 x.2) + sepPenApprox n k x.1 (p.2 x.2)) hc hm hmono
    exact key
  have hsup : ∀ (p : S × ArmCodeSpace d) (j n : ℕ) (q : Fin d → ℝ) (u : unitInterval),
      ⨆ k, (eK p.1 j k q (p.2 u) + sepPenApprox n k q (p.2 u)) =
        eKlim (eK p.1) j q (p.2 u) + sepPen n q (p.2 u) := by
    intro p j n q u
    rw [eKlim, ← iSup_sepPenApprox n]
    exact (ENNReal.iSup_add_iSup_of_monotone (heKmono p.1 j _ _)
      (monotone_sepPenApprox n _ _)).symm
  have hset : {p : S × ArmCodeSpace d |
      ∃ j n : ℕ, ∃ q ∈ Metric.closedBall z (C * r), ∃ u : unitInterval,
        eKlim (eK p.1) j q (p.2 u) + sepPen n q (p.2 u) <
          ENNReal.ofReal A * armLen (dA p.1) p.2} =
      ⋃ j : ℕ, ⋃ n : ℕ, {p | (⨅ x ∈ Metric.closedBall z (C * r) ×ˢ (univ : Set unitInterval),
        ⨆ k, (eK p.1 j k x.1 (p.2 x.2) + sepPenApprox n k x.1 (p.2 x.2))) <
          ENNReal.ofReal A * armLen (dA p.1) p.2} := by
    ext p
    simp only [mem_ofPred_eq, mem_iUnion, iInf_lt_iff, mem_prod, mem_univ, and_true,
      exists_prop, Prod.exists]
    constructor
    · rintro ⟨j, n, q, hq, u, h⟩
      exact ⟨j, n, q, u, hq, by rw [hsup]; exact h⟩
    · rintro ⟨j, n, q, u, hq, h⟩
      exact ⟨j, n, q, hq, u, by rw [← hsup]; exact h⟩
  rw [hset]
  exact MeasurableSet.iUnion fun j => MeasurableSet.iUnion fun n =>
    measurableSet_lt (hinf j n) hcost

/-- **The intrinsic success set is universally measurable in the code.** -/
theorem uMeasurableSet_intrinsicSuccess {S : Type*} [MeasurableSpace S] [StandardBorelSpace S]
    (dA eA : S → (Fin d → ℝ) → (Fin d → ℝ) → ℝ≥0∞)
    (eK : S → ℕ → ℕ → (Fin d → ℝ) → (Fin d → ℝ) → ℝ≥0∞)
    (hdAt : ∀ s, LowerSemicontinuous (fun xy : (Fin d → ℝ) × (Fin d → ℝ) => dA s xy.1 xy.2))
    (hdAm : Measurable (fun p : S × ((Fin d → ℝ) × (Fin d → ℝ)) => dA p.1 p.2.1 p.2.2))
    (heAt : ∀ s, LowerSemicontinuous (fun xy : (Fin d → ℝ) × (Fin d → ℝ) => eA s xy.1 xy.2))
    (heAm : Measurable (fun p : S × ((Fin d → ℝ) × (Fin d → ℝ)) => eA p.1 p.2.1 p.2.2))
    (heKt : ∀ s j n, Continuous (fun xy : (Fin d → ℝ) × (Fin d → ℝ) => eK s j n xy.1 xy.2))
    (heKm : ∀ j n, Measurable (fun p : S × ((Fin d → ℝ) × (Fin d → ℝ)) =>
      eK p.1 j n p.2.1 p.2.2))
    (heKmono : ∀ s j x y, Monotone (fun n => eK s j n x y))
    (ε A C : ℝ) (z : Fin d → ℝ) (r : ℝ) :
    LQGMetric.UMeasurableSet {s | IntrinsicSuccess (dA s) (eA s) (eK s) ε A C z r} :=
  S14.allArm_success_universallyMeasurable
    (armD := fun s P => ArmOK (dA s) z r P) (armE := fun s P => ArmOK (eA s) z r P)
    (connect := fun s P R => ∃ j : ℕ, ∃ t u : unitInterval, eKlim (eK s) j (R t) (P u) <
      ENNReal.ofReal ε * armLen (eA s) R + ENNReal.ofReal A * armLen (dA s) P)
    (seed := fun s P => ∃ j n : ℕ, ∃ q ∈ Metric.closedBall z (C * r), ∃ u : unitInterval,
      eKlim (eK s) j q (P u) + sepPen n q (P u) < ENNReal.ofReal A * armLen (dA s) P)
    (measurableSet_armOK dA hdAt hdAm z r) (measurableSet_armOK eA heAt heAm z r)
    (measurableSet_connect dA eA eK hdAt hdAm heAt heAm heKt heKm heKmono ε A)
    (measurableSet_seed dA eK hdAt hdAm heKt heKm heKmono A C z r)

/-- The intrinsic failure set is universally measurable as well. -/
theorem uMeasurableSet_intrinsicFailure {S : Type*} [MeasurableSpace S] [StandardBorelSpace S]
    (dA eA : S → (Fin d → ℝ) → (Fin d → ℝ) → ℝ≥0∞)
    (eK : S → ℕ → ℕ → (Fin d → ℝ) → (Fin d → ℝ) → ℝ≥0∞)
    (hdAt : ∀ s, LowerSemicontinuous (fun xy : (Fin d → ℝ) × (Fin d → ℝ) => dA s xy.1 xy.2))
    (hdAm : Measurable (fun p : S × ((Fin d → ℝ) × (Fin d → ℝ)) => dA p.1 p.2.1 p.2.2))
    (heAt : ∀ s, LowerSemicontinuous (fun xy : (Fin d → ℝ) × (Fin d → ℝ) => eA s xy.1 xy.2))
    (heAm : Measurable (fun p : S × ((Fin d → ℝ) × (Fin d → ℝ)) => eA p.1 p.2.1 p.2.2))
    (heKt : ∀ s j n, Continuous (fun xy : (Fin d → ℝ) × (Fin d → ℝ) => eK s j n xy.1 xy.2))
    (heKm : ∀ j n, Measurable (fun p : S × ((Fin d → ℝ) × (Fin d → ℝ)) =>
      eK p.1 j n p.2.1 p.2.2))
    (heKmono : ∀ s j x y, Monotone (fun n => eK s j n x y))
    (ε A C : ℝ) (z : Fin d → ℝ) (r : ℝ) :
    LQGMetric.UMeasurableSet {s | ¬ IntrinsicSuccess (dA s) (eA s) (eK s) ε A C z r} :=
  fun μ hμ => (uMeasurableSet_intrinsicSuccess dA eA eK hdAt hdAm heAt heAm heKt heKm heKmono
    ε A C z r μ hμ).compl

end PositiveQMetric.Bridges

#print axioms PositiveQMetric.Bridges.iSup_sepPenApprox
#print axioms PositiveQMetric.Bridges.measurableSet_armOK
#print axioms PositiveQMetric.Bridges.uMeasurableSet_intrinsicSuccess
#print axioms PositiveQMetric.Bridges.uMeasurableSet_intrinsicFailure
