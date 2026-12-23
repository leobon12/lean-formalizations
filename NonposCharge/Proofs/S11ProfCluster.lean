import NonposCharge.Defs.S02
import PositiveQMetric.S03.ClusterTail

/-!
# Lemma 2.8 (`lem:clusterk`): clusters for distance at most `k`

The theorem of the library on `*`-components is applied to the blocks `Q_v = k(v + [0,1)^d) ∩ ℤ^d`.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set
open PositiveQMetric
open HigherDimLFPP.Perc
open scoped ENNReal

namespace NonposCharge.Proofs

variable {d : ℕ}

namespace Blocks

/-- The block which contains `z`. -/
def blk (k : ℕ) (z : Zd d) : Zd d := fun i => z i / (k : ℤ)

/-- The sites of the block `v`. -/
def sites (k : ℕ) (v : Zd d) : Finset (Zd d) := Fintype.piFinset fun i => Finset.Ico ((k : ℤ) * v i) (k * v i + k)

/-- The block `v` contains a bad site. -/
def badBlk {Ω : Type*} (k : ℕ) (B : Zd d → Set Ω) (v : Zd d) : Set Ω := ⋃ z ∈ sites k v, B z

theorem blk_spec {k : ℕ} (hk : 1 ≤ k) (z : Zd d) (i : Fin d) : (k : ℤ) * blk k z i ≤ z i ∧ z i < k * blk k z i + k := by
  have hk' : (0 : ℤ) < k := by exact_mod_cast hk
  exact ⟨Int.mul_ediv_self_le hk'.ne', Int.lt_mul_ediv_self_add hk'⟩

theorem mem_sites {k : ℕ} {z v : Zd d} : z ∈ sites k v ↔ ∀ i, (k : ℤ) * v i ≤ z i ∧ z i < k * v i + k := by
  simp [sites, Fintype.mem_piFinset]

theorem mem_badBlk {Ω : Type*} {k : ℕ} (hk : 1 ≤ k) {B : Zd d → Set Ω} {z : Zd d} {ω : Ω} (h : ω ∈ B z) : ω ∈ badBlk k B (blk k z) :=
  mem_iUnion₂.2 ⟨z, mem_sites.2 (blk_spec hk z), h⟩

theorem card_sites (k : ℕ) (v : Zd d) : (sites k v).card = k ^ d := by
  simp [sites, Fintype.card_piFinset]

/-- A coordinate estimate: sites in the blocks `v, v'` differ by at least `k|v-v'| - (k-1)` and at most `k|v-v'| + (k-1)`. -/
theorem abs_sub_bounds {k x y a b : ℤ} (hx : k * a ≤ x ∧ x < k * a + k) (hy : k * b ≤ y ∧ y < k * b + k) :
    k * |a - b| - (k - 1) ≤ |x - y| ∧ |x - y| ≤ k * |a - b| + (k - 1) := by
  have hk : 0 < k := by linarith [hx.1, hx.2]
  rw [show k * |a - b| = |k * a - k * b| by rw [← mul_sub, abs_mul, abs_of_pos hk]]
  constructor <;> cases abs_cases (x - y) <;> cases abs_cases (k * a - k * b) <;> omega

theorem finiteRange {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {B : Zd d → Set Ω} {R₀ : ℝ} (hR₀ : 0 ≤ R₀) {k : ℕ} (hk : 1 ≤ k)
    (h : FiniteRangeLabels P B R₀) : FiniteRangeLabels P (badBlk k B) (R₀ + 1) := by
  intro A C hAC
  have hle : ∀ A : Set (Zd d), labelSigma (badBlk k B) A ≤ labelSigma B {z | ∃ v ∈ A, z ∈ sites k v} := fun A => by
    refine MeasurableSpace.generateFrom_le ?_
    rintro _ ⟨v, hv, rfl⟩
    exact Finset.measurableSet_biUnion _ fun z hz => MeasurableSpace.measurableSet_generateFrom ⟨z, ⟨v, hv, hz⟩, rfl⟩
  refine indep_of_indep_of_le_left (indep_of_indep_of_le_right (h _ _ ?_) (hle C)) (hle A)
  rintro x ⟨v, hv, hx⟩ y ⟨w, hw, hy⟩
  obtain ⟨i, hi⟩ := hAC v hv w hw
  refine ⟨i, ?_⟩
  have h1 := (abs_sub_bounds (mem_sites.1 hx i) (mem_sites.1 hy i)).1
  have h2 : (k : ℝ) * |(v i : ℝ) - w i| - (k - 1) ≤ |(x i : ℝ) - y i| := by exact_mod_cast h1
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  nlinarith

/-- A bad `k`-component of diameter `≥ l` gives a bad `*`-component of blocks of diameter `≥ l/k - 1`. -/
theorem subset_large {Ω : Type*} {B : Zd d → Set Ω} {k : ℕ} (hk : 1 ≤ k) (A : Finset (Zd d)) (l : ℝ) :
    largeBadKComponent k B A l ⊆ largeBadComponent (badBlk k B) (A.image (blk k)) (max (l / k - 1) 0) := by
  rintro ω ⟨z, hzA, hz, u, v, hu, hv, i, hi⟩
  let O : Set (Zd d) := {w | ω ∉ badBlk k B w}
  have hbad : ∀ {w}, ω ∈ B w → blk k w ∈ Oᶜ := fun h h' => h' (mem_badBlk hk h)
  have hpath : ∀ {u}, Relation.ReflTransGen (StepIn {w | ω ∈ B w} (KAdj k)) z u → blk k u ∈ closedComp O (blk k z) := fun {u} h => by
    change Relation.ReflTransGen (StepIn Oᶜ SAdj) (blk k z) (blk k u)
    induction h with
    | refl => exact .refl
    | @tail a b _ hab ih =>
      by_cases he : blk k a = blk k b
      · exact he ▸ ih
      · refine ih.tail ⟨hbad hab.1, hbad hab.2.1, he, fun j => ?_⟩
        have h1 := (abs_sub_bounds (blk_spec hk a j) (blk_spec hk b j)).1
        have h2 := hab.2.2.2 j
        have hk' : (0 : ℤ) < k := by exact_mod_cast hk
        by_contra! h3
        nlinarith
  refine mem_largeBadComponent_iff.2 ⟨closedComp O (blk k z), isClosedCluster_closedComp (hbad hz),
    ⟨_, Finset.mem_image_of_mem _ hzA, mem_closedComp_self O _⟩, _, hpath hu, _, hpath hv, i, max_le ?_ (abs_nonneg _)⟩
  have h1 := (abs_sub_bounds (blk_spec hk u i) (blk_spec hk v i)).2
  have h2 : |(u i : ℝ) - v i| ≤ k * |(blk k u i : ℝ) - blk k v i| + (k - 1) := by exact_mod_cast h1
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  rw [sub_le_iff_le_add, div_le_iff₀ hk']
  nlinarith

end Blocks

open Blocks

/-- **Lemma 2.8** (`lem:clusterk`). -/
theorem cluster_tail_of_dist_le (hd : 3 ≤ d) {R₀ : ℝ} (hR₀ : 0 ≤ R₀) {k : ℕ} (hk : 1 ≤ k) :
    ∃ p₀ c C : ℝ, 0 < p₀ ∧ 0 < c ∧ 0 < C ∧
      ∀ {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (B : Zd d → Set Ω),
        (∀ z, MeasurableSet (B z)) → FiniteRangeLabels P B R₀ → (∀ z, P (B z) ≤ ENNReal.ofReal p₀) →
        ∀ (a b : Zd d) (N : ℕ) (l : ℝ), (Finset.Icc a b).card ≤ N → 1 ≤ l →
          P (largeBadKComponent k B (Finset.Icc a b) l) ≤ ENNReal.ofReal (C * N * Real.exp (-c * l)) := by
  obtain ⟨p, c, C, hp, -, hc, hC, H⟩ := finite_range_cluster_tail hd (R₀ + 1) (by linarith)
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  refine ⟨p / k ^ d, c / k, C * Real.exp c, by positivity, by positivity, by positivity, fun {Ω} _ P _ B hB hfr hBp a b N l hN hl => ?_⟩
  have hblk : ∀ v, (P (badBlk k B v)).toReal ≤ p := fun v => by
    refine ENNReal.toReal_le_of_le_ofReal hp.le ?_
    calc P (badBlk k B v) ≤ ∑ z ∈ sites k v, P (B z) := measure_biUnion_finset_le _ _
      _ ≤ ∑ _z ∈ sites k v, ENNReal.ofReal (p / k ^ d) := Finset.sum_le_sum fun z _ => hBp z
      _ = ENNReal.ofReal p := by
        rw [Finset.sum_const, card_sites, ← ENNReal.ofReal_nsmul, nsmul_eq_mul]
        congr 1
        push_cast
        field_simp
  have h := H Ω P (badBlk k B) (fun v => Finset.measurableSet_biUnion _ fun z _ => hB z) (finiteRange hR₀ hk hfr) hblk
    ((Finset.Icc a b).image (blk k)) (max (l / k - 1) 0) (le_max_right _ _)
  refine (measure_mono (subset_large hk _ l)).trans ((ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ _) (by positivity)).2 (h.trans ?_))
  have h1 : (((Finset.Icc a b).image (blk k)).card : ℝ) ≤ N := by exact_mod_cast Finset.card_image_le.trans hN
  have h2 : Real.exp (-c * max (l / k - 1) 0) ≤ Real.exp c * Real.exp (-(c / k) * l) := by
    rw [← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    have := mul_le_mul_of_nonneg_left (le_max_left (l / k - 1) 0) hc.le
    have e : c / k * l = c * (l / k) := by ring
    nlinarith
  calc C * (((Finset.Icc a b).image (blk k)).card : ℝ) * Real.exp (-c * max (l / k - 1) 0)
      ≤ C * N * (Real.exp c * Real.exp (-(c / k) * l)) := by gcongr
    _ = _ := by ring

end NonposCharge.Proofs
