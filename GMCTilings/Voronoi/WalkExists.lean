import GMCTilings.Voronoi.Good
import GMCTilings.Prototype.Walk

/-!
# Existence of the walk law

`exists_isWalkLaw'`: on a countable set of nuclei with `0 < π < ∞` the walk exists (ARCHITECTURE §3.3, item 14; T1 Definition 1.O).

The construction avoids `Kernel.traj`. On the product space `(S × ℕ → S)` with independent coordinates `Y_{v,k} ∼ a(v,·)/π(v)`, put `X_0 = o` and `X_{n+1} = Y_{X_n, n}`.
For a path `v_0, …, v_n` in `S` with `v_0 = o`, the cylinder is `{Y_{v_i, i} = v_{i+1}, i < n}`, and these coordinates are distinct, so its probability is the product of
the jump probabilities.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal

namespace GMCTilings.Voronoi

open BouRabeeGwynne ParameterizedWalk

variable {d : ℕ} {S : Set (Euc d)} {o : Euc d}

/-- The jump probabilities out of a nucleus with `0 < π < ∞` sum to one. -/
lemma tsum_jumpProb_eq_one {v : Euc d} (hv : v ∈ S) (h0 : voronoiPi S v ≠ 0) (htop : voronoiPi S v ≠ ⊤) :
    ∑' w : S, jumpProb S v w = 1 := by
  classical
  have hterm : ∀ w : S, jumpProb S v w = (if (w : Euc d) = v then 0 else voronoiCond S v w) * (voronoiPi S v)⁻¹ := by
    intro w
    by_cases hw : (w : Euc d) = v
    · simp [jumpProb, hw]
    · simp [jumpProb, hw, hv, w.2, div_eq_mul_inv]
  simp_rw [hterm]
  rw [ENNReal.tsum_mul_right]
  have : voronoiPi S v = ∑' w : S, if (w : Euc d) = v then 0 else voronoiCond S v w := by
    simp only [voronoiPi]
  rw [← this]
  exact ENNReal.mul_inv_cancel h0 htop

/-- The law of one jump from `v`. -/
noncomputable def jumpLaw (S : Set (Euc d)) (v : Euc d) : Measure S :=
  Measure.sum fun w : S => jumpProb S v w • Measure.dirac w

section Chain

variable (hS : S.Countable)

include hS in
lemma jumpLaw_singleton (v : Euc d) (w : S) : jumpLaw S v {w} = jumpProb S v w := by
  classical
  have : Countable S := hS.to_subtype
  rw [jumpLaw, Measure.sum_apply _ (measurableSet_singleton w), tsum_eq_single w]
  · simp
  · intro u hu
    simp [Measure.dirac_apply' _ (measurableSet_singleton w), hu]

include hS in
lemma isProbabilityMeasure_jumpLaw {v : Euc d} (hv : v ∈ S) (h0 : voronoiPi S v ≠ 0) (htop : voronoiPi S v ≠ ⊤) :
    IsProbabilityMeasure (jumpLaw S v) := by
  have : Countable S := hS.to_subtype
  refine ⟨?_⟩
  rw [jumpLaw, Measure.sum_apply _ MeasurableSet.univ]
  simp only [Measure.smul_apply, measure_univ, smul_eq_mul, mul_one]
  exact tsum_jumpProb_eq_one hv h0 htop

/-- The chain driven by the table `ω`. -/
def tableChain (ho : o ∈ S) (ω : S × ℕ → S) : ℕ → S
  | 0 => ⟨o, ho⟩
  | n + 1 => ω (tableChain ho ω n, n)

include hS in
lemma measurable_tableChain (ho : o ∈ S) (n : ℕ) : Measurable fun ω : S × ℕ → S => tableChain ho ω n := by
  have : Countable S := hS.to_subtype
  induction n with
  | zero => exact measurable_const
  | succ n ih =>
    refine measurable_to_countable' fun w => ?_
    have hset : (fun ω : S × ℕ → S => tableChain ho ω (n + 1)) ⁻¹' {w} =
        ⋃ u : S, (fun ω => tableChain ho ω n) ⁻¹' {u} ∩ (fun ω : S × ℕ → S => ω (u, n)) ⁻¹' {w} := by
      ext ω
      simp only [mem_preimage, mem_singleton_iff, tableChain, mem_iUnion, mem_inter_iff]
      exact ⟨fun h => ⟨_, rfl, h⟩, fun ⟨u, hu, h⟩ => by rw [hu]; exact h⟩
    rw [hset]
    exact MeasurableSet.iUnion fun u => (ih (measurableSet_singleton u)).inter
      (measurable_pi_apply (u, n) (measurableSet_singleton w))

/-- The cylinder of a path in `S` is a cylinder of the table. -/
lemma tableChain_path_iff (ho : o ∈ S) (ω : S × ℕ → S) {n : ℕ} (u : ℕ → S) (hu0 : (u 0 : Euc d) = o) :
    (∀ i ≤ n, tableChain ho ω i = u i) ↔ ∀ i < n, ω (u i, i) = u (i + 1) := by
  have hstart : tableChain ho ω 0 = u 0 := Subtype.ext hu0.symm
  induction n with
  | zero => simp [hstart]
  | succ n ih =>
    constructor
    · intro h i hi
      have hi' : i ≤ n := Nat.lt_succ_iff.1 hi
      have h1 := h i (by omega)
      have h2 := h (i + 1) (by omega)
      rw [← h1]
      exact h2
    · intro h i hi
      rcases Nat.lt_or_ge i (n + 1) with hlt | hge
      · exact (ih.2 fun j hj => h j (by omega)) i (by omega)
      · have hin : i = n + 1 := by omega
        subst hin
        have h1 := (ih.2 fun j hj => h j (by omega)) n le_rfl
        show ω (tableChain ho ω n, n) = _
        rw [h1]
        exact h n (by omega)

end Chain

/-- **Existence of the walk** on countable nuclei with `0 < π < ∞`. -/
theorem exists_isWalkLaw' (hS : S.Countable) (ho : o ∈ S) (hπ : ∀ v ∈ S, voronoiPi S v ≠ 0 ∧ voronoiPi S v ≠ ⊤) :
    ∃ L, IsWalkLaw S o L := by
  classical
  have hcS : Countable S := hS.to_subtype
  have hprob : ∀ i : S × ℕ, IsProbabilityMeasure (jumpLaw S (i.1 : Euc d)) := fun i =>
    isProbabilityMeasure_jumpLaw hS i.1.2 (hπ _ i.1.2).1 (hπ _ i.1.2).2
  let Q : Measure (S × ℕ → S) := Measure.infinitePi fun i => jumpLaw S (i.1 : Euc d)
  have hQ : IsProbabilityMeasure Q := by
    show IsProbabilityMeasure (Measure.infinitePi _)
    infer_instance
  let X : (S × ℕ → S) → ℕ → Euc d := fun ω j => (tableChain ho ω j : Euc d)
  have hX : Measurable X := measurable_pi_iff.2 fun j =>
    measurable_subtype_coe.comp (measurable_tableChain hS ho j)
  refine ⟨Q.map X, (Measure.isProbabilityMeasure_map_iff hX.aemeasurable).2 hQ, fun n v => ?_⟩
  have hset : MeasurableSet {x : ℕ → Euc d | ∀ i ≤ n, x i = v i} := by
    have : {x : ℕ → Euc d | ∀ i ≤ n, x i = v i} = ⋂ i ∈ Finset.range (n + 1), (fun x : ℕ → Euc d => x i) ⁻¹' {v i} := by
      ext x
      simp
    rw [this]
    exact Finset.measurableSet_biInter _ fun i _ => measurable_pi_apply i (measurableSet_singleton _)
  rw [Measure.map_apply hX hset]
  by_cases hv0 : v 0 = o
  swap
  · -- wrong start
    have hempty : X ⁻¹' {x | ∀ i ≤ n, x i = v i} = ∅ := by
      ext ω
      simp only [mem_preimage, mem_ofPred_eq, mem_empty_iff_false, iff_false, not_forall]
      refine ⟨0, Nat.zero_le n, fun h => hv0 ?_⟩
      rw [← h]
      rfl
    simp [hempty, hv0]
  simp only [hv0, ite_true, one_mul]
  by_cases hall : ∀ i ≤ n, v i ∈ S
  swap
  · -- a point outside `S`
    push Not at hall
    obtain ⟨i, hin, hi⟩ := hall
    have hempty : X ⁻¹' {x | ∀ i ≤ n, x i = v i} = ∅ := by
      ext ω
      simp only [mem_preimage, mem_ofPred_eq, mem_empty_iff_false, iff_false, not_forall]
      refine ⟨i, hin, fun h => hi ?_⟩
      rw [← h]
      exact (tableChain ho ω i).2
    rw [hempty, measure_empty]
    have hi0 : i ≠ 0 := fun h => hi (by rw [h, hv0]; exact ho)
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi0
    refine (Finset.prod_eq_zero (Finset.mem_range.2 (by omega : k < n)) ?_).symm
    simp [jumpProb, show v (k + 1) ∉ S from hi]
  -- a path in `S`
  let u : ℕ → S := fun i => if h : v i ∈ S then ⟨v i, h⟩ else ⟨o, ho⟩
  have huv : ∀ i ≤ n, (u i : Euc d) = v i := fun i hi => by simp [u, hall i hi]
  have hu0 : (u 0 : Euc d) = o := by rw [huv 0 (Nat.zero_le n), hv0]
  have hcyl : X ⁻¹' {x | ∀ i ≤ n, x i = v i} = {ω | ∀ i < n, ω (u i, i) = u (i + 1)} := by
    ext ω
    rw [mem_preimage, mem_ofPred_eq, mem_ofPred_eq, ← tableChain_path_iff ho ω u hu0]
    refine forall₂_congr fun i hi => ?_
    rw [← huv i hi]
    exact Subtype.ext_iff.symm
  rw [hcyl]
  -- a finite rectangle of the table
  have hinj : Set.InjOn (fun i : ℕ => ((u i, i) : S × ℕ)) (Finset.range n : Set ℕ) := fun a _ b _ h => (Prod.ext_iff.1 h).2
  let s : Finset (S × ℕ) := (Finset.range n).image fun i => (u i, i)
  let t : (i : S × ℕ) → Set S := fun i => {u (i.2 + 1)}
  have hrect : {ω : S × ℕ → S | ∀ i < n, ω (u i, i) = u (i + 1)} = Set.pi (s : Set (S × ℕ)) t := by
    ext ω
    simp only [mem_ofPred_eq, Set.mem_pi, s, t, Finset.coe_image, Finset.coe_range, mem_image, mem_Iio, forall_exists_index, and_imp,
      forall_apply_eq_imp_iff₂, mem_singleton_iff]
  rw [hrect]
  have happ : Q (Set.pi (s : Set (S × ℕ)) t) = ∏ i ∈ s, jumpLaw S (i.1 : Euc d) (t i) :=
    Measure.infinitePi_pi _ fun _ _ => measurableSet_singleton _
  rw [happ, Finset.prod_image hinj]
  refine Finset.prod_congr rfl fun i hi => ?_
  have hi' : i < n := Finset.mem_range.1 hi
  show jumpLaw S (u i : Euc d) {u (i + 1)} = _
  rw [jumpLaw_singleton hS, huv i hi'.le, huv (i + 1) hi']

/-- **The walk exists on good nuclei** (the field `exists_walkLaw` of `GoodConfigInput`). -/
theorem exists_walkLaw_of_good {S : Set (Euc d)} (hS : IsGoodNuclei S) {o : Euc d} (ho : o ∈ S) : ∃ L, IsWalkLaw S o L := by
  have hc : S.Countable := LocFin.countable hS.locallyFinite
  exact exists_isWalkLaw' hc ho fun v hv => ⟨hS.pi_ne_zero v hv, hS.pi_ne_top v hv⟩

end GMCTilings.Voronoi
