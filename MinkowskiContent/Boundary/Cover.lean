import MinkowskiContent.Boundary.Diam
import MinkowskiContent.Coarse.CoverAPI

/-!
# (5.3): covering numbers of boundary complexes (blueprint A §A5.3; packet MA-4)

Source: [MC] §5, Lemma 5.1, (5.3) and its proof ("On every face use its full dyadic tree, and call a face bad when its
diameter in its own fixed-ratio neighborhood exceeds `ε/(2J)` … the usual pruned face trees cover `S` with at most
`J + C Σ_n B_n` terminal faces … `K_ε(S; D_X^U) ≤ C_J Σ_{n≥0} B_n`"); blueprint `blueprint/A.md` §A5.3.

**Deterministic part.** For finitely many root boxes `box (c j) (ℓ j) ⊆ U` (`j ∈ J`) and any predicate `good j n m` on
their dyadic sub-boxes such that every point of a good sub-box is `D^U`-within `ε` of the sub-box's corner:

* `internalCoverNum_le_tree` (**pruned trees**): `N_ε(S; D^U) ≤ #J + 2^d Σ_n B_n`, `B_n` = number of bad generation-`n`
  sub-boxes (`badSet`). Each point lies in the first good sub-box along its chain of sub-boxes (it exists when
  `Σ_n B_n < ∞`); such a sub-box is a root or a child of a bad sub-box (at most `2^d` children each).
* `coverExcess_le_tree`: if moreover "all roots good" forces `diam(S; D^U) ≤ ε`, then
  `K_ε := N_ε(S; D^U) − 1 ≤ (#J + 2^d) Σ_n B_n` (no additive constant at large radii).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Set Metric Filter Topology
open scoped ENNReal
open HigherDimLFPP (Rd)
open HigherDimLQGMetric (ContMetric diamIn)
open MinkowskiContent.Endgame (internalCoverNum)

namespace MinkowskiContent.Boundary

variable {d : ℕ}

/-- A grid point whose index is below `2^n` in every non-flat direction lies in the box. -/
theorem rpt_subCorner_mem_of {a ℓ : Fin d → ℝ} (hℓ : 0 ≤ ℓ) {n : ℕ} {m : Fin d → ℕ}
    (hm : ∀ i, ℓ i ≠ 0 → m i < 2 ^ n) : rpt (subCorner a ℓ n m) ∈ box a ℓ := by
  intro i
  simp only [rpt_apply, subCorner]
  by_cases hi : ℓ i = 0
  · rw [hi]; simp
  · have hm' : (m i : ℝ) ≤ 2 ^ n := by exact_mod_cast (hm i hi).le
    have h2n : (0 : ℝ) < 2 ^ n := by positivity
    have hℓi : 0 ≤ ℓ i := hℓ i
    constructor
    · have : 0 ≤ ℓ i * m i / 2 ^ n := div_nonneg (mul_nonneg hℓi (Nat.cast_nonneg _)) h2n.le
      linarith
    · have : ℓ i * m i / 2 ^ n ≤ ℓ i := by
        rw [div_le_iff₀ h2n]; nlinarith [mul_le_mul_of_nonneg_left hm' hℓi]
      linarith

theorem zero_mem_subIdx (ℓ : Fin d → ℝ) : (0 : Fin d → ℕ) ∈ subIdx ℓ 0 := by
  rw [mem_subIdx]
  intro i
  exact ⟨fun _ => rfl, fun _ => by simp⟩

theorem subIdx_smul {r : ℝ} (hr : r ≠ 0) (ℓ : Fin d → ℝ) (n : ℕ) : subIdx (r • ℓ) n = subIdx ℓ n := by
  ext m
  rw [mem_subIdx, mem_subIdx]
  refine forall_congr' fun i => ?_
  have h : (r • ℓ) i = 0 ↔ ℓ i = 0 := by simp [hr]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨fun h0 => h1 (h.2 h0), fun h0 => h2 fun h3 => h0 (h.1 h3)⟩
  · rintro ⟨h1, h2⟩
    exact ⟨fun h0 => h1 (h.1 h0), fun h0 => h2 fun h3 => h0 (h.2 h3)⟩

theorem boxDim_smul {r : ℝ} (hr : r ≠ 0) (ℓ : Fin d → ℝ) : boxDim (r • ℓ) = boxDim ℓ := by
  unfold boxDim
  congr 1
  ext i
  simp [hr]

section Tree

variable {ι : Type*}

attribute [local instance] Classical.propDecidable

/-- The bad sub-boxes of generation `n`: pairs `⟨j, m⟩` with `j ∈ J`, `m ∈ subIdx (ℓ j) n` and `¬ good j n m`. -/
def badSet (J : Finset ι) (ℓ : ι → Fin d → ℝ) (good : ι → ℕ → (Fin d → ℕ) → Prop) (n : ℕ) :
    Finset (Σ _ : ι, Fin d → ℕ) :=
  (J.sigma fun j => subIdx (ℓ j) n).filter fun p => ¬good p.1 n p.2

theorem mem_badSet {J : Finset ι} {ℓ : ι → Fin d → ℝ} {good : ι → ℕ → (Fin d → ℕ) → Prop} {n : ℕ}
    {p : Σ _ : ι, Fin d → ℕ} : p ∈ badSet J ℓ good n ↔ p.1 ∈ J ∧ p.2 ∈ subIdx (ℓ p.1) n ∧ ¬good p.1 n p.2 := by
  simp [badSet, and_assoc]

/-- **Pruned dyadic trees** (deterministic part of (5.3)): `N_ε(⋃_j box (c j) (ℓ j); D^U) ≤ #J + 2^d Σ_n B_n`, provided
every point of a good sub-box is `D^U`-within `ε` of its corner. -/
theorem internalCoverNum_le_tree {D₀ : ContMetric d} {U : Set (Rd d)} {ε : ℝ} (J : Finset ι)
    (c ℓ : ι → Fin d → ℝ) (hℓ : ∀ j ∈ J, 0 ≤ ℓ j) (hU : ∀ j ∈ J, box (c j) (ℓ j) ⊆ U)
    (good : ι → ℕ → (Fin d → ℕ) → Prop)
    (hgood : ∀ j ∈ J, ∀ n, ∀ m ∈ subIdx (ℓ j) n, good j n m →
      ∀ x ∈ box (subCorner (c j) (ℓ j) n m) (subSide (ℓ j) n),
        D₀.internal U x (rpt (subCorner (c j) (ℓ j) n m)) ≤ ENNReal.ofReal ε) :
    (internalCoverNum D₀ U ε (⋃ j ∈ J, box (c j) (ℓ j)) : ℝ≥0∞) ≤
      J.card + 2 ^ d * ∑' n, ((badSet J ℓ good n).card : ℝ≥0∞) := by
  set T := ∑' n, ((badSet J ℓ good n).card : ℝ≥0∞) with hTdef
  by_cases hTtop : T = ⊤
  · rw [hTtop, ENNReal.mul_top (pow_ne_zero _ two_ne_zero), add_top]
    exact le_top
  -- eventually there are no bad sub-boxes
  obtain ⟨n₁, hn₁⟩ : ∃ n₁, ∀ n ≥ n₁, badSet J ℓ good n = ∅ := by
    have h := (ENNReal.tendsto_atTop_zero_of_tsum_ne_top hTtop).eventually
      (gt_mem_nhds (zero_lt_one : (0 : ℝ≥0∞) < 1))
    obtain ⟨n₁, hn⟩ := eventually_atTop.1 h
    refine ⟨n₁, fun n hn' => Finset.card_eq_zero.1 ?_⟩
    have h1 : ((badSet J ℓ good n).card : ℝ≥0∞) < 1 := hn n hn'
    exact_mod_cast Nat.lt_one_iff.1 (by exact_mod_cast h1)
  have hgood₁ : ∀ j ∈ J, ∀ m ∈ subIdx (ℓ j) n₁, good j n₁ m := by
    intro j hj m hm
    by_contra hb
    have hmem : (⟨j, m⟩ : Σ _ : ι, Fin d → ℕ) ∈ badSet J ℓ good n₁ := mem_badSet.2 ⟨hj, hm, hb⟩
    rw [hn₁ n₁ le_rfl] at hmem
    exact Finset.notMem_empty _ hmem
  -- the centres
  set child : ℕ → (Σ _ : ι, Fin d → ℕ) × (Fin d → Fin 2) → Rd d := fun n p =>
    rpt (subCorner (c p.1.1) (ℓ p.1.1) (n + 1) fun i => 2 * p.1.2 i + (p.2 i : ℕ)) with hchild
  set Cen : Finset (Rd d) := J.image (fun j => rpt (c j)) ∪
    (Finset.range n₁).biUnion fun n => (badSet J ℓ good n ×ˢ Finset.univ).image (child n) with hCen
  have hCenU : (↑Cen : Set (Rd d)) ⊆ U := by
    intro y hy
    rcases Finset.mem_union.1 hy with h | h
    · obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 h
      exact hU j hj (rpt_mem_box _ (hℓ j hj))
    · obtain ⟨n, -, hn⟩ := Finset.mem_biUnion.1 h
      obtain ⟨⟨p, e⟩, hpe, rfl⟩ := Finset.mem_image.1 hn
      obtain ⟨hp, -⟩ := Finset.mem_product.1 hpe
      obtain ⟨hj, hm, -⟩ := mem_badSet.1 hp
      refine hU _ hj (rpt_subCorner_mem_of (hℓ _ hj) fun i hi => ?_)
      have h1 := ((mem_subIdx.1 hm) i).2 hi
      have h2 := (e i).isLt
      rw [pow_succ]
      omega
  -- every point is within `ε` of a centre
  have hcov : ∀ x ∈ ⋃ j ∈ J, box (c j) (ℓ j), ∃ y ∈ (↑Cen : Set (Rd d)), D₀.internal U x y ≤ ENNReal.ofReal ε := by
    intro x hx
    obtain ⟨j, hj, hxj⟩ := mem_iUnion₂.1 hx
    have hex : ∃ n, good j n (idx (c j) (ℓ j) n x) := ⟨n₁, hgood₁ j hj _ (idx_mem_subIdx _ _ _ _)⟩
    set n := Nat.find hex with hndef
    have hn : good j n (idx (c j) (ℓ j) n x) := Nat.find_spec hex
    have hnn₁ : n ≤ n₁ := Nat.find_min' hex (hgood₁ j hj _ (idx_mem_subIdx _ _ _ _))
    refine ⟨rpt (subCorner (c j) (ℓ j) n (idx (c j) (ℓ j) n x)), ?_,
      hgood j hj n _ (idx_mem_subIdx _ _ _ _) hn x (mem_subBox_idx (hℓ j hj) hxj n)⟩
    rcases Nat.eq_zero_or_eq_succ_pred n with h0 | hk
    · refine Finset.mem_union_left _ (Finset.mem_image.2 ⟨j, hj, ?_⟩)
      rw [h0, subCorner_zero _ _ _ (idx_mem_subIdx _ _ _ _)]
    · set k := n.pred with hkdef
      have hkn : k < n := by omega
      have hbad : ¬good j k (idx (c j) (ℓ j) k x) := Nat.find_min hex hkn
      have hdiv := idx_succ_div (hℓ j hj) hxj k
      refine Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨k, Finset.mem_range.2 (by omega), ?_⟩)
      refine Finset.mem_image.2 ⟨(⟨j, idx (c j) (ℓ j) k x⟩,
        fun i => ⟨idx (c j) (ℓ j) (k + 1) x i % 2, Nat.mod_lt _ two_pos⟩), ?_, ?_⟩
      · exact Finset.mem_product.2 ⟨mem_badSet.2 ⟨hj, idx_mem_subIdx _ _ _ _, hbad⟩, Finset.mem_univ _⟩
      · simp only [hchild]
        rw [hk]
        congr 2
        funext i
        rw [← hdiv]
        exact Nat.div_add_mod _ 2
  -- count the centres
  have hcard : (Cen.card : ℝ≥0∞) ≤ J.card + 2 ^ d * ∑ n ∈ Finset.range n₁, ((badSet J ℓ good n).card : ℝ≥0∞) := by
    have h1 : Cen.card ≤ J.card + ∑ n ∈ Finset.range n₁, (badSet J ℓ good n).card * 2 ^ d := by
      refine (Finset.card_union_le _ _).trans (add_le_add Finset.card_image_le ?_)
      refine Finset.card_biUnion_le.trans (Finset.sum_le_sum fun n _ => ?_)
      refine Finset.card_image_le.trans ?_
      rw [Finset.card_product, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
    calc (Cen.card : ℝ≥0∞) ≤ ((J.card + ∑ n ∈ Finset.range n₁, (badSet J ℓ good n).card * 2 ^ d : ℕ) : ℝ≥0∞) := by
          exact_mod_cast h1
      _ = J.card + 2 ^ d * ∑ n ∈ Finset.range n₁, ((badSet J ℓ good n).card : ℝ≥0∞) := by
          push_cast
          rw [Finset.mul_sum]
          congr 1
          exact Finset.sum_congr rfl fun n _ => mul_comm _ _
  calc (internalCoverNum D₀ U ε (⋃ j ∈ J, box (c j) (ℓ j)) : ℝ≥0∞)
      ≤ ((↑Cen : Set (Rd d)).encard : ℝ≥0∞) := by
        refine ENat.toENNReal_le.2 ?_
        rw [MinkowskiContent.Coarse.internalCoverNum_eq_coverCount]
        exact MinkowskiContent.Coarse.coverCount_le_encard hCenU hcov
    _ = Cen.card := by rw [Set.encard_coe_eq_coe_finsetCard]; rfl
    _ ≤ J.card + 2 ^ d * ∑ n ∈ Finset.range n₁, ((badSet J ℓ good n).card : ℝ≥0∞) := hcard
    _ ≤ J.card + 2 ^ d * T := by gcongr; exact ENNReal.sum_le_tsum _

/-- **The excess `K_ε = N_ε − 1`** (deterministic part of (5.3)): if in addition "all roots good" forces
`diam(S; D^U) ≤ ε`, then `N_ε(S; D^U) − 1 ≤ (#J + 2^d) Σ_n B_n`. -/
theorem coverExcess_le_tree {D₀ : ContMetric d} {U : Set (Rd d)} {ε : ℝ} (J : Finset ι)
    (c ℓ : ι → Fin d → ℝ) (hℓ : ∀ j ∈ J, 0 ≤ ℓ j) (hU : ∀ j ∈ J, box (c j) (ℓ j) ⊆ U)
    (good : ι → ℕ → (Fin d → ℕ) → Prop)
    (hgood : ∀ j ∈ J, ∀ n, ∀ m ∈ subIdx (ℓ j) n, good j n m →
      ∀ x ∈ box (subCorner (c j) (ℓ j) n m) (subSide (ℓ j) n),
        D₀.internal U x (rpt (subCorner (c j) (ℓ j) n m)) ≤ ENNReal.ofReal ε)
    (hroot : (∀ j ∈ J, good j 0 0) → diamIn D₀ U (⋃ j ∈ J, box (c j) (ℓ j)) ≤ ENNReal.ofReal ε) :
    (internalCoverNum D₀ U ε (⋃ j ∈ J, box (c j) (ℓ j)) : ℝ≥0∞) - 1 ≤
      (J.card + 2 ^ d) * ∑' n, ((badSet J ℓ good n).card : ℝ≥0∞) := by
  have hSU : (⋃ j ∈ J, box (c j) (ℓ j)) ⊆ U := iUnion₂_subset fun j hj => hU j hj
  by_cases hall : ∀ j ∈ J, good j 0 0
  · have h1 := MinkowskiContent.Coarse.internalCoverNum_le_one_of_diamIn_le hSU (hroot hall)
    have h1' : (internalCoverNum D₀ U ε (⋃ j ∈ J, box (c j) (ℓ j)) : ℝ≥0∞) ≤ 1 := by
      have := ENat.toENNReal_le.2 h1
      simpa using this
    rw [tsub_eq_zero_of_le h1']
    exact zero_le
  · push Not at hall
    obtain ⟨j, hj, hb⟩ := hall
    have hT : 1 ≤ ∑' n, ((badSet J ℓ good n).card : ℝ≥0∞) := by
      have hmem : (⟨j, 0⟩ : Σ _ : ι, Fin d → ℕ) ∈ badSet J ℓ good 0 :=
        mem_badSet.2 ⟨hj, zero_mem_subIdx _, hb⟩
      have h0 : (1 : ℝ≥0∞) ≤ (badSet J ℓ good 0).card := by
        exact_mod_cast Finset.card_pos.2 ⟨_, hmem⟩
      exact h0.trans (ENNReal.le_tsum (f := fun n => ((badSet J ℓ good n).card : ℝ≥0∞)) 0)
    calc (internalCoverNum D₀ U ε (⋃ j ∈ J, box (c j) (ℓ j)) : ℝ≥0∞) - 1
        ≤ internalCoverNum D₀ U ε (⋃ j ∈ J, box (c j) (ℓ j)) := tsub_le_self
      _ ≤ J.card + 2 ^ d * ∑' n, ((badSet J ℓ good n).card : ℝ≥0∞) :=
          internalCoverNum_le_tree J c ℓ hℓ hU good hgood
      _ ≤ J.card * ∑' n, ((badSet J ℓ good n).card : ℝ≥0∞) +
            2 ^ d * ∑' n, ((badSet J ℓ good n).card : ℝ≥0∞) := by
          gcongr
          exact le_mul_of_one_le_right zero_le hT
      _ = (J.card + 2 ^ d) * ∑' n, ((badSet J ℓ good n).card : ℝ≥0∞) := (add_mul _ _ _).symm

end Tree


/-! ## Probabilistic helpers -/

section Helpers

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- **Markov, capped**: if `E f^q ≤ B` then `P(f > t) ≤ min(1, B/t^q) ≤ (B/t^q)^c` for every `c ∈ [0, 1]`. -/
theorem measure_lt_le_rpow [IsProbabilityMeasure P] {f : Ω → ℝ≥0∞} (hf : AEMeasurable f P) {t : ℝ} (ht : 0 < t)
    {q : ℝ} (hq : 0 < q) {B : ℝ} (hB : 0 ≤ B) (hE : ∫⁻ ω, f ω ^ q ∂P ≤ ENNReal.ofReal B) {c : ℝ} (hc0 : 0 ≤ c)
    (hc1 : c ≤ 1) : P {ω | ENNReal.ofReal t < f ω} ≤ ENNReal.ofReal ((B / t ^ q) ^ c) := by
  have htq : 0 < t ^ q := Real.rpow_pos_of_pos ht q
  have hsub : {ω | ENNReal.ofReal t < f ω} ⊆ {ω | ENNReal.ofReal (t ^ q) ≤ f ω ^ q} := fun ω hω => by
    have h := ENNReal.rpow_le_rpow (le_of_lt (show ENNReal.ofReal t < f ω from hω)) hq.le
    rwa [ENNReal.ofReal_rpow_of_nonneg ht.le hq.le] at h
  have hM : P {ω | ENNReal.ofReal t < f ω} ≤ ENNReal.ofReal (B / t ^ q) := by
    have h1 := mul_meas_ge_le_lintegral₀ (hf.pow_const q) (ENNReal.ofReal (t ^ q))
    rw [ENNReal.ofReal_div_of_pos htq, ENNReal.le_div_iff_mul_le (Or.inl (by positivity))
      (Or.inl ENNReal.ofReal_ne_top), mul_comm]
    exact (mul_le_mul_right (measure_mono hsub) _).trans (h1.trans hE)
  have h1 : P {ω | ENNReal.ofReal t < f ω} ≤ ENNReal.ofReal (min 1 (B / t ^ q)) := by
    rw [ENNReal.ofReal_min, ENNReal.ofReal_one]
    exact le_min prob_le_one hM
  exact h1.trans (ENNReal.ofReal_le_ofReal (min_one_le_rpow (by positivity) hc0 hc1))

/-- **Moments of a count of rare events**: for null-measurable events of probability `≤ m`,
`E (Σ_{a ∈ Λ} 1_{S_a})^p ≤ #Λ^p · m` (`p ≥ 1`; the count is at most `#Λ`). -/
theorem lintegral_sum_indicator_rpow_le {α : Type*} (Λ : Finset α) {S : α → Set Ω}
    (hS : ∀ a ∈ Λ, NullMeasurableSet (S a) P) {p : ℝ} (hp : 1 ≤ p) {m : ℝ}
    (hPS : ∀ a ∈ Λ, P (S a) ≤ ENNReal.ofReal m) :
    ∫⁻ ω, (∑ a ∈ Λ, (S a).indicator 1 ω) ^ p ∂P ≤ ENNReal.ofReal ((Λ.card : ℝ) ^ p * m) := by
  have hle : ∀ ω, ∑ a ∈ Λ, (S a).indicator (1 : Ω → ℝ≥0∞) ω ≤ Λ.card := fun ω => by
    have := Finset.sum_le_card_nsmul Λ (fun a => (S a).indicator (1 : Ω → ℝ≥0∞) ω) 1 fun a _ =>
      Set.indicator_le (fun _ _ => le_rfl) ω
    simpa using this
  calc ∫⁻ ω, (∑ a ∈ Λ, (S a).indicator 1 ω) ^ p ∂P
      ≤ ∫⁻ ω, (Λ.card : ℝ≥0∞) ^ (p - 1) * ∑ a ∈ Λ, (S a).indicator 1 ω ∂P :=
        lintegral_mono fun ω => rpow_le_mul_of_le (hle ω) hp
    _ = (Λ.card : ℝ≥0∞) ^ (p - 1) * ∑ a ∈ Λ, P (S a) := by
        rw [lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg (by linarith) (ENNReal.natCast_ne_top _))]
        congr 1
        rw [lintegral_finsetSum' _ fun a ha => measurable_one.aemeasurable.indicator₀ (hS a ha)]
        exact Finset.sum_congr rfl fun a ha => lintegral_indicator_one₀ (hS a ha)
    _ ≤ (Λ.card : ℝ≥0∞) ^ (p - 1) * ∑ _a ∈ Λ, ENNReal.ofReal m := by
        gcongr with a ha
        exact hPS a ha
    _ = ENNReal.ofReal ((Λ.card : ℝ) ^ p * m) := by
        rw [Finset.sum_const, nsmul_eq_mul, ← mul_assoc]
        rcases Nat.eq_zero_or_pos Λ.card with h0 | hpos
        · rw [h0]; simp [Real.zero_rpow (by linarith : p ≠ 0)]
        · have hc : (Λ.card : ℝ≥0∞) ≠ 0 := by exact_mod_cast hpos.ne'
          rw [show (Λ.card : ℝ≥0∞) ^ (p - 1) * Λ.card = (Λ.card : ℝ≥0∞) ^ p by
              conv_rhs => rw [show p = (p - 1) + 1 by ring]
              rw [ENNReal.rpow_add _ _ hc (ENNReal.natCast_ne_top _), ENNReal.rpow_one],
            ← ENNReal.ofReal_natCast, ENNReal.ofReal_rpow_of_nonneg (Nat.cast_nonneg _) (by linarith),
            ← ENNReal.ofReal_mul (by positivity)]

end Helpers

/-- `(r/2^n)^s = r^s (2^{-s})^n`. -/
theorem div_two_pow_rpow {r : ℝ} (hr : 0 ≤ r) (n : ℕ) (s : ℝ) :
    (r / 2 ^ n) ^ s = r ^ s * (((2 : ℝ) ^ s)⁻¹) ^ n := by
  rw [Real.div_rpow hr (by positivity), ← Real.rpow_pow_comm (by norm_num), inv_pow, div_eq_mul_inv]

/-- The number of generation-`n` sub-boxes of a family of roots with at most `k` non-flat directions. -/
theorem card_sigma_subIdx_le {ι : Type*} (J : Finset ι) (ℓ : ι → Fin d → ℝ) {k : ℕ} (hk : ∀ j ∈ J, boxDim (ℓ j) ≤ k)
    (n : ℕ) : ((J.sigma fun j => subIdx (ℓ j) n).card : ℝ) ≤ J.card * ((2 : ℝ) ^ k) ^ n := by
  rw [Finset.card_sigma]
  push_cast
  calc ∑ j ∈ J, ((subIdx (ℓ j) n).card : ℝ) ≤ ∑ _j ∈ J, ((2 : ℝ) ^ k) ^ n := by
        refine Finset.sum_le_sum fun j hj => ?_
        rw [card_subIdx]
        push_cast
        calc (2 : ℝ) ^ (n * boxDim (ℓ j)) ≤ (2 : ℝ) ^ (n * k) :=
              pow_le_pow_right₀ (by norm_num) (Nat.mul_le_mul_left n (hk j hj))
          _ = ((2 : ℝ) ^ k) ^ n := by rw [← pow_mul, mul_comm]
    _ = J.card * ((2 : ℝ) ^ k) ^ n := by rw [Finset.sum_const, nsmul_eq_mul]

end MinkowskiContent.Boundary
