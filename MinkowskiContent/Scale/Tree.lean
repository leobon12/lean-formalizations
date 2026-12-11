import MinkowskiContent.Scale.Cubes

/-!
# Lemma 3.1 of blueprint B: covering by maximal small subcubes (packet MB-1)

Source: [MC] §7 (the trimmed-tree inequality (7.4)), replaced for `δ > 0` by blueprint `blueprint/B.md` §3.1, Lemma 3.1.

For every cube `C = cube a s` (`s > 0`), every subdivision factor `m ≥ 1`, every radius `ε` and **every** continuous
metric `D` (no length hypothesis is needed):
`N_ε(C; D^{3C}) ≤ 1 + m^d · #𝔅`, where `𝔅` is the set of `m`-adic subcubes `C′` of `C` (all generations, `C` included)
with `diam(C′; D^{3C′}) > ε` (`cubeCount_le_badCount`; `badCount D m ε a s n` counts the bad cubes of generation `n`).
Equivalently `V_ε(C) = N_ε(C; D^{3C}) − 1 ≤ m^d #𝔅` (`cubeExcess_le_badCount`).

Proof (blueprint §3.1, organized as an induction on the depth of the bad cubes): if `C` is good, one ball suffices
(`D^{3C} ≤ D^{3C′}`, N4); if `C` is bad, split it into its `m^d` children, whose triples lie in `3C`, and apply the
induction hypothesis to each child; the bad cubes of the children at generation `n` are the bad cubes of `C` at
generation `n + 1` (`badCount_succ`, first-digit reindexing). If `#𝔅 < ∞`, the bad cubes stop at a finite depth.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped ENNReal NNReal

namespace MinkowskiContent.Scale

open HigherDimLQGMetric
open HigherDimLFPP (Rd)
open MinkowskiContent.Endgame (cube openCube tripleCube internalCoverNum)

variable {d : ℕ}

/-- The number of **bad** `m`-adic subcubes of generation `n` of `cube a s`: those `C′` with `diam(C′; D^{3C′}) > ε`. -/
def badCount (D : ContMetric d) (m : ℕ) (ε : ℝ) (a : Fin d → ℝ) (s : ℝ) (n : ℕ) : ℕ :=
  ((gen d m n).filter fun k => ENNReal.ofReal ε < cubeDiam D (subCorner a s m n k) (s / (m : ℝ) ^ n)).card

theorem badCount_eq_sum (D : ContMetric d) (m : ℕ) (ε : ℝ) (a : Fin d → ℝ) (s : ℝ) (n : ℕ) :
    (badCount D m ε a s n : ℝ≥0∞) = ∑ k ∈ gen d m n,
      if ENNReal.ofReal ε < cubeDiam D (subCorner a s m n k) (s / (m : ℝ) ^ n) then 1 else 0 := by
  rw [badCount, Finset.card_filter, Nat.cast_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  split_ifs <;> simp

theorem badCount_zero (D : ContMetric d) (m : ℕ) (ε : ℝ) (a : Fin d → ℝ) (s : ℝ) :
    badCount D m ε a s 0 = if ENNReal.ofReal ε < cubeDiam D a s then 1 else 0 := by
  rw [badCount, gen_zero, Finset.filter_singleton, subCorner_zero, pow_zero, div_one]
  split_ifs <;> simp

/-- The bad cubes of generation `n + 1` are the bad cubes of generation `n` of the children. -/
theorem badCount_succ (D : ContMetric d) {m : ℕ} (hm : 0 < m) (ε : ℝ) (a : Fin d → ℝ) (s : ℝ) (n : ℕ) :
    badCount D m ε a s (n + 1) = ∑ i ∈ gen d m 1, badCount D m ε (subCorner a s m 1 i) (s / m) n := by
  simp only [badCount, Finset.card_filter]
  rw [sum_gen_succ hm n]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun l _ => ?_
  rw [subCorner_succ a s hm.ne' n i l, side_succ]

/-- One ball suffices for a good cube inside `U ⊇ 3C`. -/
theorem internalCoverNum_le_one_of_good {D : ContMetric d} {U : Set (Rd d)} {ε : ℝ} {b : Fin d → ℝ} {t : ℝ}
    (ht : 0 < t) (hU : tripleCube b t ⊆ U) (hgood : cubeDiam D b t ≤ ENNReal.ofReal ε) :
    internalCoverNum D U ε (cube b t) ≤ 1 :=
  MinkowskiContent.Coarse.internalCoverNum_le_one_of_diamIn_le ((cube_subset_tripleCube ht).trans hU)
    ((diamIn_anti_domain D hU _).trans hgood)

/-- Finite-depth form of Lemma 3.1: if no subcube of generation `≥ N` is bad, then
`N_ε(C; D^U) ≤ 1 + m^d Σ_{n<N} #bad_n` for every `U ⊇ 3C`. -/
theorem internalCoverNum_le_of_depth (D : ContMetric d) {m : ℕ} (hm : 0 < m) (ε : ℝ) (U : Set (Rd d)) (N : ℕ) :
    ∀ (b : Fin d → ℝ) (t : ℝ), 0 < t → tripleCube b t ⊆ U → (∀ n, N ≤ n → badCount D m ε b t n = 0) →
      (internalCoverNum D U ε (cube b t) : ℝ≥0∞) ≤
        1 + (m : ℝ≥0∞) ^ d * ∑ n ∈ Finset.range N, (badCount D m ε b t n : ℝ≥0∞) := by
  induction N with
  | zero =>
    intro b t ht hU hbad
    have h0 := hbad 0 le_rfl
    rw [badCount_zero] at h0
    have hgood : cubeDiam D b t ≤ ENNReal.ofReal ε := by
      by_contra h
      rw [ite_eq_left (not_le.1 h)] at h0
      exact one_ne_zero h0
    have h1 := internalCoverNum_le_one_of_good ht hU hgood
    calc (internalCoverNum D U ε (cube b t) : ℝ≥0∞) ≤ ((1 : ℕ∞) : ℝ≥0∞) := ENat.toENNReal_le.2 h1
      _ = 1 := by simp
      _ ≤ _ := le_self_add
  | succ N ih =>
    intro b t ht hU hbad
    by_cases hgood : cubeDiam D b t ≤ ENNReal.ofReal ε
    · have h1 := internalCoverNum_le_one_of_good ht hU hgood
      calc (internalCoverNum D U ε (cube b t) : ℝ≥0∞) ≤ ((1 : ℕ∞) : ℝ≥0∞) := ENat.toENNReal_le.2 h1
        _ = 1 := by simp
        _ ≤ _ := le_self_add
    rw [not_le] at hgood
    have hb0 : badCount D m ε b t 0 = 1 := by rw [badCount_zero, ite_eq_left hgood]
    have hmR : (0 : ℝ) < m := Nat.cast_pos.2 hm
    have ht' : 0 < t / m := div_pos ht hmR
    -- the children satisfy the depth hypothesis at depth `N`
    have hchild : ∀ i ∈ gen d m 1, ∀ n, N ≤ n → badCount D m ε (subCorner b t m 1 i) (t / m) n = 0 := by
      intro i hi n hn
      have h := hbad (n + 1) (Nat.succ_le_succ hn)
      rw [badCount_succ D hm ε b t n, Finset.sum_eq_zero_iff] at h
      exact h i hi
    have hsubU : ∀ i ∈ gen d m 1, tripleCube (subCorner b t m 1 i) (t / m) ⊆ U := by
      intro i hi
      have h := tripleCube_subcube_subset (a := b) ht.le hm hi
      rw [pow_one] at h
      exact h.trans hU
    -- split the cube into its children
    have hsplit : cube b t ⊆ ⋃ i ∈ gen d m 1, cube (subCorner b t m 1 i) (t / m) := by
      have h := cube_subset_biUnion_subcube (a := b) ht hm 1
      simpa only [pow_one] using h
    have hsum : internalCoverNum D U ε (cube b t) ≤
        ∑ i ∈ gen d m 1, internalCoverNum D U ε (cube (subCorner b t m 1 i) (t / m)) :=
      (MinkowskiContent.Coarse.internalCoverNum_mono_set D U ε hsplit).trans
        (internalCoverNum_biUnion_le D U ε _ _)
    have hcast : ((∑ i ∈ gen d m 1, internalCoverNum D U ε (cube (subCorner b t m 1 i) (t / m)) : ℕ∞) :
        ℝ≥0∞) = ∑ i ∈ gen d m 1, (internalCoverNum D U ε (cube (subCorner b t m 1 i) (t / m)) : ℝ≥0∞) :=
      map_sum ENat.toENNRealRingHom _ _
    have hcard : ((gen d m 1).card : ℝ≥0∞) = (m : ℝ≥0∞) ^ d := by
      rw [card_gen, pow_one]; push_cast; rfl
    calc (internalCoverNum D U ε (cube b t) : ℝ≥0∞)
        ≤ ∑ i ∈ gen d m 1, (internalCoverNum D U ε (cube (subCorner b t m 1 i) (t / m)) : ℝ≥0∞) := by
          rw [← hcast]; exact ENat.toENNReal_le.2 hsum
      _ ≤ ∑ i ∈ gen d m 1, (1 + (m : ℝ≥0∞) ^ d *
            ∑ n ∈ Finset.range N, (badCount D m ε (subCorner b t m 1 i) (t / m) n : ℝ≥0∞)) :=
          Finset.sum_le_sum fun i hi => ih _ _ ht' (hsubU i hi) (hchild i hi)
      _ = (m : ℝ≥0∞) ^ d * (1 + ∑ n ∈ Finset.range N, (badCount D m ε b t (n + 1) : ℝ≥0∞)) := by
          rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_one, hcard, ← Finset.mul_sum,
            mul_add, mul_one, Finset.sum_comm]
          congr 2
          refine Finset.sum_congr rfl fun n _ => ?_
          rw [badCount_succ D hm ε b t n, Nat.cast_sum]
      _ = (m : ℝ≥0∞) ^ d * ∑ n ∈ Finset.range (N + 1), (badCount D m ε b t n : ℝ≥0∞) := by
          rw [Finset.sum_range_succ', hb0, Nat.cast_one, add_comm]
      _ ≤ _ := le_add_self

/-- **Lemma 3.1 (blueprint B §3.1)**: `N_ε(C; D^{3C}) ≤ 1 + m^d #𝔅`, `𝔅` the `m`-adic subcubes `C′` of `C` (all generations)
with `diam(C′; D^{3C′}) > ε`. Any continuous metric `D`, any `ε`, `m ≥ 1`. -/
theorem cubeCount_le_badCount (D : ContMetric d) {m : ℕ} (hm : 0 < m) (a : Fin d → ℝ) {s : ℝ} (hs : 0 < s)
    (ε : ℝ) : (cubeCount D ε a s : ℝ≥0∞) ≤ 1 + (m : ℝ≥0∞) ^ d * ∑' n, (badCount D m ε a s n : ℝ≥0∞) := by
  by_cases hfin : ∑' n, (badCount D m ε a s n : ℝ≥0∞) = ⊤
  · rw [hfin, ENNReal.mul_top (pow_ne_zero _ (Nat.cast_ne_zero.2 hm.ne')), add_top]
    exact le_top
  -- finitely many bad cubes: they stop at a finite depth
  have hlim := ENNReal.tendsto_cofinite_zero_of_tsum_ne_top hfin
  rw [Nat.cofinite_eq_atTop] at hlim
  obtain ⟨N, hN⟩ := (hlim.eventually (gt_mem_nhds (zero_lt_one' ℝ≥0∞))).exists_forall_of_atTop
  have hdepth : ∀ n, N ≤ n → badCount D m ε a s n = 0 := by
    intro n hn
    have h := hN n hn
    exact Nat.cast_lt_one.1 h
  refine (internalCoverNum_le_of_depth D hm ε (tripleCube a s) N a s hs le_rfl hdepth).trans ?_
  gcongr
  exact ENNReal.sum_le_tsum _

/-- **Lemma 3.1, excess form**: `V_ε(C) = N_ε(C; D^{3C}) − 1 ≤ m^d #𝔅`. -/
theorem cubeExcess_le_badCount (D : ContMetric d) {m : ℕ} (hm : 0 < m) (a : Fin d → ℝ) {s : ℝ} (hs : 0 < s)
    (ε : ℝ) : cubeExcess D ε a s ≤ (m : ℝ≥0∞) ^ d * ∑' n, (badCount D m ε a s n : ℝ≥0∞) :=
  tsub_le_iff_left.2 (cubeCount_le_badCount D hm a hs ε)

end MinkowskiContent.Scale
