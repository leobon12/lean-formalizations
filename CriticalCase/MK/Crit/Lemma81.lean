import MinkowskiContent.Coarse.ScalingTilt
import MinkowskiContent.Cube.Scaling
import MinkowskiContent.Boundary.Cubes
import MinkowskiContent.Boundary.Lemma51
import MinkowskiContent.Scale.FieldMoments
import MinkowskiContent.Scale.Moments
import MinkowskiContent.Filtration.Independence
import MinkowskiContent.Neighbour.Lemma81
import MinkowskiContent.Positivity.FreeCore
import MinkowskiContent.Identify.Indep
import CriticalCase.MK.Params.Boundary

/-!
# L81, part 1: Lemma 8.1 at δ = 0 for unit cubes (packet P-MK-L81)

Source: MK §8, l. 966–1062 (`source/minkowski-content-2026-11-24.txt`); blueprint `blueprint/MK-B.md` §3.9, Steps 0–6;
graph nodes `MK:lem8.1#parameters`, `#child-recursion`, `#min-of-sums`, `#near-far-classification`, `#near-part`,
`#far-part`, `#skeleton-terms`, `#operator-inequality`, `#contraction`, `#a-priori-bound`, `#iteration-monotone`,
`#larger-offsets`, `#unit-cubes`.

* Deterministic part: `internalCoverNum_le_of_subset` (domain change), `cubeExcess_le_children` (the child recursion
  `K_ε(A) ≤ m^d 1{L_A > ε/2} + 2 Σ_i K_{ε/4}(A_i)`), `min_sum_le_sum_min`, `pair_le_children` (the truncated minimum
  `J^M_ε(A,B) ≤ m^d (1{L_A>ε/2} + 1{L_B>ε/2}) + 2 Σ_{i,j} J^M_{ε/4}(A_i,B_j)`).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped ENNReal NNReal

open HigherDimLFPP (Rd WN IsWhiteNoise)

namespace CriticalCase.MK.Crit.L81

open MinkowskiContent HigherDimLQGMetric
open MinkowskiContent.Endgame (cube openCube tripleCube internalCoverNum)
open MinkowskiContent.Scale (cubeExcess cubeCount gen subCorner skeleton)

variable {d : ℕ}

/-! ## Deterministic covering inequalities -/

/-- **Domain change**: centres in a smaller domain `U' ⊆ U` and a smaller radius `ε' ≤ ε` give a cover for `(U, ε)`. -/
theorem internalCoverNum_le_of_subset (D₀ : ContMetric d) {U U' C : Set (Rd d)} (hU : U' ⊆ U) {ε ε' : ℝ}
    (h : ε' ≤ ε) : internalCoverNum D₀ U ε C ≤ internalCoverNum D₀ U' ε' C :=
  le_iInf₂ fun S hSU => le_iInf fun hS => iInf₂_le_of_le S (hSU.trans hU) (iInf_le_of_le (fun x hx => by
    obtain ⟨c, hc, hxc⟩ := hS x hx
    exact ⟨c, hc, (D₀.internal_anti hU x c).trans (hxc.trans (ENNReal.ofReal_le_ofReal h))⟩) le_rfl)

/-- One centre `x₀ ∈ U` within `ε` of every point of `T` gives `N_ε(T; D^U) ≤ 1`. -/
theorem internalCoverNum_le_one_of_center {D₀ : ContMetric d} {U T : Set (Rd d)} {ε : ℝ} {x₀ : Rd d}
    (hx₀ : x₀ ∈ U) (h : ∀ y ∈ T, D₀.internal U y x₀ ≤ ENNReal.ofReal ε) : internalCoverNum D₀ U ε T ≤ 1 :=
  iInf₂_le_of_le {x₀} (singleton_subset_iff.2 hx₀) (iInf_le_of_le (fun y hy => ⟨x₀, rfl, h y hy⟩) (by simp))

/-- The corner of a child lies in the `m`-adic skeleton. -/
theorem cornerPt_mem_skeleton [NeZero d] (a : Fin d → ℝ) {s : ℝ} (hs : 0 < s) {m : ℕ} {k : Fin d → ℕ}
    (hk : k ∈ gen d m 1) : Scale.cornerPt (subCorner a s m 1 k) ∈ skeleton m a s := by
  refine mem_iUnion₂.2 ⟨k, hk, ?_⟩
  have hm : (0 : ℝ) < (m : ℝ) ^ 1 := by
    have := (Scale.mem_gen.1 hk) ⟨0, NeZero.pos d⟩
    have hm' : 0 < m := by rw [pow_one] at this; omega
    exact pow_pos (Nat.cast_pos.2 hm') 1
  rw [Positivity.frontier_cube_eq]
  refine ⟨Scale.cornerPt_mem (div_nonneg hs.le hm.le), fun h => ?_⟩
  have := (h ⟨0, NeZero.pos d⟩).1
  simp [Scale.cornerPt] at this

/-- `n ≥ 2` implies `n ≤ 2 (n − 1)` in `[0, ∞]`. -/
theorem enat_le_two_mul_sub_one {n : ℕ∞} (h : 2 ≤ n) : (n : ℝ≥0∞) ≤ 2 * ((n : ℝ≥0∞) - 1) := by
  induction n using ENat.recTopCoe with
  | top => simp
  | coe k =>
    have hk : 2 ≤ k := by exact_mod_cast h
    have e : ((k : ℕ∞) : ℝ≥0∞) = (k : ℝ≥0∞) := rfl
    rw [e]
    have h1 : ((k - 1 : ℕ) : ℝ≥0∞) = (k : ℝ≥0∞) - 1 := by
      rw [ENNReal.natCast_sub, Nat.cast_one]
    rw [← h1, ← Nat.cast_ofNat, ← Nat.cast_mul]
    exact_mod_cast (by omega : k ≤ 2 * (k - 1))

/-- `n ≤ 1 + (n − 1)` in `[0, ∞]`. -/
theorem le_one_add_sub_one (x : ℝ≥0∞) : x ≤ 1 + (x - 1) := by
  rw [add_comm]; exact le_tsub_add

/-- **Child recursion** (MK l. 996–1009, node `MK:lem8.1#child-recursion`): for every continuous metric, every cube
`A = cube a s` and its `m^d` children `A_i`, with `L_A = diam(S_m(A); D^{3A})`,
`K_ε(A) ≤ m^d 1{L_A > ε/2} + 2 Σ_i K_{ε/4}(A_i)`. -/
theorem cubeExcess_le_children [NeZero d] (D₀ : ContMetric d) (a : Fin d → ℝ) {s : ℝ} (hs : 0 < s) {m : ℕ}
    (hm : 0 < m) {ε : ℝ} (hε : 0 ≤ ε) :
    cubeExcess D₀ ε a s ≤
      (m : ℝ≥0∞) ^ d * (if ENNReal.ofReal (ε / 2) < diamIn D₀ (tripleCube a s) (skeleton m a s) then 1 else 0) +
        2 * ∑ k ∈ gen d m 1, cubeExcess D₀ (ε / 4) (subCorner a s m 1 k) (s / (m : ℝ) ^ 1) := by
  classical
  set U := tripleCube a s with hU
  set Ck : (Fin d → ℕ) → Set (Rd d) := fun k => cube (subCorner a s m 1 k) (s / (m : ℝ) ^ 1) with hCk
  set Uk : (Fin d → ℕ) → Set (Rd d) := fun k => tripleCube (subCorner a s m 1 k) (s / (m : ℝ) ^ 1) with hUk
  set K : (Fin d → ℕ) → ℝ≥0∞ := fun k => cubeExcess D₀ (ε / 4) (subCorner a s m 1 k) (s / (m : ℝ) ^ 1) with hK
  have hUkU : ∀ k ∈ gen d m 1, Uk k ⊆ U := fun k hk => Scale.tripleCube_subcube_subset hs.le hm hk
  have hmR : (0 : ℝ) < (m : ℝ) ^ 1 := pow_pos (Nat.cast_pos.2 hm) 1
  have hs' : 0 < s / (m : ℝ) ^ 1 := div_pos hs hmR
  -- (F1) a child's count in `3A` at radius `ε` is at most its own count
  have hF1 : ∀ k ∈ gen d m 1, internalCoverNum D₀ U ε (Ck k) ≤ cubeCount D₀ (ε / 4) (subCorner a s m 1 k)
      (s / (m : ℝ) ^ 1) := fun k hk => internalCoverNum_le_of_subset D₀ (hUkU k hk) (by linarith)
  -- (F2) `N ≤ 1 + K`
  have hF2 : ∀ k, ((cubeCount D₀ (ε / 4) (subCorner a s m 1 k) (s / (m : ℝ) ^ 1) : ℕ∞) : ℝ≥0∞) ≤ 1 + K k :=
    fun k => le_one_add_sub_one _
  -- (F3) a big child has `N ≤ 2K`
  have hF3 : ∀ k, ENNReal.ofReal (ε / 2) < diamIn D₀ (Uk k) (Ck k) →
      ((cubeCount D₀ (ε / 4) (subCorner a s m 1 k) (s / (m : ℝ) ^ 1) : ℕ∞) : ℝ≥0∞) ≤ 2 * K k := by
    intro k hbig
    refine enat_le_two_mul_sub_one ?_
    by_contra h2
    have h1 : cubeCount D₀ (ε / 4) (subCorner a s m 1 k) (s / (m : ℝ) ^ 1) ≤ 1 := by
      rw [not_le] at h2
      simpa using h2
    have hd := Coarse.diamIn_le_of_internalCoverNum_le_one h1
    have e : 2 * ENNReal.ofReal (ε / 4) = ENNReal.ofReal (ε / 2) := by
      rw [← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul (by norm_num)]; ring_nf
    rw [e] at hd
    exact absurd hbig (not_lt.2 hd)
  -- the children cover the cube
  have hsplit : cube a s ⊆ ⋃ k ∈ gen d m 1, Ck k := Scale.cube_subset_biUnion_subcube hs hm 1
  have hcast : ∀ (S : Finset (Fin d → ℕ)) (f : (Fin d → ℕ) → ℕ∞),
      ((∑ k ∈ S, f k : ℕ∞) : ℝ≥0∞) = ∑ k ∈ S, (f k : ℝ≥0∞) := fun S f => map_sum ENat.toENNRealRingHom _ _
  have hcard : ((gen d m 1).card : ℝ≥0∞) = (m : ℝ≥0∞) ^ d := by
    rw [Scale.card_gen, pow_one]; push_cast; rfl
  unfold cubeExcess cubeCount
  by_cases hL : ENNReal.ofReal (ε / 2) < diamIn D₀ U (skeleton m a s)
  · -- large skeleton: cover every child
    rw [ite_eq_left hL, mul_one]
    have hN : internalCoverNum D₀ U ε (cube a s) ≤ ∑ k ∈ gen d m 1, internalCoverNum D₀ U ε (Ck k) :=
      (Coarse.internalCoverNum_mono_set D₀ U ε hsplit).trans (Scale.internalCoverNum_biUnion_le D₀ U ε _ _)
    have hN' : (internalCoverNum D₀ U ε (cube a s) : ℝ≥0∞) ≤ ∑ k ∈ gen d m 1, (1 + K k) := by
      refine (ENat.toENNReal_le.2 hN).trans ?_
      rw [hcast]
      exact Finset.sum_le_sum fun k hk => (ENat.toENNReal_le.2 (hF1 k hk)).trans (hF2 k)
    rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_one, hcard] at hN'
    calc (internalCoverNum D₀ U ε (cube a s) : ℝ≥0∞) - 1 ≤ internalCoverNum D₀ U ε (cube a s) := tsub_le_self
      _ ≤ (m : ℝ≥0∞) ^ d + ∑ k ∈ gen d m 1, K k := hN'
      _ ≤ (m : ℝ≥0∞) ^ d + 2 * ∑ k ∈ gen d m 1, K k := by
          gcongr; exact le_mul_of_one_le_left zero_le one_le_two
  · -- small skeleton: one ball centred on the skeleton covers the small children
    rw [ite_eq_right hL, mul_zero, zero_add]
    rw [not_lt] at hL
    set Big := (gen d m 1).filter fun k => ENNReal.ofReal (ε / 2) < diamIn D₀ (Uk k) (Ck k) with hBig
    set Sm := (gen d m 1).filter fun k => ¬ ENNReal.ofReal (ε / 2) < diamIn D₀ (Uk k) (Ck k) with hSm
    have hcov : cube a s ⊆ (⋃ k ∈ Sm, Ck k) ∪ ⋃ k ∈ Big, Ck k := by
      intro x hx
      obtain ⟨k, hk, hxk⟩ := mem_iUnion₂.1 (hsplit hx)
      by_cases hb : ENNReal.ofReal (ε / 2) < diamIn D₀ (Uk k) (Ck k)
      · exact Or.inr (mem_iUnion₂.2 ⟨k, Finset.mem_filter.2 ⟨hk, hb⟩, hxk⟩)
      · exact Or.inl (mem_iUnion₂.2 ⟨k, Finset.mem_filter.2 ⟨hk, hb⟩, hxk⟩)
    -- the centre
    have h0 : (0 : Fin d → ℕ) ∈ gen d m 1 := Scale.mem_gen.2 fun i => by simp [hm]
    set x₀ := Scale.cornerPt (subCorner a s m 1 0) with hx₀
    have hx₀S : x₀ ∈ skeleton m a s := cornerPt_mem_skeleton a hs h0
    have hx₀U : x₀ ∈ U := (Scale.cube_subset_tripleCube hs) (Scale.skeleton_subset_cube hs.le hx₀S)
    have hsmall : internalCoverNum D₀ U ε (⋃ k ∈ Sm, Ck k) ≤ 1 := by
      refine internalCoverNum_le_one_of_center hx₀U fun y hy => ?_
      obtain ⟨k, hk, hyk⟩ := mem_iUnion₂.1 hy
      obtain ⟨hkg, hks⟩ := Finset.mem_filter.1 hk
      rw [not_lt] at hks
      set zk := Scale.cornerPt (subCorner a s m 1 k)
      have hzkC : zk ∈ Ck k := Scale.cornerPt_mem hs'.le
      have hzkS : zk ∈ skeleton m a s := cornerPt_mem_skeleton a hs hkg
      calc D₀.internal U y x₀ ≤ D₀.internal U y zk + D₀.internal U zk x₀ := D₀.internal_triangle U y zk x₀
        _ ≤ ENNReal.ofReal (ε / 2) + ENNReal.ofReal (ε / 2) := by
            gcongr
            · exact (D₀.internal_anti (hUkU k hkg) y zk).trans
                ((Scale.internal_le_diamIn D₀ (Uk k) hyk hzkC).trans hks)
            · exact (Scale.internal_le_diamIn D₀ U hzkS hx₀S).trans hL
        _ = ENNReal.ofReal ε := by rw [← ENNReal.ofReal_add (by linarith) (by linarith)]; ring_nf
    have hN : internalCoverNum D₀ U ε (cube a s) ≤ 1 + ∑ k ∈ Big, internalCoverNum D₀ U ε (Ck k) :=
      (Coarse.internalCoverNum_mono_set D₀ U ε hcov).trans ((Coarse.internalCoverNum_union D₀ U ε _ _).trans
        (add_le_add hsmall (Scale.internalCoverNum_biUnion_le D₀ U ε _ _)))
    have hN' : (internalCoverNum D₀ U ε (cube a s) : ℝ≥0∞) ≤ 1 + ∑ k ∈ Big, 2 * K k := by
      refine (ENat.toENNReal_le.2 hN).trans ?_
      rw [ENat.toENNReal_add, hcast, ENat.toENNReal_one]
      gcongr with k hk
      obtain ⟨hkg, hkb⟩ := Finset.mem_filter.1 hk
      exact (ENat.toENNReal_le.2 (hF1 k hkg)).trans (hF3 k hkb)
    have hsub : ∑ k ∈ Big, 2 * K k ≤ 2 * ∑ k ∈ gen d m 1, K k := by
      rw [← Finset.mul_sum]
      gcongr
      exact Finset.filter_subset _ _
    calc (internalCoverNum D₀ U ε (cube a s) : ℝ≥0∞) - 1 ≤ (1 + ∑ k ∈ Big, 2 * K k) - 1 := tsub_le_tsub_right hN' 1
      _ = ∑ k ∈ Big, 2 * K k := ENNReal.add_sub_cancel_left ENNReal.one_ne_top
      _ ≤ 2 * ∑ k ∈ gen d m 1, K k := hsub

/-! ## Minima of sums -/

/-- `min(a, Σ_j y_j) ≤ Σ_j min(a, y_j)` in `[0, ∞]`. -/
theorem min_sum_le_sum_min_left {κ : Type*} (t : Finset κ) (a : ℝ≥0∞) (y : κ → ℝ≥0∞) :
    min a (∑ j ∈ t, y j) ≤ ∑ j ∈ t, min a (y j) := by
  classical
  by_cases h : ∃ j ∈ t, a ≤ y j
  · obtain ⟨j, hj, hjy⟩ := h
    calc min a (∑ j ∈ t, y j) ≤ a := min_le_left _ _
      _ = min a (y j) := (min_eq_left hjy).symm
      _ ≤ ∑ j ∈ t, min a (y j) := Finset.single_le_sum (f := fun j => min a (y j)) (fun _ _ => zero_le) hj
  · push Not at h
    calc min a (∑ j ∈ t, y j) ≤ ∑ j ∈ t, y j := min_le_right _ _
      _ = ∑ j ∈ t, min a (y j) := Finset.sum_congr rfl fun j hj => (min_eq_right (h j hj).le).symm

/-- **The min-of-sums inequality** (MK l. 1010–1011): `min(Σ_i x_i, Σ_j y_j) ≤ Σ_{i,j} min(x_i, y_j)`. -/
theorem min_sum_le_sum_min {ι κ : Type*} (s : Finset ι) (t : Finset κ) (x : ι → ℝ≥0∞) (y : κ → ℝ≥0∞) :
    min (∑ i ∈ s, x i) (∑ j ∈ t, y j) ≤ ∑ i ∈ s, ∑ j ∈ t, min (x i) (y j) := by
  calc min (∑ i ∈ s, x i) (∑ j ∈ t, y j) = min (∑ j ∈ t, y j) (∑ i ∈ s, x i) := min_comm _ _
    _ ≤ ∑ i ∈ s, min (∑ j ∈ t, y j) (x i) := min_sum_le_sum_min_left s _ x
    _ = ∑ i ∈ s, min (x i) (∑ j ∈ t, y j) := Finset.sum_congr rfl fun _ _ => min_comm _ _
    _ ≤ ∑ i ∈ s, ∑ j ∈ t, min (x i) (y j) := Finset.sum_le_sum fun i _ => min_sum_le_sum_min_left t (x i) y

/-- `min(2Z, M) ≤ 2 min(Z, M)`. -/
theorem min_two_mul_le (Z M : ℝ≥0∞) : min (2 * Z) M ≤ 2 * min Z M := by
  rcases le_total Z M with h | h
  · rw [min_eq_left h]; exact min_le_left _ _
  · rw [min_eq_right h]; exact (min_le_right _ _).trans (le_mul_of_one_le_left zero_le one_le_two)

/-- **The truncated pair recursion** (MK l. 1010–1022, node `MK:lem8.1#min-of-sums`), abstract form: from
`x ≤ α + 2 Σ_i x_i` and `y ≤ β + 2 Σ_j y_j`, `min(x, y, M) ≤ α + β + 2 Σ_{i,j} min(x_i, y_j, M)`. -/
theorem min_min_le_of_le {ι κ : Type*} (s : Finset ι) (t : Finset κ) {x y α β M : ℝ≥0∞} (xs : ι → ℝ≥0∞)
    (ys : κ → ℝ≥0∞) (hx : x ≤ α + 2 * ∑ i ∈ s, xs i) (hy : y ≤ β + 2 * ∑ j ∈ t, ys j) :
    min (min x y) M ≤ α + β + 2 * ∑ i ∈ s, ∑ j ∈ t, min (min (xs i) (ys j)) M := by
  set Z := ∑ i ∈ s, ∑ j ∈ t, min (xs i) (ys j) with hZ
  have h1 : min x y ≤ α + β + 2 * Z := by
    calc min x y ≤ min (α + 2 * ∑ i ∈ s, xs i) (β + 2 * ∑ j ∈ t, ys j) := min_le_min hx hy
      _ ≤ min (α + β + 2 * ∑ i ∈ s, xs i) (α + β + 2 * ∑ j ∈ t, ys j) := by
          refine min_le_min ?_ ?_
          · gcongr; exact le_self_add
          · gcongr; exact le_add_self
      _ = α + β + 2 * min (∑ i ∈ s, xs i) (∑ j ∈ t, ys j) := by
          rw [mul_min, add_min]
      _ ≤ α + β + 2 * Z := by gcongr; exact min_sum_le_sum_min s t xs ys
  have h2 : min Z M ≤ ∑ i ∈ s, ∑ j ∈ t, min (min (xs i) (ys j)) M := by
    calc min Z M = min M Z := min_comm _ _
      _ ≤ ∑ i ∈ s, min M (∑ j ∈ t, min (xs i) (ys j)) := min_sum_le_sum_min_left s M _
      _ ≤ ∑ i ∈ s, ∑ j ∈ t, min M (min (xs i) (ys j)) :=
          Finset.sum_le_sum fun i _ => min_sum_le_sum_min_left t M _
      _ = _ := Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => min_comm _ _
  calc min (min x y) M ≤ min (α + β + 2 * Z) M := min_le_min_right M h1
    _ ≤ α + β + min (2 * Z) M := by
        rcases le_total (2 * Z) M with h | h
        · rw [min_eq_left h]; exact min_le_left _ _
        · rw [min_eq_right h]; exact (min_le_right _ _).trans le_add_self
    _ ≤ α + β + 2 * min Z M := by gcongr; exact min_two_mul_le Z M
    _ ≤ α + β + 2 * ∑ i ∈ s, ∑ j ∈ t, min (min (xs i) (ys j)) M := by gcongr

/-! ## Borel versions, the pair functional and the coarse multiplier -/

/-- Borel version of `K_ρ(cube a s; D^{3·})`. -/
def excB (a : Fin d → ℝ) (s : ℝ) (p : ContMetric d × ℝ) : ℝ≥0∞ :=
  (Coarse.internalCoverNumB (tripleCube a s) (cube a s) p : ℝ≥0∞) - 1

theorem measurable_excB (a : Fin d → ℝ) (s : ℝ) : Measurable (excB (d := d) a s) :=
  (measurable_from_top.comp (Coarse.measurable_internalCoverNumB _ _)).sub_const 1

theorem cubeExcess_eq_excB {D₀ : ContMetric d} (hL : D₀.IsLength) (a : Fin d → ℝ) {s : ℝ} (hs : 0 < s)
    (ρ : ℝ) : cubeExcess D₀ ρ a s = excB a s (D₀, ρ) := by
  rw [cubeExcess, cubeCount, Coarse.internalCoverNum_eq_B D₀ hL (Scale.isOpen_tripleCube a s)
    (Scale.cube_subset_tripleCube hs) ρ]
  rfl

/-- The truncated pair functional `min(K_ρ(Q₀), K_ρ(Q_w), M)^R` of the unit cubes at `0` and `w`. -/
def pairB (w : Fin d → ℝ) (M : ℝ≥0∞) (R : ℝ) (p : ContMetric d × ℝ) : ℝ≥0∞ :=
  min (min (excB 0 1 p) (excB w 1 p)) M ^ R

theorem measurable_pairB (w : Fin d → ℝ) (M : ℝ≥0∞) (R : ℝ) : Measurable (pairB (d := d) w M R) :=
  (((measurable_excB 0 1).min (measurable_excB w 1)).min measurable_const).pow_const R

/-- `F_w(ρ) = E[min(K_ρ(Q₀), K_ρ(Q_w), M)^R]` under the law of `X`. -/
def pairF [NeZero d] (D : DistRd d → ContMetric d) (w : Fin d → ℝ) (M : ℝ≥0∞) (R ρ : ℝ) : ℝ≥0∞ :=
  ∫⁻ h, pairB w M R (D h, ρ) ∂(Field.fieldXLaw d)

/-- The coarse multiplier `𝒜 = e^{ξ sup_{z + rK} X_t} e^{-ξQt}` (`r = e^{-t}`). -/
def coarseMult [NeZero d] {Ω : Type} [MeasurableSpace Ω] (ξ Q : ℝ) (P : Measure Ω) (W : WN d → Ω → ℝ)
    (K : Set (Rd d)) (t : ℝ) (z : Rd d) (ω : Ω) : ℝ :=
  Real.exp (ξ * Coarse.winSup K z (Real.exp (-t)) (Field.coarseC P W t ω)) * Real.exp (-(ξ * Q * t))

section Coarse

variable [NeZero d] {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {W : WN d → Ω → ℝ}

theorem coarseMult_pos (ξ Q : ℝ) (K : Set (Rd d)) (t : ℝ) (z : Rd d) (ω : Ω) :
    0 < coarseMult ξ Q P W K t z ω := by
  unfold coarseMult; positivity

theorem measurable_coarseMult_filt (hW : IsWhiteNoise P W) (ξ Q : ℝ) {K : Set (Rd d)} (hK : IsCompact K)
    (t : ℝ) (z : Rd d) : Measurable[Field.filt P W t] (coarseMult ξ Q P W K t z) :=
  ((Real.measurable_exp.comp (measurable_const.mul (Coarse.measurable_winSup hK z _))).mul
    measurable_const).comp (Field.measurable_coarseC_filt hW (le_refl t))

theorem measurable_coarseMult (ξ Q : ℝ) {K : Set (Rd d)} (hK : IsCompact K) (t : ℝ) (z : Rd d) :
    Measurable (coarseMult ξ Q P W K t z) :=
  ((Real.measurable_exp.comp (measurable_const.mul (Coarse.measurable_winSup hK z _))).mul
    measurable_const).comp (Field.measurable_coarseC t)

/-- **Moments of the coarse multiplier** (part B's I-A2): `E 𝒜^s ≤ C e^{-t χ(s)}`. -/
theorem exists_lintegral_coarseMult_rpow_le (hW : IsWhiteNoise P W) {K : Set (Rd d)} (hK : IsCompact K)
    (hKne : K.Nonempty) (ξ Q s : ℝ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ, 0 ≤ t → ∀ z : Rd d,
      ∫⁻ ω, ENNReal.ofReal (coarseMult ξ Q P W K t z ω ^ s) ∂P ≤
        ENNReal.ofReal (C * Real.exp (-(t * Coarse.chi ξ Q s))) := by
  obtain ⟨C, hC, h⟩ := Coarse.exists_lintegral_coarseMult_le hW hK.isBounded ξ Q s
  refine ⟨C, hC, fun t ht z => le_trans (lintegral_mono fun ω => ?_) (h t ht z)⟩
  obtain ⟨v, hv, hveq⟩ := Coarse.exists_eq_winSup hK hKne z (Real.exp (-t)) (Field.coarseC P W t ω)
  refine le_iSup₂_of_le (f := fun v (_ : v ∈ K) => ENNReal.ofReal (Real.exp (-(ξ * Q * s * t)) *
    Real.exp (s * ξ * ConformalDimension.Chaos.bandField P W t (z + Real.exp (-t) • v) ω))) v hv (le_of_eq ?_)
  congr 1
  rw [coarseMult, Real.mul_rpow (Real.exp_pos _).le (Real.exp_pos _).le, ← Real.exp_mul, ← Real.exp_mul,
    ← hveq, Field.coarseC_apply, ← Real.exp_add, ← Real.exp_add]
  congr 1
  ring

end Coarse

/-! ## Scale transfer and freezing -/

section Transfer

variable [NeZero d] {ξ Q : ℝ} {D : DistRd d → ContMetric d}
variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {W : WN d → Ω → ℝ}

omit [NeZero d] in
theorem cornerPt_apply (a : Fin d → ℝ) (i : Fin d) : Scale.cornerPt a i = a i := rfl

/-- **Pathwise transfer of one cube** (MK l. 1023–1031): with `r = e^{-t}`, `z = a` and `K ⊇ 3·Q_b` compact, a.s. for
every `ρ`, `K_ρ(z + r Q_b; D_X) ≤ K_{ρ/𝒜}(Q_b; D_{X'})`, `X' = X^{<r}(z + r ·)`. -/
theorem ae_cubeExcess_le_coarse (hD : IsStrongExpMetric d ξ Q D) (hξ : 0 < ξ) (hW : IsWhiteNoise P W) (t : ℝ)
    (a b : Fin d → ℝ) {K : Set (Rd d)} (hK : IsCompact K) (hbK : tripleCube b 1 ⊆ K) :
    ∀ᵐ ω ∂P, ∀ ρ : ℝ,
      cubeExcess (D (Field.fieldX P W ω)) ρ (fun i => Real.exp (-t) * b i + a i) (Real.exp (-t)) ≤
        excB b 1 (D (Field.fineShift P W t (Scale.cornerPt a) ω),
          ρ / coarseMult ξ Q P W K t (Scale.cornerPt a) ω) := by
  have hP := hW.isProbabilityMeasure
  filter_upwards [Coarse.ae_internal_affine_fieldX_mem hD hξ hW (Scale.isOpen_tripleCube b 1) hK hbK t
      (Scale.cornerPt a),
    hD.length P _ (Field.isLGFPlusCont_fineShift hW t (Scale.cornerPt a))] with ω hω hL' ρ
  set r := Real.exp (-t) with hrdef
  have hr : 0 < r := Real.exp_pos _
  have e1 : cubeExcess (D (Field.fieldX P W ω)) ρ (fun i => r * b i + a i) r =
      (internalCoverNum ((D (Field.fieldX P W ω)).affine r hr.ne' (Scale.cornerPt a)) (tripleCube b 1) ρ
        (cube b 1) : ℝ≥0∞) - 1 := by
    rw [cubeExcess, cubeCount, Coarse.internalCoverNum_affine, Cube.image_affine_tripleCube hr,
      Cube.image_affine_cube hr]
    simp only [mul_one, cornerPt_apply]
  have h2 := Coarse.internalCoverNum_le_of_internal_le (Scale.cube_subset_tripleCube one_pos)
    (Real.exp_pos _) (fun x _ y _ => (hω x y).2) ρ
  rw [Coarse.internalCoverNum_smul, Coarse.internalCoverNum_eq_B _ hL' (Scale.isOpen_tripleCube b 1)
    (Scale.cube_subset_tripleCube one_pos), div_div] at h2
  rw [e1, excB]
  exact tsub_le_tsub_right (ENat.toENNReal_le.2 h2) 1

/-- **The pair transfer + freezing lemma** (MK l. 1023–1036, nodes `#near-part`, `#far-part`): for two cubes of side
`r = e^{-t}` at corners `a`, `a'`, with `w = (a' − a)/r` and a compact `K ⊇ 3Q₀ ∪ 3Q_w`,
`E[min(K_ρ(a), K_ρ(a'), M)^R] ≤ E[F_w(ρ/𝒜)]`. -/
theorem lintegral_pair_le (hD : IsStrongExpMetric d ξ Q D) (hξ : 0 < ξ) (hW : IsWhiteNoise P W) {t : ℝ}
    (ht : 0 ≤ t) (a a' : Fin d → ℝ) {K : Set (Rd d)} (hK : IsCompact K) (hK0 : tripleCube 0 1 ⊆ K)
    (hKw : tripleCube (fun i => (a' i - a i) / Real.exp (-t)) 1 ⊆ K) (M : ℝ≥0∞) {R : ℝ} (hR : 0 ≤ R)
    (ρ : ℝ) :
    ∫⁻ ω, min (min (cubeExcess (D (Field.fieldX P W ω)) ρ a (Real.exp (-t)))
        (cubeExcess (D (Field.fieldX P W ω)) ρ a' (Real.exp (-t)))) M ^ R ∂P ≤
      ∫⁻ ω, pairF D (fun i => (a' i - a i) / Real.exp (-t)) M R
        (ρ / coarseMult ξ Q P W K t (Scale.cornerPt a) ω) ∂P := by
  have hP := hW.isProbabilityMeasure
  set w : Fin d → ℝ := fun i => (a' i - a i) / Real.exp (-t) with hw
  set z := Scale.cornerPt a with hz
  have hr : 0 < Real.exp (-t) := Real.exp_pos _
  have hc0 : (fun i => Real.exp (-t) * (0 : Fin d → ℝ) i + a i) = a := by funext i; simp
  have hcw : (fun i => Real.exp (-t) * w i + a i) = a' := by
    funext i; simp only [hw]; field_simp; ring
  have h1 := ae_cubeExcess_le_coarse hD hξ hW t a 0 hK hK0
  have h2 := ae_cubeExcess_le_coarse hD hξ hW t a w hK hKw
  rw [hc0] at h1
  rw [hcw] at h2
  have hpt : ∀ᵐ ω ∂P, min (min (cubeExcess (D (Field.fieldX P W ω)) ρ a (Real.exp (-t)))
      (cubeExcess (D (Field.fieldX P W ω)) ρ a' (Real.exp (-t)))) M ^ R ≤
        pairB w M R (D (Field.fineShift P W t z ω), ρ / coarseMult ξ Q P W K t z ω) := by
    filter_upwards [h1, h2] with ω h1 h2
    exact ENNReal.rpow_le_rpow (min_le_min_right _ (min_le_min (h1 ρ) (h2 ρ))) hR
  have hX' := Field.measurable_fineShift hW t z
  have h𝒜 : Measurable (coarseMult ξ Q P W K t z) := measurable_coarseMult ξ Q hK t z
  have hind : IndepFun (coarseMult ξ Q P W K t z) (Field.fineShift P W t z) P :=
    (Field.indepFun_fineShift_filt hW ht z (measurable_coarseMult_filt hW ξ Q hK t z)).symm
  have hΦ : Measurable fun p : ℝ × DistRd d => pairB w M R (D p.2, ρ / p.1) :=
    (measurable_pairB w M R).comp ((hD.measurable.comp measurable_snd).prodMk (measurable_const.div measurable_fst))
  have hfr := Filtration.lintegral_freeze h𝒜 hX' hind hΦ
  rw [Field.map_fineShift_eq_fieldXLaw hW ht z] at hfr
  calc _ ≤ ∫⁻ ω, pairB w M R (D (Field.fineShift P W t z ω), ρ / coarseMult ξ Q P W K t z ω) ∂P :=
        lintegral_mono_ae hpt
    _ = _ := hfr

/-- **Stationarity of one cube** (`t = 0`): `E[K_ρ(Q_a)^p] ≤ E[K_ρ(Q₀)^p]` under the law of `X`. -/
theorem lintegral_cubeExcess_le_law (hD : IsStrongExpMetric d ξ Q D) (hξ : 0 < ξ) (hW : IsWhiteNoise P W)
    (a : Fin d → ℝ) {p : ℝ} (hp : 0 ≤ p) (ρ : ℝ) :
    ∫⁻ ω, cubeExcess (D (Field.fieldX P W ω)) ρ a 1 ^ p ∂P ≤
      ∫⁻ h, excB 0 1 (D h, ρ) ^ p ∂(Field.fieldXLaw d) := by
  have hP := hW.isProbabilityMeasure
  set K : Set (Rd d) := cube (fun _ => -1) 3 with hKdef
  have hK : IsCompact K := Scale.isCompact_cube _ _
  have hK0 : tripleCube 0 1 ⊆ K := by
    intro x hx i
    have := hx i
    simp only [Pi.zero_apply, zero_sub] at this
    constructor <;> linarith [this.1, this.2]
  have h1 := ae_cubeExcess_le_coarse (Q := Q) hD hξ hW 0 a 0 hK hK0
  have hc0 : (fun i => Real.exp (-0) * (0 : Fin d → ℝ) i + a i) = a := by funext i; simp
  rw [hc0, neg_zero, Real.exp_zero] at h1
  have h𝒜 : ∀ ω, coarseMult ξ Q P W K 0 (Scale.cornerPt a) ω = 1 := by
    intro ω
    have hne : Nonempty K := ⟨⟨Scale.cornerPt (fun _ => -1), Scale.cornerPt_mem (by norm_num)⟩⟩
    simp [coarseMult, Field.coarseC_of_nonpos le_rfl, Coarse.winSup]
  have hX' := Field.measurable_fineShift hW 0 (Scale.cornerPt a)
  have hm : Measurable fun h : DistRd d => excB 0 1 (D h, ρ) ^ p :=
    ((measurable_excB 0 1).comp (hD.measurable.prodMk measurable_const)).pow_const p
  calc ∫⁻ ω, cubeExcess (D (Field.fieldX P W ω)) ρ a 1 ^ p ∂P
      ≤ ∫⁻ ω, excB 0 1 (D (Field.fineShift P W 0 (Scale.cornerPt a) ω), ρ) ^ p ∂P := by
        refine lintegral_mono_ae (h1.mono fun ω hω => ENNReal.rpow_le_rpow ?_ hp)
        have := hω ρ
        rwa [h𝒜, div_one] at this
    _ = ∫⁻ h, excB 0 1 (D h, ρ) ^ p ∂(Field.fieldXLaw d) := by
        rw [← Field.map_fineShift_eq_fieldXLaw hW le_rfl (Scale.cornerPt a), lintegral_map hm hX']

end Transfer

/-! ## Larger offsets: independence (node `MK:lem8.1#larger-offsets`) -/

theorem abs_apply_sub_le_dist (x z : Rd d) (i : Fin d) : |x i - z i| ≤ dist x z := by
  rw [dist_eq_norm]
  have := PiLp.norm_apply_le (x - z) i
  simpa [Real.norm_eq_abs] using this

/-- Unit cubes with `|w_i| > 5` have triples at distance `> 2`. -/
theorem disjoint_thickening_tripleCube {w : Fin d → ℝ} {i : Fin d} (hw : 5 < |w i|) :
    Disjoint (Metric.thickening 1 (tripleCube 0 1)) (Metric.thickening 1 (tripleCube w 1)) := by
  rw [Set.disjoint_left]
  intro x hx hx'
  obtain ⟨z, hz, hxz⟩ := Metric.mem_thickening_iff.1 hx
  obtain ⟨z', hz', hxz'⟩ := Metric.mem_thickening_iff.1 hx'
  have h1 := (abs_apply_sub_le_dist x z i).trans_lt hxz
  have h2 := (abs_apply_sub_le_dist x z' i).trans_lt hxz'
  have h3 := hz i
  have h4 := hz' i
  simp only [Pi.zero_apply] at h3 h4
  rw [abs_lt] at h1 h2
  rcases lt_abs.1 hw with h | h
  · linarith [h1.1, h1.2, h2.1, h2.2, h3.1, h3.2, h4.1, h4.2]
  · linarith [h1.1, h1.2, h2.1, h2.2, h3.1, h3.2, h4.1, h4.2]

theorem measurable_restrictTo_fieldSigmaOn {Ω : Type*} [MeasurableSpace Ω] (g : Ω → DistRd d)
    (U : TopologicalSpace.Opens (Rd d)) :
    Measurable[HigherDimLQGMetric.fieldSigmaOn g U] (fun ω => HigherDimLQGMetric.restrictTo U (g ω)) := by
  apply (@HigherDimLQGMetric.measurable_distOn_iff d U Ω (HigherDimLQGMetric.fieldSigmaOn g U)
    (fun ω => HigherDimLQGMetric.restrictTo U (g ω))).mpr
  intro φ
  let ψ : {θ : HigherDimLQGMetric.TestRd d // tsupport (θ : Rd d → ℝ) ⊆ U} :=
    ⟨HigherDimLQGMetric.testIncl U φ, by simpa only [HigherDimLQGMetric.coe_testIncl] using φ.tsupport_subset⟩
  have hsrc : Measurable[HigherDimLQGMetric.fieldSigmaOn g U]
      (fun ω (ψ : {θ : HigherDimLQGMetric.TestRd d // tsupport (θ : Rd d → ℝ) ⊆ U}) => g ω ψ.1) :=
    Measurable.of_comap_le le_rfl
  have hp : Measurable[HigherDimLQGMetric.fieldSigmaOn g U] (fun ω => g ω ψ.1) :=
    (measurable_pi_apply ψ).comp hsrc
  simpa only [HigherDimLQGMetric.restrictTo_apply, ψ] using hp

section Far

variable [NeZero d] {ξ Q : ℝ} {D : DistRd d → ContMetric d}

theorem lintegral_law_eq {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {W : WN d → Ω → ℝ}
    (hW : IsWhiteNoise P W) {Φ : DistRd d → ℝ≥0∞} (hΦ : Measurable Φ) :
    ∫⁻ h, Φ h ∂(Field.fieldXLaw d) = ∫⁻ ω, Φ (Field.fieldX P W ω) ∂P := by
  rw [← Field.map_fieldX hW, lintegral_map hΦ (Field.measurable_fieldX hW)]

/-- **Larger offsets** (MK l. 1037–1047): for `|w_i| > 5`, the two counts are independent, so
`F_w(ρ) ≤ (E[K_ρ(Q₀)^p])^2` with `R = 2p`. -/
theorem pairF_le_of_far (hD : IsStrongExpMetric d ξ Q D) (hξ : 0 < ξ) {w : Fin d → ℝ} {i : Fin d}
    (hw : 5 < |w i|) (M : ℝ≥0∞) {p : ℝ} (hp : 0 < p) (ρ : ℝ) :
    pairF D w M (2 * p) ρ ≤ (∫⁻ h, excB 0 1 (D h, ρ) ^ p ∂(Field.fieldXLaw d)) ^ 2 := by
  have hW₀ := ConformalDimension.Field.isWhiteNoise_stdWN (d := d)
  have hP₀ := hW₀.isProbabilityMeasure
  set P₀ := LQGDimension.ExistAsm.stdP with hP₀def
  set W₀ := ConformalDimension.Field.stdWN d with hW₀def
  set X := Field.fieldX P₀ W₀ with hXdef
  have hX : Measurable X := Field.measurable_fieldX hW₀
  have hm : ∀ b : Fin d → ℝ, Measurable fun h : DistRd d => excB b 1 (D h, ρ) ^ p := fun b =>
    ((measurable_excB b 1).comp (hD.measurable.prodMk measurable_const)).pow_const p
  have hpw : ∀ h, pairB w M (2 * p) (D h, ρ) ≤ excB 0 1 (D h, ρ) ^ p * excB w 1 (D h, ρ) ^ p := by
    intro h
    calc min (min (excB 0 1 (D h, ρ)) (excB w 1 (D h, ρ))) M ^ (2 * p)
        ≤ min (excB 0 1 (D h, ρ)) (excB w 1 (D h, ρ)) ^ (2 * p) :=
          ENNReal.rpow_le_rpow (min_le_left _ _) (by positivity)
      _ = min (excB 0 1 (D h, ρ)) (excB w 1 (D h, ρ)) ^ p *
            min (excB 0 1 (D h, ρ)) (excB w 1 (D h, ρ)) ^ p := by
          rw [two_mul, ENNReal.rpow_add_of_nonneg _ _ hp.le hp.le]
      _ ≤ excB 0 1 (D h, ρ) ^ p * excB w 1 (D h, ρ) ^ p := by
          gcongr
          exacts [min_le_left _ _, min_le_right _ _]
  set V0 : TopologicalSpace.Opens (Rd d) := ⟨tripleCube 0 1, Scale.isOpen_tripleCube 0 1⟩ with hV0
  set Vw : TopologicalSpace.Opens (Rd d) := ⟨tripleCube w 1, Scale.isOpen_tripleCube w 1⟩ with hVw
  obtain ⟨G0, hG0m, hG0⟩ := Cube.exists_local_tcountB hD (Field.isLGFPlusCont_fieldX hW₀) (V := V0) (a := 0)
    one_pos subset_rfl 0
  obtain ⟨Gw, hGwm, hGw⟩ := Cube.exists_local_tcountB hD (Field.isLGFPlusCont_fieldX hW₀) (V := Vw) (a := w)
    one_pos subset_rfl 0
  set f0 : (ℕ → ℝ) → ℝ≥0∞ := fun ω => ((G0 (HigherDimLQGMetric.restrictTo V0 (X ω), ρ) : ℝ≥0∞) - 1) ^ p
    with hf0def
  set fw : (ℕ → ℝ) → ℝ≥0∞ := fun ω => ((Gw (HigherDimLQGMetric.restrictTo Vw (X ω), ρ) : ℝ≥0∞) - 1) ^ p
    with hfwdef
  have hf0 : ∀ᵐ ω ∂P₀, excB 0 1 (D (X ω), ρ) ^ p = f0 ω := by
    filter_upwards [hG0] with ω hω
    have := hω ρ
    rw [HigherDimLQGMetric.addFun_zero] at this
    show ((Cube.tcountB (D (X ω)) 0 1 ρ : ℝ≥0∞) - 1) ^ p = _
    rw [this]
  have hfw : ∀ᵐ ω ∂P₀, excB w 1 (D (X ω), ρ) ^ p = fw ω := by
    filter_upwards [hGw] with ω hω
    have := hω ρ
    rw [HigherDimLQGMetric.addFun_zero] at this
    show ((Cube.tcountB (D (X ω)) w 1 ρ : ℝ≥0∞) - 1) ^ p = _
    rw [this]
  have hf0m : Measurable[HigherDimLQGMetric.fieldSigmaOn X (V0 : Set (Rd d))] f0 :=
    ((measurable_from_top.comp (hG0m.comp ((measurable_restrictTo_fieldSigmaOn X V0).prodMk
      measurable_const))).sub_const 1).pow_const p
  have hfwm : Measurable[HigherDimLQGMetric.fieldSigmaOn X (Vw : Set (Rd d))] fw :=
    ((measurable_from_top.comp (hGwm.comp ((measurable_restrictTo_fieldSigmaOn X Vw).prodMk
      measurable_const))).sub_const 1).pow_const p
  have hiI := Field.iIndep_fieldSigmaOn_fineX_filt hW₀ (le_refl (0 : ℝ))
    (V := fun b : Bool => if b then tripleCube 0 1 else tripleCube w 1) (by
      intro b b' hbb'
      rw [neg_zero, Real.exp_zero]
      cases b <;> cases b'
      · exact absurd rfl hbb'
      · exact (disjoint_thickening_tripleCube hw).symm
      · exact disjoint_thickening_tripleCube hw
      · exact absurd rfl hbb')
  have hind : Indep (HigherDimLQGMetric.fieldSigmaOn X (V0 : Set (Rd d)))
      (HigherDimLQGMetric.fieldSigmaOn X (Vw : Set (Rd d))) P₀ := by
    have h := hiI.indep (show (some true : Option Bool) ≠ some false by simp)
    simp only [Option.elim, ite_true, Bool.false_eq_true, ite_false, Field.fineX_zero] at h
    exact h
  have hstl : ∫⁻ ω, excB w 1 (D (X ω), ρ) ^ p ∂P₀ ≤ ∫⁻ h, excB 0 1 (D h, ρ) ^ p ∂(Field.fieldXLaw d) := by
    calc ∫⁻ ω, excB w 1 (D (X ω), ρ) ^ p ∂P₀ = ∫⁻ ω, cubeExcess (D (X ω)) ρ w 1 ^ p ∂P₀ :=
          lintegral_congr_ae (by
            filter_upwards [Field.ae_isLength_fieldX hD hW₀] with ω hω
            rw [cubeExcess_eq_excB hω w one_pos])
      _ ≤ _ := lintegral_cubeExcess_le_law hD hξ hW₀ w hp.le ρ
  calc pairF D w M (2 * p) ρ = ∫⁻ ω, pairB w M (2 * p) (D (X ω), ρ) ∂P₀ :=
        lintegral_law_eq hW₀ ((measurable_pairB _ _ _).comp (hD.measurable.prodMk measurable_const))
    _ ≤ ∫⁻ ω, excB 0 1 (D (X ω), ρ) ^ p * excB w 1 (D (X ω), ρ) ^ p ∂P₀ := lintegral_mono fun ω => hpw _
    _ = ∫⁻ ω, f0 ω * fw ω ∂P₀ := lintegral_congr_ae (by filter_upwards [hf0, hfw] with ω h1 h2; rw [h1, h2])
    _ = (∫⁻ ω, f0 ω ∂P₀) * ∫⁻ ω, fw ω ∂P₀ :=
        lintegral_mul_eq_lintegral_mul_lintegral_of_independent_measurableSpace
          (Identify.fieldSigmaOn_le hX _) (Identify.fieldSigmaOn_le hX _) hind hf0m hfwm
    _ = (∫⁻ ω, excB 0 1 (D (X ω), ρ) ^ p ∂P₀) * ∫⁻ ω, excB w 1 (D (X ω), ρ) ^ p ∂P₀ := by
        rw [lintegral_congr_ae hf0, lintegral_congr_ae hfw]
    _ ≤ (∫⁻ h, excB 0 1 (D h, ρ) ^ p ∂(Field.fieldXLaw d)) *
          ∫⁻ h, excB 0 1 (D h, ρ) ^ p ∂(Field.fieldXLaw d) := by
        gcongr
        exact (lintegral_law_eq hW₀ (hm 0)).ge
    _ = _ := (sq _).symm

end Far

/-! ## Counting the near child pairs (node `MK:lem8.1#near-far-classification`) -/

/-- Per-coordinate pairs `(a, b) ∈ [0, m)^2` with `|c + b − a| ≤ L`. -/
def nearPairs (m L : ℕ) (c : ℝ) : Finset (ℕ × ℕ) :=
  (Finset.range m ×ˢ Finset.range m).filter fun ab => |c + (ab.2 : ℝ) - ab.1| ≤ L

theorem card_nearPairs_le (m L : ℕ) (c : ℝ) : (nearPairs m L c).card ≤ m * (2 * L + 1) := by
  have h : (nearPairs m L c).card ≤ (Finset.range m ×ˢ Finset.range (2 * L + 1)).card := by
    refine Finset.card_le_card_of_injOn (fun ab => (ab.1, (⌊c - ab.1⌋ + ab.2 + L).toNat)) ?_ ?_
    · intro ab hab
      simp only [nearPairs, Finset.coe_filter, Finset.mem_product, Finset.mem_range, Set.mem_ofPred_eq] at hab
      obtain ⟨⟨ha, -⟩, hL⟩ := hab
      simp only [Finset.coe_product, Set.mem_prod, Finset.mem_coe, Finset.mem_range]
      refine ⟨ha, ?_⟩
      rw [abs_le] at hL
      have e : ⌊c - ab.1⌋ + (ab.2 : ℤ) = ⌊c + (ab.2 : ℝ) - ab.1⌋ := by
        rw [← Int.floor_add_natCast]; ring_nf
      have h1 : -(L : ℤ) ≤ ⌊c - ab.1⌋ + ab.2 := by
        rw [e]; exact Int.le_floor.2 (by push_cast; linarith [hL.1])
      have h2 : ⌊c - ab.1⌋ + ab.2 ≤ L := by
        rw [e]; exact Int.floor_le_iff.2 (by push_cast; linarith [hL.2])
      omega
    · intro ab hab ab' hab' heq
      simp only [nearPairs, Finset.coe_filter, Finset.mem_product, Finset.mem_range, Set.mem_ofPred_eq] at hab hab'
      simp only [Prod.mk.injEq] at heq
      obtain ⟨h1, h2⟩ := heq
      have e : ∀ x : ℕ × ℕ, |c + (x.2 : ℝ) - x.1| ≤ L → -(L : ℤ) ≤ ⌊c - x.1⌋ + x.2 := by
        intro x hx
        rw [abs_le] at hx
        have e : ⌊c - x.1⌋ + (x.2 : ℤ) = ⌊c + (x.2 : ℝ) - x.1⌋ := by
          rw [← Int.floor_add_natCast]; ring_nf
        rw [e]; exact Int.le_floor.2 (by push_cast; linarith [hx.1])
      have g1 := e ab hab.2
      have g2 := e ab' hab'.2
      rw [h1] at g1 h2
      have : (ab.2 : ℤ) = ab'.2 := by omega
      exact Prod.ext h1 (by exact_mod_cast this)
  simpa [Finset.card_product] using h

/-- Pairs with `|c| ≥ m` sit near the boundary: at most `2 L^2` of them. -/
theorem card_nearPairs_le_of_le_abs {m L : ℕ} {c : ℝ} (hc : (m : ℝ) ≤ |c|) :
    (nearPairs m L c).card ≤ 2 * L ^ 2 := by
  set Bd := (Finset.range m).filter fun a => m ≤ a + L with hBd
  have hBdc : Bd.card ≤ L := by
    have : Bd ⊆ Finset.Ico (m - L) m := by
      intro a ha
      simp only [hBd, Finset.mem_filter, Finset.mem_range] at ha
      simp only [Finset.mem_Ico]; omega
    exact (Finset.card_le_card this).trans (by simp; omega)
  have hsub : nearPairs m L c ⊆ Bd ×ˢ Finset.range L ∪ Finset.range L ×ˢ Bd := by
    intro ab hab
    simp only [nearPairs, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hab
    obtain ⟨⟨ha, hb⟩, hL⟩ := hab
    have ha' : (ab.1 : ℝ) + 1 ≤ m := by exact_mod_cast ha
    have hb' : (ab.2 : ℝ) + 1 ≤ m := by exact_mod_cast hb
    have ha0 : (0 : ℝ) ≤ ab.1 := Nat.cast_nonneg _
    have hb0 : (0 : ℝ) ≤ ab.2 := Nat.cast_nonneg _
    rw [abs_le] at hL
    simp only [Finset.mem_union, Finset.mem_product, hBd, Finset.mem_filter, Finset.mem_range]
    rcases le_abs'.1 hc with h | h
    · -- `c ≤ -m`
      right
      refine ⟨?_, hb, ?_⟩
      · have : (ab.1 : ℝ) < L := by linarith [hL.1]
        exact_mod_cast this
      · have : (m : ℝ) ≤ ab.2 + L := by linarith [hL.1]
        exact_mod_cast this
    · left
      refine ⟨⟨ha, ?_⟩, ?_⟩
      · have : (m : ℝ) ≤ ab.1 + L := by linarith [hL.2]
        exact_mod_cast this
      · have : (ab.2 : ℝ) < L := by linarith [hL.2]
        exact_mod_cast this
  calc (nearPairs m L c).card ≤ (Bd ×ˢ Finset.range L ∪ Finset.range L ×ˢ Bd).card := Finset.card_le_card hsub
    _ ≤ (Bd ×ˢ Finset.range L).card + (Finset.range L ×ˢ Bd).card := Finset.card_union_le _ _
    _ ≤ L * L + L * L := by
        rw [Finset.card_product, Finset.card_product, Finset.card_range]
        gcongr
    _ = 2 * L ^ 2 := by ring

/-- The near child pairs of two separated cubes at offset `w`. -/
def nearSet (m L : ℕ) (w : Fin d → ℝ) : Finset ((Fin d → ℕ) × (Fin d → ℕ)) :=
  (gen d m 1 ×ˢ gen d m 1).filter fun kj => ∀ i, |(m : ℝ) * w i + kj.2 i - kj.1 i| ≤ L

/-- **Near count** (MK l. 1014–1016): `#near ≤ 2 L^2 (m (2L + 1))^{d−1}` if `|w_{i₀}| ≥ 1`. -/
theorem card_nearSet_le {m L : ℕ} {w : Fin d → ℝ} {i₀ : Fin d} (hi₀ : 1 ≤ |w i₀|) :
    (nearSet m L w).card ≤ 2 * L ^ 2 * (m * (2 * L + 1)) ^ (d - 1) := by
  classical
  have h1 : (nearSet m L w).card ≤ (Fintype.piFinset fun i => nearPairs m L ((m : ℝ) * w i)).card := by
    refine Finset.card_le_card_of_injOn (fun kj i => (kj.1 i, kj.2 i)) ?_ ?_
    · intro kj hkj
      simp only [nearSet, Finset.coe_filter, Finset.mem_product, Set.mem_ofPred_eq] at hkj
      obtain ⟨⟨hk, hj⟩, hn⟩ := hkj
      simp only [Finset.mem_coe, Fintype.mem_piFinset, nearPairs, Finset.mem_filter, Finset.mem_product,
        Finset.mem_range]
      intro i
      have hk' := Scale.mem_gen.1 hk i
      have hj' := Scale.mem_gen.1 hj i
      rw [pow_one] at hk' hj'
      exact ⟨⟨hk', hj'⟩, hn i⟩
    · intro kj _ kj' _ heq
      have h := fun i => congrFun heq i
      simp only [Prod.mk.injEq] at h
      exact Prod.ext (funext fun i => (h i).1) (funext fun i => (h i).2)
  rw [Fintype.card_piFinset, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i₀)] at h1
  refine h1.trans ?_
  have hc : (m : ℝ) ≤ |(m : ℝ) * w i₀| := by
    rw [abs_mul, Nat.abs_cast]
    nlinarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)]
  gcongr
  · exact card_nearPairs_le_of_le_abs hc
  · calc ∏ i ∈ Finset.univ.erase i₀, (nearPairs m L ((m : ℝ) * w i)).card
        ≤ ∏ _i ∈ Finset.univ.erase i₀, m * (2 * L + 1) := by
          gcongr with i hi
          exact card_nearPairs_le m L _
      _ = (m * (2 * L + 1)) ^ (d - 1) := by
          rw [Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
            Fintype.card_fin]

/-- Separation is inherited by child pairs: `|c| ≥ m`, `a, b < m` give `|c + b − a| ≥ 1`. -/
theorem one_le_abs_child {m : ℕ} {c : ℝ} (hc : (m : ℝ) ≤ |c|) {a b : ℕ} (ha : a < m) (hb : b < m) :
    1 ≤ |c + b - a| := by
  have ha' : (a : ℝ) + 1 ≤ m := by exact_mod_cast ha
  have hb' : (b : ℝ) + 1 ≤ m := by exact_mod_cast hb
  have ha0 : (0 : ℝ) ≤ a := Nat.cast_nonneg _
  have hb0 : (0 : ℝ) ≤ b := Nat.cast_nonneg _
  rcases le_abs'.1 hc with h | h
  · rw [abs_of_neg (by linarith)]; linarith
  · rw [abs_of_pos (by linarith)]; linarith

/-! ## The split of the truncated pair (nodes `#child-recursion`, `#min-of-sums`, `#near-far-classification`) -/

/-- The far child pairs. -/
def farSet (m L : ℕ) (w : Fin d → ℝ) : Finset ((Fin d → ℕ) × (Fin d → ℕ)) :=
  (gen d m 1 ×ˢ gen d m 1).filter fun kj => ¬ ∀ i, |(m : ℝ) * w i + kj.2 i - kj.1 i| ≤ L

/-- The truncated child pair `min(K_{ε/4}(A_k), K_{ε/4}(B_j), M)`. -/
def childY (D₀ : ContMetric d) (w : Fin d → ℝ) (m : ℕ) (M : ℝ≥0∞) (ε : ℝ)
    (kj : (Fin d → ℕ) × (Fin d → ℕ)) : ℝ≥0∞ :=
  min (min (cubeExcess D₀ (ε / 4) (subCorner 0 1 m 1 kj.1) (1 / (m : ℝ) ^ 1))
    (cubeExcess D₀ (ε / 4) (subCorner w 1 m 1 kj.2) (1 / (m : ℝ) ^ 1))) M

/-- The skeleton indicator `1{L_A > ε/2}` of the unit cube at `a`. -/
def skelInd (D₀ : ContMetric d) (a : Fin d → ℝ) (m : ℕ) (ε : ℝ) : ℝ≥0∞ :=
  if ENNReal.ofReal (ε / 2) < diamIn D₀ (tripleCube a 1) (skeleton m a 1) then 1 else 0

/-- **The pathwise split** (MK l. 996–1022): `J ≤ (m^d 1_A + m^d 1_B + 2 Σ_far Y) + 2 Σ_near Y`. -/
theorem pair_le_split [NeZero d] (D₀ : ContMetric d) (w : Fin d → ℝ) {m : ℕ} (hm : 0 < m) (L : ℕ)
    (M : ℝ≥0∞) {ε : ℝ} (hε : 0 ≤ ε) :
    min (min (cubeExcess D₀ ε 0 1) (cubeExcess D₀ ε w 1)) M ≤
      ((m : ℝ≥0∞) ^ d * skelInd D₀ 0 m ε + (m : ℝ≥0∞) ^ d * skelInd D₀ w m ε +
        2 * ∑ kj ∈ farSet m L w, childY D₀ w m M ε kj) + 2 * ∑ kj ∈ nearSet m L w, childY D₀ w m M ε kj := by
  have hA := cubeExcess_le_children D₀ 0 one_pos hm hε
  have hB := cubeExcess_le_children D₀ w one_pos hm hε
  have h := min_min_le_of_le (gen d m 1) (gen d m 1) _ _ hA hB (M := M)
  refine h.trans (le_of_eq ?_)
  have e : ∑ i ∈ gen d m 1, ∑ j ∈ gen d m 1,
      min (min (cubeExcess D₀ (ε / 4) (subCorner 0 1 m 1 i) (1 / (m : ℝ) ^ 1))
        (cubeExcess D₀ (ε / 4) (subCorner w 1 m 1 j) (1 / (m : ℝ) ^ 1))) M =
      ∑ kj ∈ farSet m L w, childY D₀ w m M ε kj + ∑ kj ∈ nearSet m L w, childY D₀ w m M ε kj := by
    rw [← Finset.sum_product' (f := fun i j => min (min (cubeExcess D₀ (ε / 4) (subCorner 0 1 m 1 i)
      (1 / (m : ℝ) ^ 1)) (cubeExcess D₀ (ε / 4) (subCorner w 1 m 1 j) (1 / (m : ℝ) ^ 1))) M), add_comm,
      farSet, nearSet, Finset.sum_filter_add_sum_filter_not]
    rfl
  rw [e, skelInd, skelInd]
  ring

theorem skelInd_rpow {D₀ : ContMetric d} {a : Fin d → ℝ} {m : ℕ} {ε R : ℝ} (hR : 0 < R) :
    skelInd D₀ a m ε ^ R = skelInd D₀ a m ε := by
  unfold skelInd
  split_ifs
  · exact ENNReal.one_rpow R
  · exact ENNReal.zero_rpow_of_pos hR

/-- `(Σ_{i ∈ s} x_i)^R · stuff`: the power mean with the count written as `N^{R-1}`. -/
theorem two_mul_sum_rpow_le {ι : Type*} (s : Finset ι) (x : ι → ℝ≥0∞) {R : ℝ} (hR : 1 ≤ R) :
    (2 * ∑ i ∈ s, x i) ^ R ≤ 2 ^ R * ((s.card : ℝ≥0∞) ^ (R - 1) * ∑ i ∈ s, x i ^ R) := by
  rw [ENNReal.mul_rpow_of_nonneg _ _ (by linarith)]
  gcongr
  exact ENNReal.rpow_sum_le_const_mul_sum_rpow s x hR

/-- **The pathwise split, raised to the power `R`**. -/
theorem pair_rpow_le_split [NeZero d] (D₀ : ContMetric d) (w : Fin d → ℝ) {m : ℕ} (hm : 0 < m) (L : ℕ)
    (M : ℝ≥0∞) {ε : ℝ} (hε : 0 ≤ ε) {R : ℝ} (hR : 1 ≤ R) :
    min (min (cubeExcess D₀ ε 0 1) (cubeExcess D₀ ε w 1)) M ^ R ≤
      2 ^ (R - 1) * (2 ^ (R - 1) * (2 ^ (R - 1) * (((m : ℝ≥0∞) ^ d) ^ R *
        (skelInd D₀ 0 m ε + skelInd D₀ w m ε)))) +
      2 ^ (R - 1) * (2 ^ (R - 1) * (2 ^ R * (((farSet m L w).card : ℝ≥0∞) ^ (R - 1) *
        ∑ kj ∈ farSet m L w, childY D₀ w m M ε kj ^ R))) +
      2 ^ (R - 1) * (2 ^ R * (((nearSet m L w).card : ℝ≥0∞) ^ (R - 1) *
        ∑ kj ∈ nearSet m L w, childY D₀ w m M ε kj ^ R)) := by
  have hR0 : 0 < R := by linarith
  refine (ENNReal.rpow_le_rpow (pair_le_split D₀ w hm L M hε) hR0.le).trans ?_
  set α := (m : ℝ≥0∞) ^ d * skelInd D₀ 0 m ε
  set β := (m : ℝ≥0∞) ^ d * skelInd D₀ w m ε
  set Sf := ∑ kj ∈ farSet m L w, childY D₀ w m M ε kj
  set Sn := ∑ kj ∈ nearSet m L w, childY D₀ w m M ε kj
  have h1 := ENNReal.rpow_add_le_mul_rpow_add_rpow (α + β + 2 * Sf) (2 * Sn) hR
  have h2 := ENNReal.rpow_add_le_mul_rpow_add_rpow (α + β) (2 * Sf) hR
  have h3 := ENNReal.rpow_add_le_mul_rpow_add_rpow α β hR
  have hα : α ^ R = ((m : ℝ≥0∞) ^ d) ^ R * skelInd D₀ 0 m ε := by
    rw [ENNReal.mul_rpow_of_nonneg _ _ hR0.le, skelInd_rpow hR0]
  have hβ : β ^ R = ((m : ℝ≥0∞) ^ d) ^ R * skelInd D₀ w m ε := by
    rw [ENNReal.mul_rpow_of_nonneg _ _ hR0.le, skelInd_rpow hR0]
  have hf := two_mul_sum_rpow_le (farSet m L w) (childY D₀ w m M ε) hR
  have hn := two_mul_sum_rpow_le (nearSet m L w) (childY D₀ w m M ε) hR
  calc (α + β + 2 * Sf + 2 * Sn) ^ R ≤ 2 ^ (R - 1) * ((α + β + 2 * Sf) ^ R + (2 * Sn) ^ R) := h1
    _ ≤ 2 ^ (R - 1) * ((2 ^ (R - 1) * ((α + β) ^ R + (2 * Sf) ^ R)) + (2 * Sn) ^ R) := by gcongr
    _ ≤ 2 ^ (R - 1) * ((2 ^ (R - 1) * ((2 ^ (R - 1) * (α ^ R + β ^ R)) + (2 * Sf) ^ R)) + (2 * Sn) ^ R) := by
        gcongr
    _ ≤ 2 ^ (R - 1) * ((2 ^ (R - 1) * ((2 ^ (R - 1) * (α ^ R + β ^ R)) +
          2 ^ R * (((farSet m L w).card : ℝ≥0∞) ^ (R - 1) * ∑ kj ∈ farSet m L w, childY D₀ w m M ε kj ^ R))) +
          2 ^ R * (((nearSet m L w).card : ℝ≥0∞) ^ (R - 1) *
            ∑ kj ∈ nearSet m L w, childY D₀ w m M ε kj ^ R)) := by gcongr
    _ = _ := by rw [hα, hβ]; ring

/-! ## Weights -/

/-- The weight `min(ρ^{-a}, ρ^{-b})` in `[0, ∞]`. -/
def wE (a b ρ : ℝ) : ℝ≥0∞ := min (ENNReal.ofReal (ρ ^ (-a))) (ENNReal.ofReal (ρ ^ (-b)))

theorem measurable_wE (a b : ℝ) : Measurable (wE a b) :=
  (ENNReal.measurable_ofReal.comp (measurable_id.pow_const _)).min
    (ENNReal.measurable_ofReal.comp (measurable_id.pow_const _))

theorem wE_pos {a b ρ : ℝ} (hρ : 0 < ρ) : 0 < wE a b ρ :=
  lt_min (ENNReal.ofReal_pos.2 (Real.rpow_pos_of_pos hρ _)) (ENNReal.ofReal_pos.2 (Real.rpow_pos_of_pos hρ _))

theorem wE_ne_top (a b ρ : ℝ) : wE a b ρ ≠ ⊤ :=
  ne_top_of_le_ne_top ENNReal.ofReal_ne_top (min_le_left _ _)

theorem ofReal_div_rpow_neg {ρ x : ℝ} (hρ : 0 < ρ) (hx : 0 < x) (a : ℝ) :
    ENNReal.ofReal ((ρ / x) ^ (-a)) = ENNReal.ofReal (ρ ^ (-a)) * ENNReal.ofReal (x ^ a) := by
  rw [← ENNReal.ofReal_mul (Real.rpow_nonneg hρ.le _), Real.div_rpow hρ.le hx.le, Real.rpow_neg hx.le,
    div_inv_eq_mul]

theorem min_mul_le_add_mul_min (x y u v : ℝ≥0∞) : min (x * u) (y * v) ≤ (u + v) * min x y := by
  rcases le_total x y with h | h
  · rw [min_eq_left h]
    calc min (x * u) (y * v) ≤ x * u := min_le_left _ _
      _ = u * x := mul_comm _ _
      _ ≤ (u + v) * x := by gcongr; exact le_self_add
  · rw [min_eq_right h]
    calc min (x * u) (y * v) ≤ y * v := min_le_right _ _
      _ = v * y := mul_comm _ _
      _ ≤ (u + v) * y := by gcongr; exact le_add_self

theorem wE_div_le {a b ρ c : ℝ} (hρ : 0 < ρ) (hc : 0 < c) :
    wE a b (ρ / c) ≤ (ENNReal.ofReal (c ^ a) + ENNReal.ofReal (c ^ b)) * wE a b ρ := by
  unfold wE
  rw [ofReal_div_rpow_neg hρ hc, ofReal_div_rpow_neg hρ hc]
  exact min_mul_le_add_mul_min _ _ _ _

theorem wE_anti {a b b' ρ : ℝ} (hρ : 0 < ρ) (hab : a ≤ b) (hbb' : b ≤ b') : wE a b' ρ ≤ wE a b ρ := by
  unfold wE
  refine le_min (min_le_left _ _) ?_
  rcases le_total ρ 1 with h | h
  · exact (min_le_left _ _).trans
      (ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow_of_exponent_ge hρ h (by linarith)))
  · exact (min_le_right _ _).trans (ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow_of_exponent_le h (by linarith)))

/-- `min(1, ρ^{-q}) ≤ min(ρ^{-a}, ρ^{-b})` for `0 ≤ a, b ≤ q`. -/
theorem min_one_le_wE {a b q ρ : ℝ} (hρ : 0 < ρ) (ha : 0 ≤ a) (hb : 0 ≤ b) (haq : a ≤ q) (hbq : b ≤ q) :
    min 1 (ENNReal.ofReal (ρ ^ (-q))) ≤ wE a b ρ := by
  unfold wE
  rcases le_total ρ 1 with h | h
  · refine (min_le_left _ _).trans (le_min ?_ ?_) <;> rw [← ENNReal.ofReal_one] <;>
      exact ENNReal.ofReal_le_ofReal (Real.one_le_rpow_of_pos_of_le_one_of_nonpos hρ h (by linarith))
  · refine (min_le_right _ _).trans (le_min ?_ ?_) <;>
      exact ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow_of_exponent_le h (by linarith))

/-- **Averaging a weight against a random scale**: `E wE(ρ/𝒜) ≤ (E 𝒜^a + E 𝒜^b) wE(ρ)`. -/
theorem lintegral_wE_div_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {A : Ω → ℝ} (hA : ∀ ω, 0 < A ω)
    (a b : ℝ) {ρ : ℝ} (hρ : 0 < ρ) :
    ∫⁻ ω, wE a b (ρ / A ω) ∂P ≤
      ((∫⁻ ω, ENNReal.ofReal (A ω ^ a) ∂P) + ∫⁻ ω, ENNReal.ofReal (A ω ^ b) ∂P) * wE a b ρ := by
  calc ∫⁻ ω, wE a b (ρ / A ω) ∂P ≤ min (ENNReal.ofReal (ρ ^ (-a)) * ∫⁻ ω, ENNReal.ofReal (A ω ^ a) ∂P)
        (ENNReal.ofReal (ρ ^ (-b)) * ∫⁻ ω, ENNReal.ofReal (A ω ^ b) ∂P) := by
        refine le_min ?_ ?_
        · rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
          exact lintegral_mono fun ω => (min_le_left _ _).trans (ofReal_div_rpow_neg hρ (hA ω) a).le
        · rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
          exact lintegral_mono fun ω => (min_le_right _ _).trans (ofReal_div_rpow_neg hρ (hA ω) b).le
    _ ≤ _ := min_mul_le_add_mul_min _ _ _ _

theorem lintegral_ofReal_div_rpow {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {A : Ω → ℝ}
    (hA : ∀ ω, 0 < A ω) (c : ℝ) {ρ : ℝ} (hρ : 0 < ρ) :
    ∫⁻ ω, ENNReal.ofReal ((ρ / A ω) ^ (-c)) ∂P =
      ENNReal.ofReal (ρ ^ (-c)) * ∫⁻ ω, ENNReal.ofReal (A ω ^ c) ∂P := by
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  exact lintegral_congr fun ω => ofReal_div_rpow_neg hρ (hA ω) c

/-! ## The integrated split -/

section Split

variable [NeZero d] {ξ Q : ℝ} {D : DistRd d → ContMetric d}
variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {W : WN d → Ω → ℝ}

theorem aemeasurable_skelInd (hD : IsStrongExpMetric d ξ Q D) (hW : IsWhiteNoise P W) (a : Fin d → ℝ) (m : ℕ)
    (ε : ℝ) : AEMeasurable (fun ω => skelInd (D (Field.fieldX P W ω)) a m ε) P :=
  (Measurable.ite measurableSet_Ioi measurable_const measurable_const).comp_aemeasurable
    (Boundary.aemeasurable_diamIn_fieldX hD hW (Scale.isOpen_tripleCube a 1)
      ((Scale.skeleton_subset_cube zero_le_one).trans (Scale.cube_subset_tripleCube one_pos)))

theorem aemeasurable_childY (hD : IsStrongExpMetric d ξ Q D) (hW : IsWhiteNoise P W) (w : Fin d → ℝ) {m : ℕ}
    (hm : 0 < m) (M : ℝ≥0∞) (ε R : ℝ) (kj : (Fin d → ℕ) × (Fin d → ℕ)) :
    AEMeasurable (fun ω => childY (D (Field.fieldX P W ω)) w m M ε kj ^ R) P := by
  have hGm : AEMeasurable (fun ω => D (Field.fieldX P W ω)) P :=
    (hD.measurable.comp (Field.measurable_fieldX hW)).aemeasurable
  have hGL := Field.ae_isLength_fieldX hD hW
  have hs : (0 : ℝ) < 1 / (m : ℝ) ^ 1 := by positivity
  exact (((Scale.aemeasurable_cubeExcess hGm hGL (ε / 4) _ hs).min
    (Scale.aemeasurable_cubeExcess hGm hGL (ε / 4) _ hs)).min aemeasurable_const).pow_const R

/-- **The integrated split** (MK l. 1010–1022 integrated). -/
theorem lintegral_pair_rpow_le_split (hD : IsStrongExpMetric d ξ Q D) (hW : IsWhiteNoise P W)
    (w : Fin d → ℝ) {m : ℕ} (hm : 0 < m) (L : ℕ) (M : ℝ≥0∞) {ε : ℝ} (hε : 0 ≤ ε) {R : ℝ} (hR : 1 ≤ R) :
    ∫⁻ ω, min (min (cubeExcess (D (Field.fieldX P W ω)) ε 0 1) (cubeExcess (D (Field.fieldX P W ω)) ε w 1))
        M ^ R ∂P ≤
      2 ^ (R - 1) * (2 ^ (R - 1) * (2 ^ (R - 1) * (((m : ℝ≥0∞) ^ d) ^ R *
        ((∫⁻ ω, skelInd (D (Field.fieldX P W ω)) 0 m ε ∂P) + ∫⁻ ω, skelInd (D (Field.fieldX P W ω)) w m ε ∂P)))) +
      2 ^ (R - 1) * (2 ^ (R - 1) * (2 ^ R * (((farSet m L w).card : ℝ≥0∞) ^ (R - 1) *
        ∑ kj ∈ farSet m L w, ∫⁻ ω, childY (D (Field.fieldX P W ω)) w m M ε kj ^ R ∂P))) +
      2 ^ (R - 1) * (2 ^ R * (((nearSet m L w).card : ℝ≥0∞) ^ (R - 1) *
        ∑ kj ∈ nearSet m L w, ∫⁻ ω, childY (D (Field.fieldX P W ω)) w m M ε kj ^ R ∂P)) := by
  refine (lintegral_mono fun ω => pair_rpow_le_split (D (Field.fieldX P W ω)) w hm L M hε hR).trans
    (le_of_eq ?_)
  have h2 : (2 : ℝ≥0∞) ≠ ⊤ := ENNReal.ofNat_ne_top
  have hc1 : (2 : ℝ≥0∞) ^ (R - 1) ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg (by linarith) h2
  have hc2 : (2 : ℝ≥0∞) ^ R ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg (by linarith) h2
  have hmR : ((m : ℝ≥0∞) ^ d) ^ R ≠ ⊤ :=
    ENNReal.rpow_ne_top_of_nonneg (by linarith) (ENNReal.pow_ne_top (ENNReal.natCast_ne_top m))
  have hnf : ((farSet m L w).card : ℝ≥0∞) ^ (R - 1) ≠ ⊤ :=
    ENNReal.rpow_ne_top_of_nonneg (by linarith) (ENNReal.natCast_ne_top _)
  have hnn : ((nearSet m L w).card : ℝ≥0∞) ^ (R - 1) ≠ ⊤ :=
    ENNReal.rpow_ne_top_of_nonneg (by linarith) (ENNReal.natCast_ne_top _)
  have hI0 := aemeasurable_skelInd hD hW 0 m ε
  have hIw := aemeasurable_skelInd hD hW w m ε
  have hY := aemeasurable_childY hD hW w hm M ε R
  have hA : AEMeasurable (fun ω => (2 : ℝ≥0∞) ^ (R - 1) * (2 ^ (R - 1) * (2 ^ (R - 1) * (((m : ℝ≥0∞) ^ d) ^ R *
      (skelInd (D (Field.fieldX P W ω)) 0 m ε + skelInd (D (Field.fieldX P W ω)) w m ε))))) P :=
    aemeasurable_const.mul (aemeasurable_const.mul (aemeasurable_const.mul (aemeasurable_const.mul (hI0.add hIw))))
  have hB : AEMeasurable (fun ω => (2 : ℝ≥0∞) ^ (R - 1) * (2 ^ (R - 1) * (2 ^ R * (((farSet m L w).card : ℝ≥0∞)
      ^ (R - 1) * ∑ kj ∈ farSet m L w, childY (D (Field.fieldX P W ω)) w m M ε kj ^ R)))) P :=
    aemeasurable_const.mul (aemeasurable_const.mul (aemeasurable_const.mul (aemeasurable_const.mul
      (Finset.aemeasurable_fun_sum _ fun kj _ => hY kj))))
  rw [lintegral_add_left' ?_, lintegral_add_left' hA]
  · simp only [lintegral_const_mul' _ _ hc1, lintegral_const_mul' _ _ hc2, lintegral_const_mul' _ _ hmR,
      lintegral_const_mul' _ _ hnf, lintegral_const_mul' _ _ hnn, lintegral_add_left' hI0,
      lintegral_finsetSum' _ fun kj _ => hY kj]
  · exact hA.add hB

end Split

/-! ## Boxes, child offsets and the child transfer -/

/-- The closed box `[-(c+1), c+2]^d`, containing `3Q_v` whenever `‖v‖_∞ ≤ c`. -/
def boxK (c : ℝ) : Set (Rd d) := cube (fun _ => -(c + 1)) (2 * c + 3)

theorem isCompact_boxK (c : ℝ) : IsCompact (boxK (d := d) c) := Scale.isCompact_cube _ _

theorem boxK_nonempty {c : ℝ} (hc : 0 ≤ c) : (boxK (d := d) c).Nonempty :=
  ⟨Scale.cornerPt _, Scale.cornerPt_mem (by linarith)⟩

theorem tripleCube_subset_boxK {v : Fin d → ℝ} {c : ℝ} (hv : ∀ i, |v i| ≤ c) : tripleCube v 1 ⊆ boxK c := by
  intro x hx i
  have h1 := hx i
  have h2 := abs_le.1 (hv i)
  constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]

theorem tripleCube_zero_subset_boxK {c : ℝ} (hc : 0 ≤ c) : tripleCube (0 : Fin d → ℝ) 1 ⊆ boxK c :=
  tripleCube_subset_boxK fun i => by simpa using hc

/-- The rescaled offset `m w + j − k` of the child pair `(k, j)`. -/
def childOff (m : ℕ) (w : Fin d → ℝ) (kj : (Fin d → ℕ) × (Fin d → ℕ)) : Fin d → ℝ :=
  fun i => (m : ℝ) * w i + kj.2 i - kj.1 i

theorem abs_childOff_le {m : ℕ} {w : Fin d → ℝ} {c : ℝ} (hw : ∀ i, |w i| ≤ c) {kj : (Fin d → ℕ) × (Fin d → ℕ)}
    (hkj : kj ∈ gen d m 1 ×ˢ gen d m 1) (i : Fin d) : |childOff m w kj i| ≤ m * (c + 1) := by
  obtain ⟨hk, hj⟩ := Finset.mem_product.1 hkj
  have hk' := Scale.mem_gen.1 hk i
  have hj' := Scale.mem_gen.1 hj i
  rw [pow_one] at hk' hj'
  have hk'' : (kj.1 i : ℝ) + 1 ≤ m := by exact_mod_cast hk'
  have hj'' : (kj.2 i : ℝ) + 1 ≤ m := by exact_mod_cast hj'
  have h0 : (0 : ℝ) ≤ kj.1 i := Nat.cast_nonneg _
  have h0' : (0 : ℝ) ≤ kj.2 i := Nat.cast_nonneg _
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg _
  have hw' := abs_le.1 (hw i)
  unfold childOff
  rw [abs_le]
  constructor <;> nlinarith

section ChildTransfer

variable [NeZero d] {ξ Q : ℝ} {D : DistRd d → ContMetric d}
variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {W : WN d → Ω → ℝ}

/-- **The child transfer** (MK l. 1023–1031): a child pair at scale `1/m` is a unit pair at offset `m w + j − k`
for the rescaled field. -/
theorem lintegral_childY_le (hD : IsStrongExpMetric d ξ Q D) (hξ : 0 < ξ) (hW : IsWhiteNoise P W)
    (w : Fin d → ℝ) {m : ℕ} (hm : 0 < m) (M : ℝ≥0∞) {R : ℝ} (hR : 0 ≤ R) (ε : ℝ)
    (kj : (Fin d → ℕ) × (Fin d → ℕ)) {K : Set (Rd d)} (hK : IsCompact K) (hK0 : tripleCube 0 1 ⊆ K)
    (hKw : tripleCube (childOff m w kj) 1 ⊆ K) :
    ∫⁻ ω, childY (D (Field.fieldX P W ω)) w m M ε kj ^ R ∂P ≤
      ∫⁻ ω, pairF D (childOff m w kj) M R
        (ε / 4 / coarseMult ξ Q P W K (Real.log m) (Scale.cornerPt (subCorner 0 1 m 1 kj.1)) ω) ∂P := by
  have hm' : (0 : ℝ) < m := Nat.cast_pos.2 hm
  have hside : Real.exp (-Real.log m) = 1 / (m : ℝ) ^ 1 := by
    rw [Real.exp_neg, Real.exp_log hm', pow_one, one_div]
  have hoff : (fun i => (subCorner w 1 m 1 kj.2 i - subCorner 0 1 m 1 kj.1 i) / Real.exp (-Real.log m)) =
      childOff m w kj := by
    funext i
    rw [hside]
    simp only [subCorner, childOff, Pi.zero_apply, pow_one]
    field_simp
    ring
  have h := lintegral_pair_le hD hξ hW (Real.log_nonneg (by exact_mod_cast hm)) (subCorner 0 1 m 1 kj.1)
    (subCorner w 1 m 1 kj.2) hK hK0 (hoff ▸ hKw) M hR (ε / 4)
  rw [hoff, hside] at h
  exact h

end ChildTransfer

/-! ## Averaging the comparison weight -/

/-- `E φ(ρ/(4𝒜)) ≤ κ φ(ρ)` for `φ = wE_{a,b} + δ ρ^{-c}`. -/
theorem lintegral_phi_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {A : Ω → ℝ} (hA : ∀ ω, 0 < A ω)
    (hAm : Measurable A) (a b c δ : ℝ) {ρ : ℝ} (hρ : 0 < ρ) {κ : ℝ≥0∞}
    (hκab : ((∫⁻ ω, ENNReal.ofReal (A ω ^ a) ∂P) + ∫⁻ ω, ENNReal.ofReal (A ω ^ b) ∂P) *
      (ENNReal.ofReal (4 ^ a) + ENNReal.ofReal (4 ^ b)) ≤ κ)
    (hκc : (∫⁻ ω, ENNReal.ofReal (A ω ^ c) ∂P) * ENNReal.ofReal (4 ^ c) ≤ κ) :
    ∫⁻ ω, (wE a b (ρ / 4 / A ω) + ENNReal.ofReal δ * ENNReal.ofReal ((ρ / 4 / A ω) ^ (-c))) ∂P ≤
      κ * (wE a b ρ + ENNReal.ofReal δ * ENNReal.ofReal (ρ ^ (-c))) := by
  have hρ4 : 0 < ρ / 4 := by positivity
  have hm : AEMeasurable (fun ω => wE a b (ρ / 4 / A ω)) P :=
    ((measurable_wE a b).comp (measurable_const.div hAm)).aemeasurable
  rw [lintegral_add_left' hm, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    lintegral_ofReal_div_rpow hA c hρ4, ofReal_div_rpow_neg hρ (by norm_num : (0 : ℝ) < 4) c, mul_add]
  refine add_le_add ?_ ?_
  · calc ∫⁻ ω, wE a b (ρ / 4 / A ω) ∂P
        ≤ ((∫⁻ ω, ENNReal.ofReal (A ω ^ a) ∂P) + ∫⁻ ω, ENNReal.ofReal (A ω ^ b) ∂P) * wE a b (ρ / 4) :=
          lintegral_wE_div_le hA a b hρ4
      _ ≤ ((∫⁻ ω, ENNReal.ofReal (A ω ^ a) ∂P) + ∫⁻ ω, ENNReal.ofReal (A ω ^ b) ∂P) *
            ((ENNReal.ofReal (4 ^ a) + ENNReal.ofReal (4 ^ b)) * wE a b ρ) := by
          gcongr; exact wE_div_le hρ (by norm_num)
      _ ≤ κ * wE a b ρ := by rw [← mul_assoc]; gcongr
  · calc ENNReal.ofReal δ * (ENNReal.ofReal (ρ ^ (-c)) * ENNReal.ofReal (4 ^ c) *
          ∫⁻ ω, ENNReal.ofReal (A ω ^ c) ∂P)
        = ((∫⁻ ω, ENNReal.ofReal (A ω ^ c) ∂P) * ENNReal.ofReal (4 ^ c)) *
            (ENNReal.ofReal δ * ENNReal.ofReal (ρ ^ (-c))) := by ring
      _ ≤ κ * (ENNReal.ofReal δ * ENNReal.ofReal (ρ ^ (-c))) := by gcongr

/-! ## The sup trick and the removal of the truncation (nodes `#contraction`, `#a-priori-bound`,
`#iteration-monotone`) -/

/-- **The sup trick** (replacing MK's iteration l. 1048–1056): an a-priori bound `f ≤ C_a v`, and the recursion
`f ≤ B φ_δ ⟹ f ≤ K₁ B φ_δ + C₂ wt` with `K₁ ≤ 1/2`, give `f ≤ 2 C₂ wt`. -/
theorem sup_trick {f wt v : ℝ → ℝ≥0∞} (hwt : ∀ ρ, 0 < ρ → 0 < wt ρ ∧ wt ρ ≠ ⊤)
    (hv : ∀ ρ, 0 < ρ → 0 < v ρ ∧ v ρ ≠ ⊤) {Ca K₁ C₂ : ℝ≥0∞} (hCa : Ca ≠ ⊤) (hK₁ : K₁ ≤ 1 / 2)
    (hC₂ : C₂ ≠ ⊤) (hap : ∀ ρ, 0 < ρ → f ρ ≤ Ca * v ρ)
    (hrec : ∀ δ : ℝ, 0 < δ → ∀ B : ℝ≥0∞, (∀ ρ, 0 < ρ → f ρ ≤ B * (wt ρ + ENNReal.ofReal δ * v ρ)) →
      ∀ ε, 0 < ε → f ε ≤ K₁ * B * (wt ε + ENNReal.ofReal δ * v ε) + C₂ * wt ε) :
    ∀ ε, 0 < ε → f ε ≤ 2 * C₂ * wt ε := by
  have key : ∀ δ : ℝ, 0 < δ → ∀ ε, 0 < ε → f ε ≤ 2 * C₂ * (wt ε + ENNReal.ofReal δ * v ε) := by
    intro δ hδ
    set φ : ℝ → ℝ≥0∞ := fun ρ => wt ρ + ENNReal.ofReal δ * v ρ with hφ
    have hφ0 : ∀ ρ, 0 < ρ → φ ρ ≠ 0 := fun ρ hρ => (lt_of_lt_of_le (hwt ρ hρ).1 le_self_add).ne'
    have hφT : ∀ ρ, 0 < ρ → φ ρ ≠ ⊤ := fun ρ hρ =>
      ENNReal.add_ne_top.2 ⟨(hwt ρ hρ).2, ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hv ρ hρ).2⟩
    set B := ⨆ ρ ∈ Set.Ioi (0 : ℝ), f ρ / φ ρ with hB
    have hfB : ∀ ρ, 0 < ρ → f ρ ≤ B * φ ρ := fun ρ hρ =>
      (ENNReal.div_le_iff (hφ0 ρ hρ) (hφT ρ hρ)).1 (le_iSup₂_of_le ρ (Set.mem_Ioi.2 hρ) le_rfl)
    have hδ0 : ENNReal.ofReal δ ≠ 0 := (ENNReal.ofReal_pos.2 hδ).ne'
    have hBT : B ≠ ⊤ := by
      refine ne_top_of_le_ne_top (ENNReal.div_ne_top hCa hδ0) (iSup₂_le fun ρ hρ => ?_)
      have hρ : 0 < ρ := hρ
      calc f ρ / φ ρ ≤ (Ca * v ρ) / (ENNReal.ofReal δ * v ρ) :=
            ENNReal.div_le_div (hap ρ hρ) le_add_self
        _ = Ca / ENNReal.ofReal δ := ENNReal.mul_div_mul_right _ _ (hv ρ hρ).1.ne' (hv ρ hρ).2
    have hrec' := hrec δ hδ B hfB
    have hBle : B ≤ K₁ * B + C₂ := by
      refine iSup₂_le fun ρ hρ => ?_
      have hρ : 0 < ρ := hρ
      refine ENNReal.div_le_of_le_mul ?_
      calc f ρ ≤ K₁ * B * φ ρ + C₂ * wt ρ := hrec' ρ hρ
        _ ≤ K₁ * B * φ ρ + C₂ * φ ρ := by gcongr; exact le_self_add
        _ = (K₁ * B + C₂) * φ ρ := by ring
    have hB2 : B ≤ 2 * C₂ := by
      have h1 : B ≤ B / 2 + C₂ := by
        refine hBle.trans ?_
        gcongr
        calc K₁ * B ≤ 1 / 2 * B := by gcongr
          _ = B / 2 := by rw [one_div, mul_comm, div_eq_mul_inv]
      have h2 : B - B / 2 ≤ C₂ := tsub_le_iff_left.2 h1
      rw [ENNReal.sub_half hBT] at h2
      rw [mul_comm]
      exact (ENNReal.div_le_iff (by norm_num) (by norm_num)).1 h2
    intro ε hε
    exact (hfB ε hε).trans (by gcongr)
  intro ε hε
  refine ENNReal.le_of_forall_pos_le_add fun η hη _ => ?_
  set V := (2 * C₂ * v ε).toReal with hV
  have hVT : 2 * C₂ * v ε ≠ ⊤ := ENNReal.mul_ne_top (ENNReal.mul_ne_top (by norm_num) hC₂) (hv ε hε).2
  have hV0 : 0 ≤ V := ENNReal.toReal_nonneg
  set δ := (η : ℝ) / (V + 1) with hδ
  have hδ0 : 0 < δ := div_pos (by exact_mod_cast hη) (by linarith)
  calc f ε ≤ 2 * C₂ * (wt ε + ENNReal.ofReal δ * v ε) := key δ hδ0 ε hε
    _ = 2 * C₂ * wt ε + (2 * C₂ * v ε) * ENNReal.ofReal δ := by ring
    _ ≤ 2 * C₂ * wt ε + η := by
        gcongr
        rw [← ENNReal.ofReal_toReal hVT, ← ENNReal.ofReal_mul hV0]
        rw [← ENNReal.ofReal_coe_nnreal]
        refine ENNReal.ofReal_le_ofReal ?_
        rw [hδ, mul_div_assoc']
        rw [div_le_iff₀ (by linarith)]
        nlinarith [(NNReal.coe_nonneg η)]

/-- `z^R = sup_n min(z, n)^R` (`R ≥ 1`). -/
theorem rpow_eq_iSup_min (z : ℝ≥0∞) {R : ℝ} (hR : 1 ≤ R) :
    z ^ R = ⨆ n : ℕ, min z (n : ℝ≥0∞) ^ R := by
  refine le_antisymm ?_ (iSup_le fun n => ENNReal.rpow_le_rpow (min_le_left _ _) (by linarith))
  rcases eq_or_ne z ⊤ with hz | hz
  · rw [hz, ENNReal.top_rpow_of_pos (by linarith)]
    refine le_of_forall_lt fun c hc => ?_
    obtain ⟨n, hn⟩ := ENNReal.exists_nat_gt hc.ne
    refine lt_of_lt_of_le hn (le_iSup_of_le (n + 1) ?_)
    rw [min_eq_right le_top]
    calc (n : ℝ≥0∞) ≤ ((n + 1 : ℕ) : ℝ≥0∞) := by exact_mod_cast Nat.le_succ n
      _ = ((n + 1 : ℕ) : ℝ≥0∞) ^ (1 : ℝ) := (ENNReal.rpow_one _).symm
      _ ≤ ((n + 1 : ℕ) : ℝ≥0∞) ^ R :=
          ENNReal.rpow_le_rpow_of_exponent_le (by exact_mod_cast Nat.succ_pos n) hR
  · obtain ⟨n, hn⟩ := ENNReal.exists_nat_gt hz
    exact le_iSup_of_le n (by rw [min_eq_left hn.le])

/-- **Removing the truncation** (monotone convergence): bounds on `F_w^{(n)}` for every `n` bound `F_w^{(∞)}`. -/
theorem pairF_top_le [NeZero d] {D : DistRd d → ContMetric d} (hDm : Measurable D) (w : Fin d → ℝ) {R : ℝ}
    (hR : 1 ≤ R) (ρ : ℝ) {C : ℝ≥0∞} (h : ∀ n : ℕ, pairF D w n R ρ ≤ C) : pairF D w ⊤ R ρ ≤ C := by
  have hpt : ∀ x : DistRd d, pairB w ⊤ R (D x, ρ) = ⨆ n : ℕ, pairB w n R (D x, ρ) := by
    intro x
    simp only [pairB, min_top_right]
    exact rpow_eq_iSup_min _ hR
  have hmeas : ∀ n : ℕ, Measurable fun x : DistRd d => pairB w (n : ℝ≥0∞) R (D x, ρ) := fun n =>
    (measurable_pairB w n R).comp (hDm.prodMk measurable_const)
  have hmono : Monotone fun (n : ℕ) (x : DistRd d) => pairB w (n : ℝ≥0∞) R (D x, ρ) := by
    intro n n' hnn' x
    exact ENNReal.rpow_le_rpow (min_le_min_left _ (by exact_mod_cast hnn')) (by linarith)
  unfold pairF
  simp_rw [hpt]
  rw [lintegral_iSup hmeas hmono]
  exact iSup_le h

/-! ## One step of the recursion (node `MK:lem8.1#operator-inequality`) -/

section Step

variable [NeZero d] {ξ Q : ℝ} {D : DistRd d → ContMetric d}
variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {W : WN d → Ω → ℝ}

theorem pairF_eq_lintegral (hD : IsStrongExpMetric d ξ Q D) (hW : IsWhiteNoise P W) (w : Fin d → ℝ)
    (M : ℝ≥0∞) (R ε : ℝ) :
    pairF D w M R ε = ∫⁻ ω, min (min (cubeExcess (D (Field.fieldX P W ω)) ε 0 1)
      (cubeExcess (D (Field.fieldX P W ω)) ε w 1)) M ^ R ∂P := by
  rw [pairF, lintegral_law_eq (Φ := fun h => pairB w M R (D h, ε)) hW
    ((measurable_pairB w M R).comp (hD.measurable.prodMk measurable_const))]
  refine lintegral_congr_ae ?_
  filter_upwards [Field.ae_isLength_fieldX hD hW] with ω hω
  rw [pairB, cubeExcess_eq_excB hω 0 one_pos, cubeExcess_eq_excB hω w one_pos]

theorem natCast_rpow_sub_one_mul (n : ℕ) {R : ℝ} (hR : 1 ≤ R) :
    (n : ℝ≥0∞) ^ (R - 1) * n = (n : ℝ≥0∞) ^ R := by
  rcases Nat.eq_zero_or_pos n with h | h
  · subst h
    simp [ENNReal.zero_rpow_of_pos (by linarith : (0 : ℝ) < R)]
  · have h0 : (n : ℝ≥0∞) ≠ 0 := by exact_mod_cast h.ne'
    conv_rhs => rw [show R = (R - 1) + 1 by ring, ENNReal.rpow_add _ _ h0 (ENNReal.natCast_ne_top n),
      ENNReal.rpow_one]

/-- **One step of the recursion** (MK l. 996–1047): the truncated pair at `(0, w)` is bounded by the skeleton
terms, the far child pairs (through a far bound `G`) and the near child pairs (through `B φ`, rescaled by the
coarse multiplier of the box `[-(L+1), L+2]^d`). -/
theorem pairF_step (hD : IsStrongExpMetric d ξ Q D) (hξ : 0 < ξ) (hW : IsWhiteNoise P W) {m : ℕ} (hm : 0 < m)
    (L : ℕ) (M : ℝ≥0∞) {R : ℝ} (hR : 1 ≤ R) {w : Fin d → ℝ} (hsep : ∃ i, 1 ≤ |w i|) (hwL : ∀ i, |w i| ≤ L)
    {φ : ℝ → ℝ≥0∞} (hφm : Measurable φ) {B : ℝ≥0∞}
    (hf : ∀ w' : Fin d → ℝ, (∃ i, 1 ≤ |w' i|) → (∀ i, |w' i| ≤ L) → ∀ ρ, 0 < ρ → pairF D w' M R ρ ≤ B * φ ρ)
    {G : ℝ → ℝ≥0∞} (hF : ∀ w' : Fin d → ℝ, (∃ i, (L : ℝ) < |w' i|) → ∀ ρ, 0 < ρ → pairF D w' M R ρ ≤ G ρ)
    {ε : ℝ} (hε : 0 < ε) {κ κ' S : ℝ≥0∞}
    (hκ : ∀ z : Rd d, ∫⁻ ω, φ (ε / 4 / coarseMult ξ Q P W (boxK L) (Real.log m) z ω) ∂P ≤ κ)
    (hκ' : ∀ z : Rd d, ∫⁻ ω, G (ε / 4 / coarseMult ξ Q P W (boxK (m * (L + 1))) (Real.log m) z ω) ∂P ≤ κ')
    (hS : ∀ a : Fin d → ℝ, ∫⁻ ω, skelInd (D (Field.fieldX P W ω)) a m ε ∂P ≤ S) :
    pairF D w M R ε ≤
      2 ^ (R - 1) * (2 ^ (R - 1) * (2 ^ (R - 1) * (((m : ℝ≥0∞) ^ d) ^ R * (S + S)))) +
      2 ^ (R - 1) * (2 ^ (R - 1) * (2 ^ R * (((farSet m L w).card : ℝ≥0∞) ^ R * κ'))) +
      2 ^ (R - 1) * (2 ^ R * (((nearSet m L w).card : ℝ≥0∞) ^ R * (B * κ))) := by
  have hR0 : 0 ≤ R := by linarith
  obtain ⟨i₀, hi₀⟩ := hsep
  have hL0 : (0 : ℝ) ≤ L := Nat.cast_nonneg L
  rw [pairF_eq_lintegral hD hW]
  refine (lintegral_pair_rpow_le_split hD hW w hm L M hε.le hR).trans ?_
  -- the near terms
  have hnear : ∀ kj ∈ nearSet m L w,
      ∫⁻ ω, childY (D (Field.fieldX P W ω)) w m M ε kj ^ R ∂P ≤ B * κ := by
    intro kj hkj
    have hkj' := Finset.mem_filter.1 hkj
    have hK := lintegral_childY_le hD hξ hW w hm M hR0 ε kj (isCompact_boxK (L : ℝ))
      (tripleCube_zero_subset_boxK hL0) (tripleCube_subset_boxK hkj'.2)
    refine hK.trans ?_
    set z := Scale.cornerPt (subCorner 0 1 m 1 kj.1)
    have hm𝒜 := measurable_coarseMult (P := P) (W := W) ξ Q (isCompact_boxK (d := d) (L : ℝ)) (Real.log m) z
    calc ∫⁻ ω, pairF D (childOff m w kj) M R
          (ε / 4 / coarseMult ξ Q P W (boxK (L : ℝ)) (Real.log m) z ω) ∂P
        ≤ ∫⁻ ω, B * φ (ε / 4 / coarseMult ξ Q P W (boxK (L : ℝ)) (Real.log m) z ω) ∂P := by
          refine lintegral_mono fun ω => hf _ ?_ hkj'.2 _ (div_pos (by positivity) (coarseMult_pos _ _ _ _ _ _))
          obtain ⟨hk, hj⟩ := Finset.mem_product.1 hkj'.1
          have hk' := Scale.mem_gen.1 hk i₀
          have hj' := Scale.mem_gen.1 hj i₀
          rw [pow_one] at hk' hj'
          have hc : (m : ℝ) ≤ |(m : ℝ) * w i₀| := by
            rw [abs_mul, Nat.abs_cast]
            nlinarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)]
          exact ⟨i₀, one_le_abs_child hc hk' hj'⟩
      _ = B * ∫⁻ ω, φ (ε / 4 / coarseMult ξ Q P W (boxK (L : ℝ)) (Real.log m) z ω) ∂P :=
          lintegral_const_mul _ (hφm.comp (measurable_const.div hm𝒜))
      _ ≤ B * κ := by gcongr; exact hκ z
  -- the far terms
  have hfar : ∀ kj ∈ farSet m L w,
      ∫⁻ ω, childY (D (Field.fieldX P W ω)) w m M ε kj ^ R ∂P ≤ κ' := by
    intro kj hkj
    have hkj' := Finset.mem_filter.1 hkj
    have hbd := abs_childOff_le hwL hkj'.1
    have hK := lintegral_childY_le hD hξ hW w hm M hR0 ε kj (isCompact_boxK ((m : ℝ) * (L + 1)))
      (tripleCube_zero_subset_boxK (by positivity)) (tripleCube_subset_boxK hbd)
    refine hK.trans ((lintegral_mono fun ω => hF _ ?_ _ (div_pos (by positivity)
      (coarseMult_pos _ _ _ _ _ _))).trans (hκ' _))
    push Not at hkj'
    obtain ⟨i, hi⟩ := hkj'.2
    exact ⟨i, hi⟩
  -- assemble
  have hS2 : (∫⁻ ω, skelInd (D (Field.fieldX P W ω)) 0 m ε ∂P) + ∫⁻ ω, skelInd (D (Field.fieldX P W ω)) w m ε ∂P
      ≤ S + S := add_le_add (hS 0) (hS w)
  have hsf : ∑ kj ∈ farSet m L w, ∫⁻ ω, childY (D (Field.fieldX P W ω)) w m M ε kj ^ R ∂P ≤
      (farSet m L w).card * κ' := by
    simpa [nsmul_eq_mul] using Finset.sum_le_card_nsmul _ _ _ hfar
  have hsn : ∑ kj ∈ nearSet m L w, ∫⁻ ω, childY (D (Field.fieldX P W ω)) w m M ε kj ^ R ∂P ≤
      (nearSet m L w).card * (B * κ) := by
    simpa [nsmul_eq_mul] using Finset.sum_le_card_nsmul _ _ _ hnear
  calc _ ≤ 2 ^ (R - 1) * (2 ^ (R - 1) * (2 ^ (R - 1) * (((m : ℝ≥0∞) ^ d) ^ R * (S + S)))) +
        2 ^ (R - 1) * (2 ^ (R - 1) * (2 ^ R * (((farSet m L w).card : ℝ≥0∞) ^ (R - 1) *
          ((farSet m L w).card * κ')))) +
        2 ^ (R - 1) * (2 ^ R * (((nearSet m L w).card : ℝ≥0∞) ^ (R - 1) *
          ((nearSet m L w).card * (B * κ)))) := by gcongr
    _ = _ := by
        rw [← natCast_rpow_sub_one_mul _ hR, ← natCast_rpow_sub_one_mul (nearSet m L w).card hR]
        ring

end Step

/-! ## Parameters (node `MK:lem8.1#parameters`) -/

theorem tendsto_affine_nhds (α β : ℝ) : Tendsto (fun u : ℝ => α * (1 + β * u)) (𝓝 0) (𝓝 α) :=
  (by fun_prop : Continuous fun u : ℝ => α * (1 + β * u)).tendsto' 0 α (by simp)

theorem tendsto_chi_affine (ξ γ α β : ℝ) :
    Tendsto (fun u : ℝ => Coarse.chi ξ γ (α * (1 + β * u))) (𝓝 0) (𝓝 (Coarse.chi ξ γ α)) :=
  (by unfold Coarse.chi; fun_prop : Continuous fun u : ℝ => Coarse.chi ξ γ (α * (1 + β * u))).tendsto' 0 _
    (by simp)

/-- **The exponents** (MK l. 976–990 at `δ = 0`): `R = 1 + u`, `s* = Δ(1 + 2u)`, `s₀ = Δ(1 − u)` for small `u > 0`. -/
theorem exists_params {γ ξ : ℝ} (hγd : γ ^ 2 = 2 * d) (hξ : 0 < ξ) {q r0 : ℝ} (hq : γ / ξ < q)
    (hr0 : γ / ξ < r0) (hr02 : r0 < 2 * (γ / ξ)) :
    ∃ u : ℝ, 0 < u ∧ u < 1 ∧ γ / ξ * (1 + 2 * u) < q ∧ γ / ξ * (1 + 2 * u) < (1 + u) * r0 ∧
      (1 + u) * r0 < 2 * (γ / ξ) ∧ ((d : ℝ) - 1) * (1 + u) < Coarse.chi ξ γ (γ / ξ * (1 + 1 * u)) ∧
      ((d : ℝ) - 1) * (1 + u) < Coarse.chi ξ γ (γ / ξ * (1 + 2 * u)) ∧
      ((d : ℝ) - 1) * (1 + u) < Coarse.chi ξ γ (γ / ξ * (1 + (-1) * u)) := by
  set Δ := γ / ξ with hΔ
  have hχΔ : Coarse.chi ξ γ Δ = d := by rw [chi_crit_eq hγd hξ]; simp [hΔ]
  have hd1 : Tendsto (fun u : ℝ => ((d : ℝ) - 1) * (1 + u)) (𝓝 0) (𝓝 ((d : ℝ) - 1)) := by
    simpa using tendsto_affine_nhds ((d : ℝ) - 1) 1
  have hr : Tendsto (fun u : ℝ => (1 + u) * r0) (𝓝 0) (𝓝 r0) := by
    simpa [mul_comm] using tendsto_affine_nhds r0 1
  have e1 : ∀ᶠ u in 𝓝 (0 : ℝ), u < 1 := eventually_lt_nhds one_pos
  have e2 := (tendsto_affine_nhds Δ 2).eventually (gt_mem_nhds hq)
  have e3 := (tendsto_affine_nhds Δ 2).eventually_lt hr hr0
  have e4 := hr.eventually (gt_mem_nhds hr02)
  have hlt : (d : ℝ) - 1 < Coarse.chi ξ γ Δ := by rw [hχΔ]; linarith
  have e5 := hd1.eventually_lt (tendsto_chi_affine ξ γ Δ 1) hlt
  have e6 := hd1.eventually_lt (tendsto_chi_affine ξ γ Δ 2) hlt
  have e7 := hd1.eventually_lt (tendsto_chi_affine ξ γ Δ (-1)) hlt
  have hall := (eventually_nhdsWithin_of_eventually_nhds (e1.and (e2.and (e3.and (e4.and (e5.and (e6.and e7)))))))
    |>.and (eventually_mem_nhdsWithin (s := Set.Ioi (0 : ℝ)) (a := 0))
  obtain ⟨u, ⟨h1, h2, h3, h4, h5, h6, h7⟩, hu⟩ := hall.exists
  exact ⟨u, hu, h1, h2, h3, h4, h5, h6, h7⟩

/-- `(m : ℝ)^e ≤ η` eventually, for `e < 0`. -/
theorem eventually_natCast_rpow_le {e η : ℝ} (he : e < 0) (hη : 0 < η) :
    ∀ᶠ m : ℕ in atTop, ((m : ℝ)) ^ e ≤ η := by
  have h := (tendsto_rpow_neg_atTop (y := -e) (by linarith)).comp tendsto_natCast_atTop_atTop
  simp only [neg_neg] at h
  exact (h.eventually (gt_mem_nhds hη)).mono fun m hm => hm.le

/-! ## The a-priori bound, the skeleton terms and the far bound -/

instance isProbabilityMeasure_fieldXLaw [NeZero d] : IsProbabilityMeasure (Field.fieldXLaw d) := by
  have hW₀ := ConformalDimension.Field.isWhiteNoise_stdWN (d := d)
  have := hW₀.isProbabilityMeasure
  exact (Measure.isProbabilityMeasure_map_iff (Field.measurable_fieldX hW₀).aemeasurable).2 this

theorem excB_eq_zero_or_one_le (a : Fin d → ℝ) (s : ℝ) (p : ContMetric d × ℝ) :
    excB a s p = 0 ∨ 1 ≤ excB a s p := by
  unfold excB
  induction Coarse.internalCoverNumB (tripleCube a s) (cube a s) p using ENat.recTopCoe with
  | top => right; simp
  | coe k =>
    have e : ((k : ℕ∞) : ℝ≥0∞) = (k : ℝ≥0∞) := rfl
    rw [e, ← Nat.cast_one (R := ℝ≥0∞), ← ENNReal.natCast_sub]
    rcases Nat.eq_zero_or_pos (k - 1) with h | h
    · left; rw [h]; simp
    · right; exact_mod_cast h

/-- **The a-priori bound** (node `MK:lem8.1#a-priori-bound`): `F_w^{(M)}(ρ) ≤ max(1, C₀) M^R ρ^{-s₀}`, from TT-2's
moment `E K_ρ^{p₀} ≤ C₀ min(ρ^{-p₀Δ}, ρ^{-s₀})` (`s₀ = p₀ r₀`). -/
theorem pairF_apriori [NeZero d] {D : DistRd d → ContMetric d} (w : Fin d → ℝ) (M : ℝ≥0∞)
    (hM : M ≠ ⊤) {R : ℝ} (hR : 0 < R) {p₀ Δ r₀ C₀ : ℝ} (hp₀ : 0 ≤ p₀) (hr₀ : 0 ≤ r₀)
    (hmom : ∀ ρ : ℝ, 0 < ρ → ∫⁻ h, excB 0 1 (D h, ρ) ^ p₀ ∂(Field.fieldXLaw d) ≤
      ENNReal.ofReal (C₀ * min (ρ ^ (-(p₀ * Δ))) (ρ ^ (-(p₀ * r₀))))) {ρ : ℝ} (hρ : 0 < ρ) :
    pairF D w M R ρ ≤ ENNReal.ofReal (max 1 C₀) * M ^ R * ENNReal.ofReal (ρ ^ (-(p₀ * r₀))) := by
  have hMR : M ^ R ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg hR.le hM
  have hpt1 : ∀ h : DistRd d, pairB w M R (D h, ρ) ≤ M ^ R := fun h =>
    ENNReal.rpow_le_rpow (min_le_right _ _) hR.le
  have hpt2 : ∀ h : DistRd d, pairB w M R (D h, ρ) ≤ M ^ R * excB 0 1 (D h, ρ) ^ p₀ := by
    intro h
    rcases excB_eq_zero_or_one_le 0 1 (D h, ρ) with h0 | h1
    · simp only [pairB, h0, zero_min, ENNReal.zero_rpow_of_pos hR]
      exact zero_le
    · calc pairB w M R (D h, ρ) ≤ M ^ R := hpt1 h
        _ = M ^ R * 1 := (mul_one _).symm
        _ ≤ M ^ R * excB 0 1 (D h, ρ) ^ p₀ := by
            gcongr
            calc (1 : ℝ≥0∞) = 1 ^ p₀ := (ENNReal.one_rpow _).symm
              _ ≤ _ := ENNReal.rpow_le_rpow h1 hp₀
  rcases le_total ρ 1 with hρ1 | hρ1
  · calc pairF D w M R ρ ≤ ∫⁻ _h, M ^ R ∂(Field.fieldXLaw d) := lintegral_mono hpt1
      _ = M ^ R := by simp
      _ = 1 * M ^ R * 1 := by ring
      _ ≤ ENNReal.ofReal (max 1 C₀) * M ^ R * ENNReal.ofReal (ρ ^ (-(p₀ * r₀))) := by
          gcongr
          · rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (le_max_left _ _)
          · rw [← ENNReal.ofReal_one]
            exact ENNReal.ofReal_le_ofReal
              (Real.one_le_rpow_of_pos_of_le_one_of_nonpos hρ hρ1 (by nlinarith [mul_nonneg hp₀ hr₀]))
  · calc pairF D w M R ρ ≤ ∫⁻ h, M ^ R * excB 0 1 (D h, ρ) ^ p₀ ∂(Field.fieldXLaw d) := lintegral_mono hpt2
      _ = M ^ R * ∫⁻ h, excB 0 1 (D h, ρ) ^ p₀ ∂(Field.fieldXLaw d) := lintegral_const_mul' _ _ hMR
      _ ≤ M ^ R * ENNReal.ofReal (C₀ * min (ρ ^ (-(p₀ * Δ))) (ρ ^ (-(p₀ * r₀)))) := by gcongr; exact hmom ρ hρ
      _ ≤ M ^ R * ENNReal.ofReal (max 1 C₀ * ρ ^ (-(p₀ * r₀))) :=
          mul_le_mul_right (ENNReal.ofReal_le_ofReal (mul_le_mul (le_max_right _ _) (min_le_right _ _)
            (le_min (Real.rpow_nonneg hρ.le _) (Real.rpow_nonneg hρ.le _)) (by positivity))) _
      _ = _ := by rw [ENNReal.ofReal_mul (by positivity)]; ring

theorem min_one_mul_le (x K : ℝ≥0∞) : min 1 (x * K) ≤ max 1 K * min 1 x := by
  rcases le_total 1 x with h | h
  · rw [min_eq_left h, mul_one]; exact (min_le_left _ _).trans (le_max_left _ _)
  · rw [min_eq_right h]
    exact (min_le_right _ _).trans (by rw [mul_comm]; gcongr; exact le_max_right _ _)

section Skel

variable [NeZero d] {ξ Q : ℝ} {D : DistRd d → ContMetric d}
variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {W : WN d → Ω → ℝ}

/-- **The skeleton terms** (node `MK:lem8.1#skeleton-terms`): `P(L_A > ε/2) ≤ max(1, 2^q C) min(ε^{-a}, ε^{-b})` for
`a, b ≤ q`, from `E L_A^q ≤ C`. -/
theorem lintegral_skelInd_le (hW : IsWhiteNoise P W) (a : Fin d → ℝ) (m : ℕ) {q Csk : ℝ} (hq : 0 < q)
    (hsk : ∫⁻ ω, diamIn (D (Field.fieldX P W ω)) (tripleCube a 1) (skeleton m a 1) ^ q ∂P ≤ ENNReal.ofReal Csk)
    {a' b' ε : ℝ} (hε : 0 < ε) (ha' : 0 ≤ a') (hb' : 0 ≤ b') (haq : a' ≤ q) (hbq : b' ≤ q) :
    ∫⁻ ω, skelInd (D (Field.fieldX P W ω)) a m ε ∂P ≤
      max 1 (ENNReal.ofReal (2 ^ q) * ENNReal.ofReal Csk) * wE a' b' ε := by
  have hP := hW.isProbabilityMeasure
  have hε2 : 0 < ε / 2 := by positivity
  have hc : ENNReal.ofReal ((ε / 2) ^ (-q)) ≠ ⊤ := ENNReal.ofReal_ne_top
  have hpt : ∀ ω, skelInd (D (Field.fieldX P W ω)) a m ε ≤
      min 1 (ENNReal.ofReal ((ε / 2) ^ (-q)) *
        diamIn (D (Field.fieldX P W ω)) (tripleCube a 1) (skeleton m a 1) ^ q) := by
    intro ω
    unfold skelInd
    split_ifs with h
    · refine le_min le_rfl ?_
      have h1 : ENNReal.ofReal ((ε / 2) ^ q) ≤
          diamIn (D (Field.fieldX P W ω)) (tripleCube a 1) (skeleton m a 1) ^ q := by
        rw [← ENNReal.ofReal_rpow_of_nonneg hε2.le hq.le]
        exact ENNReal.rpow_le_rpow h.le hq.le
      calc (1 : ℝ≥0∞) = ENNReal.ofReal ((ε / 2) ^ (-q)) * ENNReal.ofReal ((ε / 2) ^ q) := by
            rw [← ENNReal.ofReal_mul (Real.rpow_nonneg hε2.le _), ← Real.rpow_add hε2]; simp
        _ ≤ _ := by gcongr
    · exact zero_le
  calc ∫⁻ ω, skelInd (D (Field.fieldX P W ω)) a m ε ∂P
      ≤ min (∫⁻ _ω, (1 : ℝ≥0∞) ∂P) (∫⁻ ω, ENNReal.ofReal ((ε / 2) ^ (-q)) *
          diamIn (D (Field.fieldX P W ω)) (tripleCube a 1) (skeleton m a 1) ^ q ∂P) :=
        le_min (lintegral_mono fun ω => (hpt ω).trans (min_le_left _ _))
          (lintegral_mono fun ω => (hpt ω).trans (min_le_right _ _))
    _ ≤ min 1 (ENNReal.ofReal ((ε / 2) ^ (-q)) * ENNReal.ofReal Csk) := by
        rw [lintegral_const_mul' _ _ hc]
        simp only [lintegral_const, measure_univ, mul_one]
        gcongr
    _ = min 1 (ENNReal.ofReal (ε ^ (-q)) * (ENNReal.ofReal (2 ^ q) * ENNReal.ofReal Csk)) := by
        rw [ofReal_div_rpow_neg hε (by norm_num : (0 : ℝ) < 2) q, mul_assoc]
    _ ≤ max 1 (ENNReal.ofReal (2 ^ q) * ENNReal.ofReal Csk) * min 1 (ENNReal.ofReal (ε ^ (-q))) :=
        min_one_mul_le _ _
    _ ≤ _ := by gcongr; exact min_one_le_wE hε ha' hb' haq hbq

end Skel

/-- `(ofReal (C min(x, y)))^2 = ofReal(C²) min(x², y²)` for the far bound. -/
theorem sq_ofReal_mul_min {C ρ α β : ℝ} (hC : 0 ≤ C) (hρ : 0 < ρ) :
    (ENNReal.ofReal (C * min (ρ ^ (-α)) (ρ ^ (-β)))) ^ 2 =
      ENNReal.ofReal (C ^ 2) * wE (2 * α) (2 * β) ρ := by
  have hx := Real.rpow_nonneg hρ.le (-α)
  have hy := Real.rpow_nonneg hρ.le (-β)
  have hsq : ∀ γ' : ℝ, (ρ ^ (-γ')) ^ 2 = ρ ^ (-(2 * γ')) := by
    intro γ'
    rw [← Real.rpow_natCast, ← Real.rpow_mul hρ.le]
    congr 1; push_cast; ring
  rw [← ENNReal.ofReal_pow (by positivity), mul_pow, wE, ← ENNReal.ofReal_min, ← ENNReal.ofReal_mul (by positivity)]
  congr 2
  rcases le_total (ρ ^ (-α)) (ρ ^ (-β)) with h | h
  · rw [min_eq_left h, min_eq_left (by rw [← hsq, ← hsq]; exact pow_le_pow_left₀ hx h 2), hsq]
  · rw [min_eq_right h, min_eq_right (by rw [← hsq, ← hsq]; exact pow_le_pow_left₀ hy h 2), hsq]

/-- **The far bound** (node `MK:lem8.1#larger-offsets`): `F_w^{(M)}(ρ) ≤ C₁² wE_{R Δ, R r₀}(ρ)` for `|w_i| > 5`. -/
theorem pairF_far_le [NeZero d] {ξ Q : ℝ} {D : DistRd d → ContMetric d} (hD : IsStrongExpMetric d ξ Q D)
    (hξ : 0 < ξ) {w : Fin d → ℝ} {i : Fin d} (hw : 5 < |w i|) (M : ℝ≥0∞) {R Δ r₀ C₁ : ℝ} (hR : 0 < R)
    (hC₁ : 0 ≤ C₁)
    (hmom : ∀ ρ : ℝ, 0 < ρ → ∫⁻ h, excB 0 1 (D h, ρ) ^ (R / 2) ∂(Field.fieldXLaw d) ≤
      ENNReal.ofReal (C₁ * min (ρ ^ (-(R / 2 * Δ))) (ρ ^ (-(R / 2 * r₀))))) {ρ : ℝ} (hρ : 0 < ρ) :
    pairF D w M R ρ ≤ ENNReal.ofReal (C₁ ^ 2) * wE (R * Δ) (R * r₀) ρ := by
  have h := pairF_le_of_far hD hξ hw M (p := R / 2) (by positivity) ρ
  rw [show 2 * (R / 2) = R by ring] at h
  refine h.trans ?_
  calc (∫⁻ h, excB 0 1 (D h, ρ) ^ (R / 2) ∂(Field.fieldXLaw d)) ^ 2
      ≤ (ENNReal.ofReal (C₁ * min (ρ ^ (-(R / 2 * Δ))) (ρ ^ (-(R / 2 * r₀))))) ^ 2 := by
        gcongr; exact hmom ρ hρ
    _ = _ := by
        rw [sq_ofReal_mul_min hC₁ hρ]
        congr 2 <;> ring

/-! ## The contraction constant (node `MK:lem8.1#contraction`) -/

theorem exp_neg_log_mul {m : ℝ} (hm : 0 < m) (c : ℝ) : Real.exp (-(Real.log m * c)) = m ^ (-c) := by
  rw [Real.rpow_def_of_pos hm]; ring_nf

/-- A large `m` makes `A m^e ((C_a m^{-χ_a} + C_b m^{-χ_b})(x + y) + C_c m^{-χ_c} z) ≤ 1/2` when `e < χ_a, χ_b, χ_c`. -/
theorem exists_m_contract {A Ca Cb Cc x y z e χa χb χc : ℝ} (hA : 0 ≤ A) (hCa : 0 ≤ Ca) (hCb : 0 ≤ Cb)
    (hCc : 0 ≤ Cc) (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) (ha : e < χa) (hb : e < χb) (hc : e < χc) :
    ∃ m : ℕ, 1 ≤ m ∧ A * ((m : ℝ) ^ e * ((Ca * (m : ℝ) ^ (-χa) + Cb * (m : ℝ) ^ (-χb)) * (x + y) +
      Cc * (m : ℝ) ^ (-χc) * z)) ≤ 1 / 2 := by
  set K := A * (Ca + Cb + Cc) * (x + y + z) with hK
  have hK0 : 0 ≤ K := by positivity
  set η := 1 / (2 * (K + 1)) with hη
  have hη0 : 0 < η := by positivity
  have h1 := eventually_natCast_rpow_le (show e - χa < 0 by linarith) hη0
  have h2 := eventually_natCast_rpow_le (show e - χb < 0 by linarith) hη0
  have h3 := eventually_natCast_rpow_le (show e - χc < 0 by linarith) hη0
  obtain ⟨m, hm1, hma, hmb, hmc⟩ := ((eventually_ge_atTop 1).and (h1.and (h2.and h3))).exists
  refine ⟨m, hm1, ?_⟩
  have hm : (0 : ℝ) < m := by exact_mod_cast hm1
  have e1 : ∀ χ : ℝ, (m : ℝ) ^ e * (m : ℝ) ^ (-χ) = (m : ℝ) ^ (e - χ) := fun χ => by
    rw [← Real.rpow_add hm]; ring_nf
  have hexp : (m : ℝ) ^ e * ((Ca * (m : ℝ) ^ (-χa) + Cb * (m : ℝ) ^ (-χb)) * (x + y) + Cc * (m : ℝ) ^ (-χc) * z)
      = (Ca * ((m : ℝ) ^ e * (m : ℝ) ^ (-χa)) + Cb * ((m : ℝ) ^ e * (m : ℝ) ^ (-χb))) * (x + y) +
        Cc * ((m : ℝ) ^ e * (m : ℝ) ^ (-χc)) * z := by ring
  rw [hexp, e1, e1, e1]
  have hpa := Real.rpow_nonneg hm.le (e - χa)
  have hpb := Real.rpow_nonneg hm.le (e - χb)
  have hpc := Real.rpow_nonneg hm.le (e - χc)
  calc A * ((Ca * (m : ℝ) ^ (e - χa) + Cb * (m : ℝ) ^ (e - χb)) * (x + y) + Cc * (m : ℝ) ^ (e - χc) * z)
      ≤ A * ((Ca * η + Cb * η) * (x + y) + Cc * η * z) := by gcongr
    _ = K * η - A * η * ((Ca + Cb) * z + Cc * (x + y)) := by rw [hK]; ring
    _ ≤ K * η := by
        have : 0 ≤ A * η * ((Ca + Cb) * z + Cc * (x + y)) := by positivity
        linarith
    _ ≤ 1 / 2 := by
        rw [hη, mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith

/-! ## The near class (nodes `#operator-inequality`, `#contraction`, `#iteration-monotone`) -/

/-- **The recursion closes on the near class** `{w : ∃ i, |w_i| ≥ 1, ‖w‖_∞ ≤ 6}`: given the far bound, the a-priori
bound, the coarse moments of the two boxes, the skeleton bound and a contraction constant `K₁ ≤ 1/2`, the untruncated
pair satisfies `F_w(ρ) ≤ 2 C₂ min(ρ^{-a}, ρ^{-s*})`. -/
theorem near_core [NeZero d] {ξ Q : ℝ} {D : DistRd d → ContMetric d} (hD : IsStrongExpMetric d ξ Q D) (hξ : 0 < ξ)
    {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {W : WN d → Ω → ℝ} (hW : IsWhiteNoise P W)
    {R a sS s0 : ℝ} (hR : 1 ≤ R) {m : ℕ} (hm : 0 < m) {C1sq Cap Ia Ib Ic Ja Jb : ℝ} (hC1sq : 0 ≤ C1sq)
    (hIa0 : 0 ≤ Ia) (hIb0 : 0 ≤ Ib) (hIc0 : 0 ≤ Ic) (hJa0 : 0 ≤ Ja) (hJb0 : 0 ≤ Jb) {S0 : ℝ≥0∞} (hS0 : S0 ≠ ⊤)
    (hfar : ∀ w' : Fin d → ℝ, (∃ i, ((6 : ℕ) : ℝ) < |w' i|) → ∀ (M : ℝ≥0∞) (ρ : ℝ), 0 < ρ →
      pairF D w' M R ρ ≤ ENNReal.ofReal C1sq * wE a sS ρ)
    (hap : ∀ (w' : Fin d → ℝ) (M : ℝ≥0∞), M ≠ ⊤ → ∀ ρ : ℝ, 0 < ρ →
      pairF D w' M R ρ ≤ ENNReal.ofReal Cap * M ^ R * ENNReal.ofReal (ρ ^ (-s0)))
    (hIa : ∀ z : Rd d, ∫⁻ ω, ENNReal.ofReal (coarseMult ξ Q P W (boxK ((6 : ℕ) : ℝ)) (Real.log m) z ω ^ a) ∂P ≤
      ENNReal.ofReal Ia)
    (hIb : ∀ z : Rd d, ∫⁻ ω, ENNReal.ofReal (coarseMult ξ Q P W (boxK ((6 : ℕ) : ℝ)) (Real.log m) z ω ^ sS) ∂P ≤
      ENNReal.ofReal Ib)
    (hIc : ∀ z : Rd d, ∫⁻ ω, ENNReal.ofReal (coarseMult ξ Q P W (boxK ((6 : ℕ) : ℝ)) (Real.log m) z ω ^ s0) ∂P ≤
      ENNReal.ofReal Ic)
    (hJa : ∀ z : Rd d, ∫⁻ ω, ENNReal.ofReal (coarseMult ξ Q P W (boxK ((m : ℝ) * (((6 : ℕ) : ℝ) + 1)))
      (Real.log m) z ω ^ a) ∂P ≤ ENNReal.ofReal Ja)
    (hJb : ∀ z : Rd d, ∫⁻ ω, ENNReal.ofReal (coarseMult ξ Q P W (boxK ((m : ℝ) * (((6 : ℕ) : ℝ) + 1)))
      (Real.log m) z ω ^ sS) ∂P ≤ ENNReal.ofReal Jb)
    (hS : ∀ (a' : Fin d → ℝ) (ε : ℝ), 0 < ε →
      ∫⁻ ω, skelInd (D (Field.fieldX P W ω)) a' m ε ∂P ≤ S0 * wE a sS ε)
    (hK1 : (2 : ℝ≥0∞) ^ (R - 1) * (2 ^ R * (((2 * 6 ^ 2 * (m * (2 * 6 + 1)) ^ (d - 1) : ℕ) : ℝ≥0∞)) ^ R *
      ENNReal.ofReal ((Ia + Ib) * (4 ^ a + 4 ^ sS) + Ic * 4 ^ s0)) ≤ 1 / 2) :
    ∃ C₂ : ℝ≥0∞, C₂ ≠ ⊤ ∧ ∀ w : Fin d → ℝ, (∃ i, 1 ≤ |w i|) → (∀ i, |w i| ≤ ((6 : ℕ) : ℝ)) →
      ∀ ρ : ℝ, 0 < ρ → pairF D w ⊤ R ρ ≤ 2 * C₂ * wE a sS ρ := by
  set κr := (Ia + Ib) * (4 ^ a + 4 ^ sS) + Ic * 4 ^ s0 with hκr
  set κr' := C1sq * ((Ja + Jb) * (4 ^ a + 4 ^ sS)) with hκr'
  set N0 : ℕ := 2 * 6 ^ 2 * (m * (2 * 6 + 1)) ^ (d - 1) with hN0
  set n3b : ℕ := (m ^ 1) ^ d * (m ^ 1) ^ d with hn3b
  have h2 : (2 : ℝ≥0∞) ≠ ⊤ := ENNReal.ofNat_ne_top
  have hR0 : 0 ≤ R := by linarith
  have hc1 : (2 : ℝ≥0∞) ^ (R - 1) ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg (by linarith) h2
  have hc2 : (2 : ℝ≥0∞) ^ R ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg hR0 h2
  have hmR : ((m : ℝ≥0∞) ^ d) ^ R ≠ ⊤ :=
    ENNReal.rpow_ne_top_of_nonneg hR0 (ENNReal.pow_ne_top (ENNReal.natCast_ne_top m))
  have hn3R : ((n3b : ℕ) : ℝ≥0∞) ^ R ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg hR0 (ENNReal.natCast_ne_top _)
  set C₂ : ℝ≥0∞ := (2 : ℝ≥0∞) ^ (R - 1) * ((2 : ℝ≥0∞) ^ (R - 1) * ((2 : ℝ≥0∞) ^ (R - 1) *
      (((m : ℝ≥0∞) ^ d) ^ R * (S0 + S0)))) +
    (2 : ℝ≥0∞) ^ (R - 1) * ((2 : ℝ≥0∞) ^ (R - 1) * ((2 : ℝ≥0∞) ^ R * (((n3b : ℕ) : ℝ≥0∞) ^ R *
      ENNReal.ofReal κr'))) with hC₂
  have hC₂T : C₂ ≠ ⊤ := by
    refine ENNReal.add_ne_top.2 ⟨?_, ?_⟩
    · exact ENNReal.mul_ne_top hc1 (ENNReal.mul_ne_top hc1 (ENNReal.mul_ne_top hc1
        (ENNReal.mul_ne_top hmR (ENNReal.add_ne_top.2 ⟨hS0, hS0⟩))))
    · exact ENNReal.mul_ne_top hc1 (ENNReal.mul_ne_top hc1 (ENNReal.mul_ne_top hc2
        (ENNReal.mul_ne_top hn3R ENNReal.ofReal_ne_top)))
  refine ⟨C₂, hC₂T, fun w hsep hbd ρ hρ => ?_⟩
  refine pairF_top_le hD.measurable w hR ρ fun n => ?_
  set f : ℝ → ℝ≥0∞ := fun ρ => ⨆ (w' : Fin d → ℝ) (_ : (∃ i, 1 ≤ |w' i|) ∧ ∀ i, |w' i| ≤ ((6 : ℕ) : ℝ)),
    pairF D w' n R ρ with hf
  have hfle : ∀ (w' : Fin d → ℝ), (∃ i, 1 ≤ |w' i|) → (∀ i, |w' i| ≤ ((6 : ℕ) : ℝ)) → ∀ ρ,
      pairF D w' n R ρ ≤ f ρ := fun w' h1 h2 ρ =>
    le_iSup₂ (f := fun (w'' : Fin d → ℝ) (_ : (∃ i, 1 ≤ |w'' i|) ∧ ∀ i, |w'' i| ≤ ((6 : ℕ) : ℝ)) =>
      pairF D w'' n R ρ) w' ⟨h1, h2⟩
  refine (hfle w hsep hbd ρ).trans ?_
  have hCap : ENNReal.ofReal Cap * (n : ℝ≥0∞) ^ R ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.rpow_ne_top_of_nonneg hR0 (ENNReal.natCast_ne_top n))
  refine sup_trick (f := f) (wt := wE a sS) (v := fun ρ => ENNReal.ofReal (ρ ^ (-s0)))
    (fun ρ hρ => ⟨wE_pos hρ, wE_ne_top _ _ _⟩)
    (fun ρ hρ => ⟨ENNReal.ofReal_pos.2 (Real.rpow_pos_of_pos hρ _), ENNReal.ofReal_ne_top⟩) hCap hK1 hC₂T
    (fun ρ hρ => iSup₂_le fun w' _ => hap w' n (ENNReal.natCast_ne_top n) ρ hρ) ?_ ρ hρ
  intro δ hδ B hB ε hε
  refine iSup₂_le fun w' hw' => ?_
  obtain ⟨⟨i₀, hi₀⟩, hw'b⟩ := hw'
  set φ : ℝ → ℝ≥0∞ := fun ρ => wE a sS ρ + ENNReal.ofReal δ * ENNReal.ofReal (ρ ^ (-s0)) with hφ
  have hφm : Measurable φ := (measurable_wE a sS).add
    (measurable_const.mul (ENNReal.measurable_ofReal.comp (measurable_id.pow_const _)))
  have hε4 : 0 < ε / 4 := by positivity
  have hκ : ∀ z : Rd d, ∫⁻ ω, φ (ε / 4 / coarseMult ξ Q P W (boxK ((6 : ℕ) : ℝ)) (Real.log m) z ω) ∂P ≤
      ENNReal.ofReal κr * φ ε := by
    intro z
    refine lintegral_phi_le (coarseMult_pos ξ Q _ _ z) (measurable_coarseMult ξ Q (isCompact_boxK _) _ z)
      a sS s0 δ hε ?_ ?_
    · calc ((∫⁻ ω, ENNReal.ofReal (coarseMult ξ Q P W (boxK ((6 : ℕ) : ℝ)) (Real.log m) z ω ^ a) ∂P) +
            ∫⁻ ω, ENNReal.ofReal (coarseMult ξ Q P W (boxK ((6 : ℕ) : ℝ)) (Real.log m) z ω ^ sS) ∂P) *
            (ENNReal.ofReal (4 ^ a) + ENNReal.ofReal (4 ^ sS))
          ≤ (ENNReal.ofReal Ia + ENNReal.ofReal Ib) * (ENNReal.ofReal (4 ^ a) + ENNReal.ofReal (4 ^ sS)) := by
            gcongr
            exacts [hIa z, hIb z]
        _ = ENNReal.ofReal ((Ia + Ib) * (4 ^ a + 4 ^ sS)) := by
            rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_add hIa0 hIb0,
              ENNReal.ofReal_add (by positivity) (by positivity)]
        _ ≤ ENNReal.ofReal κr := ENNReal.ofReal_le_ofReal (le_add_of_nonneg_right (by positivity))
    · calc (∫⁻ ω, ENNReal.ofReal (coarseMult ξ Q P W (boxK ((6 : ℕ) : ℝ)) (Real.log m) z ω ^ s0) ∂P) *
            ENNReal.ofReal (4 ^ s0)
          ≤ ENNReal.ofReal Ic * ENNReal.ofReal (4 ^ s0) := by gcongr; exact hIc z
        _ = ENNReal.ofReal (Ic * 4 ^ s0) := by rw [ENNReal.ofReal_mul hIc0]
        _ ≤ ENNReal.ofReal κr := ENNReal.ofReal_le_ofReal (le_add_of_nonneg_left (by positivity))
  have hκ' : ∀ z : Rd d, ∫⁻ ω, ENNReal.ofReal C1sq * wE a sS (ε / 4 /
      coarseMult ξ Q P W (boxK ((m : ℝ) * (((6 : ℕ) : ℝ) + 1))) (Real.log m) z ω) ∂P ≤
      ENNReal.ofReal κr' * wE a sS ε := by
    intro z
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    calc ENNReal.ofReal C1sq * ∫⁻ ω, wE a sS (ε / 4 /
          coarseMult ξ Q P W (boxK ((m : ℝ) * (((6 : ℕ) : ℝ) + 1))) (Real.log m) z ω) ∂P
        ≤ ENNReal.ofReal C1sq * (((∫⁻ ω, ENNReal.ofReal (coarseMult ξ Q P W
            (boxK ((m : ℝ) * (((6 : ℕ) : ℝ) + 1))) (Real.log m) z ω ^ a) ∂P) + ∫⁻ ω, ENNReal.ofReal (coarseMult ξ Q
            P W (boxK ((m : ℝ) * (((6 : ℕ) : ℝ) + 1))) (Real.log m) z ω ^ sS) ∂P) * wE a sS (ε / 4)) := by
          gcongr
          exact lintegral_wE_div_le (coarseMult_pos ξ Q _ _ z) a sS hε4
      _ ≤ ENNReal.ofReal C1sq * ((ENNReal.ofReal Ja + ENNReal.ofReal Jb) *
            ((ENNReal.ofReal (4 ^ a) + ENNReal.ofReal (4 ^ sS)) * wE a sS ε)) := by
          gcongr
          · exact hJa z
          · exact hJb z
          · exact wE_div_le hε (by norm_num)
      _ = ENNReal.ofReal κr' * wE a sS ε := by
          rw [hκr', ENNReal.ofReal_mul hC1sq, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_add hJa0 hJb0,
            ENNReal.ofReal_add (by positivity) (by positivity)]
          ring
  have hstep := pairF_step hD hξ hW hm 6 (n : ℝ≥0∞) hR ⟨i₀, hi₀⟩ hw'b hφm (B := B)
    (fun w'' h1 h2 ρ hρ => (hfle w'' h1 h2 ρ).trans (hB ρ hρ))
    (G := fun ρ => ENNReal.ofReal C1sq * wE a sS ρ) (fun w'' h ρ hρ => hfar w'' h n ρ hρ) hε
    (κ := ENNReal.ofReal κr * φ ε) (κ' := ENNReal.ofReal κr' * wE a sS ε) (S := S0 * wE a sS ε) hκ hκ'
    (fun a' => hS a' ε hε)
  have hN : ((nearSet m 6 w').card : ℝ≥0∞) ≤ ((N0 : ℕ) : ℝ≥0∞) := by
    exact_mod_cast card_nearSet_le hi₀
  have hn3 : ((farSet m 6 w').card : ℝ≥0∞) ≤ ((n3b : ℕ) : ℝ≥0∞) := by
    have : (farSet m 6 w').card ≤ n3b :=
      (Finset.card_filter_le _ _).trans (by rw [Finset.card_product, Scale.card_gen])
    exact_mod_cast this
  refine hstep.trans ?_
  calc _ ≤ 2 ^ (R - 1) * (2 ^ (R - 1) * (2 ^ (R - 1) * (((m : ℝ≥0∞) ^ d) ^ R *
          (S0 * wE a sS ε + S0 * wE a sS ε)))) +
        2 ^ (R - 1) * (2 ^ (R - 1) * (2 ^ R * (((n3b : ℕ) : ℝ≥0∞) ^ R * (ENNReal.ofReal κr' * wE a sS ε)))) +
        2 ^ (R - 1) * (2 ^ R * (((N0 : ℕ) : ℝ≥0∞) ^ R * (B * (ENNReal.ofReal κr * φ ε)))) := by gcongr
    _ = (2 : ℝ≥0∞) ^ (R - 1) * (2 ^ R * (((N0 : ℕ) : ℝ≥0∞)) ^ R * ENNReal.ofReal κr) * B * φ ε +
          C₂ * wE a sS ε := by rw [hC₂]; ring

/-! ## The unit cubes (node `MK:lem8.1#unit-cubes`) -/

/-- **Lemma 8.1 for unit cubes** (MK l. 966–1062 at `δ = 0`), conditional on TT-2's moments in law (corner `0`,
side `1`): for every offset `w` with some `|w_i| ≥ 1`, `E[min(K_ρ(Q₀), K_ρ(Q_w))^R] ≤ C min(ρ^{-RΔ}, ρ^{-Rλ})`, with `C`
uniform in `w`. -/
theorem unit_core [NeZero d] (hd : 2 ≤ d) {γ ξ : ℝ} (hγ : 0 < γ) (hγd : γ ^ 2 = 2 * d) (hξ : 0 < ξ)
    {D : DistRd d → ContMetric d} (hD : IsStrongExpMetric d ξ γ D) {q : ℝ} (hq : γ / ξ < q)
    (hq2 : q < 2 * γ / ξ) (hqχ : (d : ℝ) - 1 < Coarse.chi ξ γ q) {rb : ℝ} (hrb : γ / ξ < rb)
    (hmom : ∀ r p : ℝ, γ / ξ < r → r < rb → 0 < p → p < (γ / ξ) / r → ∃ C : ℝ, 0 ≤ C ∧ ∀ ρ : ℝ, 0 < ρ →
      ∫⁻ h, excB 0 1 (D h, ρ) ^ p ∂(Field.fieldXLaw d) ≤
        ENNReal.ofReal (C * min (ρ ^ (-(p * (γ / ξ)))) (ρ ^ (-(p * r))))) :
    ∃ R lam : ℝ, 1 < R ∧ γ / ξ < lam ∧ R * lam < q ∧ ∃ C : ℝ, 0 ≤ C ∧ ∀ w : Fin d → ℝ, (∃ i, 1 ≤ |w i|) →
      ∀ ρ : ℝ, 0 < ρ → pairF D w ⊤ R ρ ≤ ENNReal.ofReal C * wE (R * (γ / ξ)) (R * lam) ρ := by
  have hΔ1 : 1 < γ / ξ := one_lt_gamma_div_xi_crit hd hγ hγd hξ hD
  have hq2' : q < 2 * (γ / ξ) := by rw [← mul_div_assoc]; exact hq2
  have hq0 : 0 < q := by linarith
  set r0 := (γ / ξ + min rb (2 * (γ / ξ))) / 2 with hr0def
  have hr0 : γ / ξ < r0 := by have := lt_min hrb (by linarith : γ / ξ < 2 * (γ / ξ)); linarith
  have hr0b : r0 < rb := by have := min_le_left rb (2 * (γ / ξ)); linarith
  have hr02 : r0 < 2 * (γ / ξ) := by have := min_le_right rb (2 * (γ / ξ)); linarith
  have hr00 : 0 < r0 := by linarith
  obtain ⟨u, hu0, hu1, hsq, hsr, hrr, hχa, hχb, hχc⟩ := exists_params hγd hξ hq hr0 hr02
  have ha_eq : γ / ξ * (1 + 1 * u) = (1 + u) * (γ / ξ) := by ring
  rw [ha_eq] at hχa
  set R := 1 + u with hRdef
  set sS := γ / ξ * (1 + 2 * u) with hsS
  set s0 := γ / ξ * (1 + -1 * u) with hs0
  set a := R * (γ / ξ) with hadef
  have hR1 : 1 < R := by linarith
  have hR0 : 0 < R := by linarith
  have hs00 : 0 < s0 := by rw [hs0]; nlinarith
  have hs0Δ : s0 < γ / ξ := by rw [hs0]; nlinarith
  have ha0 : 0 ≤ a := by positivity
  have haS : a ≤ sS := by rw [hadef, hsS, hRdef]; nlinarith
  have hsS0 : 0 ≤ sS := ha0.trans haS
  have haq : a ≤ q := haS.trans hsq.le
  have hsSr : sS ≤ R * r0 := hsr.le
  refine ⟨R, sS / R, hR1, ?_, ?_, ?_⟩
  · rw [lt_div_iff₀ hR0, hsS, hRdef]; nlinarith
  · rw [mul_div_cancel₀ _ hR0.ne']; exact hsq
  rw [mul_div_cancel₀ _ hR0.ne']
  -- TT-2's moments
  obtain ⟨C0, hC0, hm0⟩ := hmom r0 (s0 / r0) hr0 hr0b (div_pos hs00 hr00)
    ((div_lt_div_iff_of_pos_right hr00).2 hs0Δ)
  obtain ⟨C1, hC1, hm1⟩ := hmom r0 (R / 2) hr0 hr0b (by positivity) (by rw [lt_div_iff₀ hr00]; linarith)
  have hfar : ∀ w' : Fin d → ℝ, (∃ i, ((6 : ℕ) : ℝ) < |w' i|) → ∀ (M : ℝ≥0∞) (ρ : ℝ), 0 < ρ →
      pairF D w' M R ρ ≤ ENNReal.ofReal (C1 ^ 2) * wE a sS ρ := by
    rintro w' ⟨i, hi⟩ M ρ hρ
    have h5 : 5 < |w' i| := by
      have : ((6 : ℕ) : ℝ) = 6 := by norm_num
      linarith
    exact (pairF_far_le hD hξ h5 M hR0 hC1 hm1 hρ).trans (by gcongr; exact wE_anti hρ haS hsSr)
  have hap : ∀ (w' : Fin d → ℝ) (M : ℝ≥0∞), M ≠ ⊤ → ∀ ρ : ℝ, 0 < ρ →
      pairF D w' M R ρ ≤ ENNReal.ofReal (max 1 C0) * M ^ R * ENNReal.ofReal (ρ ^ (-s0)) := by
    intro w' M hM ρ hρ
    have h := pairF_apriori w' M hM hR0 (div_pos hs00 hr00).le hr00.le hm0 hρ
    rwa [div_mul_cancel₀ _ hr00.ne'] at h
  -- the canonical space
  have hW₀ := ConformalDimension.Field.isWhiteNoise_stdWN (d := d)
  have hP₀ := hW₀.isProbabilityMeasure
  -- coarse moments of the near box
  obtain ⟨Ca, hCa, hIa⟩ := exists_lintegral_coarseMult_rpow_le hW₀ (isCompact_boxK ((6 : ℕ) : ℝ))
    (boxK_nonempty (by positivity)) ξ γ a
  obtain ⟨Cb, hCb, hIb⟩ := exists_lintegral_coarseMult_rpow_le hW₀ (isCompact_boxK ((6 : ℕ) : ℝ))
    (boxK_nonempty (by positivity)) ξ γ sS
  obtain ⟨Cc, hCc, hIc⟩ := exists_lintegral_coarseMult_rpow_le hW₀ (isCompact_boxK ((6 : ℕ) : ℝ))
    (boxK_nonempty (by positivity)) ξ γ s0
  -- the contraction: choose `m`
  set e : ℝ := ((d - 1 : ℕ) : ℝ) * R with he
  have hd1 : ((d - 1 : ℕ) : ℝ) = (d : ℝ) - 1 := by rw [Nat.cast_sub (by omega)]; simp
  have hea : e < Coarse.chi ξ γ a := by rw [he, hd1]; linarith
  have heb : e < Coarse.chi ξ γ sS := by rw [he, hd1]; linarith
  have hec : e < Coarse.chi ξ γ s0 := by rw [he, hd1]; linarith
  set A : ℝ := 2 ^ (R - 1) * 2 ^ R * 72 ^ R * 13 ^ e with hA
  obtain ⟨m, hm1, hmK⟩ := exists_m_contract (A := A) (by positivity) hCa hCb hCc
    (by positivity : (0 : ℝ) ≤ 4 ^ a) (by positivity : (0 : ℝ) ≤ 4 ^ sS) (by positivity : (0 : ℝ) ≤ 4 ^ s0)
    hea heb hec
  have hm : 0 < m := hm1
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  have hlog : 0 ≤ Real.log m := Real.log_nonneg (by exact_mod_cast hm1)
  set Ia := Ca * (m : ℝ) ^ (-Coarse.chi ξ γ a) with hIadef
  set Ib := Cb * (m : ℝ) ^ (-Coarse.chi ξ γ sS) with hIbdef
  set Ic := Cc * (m : ℝ) ^ (-Coarse.chi ξ γ s0) with hIcdef
  have hIa' : ∀ z : Rd d, ∫⁻ ω, ENNReal.ofReal (coarseMult ξ γ LQGDimension.ExistAsm.stdP
      (ConformalDimension.Field.stdWN d) (boxK ((6 : ℕ) : ℝ)) (Real.log m) z ω ^ a) ∂LQGDimension.ExistAsm.stdP ≤
      ENNReal.ofReal Ia := fun z => (hIa _ hlog z).trans (by rw [exp_neg_log_mul hmR])
  have hIb' : ∀ z : Rd d, ∫⁻ ω, ENNReal.ofReal (coarseMult ξ γ LQGDimension.ExistAsm.stdP
      (ConformalDimension.Field.stdWN d) (boxK ((6 : ℕ) : ℝ)) (Real.log m) z ω ^ sS) ∂LQGDimension.ExistAsm.stdP ≤
      ENNReal.ofReal Ib := fun z => (hIb _ hlog z).trans (by rw [exp_neg_log_mul hmR])
  have hIc' : ∀ z : Rd d, ∫⁻ ω, ENNReal.ofReal (coarseMult ξ γ LQGDimension.ExistAsm.stdP
      (ConformalDimension.Field.stdWN d) (boxK ((6 : ℕ) : ℝ)) (Real.log m) z ω ^ s0) ∂LQGDimension.ExistAsm.stdP ≤
      ENNReal.ofReal Ic := fun z => (hIc _ hlog z).trans (by rw [exp_neg_log_mul hmR])
  -- coarse moments of the far box
  obtain ⟨Ja, hJa0, hJa⟩ := exists_lintegral_coarseMult_rpow_le hW₀
    (isCompact_boxK ((m : ℝ) * (((6 : ℕ) : ℝ) + 1))) (boxK_nonempty (by positivity)) ξ γ a
  obtain ⟨Jb, hJb0, hJb⟩ := exists_lintegral_coarseMult_rpow_le hW₀
    (isCompact_boxK ((m : ℝ) * (((6 : ℕ) : ℝ) + 1))) (boxK_nonempty (by positivity)) ξ γ sS
  -- the skeleton
  obtain ⟨Csk, hCsk, hsk⟩ := Boundary.exists_lintegral_diamIn_skeleton_le hd hξ hD hW₀ hq0 hq2 hqχ hm1
  have hS : ∀ (a' : Fin d → ℝ) (ε : ℝ), 0 < ε →
      ∫⁻ ω, skelInd (D (Field.fieldX LQGDimension.ExistAsm.stdP (ConformalDimension.Field.stdWN d) ω)) a' m ε
        ∂LQGDimension.ExistAsm.stdP ≤ max 1 (ENNReal.ofReal (2 ^ q) * ENNReal.ofReal Csk) * wE a sS ε := by
    intro a' ε hε
    refine lintegral_skelInd_le hW₀ a' m hq0 ?_ hε ha0 hsS0 haq hsq.le
    refine le_trans (lintegral_mono fun ω => ?_) ((hsk a' 1 one_pos le_rfl).trans (by rw [Real.one_rpow, mul_one]))
    exact ENNReal.rpow_le_rpow (Scale.diamIn_mono_set _ _
      (Boundary.iUnion_frontier_children_subset_skeleton a' zero_le_one hm1)) hq0.le
  have hS0 : max 1 (ENNReal.ofReal (2 ^ q) * ENNReal.ofReal Csk) ≠ ⊤ :=
    (max_lt ENNReal.one_lt_top (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top)).ne
  -- the contraction constant
  have hK1 : (2 : ℝ≥0∞) ^ (R - 1) * (2 ^ R * (((2 * 6 ^ 2 * (m * (2 * 6 + 1)) ^ (d - 1) : ℕ) : ℝ≥0∞)) ^ R *
      ENNReal.ofReal ((Ia + Ib) * (4 ^ a + 4 ^ sS) + Ic * 4 ^ s0)) ≤ 1 / 2 := by
    set N0 : ℕ := 2 * 6 ^ 2 * (m * (2 * 6 + 1)) ^ (d - 1) with hN0
    set κr := (Ia + Ib) * (4 ^ a + 4 ^ sS) + Ic * 4 ^ s0 with hκr
    have hκr0 : 0 ≤ κr := by positivity
    have e1 : (2 : ℝ≥0∞) ^ (R - 1) = ENNReal.ofReal (2 ^ (R - 1)) := by
      rw [← ENNReal.ofReal_rpow_of_pos two_pos]; simp
    have e2 : (2 : ℝ≥0∞) ^ R = ENNReal.ofReal (2 ^ R) := by
      rw [← ENNReal.ofReal_rpow_of_pos two_pos]; simp
    have e3 : ((N0 : ℕ) : ℝ≥0∞) ^ R = ENNReal.ofReal (((N0 : ℕ) : ℝ) ^ R) := by
      rw [← ENNReal.ofReal_rpow_of_nonneg (Nat.cast_nonneg _) hR0.le, ENNReal.ofReal_natCast]
    have hN0R : ((N0 : ℕ) : ℝ) ^ R = 72 ^ R * (13 ^ e * (m : ℝ) ^ e) := by
      have h1 : ((N0 : ℕ) : ℝ) = 72 * (13 * (m : ℝ)) ^ (d - 1) := by rw [hN0]; push_cast; ring
      rw [h1, Real.mul_rpow (by norm_num) (by positivity), ← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
        Real.mul_rpow (by norm_num) (by positivity)]
    have hreal : 2 ^ (R - 1) * (2 ^ R * ((N0 : ℕ) : ℝ) ^ R * κr) ≤ 1 / 2 := by
      rw [hN0R]
      calc 2 ^ (R - 1) * (2 ^ R * (72 ^ R * (13 ^ e * (m : ℝ) ^ e)) * κr)
          = A * ((m : ℝ) ^ e * ((Ca * (m : ℝ) ^ (-Coarse.chi ξ γ a) + Cb * (m : ℝ) ^ (-Coarse.chi ξ γ sS)) *
            (4 ^ a + 4 ^ sS) + Cc * (m : ℝ) ^ (-Coarse.chi ξ γ s0) * 4 ^ s0)) := by
            rw [hA, hκr, hIadef, hIbdef, hIcdef]; ring
        _ ≤ 1 / 2 := hmK
    calc (2 : ℝ≥0∞) ^ (R - 1) * (2 ^ R * ((N0 : ℕ) : ℝ≥0∞) ^ R * ENNReal.ofReal κr)
        = ENNReal.ofReal (2 ^ (R - 1) * (2 ^ R * ((N0 : ℕ) : ℝ) ^ R * κr)) := by
          rw [ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ 2 ^ (R - 1)),
            ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ 2 ^ R * ((N0 : ℕ) : ℝ) ^ R),
            ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ 2 ^ R), e1, e2, e3]
      _ ≤ ENNReal.ofReal (1 / 2) := ENNReal.ofReal_le_ofReal hreal
      _ = 1 / 2 := by rw [ENNReal.ofReal_div_of_pos two_pos, ENNReal.ofReal_one, ENNReal.ofReal_ofNat]
  obtain ⟨C₂, hC₂, hnear⟩ := near_core hD hξ hW₀ hR1.le hm (by positivity) (by positivity) (by positivity)
    (by positivity) (by positivity) (by positivity) hS0 hfar hap hIa' hIb' hIc'
    (fun z => (hJa _ hlog z).trans (le_of_eq rfl)) (fun z => (hJb _ hlog z).trans (le_of_eq rfl)) hS hK1
  refine ⟨max (C1 ^ 2) (2 * C₂).toReal, le_max_of_le_left (by positivity), fun w hsep ρ hρ => ?_⟩
  by_cases hb : ∀ i, |w i| ≤ ((6 : ℕ) : ℝ)
  · refine (hnear w hsep hb ρ hρ).trans ?_
    calc 2 * C₂ * wE a sS ρ = ENNReal.ofReal (2 * C₂).toReal * wE a sS ρ := by
          rw [ENNReal.ofReal_toReal (ENNReal.mul_ne_top (by norm_num) hC₂)]
      _ ≤ _ := mul_le_mul' (ENNReal.ofReal_le_ofReal (le_max_right _ _)) le_rfl
  · push Not at hb
    refine (hfar w hb ⊤ ρ hρ).trans ?_
    exact mul_le_mul' (ENNReal.ofReal_le_ofReal (le_max_left _ _)) le_rfl

end CriticalCase.MK.Crit.L81
