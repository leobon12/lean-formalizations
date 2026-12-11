import LBMHigherDim.GMC.Moments.LogCorr

/-!
# Dyadic cubes: change of variables, self-similarity, checkerboard separation (blueprint L1, proof of Thm L1.17)

In `ℝ^d = EuclideanSpace ℝ (Fin d)`:
* `lintegral_comp_affMap`: `∫ f = r^d ∫ f(z + r u) du` (`r > 0`);
* `unitCube d = [0,1)^d`, `closedCube d = [0,1]^d`, the pieces `cubePiece N k = N⁻¹(k + [0,1)^d)`, `k ∈ {0,…,N−1}^d`;
* `setLIntegral_unitCube_eq_sum`: `∫_{[0,1)^d} g = Σ_k N^{−d} ∫_{[0,1)^d} g(N⁻¹(k + u)) du` (self-similarity);
* `inv_le_norm_cubeMap_sub`: two pieces of the same parity class (`k ≡ k' mod 2`, `k ≠ k'`) are at distance `≥ 1/N`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory Set Filter Topology Metric Module
open scoped ENNReal NNReal

namespace LBMHigherDim

variable {d : ℕ}

/-- Change of variables for `φ_{z,r}`: `map φ_{z,r} vol = r^{−d} vol`. -/
theorem map_affMap_volume (z : EuclideanSpace ℝ (Fin d)) {r : ℝ} (hr : 0 < r) :
    Measure.map (affMap z r) volume = ENNReal.ofReal ((r ^ d)⁻¹) • (volume : Measure (EuclideanSpace ℝ (Fin d))) := by
  have h1 : affMap z r = (fun x => z + x) ∘ fun u => r • u := rfl
  rw [h1, ← Measure.map_map (measurable_const_add z) (measurable_const_smul r),
    Measure.map_addHaar_smul _ hr.ne', finrank_euclideanSpace_fin, Measure.map_smul,
    Measure.IsAddLeftInvariant.map_add_left_eq_self, abs_of_pos (by positivity)]
  exact (measurable_const_add z).aemeasurable

/-- `∫ f = r^d ∫ f(z + r u) du`. -/
theorem lintegral_comp_affMap (z : EuclideanSpace ℝ (Fin d)) {r : ℝ} (hr : 0 < r)
    {f : EuclideanSpace ℝ (Fin d) → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ x, f x = ENNReal.ofReal (r ^ d) * ∫⁻ u, f (affMap z r u) := by
  rw [← lintegral_map hf (measurable_affMap z r), map_affMap_volume z hr, lintegral_smul_measure, smul_eq_mul,
    ← mul_assoc, ← ENNReal.ofReal_mul (by positivity), mul_inv_cancel₀ (by positivity), ENNReal.ofReal_one,
    one_mul]

/-- The half-open unit cube `[0,1)^d`. -/
def unitCube (d : ℕ) : Set (EuclideanSpace ℝ (Fin d)) := {u | ∀ i, 0 ≤ u i ∧ u i < 1}

/-- The closed unit cube `[0,1]^d`. -/
def closedCube (d : ℕ) : Set (EuclideanSpace ℝ (Fin d)) := {u | ∀ i, 0 ≤ u i ∧ u i ≤ 1}

theorem continuous_coord (i : Fin d) : Continuous fun u : EuclideanSpace ℝ (Fin d) => u i :=
  (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ).continuous

theorem measurableSet_unitCube (d : ℕ) : MeasurableSet (unitCube d) := by
  have : unitCube d = ⋂ i, ({u : EuclideanSpace ℝ (Fin d) | 0 ≤ u i} ∩ {u | u i < 1}) := by
    ext u; simp [unitCube]
  rw [this]
  exact MeasurableSet.iInter fun i =>
    (measurableSet_le measurable_const (continuous_coord i).measurable).inter
      (measurableSet_lt (continuous_coord i).measurable measurable_const)

theorem unitCube_subset_closedCube (d : ℕ) : unitCube d ⊆ closedCube d := fun u hu i => ⟨(hu i).1, (hu i).2.le⟩

theorem abs_coord_le_norm (u : EuclideanSpace ℝ (Fin d)) (i : Fin d) : |u i| ≤ ‖u‖ := by
  have := PiLp.norm_apply_le u i
  simpa [Real.norm_eq_abs] using this

theorem closedCube_subset_closedBall (d : ℕ) : closedCube d ⊆ closedBall 0 (Real.sqrt d) := by
  intro u hu
  rw [mem_closedBall, dist_zero_right, EuclideanSpace.norm_eq]
  refine Real.sqrt_le_sqrt ?_
  calc ∑ i, ‖u i‖ ^ 2 ≤ ∑ _i : Fin d, (1 : ℝ) := Finset.sum_le_sum fun i _ => by
        rw [Real.norm_eq_abs, sq_abs]; nlinarith [(hu i).1, (hu i).2]
    _ = d := by simp

theorem isCompact_closedCube (d : ℕ) : IsCompact (closedCube d) := by
  refine Metric.isCompact_of_isClosed_isBounded ?_ (isBounded_closedBall.subset (closedCube_subset_closedBall d))
  have : closedCube d = ⋂ i, ({u : EuclideanSpace ℝ (Fin d) | 0 ≤ u i} ∩ {u | u i ≤ 1}) := by
    ext u; simp [closedCube]
  rw [this]
  exact isClosed_iInter fun i => (isClosed_le continuous_const (continuous_coord i)).inter
    (isClosed_le (continuous_coord i) continuous_const)

theorem volume_closedCube_lt_top (d : ℕ) : volume (closedCube d) < ⊤ := (isCompact_closedCube d).measure_lt_top

instance isFiniteMeasure_restrict_unitCube (d : ℕ) :
    IsFiniteMeasure ((volume : Measure (EuclideanSpace ℝ (Fin d))).restrict (unitCube d)) :=
  isFiniteMeasure_restrict.2 (ne_top_of_le_ne_top (volume_closedCube_lt_top d).ne
    (measure_mono (unitCube_subset_closedCube d)))

theorem restrict_unitCube_compl_closedCube (d : ℕ) :
    ((volume : Measure (EuclideanSpace ℝ (Fin d))).restrict (unitCube d)) (closedCube d)ᶜ = 0 := by
  rw [Measure.restrict_apply' (measurableSet_unitCube d), Set.inter_comm, ← Set.diff_eq,
    Set.diff_eq_empty.2 (unitCube_subset_closedCube d), measure_empty]

/-- The corner `N⁻¹ k` of the piece `k`. -/
noncomputable def cubeCorner (N : ℕ) (k : Fin d → Fin N) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 fun i => (N : ℝ)⁻¹ * ((k i : ℕ) : ℝ)

/-- `φ_k(u) = N⁻¹(k + u)`. -/
noncomputable def cubeMap (N : ℕ) (k : Fin d → Fin N) : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) :=
  affMap (cubeCorner N k) (N : ℝ)⁻¹

theorem cubeMap_apply (N : ℕ) (k : Fin d → Fin N) (u : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    cubeMap N k u i = (N : ℝ)⁻¹ * (((k i : ℕ) : ℝ) + u i) := by
  simp [cubeMap, affMap, cubeCorner, mul_add]

/-- The piece `N⁻¹(k + [0,1)^d)`. -/
def cubePiece (N : ℕ) (k : Fin d → Fin N) : Set (EuclideanSpace ℝ (Fin d)) :=
  {x | ∀ i, 0 ≤ N * x i - (k i : ℕ) ∧ N * x i - (k i : ℕ) < 1}

theorem measurableSet_cubePiece (N : ℕ) (k : Fin d → Fin N) : MeasurableSet (cubePiece N k) := by
  have : cubePiece N k = ⋂ i, ({x : EuclideanSpace ℝ (Fin d) | 0 ≤ N * x i - (k i : ℕ)} ∩
      {x | N * x i - (k i : ℕ) < 1}) := by ext x; simp [cubePiece]
  rw [this]
  have hm : ∀ i : Fin d, Measurable fun x : EuclideanSpace ℝ (Fin d) => (N : ℝ) * x i - (k i : ℕ) := fun i =>
    ((continuous_coord i).measurable.const_mul _).sub_const _
  exact MeasurableSet.iInter fun i => (measurableSet_le measurable_const (hm i)).inter
    (measurableSet_lt (hm i) measurable_const)

theorem cubeMap_mem_cubePiece_iff {N : ℕ} (hN : 0 < N) (k : Fin d → Fin N) (u : EuclideanSpace ℝ (Fin d)) :
    cubeMap N k u ∈ cubePiece N k ↔ u ∈ unitCube d := by
  have hN' : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  have : ∀ i, (N : ℝ) * cubeMap N k u i - (k i : ℕ) = u i := fun i => by
    rw [cubeMap_apply]; field_simp; ring
  simp only [cubePiece, unitCube, mem_ofPred_eq, this]

/-- Pieces: every point of `[0,1)^d` lies in exactly one piece, and no other point lies in a piece. -/
theorem unitCube_eq_iUnion_cubePiece {N : ℕ} (hN : 0 < N) :
    unitCube d = ⋃ k : Fin d → Fin N, cubePiece N k := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  ext x
  simp only [unitCube, cubePiece, mem_ofPred_eq, mem_iUnion]
  constructor
  · intro hx
    refine ⟨fun i => ⟨⌊(N : ℝ) * x i⌋₊, ?_⟩, fun i => ?_⟩
    · have : (N : ℝ) * x i < N := by nlinarith [(hx i).2]
      exact_mod_cast (Nat.floor_lt (by nlinarith [(hx i).1])).2 this
    · have h0 : 0 ≤ (N : ℝ) * x i := by nlinarith [(hx i).1]
      simp only
      exact ⟨by linarith [Nat.floor_le h0], by linarith [Nat.lt_floor_add_one ((N : ℝ) * x i)]⟩
  · rintro ⟨k, hk⟩ i
    have hki : ((k i : ℕ) : ℝ) ≤ N - 1 := by
      have := (k i).2; have : (k i : ℕ) + 1 ≤ N := this
      have : ((k i : ℕ) : ℝ) + 1 ≤ N := by exact_mod_cast this
      linarith
    have h1 := (hk i).1
    have h2 := (hk i).2
    have hk0 : (0 : ℝ) ≤ ((k i : ℕ) : ℝ) := Nat.cast_nonneg _
    constructor
    · by_contra h; push Not at h; nlinarith
    · by_contra h; push Not at h; nlinarith

theorem pairwise_disjoint_cubePiece (N : ℕ) :
    Pairwise (Function.onFun Disjoint fun k : Fin d → Fin N => cubePiece N k) := by
  intro k k' hkk'
  rw [Function.onFun, Set.disjoint_left]
  intro x hx hx'
  apply hkk'
  funext i
  have h1 := hx i
  have h2 := hx' i
  have : ((k i : ℕ) : ℝ) = ((k' i : ℕ) : ℝ) := by
    have ha : ((k i : ℕ) : ℝ) - ((k' i : ℕ) : ℝ) < 1 := by linarith [h1.1, h2.2]
    have hb : ((k' i : ℕ) : ℝ) - ((k i : ℕ) : ℝ) < 1 := by linarith [h1.2, h2.1]
    have ha' : ((k i : ℕ) : ℤ) - ((k' i : ℕ) : ℤ) < 1 := by exact_mod_cast ha
    have hb' : ((k' i : ℕ) : ℤ) - ((k i : ℕ) : ℤ) < 1 := by exact_mod_cast hb
    have : ((k i : ℕ) : ℤ) = ((k' i : ℕ) : ℤ) := by omega
    exact_mod_cast this
  exact Fin.ext (by exact_mod_cast this)

/-- **Self-similarity of the unit cube** (blueprint L1, proof of Thm L1.17). -/
theorem setLIntegral_unitCube_eq_sum {N : ℕ} (hN : 0 < N) {g : EuclideanSpace ℝ (Fin d) → ℝ≥0∞}
    (hg : Measurable g) :
    ∫⁻ x in unitCube d, g x = ∑ k : Fin d → Fin N,
      ENNReal.ofReal (((N : ℝ)⁻¹) ^ d) * ∫⁻ u in unitCube d, g (cubeMap N k u) := by
  have hr : (0 : ℝ) < (N : ℝ)⁻¹ := by positivity
  rw [unitCube_eq_iUnion_cubePiece hN, lintegral_iUnion (measurableSet_cubePiece N)
    (pairwise_disjoint_cubePiece N), tsum_fintype, ← unitCube_eq_iUnion_cubePiece hN]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← lintegral_indicator (measurableSet_cubePiece N k),
    lintegral_comp_affMap (cubeCorner N k) hr (hg.indicator (measurableSet_cubePiece N k)),
    ← lintegral_indicator (measurableSet_unitCube d)]
  congr 1
  refine lintegral_congr fun u => ?_
  have := cubeMap_mem_cubePiece_iff hN k u
  simp only [indicator]
  rw [show affMap (cubeCorner N k) (N : ℝ)⁻¹ u = cubeMap N k u from rfl]
  by_cases hu : u ∈ unitCube d
  · rw [if_pos (this.2 hu), if_pos hu]
  · rw [if_neg (mt this.1 hu), if_neg hu]

/-- **Checkerboard separation**: distinct pieces of the same parity class are at distance `≥ 1/N`
on the closed unit cube. -/
theorem inv_le_norm_cubeMap_sub {N : ℕ} (hN : 0 < N) {k k' : Fin d → Fin N} (hkk' : k ≠ k')
    (hpar : ∀ i, (k i : ℕ) % 2 = (k' i : ℕ) % 2) {u u' : EuclideanSpace ℝ (Fin d)} (hu : u ∈ closedCube d)
    (hu' : u' ∈ closedCube d) : (N : ℝ)⁻¹ ≤ ‖cubeMap N k u - cubeMap N k' u'‖ := by
  obtain ⟨i, hi⟩ : ∃ i, k i ≠ k' i := by
    by_contra h; push Not at h; exact hkk' (funext h)
  have hi' : (k i : ℕ) ≠ (k' i : ℕ) := fun h => hi (Fin.ext h)
  have h2 : (2 : ℝ) ≤ |((k i : ℕ) : ℝ) - ((k' i : ℕ) : ℝ)| := by
    have hp := hpar i
    have hor : (k i : ℕ) + 2 ≤ (k' i : ℕ) ∨ (k' i : ℕ) + 2 ≤ (k i : ℕ) := by omega
    rcases hor with h | h
    · have : ((k i : ℕ) : ℝ) + 2 ≤ ((k' i : ℕ) : ℝ) := by exact_mod_cast h
      rw [abs_of_neg (by linarith)]; linarith
    · have : ((k' i : ℕ) : ℝ) + 2 ≤ ((k i : ℕ) : ℝ) := by exact_mod_cast h
      rw [abs_of_pos (by linarith)]; linarith
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  refine le_trans ?_ (abs_coord_le_norm _ i)
  rw [PiLp.sub_apply, cubeMap_apply, cubeMap_apply, ← mul_sub, abs_mul, abs_of_pos (inv_pos.2 hN')]
  refine le_mul_of_one_le_right (inv_pos.2 hN').le ?_
  have hu1 := hu i
  have hu2 := hu' i
  have : |u i - u' i| ≤ 1 := abs_le.2 ⟨by linarith [hu1.1, hu2.2], by linarith [hu1.2, hu2.1]⟩
  have e : (((k i : ℕ) : ℝ) + u i) - (((k' i : ℕ) : ℝ) + u' i) =
      (((k i : ℕ) : ℝ) - ((k' i : ℕ) : ℝ)) + (u i - u' i) := by ring
  rw [e]
  have h4 : |((k i : ℕ) : ℝ) - ((k' i : ℕ) : ℝ)| - |u i - u' i| ≤
      |((k i : ℕ) : ℝ) - ((k' i : ℕ) : ℝ) + (u i - u' i)| := by
    have := abs_sub_abs_le_abs_sub (((k i : ℕ) : ℝ) - ((k' i : ℕ) : ℝ)) (-(u i - u' i))
    rwa [abs_neg, sub_neg_eq_add] at this
  linarith

end LBMHigherDim
