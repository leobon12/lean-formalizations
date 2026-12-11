import MinkowskiContent.Endgame.Defs

/-!
# Deterministic endgame (packet MA-5): dyadic cubes, cores, and dyadic neighbourhoods

Combinatorics and measure facts for the dyadic sets of `Defs.lean`:

* every dyadic box with `l < u` is the union of the dyadic cubes it contains (`dyBox_eq_biUnion`); a dyadic cube is the
  union of its descendants (`dyCube_eq_biUnion_children`), so dyadic unions can be refined to any finer mesh
  (`exists_refine`); dyadic cubes and their cores (depth `p ≥ 2`) are dyadic unions;
* compactness, measurability, the diameter bound `|x - y| ≤ √d 2^{-j}` in a dyadic cube, the floor index;
* distinct cubes of a mesh meet only in dyadic hyperplanes (`dyCube_inter_subset`), so for a measure with null
  dyadic hyperplanes the measure of a dyadic union is the sum over its cubes (`measure_biUnion_dyCube`), and the
  cores exhaust the cube in measure (`tendsto_measure_dyCore`); distinct cores of a mesh are disjoint;
* **dyadic neighbourhoods**: between a compact set and an open neighbourhood of it there is always a dyadic union
  (`exists_isDyadicUnion_between`);
* the cubes and cores are rational cubes (`dyCube_eq_cube`, `dyCore_eq_cube`).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

namespace MinkowskiContent.Endgame

open HigherDimLFPP (Rd)

variable {d : ℕ}

theorem mem_dyBox {j : ℕ} {l u : Fin d → ℤ} {x : Rd d} :
    x ∈ dyBox j l u ↔ ∀ i, (l i : ℝ) / 2 ^ j ≤ x i ∧ x i ≤ (u i : ℝ) / 2 ^ j := Iff.rfl

theorem mem_dyCube {j : ℕ} {k : Fin d → ℤ} {x : Rd d} :
    x ∈ dyCube j k ↔ ∀ i, (k i : ℝ) / 2 ^ j ≤ x i ∧ x i ≤ ((k i : ℝ) + 1) / 2 ^ j := Iff.rfl

/-- The core of a dyadic cube, explicitly: `k 2^{-j} + 2^{-(j+p)} ≤ x_i ≤ (k + 1) 2^{-j} - 2^{-(j+p)}`. -/
theorem mem_dyCore {j : ℕ} {k : Fin d → ℤ} {p : ℕ} {x : Rd d} :
    x ∈ dyCore j k p ↔ ∀ i, (k i : ℝ) / 2 ^ j + 1 / 2 ^ (j + p) ≤ x i ∧
      x i ≤ ((k i : ℝ) + 1) / 2 ^ j - 1 / 2 ^ (j + p) := by
  have e1 : ∀ t : ℝ, (t * 2 ^ p + 1) / 2 ^ (j + p) = t / 2 ^ j + 1 / 2 ^ (j + p) := fun t => by
    rw [pow_add]; field_simp
  have e2 : ∀ t : ℝ, ((t + 1) * 2 ^ p - 1) / 2 ^ (j + p) = (t + 1) / 2 ^ j - 1 / 2 ^ (j + p) :=
    fun t => by rw [pow_add]; field_simp
  simp only [dyCore, mem_dyBox]
  push_cast
  simp only [e1, e2]

theorem dyCube_eq_dyBox (j : ℕ) (k : Fin d → ℤ) : dyCube j k = dyBox j k (fun i => k i + 1) := by
  ext x
  simp [dyCube, dyBox]

/-- `x` lies in the dyadic cube of its floor index. -/
theorem mem_dyCube_floor (j : ℕ) (x : Rd d) : x ∈ dyCube j (fun i => ⌊x i * 2 ^ j⌋) := by
  intro i
  have h2 : (0 : ℝ) < 2 ^ j := by positivity
  constructor
  · rw [div_le_iff₀ h2]
    exact Int.floor_le _
  · rw [le_div_iff₀ h2]
    exact (Int.lt_floor_add_one _).le

/-- A dyadic box with `l < u` is the union of the dyadic cubes it contains. -/
theorem dyBox_eq_biUnion {j : ℕ} {l u : Fin d → ℤ} (hlu : ∀ i, l i < u i) :
    dyBox j l u = ⋃ k ∈ Fintype.piFinset (fun i => Finset.Ico (l i) (u i)), dyCube j k := by
  have h2 : (0 : ℝ) < 2 ^ j := by positivity
  ext x
  simp only [Set.mem_iUnion, Fintype.mem_piFinset, Finset.mem_Ico, exists_prop]
  constructor
  · intro hx
    refine ⟨fun i => min ⌊x i * 2 ^ j⌋ (u i - 1), fun i => ⟨?_, ?_⟩, fun i => ⟨?_, ?_⟩⟩
    · refine le_min ?_ (by linarith [hlu i])
      rw [Int.le_floor]
      have := (hx i).1
      rw [div_le_iff₀ h2] at this
      exact this
    · exact lt_of_le_of_lt (min_le_right _ _) (by linarith)
    · show (((min ⌊x i * 2 ^ j⌋ (u i - 1) : ℤ) : ℝ)) / 2 ^ j ≤ x i
      rw [div_le_iff₀ h2]
      calc (((min ⌊x i * 2 ^ j⌋ (u i - 1) : ℤ) : ℝ)) ≤ (⌊x i * 2 ^ j⌋ : ℝ) := by
            exact_mod_cast min_le_left _ _
        _ ≤ x i * 2 ^ j := Int.floor_le _
    · show x i ≤ ((((min ⌊x i * 2 ^ j⌋ (u i - 1) : ℤ) : ℝ)) + 1) / 2 ^ j
      rw [le_div_iff₀ h2]
      rcases le_total ⌊x i * 2 ^ j⌋ (u i - 1) with h | h
      · rw [min_eq_left h]
        exact (Int.lt_floor_add_one _).le
      · rw [min_eq_right h]
        push_cast
        have := (hx i).2
        rw [le_div_iff₀ h2] at this
        linarith
  · rintro ⟨k, hk, hxk⟩ i
    have h1 : (l i : ℝ) ≤ k i := by exact_mod_cast (hk i).1
    have h3 : (k i : ℝ) + 1 ≤ u i := by exact_mod_cast Int.add_one_le_iff.2 (hk i).2
    exact ⟨(div_le_div_of_nonneg_right h1 h2.le).trans (hxk i).1,
      (hxk i).2.trans (div_le_div_of_nonneg_right h3 h2.le)⟩

/-- A dyadic cube as a box of a finer mesh. -/
theorem dyCube_eq_dyBox_pow (j n : ℕ) (k : Fin d → ℤ) :
    dyCube j k = dyBox (j + n) (fun i => k i * 2 ^ n) (fun i => (k i + 1) * 2 ^ n) := by
  have key : ∀ t : ℝ, t / 2 ^ j = t * 2 ^ n / 2 ^ (j + n) := fun t => by
    rw [pow_add, mul_div_mul_right _ _ (by positivity : (2 : ℝ) ^ n ≠ 0)]
  ext x
  simp only [dyCube, dyBox, Set.mem_ofPred_eq]
  push_cast
  refine forall_congr' fun i => ?_
  rw [key (k i : ℝ), key ((k i : ℝ) + 1)]

/-- A dyadic cube is the union of its descendants `n` levels down. -/
theorem dyCube_eq_biUnion_children (j n : ℕ) (k : Fin d → ℤ) :
    dyCube j k = ⋃ k' ∈ Fintype.piFinset (fun i => Finset.Ico (k i * 2 ^ n) ((k i + 1) * 2 ^ n)),
      dyCube (j + n) k' := by
  rw [dyCube_eq_dyBox_pow j n k, dyBox_eq_biUnion]
  intro i
  have h : (0 : ℤ) < 2 ^ n := by positivity
  have e : (k i + 1) * 2 ^ n = k i * 2 ^ n + 2 ^ n := by ring
  linarith

/-- A finite union of dyadic cubes of mesh `j` is a finite union of dyadic cubes of any finer mesh `m ≥ j`. -/
theorem exists_refine {j m : ℕ} (hjm : j ≤ m) (S : Finset (Fin d → ℤ)) :
    ∃ S' : Finset (Fin d → ℤ), ⋃ k ∈ S, dyCube j k = ⋃ k ∈ S', dyCube m k := by
  classical
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hjm
  refine ⟨S.biUnion fun k => Fintype.piFinset (fun i => Finset.Ico (k i * 2 ^ n) ((k i + 1) * 2 ^ n)),
    ?_⟩
  rw [Finset.set_biUnion_biUnion]
  exact Set.iUnion₂_congr fun k _ => dyCube_eq_biUnion_children j n k

theorem isDyadicUnion_dyCube (j : ℕ) (k : Fin d → ℤ) : IsDyadicUnion (dyCube j k) :=
  ⟨j, {k}, by simp⟩

theorem isDyadicUnion_dyBox (j : ℕ) {l u : Fin d → ℤ} (hlu : ∀ i, l i < u i) :
    IsDyadicUnion (dyBox j l u) :=
  ⟨j, _, dyBox_eq_biUnion hlu⟩

/-- Cores of depth `p ≥ 2` are dyadic unions. -/
theorem isDyadicUnion_dyCore (j : ℕ) (k : Fin d → ℤ) {p : ℕ} (hp : 2 ≤ p) :
    IsDyadicUnion (dyCore j k p) := by
  refine isDyadicUnion_dyBox (j + p) fun i => ?_
  have h4 : (4 : ℤ) ≤ 2 ^ p :=
    calc (4 : ℤ) = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ p := pow_le_pow_right₀ (by norm_num) hp
  have e : (k i + 1) * 2 ^ p = k i * 2 ^ p + 2 ^ p := by ring
  show k i * 2 ^ p + 1 < (k i + 1) * 2 ^ p - 1
  linarith

theorem dyCore_subset_dyCube (j : ℕ) (k : Fin d → ℤ) (p : ℕ) : dyCore j k p ⊆ dyCube j k := by
  intro x hx i
  obtain ⟨h1, h2⟩ := mem_dyCore.1 hx i
  have h3 : (0 : ℝ) ≤ 1 / 2 ^ (j + p) := by positivity
  exact ⟨by linarith, by linarith⟩

/-- The cores increase with the depth. -/
theorem dyCore_mono (j : ℕ) (k : Fin d → ℤ) : Monotone (dyCore j k) := by
  refine monotone_nat_of_le_succ fun p x hx => mem_dyCore.2 fun i => ?_
  obtain ⟨h1, h2⟩ := mem_dyCore.1 hx i
  have h3 : (1 : ℝ) / 2 ^ (j + (p + 1)) ≤ 1 / 2 ^ (j + p) :=
    one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by omega))
  exact ⟨by linarith, by linarith⟩

/-- Cores of distinct cubes of the same mesh are disjoint. -/
theorem disjoint_dyCore {j : ℕ} {k k' : Fin d → ℤ} (h : k ≠ k') (p : ℕ) :
    Disjoint (dyCore j k p) (dyCore j k' p) := by
  rw [Set.disjoint_left]
  intro x hx hx'
  obtain ⟨i, hi⟩ := Function.ne_iff.1 h
  have hpos : (0 : ℝ) < 1 / 2 ^ (j + p) := by positivity
  have h2 : (0 : ℝ) < 2 ^ j := by positivity
  rcases lt_or_gt_of_ne hi with hlt | hlt
  · have h' : (k i : ℝ) + 1 ≤ k' i := by exact_mod_cast Int.add_one_le_iff.2 hlt
    have h'' : ((k i : ℝ) + 1) / 2 ^ j ≤ k' i / 2 ^ j := div_le_div_of_nonneg_right h' h2.le
    have := (mem_dyCore.1 hx i).2
    have := (mem_dyCore.1 hx' i).1
    linarith
  · have h' : (k' i : ℝ) + 1 ≤ k i := by exact_mod_cast Int.add_one_le_iff.2 hlt
    have h'' : ((k' i : ℝ) + 1) / 2 ^ j ≤ k i / 2 ^ j := div_le_div_of_nonneg_right h' h2.le
    have := (mem_dyCore.1 hx' i).2
    have := (mem_dyCore.1 hx i).1
    linarith

/-- Distinct cubes of the same mesh meet only in dyadic hyperplanes. -/
theorem dyCube_inter_subset {j : ℕ} {k k' : Fin d → ℤ} (h : k ≠ k') :
    dyCube j k ∩ dyCube j k' ⊆ ⋃ i, (dyPlane i j (k i) ∪ dyPlane i j (k' i)) := by
  rintro x ⟨hx, hx'⟩
  obtain ⟨i, hi⟩ := Function.ne_iff.1 h
  have h2 : (0 : ℝ) < 2 ^ j := by positivity
  refine Set.mem_iUnion.2 ⟨i, ?_⟩
  rcases lt_or_gt_of_ne hi with hlt | hlt
  · right
    have h' : (k i : ℝ) + 1 ≤ k' i := by exact_mod_cast Int.add_one_le_iff.2 hlt
    have h'' : ((k i : ℝ) + 1) / 2 ^ j ≤ k' i / 2 ^ j := div_le_div_of_nonneg_right h' h2.le
    have := (hx i).2
    have := (hx' i).1
    show x i = (k' i : ℝ) / 2 ^ j
    linarith
  · left
    have h' : (k' i : ℝ) + 1 ≤ k i := by exact_mod_cast Int.add_one_le_iff.2 hlt
    have h'' : ((k' i : ℝ) + 1) / 2 ^ j ≤ k i / 2 ^ j := div_le_div_of_nonneg_right h' h2.le
    have := (hx' i).2
    have := (hx i).1
    show x i = (k i : ℝ) / 2 ^ j
    linarith

/-! ### Topology -/

theorem dyBox_eq_preimage (j : ℕ) (l u : Fin d → ℤ) :
    dyBox j l u = (EuclideanSpace.equiv (Fin d) ℝ) ⁻¹'
      Set.univ.pi fun i => Set.Icc ((l i : ℝ) / 2 ^ j) ((u i : ℝ) / 2 ^ j) := by
  ext x
  simp only [dyBox, Set.mem_preimage, Set.mem_univ_pi, Set.mem_Icc, Set.mem_ofPred_eq]
  rfl

theorem isCompact_dyBox (j : ℕ) (l u : Fin d → ℤ) : IsCompact (dyBox j l u) := by
  rw [dyBox_eq_preimage, ← ContinuousLinearEquiv.image_symm_eq_preimage]
  exact (isCompact_univ_pi fun i => isCompact_Icc).image
    (EuclideanSpace.equiv (Fin d) ℝ).symm.continuous

theorem isCompact_dyCube (j : ℕ) (k : Fin d → ℤ) : IsCompact (dyCube j k) := by
  rw [dyCube_eq_dyBox]
  exact isCompact_dyBox _ _ _

theorem isCompact_dyCore (j : ℕ) (k : Fin d → ℤ) (p : ℕ) : IsCompact (dyCore j k p) :=
  isCompact_dyBox _ _ _

theorem measurableSet_dyCube (j : ℕ) (k : Fin d → ℤ) : MeasurableSet (dyCube j k) :=
  (isCompact_dyCube j k).isClosed.measurableSet

/-- Finite unions of dyadic cubes are compact. -/
theorem IsDyadicUnion.isCompact {A : Set (Rd d)} (hA : IsDyadicUnion A) : IsCompact A := by
  obtain ⟨j, S, rfl⟩ := hA
  exact S.isCompact_biUnion fun k _ => isCompact_dyCube j k

/-- The corner `k 2^{-j}` of a dyadic cube. -/
def dyCorner (j : ℕ) (k : Fin d → ℤ) : Rd d := WithLp.toLp 2 fun i => (k i : ℝ) / 2 ^ j

theorem dyCorner_mem (j : ℕ) (k : Fin d → ℤ) : dyCorner j k ∈ dyCube j k := by
  intro i
  have h2 : (0 : ℝ) < 2 ^ j := by positivity
  show (k i : ℝ) / 2 ^ j ≤ (k i : ℝ) / 2 ^ j ∧ (k i : ℝ) / 2 ^ j ≤ ((k i : ℝ) + 1) / 2 ^ j
  exact ⟨le_rfl, div_le_div_of_nonneg_right (by linarith) h2.le⟩

/-- Diameter bound: two points of a dyadic cube of mesh `j` are at distance `≤ √d 2^{-j}`. -/
theorem dist_le_of_mem_dyCube {j : ℕ} {k : Fin d → ℤ} {x y : Rd d} (hx : x ∈ dyCube j k)
    (hy : y ∈ dyCube j k) : dist x y ≤ Real.sqrt d / 2 ^ j := by
  rw [EuclideanSpace.dist_eq]
  have h2 : (0 : ℝ) < 2 ^ j := by positivity
  have h : ∀ i, dist (x i) (y i) ^ 2 ≤ (1 / 2 ^ j) ^ 2 := fun i => by
    obtain ⟨hx1, hx2⟩ := hx i
    obtain ⟨hy1, hy2⟩ := hy i
    have e : ((k i : ℝ) + 1) / 2 ^ j = (k i : ℝ) / 2 ^ j + 1 / 2 ^ j := by rw [add_div]
    rw [Real.dist_eq, sq_abs]
    apply sq_le_sq' <;> linarith
  calc √(∑ i, dist (x i) (y i) ^ 2) ≤ √(∑ _i : Fin d, (1 / 2 ^ j) ^ 2) :=
        Real.sqrt_le_sqrt (Finset.sum_le_sum fun i _ => h i)
    _ = Real.sqrt d / 2 ^ j := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          Real.sqrt_mul (Nat.cast_nonneg _), Real.sqrt_sq (by positivity)]
        ring

theorem tendsto_div_two_pow (a : ℝ) : Tendsto (fun j : ℕ => a / 2 ^ j) atTop (𝓝 0) := by
  have h := (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num)).const_mul a
  rw [mul_zero] at h
  refine h.congr fun j => ?_
  rw [one_div_pow, mul_one_div]

/-! ### Measures with null dyadic hyperplanes -/

theorem measure_dyCube_inter_eq_zero {μ : Measure (Rd d)} (hplane : ∀ i j m, μ (dyPlane i j m) = 0)
    {j : ℕ} {k k' : Fin d → ℤ} (h : k ≠ k') : μ (dyCube j k ∩ dyCube j k') = 0 :=
  measure_mono_null (dyCube_inter_subset h)
    (measure_iUnion_null fun _ => measure_union_null (hplane _ _ _) (hplane _ _ _))

/-- For a measure with null dyadic hyperplanes, the measure of a dyadic union is the sum over its cubes. -/
theorem measure_biUnion_dyCube {μ : Measure (Rd d)} (hplane : ∀ i j m, μ (dyPlane i j m) = 0)
    (j : ℕ) (S : Finset (Fin d → ℤ)) : μ (⋃ k ∈ S, dyCube j k) = ∑ k ∈ S, μ (dyCube j k) :=
  measure_biUnion_finset₀ (fun _ _ _ _ hkk' => measure_dyCube_inter_eq_zero hplane hkk')
    (fun k _ => (measurableSet_dyCube j k).nullMeasurableSet)

/-- For a measure with null dyadic hyperplanes, the cores exhaust the cube in measure. -/
theorem tendsto_measure_dyCore {μ : Measure (Rd d)} (hplane : ∀ i j m, μ (dyPlane i j m) = 0)
    (j : ℕ) (k : Fin d → ℤ) :
    Tendsto (fun p => μ (dyCore j k p)) atTop (𝓝 (μ (dyCube j k))) := by
  have h := tendsto_measure_iUnion_atTop (μ := μ) (dyCore_mono j k)
  have heq : μ (⋃ p, dyCore j k p) = μ (dyCube j k) := by
    apply le_antisymm (measure_mono (Set.iUnion_subset fun p => dyCore_subset_dyCube j k p))
    have hsub : dyCube j k ⊆ (⋃ p, dyCore j k p) ∪
        ⋃ i, (dyPlane i j (k i) ∪ dyPlane i j (k i + 1)) := by
      intro x hx
      by_cases hface : ∃ i, x i = (k i : ℝ) / 2 ^ j ∨ x i = ((k i : ℝ) + 1) / 2 ^ j
      · obtain ⟨i, hi⟩ := hface
        refine Or.inr (Set.mem_iUnion.2 ⟨i, ?_⟩)
        rcases hi with hi | hi
        · exact Or.inl hi
        · right
          show x i = (((k i + 1 : ℤ)) : ℝ) / 2 ^ j
          push_cast
          exact hi
      · push Not at hface
        left
        have hev : ∀ i, ∀ᶠ p in atTop, x ∈ {y : Rd d | (k i : ℝ) / 2 ^ j + 1 / 2 ^ (j + p) ≤ y i ∧
            y i ≤ ((k i : ℝ) + 1) / 2 ^ j - 1 / 2 ^ (j + p)} := by
          intro i
          have hlo : (k i : ℝ) / 2 ^ j < x i := lt_of_le_of_ne (hx i).1 (fun h => (hface i).1 h.symm)
          have hhi : x i < ((k i : ℝ) + 1) / 2 ^ j := lt_of_le_of_ne (hx i).2 (hface i).2
          have ht := tendsto_div_two_pow (1 : ℝ)
          filter_upwards [ht.eventually (gt_mem_nhds (sub_pos.2 hlo)),
            ht.eventually (gt_mem_nhds (sub_pos.2 hhi))] with p hp1 hp2
          have hle : (1 : ℝ) / 2 ^ (j + p) ≤ 1 / 2 ^ p :=
            one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by omega))
          exact ⟨by linarith, by linarith⟩
        obtain ⟨p, hp⟩ := (Filter.eventually_all.2 hev).exists
        exact Set.mem_iUnion.2 ⟨p, mem_dyCore.2 hp⟩
    calc μ (dyCube j k) ≤ μ ((⋃ p, dyCore j k p) ∪
          ⋃ i, (dyPlane i j (k i) ∪ dyPlane i j (k i + 1))) := measure_mono hsub
      _ ≤ μ (⋃ p, dyCore j k p) + μ (⋃ i, (dyPlane i j (k i) ∪ dyPlane i j (k i + 1))) :=
          measure_union_le _ _
      _ = μ (⋃ p, dyCore j k p) := by
          rw [measure_iUnion_null fun _ => measure_union_null (hplane _ _ _) (hplane _ _ _), add_zero]
  rw [heq] at h
  exact h

/-! ### Dyadic neighbourhoods -/

/-- **Dyadic neighbourhoods.** Between a compact set and an open neighbourhood of it there is a dyadic union. -/
theorem exists_isDyadicUnion_between {K U : Set (Rd d)} (hK : IsCompact K) (hU : IsOpen U)
    (hKU : K ⊆ U) : ∃ A, IsDyadicUnion A ∧ K ⊆ A ∧ A ⊆ U := by
  classical
  obtain ⟨δ, hδ, hδU⟩ := hK.exists_thickening_subset_open hU hKU
  obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall 0
  obtain ⟨j, hj⟩ := ((tendsto_div_two_pow (Real.sqrt d)).eventually (gt_mem_nhds hδ)).exists
  set M : ℤ := ⌈R * 2 ^ j⌉ + 1
  let S : Finset (Fin d → ℤ) := (Fintype.piFinset fun _ => Finset.Icc (-M) M).filter
    fun k => (dyCube j k ∩ K).Nonempty
  refine ⟨⋃ k ∈ S, dyCube j k, ⟨j, S, rfl⟩, ?_, ?_⟩
  · intro x hx
    refine Set.mem_iUnion₂.2 ⟨fun i => ⌊x i * 2 ^ j⌋, ?_, mem_dyCube_floor j x⟩
    rw [Finset.mem_filter, Fintype.mem_piFinset]
    refine ⟨fun i => ?_, ⟨x, mem_dyCube_floor j x, hx⟩⟩
    have h2 : (0 : ℝ) < 2 ^ j := by positivity
    have hxi : |x i| ≤ R := by
      have h1 : ‖x.ofLp i‖ ≤ ‖x‖ := PiLp.norm_apply_le x i
      have h3 : ‖x‖ ≤ R := by simpa using hR hx
      rw [Real.norm_eq_abs] at h1
      exact h1.trans h3
    rw [abs_le] at hxi
    have hc := Int.le_ceil (R * 2 ^ j)
    have hf1 := Int.floor_le (x i * 2 ^ j)
    have hf2 := Int.lt_floor_add_one (x i * 2 ^ j)
    have hm1 : x i * 2 ^ j ≤ R * 2 ^ j := mul_le_mul_of_nonneg_right hxi.2 h2.le
    have hm2 : -R * 2 ^ j ≤ x i * 2 ^ j := mul_le_mul_of_nonneg_right hxi.1 h2.le
    rw [Finset.mem_Icc]
    constructor
    · have : ((-M : ℤ) : ℝ) < (⌊x i * 2 ^ j⌋ : ℝ) + 1 := by
        push_cast [M]
        linarith
      have : -M < ⌊x i * 2 ^ j⌋ + 1 := by exact_mod_cast this
      omega
    · have : (⌊x i * 2 ^ j⌋ : ℝ) ≤ (M : ℝ) := by
        push_cast [M]
        linarith
      exact_mod_cast this
  · intro y hy
    obtain ⟨k, hk, hyk⟩ := Set.mem_iUnion₂.1 hy
    obtain ⟨-, z, hzk, hzK⟩ := Finset.mem_filter.1 hk
    exact hδU (Metric.mem_thickening_iff.2 ⟨z, hzK, (dist_le_of_mem_dyCube hyk hzk).trans_lt hj⟩)

/-! ### Cubes and cores as rational cubes -/

theorem dyCube_eq_cube (j : ℕ) (k : Fin d → ℤ) :
    dyCube j k = cube (fun i => (((k i : ℚ) / 2 ^ j : ℚ) : ℝ)) (((1 : ℚ) / 2 ^ j : ℚ) : ℝ) := by
  ext x
  simp only [dyCube, cube, Set.mem_ofPred_eq]
  push_cast
  refine forall_congr' fun i => ?_
  rw [← add_div]

theorem dyCore_eq_cube (j : ℕ) (k : Fin d → ℤ) (p : ℕ) :
    dyCore j k p = cube (fun i => ((((k i * 2 ^ p + 1 : ℤ) : ℚ) / 2 ^ (j + p) : ℚ) : ℝ))
      ((((2 : ℚ) ^ p - 2) / 2 ^ (j + p) : ℚ) : ℝ) := by
  ext x
  simp only [dyCore, dyBox, cube, Set.mem_ofPred_eq]
  push_cast
  refine forall_congr' fun i => ?_
  rw [← add_div]
  ring_nf

end MinkowskiContent.Endgame
