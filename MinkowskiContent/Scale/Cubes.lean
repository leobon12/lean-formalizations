import MinkowskiContent.Endgame.Defs
import MinkowskiContent.Coarse.CoverAPI

/-!
# `m`-adic subcubes (blueprint B §2.1, node B6.def; packet MB-1)

Source: [MC] §6 (the skeleton tree), §7 (covering numbers); blueprint `blueprint/B.md` §0 ("Cubes") and §2.1. The paper's
dyadic times `t_n = n log 2` become `t_n = t₀ + n log m` for a general subdivision factor `m ≥ 1`.

For the closed cube `cube a s = a + [0, s]^d` (packet MA-5, `MinkowskiContent.Endgame.cube`) and its open concentric triple
`tripleCube a s` (`3C`):

* `gen d m n = {0, …, m^n − 1}^d` (indices of the `n`-th generation, `card_gen`: `(m^n)^d` of them);
* `subCorner a s m n k = a + (s/m^n) k`, the lower corner of the subcube of generation `n` and index `k`, of side `s/m^n`;
* `cubeDiam D a s = diam(C; D^{3C})`, `cubeCount D ε a s = N_ε(C; D^{3C})` (closed internal balls, centres in `3C`);
* covering by the subcubes of each generation (`exists_mem_subcube`, `cube_subset_biUnion_subcube`), subcubes and
  their triples inside the cube and its triple (`subcube_subset`, `tripleCube_subcube_subset`), the first-digit
  recursion of corners and of sums over generations (`subCorner_succ`, `sum_gen_succ`);
* topology: `isOpen_tripleCube`, `isCompact_cube`, `cube_subset_tripleCube`, `cube_nonempty`;
* `internalCoverNum_biUnion_le`: finite subadditivity of internal covering numbers (N3 for finite unions);
* skeletons: `skeleton m a s = ⋃_{children} ∂(child)` (blueprint B §0, `S_C`), contained in the cube.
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

/-! ## Generations -/

/-- The indices `{0, …, m^n − 1}^d` of the `n`-th `m`-adic generation. -/
def gen (d m n : ℕ) : Finset (Fin d → ℕ) := Fintype.piFinset fun _ : Fin d => Finset.range (m ^ n)

theorem mem_gen {m n : ℕ} {k : Fin d → ℕ} : k ∈ gen d m n ↔ ∀ i, k i < m ^ n := by
  simp [gen, Fintype.mem_piFinset]

theorem card_gen (d m n : ℕ) : (gen d m n).card = (m ^ n) ^ d := by
  simp [gen, Fintype.card_piFinset, Finset.prod_const]

theorem gen_zero (d m : ℕ) : gen d m 0 = {0} := by
  ext k
  simp only [mem_gen, pow_zero, Nat.lt_one_iff, Finset.mem_singleton]
  exact ⟨fun h => funext h, fun h i => by rw [h]; rfl⟩

/-- Lower corner `a + (s/m^n) k` of the `m`-adic subcube of generation `n` and index `k` of `cube a s`. -/
def subCorner (a : Fin d → ℝ) (s : ℝ) (m n : ℕ) (k : Fin d → ℕ) : Fin d → ℝ :=
  fun i => a i + s / (m : ℝ) ^ n * (k i : ℝ)

theorem subCorner_zero (a : Fin d → ℝ) (s : ℝ) (m : ℕ) : subCorner a s m 0 0 = a := by
  funext i; simp [subCorner]

/-- First-digit recursion: the generation-`n` subcubes of the child `i` of `cube a s` are the generation-`(n+1)`
subcubes of `cube a s` with index `m^n i + l`. -/
theorem subCorner_succ (a : Fin d → ℝ) (s : ℝ) {m : ℕ} (hm : m ≠ 0) (n : ℕ) (i l : Fin d → ℕ) :
    subCorner (subCorner a s m 1 i) (s / m) m n l = subCorner a s m (n + 1) (fun j => m ^ n * i j + l j) := by
  funext j
  have hm' : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hm
  simp only [subCorner, pow_one, Nat.cast_add, Nat.cast_mul, Nat.cast_pow]
  field_simp
  ring

theorem side_succ (s : ℝ) (m n : ℕ) : s / (m : ℝ) / (m : ℝ) ^ n = s / (m : ℝ) ^ (n + 1) := by
  rw [div_div, pow_succ, mul_comm]

/-- Reindexing of sums over a generation by the first digit (`m ≥ 1`). -/
theorem sum_gen_succ {β : Type*} [AddCommMonoid β] {m : ℕ} (hm : 0 < m) (n : ℕ) (f : (Fin d → ℕ) → β) :
    ∑ k ∈ gen d m (n + 1), f k = ∑ i ∈ gen d m 1, ∑ l ∈ gen d m n, f (fun j => m ^ n * i j + l j) := by
  rw [← Finset.sum_product' (s := gen d m 1) (t := gen d m n)
    (f := fun i l => f (fun j => m ^ n * i j + l j))]
  have hmn : 0 < m ^ n := pow_pos hm n
  refine Finset.sum_nbij'
    (fun k : Fin d → ℕ => ((fun j => k j / m ^ n, fun j => k j % m ^ n) : (Fin d → ℕ) × (Fin d → ℕ)))
    (fun p : (Fin d → ℕ) × (Fin d → ℕ) => fun j => m ^ n * p.1 j + p.2 j) ?_ ?_ ?_ ?_ ?_
  · intro k hk
    rw [mem_gen] at hk
    rw [Finset.mem_product, mem_gen, mem_gen]
    refine ⟨fun j => ?_, fun j => Nat.mod_lt _ hmn⟩
    rw [pow_one]
    refine (Nat.div_lt_iff_lt_mul hmn).2 ?_
    rw [← pow_succ']
    exact hk j
  · intro p hp
    rw [Finset.mem_product, mem_gen, mem_gen] at hp
    rw [mem_gen]
    intro j
    have h1 := hp.1 j
    have h2 := hp.2 j
    rw [pow_one] at h1
    calc m ^ n * p.1 j + p.2 j < m ^ n * p.1 j + m ^ n := by omega
      _ = m ^ n * (p.1 j + 1) := by ring
      _ ≤ m ^ n * m := Nat.mul_le_mul_left _ h1
      _ = m ^ (n + 1) := (pow_succ _ _).symm
  · intro k _
    funext j
    exact Nat.div_add_mod (k j) (m ^ n)
  · intro p hp
    rw [Finset.mem_product, mem_gen, mem_gen] at hp
    ext j
    · show (m ^ n * p.1 j + p.2 j) / m ^ n = p.1 j
      rw [Nat.mul_add_div hmn, Nat.div_eq_of_lt (hp.2 j), add_zero]
    · show (m ^ n * p.1 j + p.2 j) % m ^ n = p.2 j
      rw [Nat.mul_add_mod, Nat.mod_eq_of_lt (hp.2 j)]
  · intro k _
    show f k = f (fun j => m ^ n * (k j / m ^ n) + k j % m ^ n)
    congr 1
    funext j
    exact (Nat.div_add_mod (k j) (m ^ n)).symm

/-! ## Membership -/

/-- Every point of `cube a s` lies in a subcube of generation `n` (index: coordinatewise floor, capped at `m^n − 1`). -/
theorem exists_mem_subcube {a : Fin d → ℝ} {s : ℝ} (hs : 0 < s) {m : ℕ} (hm : 0 < m) (n : ℕ) {x : Rd d}
    (hx : x ∈ cube a s) : ∃ k ∈ gen d m n, x ∈ cube (subCorner a s m n k) (s / (m : ℝ) ^ n) := by
  have hmn : (0 : ℝ) < (m : ℝ) ^ n := pow_pos (Nat.cast_pos.2 hm) n
  set t : ℝ := s / (m : ℝ) ^ n with ht
  have ht0 : 0 < t := div_pos hs hmn
  have htn : t * (m : ℝ) ^ n = s := by rw [ht]; field_simp
  have hpos : 0 < m ^ n := pow_pos hm n
  refine ⟨fun i => min ⌊(x i - a i) / t⌋₊ (m ^ n - 1), mem_gen.2 fun i => ?_, fun i => ?_⟩
  · exact lt_of_le_of_lt (min_le_right _ _) (Nat.sub_lt hpos one_pos)
  obtain ⟨hx1, hx2⟩ := hx i
  have hu0 : 0 ≤ (x i - a i) / t := div_nonneg (by linarith) ht0.le
  have hu1 : (x i - a i) / t ≤ (m : ℝ) ^ n := by
    rw [div_le_iff₀ ht0, mul_comm, htn]; linarith
  show a i + t * (((min ⌊(x i - a i) / t⌋₊ (m ^ n - 1) : ℕ) : ℝ)) ≤ x i ∧
    x i ≤ a i + t * (((min ⌊(x i - a i) / t⌋₊ (m ^ n - 1) : ℕ) : ℝ)) + t
  rcases le_total ⌊(x i - a i) / t⌋₊ (m ^ n - 1) with h | h
  · rw [min_eq_left h]
    have hf1 : (⌊(x i - a i) / t⌋₊ : ℝ) ≤ (x i - a i) / t := Nat.floor_le hu0
    have hf2 : (x i - a i) / t < (⌊(x i - a i) / t⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one _
    rw [le_div_iff₀ ht0] at hf1
    rw [div_lt_iff₀ ht0] at hf2
    constructor <;> nlinarith
  · rw [min_eq_right h]
    have hcast : ((m ^ n - 1 : ℕ) : ℝ) = (m : ℝ) ^ n - 1 := by
      rw [Nat.cast_sub (Nat.one_le_iff_ne_zero.2 hpos.ne'), Nat.cast_pow, Nat.cast_one]
    rw [hcast]
    have hf : ((m ^ n - 1 : ℕ) : ℝ) ≤ (x i - a i) / t :=
      le_trans (Nat.cast_le.2 h) (Nat.floor_le hu0)
    rw [hcast, le_div_iff₀ ht0] at hf
    constructor
    · nlinarith
    · nlinarith

theorem cube_subset_biUnion_subcube {a : Fin d → ℝ} {s : ℝ} (hs : 0 < s) {m : ℕ} (hm : 0 < m) (n : ℕ) :
    cube a s ⊆ ⋃ k ∈ gen d m n, cube (subCorner a s m n k) (s / (m : ℝ) ^ n) := by
  intro x hx
  obtain ⟨k, hk, hxk⟩ := exists_mem_subcube hs hm n hx
  exact mem_iUnion₂.2 ⟨k, hk, hxk⟩

/-- A subcube lies in the cube. -/
theorem subcube_subset {a : Fin d → ℝ} {s : ℝ} (hs : 0 ≤ s) {m n : ℕ} {k : Fin d → ℕ} (hk : k ∈ gen d m n) :
    cube (subCorner a s m n k) (s / (m : ℝ) ^ n) ⊆ cube a s := by
  intro x hx i
  have hki := mem_gen.1 hk i
  have hmn' : 0 < m ^ n := lt_of_le_of_lt (Nat.zero_le _) hki
  have hmn : (0 : ℝ) < (m : ℝ) ^ n := by exact_mod_cast hmn'
  have hk1 : (k i : ℝ) + 1 ≤ (m : ℝ) ^ n := by exact_mod_cast hki
  have ht0 : 0 ≤ s / (m : ℝ) ^ n := div_nonneg hs hmn.le
  have h1 : 0 ≤ s / (m : ℝ) ^ n * (k i : ℝ) := mul_nonneg ht0 (Nat.cast_nonneg _)
  have h2 : s / (m : ℝ) ^ n * (k i : ℝ) + s / (m : ℝ) ^ n ≤ s := by
    calc s / (m : ℝ) ^ n * (k i : ℝ) + s / (m : ℝ) ^ n = s / (m : ℝ) ^ n * ((k i : ℝ) + 1) := by ring
      _ ≤ s / (m : ℝ) ^ n * (m : ℝ) ^ n := mul_le_mul_of_nonneg_left hk1 ht0
      _ = s := by field_simp
  obtain ⟨hx1, hx2⟩ := hx i
  simp only [subCorner] at hx1 hx2
  constructor <;> linarith

/-- The triple of a subcube lies in the triple of the cube (`m ≥ 1`). -/
theorem tripleCube_subcube_subset {a : Fin d → ℝ} {s : ℝ} (hs : 0 ≤ s) {m n : ℕ} (hm : 0 < m) {k : Fin d → ℕ}
    (hk : k ∈ gen d m n) : tripleCube (subCorner a s m n k) (s / (m : ℝ) ^ n) ⊆ tripleCube a s := by
  intro x hx i
  have hki := mem_gen.1 hk i
  have hmn1 : (1 : ℝ) ≤ (m : ℝ) ^ n := one_le_pow₀ (by exact_mod_cast hm)
  have hmn : (0 : ℝ) < (m : ℝ) ^ n := by linarith
  have hk1 : (k i : ℝ) + 1 ≤ (m : ℝ) ^ n := by exact_mod_cast hki
  have ht0 : 0 ≤ s / (m : ℝ) ^ n := div_nonneg hs hmn.le
  have hts : s / (m : ℝ) ^ n ≤ s := div_le_self hs hmn1
  have h1 : 0 ≤ s / (m : ℝ) ^ n * (k i : ℝ) := mul_nonneg ht0 (Nat.cast_nonneg _)
  have h2 : s / (m : ℝ) ^ n * (k i : ℝ) + s / (m : ℝ) ^ n ≤ s := by
    calc s / (m : ℝ) ^ n * (k i : ℝ) + s / (m : ℝ) ^ n = s / (m : ℝ) ^ n * ((k i : ℝ) + 1) := by ring
      _ ≤ s / (m : ℝ) ^ n * (m : ℝ) ^ n := mul_le_mul_of_nonneg_left hk1 ht0
      _ = s := by field_simp
  obtain ⟨hx1, hx2⟩ := hx i
  simp only [subCorner] at hx1 hx2
  constructor <;> linarith

/-! ## Topology of cubes and triples -/

theorem cube_eq_preimage (a : Fin d → ℝ) (s : ℝ) :
    cube a s = (EuclideanSpace.equiv (Fin d) ℝ) ⁻¹' Set.univ.pi fun i => Set.Icc (a i) (a i + s) := by
  ext x
  simp only [cube, Set.mem_preimage, Set.mem_univ_pi, Set.mem_Icc, Set.mem_ofPred_eq]
  rfl

theorem isCompact_cube (a : Fin d → ℝ) (s : ℝ) : IsCompact (cube a s) := by
  rw [cube_eq_preimage, ← ContinuousLinearEquiv.image_symm_eq_preimage]
  exact (isCompact_univ_pi fun i => isCompact_Icc).image (EuclideanSpace.equiv (Fin d) ℝ).symm.continuous

theorem openCube_eq_preimage (a : Fin d → ℝ) (s : ℝ) :
    openCube a s = (EuclideanSpace.equiv (Fin d) ℝ) ⁻¹' Set.univ.pi fun i => Set.Ioo (a i) (a i + s) := by
  ext x
  simp only [openCube, Set.mem_preimage, Set.mem_univ_pi, Set.mem_Ioo, Set.mem_ofPred_eq]
  rfl

theorem isOpen_openCube (a : Fin d → ℝ) (s : ℝ) : IsOpen (openCube a s) := by
  rw [openCube_eq_preimage]
  exact (isOpen_set_pi Set.finite_univ fun i _ => isOpen_Ioo).preimage
    (EuclideanSpace.equiv (Fin d) ℝ).continuous

theorem isOpen_tripleCube (a : Fin d → ℝ) (s : ℝ) : IsOpen (tripleCube a s) := isOpen_openCube _ _

theorem cube_subset_tripleCube {a : Fin d → ℝ} {s : ℝ} (hs : 0 < s) : cube a s ⊆ tripleCube a s := by
  intro x hx i
  obtain ⟨h1, h2⟩ := hx i
  show a i - s < x i ∧ x i < a i - s + 3 * s
  constructor <;> linarith

/-- The corner point `a` of `cube a s`. -/
def cornerPt (a : Fin d → ℝ) : Rd d := WithLp.toLp 2 a

theorem cornerPt_mem {a : Fin d → ℝ} {s : ℝ} (hs : 0 ≤ s) : cornerPt a ∈ cube a s := by
  intro i
  show a i ≤ a i ∧ a i ≤ a i + s
  constructor <;> linarith

theorem cube_nonempty {a : Fin d → ℝ} {s : ℝ} (hs : 0 ≤ s) : (cube a s).Nonempty := ⟨_, cornerPt_mem hs⟩

theorem isBounded_tripleCube (a : Fin d → ℝ) (s : ℝ) : Bornology.IsBounded (tripleCube a s) :=
  (isCompact_cube (fun i => a i - s) (3 * s)).isBounded.subset fun _ hx i => ⟨(hx i).1.le, (hx i).2.le⟩

/-! ## Finite subadditivity of internal covering numbers -/

theorem internalCoverNum_biUnion_le {ι : Type*} (D : ContMetric d) (U : Set (Rd d)) (ε : ℝ) (S : Finset ι)
    (C : ι → Set (Rd d)) :
    internalCoverNum D U ε (⋃ i ∈ S, C i) ≤ ∑ i ∈ S, internalCoverNum D U ε (C i) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    simp only [Finset.notMem_empty, iUnion_of_empty, iUnion_empty, Finset.sum_empty, nonpos_iff_eq_zero]
    rw [MinkowskiContent.Coarse.internalCoverNum_eq_coverCount, MinkowskiContent.Coarse.coverCount_empty]
  | insert i S hi ih =>
    rw [Finset.set_biUnion_insert, Finset.sum_insert hi]
    exact (MinkowskiContent.Coarse.internalCoverNum_union D U ε _ _).trans (add_le_add le_rfl ih)

/-! ## Diameters and counts of cubes in their own triples -/

/-- `diam(C; D^{3C})` for `C = cube a s`. -/
def cubeDiam (D : ContMetric d) (a : Fin d → ℝ) (s : ℝ) : ℝ≥0∞ := diamIn D (tripleCube a s) (cube a s)

/-- `N_ε(C; D^{3C})` for `C = cube a s` (closed internal balls, centres in `3C`). -/
def cubeCount (D : ContMetric d) (ε : ℝ) (a : Fin d → ℝ) (s : ℝ) : ℕ∞ :=
  internalCoverNum D (tripleCube a s) ε (cube a s)

/-- The paper's `V_ε(C) = K_ε(C; D^{3C}) = N_ε(C; D^{3C}) − 1`, in `[0, ∞]`. -/
def cubeExcess (D : ContMetric d) (ε : ℝ) (a : Fin d → ℝ) (s : ℝ) : ℝ≥0∞ := (cubeCount D ε a s : ℝ≥0∞) - 1

/-- Monotonicity of internal diameters in the set. -/
theorem diamIn_mono_set (D : ContMetric d) (U : Set (Rd d)) {A B : Set (Rd d)} (h : A ⊆ B) :
    diamIn D U A ≤ diamIn D U B :=
  iSup₂_le fun u hu => iSup₂_le fun v hv =>
    le_iSup₂_of_le (f := fun u (_ : u ∈ B) => ⨆ v ∈ B, D.internal U u v) u (h hu)
      (le_iSup₂_of_le (f := fun v (_ : v ∈ B) => D.internal U u v) v (h hv) le_rfl)

/-- Antitonicity of internal diameters in the domain. -/
theorem diamIn_anti_domain (D : ContMetric d) {U V : Set (Rd d)} (hUV : U ⊆ V) (A : Set (Rd d)) :
    diamIn D V A ≤ diamIn D U A :=
  iSup₂_mono fun u _ => iSup₂_mono fun v _ => D.internal_anti hUV u v

/-- A point lies within `diam(A; D^U)` of every point of `A`. -/
theorem internal_le_diamIn (D : ContMetric d) (U : Set (Rd d)) {A : Set (Rd d)} {u v : Rd d} (hu : u ∈ A)
    (hv : v ∈ A) : D.internal U u v ≤ diamIn D U A :=
  le_iSup₂_of_le (f := fun u (_ : u ∈ A) => ⨆ v ∈ A, D.internal U u v) u hu
    (le_iSup₂_of_le (f := fun v (_ : v ∈ A) => D.internal U u v) v hv le_rfl)

/-! ## Skeletons -/

/-- The `m`-adic partition skeleton `S_C = ⋃_{children} ∂(child)` of `C = cube a s` (blueprint B §0). -/
def skeleton (m : ℕ) (a : Fin d → ℝ) (s : ℝ) : Set (Rd d) :=
  ⋃ i ∈ gen d m 1, frontier (cube (subCorner a s m 1 i) (s / (m : ℝ) ^ 1))

theorem skeleton_subset_cube {m : ℕ} {a : Fin d → ℝ} {s : ℝ} (hs : 0 ≤ s) : skeleton m a s ⊆ cube a s := by
  refine iUnion₂_subset fun i hi => ?_
  exact ((isCompact_cube _ _).isClosed.frontier_subset).trans (subcube_subset hs hi)

end MinkowskiContent.Scale
