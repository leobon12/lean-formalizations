import ParameterizedWalk.Whitney.Decomposition

/-!
# Existence of Whitney decompositions (Remark 8.2, corrected by ruling W35; packet PW2-W)

Remark 8.2 of the revised paper (PDF p. 50) asserts "the existence of Whitney decompositions for arbitrary open sets in
`ℝ^d`" ([Ste70], Ch. VI §1). For `Ω = ℝ^d` there is none (condition 3 needs `Ωᶜ ≠ ∅`:
`not_isWhitneyDecomposition_univ`); for every other open set there is one (`isWhitneyDecomposition_whitneyCubes`), by
Stein's construction, written with half-open dyadic cubes:

* `dyadicIndex k x = (⌊2^k x_i⌋)_i` is the index of the half-open dyadic cube of generation `k` (side `2^{-k}`) containing
  `x`, and `dyadicCube k m = ∏_i [m_i 2^{-k}, (m_i + 1) 2^{-k}]` its closure; coarser generations are determined by finer
  ones (`dyadicIndex_eq_of_le`), and the interior of `dyadicCube k m` lies in the half-open cube
  (`dyadicIndex_eq_of_mem_interior`);
* `WhitneyAdm F k m`: the closed cube `dyadicCube k m` meets the layer `{z : 2√d 2^{-k} < d(z, F) ≤ 4√d 2^{-k}}`, `F = Ωᶜ`;
  then `diam Q ≤ d(Q, F) ≤ 4 diam Q`;
* `kStar F x`: the least (coarsest) admissible generation of the cubes containing `x` (it exists for `x ∉ F`), and
  `whitneyCube F x` that cube. The Whitney cubes `whitneyCube Ωᶜ '' Ω` cover `Ω`, and two of them are equal or have disjoint
  interiors: if `z` is interior to both, the coarser one is a cube of the other point's dyadic tower, admissible, so the two
  least generations agree.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory Set Metric Filter Topology
open scoped ENNReal NNReal

namespace ParameterizedWalk.Whitney

open BouRabeeGwynne
open ParameterizedWalk.Revised.S35 (setEDist)

variable {d : ℕ}

/-! ## Dyadic cubes -/

/-- The index `(⌊2^k x_i⌋)_i` of the half-open dyadic cube of generation `k` containing `x`. -/
noncomputable def dyadicIndex (k : ℤ) (x : Euc d) : Fin d → ℤ := fun i => ⌊(2 : ℝ) ^ k * x i⌋

/-- The closed dyadic cube `∏_i [m_i 2^{-k}, (m_i + 1) 2^{-k}]` of generation `k` and index `m`. -/
noncomputable def dyadicCube (k : ℤ) (m : Fin d → ℤ) : Set (Euc d) :=
  closedCube (fun i => (m i : ℝ) * (2 : ℝ) ^ (-k)) ((2 : ℝ) ^ (-k))

lemma two_zpow_pos (k : ℤ) : (0 : ℝ) < (2 : ℝ) ^ k := zpow_pos (by norm_num) k

lemma two_zpow_mul_two_zpow_neg (k : ℤ) : (2 : ℝ) ^ k * (2 : ℝ) ^ (-k) = 1 := by
  rw [zpow_neg, mul_inv_cancel₀ (two_zpow_pos k).ne']

lemma mem_dyadicCube_dyadicIndex (k : ℤ) (x : Euc d) : x ∈ dyadicCube k (dyadicIndex k x) := by
  intro i
  have h1 := Int.floor_le ((2 : ℝ) ^ k * x i)
  have h2 := Int.lt_floor_add_one ((2 : ℝ) ^ k * x i)
  have hs := two_zpow_pos (-k)
  have e := two_zpow_mul_two_zpow_neg k
  simp only [dyadicIndex]
  constructor
  · have := mul_le_mul_of_nonneg_right h1 hs.le
    calc (⌊(2 : ℝ) ^ k * x i⌋ : ℝ) * (2 : ℝ) ^ (-k) ≤ (2 : ℝ) ^ k * x i * (2 : ℝ) ^ (-k) := this
      _ = x i := by rw [mul_comm ((2 : ℝ) ^ k), mul_assoc, e, mul_one]
  · have := mul_le_mul_of_nonneg_right h2.le hs.le
    calc x i = (2 : ℝ) ^ k * x i * (2 : ℝ) ^ (-k) := by rw [mul_comm ((2 : ℝ) ^ k), mul_assoc, e, mul_one]
      _ ≤ ((⌊(2 : ℝ) ^ k * x i⌋ : ℝ) + 1) * (2 : ℝ) ^ (-k) := this
      _ = (⌊(2 : ℝ) ^ k * x i⌋ : ℝ) * (2 : ℝ) ^ (-k) + (2 : ℝ) ^ (-k) := by ring

/-- A point interior to the closed dyadic cube of index `m` lies in the half-open cube of index `m`. -/
lemma dyadicIndex_eq_of_mem_interior {k : ℤ} {m : Fin d → ℤ} {y : Euc d} (hy : y ∈ interior (dyadicCube k m)) :
    dyadicIndex k y = m := by
  rw [dyadicCube, interior_closedCube] at hy
  funext i
  have h := hy i
  simp only at h
  have hk := two_zpow_pos k
  have e := two_zpow_mul_two_zpow_neg k
  rw [dyadicIndex, Int.floor_eq_iff]
  constructor
  · have := mul_le_mul_of_nonneg_left h.1.le hk.le
    calc (m i : ℝ) = (2 : ℝ) ^ k * ((m i : ℝ) * (2 : ℝ) ^ (-k)) := by
          rw [mul_comm (m i : ℝ), ← mul_assoc, e, one_mul]
      _ ≤ (2 : ℝ) ^ k * y i := this
  · have := mul_lt_mul_of_pos_left h.2 hk
    calc (2 : ℝ) ^ k * y i < (2 : ℝ) ^ k * ((m i : ℝ) * (2 : ℝ) ^ (-k) + (2 : ℝ) ^ (-k)) := this
      _ = (m i : ℝ) + 1 := by rw [mul_add, mul_comm (m i : ℝ), ← mul_assoc, e, one_mul]

/-- `⌊2^k t⌋ = ⌊2^{k'} t⌋ / 2^{k' - k}` for `k ≤ k'`. -/
lemma floor_two_zpow_mul_eq {k k' : ℤ} (hkk : k ≤ k') (t : ℝ) :
    ⌊(2 : ℝ) ^ k * t⌋ = ⌊(2 : ℝ) ^ k' * t⌋ / ((2 ^ (k' - k).toNat : ℕ) : ℤ) := by
  rw [← Int.floor_div_natCast]
  congr 1
  have hcast : (((2 ^ (k' - k).toNat : ℕ)) : ℝ) = (2 : ℝ) ^ (k' - k) := by
    rw [Nat.cast_pow, Nat.cast_ofNat, ← zpow_natCast, Int.toNat_of_nonneg (by omega)]
  rw [hcast, zpow_sub₀ two_ne_zero]
  have := two_zpow_pos k
  have := two_zpow_pos k'
  field_simp

/-- **Nesting**: the dyadic cubes of a finer generation determine those of a coarser one. -/
lemma dyadicIndex_eq_of_le {k k' : ℤ} (hkk : k ≤ k') {x y : Euc d} (h : dyadicIndex k' x = dyadicIndex k' y) :
    dyadicIndex k x = dyadicIndex k y := by
  funext i
  have hi := congrFun h i
  simp only [dyadicIndex] at hi ⊢
  rw [floor_two_zpow_mul_eq hkk, floor_two_zpow_mul_eq hkk, hi]

lemma diam_dyadicCube (k : ℤ) (m : Fin d → ℤ) : Metric.diam (dyadicCube k m) = √(d : ℝ) * (2 : ℝ) ^ (-k) :=
  diam_closedCube (two_zpow_pos _).le

lemma ediam_dyadicCube (k : ℤ) (m : Fin d → ℤ) :
    Metric.ediam (dyadicCube k m) = ENNReal.ofReal (√(d : ℝ) * (2 : ℝ) ^ (-k)) :=
  ediam_closedCube (two_zpow_pos _).le

lemma dist_le_of_mem_dyadicCube {k : ℤ} {m : Fin d → ℤ} {x y : Euc d} (hx : x ∈ dyadicCube k m)
    (hy : y ∈ dyadicCube k m) : dist x y ≤ √(d : ℝ) * (2 : ℝ) ^ (-k) :=
  dist_le_of_mem_closedCube (two_zpow_pos _).le hx hy

/-! ## Admissible cubes -/

/-- Stein's admissibility: the closed dyadic cube of generation `k` and index `m` meets the layer
`{z : 2√d 2^{-k} < d(z, F) ≤ 4√d 2^{-k}}`. -/
def WhitneyAdm (F : Set (Euc d)) (k : ℤ) (m : Fin d → ℤ) : Prop :=
  ∃ z ∈ dyadicCube k m, 2 * √(d : ℝ) * (2 : ℝ) ^ (-k) < infDist z F ∧ infDist z F ≤ 4 * √(d : ℝ) * (2 : ℝ) ^ (-k)

/-- Points of an admissible cube are at distance more than its diameter from `F`. -/
lemma WhitneyAdm.lt_infDist {F : Set (Euc d)} {k : ℤ} {m : Fin d → ℤ} (h : WhitneyAdm F k m) {y : Euc d}
    (hy : y ∈ dyadicCube k m) : √(d : ℝ) * (2 : ℝ) ^ (-k) < infDist y F := by
  obtain ⟨z, hz, h1, -⟩ := h
  have h2 := dist_le_of_mem_dyadicCube hy hz
  have h3 : infDist z F ≤ infDist y F + dist z y := infDist_le_infDist_add_dist
  rw [dist_comm] at h3
  linarith

/-- Every point off the closed set `F` lies in an admissible cube (`d ≥ 1`). -/
lemma exists_whitneyAdm {F : Set (Euc d)} (hd : 0 < d) {x : Euc d} (hx : 0 < infDist x F) :
    ∃ k : ℤ, WhitneyAdm F k (dyadicIndex k x) := by
  have hsd : 0 < √(d : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast hd)
  set t : ℝ := infDist x F / (4 * √(d : ℝ)) with ht
  have ht0 : 0 < t := by positivity
  obtain ⟨n, hn1, hn2⟩ := exists_mem_Ioc_zpow (by positivity : (0 : ℝ) < 2 * t) (by norm_num : (1 : ℝ) < 2)
  refine ⟨-n, x, mem_dyadicCube_dyadicIndex _ x, ?_, ?_⟩
  · rw [neg_neg]
    have : 2 * √(d : ℝ) * (2 : ℝ) ^ n < 2 * √(d : ℝ) * (2 * t) := by gcongr
    have e : 2 * √(d : ℝ) * (2 * t) = infDist x F := by
      rw [ht]
      field_simp
      ring
    linarith
  · rw [neg_neg]
    have h2 : (2 : ℝ) ^ (n + 1) = 2 * (2 : ℝ) ^ n := by
      rw [zpow_add_one₀ two_ne_zero]
      ring
    rw [h2] at hn2
    have : t ≤ (2 : ℝ) ^ n := by linarith
    have e : infDist x F = 4 * √(d : ℝ) * t := by
      rw [ht]
      field_simp
    rw [e]
    gcongr

/-- The admissible generations of the cubes containing `x ∉ F` are bounded below. -/
lemma bddBelow_whitneyAdm {F : Set (Euc d)} (hd : 0 < d) {x : Euc d} (hx : 0 < infDist x F) :
    BddBelow {k : ℤ | WhitneyAdm F k (dyadicIndex k x)} := by
  have hsd : 0 < √(d : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast hd)
  obtain ⟨n, -, hn2⟩ := exists_mem_Ioc_zpow (by positivity : (0 : ℝ) < infDist x F / √(d : ℝ))
    (by norm_num : (1 : ℝ) < 2)
  refine ⟨-(n + 1), fun k hk => ?_⟩
  have h1 := hk.lt_infDist (mem_dyadicCube_dyadicIndex k x)
  have h2 : (2 : ℝ) ^ (-k) < (2 : ℝ) ^ (n + 1) := by
    have : (2 : ℝ) ^ (-k) < infDist x F / √(d : ℝ) := by
      rw [lt_div_iff₀ hsd]
      linarith
    linarith
  rw [zpow_lt_zpow_iff_right₀ (by norm_num : (1 : ℝ) < 2)] at h2
  show -(n + 1) ≤ k
  omega

/-- The least admissible generation of the cubes containing `x`. -/
noncomputable def kStar (F : Set (Euc d)) (x : Euc d) : ℤ := sInf {k : ℤ | WhitneyAdm F k (dyadicIndex k x)}

/-- The Whitney cube of `x`: the largest admissible dyadic cube containing `x`. -/
noncomputable def whitneyCube (F : Set (Euc d)) (x : Euc d) : Set (Euc d) :=
  dyadicCube (kStar F x) (dyadicIndex (kStar F x) x)

/-- The Whitney cubes of `Ω`. -/
noncomputable def whitneyCubes (Ω : Set (Euc d)) : Set (Set (Euc d)) := whitneyCube Ωᶜ '' Ω

lemma whitneyAdm_kStar {F : Set (Euc d)} (hd : 0 < d) {x : Euc d} (hx : 0 < infDist x F) :
    WhitneyAdm F (kStar F x) (dyadicIndex (kStar F x) x) :=
  Int.csInf_mem (exists_whitneyAdm hd hx) (bddBelow_whitneyAdm hd hx)

lemma kStar_le {F : Set (Euc d)} (hd : 0 < d) {x : Euc d} (hx : 0 < infDist x F) {k : ℤ}
    (hk : WhitneyAdm F k (dyadicIndex k x)) : kStar F x ≤ k :=
  csInf_le (bddBelow_whitneyAdm hd hx) hk

/-- If `z` is interior to the Whitney cubes of `x` and `y` and `x`'s is the coarser, the two cubes are equal. -/
lemma whitneyCube_eq_of_le {F : Set (Euc d)} (hd : 0 < d) {x y z : Euc d} (hx : 0 < infDist x F)
    (hy : 0 < infDist y F) (hzx : z ∈ interior (whitneyCube F x)) (hzy : z ∈ interior (whitneyCube F y))
    (hle : kStar F x ≤ kStar F y) : whitneyCube F x = whitneyCube F y := by
  have e1 : dyadicIndex (kStar F x) z = dyadicIndex (kStar F x) x := dyadicIndex_eq_of_mem_interior hzx
  have e2 : dyadicIndex (kStar F y) z = dyadicIndex (kStar F y) y := dyadicIndex_eq_of_mem_interior hzy
  -- the cube of `y` at the generation of `x` is `x`'s Whitney cube
  have e3 : dyadicIndex (kStar F x) y = dyadicIndex (kStar F x) x :=
    (dyadicIndex_eq_of_le hle e2.symm).trans e1
  have hadm : WhitneyAdm F (kStar F x) (dyadicIndex (kStar F x) y) := by
    rw [e3]
    exact whitneyAdm_kStar hd hx
  have hk : kStar F x = kStar F y := le_antisymm hle (kStar_le hd hy hadm)
  rw [whitneyCube, whitneyCube, ← hk, e3]

/-! ## The Whitney decomposition -/

lemma pos_of_mem_of_ne_univ {Ω : Set (Euc d)} (hne : Ω ≠ univ) {x : Euc d} (hx : x ∈ Ω) : 0 < d := by
  rcases Nat.eq_zero_or_pos d with hd | hd
  · subst hd
    exact absurd (Subsingleton.eq_univ_of_nonempty ⟨x, hx⟩) hne
  · exact hd

/-- **Existence of Whitney decompositions** (Stein, *Singular integrals*, Ch. VI §1, Theorem 1): every open `Ω ≠ ℝ^d` has
one: `whitneyCubes Ω`. -/
theorem isWhitneyDecomposition_whitneyCubes {Ω : Set (Euc d)} (hΩ : IsOpen Ω) (hne : Ω ≠ univ) :
    IsWhitneyDecomposition Ω (whitneyCubes Ω) := by
  set F : Set (Euc d) := Ωᶜ with hF
  have hFne : F.Nonempty := by
    rw [hF, nonempty_compl]
    exact hne
  have hFc : IsClosed F := hΩ.isClosed_compl
  have hpos : ∀ x ∈ Ω, 0 < infDist x F := fun x hx =>
    (hFc.notMem_iff_infDist_pos hFne).1 fun h => h hx
  refine
    { countable := ?_
      isClosedCube := ?_
      sUnion_eq := ?_
      pairwise_disjoint_interior := ?_
      ediam_le := ?_
      setEDist_le := ?_ }
  · refine (Set.countable_range fun p : ℤ × (Fin d → ℤ) => (dyadicCube p.1 p.2 : Set (Euc d))).mono ?_
    rintro _ ⟨x, -, rfl⟩
    exact ⟨(kStar F x, dyadicIndex (kStar F x) x), rfl⟩
  · rintro _ ⟨x, -, rfl⟩
    exact ⟨_, _, two_zpow_pos _, rfl⟩
  · refine subset_antisymm (sUnion_subset ?_) fun x hx => ⟨_, ⟨x, hx, rfl⟩, mem_dyadicCube_dyadicIndex _ x⟩
    rintro _ ⟨x, hx, rfl⟩ y hy
    have hd := pos_of_mem_of_ne_univ hne hx
    have h1 := (whitneyAdm_kStar hd (hpos x hx)).lt_infDist hy
    have h2 : 0 < infDist y F := lt_of_le_of_lt (by positivity) h1
    by_contra hyΩ
    rw [infDist_zero_of_mem (show y ∈ F from hyΩ)] at h2
    exact lt_irrefl _ h2
  · rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ hxy
    have hd := pos_of_mem_of_ne_univ hne hx
    rw [Set.disjoint_left]
    intro z hzx hzy
    rcases le_total (kStar F x) (kStar F y) with hle | hle
    · exact hxy (whitneyCube_eq_of_le hd (hpos x hx) (hpos y hy) hzx hzy hle)
    · exact hxy (whitneyCube_eq_of_le hd (hpos y hy) (hpos x hx) hzy hzx hle).symm
  · rintro _ ⟨x, hx, rfl⟩
    have hd := pos_of_mem_of_ne_univ hne hx
    have hadm := whitneyAdm_kStar hd (hpos x hx)
    rw [whitneyCube, ediam_dyadicCube]
    refine le_iInf₂ fun y hy => ?_
    change _ ≤ infEDist y F
    rw [infEDist_eq_ofReal_infDist hFne]
    exact ENNReal.ofReal_le_ofReal (hadm.lt_infDist hy).le
  · rintro _ ⟨x, hx, rfl⟩
    have hd := pos_of_mem_of_ne_univ hne hx
    obtain ⟨z, hz, -, h2⟩ := whitneyAdm_kStar hd (hpos x hx)
    rw [whitneyCube, ediam_dyadicCube]
    refine (setEDist_le_infEDist hz).trans ?_
    rw [infEDist_eq_ofReal_infDist hFne, ← ENNReal.ofReal_ofNat 4, ← ENNReal.ofReal_mul (by norm_num), ← mul_assoc]
    exact ENNReal.ofReal_le_ofReal h2

/-- **`ℝ^d` has no Whitney decomposition**: condition 3 would need `d(Q, ∅) = ∞ ≤ 4 diam Q`. -/
theorem not_isWhitneyDecomposition_univ (𝒬 : Set (Set (Euc d))) :
    ¬ IsWhitneyDecomposition (univ : Set (Euc d)) 𝒬 := by
  intro h
  have h0 : (0 : Euc d) ∈ ⋃₀ 𝒬 := h.sUnion_eq ▸ mem_univ _
  obtain ⟨Q, hQ, -⟩ := h0
  obtain ⟨x, hx⟩ := h.compl_nonempty hQ
  exact hx (mem_univ x)

/-- A Whitney decomposition of a nonempty open set is infinite (a finite union of closed cubes is closed, and `ℝ^d` is
connected and has no Whitney decomposition), as the index range `j = 1, …, ∞` of Remark 8.2 suggests. -/
theorem IsWhitneyDecomposition.infinite {Ω : Set (Euc d)} {𝒬 : Set (Set (Euc d))} (h : IsWhitneyDecomposition Ω 𝒬)
    (hΩ : IsOpen Ω) (hne : Ω.Nonempty) : 𝒬.Infinite := by
  intro hfin
  have hcl : IsClosed Ω := by
    rw [← h.sUnion_eq]
    refine hfin.isClosed_sUnion fun Q hQ => ?_
    obtain ⟨a, L, -, rfl⟩ := h.isClosedCube Q hQ
    exact isClosed_closedCube a L
  rcases isClopen_iff.1 ⟨hcl, hΩ⟩ with h0 | h1
  · exact hne.ne_empty h0
  · exact not_isWhitneyDecomposition_univ 𝒬 (h1 ▸ h)

/-- **Remark 8.2, corrected (ruling W35)**: an open set `Ω ⊆ ℝ^d` has a Whitney decomposition iff `Ω ≠ ℝ^d`. -/
theorem exists_isWhitneyDecomposition_iff {Ω : Set (Euc d)} (hΩ : IsOpen Ω) :
    (∃ 𝒬, IsWhitneyDecomposition Ω 𝒬) ↔ Ω ≠ univ := by
  constructor
  · rintro ⟨𝒬, h⟩ rfl
    exact not_isWhitneyDecomposition_univ 𝒬 h
  · intro hne
    exact ⟨_, isWhitneyDecomposition_whitneyCubes hΩ hne⟩

end ParameterizedWalk.Whitney
