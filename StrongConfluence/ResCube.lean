import StrongConfluence.ResDir
import StrongConfluence.NrmDefs

/-!
# The reserved directions, part 2: the constants, the dyadic cubes, the reserved family

| notion | Lean |
|---|---|
| `A_*, ε_*, C_*, g_*` and an upper bound of the fields | `P : Par K` (fields `A ε C lo up`); exists if `0 < K 0` (`exists_par`) |
| dyadic cube `C = 2^{-k}(m + [0,1]^d)`; its side, centre, closed cube | `c = (k,m) : Cube d`; `side c`, `ctr c`, `cub c` |
| label `(C,j)` | `i : Idx d = Cube d × Fin 2` |
| `e_{C,j}`, `g_{C,j}` | `P.e i`, `P.g i : Test d`; for any centre and side `P.g' z hr j` |
| the cubes of depth `≤ N` which meet `F` | `cubes F N : Finset (Cube d)` |
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Filter Topology Set
open PositiveQMetric NonposCharge NonposCharge.Proofs
open HigherDimLFPP (scaleKernel)
open HigherDimLFPP.DGZ (cbox obox)
open StrongConfluence.Noi
open StrongConfluence.Nrm hiding Test
open scoped NNReal ENNReal RealInnerProductSpace

namespace StrongConfluence.Res

variable {d : ℕ}

/-! ### The constants -/

/-- The constants -/
structure Par (K : NoiseKernel d) where
  A : ℝ
  ε : ℝ
  C : ℝ
  lo : ℝ
  up : ℝ
  one_le_A : 1 ≤ A
  ε_pos : 0 < ε
  ε_lt : ε < 1 / 4
  four_le_C : 4 ≤ C
  lo_pos : 0 < lo
  lower : ∀ (j : Fin 2) (u : Space d), u ∈ obox (0 : Space d) 4 → lo ≤ prof K A ε j u
  upper : ∀ (j : Fin 2) (u : Space d), prof K A ε j u ≤ up
  supp : ∀ (j : Fin 2) (u : Space d), u ∉ cbox (0 : Space d) C → prof K A ε j u = 0

/-- **The constants exist for a kernel which is positive near `0`.** -/
theorem exists_par (K : NoiseKernel d) (h0 : 0 < K.1 0) : Nonempty (Par K) := by
  obtain ⟨δ, hδ, hK⟩ := Metric.continuousAt_iff.1 K.2.contDiff.continuous.continuousAt (K.1 0 / 2) (half_pos h0)
  let A : ℝ := max 1 ((4 * √d + 1) / δ * 2)
  have hA1 : 1 ≤ A := le_max_left _ _
  have hA : 0 < A := one_pos.trans_le hA1
  have hε : (0 : ℝ) < 1 / 8 := by norm_num
  have hc : ∀ j, 0 < cst d A (1 / 8) j * (volume.real (box0 d A (1 / 8) j) * ((3 / 2 * A) ^ (-((d : ℝ) + 1) / 2) * (K.1 0 / 2))) := fun j =>
    mul_pos (cst_pos d hA hε j) (mul_pos (volume_box0_pos d hA hε j) (mul_pos (Real.rpow_pos_of_pos (by linarith) _) (half_pos h0)))
  obtain ⟨c, hrad⟩ := exists_kernelRadius K
  have hup : ∀ j, ∃ M, ∀ u, prof K A (1 / 8) j u ≤ M := fun j => by
    obtain ⟨M, hM⟩ := (contDiff_prof K hA (1 / 8) j).continuous.bounded_above_of_compact_support (hasCompactSupport_prof K hA (1 / 8) j)
    exact ⟨M, fun u => (Real.le_norm_self _).trans (hM u)⟩
  choose M hM using hup
  let L : Fin 2 → ℝ := fun j => cst d A (1 / 8) j * (volume.real (box0 d A (1 / 8) j) * ((3 / 2 * A) ^ (-((d : ℝ) + 1) / 2) * (K.1 0 / 2)))
  have h2 : ∀ j : Fin 2, j = 0 ∨ j = 1 := fun j => by omega
  refine ⟨⟨A, 1 / 8, max 4 (1 / 8 + c * (3 / 2 * A)), min (L 0) (L 1), max (M 0) (M 1), hA1, hε, by norm_num, le_max_left _ _, lt_min (hc 0) (hc 1), fun j u hu => ?_, fun j u => ?_, fun j u hu => ?_⟩⟩
  · have h3 : L j ≤ prof K A (1 / 8) j u := by
      refine prof_lower K hA hε (half_pos h0).le fun q hq => ?_
      have ht := (win_subset hA j hq.1).1
      have ht0 := hA.trans_le ht
      have hv : ‖q.2‖ < 1 / 8 := mem_ball_zero_iff.1 hq.2
      have hu' : ‖u‖ ≤ √d * 4 := mem_closedBall_zero_iff.1 (cbox_subset_closedBall 0 (by norm_num) (obox_subset_cbox _ _ hu))
      have h4 : ‖q.1⁻¹ • (u - q.2)‖ < δ := by
        rw [norm_smul, norm_inv, Real.norm_of_nonneg ht0.le, inv_mul_lt_iff₀ ht0]
        have h5 : (4 * √d + 1) / δ * 2 ≤ q.1 := (le_max_right _ _).trans ht
        rw [div_mul_eq_mul_div, div_le_iff₀ hδ] at h5
        have h6 := norm_sub_le u q.2
        have h7 := Real.sqrt_nonneg (d : ℝ)
        linarith
      have h5 := hK (x := q.1⁻¹ • (u - q.2)) (by rwa [dist_zero_right])
      rw [Real.dist_eq, abs_lt] at h5
      linarith [h5.1]
    rcases h2 j with rfl | rfl
    · exact (min_le_left _ _).trans h3
    · exact (min_le_right _ _).trans h3
  · rcases h2 j with rfl | rfl
    · exact (hM 0 u).trans (le_max_left _ _)
    · exact (hM 1 u).trans (le_max_right _ _)
  · refine prof_eq_zero K hA hrad ?_
    by_contra h3
    exact hu (closedBall_subset_cbox _ _ (mem_closedBall_zero_iff.2 ((not_lt.1 h3).trans (le_max_right _ _))))

/-- Kernels which are positive near `0` exist in every dimension. -/
theorem exists_kernel_pos (d : ℕ) [NeZero d] : ∃ K : NoiseKernel d, 0 < K.1 0 := by
  refine ⟨⟨_, HigherDimLFPP.isLFPPKernel_bumpKernel d⟩, ?_⟩
  change 0 < HigherDimLFPP.bumpKernel d 0
  rw [HigherDimLFPP.bumpKernel, HigherDimLFPP.bump0_zero]
  exact div_pos one_pos (Real.sqrt_pos.2 HigherDimLFPP.integral_bump0_sq_pos)

/-! ### The fields -/

namespace Par
variable {K : NoiseKernel d} (P : Par K) {r : ℝ} (z : Space d) (hr : 0 < r) (j : Fin 2)

theorem A_pos : 0 < P.A := one_pos.trans_le P.one_le_A
theorem C_pos : 0 < P.C := lt_of_lt_of_le (by norm_num) P.four_le_C
theorem up_pos : 0 < P.up := P.lo_pos.trans_le ((P.lower 0 0 fun i => by simp).trans (P.upper 0 0))

/-- `g` for the cube with centre `z` and side `r` -/
def g' : Nrm.Test d := fTest K (isBoxed_dir P.A_pos hr P.ε z j)

theorem g'_apply (x : Space d) : P.g' z hr j x = prof K P.A P.ε j (r⁻¹ • (x - z)) := bump_dir K P.A_pos hr P.ε z j x

theorem g'_nonneg (x : Space d) : 0 ≤ P.g' z hr j x := by rw [g'_apply]; exact prof_nonneg K P.A_pos P.ε_pos j _
theorem g'_le (x : Space d) : P.g' z hr j x ≤ P.up := by rw [g'_apply]; exact P.upper j _

include hr in
omit P in
theorem inv_smul_apply (x : Space d) (i : Fin d) : |(r⁻¹ • (x - z)) i - (0 : Space d) i| = r⁻¹ * |x i - z i| := by
  simp only [PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul, PiLp.zero_apply, sub_zero, abs_mul, abs_of_pos (inv_pos.2 hr)]

/-- `g ≥ g_*` on `B_{4r}(z)` -/
theorem le_g' {x : Space d} (hx : x ∈ obox z (4 * r)) : P.lo ≤ P.g' z hr j x := by
  rw [g'_apply]
  refine P.lower j _ fun i => ?_
  rw [inv_smul_apply z hr, inv_mul_lt_iff₀ hr, mul_comm]; exact hx i

/-- `g` is supported in the closed cube `B_{C_* r}(z)` -/
theorem g'_eq_zero {x : Space d} (hx : x ∉ cbox z (P.C * r)) : P.g' z hr j x = 0 := by
  rw [g'_apply]
  refine P.supp j _ fun h => hx fun i => ?_
  have := h i
  rwa [inv_smul_apply z hr, inv_mul_le_iff₀ hr, mul_comm] at this

include hr in
/-- **No constant for small cubes**: the shift of the noise by `e` changes the field by `g - bump K (Ici 1) e 0`, and the constant is `0` if `(3/2) A_* r ≤ 1`. -/
theorem bump_Ici_one (h : 3 / 2 * P.A * r ≤ 1) (x : Space d) : bump K (Ici 1) (dir P.A P.ε z r j) x = 0 := by
  rw [bump_eq K measurableSet_Ici]
  refine integral_eq_zero_of_ae ?_
  filter_upwards [coeFn_dir (z := z) (ε := P.ε) (j := j) P.A_pos hr] with p hp
  rw [hp]
  by_cases h1 : p ∈ box P.A P.ε z r j
  · have h2 := (fst_mem_of_box P.A_pos hr h1).2
    rw [indicator_of_notMem fun h3 => (not_le.2 (h2.trans_le (by linarith))) (mem_Ici.1 h3), zero_mul]; rfl
  · rw [indicator_of_notMem h1, mul_zero]; rfl

end Par

/-! ### Dyadic cubes -/

/-- the dyadic cube `2^{-k}(m + [0,1]^d)` as a pair `(k,m)` -/
abbrev Cube (d : ℕ) : Type := ℕ × (Fin d → ℤ)
/-- the labels `(C,j)` -/
abbrev Idx (d : ℕ) : Type := Cube d × Fin 2

def side (c : Cube d) : ℝ := (2 : ℝ)⁻¹ ^ c.1
def ctr (c : Cube d) : Space d := WithLp.toLp 2 fun i => side c * (c.2 i + 1 / 2)
/-- the closed cube -/
def cub (c : Cube d) : Set (Space d) := cbox (ctr c) (side c / 2)

theorem side_pos (c : Cube d) : 0 < side c := by unfold side; positivity
theorem side_le_one (c : Cube d) : side c ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
@[simp] theorem ctr_apply (c : Cube d) (i : Fin d) : ctr c i = side c * (c.2 i + 1 / 2) := rfl

theorem mem_cub {c : Cube d} {x : Space d} : x ∈ cub c ↔ ∀ i, side c * c.2 i ≤ x i ∧ x i ≤ side c * (c.2 i + 1) := by
  refine forall_congr' fun i => ?_
  rw [ctr_apply, abs_le]
  constructor <;> intro h <;> constructor <;> linarith [h.1, h.2]

/-- `|x - z| ≤ a r` in units of the side -/
theorem mem_cbox_ctr {c : Cube d} {a : ℝ} {x : Space d} : x ∈ cbox (ctr c) (a * side c) ↔ ∀ i, |x i / side c - 1 / 2 - c.2 i| ≤ a := by
  refine forall_congr' fun i => ?_
  have h := side_pos c
  have h1 : x i - ctr c i = side c * (x i / side c - 1 / 2 - c.2 i) := by rw [ctr_apply]; field_simp; ring
  rw [h1, abs_mul, abs_of_pos h, mul_comm, mul_le_mul_iff_left₀ h]

theorem disjoint_box {A ε : ℝ} (hA : 0 < A) (hε : ε < 1 / 4) {i i' : Idx d} (h : i ≠ i') :
    Disjoint (box A ε (ctr i.1) (side i.1) i.2) (box A ε (ctr i'.1) (side i'.1) i'.2) := by
  have key : ∀ (i i' : Idx d), i.1.1 < i'.1.1 → ∀ p, p ∈ box A ε (ctr i.1) (side i.1) i.2 → p ∈ box A ε (ctr i'.1) (side i'.1) i'.2 → False := fun i i' hk p h1 h2 => by
    have h3 := (fst_mem_of_box hA (side_pos _) h1).1
    have h4 := (fst_mem_of_box hA (side_pos _) h2).2
    have h5 : side i'.1 ≤ side i.1 * (1 / 2) := by
      have : side i'.1 ≤ (2 : ℝ)⁻¹ ^ (i.1.1 + 1) := pow_le_pow_of_le_one (by norm_num) (by norm_num) hk
      rw [pow_succ] at this; unfold side at *; linarith
    have h6 := mul_le_mul_of_nonneg_right h5 (show 0 ≤ 3 / 2 * A by linarith)
    nlinarith [mul_pos (side_pos i.1) hA]
  refine disjoint_left.2 fun p h1 h2 => ?_
  rcases lt_trichotomy i.1.1 i'.1.1 with hk | hk | hk
  · exact key i i' hk p h1 h2
  · have hs : side i'.1 = side i.1 := by unfold side; rw [hk]
    have hm : i.1.2 = i'.1.2 := by
      by_contra hne
      obtain ⟨a, ha⟩ := Function.ne_iff.1 hne
      have h3 := ((mem_box (side_pos _)).1 h1).2
      have h4 := ((mem_box (side_pos _)).1 h2).2
      have h5 := (PiLp.norm_apply_le (p.2 - ctr i.1) a).trans_lt h3
      have h6 := (PiLp.norm_apply_le (p.2 - ctr i'.1) a).trans_lt h4
      rw [hs] at h6
      simp only [PiLp.sub_apply, ctr_apply, Real.norm_eq_abs, hs] at h5 h6
      have h7 : (1 : ℝ) ≤ |(i.1.2 a : ℝ) - i'.1.2 a| := by exact_mod_cast Int.one_le_abs (sub_ne_zero.2 ha)
      have h8 := side_pos i.1
      have h9 : |side i.1 * ((i.1.2 a : ℝ) - i'.1.2 a)| < 2 * (ε * side i.1) := by
        rw [abs_lt] at h5 h6 ⊢
        constructor <;> linarith [h5.1, h5.2, h6.1, h6.2]
      rw [abs_mul, abs_of_pos h8] at h9
      nlinarith
    have hc : i.1 = i'.1 := Prod.ext hk hm
    have hj : i.2 ≠ i'.2 := fun hj => h (Prod.ext hc hj)
    have h3 := ((mem_box (side_pos _)).1 h1).1
    have h4 := ((mem_box (side_pos _)).1 h2).1
    rw [hs] at h4
    exact disjoint_left.1 (disjoint_win hA hj) h3 h4
  · exact key i' i hk p h2 h1

namespace Par
variable {K : NoiseKernel d} (P : Par K)

/-- the direction `e_{C,j}` -/
def e (i : Idx d) : WhiteNoiseIndex d := dir P.A P.ε (ctr i.1) (side i.1) i.2
/-- the field `g_{C,j}` -/
def g (i : Idx d) : Nrm.Test d := P.g' (ctr i.1) (side_pos i.1) i.2

/-- **All `e_{C,j}` are orthonormal.** -/
theorem orthonormal_e : Orthonormal ℝ P.e :=
  ⟨fun _ => norm_dir P.A_pos P.ε_pos (side_pos _), fun _ _ h => inner_dir_eq_zero P.A_pos (side_pos _) (side_pos _) (disjoint_box P.A_pos P.ε_lt h)⟩

theorem isBoxed_e (i : Idx d) : IsBoxed (P.e i) (side i.1 * P.A) (side i.1 * (3 / 2 * P.A)) (‖ctr i.1‖ + P.ε * side i.1) := isBoxed_dir P.A_pos (side_pos _) P.ε _ _

/-- `g` is the field of `e` -/
theorem g_eq_bump (i : Idx d) (x : Space d) : P.g i x = bump K (Ioi 0) (P.e i) x := rfl
/-- **`g` is the rescaled translate of one of two fixed functions.** -/
theorem g_apply (i : Idx d) (x : Space d) : P.g i x = prof K P.A P.ε i.2 ((side i.1)⁻¹ • (x - ctr i.1)) := P.g'_apply _ _ _ x
theorem g_nonneg (i : Idx d) (x : Space d) : 0 ≤ P.g i x := P.g'_nonneg _ _ _ x
theorem g_le (i : Idx d) (x : Space d) : P.g i x ≤ P.up := P.g'_le _ _ _ x
theorem le_g (i : Idx d) {x : Space d} (hx : x ∈ obox (ctr i.1) (4 * side i.1)) : P.lo ≤ P.g i x := P.le_g' _ _ _ hx
theorem g_eq_zero (i : Idx d) {x : Space d} (hx : x ∉ cbox (ctr i.1) (P.C * side i.1)) : P.g i x = 0 := P.g'_eq_zero _ _ _ hx

end Par

/-! ### Overlap and count -/

theorem card_int (y a : ℝ) (ha : 0 ≤ a) : ((Finset.Icc ⌈y - a⌉ ⌊y + a⌋).card : ℝ) ≤ 2 * a + 1 := by
  rw [Int.card_Icc]
  have h1 := Int.floor_le (y + a)
  have h2 := Int.le_ceil (y - a)
  have h3 : (((⌊y + a⌋ + 1 - ⌈y - a⌉).toNat : ℤ) : ℝ) = max (⌊y + a⌋ + 1 - ⌈y - a⌉ : ℝ) 0 := by rw [Int.toNat_eq_max]; push_cast; rfl
  calc (((⌊y + a⌋ + 1 - ⌈y - a⌉).toNat : ℕ) : ℝ) = max (⌊y + a⌋ + 1 - ⌈y - a⌉ : ℝ) 0 := by exact_mod_cast h3
    _ ≤ _ := max_le (by linarith) (by linarith)

/-- the integer vectors within `a` of `y` -/
def near (y : Fin d → ℝ) (a : ℝ) : Finset (Fin d → ℤ) := Fintype.piFinset fun i => Finset.Icc ⌈y i - a⌉ ⌊y i + a⌋

theorem mem_near {y : Fin d → ℝ} {a : ℝ} {m : Fin d → ℤ} : m ∈ near y a ↔ ∀ i, |y i - m i| ≤ a := by
  simp only [near, Fintype.mem_piFinset, Finset.mem_Icc, Int.ceil_le, Int.le_floor, abs_le]
  exact forall_congr' fun i => ⟨fun h => ⟨by linarith [h.2], by linarith [h.1]⟩, fun h => ⟨by linarith [h.2], by linarith [h.1]⟩⟩

theorem card_near (y : Fin d → ℝ) {a : ℝ} (ha : 0 ≤ a) : ((near y a).card : ℝ) ≤ (2 * a + 1) ^ d := by
  rw [near, Fintype.card_piFinset, Nat.cast_prod]
  refine (Finset.prod_le_prod₀ (fun _ _ => Nat.cast_nonneg _) fun i _ => card_int (y i) a ha).trans ?_
  simp

/-- **Overlap.** At most `2(N+1)(2a+1)^d` labels of depth `≤ N` have `x` in the cube `B_{a r}(z)`. -/
theorem overlap (J : Finset (Idx d)) {N : ℕ} (hJ : ∀ i ∈ J, i.1.1 ≤ N) {a : ℝ} (ha : 0 ≤ a) (x : Space d) [DecidablePred fun i : Idx d => x ∈ cbox (ctr i.1) (a * side i.1)] :
    ((J.filter fun i => x ∈ cbox (ctr i.1) (a * side i.1)).card : ℝ) ≤ 2 * (N + 1) * (2 * a + 1) ^ d := by
  classical
  let B : ℕ → Finset (Idx d) := fun k => ((near (fun i => x i / (2 : ℝ)⁻¹ ^ k - 1 / 2) a) ×ˢ (Finset.univ : Finset (Fin 2))).image fun q => ((k, q.1), q.2)
  have h1 : (J.filter fun i => x ∈ cbox (ctr i.1) (a * side i.1)) ⊆ (Finset.range (N + 1)).biUnion B := fun i hi => by
    obtain ⟨h2, h3⟩ := Finset.mem_filter.1 hi
    exact Finset.mem_biUnion.2 ⟨i.1.1, Finset.mem_range.2 (Nat.lt_succ_of_le (hJ i h2)), Finset.mem_image.2 ⟨(i.1.2, i.2), Finset.mem_product.2 ⟨mem_near.2 (mem_cbox_ctr.1 h3), Finset.mem_univ _⟩, rfl⟩⟩
  have h4 : ∀ k ∈ Finset.range (N + 1), ((B k).card : ℝ) ≤ 2 * (2 * a + 1) ^ d := fun k _ => by
    refine (Nat.cast_le.2 Finset.card_image_le).trans ?_
    rw [Finset.card_product, Nat.cast_mul, mul_comm]
    exact mul_le_mul_of_nonneg (by simp) (card_near _ ha) (by positivity) (by positivity)
  calc _ ≤ ((((Finset.range (N + 1)).biUnion B).card : ℕ) : ℝ) := Nat.cast_le.2 (Finset.card_le_card h1)
    _ ≤ ∑ k ∈ Finset.range (N + 1), ((B k).card : ℝ) := by exact_mod_cast Finset.card_biUnion_le
    _ ≤ ∑ _k ∈ Finset.range (N + 1), 2 * (2 * a + 1) ^ d := Finset.sum_le_sum h4
    _ = _ := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; push_cast; ring

/-- the cubes of depth `≤ N` which meet `F`; for bounded `F` this is a finite set (`mem_cubes`) -/
def cubes (F : Set (Space d)) (N : ℕ) : Finset (Cube d) := by
  classical exact if h : {c : Cube d | c.1 ≤ N ∧ (cub c ∩ F).Nonempty}.Finite then h.toFinset else ∅

theorem cubes_sub {F : Set (Space d)} {R : ℝ} (hF : F ⊆ cbox 0 R) {N : ℕ} {c : Cube d} (h1 : c.1 ≤ N) (h2 : (cub c ∩ F).Nonempty) :
    c ∈ (Finset.range (N + 1)).biUnion fun k => (near (fun _ : Fin d => -(1 / 2 : ℝ)) ((R + 1) * 2 ^ N)).image fun m => (k, m) := by
  classical
  obtain ⟨x, hx, hxF⟩ := h2
  refine Finset.mem_biUnion.2 ⟨c.1, Finset.mem_range.2 (Nat.lt_succ_of_le h1), Finset.mem_image.2 ⟨c.2, mem_near.2 fun i => ?_, rfl⟩⟩
  have h3 := hF hxF i
  rw [PiLp.zero_apply, sub_zero] at h3
  have h4 := (mem_cbox_ctr (a := 1 / 2)).1 (by have := hx; rwa [cub, div_eq_inv_mul, ← one_div] at this) i
  have h5 := side_pos c
  have h6 : (side c)⁻¹ ≤ 2 ^ N := by
    rw [side, inv_pow, inv_inv]; exact pow_le_pow_right₀ one_le_two h1
  have h7 : |x i / side c| ≤ R * 2 ^ N := by
    rw [abs_div, abs_of_pos h5, div_eq_mul_inv]
    exact mul_le_mul h3 h6 (inv_pos.2 h5).le ((abs_nonneg _).trans h3)
  have h8 : (1 : ℝ) ≤ 2 ^ N := one_le_pow₀ one_le_two
  calc |-(1 / 2) - (c.2 i : ℝ)| = |(x i / side c - 1 / 2 - c.2 i) - x i / side c| := by congr 1; ring
    _ ≤ 1 / 2 + R * 2 ^ N := (abs_sub _ _).trans (add_le_add h4 h7)
    _ ≤ _ := by linarith

theorem finite_cubes {F : Set (Space d)} {R : ℝ} (hF : F ⊆ cbox 0 R) (N : ℕ) : {c : Cube d | c.1 ≤ N ∧ (cub c ∩ F).Nonempty}.Finite := by
  classical
  exact (Finset.finite_toSet _).subset fun c hc => cubes_sub hF hc.1 hc.2

theorem mem_cubes {F : Set (Space d)} {R : ℝ} (hF : F ⊆ cbox 0 R) {N : ℕ} {c : Cube d} : c ∈ cubes F N ↔ c.1 ≤ N ∧ (cub c ∩ F).Nonempty := by
  rw [cubes, dite_eq_left (finite_cubes hF N), Set.Finite.mem_toFinset]; rfl

/-- **Count.** `≤ (N+1) (2(R+1)2^N + 1)^d` cubes of depth `≤ N` meet `F ⊆ B_R(0)`. -/
theorem card_cubes {F : Set (Space d)} {R : ℝ} (hR : 0 ≤ R) (hF : F ⊆ cbox 0 R) (N : ℕ) : ((cubes F N).card : ℝ) ≤ (N + 1) * (2 * ((R + 1) * 2 ^ N) + 1) ^ d := by
  classical
  have h1 : cubes F N ⊆ (Finset.range (N + 1)).biUnion fun k => (near (fun _ : Fin d => -(1 / 2 : ℝ)) ((R + 1) * 2 ^ N)).image fun m => (k, m) := fun c hc =>
    cubes_sub hF ((mem_cubes hF).1 hc).1 ((mem_cubes hF).1 hc).2
  calc _ ≤ ((((Finset.range (N + 1)).biUnion fun k => (near (fun _ : Fin d => -(1 / 2 : ℝ)) ((R + 1) * 2 ^ N)).image fun m => (k, m)).card : ℕ) : ℝ) := Nat.cast_le.2 (Finset.card_le_card h1)
    _ ≤ ∑ k ∈ Finset.range (N + 1), (((near (fun _ : Fin d => -(1 / 2 : ℝ)) ((R + 1) * 2 ^ N)).image fun m => (k, m)).card : ℝ) := by exact_mod_cast Finset.card_biUnion_le
    _ ≤ ∑ _k ∈ Finset.range (N + 1), (2 * ((R + 1) * 2 ^ N) + 1) ^ d := Finset.sum_le_sum fun k _ => (Nat.cast_le.2 Finset.card_image_le).trans (card_near _ (by positivity))
    _ = _ := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; push_cast; ring

end StrongConfluence.Res
