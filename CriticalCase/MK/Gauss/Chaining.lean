import HigherDimLFPP.Frozen.Rd
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Order.Interval.Finset.Defs
import Mathlib.Topology.Instances.ENNReal.Lemmas

/-!
# OT (MK (6.2)): dyadic nets inside a compact set and the pathwise chaining inequality

Packet OT of `planning/PACKETS-MK.md`; graph node `MK:eq6.2#chaining-decomposition` (MK l. 584–588).

For a set `V ⊆ ℝ^d` and a base point `z₀ ∈ V` the level-`n` dyadic net consists of one representative `rep V z₀ n κ ∈ V`
of every dyadic cell `κ ∈ ℤ^d` of side `2^{-n}` that meets `V` (`keysF V n`, the cells; `dyKey n z`, the cell of `z`).
The level-`m` chaining pairs (`lvlPairs`) are
* `m = 0`: (representative at level 0, base point);
* `m + 1`: (representative of a level-`(m + 1)` cell `κ`, representative of the level-`m` cell of `rep κ`) — one
  pair per cell (the parent pair), at distance `≤ √d 2^{-m}`.

For a bounded `V ⊆ closedBall 0 R`:
* `card_lvlPairs_le`: there are at most `((2R + 3) 2^m)^d` pairs at level `m` (the source's `O(2^{dm})` increments);
* `lvlPairs_dist_le`: both points of a pair lie in `V`, at distance `≤ (2R + 3√d) 2^{-m}`;
* `abs_sub_le_sum_lvlMax`, `ofReal_exp_abs_sub_le_iSup` (**pathwise chaining**): for `g` continuous on `V` and `z ∈ V`,
  `|g z − g z₀| ≤ Σ_m M_m`, `M_m = lvlMax (g ∘ ptOf V z₀) (lvlPairs V z₀ m)` the largest increment at level `m`;
  stated in the exponential form `e^{λ|g z − g z₀|} ≤ ⨆_N e^{λ Σ_{m ≤ N} M_m}` consumed by the comparison.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open Set Filter Topology Metric
open scoped ENNReal NNReal

open HigherDimLFPP (Rd)

namespace CriticalCase.MK.Gauss

variable {d : ℕ}

/-- Labels of chaining points: `none` is the base point, `some (n, κ)` the representative of the level-`n` cell `κ`. -/
abbrev Lab (d : ℕ) : Type := Option (ℕ × (Fin d → ℤ))

/-- The level-`n` dyadic cell of `z`: `κ_l = ⌊2^n z_l⌋`. -/
def dyKey (n : ℕ) (z : Rd d) : Fin d → ℤ := fun l => ⌊(2 : ℝ) ^ n * z l⌋

open Classical in
/-- The level-`n` cells meeting `V` (a finite set when `V` is bounded). -/
def keysF (V : Set (Rd d)) (n : ℕ) : Finset (Fin d → ℤ) :=
  if h : (dyKey n '' V).Finite then h.toFinset else ∅

open Classical in
/-- A representative in `V` of the level-`n` cell `κ` (the base point if the cell misses `V`). -/
def rep (V : Set (Rd d)) (z₀ : Rd d) (n : ℕ) (κ : Fin d → ℤ) : Rd d :=
  if h : ∃ z ∈ V, dyKey n z = κ then h.choose else z₀

/-- The chaining point with a given label. -/
def ptOf (V : Set (Rd d)) (z₀ : Rd d) : Lab d → Rd d
  | none => z₀
  | some p => rep V z₀ p.1 p.2

/-- The level-`m` chaining pairs (labels): (cell, base point) at level 0; (cell, parent cell) at level `m + 1`. -/
def lvlPairs (V : Set (Rd d)) (z₀ : Rd d) : ℕ → Finset (Lab d × Lab d)
  | 0 => (keysF V 0).image fun κ => (some (0, κ), none)
  | m + 1 => (keysF V (m + 1)).image fun κ => (some (m + 1, κ), some (m, dyKey m (rep V z₀ (m + 1) κ)))

/-- The largest increment `max_{e ∈ E} |u e.1 − u e.2|` of a function of labels over a finite set of pairs. -/
def lvlMax (u : Lab d → ℝ) (E : Finset (Lab d × Lab d)) : ℝ :=
  ((E.sup fun e => ‖u e.1 - u e.2‖₊ : ℝ≥0) : ℝ)

theorem lvlMax_nonneg (u : Lab d → ℝ) (E : Finset (Lab d × Lab d)) : 0 ≤ lvlMax u E := NNReal.coe_nonneg _

theorem abs_sub_le_lvlMax (u : Lab d → ℝ) {E : Finset (Lab d × Lab d)} {e : Lab d × Lab d} (he : e ∈ E) :
    |u e.1 - u e.2| ≤ lvlMax u E := by
  have h := Finset.le_sup (f := fun e : Lab d × Lab d => ‖u e.1 - u e.2‖₊) he
  have h' : ((‖u e.1 - u e.2‖₊ : ℝ≥0) : ℝ) ≤ lvlMax u E := by
    unfold lvlMax
    exact_mod_cast h
  simpa [coe_nnnorm, Real.norm_eq_abs] using h'

/-- The maximum is attained on a nonempty set of pairs. -/
theorem exists_lvlMax_eq (u : Lab d → ℝ) {E : Finset (Lab d × Lab d)} (hE : E.Nonempty) :
    ∃ e ∈ E, lvlMax u E = |u e.1 - u e.2| := by
  obtain ⟨e, he, h⟩ := Finset.exists_mem_eq_sup E hE fun e : Lab d × Lab d => ‖u e.1 - u e.2‖₊
  refine ⟨e, he, ?_⟩
  unfold lvlMax
  rw [h, coe_nnnorm, Real.norm_eq_abs]

/-! ### Cells and representatives -/

theorem rep_mem {V : Set (Rd d)} {z₀ : Rd d} (hz₀ : z₀ ∈ V) (n : ℕ) (κ : Fin d → ℤ) : rep V z₀ n κ ∈ V := by
  unfold rep
  split_ifs with h
  · exact h.choose_spec.1
  · exact hz₀

theorem ptOf_mem {V : Set (Rd d)} {z₀ : Rd d} (hz₀ : z₀ ∈ V) (o : Lab d) : ptOf V z₀ o ∈ V := by
  cases o with
  | none => exact hz₀
  | some p => exact rep_mem hz₀ p.1 p.2

theorem dyKey_rep {V : Set (Rd d)} {z₀ : Rd d} {n : ℕ} {z : Rd d} (hz : z ∈ V) :
    dyKey n (rep V z₀ n (dyKey n z)) = dyKey n z := by
  have h : ∃ w ∈ V, dyKey n w = dyKey n z := ⟨z, hz, rfl⟩
  unfold rep
  split_ifs
  exact h.choose_spec.2

/-- Points in the same level-`n` cell are at distance `≤ √d 2^{-n}`. -/
theorem dist_le_of_dyKey_eq {n : ℕ} {z w : Rd d} (h : dyKey n z = dyKey n w) : dist z w ≤ √(d : ℝ) / 2 ^ n := by
  have h2 : (0 : ℝ) < 2 ^ n := by positivity
  have hcoord : ∀ l : Fin d, dist (z.ofLp l) (w.ofLp l) ^ 2 ≤ (1 / 2 ^ n) ^ 2 := by
    intro l
    have hl : ⌊(2 : ℝ) ^ n * z l⌋ = ⌊(2 : ℝ) ^ n * w l⌋ := congrFun h l
    have h1 := Int.abs_sub_lt_one_of_floor_eq_floor hl
    rw [← mul_sub, abs_mul, abs_of_pos h2] at h1
    have h3 : |z l - w l| < 1 / 2 ^ n := by
      rw [lt_div_iff₀ h2]
      linarith
    rw [Real.dist_eq]
    exact pow_le_pow_left₀ (abs_nonneg _) h3.le 2
  rw [EuclideanSpace.dist_eq]
  calc √(∑ l, dist (z.ofLp l) (w.ofLp l) ^ 2) ≤ √(∑ _l : Fin d, (1 / 2 ^ n : ℝ) ^ 2) :=
        Real.sqrt_le_sqrt (Finset.sum_le_sum fun l _ => hcoord l)
    _ = √(d : ℝ) / 2 ^ n := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Real.sqrt_mul (Nat.cast_nonneg _),
          Real.sqrt_sq (by positivity)]
        ring

theorem dist_rep_dyKey_le {V : Set (Rd d)} {z₀ : Rd d} {n : ℕ} {z : Rd d} (hz : z ∈ V) :
    dist (rep V z₀ n (dyKey n z)) z ≤ √(d : ℝ) / 2 ^ n :=
  dist_le_of_dyKey_eq (dyKey_rep hz)

/-- Coordinates of the cell of a point of `closedBall 0 R` lie in `[-⌈2^n R⌉, ⌈2^n R⌉]`. -/
theorem dyKey_mem_box {R : ℝ} {n : ℕ} {z : Rd d} (hz : z ∈ closedBall (0 : Rd d) R) (l : Fin d) :
    dyKey n z l ∈ Finset.Icc (-(⌈(2 : ℝ) ^ n * R⌉₊ : ℤ)) ⌈(2 : ℝ) ^ n * R⌉₊ := by
  have hzR : ‖z‖ ≤ R := by simpa using hz
  have hl : |z l| ≤ R := by
    have := PiLp.norm_apply_le z l
    rw [Real.norm_eq_abs] at this
    exact this.trans hzR
  have h2 : (0 : ℝ) < 2 ^ n := by positivity
  have hup : (2 : ℝ) ^ n * z l ≤ 2 ^ n * R := mul_le_mul_of_nonneg_left (le_of_abs_le hl) h2.le
  have hlo : -(2 ^ n * R) ≤ (2 : ℝ) ^ n * z l := by
    have := neg_abs_le (z l)
    nlinarith
  have hc : (2 : ℝ) ^ n * R ≤ (⌈(2 : ℝ) ^ n * R⌉₊ : ℝ) := Nat.le_ceil _
  rw [Finset.mem_Icc]
  unfold dyKey
  constructor
  · rw [Int.le_floor]
    push_cast
    linarith
  · rw [Int.floor_le_iff]
    push_cast
    linarith

theorem finite_dyKey_image {V : Set (Rd d)} (hV : Bornology.IsBounded V) (n : ℕ) : (dyKey n '' V).Finite := by
  obtain ⟨R, hR⟩ := hV.subset_closedBall 0
  refine (Fintype.piFinset fun _ : Fin d => Finset.Icc (-(⌈(2 : ℝ) ^ n * R⌉₊ : ℤ)) ⌈(2 : ℝ) ^ n * R⌉₊).finite_toSet.subset ?_
  rintro κ ⟨z, hz, rfl⟩
  rw [Finset.mem_coe, Fintype.mem_piFinset]
  exact fun l => dyKey_mem_box (n := n) (hR hz) l

theorem mem_keysF {V : Set (Rd d)} (hV : Bornology.IsBounded V) {n : ℕ} {κ : Fin d → ℤ} :
    κ ∈ keysF V n ↔ κ ∈ dyKey n '' V := by
  unfold keysF
  split_ifs with h
  · rw [Set.Finite.mem_toFinset]
  · exact absurd (finite_dyKey_image hV n) h

theorem dyKey_mem_keysF {V : Set (Rd d)} (hV : Bornology.IsBounded V) {n : ℕ} {z : Rd d} (hz : z ∈ V) :
    dyKey n z ∈ keysF V n :=
  (mem_keysF hV).2 ⟨z, hz, rfl⟩

/-- At most `((2R + 3) 2^n)^d` cells of level `n` meet `V ⊆ closedBall 0 R`. -/
theorem card_keysF_le {V : Set (Rd d)} {R : ℝ} (hR0 : 0 ≤ R) (hVR : V ⊆ closedBall (0 : Rd d) R) (n : ℕ) :
    ((keysF V n).card : ℝ) ≤ ((2 * R + 3) * 2 ^ n) ^ d := by
  classical
  have hV : Bornology.IsBounded V := isBounded_closedBall.subset hVR
  set N : ℕ := ⌈(2 : ℝ) ^ n * R⌉₊ with hN
  have hsub : keysF V n ⊆ Fintype.piFinset fun _ : Fin d => Finset.Icc (-(N : ℤ)) N := by
    intro κ hκ
    obtain ⟨z, hz, rfl⟩ := (mem_keysF hV).1 hκ
    rw [Fintype.mem_piFinset]
    exact fun l => dyKey_mem_box (hVR hz) l
  have hcard := Finset.card_le_card hsub
  rw [Fintype.card_piFinset] at hcard
  have hIcc : (Finset.Icc (-(N : ℤ)) N).card = 2 * N + 1 := by
    rw [Int.card_Icc]
    omega
  simp only [hIcc, Finset.prod_const, Finset.card_univ, Fintype.card_fin] at hcard
  have h2 : (1 : ℝ) ≤ 2 ^ n := one_le_pow₀ (by norm_num)
  have hNle : (N : ℝ) ≤ 2 ^ n * R + 1 := (Nat.ceil_lt_add_one (by positivity)).le
  calc ((keysF V n).card : ℝ) ≤ ((2 * N + 1 : ℕ) : ℝ) ^ d := by exact_mod_cast hcard
    _ ≤ ((2 * R + 3) * 2 ^ n) ^ d := by
        refine pow_le_pow_left₀ (by positivity) ?_ d
        push_cast
        nlinarith

/-! ### Chaining pairs -/

theorem pair_zero_mem {V : Set (Rd d)} (z₀ : Rd d) {κ : Fin d → ℤ} (hκ : κ ∈ keysF V 0) :
    ((some (0, κ), none) : Lab d × Lab d) ∈ lvlPairs V z₀ 0 := by
  unfold lvlPairs
  exact Finset.mem_image.2 ⟨κ, hκ, rfl⟩

theorem pair_succ_mem {V : Set (Rd d)} (z₀ : Rd d) {m : ℕ} {κ : Fin d → ℤ} (hκ : κ ∈ keysF V (m + 1)) :
    ((some (m + 1, κ), some (m, dyKey m (rep V z₀ (m + 1) κ))) : Lab d × Lab d) ∈ lvlPairs V z₀ (m + 1) := by
  unfold lvlPairs
  exact Finset.mem_image.2 ⟨κ, hκ, rfl⟩

/-- The parent of a cell meeting `V` meets `V`. -/
theorem parent_mem_keysF {V : Set (Rd d)} (hV : Bornology.IsBounded V) {z₀ : Rd d} (hz₀ : z₀ ∈ V) (m : ℕ)
    (κ : Fin d → ℤ) : dyKey m (rep V z₀ (m + 1) κ) ∈ keysF V m :=
  dyKey_mem_keysF hV (rep_mem hz₀ (m + 1) κ)

theorem lvlPairs_nonempty {V : Set (Rd d)} (hV : Bornology.IsBounded V) {z₀ : Rd d} (hz₀ : z₀ ∈ V) (m : ℕ) :
    (lvlPairs V z₀ m).Nonempty := by
  cases m with
  | zero => exact ⟨_, pair_zero_mem z₀ (dyKey_mem_keysF hV hz₀)⟩
  | succ m => exact ⟨_, pair_succ_mem z₀ (dyKey_mem_keysF hV hz₀)⟩

/-- At most `((2R + 3) 2^m)^d` pairs at level `m`. -/
theorem card_lvlPairs_le {V : Set (Rd d)} {R : ℝ} (hR0 : 0 ≤ R) (hVR : V ⊆ closedBall (0 : Rd d) R) (z₀ : Rd d)
    (m : ℕ) : ((lvlPairs V z₀ m).card : ℝ) ≤ ((2 * R + 3) * 2 ^ m) ^ d := by
  cases m with
  | zero =>
    unfold lvlPairs
    exact (Nat.cast_le.2 Finset.card_image_le).trans (card_keysF_le hR0 hVR 0)
  | succ m =>
    unfold lvlPairs
    exact (Nat.cast_le.2 Finset.card_image_le).trans (card_keysF_le hR0 hVR (m + 1))

/-- Both points of a level-`m` pair lie in `V`, at distance `≤ (2R + 3√d) 2^{-m}`. -/
theorem lvlPairs_dist_le {V : Set (Rd d)} {R : ℝ} (hVR : V ⊆ closedBall (0 : Rd d) R) {z₀ : Rd d} (hz₀ : z₀ ∈ V)
    {m : ℕ} {e : Lab d × Lab d} (he : e ∈ lvlPairs V z₀ m) :
    ptOf V z₀ e.1 ∈ V ∧ ptOf V z₀ e.2 ∈ V ∧ dist (ptOf V z₀ e.1) (ptOf V z₀ e.2) ≤ (2 * R + 3 * √(d : ℝ)) / 2 ^ m := by
  refine ⟨ptOf_mem hz₀ _, ptOf_mem hz₀ _, ?_⟩
  have hsd : 0 ≤ √(d : ℝ) := Real.sqrt_nonneg _
  have hR : 0 ≤ R := by
    have := hVR hz₀
    rw [mem_closedBall_zero_iff] at this
    exact (norm_nonneg _).trans this
  cases m with
  | zero =>
    unfold lvlPairs at he
    obtain ⟨κ, -, rfl⟩ := Finset.mem_image.1 he
    have h1 := hVR (rep_mem hz₀ 0 κ)
    have h2 := hVR hz₀
    rw [mem_closedBall_zero_iff] at h1 h2
    simp only [ptOf, pow_zero, div_one]
    calc dist (rep V z₀ 0 κ) z₀ ≤ ‖rep V z₀ 0 κ‖ + ‖z₀‖ := dist_le_norm_add_norm _ _
      _ ≤ 2 * R + 3 * √(d : ℝ) := by linarith
  | succ m =>
    unfold lvlPairs at he
    obtain ⟨κ, -, rfl⟩ := Finset.mem_image.1 he
    simp only [ptOf]
    have h1 := dist_rep_dyKey_le (z₀ := z₀) (n := m) (rep_mem hz₀ (m + 1) κ)
    rw [dist_comm] at h1
    calc dist (rep V z₀ (m + 1) κ) (rep V z₀ m (dyKey m (rep V z₀ (m + 1) κ))) ≤ √(d : ℝ) / 2 ^ m := h1
      _ = 2 * √(d : ℝ) / 2 ^ (m + 1) := by rw [pow_succ]; field_simp
      _ ≤ (2 * R + 3 * √(d : ℝ)) / 2 ^ (m + 1) := by gcongr; linarith

/-! ### Pathwise chaining -/

/-- **Telescoping along the parent chain**: for a level-`N` cell `κ` meeting `V`,
`|g(rep κ) − g(z₀)| ≤ Σ_{m ≤ N} M_m` (`M_m` the largest level-`m` increment). -/
theorem abs_sub_le_sum_lvlMax {V : Set (Rd d)} (hV : Bornology.IsBounded V) {z₀ : Rd d} (hz₀ : z₀ ∈ V)
    (g : Rd d → ℝ) (N : ℕ) : ∀ κ ∈ keysF V N, |g (rep V z₀ N κ) - g z₀| ≤
      ∑ m ∈ Finset.range (N + 1), lvlMax (fun o => g (ptOf V z₀ o)) (lvlPairs V z₀ m) := by
  induction N with
  | zero =>
    intro κ hκ
    rw [Finset.sum_range_one]
    exact abs_sub_le_lvlMax (fun o => g (ptOf V z₀ o)) (pair_zero_mem z₀ hκ)
  | succ N ih =>
    intro κ hκ
    rw [Finset.sum_range_succ]
    have h1 : |g (rep V z₀ (N + 1) κ) - g (rep V z₀ N (dyKey N (rep V z₀ (N + 1) κ)))| ≤
        lvlMax (fun o => g (ptOf V z₀ o)) (lvlPairs V z₀ (N + 1)) :=
      abs_sub_le_lvlMax (fun o => g (ptOf V z₀ o)) (pair_succ_mem z₀ hκ)
    have h2 := ih _ (parent_mem_keysF hV hz₀ N κ)
    calc |g (rep V z₀ (N + 1) κ) - g z₀|
        ≤ |g (rep V z₀ (N + 1) κ) - g (rep V z₀ N (dyKey N (rep V z₀ (N + 1) κ)))| +
            |g (rep V z₀ N (dyKey N (rep V z₀ (N + 1) κ))) - g z₀| := abs_sub_le _ _ _
      _ ≤ _ := by linarith

/-- The dyadic chain of `z ∈ V` converges to `z` inside `V`. -/
theorem tendsto_rep_dyKey {V : Set (Rd d)} {z₀ : Rd d} (hz₀ : z₀ ∈ V) {z : Rd d} (hz : z ∈ V) :
    Tendsto (fun N => rep V z₀ N (dyKey N z)) atTop (𝓝[V] z) := by
  refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun N => rep_mem hz₀ N _⟩
  rw [tendsto_iff_dist_tendsto_zero]
  have hlim : Tendsto (fun N : ℕ => √(d : ℝ) / 2 ^ N) atTop (𝓝 0) := by
    have := (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)).const_mul
      (√(d : ℝ))
    rw [mul_zero] at this
    refine this.congr fun N => ?_
    rw [one_div_pow]
    ring
  exact squeeze_zero (fun N => dist_nonneg) (fun N => dist_rep_dyKey_le hz) hlim

/-- **Pathwise chaining** (node `MK:eq6.2#chaining-decomposition`): for `g` continuous on a bounded `V`, `z₀, z ∈ V` and
`λ ≥ 0`, `e^{λ|g z − g z₀|} ≤ ⨆_N e^{λ Σ_{m ≤ N} M_m}` with `M_m` the largest level-`m` increment. -/
theorem ofReal_exp_abs_sub_le_iSup {V : Set (Rd d)} (hV : Bornology.IsBounded V) {z₀ : Rd d} (hz₀ : z₀ ∈ V)
    {g : Rd d → ℝ} (hg : ContinuousOn g V) {z : Rd d} (hz : z ∈ V) {lam : ℝ} (hlam : 0 ≤ lam) :
    ENNReal.ofReal (Real.exp (lam * |g z - g z₀|)) ≤
      ⨆ N : ℕ, ENNReal.ofReal (Real.exp (lam * ∑ m ∈ Finset.range (N + 1),
        lvlMax (fun o => g (ptOf V z₀ o)) (lvlPairs V z₀ m))) := by
  have hcont : Tendsto (fun N => g (rep V z₀ N (dyKey N z))) atTop (𝓝 (g z)) :=
    (hg z hz).tendsto.comp (tendsto_rep_dyKey hz₀ hz)
  have hF : Continuous fun y : ℝ => ENNReal.ofReal (Real.exp (lam * |y - g z₀|)) :=
    ENNReal.continuous_ofReal.comp (by fun_prop)
  refine le_of_tendsto' ((hF.tendsto _).comp hcont) fun N => ?_
  refine le_iSup_of_le N (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_))
  exact mul_le_mul_of_nonneg_left (abs_sub_le_sum_lvlMax hV hz₀ g N _ (dyKey_mem_keysF hV hz)) hlam

/-- `Π_{i ∈ s} ⨆_N a_i(N) ≤ ⨆_N Π_{i ∈ s} a_i(N)` for monotone sequences in `ℝ≥0∞`. -/
theorem prod_iSup_le_iSup_prod {ι : Type*} (s : Finset ι) {a : ι → ℕ → ℝ≥0∞} (ha : ∀ i, Monotone (a i)) :
    ∏ i ∈ s, ⨆ N, a i N ≤ ⨆ N, ∏ i ∈ s, a i N := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s hj ih =>
    rw [Finset.prod_insert hj]
    calc (⨆ N, a j N) * ∏ i ∈ s, ⨆ N, a i N ≤ (⨆ N, a j N) * ⨆ N, ∏ i ∈ s, a i N := by gcongr
      _ = ⨆ N, ⨆ M, a j N * ∏ i ∈ s, a i M := by
          rw [ENNReal.iSup_mul]
          exact iSup_congr fun N => ENNReal.mul_iSup _ _
      _ ≤ ⨆ N, ∏ i ∈ insert j s, a i N := by
          refine iSup₂_le fun N M => le_iSup_of_le (max N M) ?_
          rw [Finset.prod_insert hj]
          exact mul_le_mul' (ha j (le_max_left N M))
            (Finset.prod_le_prod fun i _ => ha i (le_max_right N M))

end CriticalCase.MK.Gauss
