import MinkowskiContent.Cube.Defs

/-!
# Cube assembly (packet MA-6): the weights of the translation averages (blueprint A §A13.3)

Root `Q_L + z = cube z L`, averaging box `Z₀ = cube b η`, level-`n` side `r_n = L / m^n`. The weights

* `wn m L b η n x = r_n^d Σ_{κ ∈ D_n} 1_{Z₀}(x − r_n κ)`,
* `wlim L b η x = |{z ∈ Z₀ : x ∈ cube z L}|`

satisfy: `0 ≤ w_n, w ≤ 1` (for `L ≤ 1`), both vanish off `cube b (η + L)`, `w` is continuous, and
`|w_n(x) − w(x)| ≤ 2 d r_n` (`abs_wn_sub_wlim_le`; both are products of one-dimensional lattice counts / lengths, and a
lattice of mesh `r` meets an interval in `length/r ± 2` points).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped ENNReal NNReal

namespace MinkowskiContent.Cube

open HigherDimLFPP (Rd)
open MinkowskiContent.Endgame (cube)
open MinkowskiContent.Boundary (descIdx descCorner)

variable {d : ℕ}

/-! ## One-dimensional lattice counts -/

/-- `(y)⁺`. -/
theorem abs_max_zero_sub_le (a b : ℝ) : |max a 0 - max b 0| ≤ |a - b| := abs_max_sub_max_le_abs a b 0

/-- Lattice points `k < M` in `[A, B]`: `|#{k < M : A ≤ k ≤ B} − (min B M − max A 0)⁺| ≤ 2`. -/
theorem abs_card_sub_le (M : ℕ) (A B : ℝ) :
    |(((Finset.range M).filter fun k : ℕ => A ≤ k ∧ (k : ℝ) ≤ B).card : ℝ) - max (min B M - max A 0) 0| ≤ 2 := by
  rcases lt_or_ge B 0 with hB | hB
  · have h0 : ((Finset.range M).filter fun k : ℕ => A ≤ k ∧ (k : ℝ) ≤ B) = ∅ := by
      ext k; simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
      intro _ _ h; linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
    have : min B M - max A 0 < 0 := by
      have := le_max_right A 0; have := min_le_left B (M : ℝ); linarith
    rw [h0, Finset.card_empty, Nat.cast_zero, max_eq_right this.le]; norm_num
  have heq : ((Finset.range M).filter fun k : ℕ => A ≤ k ∧ (k : ℝ) ≤ B) =
      Finset.Ico ⌈A⌉₊ (min M (⌊B⌋₊ + 1)) := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico, Nat.ceil_le, lt_min_iff,
      Nat.lt_succ_iff, Nat.le_floor_iff hB]
    tauto
  rw [heq, Nat.card_Ico]
  -- real bounds on the endpoints
  have ha1 : max A 0 ≤ (⌈A⌉₊ : ℝ) := max_le (Nat.le_ceil A) (Nat.cast_nonneg _)
  have ha2 : (⌈A⌉₊ : ℝ) < max A 0 + 1 := by
    rcases le_or_gt A 0 with hA | hA
    · rw [Nat.ceil_eq_zero.2 hA, Nat.cast_zero]; have := le_max_right A 0; linarith
    · rw [max_eq_left hA.le]; exact Nat.ceil_lt_add_one hA.le
  have hb1 : min B M ≤ ((min M (⌊B⌋₊ + 1) : ℕ) : ℝ) := by
    rw [Nat.cast_min]
    refine le_min (min_le_right _ _) ?_
    push_cast; exact (min_le_left _ _).trans (Nat.lt_floor_add_one B).le
  have hb2 : ((min M (⌊B⌋₊ + 1) : ℕ) : ℝ) ≤ min B M + 1 := by
    rw [Nat.cast_min]
    push_cast
    rcases le_total B M with h | h
    · rw [min_eq_left h]; exact (min_le_right _ _).trans (by linarith [Nat.floor_le hB])
    · rw [min_eq_right h]; linarith [min_le_left (M : ℝ) ((⌊B⌋₊ : ℝ) + 1)]
  have hsub : ((min M (⌊B⌋₊ + 1) - ⌈A⌉₊ : ℕ) : ℝ) =
      max (((min M (⌊B⌋₊ + 1) : ℕ) : ℝ) - (⌈A⌉₊ : ℝ)) 0 := by
    rcases le_total ⌈A⌉₊ (min M (⌊B⌋₊ + 1)) with h | h
    · rw [Nat.cast_sub h, max_eq_left (by rw [sub_nonneg]; exact_mod_cast h)]
    · rw [Nat.sub_eq_zero_of_le h, Nat.cast_zero, max_eq_right (by rw [sub_nonpos]; exact_mod_cast h)]
  rw [hsub]
  refine (abs_max_sub_max_le_abs _ _ 0).trans ?_
  rw [abs_le]; constructor <;> linarith

/-- Scaled form: `|r #{k < M : α ≤ r k ≤ β} − (min β (r M) − max α 0)⁺| ≤ 2 r`. -/
theorem abs_mul_card_sub_le {r : ℝ} (hr : 0 < r) (M : ℕ) (α β : ℝ) :
    |r * (((Finset.range M).filter fun k : ℕ => α ≤ r * k ∧ r * k ≤ β).card : ℝ) -
      max (min β (r * M) - max α 0) 0| ≤ 2 * r := by
  have h := abs_card_sub_le M (α / r) (β / r)
  have e : ((Finset.range M).filter fun k : ℕ => α ≤ r * k ∧ r * k ≤ β) =
      ((Finset.range M).filter fun k : ℕ => α / r ≤ k ∧ (k : ℝ) ≤ β / r) := by
    refine Finset.filter_congr fun k _ => ?_
    rw [div_le_iff₀ hr, le_div_iff₀ hr, mul_comm (k : ℝ) r]
  rw [e]
  have e2 : max (min β (r * M) - max α 0) 0 = r * max (min (β / r) M - max (α / r) 0) 0 := by
    rw [mul_max_of_nonneg _ _ hr.le, mul_zero, mul_sub, mul_min_of_nonneg _ _ hr.le, mul_max_of_nonneg _ _ hr.le,
      mul_zero, mul_div_cancel₀ _ hr.ne', mul_div_cancel₀ _ hr.ne']
  rw [e2, ← mul_sub, abs_mul, abs_of_pos hr, mul_comm 2 r]
  exact mul_le_mul_of_nonneg_left h hr.le

/-! ## Products -/

theorem abs_prod_sub_prod_le {ι : Type*} (s : Finset ι) (f g : ι → ℝ) (hf0 : ∀ i ∈ s, 0 ≤ f i)
    (hf1 : ∀ i ∈ s, f i ≤ 1) (hg0 : ∀ i ∈ s, 0 ≤ g i) (hg1 : ∀ i ∈ s, g i ≤ 1) :
    |∏ i ∈ s, f i - ∏ i ∈ s, g i| ≤ ∑ i ∈ s, |f i - g i| := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha, Finset.sum_insert ha]
    have hs0 : 0 ≤ ∏ i ∈ s, g i := Finset.prod_nonneg fun i hi => hg0 i (Finset.mem_insert_of_mem hi)
    have hs1 : ∏ i ∈ s, g i ≤ 1 := Finset.prod_le_one₀ (fun i hi => hg0 i (Finset.mem_insert_of_mem hi))
      fun i hi => hg1 i (Finset.mem_insert_of_mem hi)
    have hfa0 := hf0 a (Finset.mem_insert_self a s)
    have hfa1 := hf1 a (Finset.mem_insert_self a s)
    have e : f a * ∏ i ∈ s, f i - g a * ∏ i ∈ s, g i =
        f a * (∏ i ∈ s, f i - ∏ i ∈ s, g i) + (f a - g a) * ∏ i ∈ s, g i := by ring
    rw [e]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_nonneg hfa0, abs_of_nonneg hs0]
    have ih' := ih (fun i hi => hf0 i (Finset.mem_insert_of_mem hi)) (fun i hi => hf1 i (Finset.mem_insert_of_mem hi))
      (fun i hi => hg0 i (Finset.mem_insert_of_mem hi)) (fun i hi => hg1 i (Finset.mem_insert_of_mem hi))
    have h1 : f a * |∏ i ∈ s, f i - ∏ i ∈ s, g i| ≤ ∑ i ∈ s, |f i - g i| :=
      (mul_le_of_le_one_left (abs_nonneg _) hfa1).trans ih'
    have h2 : |f a - g a| * ∏ i ∈ s, g i ≤ |f a - g a| := mul_le_of_le_one_right (abs_nonneg _) hs1
    linarith

/-! ## The weights -/

/-- The lattice point `r κ` of `ℝ^d`. -/
def latPt (r : ℝ) (κ : Fin d → ℕ) : Rd d := WithLp.toLp 2 fun i => r * κ i

/-- `w_n(x) = r_n^d Σ_{κ ∈ D_n} 1_{Z₀}(x − r_n κ)`, `r_n = L/m^n`, `Z₀ = cube b η`. -/
def wn (m : ℕ) (L : ℝ) (b : Fin d → ℝ) (η : ℝ) (n : ℕ) (x : Rd d) : ℝ :=
  (L / m ^ n) ^ d * ∑ κ ∈ descIdx d m n, (cube b η).indicator 1 (x - latPt (L / m ^ n) κ)

/-- `w(x) = |{z ∈ Z₀ : x ∈ cube z L}|` in product form. -/
def wlim (L : ℝ) (b : Fin d → ℝ) (η : ℝ) (x : Rd d) : ℝ :=
  ∏ i, max (min (b i + η) (x i) - max (b i) (x i - L)) 0

/-- One-dimensional factor of `w_n`. -/
def wnFactor (m : ℕ) (L : ℝ) (b η : ℝ) (n : ℕ) (y : ℝ) : ℝ :=
  L / m ^ n * (((Finset.range (m ^ n)).filter fun k : ℕ => y - b - η ≤ L / m ^ n * k ∧ L / m ^ n * k ≤ y - b).card : ℝ)

theorem indicator_cube_sub_latPt (b : Fin d → ℝ) (η r : ℝ) (x : Rd d) (κ : Fin d → ℕ) :
    (cube b η).indicator (1 : Rd d → ℝ) (x - latPt r κ) =
      ∏ i, if x i - b i - η ≤ r * κ i ∧ r * κ i ≤ x i - b i then (1 : ℝ) else 0 := by
  classical
  by_cases h : x - latPt r κ ∈ cube b η
  · rw [indicator_of_mem h, Pi.one_apply]
    symm
    refine Finset.prod_eq_one fun i _ => ?_
    have := h i
    simp only [latPt, PiLp.sub_apply] at this
    rw [ite_eq_left ⟨by linarith [this.2], by linarith [this.1]⟩]
  · rw [indicator_of_notMem h]
    symm
    obtain ⟨i, hi⟩ : ∃ i, ¬ (b i ≤ (x - latPt r κ) i ∧ (x - latPt r κ) i ≤ b i + η) := by
      by_contra hc; push Not at hc; exact h fun i => hc i
    refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
    simp only [latPt, PiLp.sub_apply] at hi
    rw [ite_eq_right]
    rintro ⟨h1, h2⟩; exact hi ⟨by linarith, by linarith⟩

theorem wn_eq_prod (m : ℕ) (L : ℝ) (b : Fin d → ℝ) (η : ℝ) (n : ℕ) (x : Rd d) :
    wn m L b η n x = ∏ i, wnFactor m L (b i) η n (x i) := by
  classical
  unfold wn wnFactor
  simp only [indicator_cube_sub_latPt]
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  congr 1
  have e : ∀ i : Fin d, ((((Finset.range (m ^ n)).filter fun k : ℕ =>
      x i - b i - η ≤ L / m ^ n * k ∧ L / m ^ n * k ≤ x i - b i).card : ℕ) : ℝ) =
      ∑ k ∈ Finset.range (m ^ n), if x i - b i - η ≤ L / m ^ n * k ∧ L / m ^ n * k ≤ x i - b i then (1 : ℝ) else 0 :=
    fun i => by rw [Finset.sum_boole]
  simp only [e]
  rw [Finset.prod_univ_sum]
  rfl

theorem wnFactor_nonneg (m : ℕ) {L : ℝ} (hL : 0 ≤ L) (b η : ℝ) (n : ℕ) (y : ℝ) : 0 ≤ wnFactor m L b η n y :=
  mul_nonneg (by positivity) (Nat.cast_nonneg _)

theorem wnFactor_le (m : ℕ) {L : ℝ} (hL : 0 ≤ L) (b η : ℝ) (n : ℕ) (y : ℝ) (hm : 0 < m) :
    wnFactor m L b η n y ≤ L := by
  unfold wnFactor
  have hc : (((Finset.range (m ^ n)).filter fun k : ℕ => y - b - η ≤ L / m ^ n * k ∧ L / m ^ n * k ≤ y - b).card : ℝ)
      ≤ (m : ℝ) ^ n := by
    have := Finset.card_filter_le (Finset.range (m ^ n)) fun k : ℕ => y - b - η ≤ L / m ^ n * k ∧ L / m ^ n * k ≤ y - b
    rw [Finset.card_range] at this; exact_mod_cast this
  have hmn : (0 : ℝ) < (m : ℝ) ^ n := by positivity
  calc L / m ^ n * _ ≤ L / m ^ n * (m : ℝ) ^ n := mul_le_mul_of_nonneg_left hc (by positivity)
    _ = L := div_mul_cancel₀ L hmn.ne'

theorem abs_wnFactor_sub_le {m : ℕ} (hm : 0 < m) {L : ℝ} (hL : 0 < L) (b η : ℝ) (n : ℕ)
    (y : ℝ) : |wnFactor m L b η n y - max (min (b + η) y - max b (y - L)) 0| ≤ 2 * (L / m ^ n) := by
  have hr : 0 < L / (m : ℝ) ^ n := by positivity
  have h := abs_mul_card_sub_le hr (m ^ n) (y - b - η) (y - b)
  have e : max (min (y - b) (L / m ^ n * ((m ^ n : ℕ) : ℝ)) - max (y - b - η) 0) 0 =
      max (min (b + η) y - max b (y - L)) 0 := by
    have e1 : L / (m : ℝ) ^ n * ((m ^ n : ℕ) : ℝ) = L := by
      push_cast; exact div_mul_cancel₀ L (by positivity)
    rw [e1]
    congr 1
    have k1 : min (y - b) L = (y - b) - max (y - b - L) 0 := by
      rcases le_total (y - b) L with h | h
      · rw [min_eq_left h, max_eq_right (by linarith)]; ring
      · rw [min_eq_right h, max_eq_left (by linarith)]; ring
    have k2 : max (y - b - η) 0 = (y - b) - min η (y - b) := by
      rcases le_total η (y - b) with h | h
      · rw [min_eq_left h, max_eq_left (by linarith)]
      · rw [min_eq_right h, max_eq_right (by linarith)]; ring
    have k3 : min (b + η) y = b + min η (y - b) := by
      rw [← min_add_add_left]; congr 1; ring
    have k4 : max b (y - L) = b + max 0 (y - b - L) := by
      rw [← max_add_add_left]; congr 1 <;> ring
    rw [k1, k2, k3, k4, max_comm 0]; ring
  unfold wnFactor
  rw [← e]
  convert h using 3

/-- `|w_n(x) − w(x)| ≤ 2 d r_n` (`L ≤ 1`). -/
theorem abs_wn_sub_wlim_le {m : ℕ} (hm : 0 < m) {L : ℝ} (hL : 0 < L) (hL1 : L ≤ 1) (b : Fin d → ℝ) (η : ℝ)
    (n : ℕ) (x : Rd d) : |wn m L b η n x - wlim L b η x| ≤ d * (2 * (L / m ^ n)) := by
  rw [wn_eq_prod, wlim]
  have hlen : ∀ i, max (min (b i + η) (x i) - max (b i) (x i - L)) 0 ≤ 1 := fun i => by
    refine max_le ?_ zero_le_one
    have := min_le_right (b i + η) (x i); have := le_max_right (b i) (x i - L); linarith
  refine (abs_prod_sub_prod_le _ _ _ (fun i _ => wnFactor_nonneg m hL.le _ _ _ _)
    (fun i _ => (wnFactor_le m hL.le _ _ _ _ hm).trans hL1) (fun i _ => le_max_right _ _) (fun i _ => hlen i)).trans ?_
  calc ∑ i, |wnFactor m L (b i) η n (x i) - max (min (b i + η) (x i) - max (b i) (x i - L)) 0|
      ≤ ∑ _i : Fin d, 2 * (L / m ^ n) := Finset.sum_le_sum fun i _ => abs_wnFactor_sub_le hm hL _ η n _
    _ = d * (2 * (L / m ^ n)) := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

theorem wn_nonneg (m : ℕ) {L : ℝ} (hL : 0 ≤ L) (b : Fin d → ℝ) (η : ℝ) (n : ℕ) (x : Rd d) : 0 ≤ wn m L b η n x := by
  rw [wn_eq_prod]; exact Finset.prod_nonneg fun i _ => wnFactor_nonneg m hL _ _ _ _

theorem wn_le_one {m : ℕ} (hm : 0 < m) {L : ℝ} (hL : 0 ≤ L) (hL1 : L ≤ 1) (b : Fin d → ℝ) (η : ℝ) (n : ℕ)
    (x : Rd d) : wn m L b η n x ≤ 1 := by
  rw [wn_eq_prod]
  exact Finset.prod_le_one₀ (fun i _ => wnFactor_nonneg m hL _ _ _ _) fun i _ => (wnFactor_le m hL _ _ _ _ hm).trans hL1

theorem wlim_nonneg (L : ℝ) (b : Fin d → ℝ) (η : ℝ) (x : Rd d) : 0 ≤ wlim L b η x :=
  Finset.prod_nonneg fun _ _ => le_max_right _ _

theorem wlim_le_one (L : ℝ) (b : Fin d → ℝ) {η : ℝ} (hη : η ≤ 1) (x : Rd d) : wlim L b η x ≤ 1 :=
  Finset.prod_le_one₀ (fun _ _ => le_max_right _ _) fun i _ => max_le (by
    have := min_le_left (b i + η) (x i); have := le_max_left (b i) (x i - L); linarith) zero_le_one

theorem continuous_wlim (L : ℝ) (b : Fin d → ℝ) (η : ℝ) : Continuous (wlim (d := d) L b η) := by
  unfold wlim
  refine continuous_finsetProd _ fun i _ => ?_
  have hc : Continuous fun x : Rd d => x i := (PiLp.continuous_apply 2 _ i)
  exact ((continuous_const.min hc).sub (continuous_const.max (hc.sub continuous_const))).max continuous_const

theorem wlim_eq_zero {L : ℝ} {b : Fin d → ℝ} {η : ℝ} {x : Rd d} (hx : x ∉ cube b (η + L)) : wlim L b η x = 0 := by
  obtain ⟨i, hi⟩ : ∃ i, ¬ (b i ≤ x i ∧ x i ≤ b i + (η + L)) := by
    by_contra hc; push Not at hc; exact hx fun i => hc i
  refine Finset.prod_eq_zero (Finset.mem_univ i) (max_eq_right ?_)
  by_cases h : b i ≤ x i
  · have : b i + (η + L) < x i := by by_contra h'; exact hi ⟨h, not_lt.1 h'⟩
    have := min_le_left (b i + η) (x i); have := le_max_right (b i) (x i - L); linarith
  · have := min_le_right (b i + η) (x i); have := le_max_left (b i) (x i - L); linarith

theorem wn_eq_zero {m : ℕ} {L : ℝ} (hL : 0 ≤ L) {b : Fin d → ℝ} {η : ℝ} (n : ℕ) {x : Rd d}
    (hx : x ∉ cube b (η + L)) (hm : 0 < m) : wn m L b η n x = 0 := by
  unfold wn
  refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun κ hκ => indicator_of_notMem (fun h => hx fun i => ?_) _)
  have h1 := h i
  have hk : (κ i : ℝ) + 1 ≤ (m : ℝ) ^ n := by
    have := (Fintype.mem_piFinset.1 hκ) i
    rw [Finset.mem_range] at this
    exact_mod_cast this
  have hr : 0 ≤ L / (m : ℝ) ^ n * κ i := by positivity
  have hr2 : L / (m : ℝ) ^ n * κ i ≤ L := by
    have hmn : (0 : ℝ) < (m : ℝ) ^ n := by positivity
    rw [div_mul_eq_mul_div, div_le_iff₀ hmn]
    nlinarith
  simp only [latPt, PiLp.sub_apply] at h1
  constructor <;> linarith

theorem measurable_wn (m : ℕ) (L : ℝ) (b : Fin d → ℝ) (η : ℝ) (n : ℕ) : Measurable (wn m L b η n) := by
  unfold wn
  refine Measurable.const_mul (Finset.measurable_sum _ fun κ _ => ?_) _
  exact (measurable_one.indicator (Scale.isCompact_cube b η).isClosed.measurableSet).comp
    (measurable_id.sub_const _)

end MinkowskiContent.Cube
