import MinkowskiContent.Endgame.Defs
import HigherDimLFPP.Exist.Discretize
import HigherDimLQGMetric.DGZ.Functionals

/-!
# Coordinate boxes, margins and dyadic sub-boxes (blueprint A §A5; packet MA-4)

Source: [MC] §5 (Lemma 5.1: "a fixed finite connected union of compact coordinate rectangles", faces, "the level-`n`
grid of a face", "fixed-ratio neighborhoods", "the full dyadic tree" of a face). Blueprint `blueprint/A.md` §A5.1, §A5.3.

Deterministic geometry only:

* `box a ℓ = Π_i [a_i, a_i + ℓ_i]` (a coordinate rectangle; a side `ℓ_i = 0` is a flat direction) and its open
  margin-`R` neighbourhood `nbhd a ℓ R = Π_i (a_i − R, a_i + ℓ_i + R)`; `boxDim ℓ` = number of non-flat directions
  (`k` of a `k`-rectangle);
* the generation-`n` dyadic sub-boxes `box (subCorner a ℓ n m) (subSide ℓ n)`, indexed by `m ∈ subIdx ℓ n` (`m_i < 2^n` in
  non-flat directions, `m_i = 0` in flat ones; `#subIdx ℓ n = 2^{n·boxDim ℓ}`), their corners `rpt (subCorner a ℓ n m)`
  (the level-`n` grid), and the index `idx a ℓ n x` of a sub-box containing a point `x` (consistent along generations:
  `idx (n+1) / 2 = idx n`);
* images of boxes and neighbourhoods under `x ↦ r x + z`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open Set Filter Topology Metric
open scoped ENNReal

namespace MinkowskiContent.Boundary

open HigherDimLFPP (Rd)

variable {d : ℕ}

/-! ## Definitions -/

/-- The closed coordinate box `Π_i [a_i, a_i + ℓ_i]` (`ℓ_i = 0`: flat direction). -/
def box (a ℓ : Fin d → ℝ) : Set (Rd d) := {x | ∀ i, a i ≤ x i ∧ x i ≤ a i + ℓ i}

/-- The open margin-`R` neighbourhood `Π_i (a_i − R, a_i + ℓ_i + R)` of `box a ℓ`. -/
def nbhd (a ℓ : Fin d → ℝ) (R : ℝ) : Set (Rd d) := {x | ∀ i, a i - R < x i ∧ x i < a i + ℓ i + R}

/-- The number of non-flat directions of a side vector (`k` for a `k`-rectangle). -/
def boxDim (ℓ : Fin d → ℝ) : ℕ := (Finset.univ.filter fun i => ℓ i ≠ 0).card

/-- The point of `ℝ^d` with coordinates `a`. -/
def rpt (a : Fin d → ℝ) : Rd d := WithLp.toLp 2 a

/-- Indices of the generation-`n` dyadic sub-boxes of a box with sides `ℓ`. -/
def subIdx (ℓ : Fin d → ℝ) (n : ℕ) : Finset (Fin d → ℕ) :=
  Fintype.piFinset fun i => if ℓ i = 0 then {0} else Finset.range (2 ^ n)

/-- The corner of the generation-`n` sub-box with index `m`. -/
def subCorner (a ℓ : Fin d → ℝ) (n : ℕ) (m : Fin d → ℕ) : Fin d → ℝ := fun i => a i + ℓ i * m i / 2 ^ n

/-- The sides of the generation-`n` sub-boxes. -/
def subSide (ℓ : Fin d → ℝ) (n : ℕ) : Fin d → ℝ := fun i => ℓ i / 2 ^ n

/-- The index of a generation-`n` sub-box containing `x` (floor of the relative position, clamped). -/
def idx (a ℓ : Fin d → ℝ) (n : ℕ) (x : Rd d) : Fin d → ℕ :=
  fun i => if ℓ i = 0 then 0 else min ⌊(x i - a i) / ℓ i * 2 ^ n⌋₊ (2 ^ n - 1)

/-! ## Basic facts -/

@[simp] theorem rpt_apply (a : Fin d → ℝ) (i : Fin d) : rpt a i = a i := rfl

theorem mem_box {a ℓ : Fin d → ℝ} {x : Rd d} : x ∈ box a ℓ ↔ ∀ i, a i ≤ x i ∧ x i ≤ a i + ℓ i := Iff.rfl

theorem mem_nbhd {a ℓ : Fin d → ℝ} {R : ℝ} {x : Rd d} :
    x ∈ nbhd a ℓ R ↔ ∀ i, a i - R < x i ∧ x i < a i + ℓ i + R := Iff.rfl

theorem rpt_mem_box (a : Fin d → ℝ) {ℓ : Fin d → ℝ} (hℓ : 0 ≤ ℓ) : rpt a ∈ box a ℓ := fun i =>
  ⟨le_rfl, le_add_of_nonneg_right (hℓ i)⟩

theorem box_nonempty (a : Fin d → ℝ) {ℓ : Fin d → ℝ} (hℓ : 0 ≤ ℓ) : (box a ℓ).Nonempty := ⟨_, rpt_mem_box a hℓ⟩

theorem box_subset_nbhd (a ℓ : Fin d → ℝ) {R : ℝ} (hR : 0 < R) : box a ℓ ⊆ nbhd a ℓ R := fun _ hx i =>
  ⟨by linarith [(hx i).1], by linarith [(hx i).2]⟩

theorem nbhd_mono (a ℓ : Fin d → ℝ) {R R' : ℝ} (h : R ≤ R') : nbhd a ℓ R ⊆ nbhd a ℓ R' := fun _ hx i =>
  ⟨by linarith [(hx i).1], by linarith [(hx i).2]⟩

theorem isOpen_nbhd (a ℓ : Fin d → ℝ) (R : ℝ) : IsOpen (nbhd a ℓ R) := by
  have : nbhd a ℓ R = ⋂ i : Fin d, ({x : Rd d | a i - R < x i} ∩ {x : Rd d | x i < a i + ℓ i + R}) := by
    ext x; simp only [nbhd, mem_iInter, mem_inter_iff, mem_ofPred_eq]
  rw [this]
  exact isOpen_iInter_of_finite fun i =>
    (isOpen_lt continuous_const (PiLp.continuous_apply 2 _ i)).inter
      (isOpen_lt (PiLp.continuous_apply 2 _ i) continuous_const)

theorem isClosed_box (a ℓ : Fin d → ℝ) : IsClosed (box a ℓ) := by
  have : box a ℓ = ⋂ i : Fin d, ({x : Rd d | a i ≤ x i} ∩ {x : Rd d | x i ≤ a i + ℓ i}) := by
    ext x; simp only [box, mem_iInter, mem_inter_iff, mem_ofPred_eq]
  rw [this]
  exact isClosed_iInter fun i =>
    (isClosed_le continuous_const (PiLp.continuous_apply 2 _ i)).inter
      (isClosed_le (PiLp.continuous_apply 2 _ i) continuous_const)

theorem convex_box (a ℓ : Fin d → ℝ) : Convex ℝ (box a ℓ) := by
  intro x hx y hy s t hs ht hst i
  have e : (s • x + t • y) i = s * x i + t * y i := by
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  rw [e]
  have h1 := hx i
  have h2 := hy i
  have ha : ∀ c : ℝ, c = s * c + t * c := fun c => by rw [← add_mul, hst, one_mul]
  constructor
  · linarith [mul_le_mul_of_nonneg_left h1.1 hs, mul_le_mul_of_nonneg_left h2.1 ht, ha (a i)]
  · linarith [mul_le_mul_of_nonneg_left h1.2 hs, mul_le_mul_of_nonneg_left h2.2 ht, ha (a i + ℓ i)]

theorem convex_nbhd (a ℓ : Fin d → ℝ) (R : ℝ) : Convex ℝ (nbhd a ℓ R) := by
  intro x hx y hy s t hs ht hst i
  have e : (s • x + t • y) i = s * x i + t * y i := by
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  rw [e]
  have h1 := hx i
  have h2 := hy i
  have ha : ∀ c : ℝ, c = s * c + t * c := fun c => by rw [← add_mul, hst, one_mul]
  rcases hs.lt_or_eq with hs' | hs'
  · constructor
    · linarith [mul_lt_mul_of_pos_left h1.1 hs', mul_le_mul_of_nonneg_left h2.1.le ht, ha (a i - R)]
    · linarith [mul_lt_mul_of_pos_left h1.2 hs', mul_le_mul_of_nonneg_left h2.2.le ht, ha (a i + ℓ i + R)]
  · subst hs'
    rw [zero_add] at hst
    subst hst
    simpa using h2

theorem rpt_mem_nbhd (a : Fin d → ℝ) {ℓ : Fin d → ℝ} (hℓ : 0 ≤ ℓ) {R : ℝ} (hR : 0 < R) : rpt a ∈ nbhd a ℓ R :=
  box_subset_nbhd a ℓ hR (rpt_mem_box a hℓ)

theorem isConnected_nbhd (a : Fin d → ℝ) {ℓ : Fin d → ℝ} (hℓ : 0 ≤ ℓ) {R : ℝ} (hR : 0 < R) :
    IsConnected (nbhd a ℓ R) :=
  ⟨⟨_, rpt_mem_nbhd a hℓ hR⟩, (convex_nbhd a ℓ R).isPreconnected⟩

theorem isPreconnected_box (a ℓ : Fin d → ℝ) : IsPreconnected (box a ℓ) := (convex_box a ℓ).isPreconnected

theorem box_subset_cbox (a ℓ : Fin d → ℝ) :
    box a ℓ ⊆ HigherDimLFPP.DGZ.cbox (rpt a) (∑ j, |ℓ j|) := by
  intro x hx i
  rw [rpt_apply]
  have h1 := hx i
  have : |ℓ i| ≤ ∑ j, |ℓ j| := Finset.single_le_sum (f := fun j => |ℓ j|) (fun _ _ => abs_nonneg _)
    (Finset.mem_univ i)
  rw [abs_le]
  constructor <;> cases abs_cases (ℓ i) <;> linarith

theorem isCompact_box (a ℓ : Fin d → ℝ) : IsCompact (box a ℓ) :=
  (HigherDimLQGMetric.DGZ.isCompact_cbox _ _).of_isClosed_subset (isClosed_box a ℓ) (box_subset_cbox a ℓ)

theorem nbhd_subset_obox (a ℓ : Fin d → ℝ) (R : ℝ) :
    nbhd a ℓ R ⊆ HigherDimLFPP.DGZ.obox (rpt a) (∑ j, |ℓ j| + |R|) := by
  intro x hx i
  rw [rpt_apply]
  have h1 := hx i
  have : |ℓ i| ≤ ∑ j, |ℓ j| := Finset.single_le_sum (f := fun j => |ℓ j|) (fun _ _ => abs_nonneg _)
    (Finset.mem_univ i)
  rw [abs_lt]
  constructor <;> cases abs_cases (ℓ i) <;> cases abs_cases R <;> linarith

theorem isBounded_nbhd (a ℓ : Fin d → ℝ) (R : ℝ) : Bornology.IsBounded (nbhd a ℓ R) :=
  (HigherDimLQGMetric.DGZ.isBounded_obox _ _).subset (nbhd_subset_obox a ℓ R)

/-! ## Images under `x ↦ r x + z` -/

theorem image_box {r : ℝ} (hr : 0 < r) (z : Rd d) (a ℓ : Fin d → ℝ) :
    (fun x => r • x + z) '' box a ℓ = box (fun i => r * a i + z i) (fun i => r * ℓ i) := by
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩ i
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    have h1 := hx i
    constructor
    · nlinarith [mul_le_mul_of_nonneg_left h1.1 hr.le]
    · nlinarith [mul_le_mul_of_nonneg_left h1.2 hr.le]
  · intro hy
    refine ⟨r⁻¹ • (y - z), fun i => ?_, ?_⟩
    · simp only [PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
      have h1 := hy i
      rw [← div_eq_inv_mul, le_div_iff₀ hr, div_le_iff₀ hr]
      constructor <;> nlinarith [h1.1, h1.2]
    · simp only [smul_sub, smul_smul, mul_inv_cancel₀ hr.ne', one_smul, sub_add_cancel]

theorem image_nbhd {r : ℝ} (hr : 0 < r) (z : Rd d) (a ℓ : Fin d → ℝ) (R : ℝ) :
    (fun x => r • x + z) '' nbhd a ℓ R = nbhd (fun i => r * a i + z i) (fun i => r * ℓ i) (r * R) := by
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩ i
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    have h1 := hx i
    constructor
    · nlinarith [mul_lt_mul_of_pos_left h1.1 hr]
    · nlinarith [mul_lt_mul_of_pos_left h1.2 hr]
  · intro hy
    refine ⟨r⁻¹ • (y - z), fun i => ?_, ?_⟩
    · simp only [PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
      have h1 := hy i
      rw [← div_eq_inv_mul, lt_div_iff₀ hr, div_lt_iff₀ hr]
      constructor <;> nlinarith [h1.1, h1.2]
    · simp only [smul_sub, smul_smul, mul_inv_cancel₀ hr.ne', one_smul, sub_add_cancel]

/-- The image of `box 0 ℓ` under `x ↦ r x + rpt a` is `box a (r • ℓ)`. -/
theorem image_box_zero {r : ℝ} (hr : 0 < r) (a ℓ : Fin d → ℝ) :
    (fun x => r • x + rpt a) '' box 0 ℓ = box a (r • ℓ) := by
  rw [image_box hr]
  congr 1
  funext i
  simp

/-- The image of `nbhd 0 ℓ R` under `x ↦ r x + rpt a` is `nbhd a (r • ℓ) (r R)`. -/
theorem image_nbhd_zero {r : ℝ} (hr : 0 < r) (a ℓ : Fin d → ℝ) (R : ℝ) :
    (fun x => r • x + rpt a) '' nbhd 0 ℓ R = nbhd a (r • ℓ) (r * R) := by
  rw [image_nbhd hr]
  congr 1
  funext i
  simp

/-! ## Dyadic sub-boxes -/

theorem mem_subIdx {ℓ : Fin d → ℝ} {n : ℕ} {m : Fin d → ℕ} :
    m ∈ subIdx ℓ n ↔ ∀ i, (ℓ i = 0 → m i = 0) ∧ (ℓ i ≠ 0 → m i < 2 ^ n) := by
  simp only [subIdx, Fintype.mem_piFinset]
  refine forall_congr' fun i => ?_
  by_cases h : ℓ i = 0
  · simp [h]
  · simp [h]

theorem card_subIdx (ℓ : Fin d → ℝ) (n : ℕ) : (subIdx ℓ n).card = 2 ^ (n * boxDim ℓ) := by
  rw [subIdx, Fintype.card_piFinset]
  have : ∀ i, (if ℓ i = 0 then ({0} : Finset ℕ) else Finset.range (2 ^ n)).card =
      if ℓ i = 0 then 1 else 2 ^ n := fun i => by
    by_cases h : ℓ i = 0 <;> simp [h]
  simp_rw [this]
  rw [Finset.prod_ite, Finset.prod_const_one, one_mul, Finset.prod_const, boxDim, ← pow_mul]

theorem subSide_nonneg {ℓ : Fin d → ℝ} (hℓ : 0 ≤ ℓ) (n : ℕ) : 0 ≤ subSide ℓ n := fun i =>
  div_nonneg (hℓ i) (by positivity)

theorem subSide_smul (r : ℝ) (ℓ : Fin d → ℝ) (n : ℕ) : subSide (r • ℓ) n = (r / 2 ^ n) • ℓ := by
  funext i
  simp only [subSide, Pi.smul_apply, smul_eq_mul]
  ring

theorem subCorner_zero (a ℓ : Fin d → ℝ) (m : Fin d → ℕ) (hm : m ∈ subIdx ℓ 0) : subCorner a ℓ 0 m = a := by
  funext i
  have h := mem_subIdx.1 hm i
  simp only [subCorner, pow_zero, div_one]
  by_cases hi : ℓ i = 0
  · rw [hi, zero_mul, add_zero]
  · have : m i = 0 := by have := h.2 hi; omega
    rw [this, Nat.cast_zero, mul_zero, add_zero]

theorem subSide_zero (ℓ : Fin d → ℝ) : subSide ℓ 0 = ℓ := by
  funext i
  simp [subSide]

/-- A generation-`n` sub-box lies in the box. -/
theorem subBox_subset {a ℓ : Fin d → ℝ} (hℓ : 0 ≤ ℓ) {n : ℕ} {m : Fin d → ℕ} (hm : m ∈ subIdx ℓ n) :
    box (subCorner a ℓ n m) (subSide ℓ n) ⊆ box a ℓ := by
  intro x hx i
  have h := hx i
  have hmi := mem_subIdx.1 hm i
  simp only [subCorner, subSide] at h
  have h2n : (0 : ℝ) < 2 ^ n := by positivity
  by_cases hi : ℓ i = 0
  · rw [hi] at h ⊢
    simp only [zero_mul, zero_div, add_zero] at h
    constructor <;> linarith [h.1, h.2]
  · have hm' : (m i : ℝ) + 1 ≤ 2 ^ n := by exact_mod_cast hmi.2 hi
    have hℓi : 0 ≤ ℓ i := hℓ i
    constructor
    · have : 0 ≤ ℓ i * m i / 2 ^ n := div_nonneg (mul_nonneg hℓi (Nat.cast_nonneg _)) h2n.le
      linarith [h.1]
    · have : ℓ i * m i / 2 ^ n + ℓ i / 2 ^ n ≤ ℓ i := by
        rw [← add_div, div_le_iff₀ h2n]
        nlinarith [mul_le_mul_of_nonneg_left hm' hℓi]
      linarith [h.2]

/-- The margin-`R/2^n` neighbourhood of a generation-`n` sub-box lies in the margin-`R` neighbourhood of the box. -/
theorem subNbhd_subset {a ℓ : Fin d → ℝ} (hℓ : 0 ≤ ℓ) {n : ℕ} {m : Fin d → ℕ} (hm : m ∈ subIdx ℓ n)
    {R : ℝ} (hR : 0 ≤ R) : nbhd (subCorner a ℓ n m) (subSide ℓ n) (R / 2 ^ n) ⊆ nbhd a ℓ R := by
  intro x hx i
  have h := hx i
  have hsub := subBox_subset (a := a) hℓ hm
  have hc := hsub (rpt_mem_box (subCorner a ℓ n m) (subSide_nonneg hℓ n))
  have hc' := hc i
  have hR' : R / 2 ^ n ≤ R := div_le_self hR (one_le_pow₀ (by norm_num))
  -- the far corner of the sub-box is in the box
  have hfar : subCorner a ℓ n m i + subSide ℓ n i ≤ a i + ℓ i := by
    have hmi := mem_subIdx.1 hm i
    have h2n : (0 : ℝ) < 2 ^ n := by positivity
    simp only [subCorner, subSide]
    by_cases hi : ℓ i = 0
    · rw [hi]; simp
    · have hm' : (m i : ℝ) + 1 ≤ 2 ^ n := by exact_mod_cast hmi.2 hi
      have hℓi : 0 ≤ ℓ i := hℓ i
      have : ℓ i * m i / 2 ^ n + ℓ i / 2 ^ n ≤ ℓ i := by
        rw [← add_div, div_le_iff₀ h2n]
        nlinarith [mul_le_mul_of_nonneg_left hm' hℓi]
      linarith
  simp only [rpt_apply] at hc'
  constructor <;> linarith [h.1, h.2, hc'.1]

theorem rpt_subCorner_mem {a ℓ : Fin d → ℝ} (hℓ : 0 ≤ ℓ) {n : ℕ} {m : Fin d → ℕ} (hm : m ∈ subIdx ℓ n) :
    rpt (subCorner a ℓ n m) ∈ box a ℓ :=
  subBox_subset hℓ hm (rpt_mem_box _ (subSide_nonneg hℓ n))

/-- Parent indices: `m / 2` (coordinatewise). -/
theorem div_two_mem_subIdx {ℓ : Fin d → ℝ} {n : ℕ} {m : Fin d → ℕ} (hm : m ∈ subIdx ℓ (n + 1)) :
    (fun i => m i / 2) ∈ subIdx ℓ n := by
  rw [mem_subIdx] at hm ⊢
  intro i
  refine ⟨fun hi => by rw [(hm i).1 hi], fun hi => ?_⟩
  have := (hm i).2 hi
  rw [pow_succ] at this
  omega

/-- Grid recursion: a level-`(n+1)` grid point is its parent plus `ℓ ⊙ (m mod 2) / 2^{n+1}`. -/
theorem subCorner_succ (a ℓ : Fin d → ℝ) (n : ℕ) (m : Fin d → ℕ) :
    subCorner a ℓ (n + 1) m =
      fun i => subCorner a ℓ n (fun i => m i / 2) i + ℓ i * ((m i % 2 : ℕ) : ℝ) / 2 ^ (n + 1) := by
  funext i
  simp only [subCorner]
  have h : ((m i : ℕ) : ℝ) = 2 * ((m i / 2 : ℕ) : ℝ) + ((m i % 2 : ℕ) : ℝ) := by
    exact_mod_cast (Nat.div_add_mod (m i) 2).symm
  rw [h, pow_succ]
  field_simp
  ring

/-! ## The index of the sub-box containing a point -/

theorem idx_mem_subIdx (a ℓ : Fin d → ℝ) (n : ℕ) (x : Rd d) : idx a ℓ n x ∈ subIdx ℓ n := by
  rw [mem_subIdx]
  intro i
  simp only [idx]
  refine ⟨fun hi => by rw [ite_eq_left hi], fun hi => ?_⟩
  rw [ite_eq_right hi]
  have : 1 ≤ 2 ^ n := Nat.one_le_two_pow
  omega

theorem relPos_mem {a ℓ : Fin d → ℝ} {x : Rd d} (hx : x ∈ box a ℓ) {i : Fin d} (hi : 0 < ℓ i) :
    0 ≤ (x i - a i) / ℓ i ∧ (x i - a i) / ℓ i ≤ 1 := by
  have h := hx i
  refine ⟨div_nonneg (by linarith [h.1]) hi.le, ?_⟩
  rw [div_le_one hi]
  linarith [h.2]

/-- `x` lies in the generation-`n` sub-box of index `idx a ℓ n x`. -/
theorem mem_subBox_idx {a ℓ : Fin d → ℝ} (hℓ : 0 ≤ ℓ) {x : Rd d} (hx : x ∈ box a ℓ) (n : ℕ) :
    x ∈ box (subCorner a ℓ n (idx a ℓ n x)) (subSide ℓ n) := by
  intro i
  simp only [subCorner, subSide, idx]
  have h2n : (0 : ℝ) < 2 ^ n := by positivity
  by_cases hi : ℓ i = 0
  · rw [ite_eq_left hi, hi]
    have h := hx i
    rw [hi] at h
    simp only [Nat.cast_zero, mul_zero, zero_div, add_zero]
    exact ⟨h.1, h.2.trans (by simp)⟩
  · rw [ite_eq_right hi]
    have hℓi : 0 < ℓ i := lt_of_le_of_ne (hℓ i) (Ne.symm hi)
    obtain ⟨hy0, hy1⟩ := relPos_mem hx hℓi
    set y := (x i - a i) / ℓ i with hy
    have hxy : x i = a i + ℓ i * y := by rw [hy]; field_simp; ring
    set k := min ⌊y * 2 ^ n⌋₊ (2 ^ n - 1) with hk
    have hk1 : (k : ℝ) ≤ y * 2 ^ n := by
      have : k ≤ ⌊y * 2 ^ n⌋₊ := min_le_left _ _
      exact (Nat.cast_le.2 this).trans (Nat.floor_le (by positivity))
    have hk2 : y * 2 ^ n ≤ (k : ℝ) + 1 := by
      rcases le_total ⌊y * 2 ^ n⌋₊ (2 ^ n - 1) with hle | hle
      · rw [hk, min_eq_left hle]
        exact (Nat.lt_floor_add_one _).le
      · rw [hk, min_eq_right hle]
        have h1 : ((2 ^ n - 1 : ℕ) : ℝ) + 1 = 2 ^ n := by
          rw [Nat.cast_sub Nat.one_le_two_pow]
          push_cast
          ring
        rw [h1]
        nlinarith
    rw [hxy]
    constructor
    · rw [mul_div_assoc]
      have : (k : ℝ) / 2 ^ n ≤ y := by rw [div_le_iff₀ h2n]; linarith
      nlinarith
    · have : y ≤ (k : ℝ) / 2 ^ n + 1 / 2 ^ n := by
        rw [← add_div, le_div_iff₀ h2n]; linarith
      have e : ℓ i * (k : ℝ) / 2 ^ n + ℓ i / 2 ^ n = ℓ i * ((k : ℝ) / 2 ^ n + 1 / 2 ^ n) := by ring
      nlinarith

/-- Consistency of indices along generations: `idx (n+1) / 2 = idx n`. -/
theorem idx_succ_div {a ℓ : Fin d → ℝ} (hℓ : 0 ≤ ℓ) {x : Rd d} (hx : x ∈ box a ℓ) (n : ℕ) :
    (fun i => idx a ℓ (n + 1) x i / 2) = idx a ℓ n x := by
  funext i
  simp only [idx]
  by_cases hi : ℓ i = 0
  · rw [ite_eq_left hi, ite_eq_left hi]
  · rw [ite_eq_right hi, ite_eq_right hi]
    have hℓi : 0 < ℓ i := lt_of_le_of_ne (hℓ i) (Ne.symm hi)
    have hy0 := (relPos_mem hx hℓi).1
    set y := (x i - a i) / ℓ i
    have hmono : Monotone fun k : ℕ => k / 2 := fun _ _ h => Nat.div_le_div_right h
    rw [hmono.map_min]
    congr 1
    · rw [← Nat.floor_div_natCast, pow_succ]
      congr 1
      push_cast
      ring
    · rw [pow_succ]
      have : 1 ≤ 2 ^ n := Nat.one_le_two_pow
      omega

end MinkowskiContent.Boundary
