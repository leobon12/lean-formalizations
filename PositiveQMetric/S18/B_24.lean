import PositiveQMetric.S18.B_Inputs
import PositiveQMetric.S18.B_23
import HigherDimLQGMetric.Freq.ScaleCount
import Mathlib.Tactic

/-!
# SV-18.24: the outer density intersection, with two separate scales

Proposition 13.31, paper text lines 4497–4512. The outer logarithmic
parameter is `t`; an inner microscopic parameter is fixed before it is chosen.
The window arithmetic below permits arbitrary positive base radii, so it
includes the bounded geometric-index shifts in the blueprint.

Step 3 of SV-18.24 (and XR-F04): the fixed microscopic index shift `σ` of the
profile levels is retained in the nested-window count
(`s18_shifted_density_of_density`, `s18_eventually_shifted_density`): a
three-quarter density survives as any density `θ < 3/4`, uniformly in the
radius, after losing at most `|σ|+2` levels per window. The SV-18.23
suppression is then produced from earlier-step inputs only
(`s18_fixed_threshold_suppression_of_predecessors`).
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory
open HigherDimLQGMetric
open scoped ENNReal

namespace PositiveQMetric

private theorem int_interval_ncard_upper {x y : ℝ} (hxy : x ≤ y) :
    ((Icc (⌈x⌉ : ℤ) ⌊y⌋).ncard : ℝ) ≤ y - x + 1 := by
  by_cases h : (⌈x⌉ : ℤ) ≤ ⌊y⌋
  · have hcard : (((Icc (⌈x⌉ : ℤ) ⌊y⌋).ncard : ℕ) : ℤ) =
        ⌊y⌋ + 1 - ⌈x⌉ := by
      rw [Set.ncard_Icc]
      exact Int.card_Icc_of_le _ _ (by omega)
    have hreal := congrArg (fun z : ℤ => (z : ℝ)) hcard
    push_cast at hreal
    linarith [Int.floor_le y, Int.le_ceil x]
  · have hempty : Icc (⌈x⌉ : ℤ) ⌊y⌋ = ∅ := Icc_eq_empty_of_lt (lt_of_not_ge h)
    rw [hempty, ncard_empty, Nat.cast_zero]
    linarith

/-- Two density-three-quarter sets in long outer windows intersect even
when their base radii differ. No sliding-window density assertion is used. -/
theorem s18_outer_windows_intersect {G H : Set ℤ} {t R₁ R₂ : ℝ}
    (ht : 0 < t) (ht64 : t < 1 / 64) (hR₁ : 0 < R₁) (hR₂ : 0 < R₂)
    (hG : (3 / 4 : ℝ) * (scaleWin t R₁).ncard ≤
      ({j ∈ scaleWin t R₁ | j ∈ G} : Set ℤ).ncard)
    (hH : (3 / 4 : ℝ) * (scaleWin t R₂).ncard ≤
      ({j ∈ scaleWin t R₂ | j ∈ H} : Set ℤ).ncard)
    (hlong : 2 * (Real.logb 64 (max R₁ R₂) - Real.logb 64 (min R₁ R₂)) + 5 <
      Real.logb 64 t⁻¹) :
    ∃ j, j ∈ scaleWin t R₁ ∧ j ∈ scaleWin t R₂ ∧ j ∈ G ∧ j ∈ H := by
  let A : Set ℤ := {j ∈ scaleWin t R₁ | j ∈ G}
  let B : Set ℤ := {j ∈ scaleWin t R₂ | j ∈ H}
  let x := Real.logb 64 (t ^ 2 * min R₁ R₂)
  let y := Real.logb 64 (t * max R₁ R₂)
  let n := Real.logb 64 t⁻¹
  let spread := Real.logb 64 (max R₁ R₂) - Real.logb 64 (min R₁ R₂)
  have hmin : 0 < min R₁ R₂ := lt_min hR₁ hR₂
  have hmax : 0 < max R₁ R₂ := lt_max_of_lt_left hR₁
  have hspread : 0 ≤ spread := sub_nonneg.mpr
    ((Real.logb_le_logb (by norm_num : (1 : ℝ) < 64) hmin hmax).mpr (min_le_max))
  have hdiff : y - x = n + spread := by
    dsimp [x, y, n, spread]
    rw [Real.logb_mul ht.ne' hmax.ne',
      Real.logb_mul (pow_ne_zero 2 ht.ne') hmin.ne', Real.logb_pow, Real.logb_inv]
    ring
  have hxy : x ≤ y := by change 2 * spread + 5 < n at hlong; linarith
  have hsub : A ∪ B ⊆ Icc (⌈x⌉ : ℤ) ⌊y⌋ := by
    intro j hj
    have hwindow : t ^ 2 * min R₁ R₂ ≤ (64 : ℝ) ^ j ∧
        (64 : ℝ) ^ j ≤ t * max R₁ R₂ := by
      rcases hj with hj | hj
      · exact ⟨(mul_le_mul_of_nonneg_left (min_le_left _ _) (sq_nonneg t)).trans hj.1.1,
          hj.1.2.trans (mul_le_mul_of_nonneg_left (le_max_left _ _) ht.le)⟩
      · exact ⟨(mul_le_mul_of_nonneg_left (min_le_right _ _) (sq_nonneg t)).trans hj.1.1,
          hj.1.2.trans (mul_le_mul_of_nonneg_left (le_max_right _ _) ht.le)⟩
    change (⌈x⌉ : ℤ) ≤ j ∧ j ≤ ⌊y⌋
    rw [Int.ceil_le, Int.le_floor]
    constructor
    · exact (Real.logb_le_iff_le_rpow (by norm_num : (1 : ℝ) < 64)
        (by positivity : 0 < t ^ 2 * min R₁ R₂)).mpr
        (by simpa only [Real.rpow_intCast] using hwindow.1)
    · exact (Real.le_logb_iff_rpow_le (by norm_num : (1 : ℝ) < 64)
        (mul_pos ht hmax)).mpr (by simpa only [Real.rpow_intCast] using hwindow.2)
  have hA : A.Finite := (s4c_scaleWin_finite ht hR₁).subset (fun _ hj => hj.1)
  have hB : B.Finite := (s4c_scaleWin_finite ht hR₂).subset (fun _ hj => hj.1)
  by_contra hnone
  have hdisjoint : Disjoint A B := by
    rw [Set.disjoint_left]
    intro j hjA hjB
    exact hnone ⟨j, hjA.1, hjB.1, hjA.2, hjB.2⟩
  have hcard := Set.ncard_le_ncard hsub (Set.finite_Icc _ _)
  rw [Set.ncard_union_eq hdisjoint hA hB] at hcard
  have hcardR : (A.ncard : ℝ) + B.ncard ≤ (Icc (⌈x⌉ : ℤ) ⌊y⌋).ncard := by
    exact_mod_cast hcard
  have hupper := int_interval_ncard_upper hxy
  have hfirst := s4c_scaleWin_count ht ht64 hR₁
  have hsecond := s4c_scaleWin_count ht ht64 hR₂
  change (3 / 4 : ℝ) * (scaleWin t R₁).ncard ≤ (A.ncard : ℝ) at hG
  change (3 / 4 : ℝ) * (scaleWin t R₂).ncard ≤ (B.ncard : ℝ) at hH
  change 2 * spread + 5 < n at hlong
  change n - 1 ≤ ((scaleWin t R₁).ncard : ℝ) at hfirst
  change n - 1 ≤ ((scaleWin t R₂).ncard : ℝ) at hsecond
  linarith

/-- Density is only required below each set's own fixed outer threshold.
The base radii and all microscopic choices are fixed before `t`. -/
theorem s18_eventually_dense_sets_intersect {G H : Set ℤ} {R₁ R₂ t₁ t₂ : ℝ}
    (hR₁ : 0 < R₁) (hR₂ : 0 < R₂) (ht₁ : 0 < t₁) (ht₂ : 0 < t₂)
    (hG : ∀ t ∈ Ioo 0 t₁, (3 / 4 : ℝ) * (scaleWin t R₁).ncard ≤
      ({j ∈ scaleWin t R₁ | j ∈ G} : Set ℤ).ncard)
    (hH : ∀ t ∈ Ioo 0 t₂, (3 / 4 : ℝ) * (scaleWin t R₂).ncard ≤
      ({j ∈ scaleWin t R₂ | j ∈ H} : Set ℤ).ncard) :
    (G ∩ H).Nonempty := by
  have hlog : Tendsto (fun t : ℝ => Real.logb 64 t⁻¹) (𝓝[>] 0) atTop := by
    simpa only [Real.logb_inv, Function.comp_def] using
      (Filter.tendsto_neg_atBot_atTop.comp
        (Real.tendsto_logb_nhdsGT_zero (by norm_num : (1 : ℝ) < 64)))
  have hevent : ∀ᶠ t : ℝ in 𝓝[>] 0,
      0 < t ∧ t < min (1 / 64) (min t₁ t₂) ∧
      2 * (Real.logb 64 (max R₁ R₂) - Real.logb 64 (min R₁ R₂)) + 5 <
        Real.logb 64 t⁻¹ := by
    filter_upwards [self_mem_nhdsWithin,
      (eventually_lt_nhds (lt_min (by norm_num : (0 : ℝ) < 1 / 64)
        (lt_min ht₁ ht₂))).filter_mono nhdsWithin_le_nhds,
      hlog.eventually (eventually_gt_atTop _)] with t ht hsmall hlarge
    exact ⟨ht, hsmall, hlarge⟩
  obtain ⟨t, ht, hsmall, hlarge⟩ := hevent.exists
  obtain ⟨j, _, _, hjG, hjH⟩ := s18_outer_windows_intersect ht
    (lt_of_lt_of_le hsmall (min_le_left _ _)) hR₁ hR₂
    (hG t ⟨ht, hsmall.trans_le ((min_le_right _ _).trans (min_le_left _ _))⟩)
    (hH t ⟨ht, hsmall.trans_le ((min_le_right _ _).trans (min_le_right _ _))⟩) hlarge
  exact ⟨j, hjG, hjH⟩


/-! ### SV-18.24 step 3: fixed microscopic index shifts (XR-F04)

The fixed microscopic trial ratio of Lemma 13.28 moves the admissible reverse
levels by a fixed integer `σ`. The lemmas below keep this shift inside the
nested-window count: a three-quarter density in `Win(ε,R)` survives as any
smaller density after the shift, uniformly in `R`, once `ε` is small. -/

/-- A fixed level shift `j ↦ j+σ` maps `Win(ε,R)` into `Win(ε,64^σ R)`. -/
theorem s18_scaleWin_shift {ε R : ℝ} (σ : ℤ) {j : ℤ} (hj : j ∈ scaleWin ε R) :
    j + σ ∈ scaleWin ε ((64 : ℝ) ^ σ * R) := by
  have h64 : (0 : ℝ) < (64 : ℝ) ^ σ := zpow_pos (by norm_num) σ
  have hz : (64 : ℝ) ^ (j + σ) = (64 : ℝ) ^ σ * (64 : ℝ) ^ j := by
    rw [zpow_add₀ (by norm_num : (64 : ℝ) ≠ 0), mul_comm]
  change ε ^ 2 * R ≤ (64 : ℝ) ^ j ∧ (64 : ℝ) ^ j ≤ ε * R at hj
  change ε ^ 2 * ((64 : ℝ) ^ σ * R) ≤ (64 : ℝ) ^ (j + σ) ∧
    (64 : ℝ) ^ (j + σ) ≤ ε * ((64 : ℝ) ^ σ * R)
  rw [hz]
  constructor
  · calc ε ^ 2 * ((64 : ℝ) ^ σ * R) = (64 : ℝ) ^ σ * (ε ^ 2 * R) := by ring
      _ ≤ (64 : ℝ) ^ σ * (64 : ℝ) ^ j := mul_le_mul_of_nonneg_left hj.1 h64.le
  · calc (64 : ℝ) ^ σ * (64 : ℝ) ^ j ≤ (64 : ℝ) ^ σ * (ε * R) :=
          mul_le_mul_of_nonneg_left hj.2 h64.le
      _ = ε * ((64 : ℝ) ^ σ * R) := by ring

/-- Two windows lie in one integer interval, so their union has at most
`log₆₄ ε⁻¹ + spread + 1` levels, `spread = log₆₄ max R - log₆₄ min R`. -/
theorem s18_scaleWin_union_ncard_le {ε R₁ R₂ : ℝ} (hε : 0 < ε) (hε64 : ε < 1 / 64)
    (hR₁ : 0 < R₁) (hR₂ : 0 < R₂) :
    ((scaleWin ε R₁ ∪ scaleWin ε R₂).ncard : ℝ) ≤
      Real.logb 64 ε⁻¹ + (Real.logb 64 (max R₁ R₂) - Real.logb 64 (min R₁ R₂)) + 1 := by
  let x := Real.logb 64 (ε ^ 2 * min R₁ R₂)
  let y := Real.logb 64 (ε * max R₁ R₂)
  have hmin : 0 < min R₁ R₂ := lt_min hR₁ hR₂
  have hmax : 0 < max R₁ R₂ := lt_max_of_lt_left hR₁
  have hspread : 0 ≤ Real.logb 64 (max R₁ R₂) - Real.logb 64 (min R₁ R₂) := sub_nonneg.mpr
    ((Real.logb_le_logb (by norm_num : (1 : ℝ) < 64) hmin hmax).mpr min_le_max)
  have hn : 0 ≤ Real.logb 64 ε⁻¹ :=
    Real.logb_nonneg (by norm_num) ((one_le_inv₀ hε).mpr (by linarith))
  have hdiff : y - x =
      Real.logb 64 ε⁻¹ + (Real.logb 64 (max R₁ R₂) - Real.logb 64 (min R₁ R₂)) := by
    dsimp [x, y]
    rw [Real.logb_mul hε.ne' hmax.ne',
      Real.logb_mul (pow_ne_zero 2 hε.ne') hmin.ne', Real.logb_pow, Real.logb_inv]
    ring
  have hsub : scaleWin ε R₁ ∪ scaleWin ε R₂ ⊆ Icc (⌈x⌉ : ℤ) ⌊y⌋ := by
    intro j hj
    have hwindow : ε ^ 2 * min R₁ R₂ ≤ (64 : ℝ) ^ j ∧
        (64 : ℝ) ^ j ≤ ε * max R₁ R₂ := by
      rcases hj with hj | hj
      · exact ⟨(mul_le_mul_of_nonneg_left (min_le_left _ _) (sq_nonneg ε)).trans hj.1,
          hj.2.trans (mul_le_mul_of_nonneg_left (le_max_left _ _) hε.le)⟩
      · exact ⟨(mul_le_mul_of_nonneg_left (min_le_right _ _) (sq_nonneg ε)).trans hj.1,
          hj.2.trans (mul_le_mul_of_nonneg_left (le_max_right _ _) hε.le)⟩
    change (⌈x⌉ : ℤ) ≤ j ∧ j ≤ ⌊y⌋
    rw [Int.ceil_le, Int.le_floor]
    constructor
    · exact (Real.logb_le_iff_le_rpow (by norm_num : (1 : ℝ) < 64)
        (by positivity : 0 < ε ^ 2 * min R₁ R₂)).mpr
        (by simpa only [Real.rpow_intCast] using hwindow.1)
    · exact (Real.le_logb_iff_rpow_le (by norm_num : (1 : ℝ) < 64)
        (mul_pos hε hmax)).mpr (by simpa only [Real.rpow_intCast] using hwindow.2)
  have hxy : x ≤ y := by linarith
  calc ((scaleWin ε R₁ ∪ scaleWin ε R₂).ncard : ℝ) ≤ (Icc (⌈x⌉ : ℤ) ⌊y⌋).ncard := by
        exact_mod_cast Set.ncard_le_ncard hsub (Set.finite_Icc _ _)
    _ ≤ y - x + 1 := int_interval_ncard_upper hxy
    _ = _ := by rw [hdiff]

/-- The levels of a second window outside the first number at most
`spread + 2`, independently of the window length. -/
theorem s18_scaleWin_sdiff_ncard_le {ε R₁ R₂ : ℝ} (hε : 0 < ε) (hε64 : ε < 1 / 64)
    (hR₁ : 0 < R₁) (hR₂ : 0 < R₂) :
    ((scaleWin ε R₂ \ scaleWin ε R₁).ncard : ℝ) ≤
      (Real.logb 64 (max R₁ R₂) - Real.logb 64 (min R₁ R₂)) + 2 := by
  have hunion := s18_scaleWin_union_ncard_le hε hε64 hR₁ hR₂
  have hcount := s4c_scaleWin_count hε hε64 hR₁
  have hsplit := Set.ncard_sdiff_add_ncard (scaleWin ε R₂) (scaleWin ε R₁)
    (s4c_scaleWin_finite hε hR₂) (s4c_scaleWin_finite hε hR₁)
  rw [Set.union_comm] at hsplit
  have hsplitR : ((scaleWin ε R₂ \ scaleWin ε R₁).ncard : ℝ) + (scaleWin ε R₁).ncard =
      (scaleWin ε R₁ ∪ scaleWin ε R₂).ncard := by exact_mod_cast hsplit
  linarith

/-- The logarithmic spread of `R` and `64^σ R` is exactly `|σ|`. -/
theorem s18_logb_spread_shift (σ : ℤ) {R : ℝ} (hR : 0 < R) :
    Real.logb 64 (max R ((64 : ℝ) ^ σ * R)) -
      Real.logb 64 (min R ((64 : ℝ) ^ σ * R)) = |(σ : ℝ)| := by
  have h64 : (0 : ℝ) < (64 : ℝ) ^ σ := zpow_pos (by norm_num) σ
  have hshift : Real.logb 64 ((64 : ℝ) ^ σ * R) = σ + Real.logb 64 R := by
    rw [Real.logb_mul h64.ne' hR.ne', ← Real.rpow_intCast,
      Real.logb_rpow (by norm_num) (by norm_num)]
  rcases le_total R ((64 : ℝ) ^ σ * R) with h | h
  · rw [max_eq_right h, min_eq_left h, hshift]
    have hmono := (Real.logb_le_logb (by norm_num : (1 : ℝ) < 64) hR (mul_pos h64 hR)).mpr h
    have hσ : (0 : ℝ) ≤ σ := by linarith
    rw [abs_of_nonneg hσ]
    ring
  · rw [max_eq_left h, min_eq_right h, hshift]
    have hmono := (Real.logb_le_logb (by norm_num : (1 : ℝ) < 64) (mul_pos h64 hR) hR).mpr h
    have hσ : (σ : ℝ) ≤ 0 := by linarith
    rw [abs_of_nonpos hσ]
    ring

/-- SV-18.24 step 3, deterministic transport of admissible levels (XR-F04).
If every level of `G` moved by the fixed microscopic index `σ` lies in `G'`,
three-quarter density of `G` in `Win(ε,R)` gives density `θ` of `G'` in the
same window once its length absorbs the `|σ|+2` boundary levels. -/
theorem s18_shifted_density_of_density {G G' : Set ℤ} (σ : ℤ)
    (hGG' : ∀ j ∈ G, j + σ ∈ G') {θ ε R : ℝ} (hθ : θ ≤ 3 / 4)
    (hε : 0 < ε) (hε64 : ε < 1 / 64) (hR : 0 < R)
    (hlong : |(σ : ℝ)| + 2 ≤ (3 / 4 - θ) * (Real.logb 64 ε⁻¹ - 1))
    (hG : S18ScaleDensity G ε R) : S18ScaleDensityAt θ G' ε R := by
  let W := scaleWin ε R
  let W' := scaleWin ε ((64 : ℝ) ^ σ * R)
  let A : Set ℤ := {j ∈ W | j ∈ G}
  let A' : Set ℤ := {j ∈ W | j ∈ G'}
  let B : Set ℤ := (fun j => j + σ) '' A
  have hR' : 0 < (64 : ℝ) ^ σ * R := mul_pos (zpow_pos (by norm_num) σ) hR
  have hWfin : W.Finite := s4c_scaleWin_finite hε hR
  have hW'fin : W'.Finite := s4c_scaleWin_finite hε hR'
  have hAfin : A.Finite := hWfin.subset (fun _ hj => hj.1)
  have hBfin : B.Finite := hAfin.image _
  have hBcard : B.ncard = A.ncard := Set.ncard_image_of_injective A (add_left_injective σ)
  have hBW' : B ⊆ W' := by
    rintro _ ⟨j, hj, rfl⟩
    exact s18_scaleWin_shift σ hj.1
  have hinter : B ∩ W ⊆ A' := by
    rintro _ ⟨⟨j, hj, rfl⟩, hjW⟩
    exact ⟨hjW, hGG' j hj.2⟩
  have hdiff : B \ W ⊆ W' \ W := fun j hj => ⟨hBW' hj.1, hj.2⟩
  have hsplit := Set.ncard_inter_add_ncard_sdiff_eq_ncard B W hBfin
  have h1 : (B ∩ W).ncard ≤ A'.ncard :=
    Set.ncard_le_ncard hinter (hWfin.subset (fun _ hj => hj.1))
  have h2 : (B \ W).ncard ≤ (W' \ W).ncard :=
    Set.ncard_le_ncard hdiff (hW'fin.subset sdiff_subset)
  have h3 := s18_scaleWin_sdiff_ncard_le hε hε64 hR hR'
  rw [s18_logb_spread_shift σ hR] at h3
  have hcount := s4c_scaleWin_count hε hε64 hR
  have hsplitR : ((B ∩ W).ncard : ℝ) + (B \ W).ncard = B.ncard := by exact_mod_cast hsplit
  have h1R : ((B ∩ W).ncard : ℝ) ≤ A'.ncard := by exact_mod_cast h1
  have h2R : ((B \ W).ncard : ℝ) ≤ (W' \ W).ncard := by exact_mod_cast h2
  have hBR : (B.ncard : ℝ) = A.ncard := by exact_mod_cast hBcard
  change (3 / 4 : ℝ) * W.ncard ≤ (A.ncard : ℝ) at hG
  change θ * (W.ncard : ℝ) ≤ (A'.ncard : ℝ)
  change ((W' \ W).ncard : ℝ) ≤ |(σ : ℝ)| + 2 at h3
  change Real.logb 64 ε⁻¹ - 1 ≤ (W.ncard : ℝ) at hcount
  have hW : (3 / 4 - θ) * (Real.logb 64 ε⁻¹ - 1) ≤ (3 / 4 - θ) * W.ncard :=
    mul_le_mul_of_nonneg_left hcount (by linarith)
  linarith

/-- The eventual form used to fix the microscopic scale: for a fixed shift
and any target fraction below `3/4`, one cutoff works for every radius. -/
theorem s18_eventually_shifted_density {G G' : Set ℤ} (σ : ℤ)
    (hGG' : ∀ j ∈ G, j + σ ∈ G') {θ : ℝ} (hθ : θ < 3 / 4) :
    ∃ ε₁ : ℝ, 0 < ε₁ ∧ ∀ ε ∈ Ioo 0 ε₁, ∀ R : ℝ, 0 < R →
      S18ScaleDensity G ε R → S18ScaleDensityAt θ G' ε R := by
  have hlog : Tendsto (fun t : ℝ => Real.logb 64 t⁻¹) (𝓝[>] 0) atTop := by
    simpa only [Real.logb_inv, Function.comp_def] using
      (Filter.tendsto_neg_atBot_atTop.comp
        (Real.tendsto_logb_nhdsGT_zero (by norm_num : (1 : ℝ) < 64)))
  have hev : ∀ᶠ ε : ℝ in 𝓝[>] 0, ε < 1 / 64 ∧
      (|(σ : ℝ)| + 2) / (3 / 4 - θ) + 1 ≤ Real.logb 64 ε⁻¹ := by
    filter_upwards [(eventually_lt_nhds (by norm_num : (0 : ℝ) < 1 / 64)).filter_mono
      nhdsWithin_le_nhds, hlog.eventually (eventually_ge_atTop _)] with ε h1 h2
    exact ⟨h1, h2⟩
  obtain ⟨ε₁, hε₁, hball⟩ := (nhdsGT_basis (0 : ℝ)).eventually_iff.mp hev
  refine ⟨ε₁, hε₁, fun ε hε R hR hG => ?_⟩
  obtain ⟨h64, hlarge⟩ := hball hε
  have hgap : 0 < 3 / 4 - θ := by linarith
  apply s18_shifted_density_of_density σ hGG' hθ.le hε.1 h64 hR _ hG
  have hdiv := (div_le_iff₀ hgap).mp
    (by linarith : (|(σ : ℝ)| + 2) / (3 / 4 - θ) ≤ Real.logb 64 ε⁻¹ - 1)
  linarith

/-- SV-18.23 as consumed in SV-18.24 step 3, keeping the fixed microscopic
index shift `σ` of the profile levels (XR-F04). The pointwise count and the
moments are needed only where the profile-level set `Gprof` has density `θ`;
every inner reverse capped `b₂` level moved by `σ` is a profile level (the
amplification at the actual trial radius, SV-18.11/.12). The microscopic
cutoff is shrunk once, before the fixed `ε`, to absorb the shift. -/
theorem s18_fixed_threshold_suppression_of_profile_levels {d : ℕ} {Ω ι β : Type*}
    [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (D E : Ω → ExtMetric (Space d)) (s : ℝ → Ω → ℝ)
    (menu : ℝ → Finset ι) (bins : ℝ → Finset β)
    (event bad : ℝ → ℝ → Set Ω)
    (A : ℝ → ℝ → ι → β → ℕ → Ω → ℝ) (q : ℝ → ℝ → β → ℝ)
    (r k a : ℕ) (Gprof : Set ℤ) (σ : ℤ)
    {C AUp pUp ARev pRev b₂ εMax γ v₀ cCount CM CB Cmoment Ecost θ : ℝ}
    (hpUp : 0 < pUp) (hεMax : 0 < εMax) (hγ : 0 ≤ γ)
    (hv₀ : 0 < v₀) (hcCount : 0 < cCount)
    (hCM : 0 ≤ CM) (hCB : 0 ≤ CB) (hCmoment : 0 ≤ Cmoment)
    (hdecay : 0 < γ * (r : ℝ) - Ecost) (hθ : θ < 3 / 4)
    (htransport : ∀ j ∈ S18CappedGoodLevels P E D s ARev pRev b₂, j + σ ∈ Gprof)
    (hmenu : S18EndpointMenuCardinalityInput menu CM Ecost εMax)
    (hbins : S18BinCardinalityInput bins CB a εMax)
    (hq : ∀ ε ∈ Ioo 0 εMax, ∀ R : ℝ, 0 < R → ∀ b ∈ bins ε, 0 ≤ q ε R b)
    (hA : ∀ ε ∈ Ioo 0 εMax, ∀ R : ℝ, 0 < R →
      ∀ e ∈ menu ε, ∀ b ∈ bins ε, ∀ m ∈ Finset.Icc r k, ∀ ω, 0 ≤ A ε R e b m ω)
    (hpoint : ∀ ε ∈ Ioo 0 εMax, ∀ R : ℝ, 0 < R → S18ScaleDensityAt θ Gprof ε R →
      S18WeightedOutputCountInput (event ε R) (menu ε) (bins ε)
        (A ε R) (q ε R) r k cCount (v₀ / (Real.log ε⁻¹) ^ 2))
    (hmoment : ∀ ε ∈ Ioo 0 εMax, ∀ R : ℝ, 0 < R → S18ScaleDensityAt θ Gprof ε R →
      S18OutputMomentInput P (menu ε) (bins ε) (A ε R) (q ε R) r k Cmoment ε γ)
    (hbad : S18CommonEnvironmentFailureInput P bad pUp εMax)
    (htransfer : S18UpperCappedMenuTransferInput P D E s C AUp εMax event bad) :
    S18FixedThresholdSuppressionInput P D E s C AUp pUp ARev pRev b₂ := by
  obtain ⟨ε₁, hε₁, hshift⟩ := s18_eventually_shifted_density σ htransport hθ
  have hres : ∀ ε ∈ Ioo 0 (min εMax ε₁), ε ∈ Ioo 0 εMax :=
    fun ε hε => ⟨hε.1, hε.2.trans_le (min_le_left _ _)⟩
  have hres₁ : ∀ ε ∈ Ioo 0 (min εMax ε₁), ε ∈ Ioo 0 ε₁ :=
    fun ε hε => ⟨hε.1, hε.2.trans_le (min_le_right _ _)⟩
  exact s18_fixed_threshold_suppression P D E s menu bins event bad A q r k a
    hpUp (lt_min hεMax hε₁) hγ hv₀ hcCount hCM hCB hCmoment hdecay
    (fun ε hε => hmenu ε (hres ε hε)) (fun ε hε => hbins ε (hres ε hε))
    (fun ε hε => hq ε (hres ε hε)) (fun ε hε => hA ε (hres ε hε))
    (fun ε hε R hR hd => hpoint ε (hres ε hε) R hR (hshift ε (hres₁ ε hε) R hR hd))
    (fun ε hε R hR hd => hmoment ε (hres ε hε) R hR (hshift ε (hres₁ ε hε) R hR hd))
    (fun ε hε R hR => hbad ε (hres ε hε) R hR)
    (fun ε hε => htransfer ε (hres ε hε))

open Classical in
/-- The earlier-step conclusions that SV-18.23 consumes at one inner reverse
threshold `b₂`, with the deterministic counting data chosen once for that
`b₂`. This is only the conjunction of the named inputs of `B_Inputs`
(SV-18.3/.10–.12/.14–.19/.21/.22 producers), with numerical side conditions
on the deterministic constants; it asserts neither suppression nor any
probability bound. Output counts are the literal finite event counts
`A_m(h) = #{Z ∈ U : h ∈ Ev_Z}`, so SV-18.22 is applied through the landed
Gaussian helpers (`s18_output_moment_of_pinned_count`), not assumed. -/
def S18SuppressionPredecessors {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (ι β L : Type*) (P : Measure Ω) (h : Ω → Distribution d)
    (D E : Ω → ExtMetric (Space d)) (s : ℝ → Ω → ℝ)
    (C AUp pUp ARev pRev b₂ : ℝ) : Prop :=
  ∃ (menu : ℝ → Finset ι) (bins : ℝ → Finset β) (event bad : ℝ → ℝ → Set Ω)
    (U : ℝ → ℝ → ι → β → ℕ → Finset L)
    (Ev : ℝ → ℝ → ι → β → ℕ → L → Set (Distribution d))
    (F : ℝ → ℝ → ι → β → ℕ → L → C(Space d, ℝ))
    (q : ℝ → ℝ → β → ℝ) (active : ℕ → ℕ) (Gprof : Set ℤ) (σ : ℤ) (r k a : ℕ)
    (εMax θ v₀ cCount CM CB Ecost M α H K κ θ₀ : ℝ),
    -- deterministic constants (SV-18.15/.19/.21/.22 and the SV-18.23 order)
    0 < εMax ∧ θ < 3 / 4 ∧ 0 < v₀ ∧ 0 < cCount ∧ 0 ≤ CM ∧ 0 ≤ CB ∧
    0 < α ∧ α < 1 ∧ 1 ≤ H ∧ 0 ≤ K ∧ 0 ≤ κ ∧ 0 ≤ θ₀ ∧
    (∀ m : ℕ, κ * (m : ℝ) ≤ active m) ∧
    0 ≤ α * κ * θ₀ - 2 * (d : ℝ) * (1 - α) ∧
    0 < (α * κ * θ₀ - 2 * (d : ℝ) * (1 - α)) * (r : ℝ) - Ecost ∧
    -- Borel representatives and the common CM bound of the summed profiles
    (∀ ε R e b m Z, MeasurableSet (Ev ε R e b m Z)) ∧
    (∀ ε R e b m Z, IsCMBounded (F ε R e b m Z) M) ∧
    -- SV-18.15: deterministic bins with `ε^B₀/2 ≤ q ≤ ε^θ₀ < 1`
    (∀ ε ∈ Ioo 0 εMax, ∀ R : ℝ, 0 < R → ∀ b ∈ bins ε,
      0 < q ε R b ∧ q ε R b ≤ 1 ∧ q ε R b ≤ ε ^ θ₀) ∧
    -- SV-18.10–.12 at the admissible trial radii: fixed index shift σ
    (∀ j ∈ S18CappedGoodLevels P E D s ARev pRev b₂, j + σ ∈ Gprof) ∧
    S18EndpointMenuCardinalityInput menu CM Ecost εMax ∧
    S18BinCardinalityInput bins CB a εMax ∧
    (∀ ε ∈ Ioo 0 εMax, ∀ R : ℝ, 0 < R →
      S18LabelUniverseCardInput d (menu ε) (bins ε) r k (U ε R) H ε) ∧
    (∀ ε ∈ Ioo 0 εMax, ∀ R : ℝ, 0 < R → S18ScaleDensityAt θ Gprof ε R →
      S18WeightedOutputCountInput (event ε R) (menu ε) (bins ε)
        (fun e b m ω =>
          (((U ε R e b m).filter (fun Z => h ω ∈ Ev ε R e b m Z)).card : ℝ))
        (q ε R) r k cCount (v₀ / (Real.log ε⁻¹) ^ 2)) ∧
    (∀ ε ∈ Ioo 0 εMax, ∀ R : ℝ, 0 < R → S18ScaleDensityAt θ Gprof ε R →
      S18PinnedShiftedCountInput P h (menu ε) (bins ε) r k (U ε R) (Ev ε R)
        (F ε R) (q ε R) active K) ∧
    S18CommonEnvironmentFailureInput P bad pUp εMax ∧
    S18UpperCappedMenuTransferInput P D E s C AUp εMax event bad

open Classical in
/-- SV-18.23 from its earlier-step inputs only: the fixed-threshold upper
suppression at the inner reverse threshold `b₂`. The SV-18.22 moment bound is
derived here from the pinned shifted count and the landed Gaussian helpers;
the SV-18.24 fixed index shift is retained by
`s18_fixed_threshold_suppression_of_profile_levels`. -/
theorem s18_fixed_threshold_suppression_of_predecessors {d : ℕ} (hd : 2 ≤ d)
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (h : Ω → Distribution d) (hh : IsNormalizedLGF h P) (ι β L : Type*)
    (D E : Ω → ExtMetric (Space d)) (s : ℝ → Ω → ℝ)
    {C AUp pUp ARev pRev b₂ : ℝ} (hpUp : 0 < pUp)
    (hpred : S18SuppressionPredecessors ι β L P h D E s C AUp pUp ARev pRev b₂) :
    S18FixedThresholdSuppressionInput P D E s C AUp pUp ARev pRev b₂ := by
  obtain ⟨menu, bins, event, bad, U, Ev, F, q, active, Gprof, σ, r, k, a,
    εMax, θ, v₀, cCount, CM, CB, Ecost, M, α, H, K, κ, θ₀,
    hεMax, hθ, hv₀, hcCount, hCM, hCB, hα0, hα1, hH, hK, hκ, hθ₀, hactive, hγ, hdecay,
    hEv, hF, hq, htransport, hmenu, hbins, hcard, hpoint, hshift, hbad, htransfer⟩ := hpred
  refine s18_fixed_threshold_suppression_of_profile_levels P D E s menu bins event bad
    (fun ε R e b m ω =>
      (((U ε R e b m).filter (fun Z => h ω ∈ Ev ε R e b m Z)).card : ℝ))
    q r k a Gprof σ hpUp hεMax hγ hv₀ hcCount hCM hCB
    (by positivity : 0 ≤ Real.exp (α / (2 * (1 - α)) * M ^ 2) *
      H ^ ((k : ℝ) * (1 - α)) * K ^ α)
    hdecay hθ htransport hmenu hbins
    (fun ε hε R hR b hb => (hq ε hε R hR b hb).1.le)
    (fun _ _ _ _ _ _ _ _ _ _ _ => Nat.cast_nonneg _)
    hpoint ?_ hbad htransfer
  intro ε hε R hR hdens
  exact s18_output_moment_of_pinned_count hd P h hh (menu ε) (bins ε) r k (U ε R) (Ev ε R)
    (hEv ε R) (F ε R) (q ε R) active (hF ε R) hα0 hα1 hH hK hε.1 hκ hθ₀ hactive
    (hq ε hε R hR) (hcard ε hε R hR) (hshift ε hε R hR hdens)

/-- The exact buffered threshold used by SV-18.5 lies below the optimal
constant and above the capped threshold, with a positive strict reserve. -/
theorem s18_density_buffer_threshold {C c aH AH : ℝ}
    (_hC : 0 < C) (hc : C / 2 ≤ c) (hcC : c < C)
    (ha : 0 < aH) (haA : aH ≤ AH) :
    let v := C - (C - c) * aH / AH / 8
    0 < v ∧ v < C ∧ c ≤ v := by
  have hA : 0 < AH := ha.trans_le haA
  have hg : 0 < (C - c) * aH / AH := div_pos (mul_pos (sub_pos.mpr hcC) ha) hA
  have hgC : (C - c) * aH / AH ≤ C - c := by
    apply (div_le_iff₀ hA).mpr
    exact mul_le_mul_of_nonneg_left haA (sub_nonneg.mpr hcC.le)
  dsimp
  constructor
  · linarith
  constructor <;> linarith

/-- Decreasing a buffered ratio threshold preserves its literal path witness. -/
theorem s18_bufferedWitness_mono {X : Type*} [MetricSpace X]
    {D E : ExtMetric X} {K : Set X} {c v s a A ρ e : ℝ} (hcv : c ≤ v)
    (h : BufferedWitness D E K v s a A ρ e) :
    BufferedWitness D E K c s a A ρ e := by
  obtain ⟨hρ, he, L, P, hpos, hlo, hhi, hgeo, hunit, hcont, hratio, hclear, hend⟩ := h
  refine ⟨hρ, he, L, P, hpos, hlo, hhi, hgeo, hunit, hcont, ?_, hclear, hend⟩
  exact (mul_le_mul' (ENNReal.ofReal_le_ofReal hcv) le_rfl).trans_lt hratio

/-- The nested-density repair in SV-18.24. Both optimality directions are
consumed. The uniform inner cutoff comes from the capped-to-buffered output,
not from a supposed density statement on arbitrary fixed sliding windows.

All conditional inputs are conclusions of the earlier numbered blueprint
steps named in `B_Inputs`. This is also applicable to the exactly covariant
comparable case when its predecessors supply these same estimates. -/
theorem s18_optimal_constants_equal {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (D E : Ω → ExtMetric (Space d)) (s : ℝ → Ω → ℝ)
    {c C aUp AUp pUp aRev ARev pRev : ℝ}
    (hc : 0 < c) (hcC : c ≤ C)
    (haUp : 0 < aUp) (haAUp : aUp ≤ AUp) (hpUp : 0 < pUp)
    (haRev : 0 < aRev) (haARev : aRev ≤ ARev) (hpRev : 0 < pRev)
    (hoptUp : S18OptimalBufferedWitnessInput P D E s C)
    (hoptRev : S18OptimalBufferedWitnessInput P E D s c⁻¹)
    (hdensityUp : S18UniformCappedDensityInput P D E s C aUp AUp pUp)
    (hdensityRev : S18UniformCappedDensityInput P E D s c⁻¹ aRev ARev pRev)
    (hbufferRev : S18CappedToBufferedInput P E D s c⁻¹ ARev pRev)
    (hsuppression : ∀ b₂ : ℝ, C⁻¹ < b₂ → c⁻¹ / 2 ≤ b₂ → b₂ < c⁻¹ →
      S18FixedThresholdSuppressionInput P D E s C AUp pUp ARev pRev b₂) :
    S18OptimalConstantsEqualInput c C := by
  change c = C
  apply le_antisymm hcC
  by_contra hnot
  have hgap : c < C := lt_of_not_ge hnot
  have hC : 0 < C := hc.trans_le hcC
  have hcInv : 0 < c⁻¹ := inv_pos.mpr hc
  have hInv : C⁻¹ < c⁻¹ := (inv_lt_inv₀ hC hc).mpr hgap
  obtain ⟨b₂, hb₂low, hb₂high⟩ := exists_between
    (max_lt hInv (by linarith : c⁻¹ / 2 < c⁻¹))
  have hb₂half : c⁻¹ / 2 ≤ b₂ := (le_max_right _ _).trans hb₂low.le
  have hb₂C : C⁻¹ < b₂ := (le_max_left _ _).trans_lt hb₂low
  let vInner := c⁻¹ - (c⁻¹ - b₂) * aRev / ARev / 8
  have hvInner := s18_density_buffer_threshold hcInv hb₂half hb₂high haRev haARev
  obtain ⟨w, hwlow, hwhigh⟩ := exists_between
    (max_lt hvInner.2.1 (by linarith : c⁻¹ / 2 < c⁻¹))
  have hwhalf : c⁻¹ / 2 ≤ w := (le_max_right _ _).trans hwlow.le
  have hvw : vInner ≤ w := (le_max_left _ _).trans hwlow.le
  obtain ⟨aB, AB, ρB, ρE, haB, hAB, hρB, hρE, hconvert⟩ := hbufferRev
  obtain ⟨εInner, hεInner, hinner⟩ := hdensityRev b₂ hb₂half hb₂high
    (pRev / 2) aB AB ρB ρE (by positivity) haB hAB hρB hρE
  obtain ⟨ε, hε, hεsmall, u, huhalf, huhigh, hsuppress⟩ :=
    hsuppression b₂ hb₂C hb₂half hb₂high εInner hεInner
  have hεI : ε ∈ Ioo 0 εInner := ⟨hε, hεsmall.trans_le (min_le_right _ _)⟩
  let GRev := S18CappedGoodLevels P E D s ARev pRev w
  let GUp := S18CappedGoodLevels P D E s AUp pUp u
  have hsuppressRev (j : ℤ) (hj : j ∈ GRev) :
      S18CappedProbability P D E s AUp u ((64 : ℝ) ^ j) < ENNReal.ofReal (pUp / 2) := by
    have hR : 0 < (64 : ℝ) ^ j := zpow_pos (by norm_num) _
    have hbuffer := hconvert w hwhalf hwhigh _ hR hj
    have hbufferInner : ENNReal.ofReal (pRev / 2) ≤
        S18BufferedProbability P E D s vInner aB AB ρB ρE ((64 : ℝ) ^ j) := by
      apply hbuffer.trans
      apply measure_mono
      intro ω hω
      exact s18_bufferedWitness_mono hvw hω
    exact hsuppress _ hR (hinner _ hR hbufferInner ε hεI)
  have hvOuter := s18_density_buffer_threshold hcInv hwhalf hwhigh haRev haARev
  obtain ⟨RRev, pB, aB', AB', ρB', ρE', hRRev, hpB, haB', hAB', hρB', hρE', hbuffer⟩ :=
    hoptRev _ hvOuter.1 hvOuter.2.1
  obtain ⟨tRev, htRev, houterRev⟩ := hdensityRev w hwhalf hwhigh
    pB aB' AB' ρB' ρE' hpB haB' hAB' hρB' hρE'
  have hrev : ∀ t ∈ Ioo 0 tRev, S18ScaleDensity GRev t RRev :=
    houterRev RRev hRRev hbuffer
  have hvUp := s18_density_buffer_threshold hC huhalf huhigh haUp haAUp
  obtain ⟨RUp, pBup, aBup, ABup, ρBup, ρEup, hRUp, hpBup, haBup, hABup,
      hρBup, hρEup, hbufferUp⟩ := hoptUp _ hvUp.1 hvUp.2.1
  obtain ⟨tUp, htUp, houterUp⟩ := hdensityUp u huhalf huhigh
    pBup aBup ABup ρBup ρEup hpBup haBup hABup hρBup hρEup
  have hup : ∀ t ∈ Ioo 0 tUp, S18ScaleDensity GUp t RUp :=
    houterUp RUp hRUp hbufferUp
  obtain ⟨j, hjRev, hjUp⟩ := s18_eventually_dense_sets_intersect
    hRRev hRUp htRev htUp hrev hup
  have hcontra := hjUp.trans_lt (hsuppressRev j hjRev)
  have hp : ENNReal.ofReal (pUp / 2) < ENNReal.ofReal pUp :=
    (ENNReal.ofReal_lt_ofReal_iff hpUp).mpr (by linarith)
  exact (lt_irrefl _ (hcontra.trans hp))

end PositiveQMetric

#print axioms PositiveQMetric.s18_outer_windows_intersect
#print axioms PositiveQMetric.s18_eventually_dense_sets_intersect

#print axioms PositiveQMetric.s18_optimal_constants_equal
#print axioms PositiveQMetric.s18_scaleWin_shift
#print axioms PositiveQMetric.s18_scaleWin_union_ncard_le
#print axioms PositiveQMetric.s18_scaleWin_sdiff_ncard_le
#print axioms PositiveQMetric.s18_logb_spread_shift
#print axioms PositiveQMetric.s18_shifted_density_of_density
#print axioms PositiveQMetric.s18_eventually_shifted_density
#print axioms PositiveQMetric.s18_fixed_threshold_suppression_of_profile_levels
#print axioms PositiveQMetric.s18_fixed_threshold_suppression_of_predecessors
