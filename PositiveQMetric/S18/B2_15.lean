import PositiveQMetric.S18.B2_Inputs
import HigherDimLQGMetric.Freq.ScaleCount

/-!
# SV-18.15: the counting clauses of the microscopic covering (second backward prover)

Blueprint `SV-18.15`, Proposition 13.31, (13.26), paper text lines 4411–4423
(PDF p. 83):

> On one common event of probability `≥1−ζ`, intersect admissible profile
> levels, span-envelope levels and crossing levels. Their densities leave a
> fixed positive fraction of levels. [...] Bin by geometric radius
> (`O(log ε⁻¹)` choices), one disjoint spatial color (bounded number), one
> profile (fixed finite number), and dyadic unit (`O(log ε⁻¹)` choices). A bin
> has `N` labels, `s_i∈[qS,2qS]` [...] `ε^B₀/2≤q≤ε^θ₀<1`. [...] At fixed
> radius/color/profile the deterministic candidate grid has cardinality
> `≤ H ε^(−2d)`.

The forward prover's `MicroscopicBin.lean` proves the covering sum and the
heavy-bin pigeonhole. This file proves the remaining counting clauses and
discharges two of PR-SV-18-B's inputs:

* `s18b2_density_triple_inter` — three level sets of densities `θ₁,θ₂,θ₃` in
  one window intersect with density `θ₁+θ₂+θ₃−2` (`S18ScaleDensityAt`);
* `s18b2_scaleWin_offset` — the levels of `Win(ε,R)` are indexed by
  `0,…,⌊log₆₄ ε⁻¹⌋`, uniformly in `R`;
* `s18b2_dyadic_index` — a unit ratio `x ∈ [ε^{B₀}, ε^{θ₀}]` lies in the dyadic
  bin `q = 2^{-n}`, `q ≤ x ≤ 2q`, with `n ≤ ⌊B₀ log₂ ε⁻¹⌋+1` and
  `ε^{B₀}/2 ≤ q ≤ ε^{θ₀}`;
* `s18b2Bins`, `s18b2_bin_cardinality` — the deterministic bins (radius index,
  colour, profile, dyadic index) number at most `C_B (log ε⁻¹)²`: PR-SV-18-B's
  `S18BinCardinalityInput` with `a = 2`;
* `s18b2_grid_card` — the candidate grid of mesh `ηr`, `r ≥ ε²R`, in a cube of
  radius `AR` has at most `(2A/η+1)^d ε^{−2d}` points;
* `s18b2_label_universe_card` — the size-`m` universe `powersetCard m` of a grid
  with `≤ Hε^{−2d}` points has `≤ (Hε^{−2d})^m` members: PR-SV-18-B's
  `S18LabelUniverseCardInput`.
-/

set_option autoImplicit false
noncomputable section
open Set

namespace PositiveQMetric

/-! ## Density of the triple intersection -/

/-- SV-18.15: in one finite window, three level sets of densities `θ₁, θ₂, θ₃`
intersect with density at least `θ₁+θ₂+θ₃−2`. -/
theorem s18b2_density_triple_inter (W G₁ G₂ G₃ : Set ℤ) (hW : W.Finite) {θ₁ θ₂ θ₃ : ℝ}
    (h₁ : θ₁ * W.ncard ≤ ({j ∈ W | j ∈ G₁} : Set ℤ).ncard)
    (h₂ : θ₂ * W.ncard ≤ ({j ∈ W | j ∈ G₂} : Set ℤ).ncard)
    (h₃ : θ₃ * W.ncard ≤ ({j ∈ W | j ∈ G₃} : Set ℤ).ncard) :
    (θ₁ + θ₂ + θ₃ - 2) * W.ncard ≤ ({j ∈ W | j ∈ G₁ ∩ G₂ ∩ G₃} : Set ℤ).ncard := by
  classical
  set T := hW.toFinset
  have hset : ∀ p : ℤ → Prop, [DecidablePred p] →
      (({j ∈ W | p j} : Set ℤ).ncard : ℝ) = ((T.filter p).card : ℝ) := by
    intro p _
    have : ({j ∈ W | p j} : Set ℤ) = ↑(T.filter p) := by
      ext j; simp [T]
    rw [this, Set.ncard_coe_finset]
  have hWT : (W.ncard : ℝ) = (T.card : ℝ) := by
    rw [← Set.ncard_coe_finset, hW.coe_toFinset]
  rw [hset] at h₁ h₂ h₃ ⊢
  rw [hWT] at h₁ h₂ h₃ ⊢
  have hc : ∀ p : ℤ → Prop, [DecidablePred p] →
      ((T.filter p).card : ℝ) + ((T.filter (fun j => ¬ p j)).card : ℝ) = T.card := by
    intro p _
    exact_mod_cast Finset.card_filter_add_card_filter_not p
  have hsub : T.filter (fun j => ¬ (j ∈ G₁ ∩ G₂ ∩ G₃)) ⊆
      T.filter (fun j => ¬ j ∈ G₁) ∪ T.filter (fun j => ¬ j ∈ G₂) ∪
        T.filter (fun j => ¬ j ∈ G₃) := by
    intro j hj
    simp only [Finset.mem_filter, Finset.mem_union, Set.mem_inter_iff] at hj ⊢
    tauto
  have hle := (Finset.card_le_card hsub).trans
    ((Finset.card_union_le _ _).trans (Nat.add_le_add_right (Finset.card_union_le _ _) _))
  have hle' : ((T.filter (fun j => ¬ (j ∈ G₁ ∩ G₂ ∩ G₃))).card : ℝ) ≤
      ((T.filter (fun j => ¬ j ∈ G₁)).card : ℝ) + (T.filter (fun j => ¬ j ∈ G₂)).card +
        (T.filter (fun j => ¬ j ∈ G₃)).card := by exact_mod_cast hle
  have e0 := hc (fun j => j ∈ G₁ ∩ G₂ ∩ G₃)
  have e1 := hc (fun j => j ∈ G₁)
  have e2 := hc (fun j => j ∈ G₂)
  have e3 := hc (fun j => j ∈ G₃)
  linarith

/-! ## Radius levels and dyadic units -/

/-- The levels of `Win(ε,R)` are `⌈log₆₄(ε²R)⌉ + i`, `0 ≤ i ≤ ⌊log₆₄ ε⁻¹⌋`. -/
theorem s18b2_scaleWin_offset {ε R : ℝ} (hε : 0 < ε) (hε1 : ε < 1) (hR : 0 < R)
    {j : ℤ} (hj : j ∈ HigherDimLQGMetric.scaleWin ε R) :
    0 ≤ j - ⌈Real.logb 64 (ε ^ 2 * R)⌉ ∧
      (j - ⌈Real.logb 64 (ε ^ 2 * R)⌉).toNat < ⌊Real.logb 64 ε⁻¹⌋₊ + 1 := by
  rw [HigherDimLQGMetric.s4c_scaleWin_eq_Icc hε hR] at hj
  obtain ⟨hlo, hhi⟩ := hj
  set x := Real.logb 64 (ε ^ 2 * R)
  set y := Real.logb 64 (ε * R)
  have hdiff : y - x = Real.logb 64 ε⁻¹ := by
    have hε0 : ε ≠ 0 := hε.ne'
    simp only [x, y]
    rw [← Real.logb_div (by positivity) (by positivity)]
    congr 1
    field_simp
  have hpos : 0 ≤ Real.logb 64 ε⁻¹ :=
    Real.logb_nonneg (by norm_num) (one_le_inv_iff₀.mpr ⟨hε, hε1.le⟩)
  refine ⟨by omega, ?_⟩
  have h1 : ((j - ⌈x⌉ : ℤ) : ℝ) ≤ y - x := by
    have := Int.floor_le y
    have := Int.le_ceil x
    have : (j : ℝ) ≤ ⌊y⌋ := by exact_mod_cast hhi
    push_cast
    linarith
  have h2 : j - ⌈x⌉ ≤ ⌊Real.logb 64 ε⁻¹⌋ := by
    rw [← hdiff]
    exact Int.le_floor.mpr h1
  have h3 : (⌊Real.logb 64 ε⁻¹⌋ : ℤ) = ((⌊Real.logb 64 ε⁻¹⌋₊ : ℕ) : ℤ) :=
    (Int.natCast_floor_eq_floor hpos).symm
  omega

/-- SV-18.15, dyadic unit bins: a unit ratio `x ∈ [ε^{B₀}, ε^{θ₀}]`, `0<ε<1`,
`θ₀ ≥ 0`, lies in the dyadic bin `q = 2^{-n}` (`q ≤ x ≤ 2q`) of index
`n = ⌈log₂ x⁻¹⌉ ≤ ⌊B₀ log₂ ε⁻¹⌋ + 1`, and `ε^{B₀}/2 ≤ q ≤ ε^{θ₀}`. -/
theorem s18b2_dyadic_index {ε B₀ θ₀ x : ℝ} (hε : 0 < ε) (hε1 : ε < 1) (_hB₀ : 0 ≤ B₀)
    (hlo : ε ^ B₀ ≤ x) (hhi : x ≤ ε ^ θ₀) (hθ₀ : 0 ≤ θ₀) :
    let n := ⌈Real.logb 2 x⁻¹⌉₊
    (2 : ℝ)⁻¹ ^ n ≤ x ∧ x ≤ 2 * (2 : ℝ)⁻¹ ^ n ∧
      n < ⌊B₀ * Real.logb 2 ε⁻¹⌋₊ + 2 ∧
      ε ^ B₀ / 2 ≤ (2 : ℝ)⁻¹ ^ n ∧ (2 : ℝ)⁻¹ ^ n ≤ ε ^ θ₀ := by
  intro n
  have hx0 : 0 < x := lt_of_lt_of_le (Real.rpow_pos_of_pos hε _) hlo
  have hx1 : x ≤ 1 := hhi.trans (Real.rpow_le_one hε.le hε1.le hθ₀)
  have hlog0 : 0 ≤ Real.logb 2 x⁻¹ :=
    Real.logb_nonneg (by norm_num) (one_le_inv_iff₀.mpr ⟨hx0, hx1⟩)
  have hpow : ∀ t : ℝ, (2 : ℝ) ^ (Real.logb 2 t) = t ∨ t ≤ 0 := by
    intro t
    rcases le_or_gt t 0 with h | h
    · exact Or.inr h
    · exact Or.inl (Real.rpow_logb (by norm_num) (by norm_num) h)
  have hinvx : (2 : ℝ) ^ (Real.logb 2 x⁻¹) = x⁻¹ :=
    Real.rpow_logb (by norm_num) (by norm_num) (inv_pos.mpr hx0)
  have hnpow : ((2 : ℝ)⁻¹) ^ n = ((2 : ℝ) ^ (n : ℝ))⁻¹ := by
    rw [inv_pow, Real.rpow_natCast]
  -- `2^n ≥ x⁻¹`
  have hge : x⁻¹ ≤ (2 : ℝ) ^ (n : ℝ) := by
    rw [← hinvx]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (Nat.le_ceil _)
  -- `2^(n-1) < x⁻¹`
  have hlt : (n : ℝ) < Real.logb 2 x⁻¹ + 1 := Nat.ceil_lt_add_one hlog0
  have hle2 : (2 : ℝ) ^ (n : ℝ) < 2 * x⁻¹ := by
    calc (2 : ℝ) ^ (n : ℝ) < (2 : ℝ) ^ (Real.logb 2 x⁻¹ + 1) :=
          Real.rpow_lt_rpow_of_exponent_lt (by norm_num) hlt
      _ = 2 * x⁻¹ := by rw [Real.rpow_add (by norm_num), hinvx, Real.rpow_one]; ring
  have h2n : 0 < (2 : ℝ) ^ (n : ℝ) := by positivity
  have hq1 : ((2 : ℝ)⁻¹) ^ n ≤ x := by
    rw [hnpow]
    calc ((2 : ℝ) ^ (n : ℝ))⁻¹ ≤ (x⁻¹)⁻¹ := inv_anti₀ (inv_pos.mpr hx0) hge
      _ = x := inv_inv x
  have hq2 : x ≤ 2 * ((2 : ℝ)⁻¹) ^ n := by
    rw [hnpow]
    have : x * (2 : ℝ) ^ (n : ℝ) < 2 := by
      have := mul_lt_mul_of_pos_left hle2 hx0
      rwa [show x * (2 * x⁻¹) = 2 by field_simp] at this
    rw [← div_eq_mul_inv, le_div_iff₀ h2n]
    linarith
  refine ⟨hq1, hq2, ?_, ?_, hq1.trans hhi⟩
  · -- `x⁻¹ ≤ ε^{-B₀}`, so `log₂ x⁻¹ ≤ B₀ log₂ ε⁻¹`
    have hxinv : x⁻¹ ≤ ε⁻¹ ^ B₀ := by
      rw [Real.inv_rpow hε.le]
      exact inv_anti₀ (Real.rpow_pos_of_pos hε _) hlo
    have hlogle : Real.logb 2 x⁻¹ ≤ B₀ * Real.logb 2 ε⁻¹ := by
      rw [← Real.logb_rpow_eq_mul_logb_of_pos (inv_pos.mpr hε)]
      exact Real.logb_le_logb_of_le (by norm_num) (inv_pos.mpr hx0) hxinv
    have hB0 : 0 ≤ B₀ * Real.logb 2 ε⁻¹ := hlog0.trans hlogle
    have : (n : ℝ) < ⌊B₀ * Real.logb 2 ε⁻¹⌋₊ + 2 := by
      have := Nat.lt_floor_add_one (B₀ * Real.logb 2 ε⁻¹)
      linarith
    exact_mod_cast this
  · have : ε ^ B₀ / 2 ≤ x / 2 := by linarith
    linarith

/-- SV-18.15, the deterministic bins: relative radius index, spatial colour,
profile and dyadic unit index. -/
def s18b2Bins (nc J : ℕ) (B₀ ε : ℝ) : Finset (ℕ × Fin nc × Fin J × ℕ) :=
  Finset.range (⌊Real.logb 64 ε⁻¹⌋₊ + 1) ×ˢ (Finset.univ : Finset (Fin nc)) ×ˢ
    (Finset.univ : Finset (Fin J)) ×ˢ Finset.range (⌊B₀ * Real.logb 2 ε⁻¹⌋₊ + 2)

/-- SV-18.15: the bins number at most `C_B (log ε⁻¹)²` for `0 < ε < e⁻¹`, with
`C_B = nc · J · (1/log 64 + 1) · (B₀/log 2 + 2)`; this is PR-SV-18-B's
`S18BinCardinalityInput` with exponent `a = 2`. -/
theorem s18b2_bin_cardinality (nc J : ℕ) {B₀ : ℝ} (hB₀ : 0 ≤ B₀) :
    S18BinCardinalityInput (s18b2Bins nc J B₀)
      (nc * J * (1 / Real.log 64 + 1) * (B₀ / Real.log 2 + 2)) 2 (Real.exp (-1)) := by
  intro ε hε
  obtain ⟨hε0, hε1⟩ := hε
  have hlog : 1 ≤ Real.log ε⁻¹ := by
    rw [Real.log_inv, le_neg]
    have := Real.log_lt_log hε0 hε1
    rw [Real.log_exp] at this
    linarith
  have hl64 : 0 < Real.log 64 := Real.log_pos (by norm_num)
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hε1' : ε < 1 := hε1.trans (by
    have := Real.exp_lt_exp.mpr (show (-1 : ℝ) < 0 by norm_num)
    rwa [Real.exp_zero] at this)
  have hpos64 : 0 ≤ Real.logb 64 ε⁻¹ :=
    Real.logb_nonneg (by norm_num) (one_le_inv_iff₀.mpr ⟨hε0, hε1'.le⟩)
  have hpos2 : 0 ≤ Real.logb 2 ε⁻¹ :=
    Real.logb_nonneg (by norm_num) (one_le_inv_iff₀.mpr ⟨hε0, hε1'.le⟩)
  have hr : ((⌊Real.logb 64 ε⁻¹⌋₊ + 1 : ℕ) : ℝ) ≤ (1 / Real.log 64 + 1) * Real.log ε⁻¹ := by
    push_cast
    have h1 : (⌊Real.logb 64 ε⁻¹⌋₊ : ℝ) ≤ Real.logb 64 ε⁻¹ := Nat.floor_le hpos64
    have e : Real.logb 64 ε⁻¹ = 1 / Real.log 64 * Real.log ε⁻¹ := by
      rw [Real.logb]; ring
    have h2 : 0 ≤ 1 / Real.log 64 := by positivity
    nlinarith
  have hd : ((⌊B₀ * Real.logb 2 ε⁻¹⌋₊ + 2 : ℕ) : ℝ) ≤ (B₀ / Real.log 2 + 2) * Real.log ε⁻¹ := by
    push_cast
    have h1 : (⌊B₀ * Real.logb 2 ε⁻¹⌋₊ : ℝ) ≤ B₀ * Real.logb 2 ε⁻¹ :=
      Nat.floor_le (mul_nonneg hB₀ hpos2)
    have e : B₀ * Real.logb 2 ε⁻¹ = B₀ / Real.log 2 * Real.log ε⁻¹ := by
      rw [Real.logb]; ring
    nlinarith
  simp only [s18b2Bins, Finset.card_product, Finset.card_range, Finset.card_univ,
    Fintype.card_fin]
  push_cast
  have h0 : (0 : ℝ) ≤ (⌊Real.logb 64 ε⁻¹⌋₊ : ℝ) + 1 := by positivity
  have h0' : (0 : ℝ) ≤ (⌊B₀ * Real.logb 2 ε⁻¹⌋₊ : ℝ) + 2 := by positivity
  have hr' : (⌊Real.logb 64 ε⁻¹⌋₊ : ℝ) + 1 ≤ (1 / Real.log 64 + 1) * Real.log ε⁻¹ := by
    exact_mod_cast hr
  have hd' : (⌊B₀ * Real.logb 2 ε⁻¹⌋₊ : ℝ) + 2 ≤ (B₀ / Real.log 2 + 2) * Real.log ε⁻¹ := by
    exact_mod_cast hd
  have hnc : (0 : ℝ) ≤ (nc : ℝ) * J := by positivity
  calc ((⌊Real.logb 64 ε⁻¹⌋₊ : ℝ) + 1) * ((nc : ℝ) * (J * ((⌊B₀ * Real.logb 2 ε⁻¹⌋₊ : ℝ) + 2)))
      = ((nc : ℝ) * J) * (((⌊Real.logb 64 ε⁻¹⌋₊ : ℝ) + 1) *
          ((⌊B₀ * Real.logb 2 ε⁻¹⌋₊ : ℝ) + 2)) := by ring
    _ ≤ ((nc : ℝ) * J) * (((1 / Real.log 64 + 1) * Real.log ε⁻¹) *
          ((B₀ / Real.log 2 + 2) * Real.log ε⁻¹)) := by
        apply mul_le_mul_of_nonneg_left _ hnc
        exact mul_le_mul hr' hd' h0' (by positivity)
    _ = (nc : ℝ) * J * (1 / Real.log 64 + 1) * (B₀ / Real.log 2 + 2) *
          Real.log ε⁻¹ ^ 2 := by ring

/-! ## The candidate grid and the label universe -/

/-- SV-18.15, the candidate grid: the lattice points of `ℤ^d` in the sup-norm cube
of radius `M`; placed at mesh `ηr` it covers the cube of radius `ηrM`. -/
def s18b2Grid (d M : ℕ) : Finset (Fin d → ℤ) :=
  Fintype.piFinset fun _ => Finset.Icc (-(M : ℤ)) M

/-- SV-18.15: with `M = ⌊AR/(ηr)⌋` and `r ≥ ε²R`, `0<ε≤1`, the candidate grid has
at most `(2A/η+1)^d ε^{−2d}` points. -/
theorem s18b2_grid_card (d : ℕ) {A η r R ε : ℝ} (hA : 0 ≤ A) (hη : 0 < η) (hr : 0 < r)
    (hR : 0 < R) (hε : 0 < ε) (hε1 : ε ≤ 1) (hrε : ε ^ 2 * R ≤ r) :
    ((s18b2Grid d ⌊A * R / (η * r)⌋₊).card : ℝ) ≤
      (2 * A / η + 1) ^ d * ε ^ (-2 * (d : ℝ)) := by
  have hM := Nat.floor_le (by positivity : 0 ≤ A * R / (η * r))
  have hratio : A * R / (η * r) ≤ A / η * ε ^ (-(2 : ℝ)) := by
    rw [Real.rpow_neg hε.le, div_le_iff₀ (by positivity)]
    have hε2 : (0 : ℝ) < ε ^ (2 : ℝ) := by positivity
    rw [show ε ^ (2 : ℝ) = ε ^ (2 : ℕ) by norm_cast]
    have : A * R * (ε ^ 2)⁻¹⁻¹ ≤ A / η * (η * r) * 1 := by
      rw [inv_inv]
      have h1 : A * R * ε ^ 2 ≤ A * r := by
        calc A * R * ε ^ 2 = A * (ε ^ 2 * R) := by ring
          _ ≤ A * r := mul_le_mul_of_nonneg_left hrε hA
      have h2 : A / η * (η * r) = A * r := by field_simp
      rw [h2, mul_one]; exact h1
    calc A * R = A * R * (ε ^ 2)⁻¹⁻¹ * (ε ^ 2)⁻¹ := by field_simp
      _ ≤ A / η * (η * r) * 1 * (ε ^ 2)⁻¹ := by
          apply mul_le_mul_of_nonneg_right this (by positivity)
      _ = A / η * (ε ^ 2)⁻¹ * (η * r) := by ring
  have hεinv : 1 ≤ ε ^ (-(2 : ℝ)) := Real.one_le_rpow_of_pos_of_le_one_of_nonpos hε hε1
    (by norm_num)
  have hside : ((2 * ⌊A * R / (η * r)⌋₊ + 1 : ℕ) : ℝ) ≤ (2 * A / η + 1) * ε ^ (-(2 : ℝ)) := by
    push_cast
    have : 2 * A / η * ε ^ (-(2 : ℝ)) = 2 * (A / η * ε ^ (-(2 : ℝ))) := by ring
    nlinarith
  have hcard : (s18b2Grid d ⌊A * R / (η * r)⌋₊).card = (2 * ⌊A * R / (η * r)⌋₊ + 1) ^ d := by
    simp only [s18b2Grid, Fintype.card_piFinset, Int.card_Icc, Finset.prod_const,
      Finset.card_univ, Fintype.card_fin]
    congr 1
    omega
  rw [hcard]
  push_cast
  calc ((2 : ℝ) * ⌊A * R / (η * r)⌋₊ + 1) ^ d ≤ ((2 * A / η + 1) * ε ^ (-(2 : ℝ))) ^ d := by
        apply pow_le_pow_left₀ (by positivity)
        exact_mod_cast hside
    _ = (2 * A / η + 1) ^ d * ε ^ (-2 * (d : ℝ)) := by
        rw [mul_pow, ← Real.rpow_natCast (ε ^ (-(2 : ℝ))), ← Real.rpow_mul hε.le]

/-- SV-18.15 → PR-SV-18-B's `S18LabelUniverseCardInput`: if every grid has at most
`Hε^{−2d}` points, the size-`m` universes `powersetCard m` have at most
`(Hε^{−2d})^m` members. -/
theorem s18b2_label_universe_card {ι β G : Type*} (d : ℕ) (menu : Finset ι)
    (bins : Finset β) (r k : ℕ) (grid : ι → β → Finset G) {H ε : ℝ}
    (hgrid : ∀ e ∈ menu, ∀ b ∈ bins, ((grid e b).card : ℝ) ≤ H * ε ^ (-2 * (d : ℝ))) :
    S18LabelUniverseCardInput d menu bins r k
      (fun e b m => (grid e b).powersetCard m) H ε := by
  intro e he b hb m _
  rw [Finset.card_powersetCard]
  calc (((grid e b).card.choose m : ℕ) : ℝ) ≤ (((grid e b).card ^ m : ℕ) : ℝ) := by
        exact_mod_cast Nat.choose_le_pow _ _
    _ = ((grid e b).card : ℝ) ^ m := by push_cast; ring
    _ ≤ (H * ε ^ (-2 * (d : ℝ))) ^ m :=
        pow_le_pow_left₀ (Nat.cast_nonneg _) (hgrid e he b hb) m

end PositiveQMetric

#print axioms PositiveQMetric.s18b2_density_triple_inter
#print axioms PositiveQMetric.s18b2_scaleWin_offset
#print axioms PositiveQMetric.s18b2_dyadic_index
#print axioms PositiveQMetric.s18b2_bin_cardinality
#print axioms PositiveQMetric.s18b2_grid_card
#print axioms PositiveQMetric.s18b2_label_universe_card
