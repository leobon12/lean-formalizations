import PositiveQMetric.S08.GeodAttachDensity

/-!
# T08-GA (3/4): the collar menus and `S08CollarGeodesicMenuInput`

* `t08gaPt₁ p D c R w`, `t08gaPt₂ p D c R w`: the scaled dyadic points `R·w` of the inner collar
  (`1/2 ≤ ρ(w) ≤ 5/4`) and of the outer collar (`7/4 ≤ ρ(w) ≤ 5/2`), with a default point of the
  collar otherwise (separated collars, `t08ga_pt_sep`: distance `≥ R/2`); for `R = 0` all menu
  points are `0` and `U_i 0 = K_{0,0} = {0}` (QAUDIT-9 §5's `R = 0` note); `t08gaU₁ = t08gaU₂ = K_{0,R}` (the largest region the consumer accepts,
  `U_i R ⊆ K_{0,R}`). Side conditions for the consumer: `t08ga_pt₁_mem`, `t08ga_pt₂_mem`,
  `t08ga_pt_ne`, `t08ga_pt_sep`, `t08ga_U₁_sub`, `t08ga_U₂_sub`.
* `t08ga_menu_card`: `|s08gaMenu d M| ≤ 2^{(12M+23)(d+1)}`.
* `t08ga_meshCore`: `S18MeshCoreAttachmentInput` for every contact class of the band
  `R ≤ ρ ≤ 2R` lying on a parent of length `≤ A s_R`, with `Occ R` = "the access conclusion at
  every window `M ≥ M₀`" (`t08ga_goodR`), menus `s08gaMenu d M(δ)` with
  `M(δ) = 2(n₁ + b N(δ)) + 4`, `2^{-N(δ)} < δ`, and `Att = {δ ∈ (0,1)}` (no tail).
* **`t08ga_collarGeodesicMenuInput_of_local`**: `S08CollarGeodesicMenuInput p D c (t08gaPt₁ p D c)
  (t08gaPt₂ p D c) (t08gaU₁ p D c) (t08gaU₂ p D c)` for every canonical PreStrong `D` and **every**
  unit profile `c` (the access cost is relative to the parent length, so the unit cancels; the
  dilation uses `D`'s own rescaling profile from `i11_exists_rescalingProfile`), from the transfer
  bundle, `UniformEstimates p` and `S08GALocalVertexShellInput p`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory LQGMetric.MetricGeometry
open scoped ENNReal NNReal

namespace PositiveQMetric

open Assembly Interfaces

variable {p : Parameters}

/-! ### The collar menu points and regions -/

open Classical in
/-- Inner collar menu points: `R·w` for `1/2 ≤ ρ(w) ≤ 5/4`, else the default `R·(1,…,1)`. -/
def t08gaPt₁ (p : Parameters) : Rule p → (ℝ → ℝ) → ℝ → (Fin p.d → ℚ) → Space p.d :=
  fun _ _ R w =>
    if 1 / 2 ≤ cubicalRadius (HigherDimLFPP.ratPt w) ∧ cubicalRadius (HigherDimLFPP.ratPt w) ≤ 5 / 4
    then R • HigherDimLFPP.ratPt w else R • HigherDimLFPP.ratPt (fun _ => (1 : ℚ))

open Classical in
/-- Outer collar menu points: `R·w` for `7/4 ≤ ρ(w) ≤ 5/2`, else the default `R·(2,…,2)`. -/
def t08gaPt₂ (p : Parameters) : Rule p → (ℝ → ℝ) → ℝ → (Fin p.d → ℚ) → Space p.d :=
  fun _ _ R w =>
    if 7 / 4 ≤ cubicalRadius (HigherDimLFPP.ratPt w) ∧ cubicalRadius (HigherDimLFPP.ratPt w) ≤ 5 / 2
    then R • HigherDimLFPP.ratPt w else R • HigherDimLFPP.ratPt (fun _ => (2 : ℚ))

/-- The access regions: the capped constraint `K_{0,R}`. -/
def t08gaU₁ (p : Parameters) : Rule p → (ℝ → ℝ) → ℝ → Set (Space p.d) :=
  fun _ _ R => cappedConstraint (0 : Space p.d) R

/-- The access regions: the capped constraint `K_{0,R}`. -/
def t08gaU₂ (p : Parameters) : Rule p → (ℝ → ℝ) → ℝ → Set (Space p.d) :=
  fun _ _ R => cappedConstraint (0 : Space p.d) R

theorem t08ga_radius_const {d : ℕ} [NeZero d] (a : ℚ) :
    cubicalRadius (HigherDimLFPP.ratPt (fun _ : Fin d => a)) = |(a : ℝ)| := by
  unfold cubicalRadius HigherDimLFPP.ratPt
  rw [pi_norm_const, Real.norm_eq_abs]

theorem t08ga_radius_smul {d : ℕ} {R : ℝ} (hR : 0 < R) (y : Space d) :
    cubicalRadius (R • y - 0) = R * cubicalRadius y := by
  rw [sub_zero, Interfaces.i15_cubicalRadius_smul, abs_of_pos hR]

theorem t08ga_pt₁_radius (D : Rule p) (c : ℝ → ℝ) {R : ℝ} (hR : 0 < R) (w : Fin p.d → ℚ) :
    R / 2 ≤ cubicalRadius (t08gaPt₁ p D c R w - 0) ∧
      cubicalRadius (t08gaPt₁ p D c R w - 0) ≤ 5 * R / 4 := by
  haveI : NeZero p.d := ⟨by have := p.dimension; omega⟩
  unfold t08gaPt₁
  split_ifs with h
  · rw [t08ga_radius_smul hR]
    constructor <;> nlinarith [h.1, h.2]
  · rw [t08ga_radius_smul hR, t08ga_radius_const]
    norm_num
    constructor <;> linarith

theorem t08ga_pt₂_radius (D : Rule p) (c : ℝ → ℝ) {R : ℝ} (hR : 0 < R) (w : Fin p.d → ℚ) :
    7 * R / 4 ≤ cubicalRadius (t08gaPt₂ p D c R w - 0) ∧
      cubicalRadius (t08gaPt₂ p D c R w - 0) ≤ 5 * R / 2 := by
  haveI : NeZero p.d := ⟨by have := p.dimension; omega⟩
  unfold t08gaPt₂
  split_ifs with h
  · rw [t08ga_radius_smul hR]
    constructor <;> nlinarith [h.1, h.2]
  · rw [t08ga_radius_smul hR, t08ga_radius_const]
    norm_num
    constructor <;> linarith

/-- Inner menu points lie in `K_{0,R}`. -/
theorem t08ga_pt₁_mem (D : Rule p) (c : ℝ → ℝ) {R : ℝ} (hR : 0 < R) (w : Fin p.d → ℚ) :
    t08gaPt₁ p D c R w ∈ cappedConstraint (0 : Space p.d) R := by
  obtain ⟨h1, h2⟩ := t08ga_pt₁_radius D c hR w
  exact ⟨by linarith, by linarith⟩

/-- Outer menu points lie in `K_{0,R}`. -/
theorem t08ga_pt₂_mem (D : Rule p) (c : ℝ → ℝ) {R : ℝ} (hR : 0 < R) (w : Fin p.d → ℚ) :
    t08gaPt₂ p D c R w ∈ cappedConstraint (0 : Space p.d) R := by
  obtain ⟨h1, h2⟩ := t08ga_pt₂_radius D c hR w
  exact ⟨by linarith, by linarith⟩

/-- **Separated collars**: inner and outer menu points are at cubical distance `≥ R/2`. -/
theorem t08ga_pt_sep (D : Rule p) (c : ℝ → ℝ) {R : ℝ} (hR : 0 < R) (w w' : Fin p.d → ℚ) :
    R / 2 ≤ cubicalRadius (t08gaPt₂ p D c R w' - t08gaPt₁ p D c R w) := by
  have h1 := (t08ga_pt₁_radius D c hR w).2
  have h2 := (t08ga_pt₂_radius D c hR w').1
  have t := S15.cubicalRadius_sub_le (t08gaPt₂ p D c R w') (t08gaPt₁ p D c R w) 0
  linarith

/-- Inner and outer menu points are distinct. -/
theorem t08ga_pt_ne (D : Rule p) (c : ℝ → ℝ) {R : ℝ} (hR : 0 < R) (w w' : Fin p.d → ℚ) :
    t08gaPt₁ p D c R w ≠ t08gaPt₂ p D c R w' := by
  intro h
  have := t08ga_pt_sep D c hR w w'
  rw [← h, sub_self] at this
  have h0 : cubicalRadius (0 : Space p.d) = 0 := by simp [cubicalRadius]
  linarith

theorem t08ga_U₁_sub (D : Rule p) (c : ℝ → ℝ) (R : ℝ) :
    t08gaU₁ p D c R ⊆ cappedConstraint (0 : Space p.d) R := subset_rfl

theorem t08ga_U₂_sub (D : Rule p) (c : ℝ → ℝ) (R : ℝ) :
    t08gaU₂ p D c R ⊆ cappedConstraint (0 : Space p.d) R := subset_rfl

/-! ### Menu sizes -/

/-- `|s08gaMenu d M| ≤ 2^{(12M+23)(d+1)}`. -/
theorem t08ga_menu_card (d M : ℕ) : (s08gaMenu d M).card ≤ 2 ^ ((12 * M + 23) * (d + 1)) := by
  unfold s08gaMenu
  refine Finset.card_biUnion_le.trans ?_
  have hbox : ∀ k ∈ Finset.range (12 * M + 18),
      (s08gaDyadicBox d k).card ≤ 2 ^ ((12 * M + 23) * d) := by
    intro k hk
    rw [Finset.mem_range] at hk
    unfold s08gaDyadicBox
    refine Finset.card_image_le.trans ?_
    rw [Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin, Int.card_Icc,
      pow_mul]
    refine Nat.pow_le_pow_left ?_ d
    rw [Int.toNat_le]
    have h1 : (2 : ℤ) ^ k ≤ 2 ^ (12 * M + 18) := pow_le_pow_right₀ (by norm_num) hk.le
    have h2 : (1 : ℤ) ≤ 2 ^ (12 * M + 18) := one_le_pow₀ (by norm_num)
    have h3 : ((2 ^ (12 * M + 23) : ℕ) : ℤ) = 32 * 2 ^ (12 * M + 18) := by
      push_cast; ring
    rw [h3]
    linarith
  calc ∑ k ∈ Finset.range (12 * M + 18), (s08gaDyadicBox d k).card
      ≤ (Finset.range (12 * M + 18)).card * 2 ^ ((12 * M + 23) * d) :=
        Finset.sum_le_card_nsmul _ _ _ hbox
    _ = (12 * M + 18) * 2 ^ ((12 * M + 23) * d) := by rw [Finset.card_range]
    _ ≤ 2 ^ (12 * M + 23) * 2 ^ ((12 * M + 23) * d) := by
        gcongr
        exact (Nat.lt_two_pow_self).le.trans' (by omega)
    _ = 2 ^ ((12 * M + 23) * (d + 1)) := by rw [← pow_add]; ring_nf

theorem t08ga_zero_mem_menu (d M : ℕ) : (fun _ : Fin d => (0 : ℚ)) ∈ s08gaMenu d M := by
  unfold s08gaMenu
  refine Finset.mem_biUnion.2 ⟨0, Finset.mem_range.2 (by omega), ?_⟩
  unfold s08gaDyadicBox
  refine Finset.mem_image.2 ⟨fun _ => 0, Fintype.mem_piFinset.2 fun _ => ?_, ?_⟩
  · rw [Finset.mem_Icc]; constructor <;> norm_num
  · funext i; simp

open Classical in
/-- The least `N` with `2^{-N} < δ` (zero for `δ ≤ 0`). -/
def t08gaN (δ : ℝ) : ℕ :=
  if h : 0 < δ then Nat.find (exists_pow_lt_of_lt_one h (by norm_num : (1 / 2 : ℝ) < 1)) else 0

theorem t08gaN_spec {δ : ℝ} (hδ : 0 < δ) : (1 / 2 : ℝ) ^ t08gaN δ < δ := by
  classical
  unfold t08gaN
  rw [dif_pos hδ]
  exact Nat.find_spec (exists_pow_lt_of_lt_one hδ (by norm_num : (1 / 2 : ℝ) < 1))

theorem t08gaN_le {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) : (2 : ℝ) ^ t08gaN δ ≤ 2 / δ := by
  classical
  rcases Nat.eq_zero_or_pos (t08gaN δ) with h0 | hpos
  · rw [h0, pow_zero, le_div_iff₀ hδ0]; linarith
  · obtain ⟨n, hn⟩ := Nat.exists_eq_add_of_lt hpos
    have hmin : ¬ (1 / 2 : ℝ) ^ n < δ := by
      have : n < t08gaN δ := by omega
      unfold t08gaN at this
      rw [dif_pos hδ0] at this
      exact Nat.find_min _ this
    push Not at hmin
    rw [hn, zero_add, le_div_iff₀ hδ0]
    have e : (2 : ℝ) ^ (n + 1) * (1 / 2) ^ n = 2 := by
      rw [pow_succ, mul_comm ((2 : ℝ) ^ n), mul_assoc, ← mul_pow]; norm_num
    have h2 : (0 : ℝ) ≤ 2 ^ (n + 1) := by positivity
    nlinarith

/-! ### The mesh-core attachment input -/

/-- **The mesh-core attachment input for a contact class of the band `R ≤ ρ ≤ 2R`** on parents
of length `≤ A s_R`, with menu points `pt R w = R·w` near the band (and `pt 0 w = 0`). -/
theorem t08ga_meshCore (H : XferS11InputsA p) (hL : S08GALocalVertexShellInput p)
    {D : Rule p} {cD : ℝ → ℝ} (hcD : I11RescalingProfile p D cD) (c : ℝ → ℝ) {A : ℝ}
    (hA : 0 < A) (Contact : ℝ → Distribution p.d → Space p.d → Prop)
    (hband : ∀ R ω x, Contact R ω x → R ≤ cubicalRadius (x - 0) ∧
      cubicalRadius (x - 0) ≤ 2 * R ∧
      S08GeodesicContact (i11Metric D ω) R (A * i11RawUnit p c R 0 ω) x)
    (pt : ℝ → (Fin p.d → ℚ) → Space p.d)
    (hpt : ∀ R ω x w, 0 < R → Contact R ω x →
      cubicalRadius (R • HigherDimLFPP.ratPt w - x) ≤ R / 8 → pt R w = R • HigherDimLFPP.ratPt w)
    (hpt0 : ∀ w, pt 0 w = 0) (nrm : ℝ → Space p.d → Space p.d) :
    S18MeshCoreAttachmentInput (i11Law p) (fun _ ω => i11Metric D ω)
      (fun R => cappedConstraint (0 : Space p.d) R) (fun R ω => i11RawUnit p c R 0 ω) Contact
      nrm pt := by
  classical
  intro ζ hζ
  obtain ⟨C, hC, hgood⟩ := t08ga_goodR H hL
  obtain ⟨M₀, hM₀4, hRgood⟩ := hgood ζ hζ
  set ρ := C / (1 + C) with hρdef
  have hρ0 : 0 ≤ ρ := div_nonneg hC (by linarith)
  have hρ1 : ρ < 1 := (div_lt_one (by linarith)).2 (by linarith)
  have hCA : 0 < (1 + C) * A := by positivity
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (show 0 < 1 / ((1 + C) * A) by positivity) hρ1
  set n₁ := max n M₀ with hn₁def
  have hn₁ : (1 + C) * A * ρ ^ n₁ ≤ 1 := by
    have h1 : ρ ^ n₁ ≤ ρ ^ n := pow_le_pow_of_le_one hρ0 hρ1.le (le_max_left _ _)
    have h2 : ρ ^ n * ((1 + C) * A) < 1 := (lt_div_iff₀ hCA).1 hn
    nlinarith
  obtain ⟨b, hb⟩ := exists_pow_lt_of_lt_one (by norm_num : (0 : ℝ) < 1 / 2) hρ1
  -- the cost at accuracy `δ`
  have hκ : ∀ δ : ℝ, 0 < δ → (1 + C) * ρ ^ (n₁ + b * t08gaN δ) * A ≤ δ := by
    intro δ hδ
    have h1 : ρ ^ (n₁ + b * t08gaN δ) ≤ ρ ^ n₁ * (1 / 2) ^ t08gaN δ := by
      rw [pow_add, pow_mul]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (pow_nonneg hρ0 _) hb.le _)
        (pow_nonneg hρ0 _)
    have h2 := t08gaN_spec hδ
    have h3 : ρ ^ n₁ * (1 / 2) ^ t08gaN δ ≤ ρ ^ n₁ * δ :=
      mul_le_mul_of_nonneg_left h2.le (pow_nonneg hρ0 _)
    calc (1 + C) * ρ ^ (n₁ + b * t08gaN δ) * A = (1 + C) * A * ρ ^ (n₁ + b * t08gaN δ) := by ring
      _ ≤ (1 + C) * A * (ρ ^ n₁ * δ) := mul_le_mul_of_nonneg_left (h1.trans h3) hCA.le
      _ = ((1 + C) * A * ρ ^ n₁) * δ := by ring
      _ ≤ 1 * δ := mul_le_mul_of_nonneg_right hn₁ hδ.le
      _ = δ := one_mul δ
  refine ⟨1, 1, (2 : ℝ) ^ ((24 * n₁ + 71) * (p.d + 1)) * 2 ^ (24 * b * (p.d + 1)), 0,
    ((24 * b * (p.d + 1) : ℕ) : ℝ), 1, 1,
    fun R => if 0 < R then {h | ∀ M : ℕ, M₀ ≤ M → S08GAAccess (i11Metric D h) C R M} else univ,
    fun δ _ _ => s08gaMenu p.d (2 * (n₁ + b * t08gaN δ) + 4),
    fun _ δ _ _ => {_ω | 0 < δ ∧ δ < 1},
    one_pos, one_pos, by positivity, le_rfl, by positivity, one_pos, one_pos, ?_, ?_, ?_, ?_⟩
  · -- the occupation events
    intro R
    by_cases hR : 0 < R
    · beta_reduce
      rw [if_pos hR, Set.compl_setOf]
      exact hRgood D cD hcD R hR
    · beta_reduce
      rw [if_neg hR, compl_univ, measure_empty]
      exact bot_le
  · -- menu sizes
    intro δ hδ z m
    set N := t08gaN δ with hN
    have hNle := t08gaN_le hδ.1 hδ.2
    rw [zero_mul, Real.exp_zero, mul_one, Real.rpow_neg hδ.1.le, Real.rpow_natCast]
    have hcard := t08ga_menu_card p.d (2 * (n₁ + b * N) + 4)
    have hcardR : ((s08gaMenu p.d (2 * (n₁ + b * N) + 4)).card : ℝ) ≤
        (2 : ℝ) ^ ((12 * (2 * (n₁ + b * N) + 4) + 23) * (p.d + 1)) := by exact_mod_cast hcard
    have e : (12 * (2 * (n₁ + b * N) + 4) + 23) * (p.d + 1) =
        (24 * n₁ + 71) * (p.d + 1) + N * (24 * b * (p.d + 1)) := by ring
    rw [e, pow_add, pow_mul (2 : ℝ) N] at hcardR
    refine hcardR.trans ?_
    have hK : ((2 : ℝ) ^ N) ^ (24 * b * (p.d + 1)) ≤ (2 / δ) ^ (24 * b * (p.d + 1)) :=
      pow_le_pow_left₀ (by positivity) hNle _
    calc (2 : ℝ) ^ ((24 * n₁ + 71) * (p.d + 1)) * ((2 : ℝ) ^ N) ^ (24 * b * (p.d + 1))
        ≤ (2 : ℝ) ^ ((24 * n₁ + 71) * (p.d + 1)) * (2 / δ) ^ (24 * b * (p.d + 1)) :=
          mul_le_mul_of_nonneg_left hK (by positivity)
      _ = (2 : ℝ) ^ ((24 * n₁ + 71) * (p.d + 1)) * 2 ^ (24 * b * (p.d + 1)) *
            (δ ^ (24 * b * (p.d + 1)))⁻¹ := by
          rw [div_pow, div_eq_mul_inv]; ring
  · -- attachment
    intro R δ z m ω hO hAtt x hx _
    obtain ⟨hδ0, hδ1⟩ := hAtt
    obtain ⟨hx1, hx2, hxc⟩ := hband R ω x hx
    show ∃ v ∈ s08gaMenu p.d (2 * (n₁ + b * t08gaN δ) + 4),
      PointAccess (i11Metric D ω) (cappedConstraint (0 : Space p.d) R) x (pt R v)
        (δ * i11RawUnit p c R 0 ω)
    have hρx : 0 ≤ cubicalRadius (x - 0) := norm_nonneg _
    have hR0 : 0 ≤ R := by linarith
    rcases hR0.lt_or_eq with hR | hR
    · have hO' : ∀ M : ℕ, M₀ ≤ M → S08GAAccess (i11Metric D ω) C R M := by
        have h := hO
        beta_reduce at h
        rw [if_pos hR] at h
        exact h
      set N := t08gaN δ with hN
      have hMδ : M₀ ≤ 2 * (n₁ + b * N) + 4 := by
        have := le_max_right n M₀
        omega
      obtain ⟨w, hw, hloc, hacc⟩ := hO' _ hMδ (A * i11RawUnit p c R 0 ω) x hx1 hx2 hxc
      refine ⟨w, hw, ?_⟩
      rw [hpt R ω x w hR hx hloc]
      obtain ⟨hxU, hpU, hle⟩ := hacc
      refine ⟨hxU, hpU, hle.trans ?_⟩
      have hdiv : (2 * (n₁ + b * N) + 4) / 2 - 2 = n₁ + b * N := by omega
      rw [hdiv]
      have hk := hκ δ hδ0
      set s := i11RawUnit p c R 0 ω with hs
      rcases le_or_gt 0 s with hs0 | hs0
      · apply ENNReal.ofReal_le_ofReal
        calc (1 + C) * ρ ^ (n₁ + b * N) * (A * s) = ((1 + C) * ρ ^ (n₁ + b * N) * A) * s := by
              ring
          _ ≤ δ * s := mul_le_mul_of_nonneg_right hk hs0
      · have h0 : 0 ≤ (1 + C) * ρ ^ (n₁ + b * N) * A := by positivity
        rw [ENNReal.ofReal_of_nonpos (by nlinarith)]
        exact bot_le
    · subst hR
      have hx0 : x = 0 := by
        have h : ‖fun i => (x - 0) i‖ = 0 := le_antisymm (by have := hx2; unfold cubicalRadius at this; linarith) (norm_nonneg _)
        rw [norm_eq_zero] at h
        ext i
        have := congrFun h i
        simpa using this
      refine ⟨fun _ => 0, t08ga_zero_mem_menu _ _, ?_⟩
      rw [hpt0, hx0]
      have h0K : (0 : Space p.d) ∈ cappedConstraint (0 : Space p.d) 0 := by
        refine ⟨?_, ?_⟩ <;> simp [cubicalRadius]
      exact ⟨h0K, h0K, by rw [ExtMetric.internal_self]; exact bot_le⟩
  · -- no tail: the attachment event is certain for `δ ∈ (0,1)`
    intro R δ hδ z m
    have he : {ω : Distribution p.d | ¬ ∃ m' ≤ m, ω ∈ ({_ω | 0 < δ ∧ δ < 1} :
        Set (Distribution p.d))} = ∅ := by
      ext ω
      simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_not]
      exact ⟨0, Nat.zero_le _, hδ.1, hδ.2⟩
    rw [he, measure_empty, ENNReal.toReal_zero]
    positivity

/-! ### The collar input -/

/-- **`S08CollarGeodesicMenuInput` for the explicit collar menus**, for every canonical PreStrong
`D` and every unit profile `c`, from the transfer bundle, `UniformEstimates p` and the local
vertex-shell input. -/
theorem t08ga_collarGeodesicMenuInput_of_local (H : XferS11InputsA p) (est : UniformEstimates p)
    (hL : S08GALocalVertexShellInput p) {D : Rule p} (hD : Canonical p D)
    (hDpre : PreStrong p D) (c : ℝ → ℝ) :
    S08CollarGeodesicMenuInput p D c (t08gaPt₁ p D c) (t08gaPt₂ p D c) (t08gaU₁ p D c)
      (t08gaU₂ p D c) := by
  obtain ⟨cD, -, hcD⟩ := i11_exists_rescalingProfile p est hD hDpre
  intro A hA
  have hnrm : ∀ (k R : ℝ) (x : Space p.d), 0 ≤ k → cubicalRadius (x - 0) = k * R →
      cubicalRadius ((fun R x => R⁻¹ • x) R x) ≤ k := by
    intro k R x hk hx
    show cubicalRadius (R⁻¹ • x) ≤ k
    rw [Interfaces.i15_cubicalRadius_smul, abs_inv, ← sub_zero x, hx]
    rcases lt_trichotomy R 0 with hR | hR | hR
    · have : 0 ≤ cubicalRadius (x - 0) := norm_nonneg _
      rw [hx] at this
      have : k * R < 0 ∨ k = 0 := by
        rcases hk.lt_or_eq with hk' | hk'
        · exact Or.inl (mul_neg_of_pos_of_neg hk' hR)
        · exact Or.inr hk'.symm
      rcases this with h | h
      · linarith
      · subst h; simp
    · subst hR; simp; exact hk
    · rw [abs_of_pos hR]
      field_simp
      exact le_rfl
  have hloc₁ : ∀ R (x : Space p.d) (w : Fin p.d → ℚ), 0 < R → cubicalRadius (x - 0) = R →
      cubicalRadius (R • HigherDimLFPP.ratPt w - x) ≤ R / 8 →
      1 / 2 ≤ cubicalRadius (HigherDimLFPP.ratPt w) ∧
        cubicalRadius (HigherDimLFPP.ratPt w) ≤ 5 / 4 := by
    intro R x w hR hx hw
    have t1 := S15.cubicalRadius_sub_le (R • HigherDimLFPP.ratPt w) x 0
    have t2 := S15.cubicalRadius_sub_le x (R • HigherDimLFPP.ratPt w) 0
    have t3 := S15.cubicalRadius_sub_comm x (R • HigherDimLFPP.ratPt w)
    rw [t08ga_radius_smul hR] at t1 t2
    constructor <;> nlinarith
  have hloc₂ : ∀ R (x : Space p.d) (w : Fin p.d → ℚ), 0 < R → cubicalRadius (x - 0) = 2 * R →
      cubicalRadius (R • HigherDimLFPP.ratPt w - x) ≤ R / 8 →
      7 / 4 ≤ cubicalRadius (HigherDimLFPP.ratPt w) ∧
        cubicalRadius (HigherDimLFPP.ratPt w) ≤ 5 / 2 := by
    intro R x w hR hx hw
    have t1 := S15.cubicalRadius_sub_le (R • HigherDimLFPP.ratPt w) x 0
    have t2 := S15.cubicalRadius_sub_le x (R • HigherDimLFPP.ratPt w) 0
    have t3 := S15.cubicalRadius_sub_comm x (R • HigherDimLFPP.ratPt w)
    rw [t08ga_radius_smul hR] at t1 t2
    constructor <;> nlinarith
  refine ⟨fun R x => R⁻¹ • x, fun R x => R⁻¹ • x, 2, by norm_num,
    fun R ω x hx => (hnrm 1 R x zero_le_one (by rw [one_mul]; exact hx.1)).trans (by norm_num),
    fun R ω x hx => hnrm 2 R x zero_le_two hx.1, ?_, ?_⟩
  · refine t08ga_meshCore H hL hcD c hA _ (fun R ω x hx => ?_) (t08gaPt₁ p D c) ?_ ?_ _
    · have h0 : 0 ≤ R := hx.1 ▸ norm_nonneg _
      exact ⟨hx.1.ge, by rw [hx.1]; linarith, hx.2⟩
    · intro R ω x w hR hx hw
      show (if _ then _ else _) = _
      rw [if_pos (hloc₁ R x w hR hx.1 hw)]
    · intro w
      show (if _ then _ else _) = _
      split_ifs <;> simp
  · refine t08ga_meshCore H hL hcD c hA _ (fun R ω x hx => ?_) (t08gaPt₂ p D c) ?_ ?_ _
    · have h0 : 0 ≤ 2 * R := hx.1 ▸ norm_nonneg _
      exact ⟨by rw [hx.1]; linarith, hx.1.le, hx.2⟩
    · intro R ω x w hR hx hw
      show (if _ then _ else _) = _
      rw [if_pos (hloc₂ R x w hR hx.1 hw)]
    · intro w
      show (if _ then _ else _) = _
      split_ifs <;> simp

end PositiveQMetric

#print axioms PositiveQMetric.t08ga_menu_card
#print axioms PositiveQMetric.t08ga_pt_sep
#print axioms PositiveQMetric.t08ga_pt_ne
#print axioms PositiveQMetric.t08ga_meshCore
#print axioms PositiveQMetric.t08ga_collarGeodesicMenuInput_of_local
