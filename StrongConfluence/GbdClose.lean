import StrongConfluence.GbdCell

/-!
# The Gaussian bounds, part 5: two close scales

`close_tail`: for a polynomial `Π` and `σ > 0`, up to probability `C e^{-ck²/log(k+2)}`, all of `H_{r'}(y)`, `h_{r'}(y)` with `|y - x| ≤ Π(k) r`, `r' ∈ {r, r/2}`,
are within `σk` of `h_r(x)`, for all `x` in a cube; `r = 2^{-k}`.

Route: `|H_r - h_r|` at the levels `k`, `k+1` (`cell_tail`), the oscillation of `H_{0,k}` (`S05Mta.osc_tail`), `sup |H_{k,k+1}|` (`S05Mta.band_tail`), `sup |g|`.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology Set
open PositiveQMetric NonposCharge NonposCharge.Proofs HigherDimLQGMetric
open HigherDimLFPP.DGZ (cbox obox)
open NonposCharge.Proofs.S05Mta (tl tl_pos tl_add osc_tail band_tail absorb sq_tail_le)
open StrongConfluence.Noi
open StrongConfluence.Nrm hiding Test
open scoped NNReal ENNReal RealInnerProductSpace

namespace StrongConfluence.Gbd

variable {d : ℕ}

/-- The geometry with core the cube of radius `M` and domain the open cube of radius `2M`. (`Geometry.cube`, scaled.) -/
def bigGeo (d : ℕ) (M : ℝ) (hM : 1 ≤ M) : Geometry d where
  core := cbox 0 M
  dom := obox 0 (2 * M)
  rad := 1 / 2
  isOpen_dom := HigherDimLFPP.DGZ.isOpen_obox 0 _
  isBounded_dom := (NonposCharge.isCompact_cbox (0 : Space d) (2 * M)).isBounded.subset fun _ hx i => (hx i).le
  isConnected_dom := by
    refine ⟨⟨0, HigherDimLFPP.DGZ.mem_obox_self 0 (by linarith)⟩, Convex.isPreconnected ?_⟩
    intro x hx y hy a b ha hb hab i
    have h1 := hx i; have h2 := hy i
    simp only [PiLp.zero_apply, sub_zero, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at h1 h2 ⊢
    refine (abs_add_le _ _).trans_lt ?_
    rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
    rcases ha.eq_or_lt with rfl | ha'
    · have : b = 1 := by linarith
      subst this; linarith
    · have := mul_lt_mul_of_pos_left h1 ha'
      have := mul_le_mul_of_nonneg_left h2.le hb
      have e : 2 * M = a * (2 * M) + b * (2 * M) := by rw [← add_mul, hab, one_mul]
      linarith
  core_eq := ⟨{((0 : Space d), M)}, by simp; linarith, by simp⟩
  isConnected_core := by
    refine ⟨⟨0, mem_cbox_zero.2 fun i => by simp; linarith⟩, Convex.isPreconnected ?_⟩
    intro x hx y hy a b ha hb hab
    refine mem_cbox_zero.2 fun i => ?_
    have h1 := mem_cbox_zero.1 hx i; have h2 := mem_cbox_zero.1 hy i
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
    have := mul_le_mul_of_nonneg_left h1 ha
    have := mul_le_mul_of_nonneg_left h2 hb
    have e : M = a * M + b * M := by rw [← add_mul, hab, one_mul]
    linarith
  core_subset := fun x hx i => (hx i).trans_lt (by linarith)
  rad_pos := by norm_num
  rad_lt_one := by norm_num
  dist_core := fun x hx y hy => by
    have : ¬ ∀ i, |y i - (0 : Space d) i| < 2 * M := hy
    push Not at this
    obtain ⟨i, hi⟩ := this
    refine ⟨i, ?_⟩
    have h1 := hx i
    have h2 := abs_sub_abs_le_abs_sub (y i) (x i)
    rw [PiLp.zero_apply, sub_zero] at h1 hi
    rw [abs_sub_comm (x i)]
    linarith

theorem cbox_subset_bigGeo {M : ℝ} (hM : 1 ≤ M) : cbox (0 : Space d) M ⊆ (bigGeo d M hM).domPlus := fun x hx =>
  ⟨x, (bigGeo d M hM).core_subset hx, fun i => by simp⟩

/-- `Π(k) 2^{-k}` is bounded. -/
theorem exists_poly_geo_bound (Q : Polynomial ℝ) : ∃ M : ℕ, ∀ k : ℕ, Q.eval (k : ℝ) * 2⁻¹ ^ k ≤ M := by
  have h : Tendsto (fun k : ℕ => Q.eval (k : ℝ) * (2⁻¹ : ℝ) ^ k) atTop (𝓝 0) := by
    have h1 : Tendsto (fun k : ℕ => ∑ i ∈ Finset.range (Q.natDegree + 1), Q.coeff i * ((k : ℝ) ^ i * (2⁻¹ : ℝ) ^ k)) atTop (𝓝 (∑ i ∈ Finset.range (Q.natDegree + 1), Q.coeff i * 0)) :=
      tendsto_finsetSum _ fun i _ => (tendsto_pow_const_mul_const_pow_of_abs_lt_one i (by rw [abs_of_pos] <;> norm_num)).const_mul _
    simp only [mul_zero, Finset.sum_const_zero] at h1
    refine h1.congr fun k => ?_
    rw [Polynomial.eval_eq_sum_range, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => (mul_assoc _ _ _).symm
  obtain ⟨B, hB⟩ := h.bddAbove_range
  obtain ⟨M, hM⟩ := exists_nat_ge B
  exact ⟨M, fun k => (hB (mem_range_self k)).trans hM⟩

/-- `C e^{qk} e^{-ak²}` is below a tail `C' e^{-c'k²/log(k+2)}`. -/
theorem exists_tl {a C q : ℝ} (ha : 0 < a) (hC : 0 ≤ C) (hq : 0 ≤ q) : ∃ c C' : ℝ, 0 < c ∧ 0 < C' ∧ ∀ k : ℕ, C * Real.exp (q * k) * Real.exp (-a * (k : ℝ) ^ 2) ≤ C' * tl c k := by
  obtain ⟨C', hC', h⟩ := absorb (half_pos ha) hC hq
  exact ⟨a / 2 / 2, C', by positivity, hC', fun k => (mul_le_mul_of_nonneg_left (sq_tail_le ha k) (by positivity)).trans (h k)⟩

variable [NeZero d] (K : NoiseKernel d)

/-- **The bound for two close scales** for the cube of radius `N`; `r = 2^{-k}`, `r' = 2^{-j}`, `j ∈ {k, k+1}` -/
theorem close_tail (N : ℕ) (Q : Polynomial ℝ) {σ : ℝ} (hσ : 0 < σ) : ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} (S : Setup K P) (ρ : PinDensity (Space d)) (k : ℕ),
    P {ω | ∃ x ∈ cbox (0 : Space d) N, ∃ y : Space d, (∀ i, |y i - x i| ≤ Q.eval (k : ℝ) * 2⁻¹ ^ k) ∧ ∃ j : ℕ, (j = k ∨ j = k + 1) ∧
      σ * k < |Hpin S ρ (2⁻¹ ^ j) ω y - avg (pinned S ρ ω) (2⁻¹ ^ k) x| + |avg (pinned S ρ ω) (2⁻¹ ^ j) y - avg (pinned S ρ ω) (2⁻¹ ^ k) x|} ≤
      ENNReal.ofReal (C * Real.exp (-c * (k : ℝ) ^ 2 / Real.log (k + 2))) := by
  obtain ⟨M₀, hM₀⟩ := exists_poly_geo_bound Q
  set N' : ℕ := N + M₀ + 1 with hN'
  have hM : (1 : ℝ) ≤ N' := by rw [hN']; push_cast; linarith [Nat.cast_nonneg (α := ℝ) N, Nat.cast_nonneg (α := ℝ) M₀]
  set G := bigGeo d N' hM
  have hG : cbox (0 : Space d) N' ⊆ G.domPlus := cbox_subset_bigGeo hM
  set δ : ℝ := σ / 12 with hδ
  have hδ0 : 0 < δ := by positivity
  have hl := Real.log_nonneg one_le_two
  have hdl : 0 ≤ d * Real.log 2 := by positivity
  obtain ⟨a₁, A₁, ha₁, hA₁, h₁⟩ := cell_tail K N'
  obtain ⟨a₂, A₂, ha₂, hA₂, h₂⟩ := sup_g_tail K (Nat.cast_nonneg (α := ℝ) N')
  obtain ⟨c₁, C₁, hc₁, hC₁, t₁⟩ := exists_tl (a := a₁ * δ ^ 2) (by positivity) hA₁.le hdl
  obtain ⟨c₂, C₂, hc₂, hC₂, t₂⟩ := exists_tl (a := a₁ * δ ^ 2) (C := A₁ * Real.exp (d * Real.log 2)) (by positivity) (by positivity) hdl
  obtain ⟨c₃, C₃, hc₃, hC₃, h₃⟩ := osc_tail K hδ0 G Q
  obtain ⟨c₄, C₄, hc₄, hC₄, h₄⟩ := band_tail K hδ0 G
  obtain ⟨c₅, C₅, hc₅, hC₅, t₅⟩ := exists_tl (a := a₂ * δ ^ 2) (by positivity) hA₂.le le_rfl
  refine ⟨min (min c₁ c₂) (min c₃ (min c₄ c₅)), (C₁ + C₂) + (C₃ + (C₄ + C₅)), by positivity, by positivity, fun {Ω _ P} S ρ k => ?_⟩
  have hk0 : (0 : ℝ) ≤ k := k.cast_nonneg
  have hδk : 0 ≤ δ * k := by positivity
  let E₁ := {ω | ∃ x ∈ cbox (0 : Space d) N', δ * k < |avg (field S ω) (2⁻¹ ^ k) x - H S (2⁻¹ ^ k) ω x|}
  let E₂ := {ω | ∃ x ∈ cbox (0 : Space d) N', δ * k < |avg (field S ω) (2⁻¹ ^ (k + 1)) x - H S (2⁻¹ ^ (k + 1)) ω x|}
  let E₃ := {ω | ¬ ∀ x ∈ G.domPlus, ∀ y ∈ G.domPlus, (∀ i, |x i - y i| ≤ 16 * Q.eval (k : ℝ) * (2 : ℝ) ^ (-(k : ℝ))) → |S.H 0 k x ω - S.H 0 k y ω| ≤ δ * k}
  let E₄ := {ω | ¬ ∀ x ∈ G.domPlus, |S.H k ((k + 1 : ℕ) : ℝ≥0) x ω| ≤ δ * k}
  let E₅ := {ω | ∃ x ∈ cbox (0 : Space d) N', δ * k < |S.g ω x|}
  have p₁ : P E₁ ≤ ENNReal.ofReal (C₁ * tl c₁ k) := (h₁ S k _ hδk).trans (ENNReal.ofReal_le_ofReal (by
    refine le_trans (le_of_eq ?_) (t₁ k); congr 2; ring))
  have p₂ : P E₂ ≤ ENNReal.ofReal (C₂ * tl c₂ k) := (h₁ S (k + 1) _ hδk).trans (ENNReal.ofReal_le_ofReal (by
    refine le_trans (le_of_eq ?_) (t₂ k)
    rw [mul_assoc A₁ (Real.exp (d * Real.log 2)), ← Real.exp_add]
    congr 2
    · push_cast; ring_nf
    · ring))
  have p₅ : P E₅ ≤ ENNReal.ofReal (C₅ * tl c₅ k) := (h₂ S _ hδk).trans (ENNReal.ofReal_le_ofReal (by
    refine le_trans (le_of_eq ?_) (t₅ k); rw [zero_mul, Real.exp_zero, mul_one]; congr 2; ring))
  have p₃ : P E₃ ≤ ENNReal.ofReal (C₃ * tl c₃ k) := h₃ S k
  have p₄ : P E₄ ≤ ENNReal.ofReal (C₄ * tl c₄ k) := h₄ S ((k + 1 : ℕ) : ℝ≥0) k (by push_cast; linarith) (by push_cast; linarith)
  refine tl_add (by positivity) (by positivity) k (p₁ := P (E₁ ∪ E₂)) (p₂ := P (E₃ ∪ (E₄ ∪ E₅))) (le_trans (measure_mono_ae ?_) (measure_union_le _ _))
    (tl_add hC₁ hC₂ k (measure_union_le _ _) p₁ p₂)
    (tl_add hC₃ (by positivity) k (measure_union_le _ _) p₃ (tl_add hC₄ hC₅ k (measure_union_le _ _) p₄ p₅))
  have hadd : ∀ᵐ ω ∂P, ∀ x, S.H 0 ((k + 1 : ℕ) : ℝ) x ω = S.H 0 k x ω + S.H k ((k + 1 : ℕ) : ℝ) x ω := by
    exact ae_band_add S hk0 (by push_cast; linarith)
  filter_upwards [hadd] with ω hω
  rintro ⟨x, hx, y, hxy, j, hj, hlt⟩
  by_contra hn
  have hn' : ω ∉ (E₁ ∪ E₂) ∪ (E₃ ∪ (E₄ ∪ E₅)) := hn
  simp only [E₁, E₂, E₃, E₄, E₅, mem_union, mem_ofPred_eq, not_or, not_exists, not_and, not_lt, not_not] at hn'
  obtain ⟨⟨a1, a2⟩, a3, a4, a5⟩ := hn'
  have hx' : x ∈ cbox (0 : Space d) N' := mem_cbox_zero.2 fun i => (mem_cbox_zero.1 hx i).trans (by rw [hN']; push_cast; linarith [Nat.cast_nonneg (α := ℝ) M₀])
  have hy' : y ∈ cbox (0 : Space d) N' := mem_cbox_zero.2 fun i => by
    have b1 := mem_cbox_zero.1 hx i
    have b2 := (hxy i).trans (hM₀ k)
    have b3 := abs_add_le (y i - x i) (x i)
    rw [sub_add_cancel] at b3
    rw [hN']; push_cast; linarith
  have hr : (2 : ℝ) ^ (-(k : ℝ)) = 2⁻¹ ^ k := by rw [Real.rpow_neg two_pos.le, Real.rpow_natCast, inv_pow]
  have o := abs_le.1 (a3 y (hG hy') x (hG hx') fun i => by
    rw [hr]
    have b1 := hxy i
    have b2 := (abs_nonneg _).trans b1
    nlinarith)
  have x1 := abs_le.1 (a1 x hx'); have y1 := abs_le.1 (a1 y hy'); have y2 := abs_le.1 (a2 y hy')
  have gx := abs_le.1 (a5 x hx'); have gy := abs_le.1 (a5 y hy')
  have by' := abs_le.1 (a4 y (hG hy'))
  rw [H_dyadic] at x1 y1 y2
  have hωy := hω y
  have e12 : σ * k = 12 * (δ * k) := by rw [hδ]; ring
  have hr0 : ∀ j : ℕ, (0 : ℝ) < 2⁻¹ ^ j := fun j => by positivity
  rw [avg_pinned S ρ (hr0 k), avg_pinned S ρ (hr0 j), H_dyadic', e12] at hlt
  refine hlt.not_ge ?_
  rcases hj with rfl | rfl
  · have d1 : |S.g ω y + S.H 0 j y ω - field S ω ρ.toFun - (avg (field S ω) (2⁻¹ ^ j) x - field S ω ρ.toFun)| ≤ 4 * (δ * j) := by
      rw [abs_le]; constructor <;> linarith
    have d2 : |avg (field S ω) (2⁻¹ ^ j) y - field S ω ρ.toFun - (avg (field S ω) (2⁻¹ ^ j) x - field S ω ρ.toFun)| ≤ 5 * (δ * j) := by
      rw [abs_le]; constructor <;> linarith
    linarith
  · have cy : ((k + 1 : ℕ) : ℝ≥0) = (((k + 1 : ℕ) : ℝ≥0) : ℝ) := rfl
    rw [NNReal.coe_natCast] at by'
    have d1 : |S.g ω y + S.H 0 ((k + 1 : ℕ) : ℝ) y ω - field S ω ρ.toFun - (avg (field S ω) (2⁻¹ ^ k) x - field S ω ρ.toFun)| ≤ 5 * (δ * k) := by
      rw [abs_le]; constructor <;> linarith
    have d2 : |avg (field S ω) (2⁻¹ ^ (k + 1)) y - field S ω ρ.toFun - (avg (field S ω) (2⁻¹ ^ k) x - field S ω ρ.toFun)| ≤ 6 * (δ * k) := by
      rw [abs_le]; constructor <;> linarith
    linarith

end StrongConfluence.Gbd
