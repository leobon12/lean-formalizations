import ChargeContinuity.SepStationary

/-!
# Abundance of scales around every point (paper, end of Section 2.2)

`site s A n₂ j x` is the deterministic center of scale `A^{-j}` for the point `x`: a point of the grid of mesh `s A^{-j}`, which depends on `x` only through the nearest point of the finest grid, that of level `n₂`.

* `all_points`: a union bound over all points of a ball. If for every deterministic sequence of centers near a point the bad event has probability at most `δ`, then the bad event of the sites of some point of `B(0,R)` has probability at most `C (1 + A^{n₂})^d δ`.
* `abundance_of_blocks`: many failures at some point, from the inequality for blocks.
* `abundance`: the whole-space field, all levels in `ℤ`.
* `abundance_stationary`: the stationary field `X`, levels `j ≥ j₀`.

The one-scale probability `q` depends on `d, a, b, A, α, C₁` only, not on `R`; then `C` depends on `R`.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set
open scoped ENNReal
open HigherDimLFPP (Rd)
open HigherDimLQGMetric
open PositiveQMetric (NoiseKernel restrictionSigma restrictionSigma_le_ambient)
open NonposCharge (Setup)

namespace ChargeContinuity.Sep

variable {d : ℕ}

/-- the nearest point of the grid `s ℤ^d` -/
def rnd (s : ℝ) (x : Rd d) : Rd d := WithLp.toLp 2 fun i => s * (round (x i / s) : ℝ)

/-- the site of scale `A^{-j}` for `x`; `n₂` is the finest level in use -/
def site (s A : ℝ) (n₂ j : ℤ) (x : Rd d) : Rd d := rnd (s * A ^ (-j)) (rnd (s * A ^ (-n₂)) x)

theorem norm_rnd_sub_le {s : ℝ} (hs : 0 < s) (x : Rd d) : ‖rnd s x - x‖ ≤ d * (s / 2) := by
  have h1 : ∀ i, |(rnd s x - x) i| ≤ s / 2 := by
    intro i
    have h := abs_sub_round (x i / s)
    have e : (rnd s x - x) i = -(s * (x i / s - round (x i / s))) := by
      change s * (round (x i / s) : ℝ) - x i = _
      field_simp; ring
    rw [e, abs_neg, abs_mul, abs_of_pos hs]
    linarith [mul_le_mul_of_nonneg_left h hs.le]
  have h2 : ‖rnd s x - x‖ ≤ ∑ i, |(rnd s x - x) i| := by
    rw [EuclideanSpace.norm_eq]
    refine Real.sqrt_le_iff.2 ⟨Finset.sum_nonneg fun _ _ => abs_nonneg _, ?_⟩
    simp only [Real.norm_eq_abs]
    exact Finset.sum_sq_le_sq_sum_of_nonneg fun _ _ => abs_nonneg _
  refine h2.trans ((Finset.sum_le_sum fun i _ => h1 i).trans_eq ?_)
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

theorem norm_site_sub_le {s A : ℝ} (hs : 0 < s) (hA : 1 ≤ A) {n₂ j : ℤ} (hj : j ≤ n₂) (x : Rd d) : ‖site s A n₂ j x - x‖ ≤ d * s * A ^ (-j) := by
  have hA0 : 0 < A := by linarith
  have h1 := norm_rnd_sub_le (d := d) (s := s * A ^ (-j)) (by positivity) (rnd (s * A ^ (-n₂)) x)
  have h2 := norm_rnd_sub_le (d := d) (s := s * A ^ (-n₂)) (by positivity) x
  have h3 : A ^ (-n₂) ≤ A ^ (-j) := zpow_le_zpow_right₀ hA (by omega)
  have h4 := norm_sub_le_norm_sub_add_norm_sub (site s A n₂ j x) (rnd (s * A ^ (-n₂)) x) x
  have h5 : (d : ℝ) * (s * A ^ (-n₂) / 2) ≤ d * (s * A ^ (-j) / 2) := by gcongr
  unfold site at h4 ⊢
  calc _ ≤ _ := h4
    _ ≤ d * (s * A ^ (-j) / 2) + d * (s * A ^ (-j) / 2) := add_le_add h1 (h2.trans h5)
    _ = _ := by ring

theorem exists_grid {s R : ℝ} (hs : 0 < s) (hR : 0 ≤ R) : ∃ G : Finset (Rd d), (G.card : ℝ) ≤ (2 * (R / s) + 5) ^ d ∧ ∀ x : Rd d, ‖x‖ ≤ R → rnd s x ∈ G := by
  classical
  set K : ℕ := ⌈R / s⌉₊ + 1 with hK
  refine ⟨(Fintype.piFinset fun _ : Fin d => Finset.Icc (-(K : ℤ)) K).image fun k => WithLp.toLp 2 fun i => s * (k i : ℝ), ?_, fun x hx => ?_⟩
  · refine (Nat.cast_le.2 Finset.card_image_le).trans ?_
    rw [Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin, Int.card_Icc, Nat.cast_pow]
    refine pow_le_pow_left₀ (Nat.cast_nonneg _) ?_ _
    have h1 : ((K : ℤ) + 1 - -(K : ℤ)).toNat = 2 * K + 1 := by omega
    have h2 := (Nat.ceil_lt_add_one (div_nonneg hR hs.le)).le
    rw [h1, hK]; push_cast; linarith
  · refine Finset.mem_image.2 ⟨fun i => round (x i / s), Fintype.mem_piFinset.2 fun i => ?_, rfl⟩
    have h1 : |x i / s| ≤ R / s := by
      rw [abs_div, abs_of_pos hs]
      exact div_le_div_of_nonneg_right ((by simpa using PiLp.norm_apply_le x i : |x i| ≤ ‖x‖).trans hx) hs.le
    have h2 := abs_sub_round (x i / s)
    have h3 : |((round (x i / s) : ℤ) : ℝ)| ≤ K := by
      have h4 := Nat.le_ceil (R / s)
      have h5 : |((round (x i / s) : ℤ) : ℝ)| ≤ |x i / s| + |x i / s - round (x i / s)| := by
        have := abs_sub (x i / s) (x i / s - round (x i / s)); rwa [sub_sub_cancel] at this
      rw [hK]; push_cast; linarith
    rw [← Int.cast_abs] at h3
    exact Finset.mem_Icc.2 (abs_le.1 (by exact_mod_cast h3))

/-- **The union bound over all points of a ball.** `Bad z` is any event which depends on a sequence `z` of centers through the levels up to `n₂`. -/
theorem all_points {s A R : ℝ} (hs : 0 < s) (hA : 1 ≤ A) (hR : 0 ≤ R) {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (n₂ : ℤ) (Bad : (ℤ → Rd d) → Set Ω) {δ : ℝ≥0∞}
    (h : ∀ x : Rd d, ‖x‖ ≤ R → P (Bad fun j => site s A n₂ j x) ≤ δ) :
    P {ω | ∃ x : Rd d, ‖x‖ ≤ R ∧ ω ∈ Bad fun j => site s A n₂ j x} ≤ ENNReal.ofReal ((2 * (R / s) + 5) ^ d * (1 + A ^ n₂) ^ d) * δ := by
  classical
  have hA0 : 0 < A := by linarith
  obtain ⟨G, hG, hGx⟩ := exists_grid (d := d) (s := s * A ^ (-n₂)) (by positivity) hR
  let G' := G.filter fun g => ∃ x : Rd d, ‖x‖ ≤ R ∧ rnd (s * A ^ (-n₂)) x = g
  let B : Rd d → Set Ω := fun g => Bad fun j => rnd (s * A ^ (-j)) g
  have hsub : {ω | ∃ x : Rd d, ‖x‖ ≤ R ∧ ω ∈ Bad fun j => site s A n₂ j x} ⊆ ⋃ g ∈ G', B g := by
    rintro ω ⟨x, hx, hω⟩
    exact mem_iUnion₂.2 ⟨rnd (s * A ^ (-n₂)) x, Finset.mem_filter.2 ⟨hGx x hx, x, hx, rfl⟩, hω⟩
  have hB : ∀ g ∈ G', P (B g) ≤ δ := by
    intro g hg
    obtain ⟨-, x, hx, rfl⟩ := Finset.mem_filter.1 hg
    exact h x hx
  have hcard : (G'.card : ℝ) ≤ (2 * (R / s) + 5) ^ d * (1 + A ^ n₂) ^ d := by
    refine (Nat.cast_le.2 (Finset.card_filter_le _ _)).trans (hG.trans ?_)
    rw [← mul_pow]
    refine pow_le_pow_left₀ (by positivity) ?_ _
    have e : R / (s * A ^ (-n₂)) = R / s * A ^ n₂ := by rw [zpow_neg]; field_simp
    have h1 : 0 < A ^ n₂ := by positivity
    have h2 : 0 ≤ R / s := by positivity
    rw [e]; nlinarith
  calc _ ≤ P (⋃ g ∈ G', B g) := measure_mono hsub
    _ ≤ ∑ g ∈ G', P (B g) := measure_biUnion_finset_le _ _
    _ ≤ ∑ _g ∈ G', δ := Finset.sum_le_sum hB
    _ = ENNReal.ofReal G'.card * δ := by rw [Finset.sum_const, nsmul_eq_mul, ENNReal.ofReal_natCast]
    _ ≤ _ := by gcongr

/-- the windows of a sequence of centers -/
def win (a b A : ℝ) (z : ℤ → Rd d) (j : ℤ) : Set (Rd d) := ann (z j) (a * A ^ (-j)) (b * A ^ (-j))

/-- the one-scale probability for the fraction `α` and the rate `C₁` -/
def qOf (α C₁ : ℝ) : ℝ := (Real.exp (-C₁) / 2) ^ (2 / α)

theorem qOf_pos (α C₁ : ℝ) : 0 < qOf α C₁ := Real.rpow_pos_of_pos (by positivity) _

theorem qOf_le_one {α C₁ : ℝ} (hα : 0 < α) (hC₁ : 0 ≤ C₁) : qOf α C₁ ≤ 1 := by
  have := Real.exp_le_one_iff.2 (neg_nonpos.2 hC₁)
  exact Real.rpow_le_one (by positivity) (by linarith) (by positivity)

theorem qOf_pow {α C₁ : ℝ} (hα : 0 < α) (N : ℕ) : 2 ^ N * qOf α C₁ ^ (α * N / 2) = Real.exp (-(C₁ * N)) := by
  have h0 : 0 < Real.exp (-C₁) / 2 := by positivity
  have e : 2 / α * (α * N / 2) = (N : ℝ) := by field_simp
  rw [qOf, ← Real.rpow_mul h0.le, e, Real.rpow_natCast, ← mul_pow, mul_div_cancel₀ _ (two_ne_zero' ℝ), ← Real.exp_nat_mul]
  congr 1; ring

open Classical in
/-- **Many failures at some point**, for a random distribution `Y` with the inequality for blocks. -/
theorem abundance_of_blocks {a b A s R α C₁ : ℝ} (hs : 0 < s) (hA : 1 ≤ A) (hR : 0 ≤ R) (hα : 0 < α) (hC₁ : 0 ≤ C₁)
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {Y : Ω → DistRd d} (hY : Measurable Y) {n₁ n₂ : ℤ}
    (hblock : ∀ x : Rd d, ‖x‖ ≤ R → BlockBound P (fun j : Finset.Icc n₁ n₂ => restrictionSigma Y (win a b A (fun j => site s A n₂ j x) j)) 2)
    {E : Rd d → ℤ → Set Ω} (hE : ∀ j ∈ Finset.Icc n₁ n₂, ∀ z, Loc P (restrictionSigma Y (ann z (a * A ^ (-j)) (b * A ^ (-j)))) (E z j)) (hq : ∀ j ∈ Finset.Icc n₁ n₂, ∀ z, P.real (E z j) ≤ qOf α C₁) :
    P {ω | ∃ x : Rd d, ‖x‖ ≤ R ∧ α * (Finset.Icc n₁ n₂).card ≤ (((Finset.Icc n₁ n₂).filter fun j => ω ∈ E (site s A n₂ j x) j).card : ℝ)} ≤
      ENNReal.ofReal ((2 * (R / s) + 5) ^ d * (1 + A ^ n₂) ^ d * Real.exp (-(C₁ * (Finset.Icc n₁ n₂).card))) := by
  have hA0 : 0 < A := by linarith
  have h := all_points (d := d) hs hA hR P n₂ (fun z => {ω | α * (Finset.Icc n₁ n₂).card ≤ (((Finset.Icc n₁ n₂).filter fun j => ω ∈ E (z j) j).card : ℝ)})
    (δ := ENNReal.ofReal (Real.exp (-(C₁ * (Finset.Icc n₁ n₂).card)))) fun x hx => ?_
  · rwa [← ENNReal.ofReal_mul (by positivity)] at h
  · have h1 := (hblock x hx).count_le_two_pow (fun j => restrictionSigma_le_ambient hY _) two_pos (E := fun j => E (site s A n₂ j x) j)
      (fun j => hE j j.2 _) (fun j => hq j j.2 _) (qOf_pos α C₁).le (qOf_le_one hα hC₁) (s := α * (Finset.Icc n₁ n₂).card) (by positivity)
    rw [Fintype.card_coe, qOf_pow hα] at h1
    have e : ∀ ω, (Finset.univ.filter fun j : Finset.Icc n₁ n₂ => ω ∈ E (site s A n₂ j x) j).card = ((Finset.Icc n₁ n₂).filter fun j => ω ∈ E (site s A n₂ j x) j).card := by
      intro ω
      rw [← Finset.card_map (Function.Embedding.subtype _)]
      congr 1; ext j; simp; tauto
    simp only [e] at h1
    rw [← ofReal_measureReal]
    exact ENNReal.ofReal_le_ofReal h1

theorem windowsSep_sites (hd : 1 ≤ d) {a b K : ℝ} (ha : 0 < a) (hab : a < b) (hK : 1 < K) :
    ∃ s A₀ : ℝ, 0 < s ∧ 1 < A₀ ∧ ∀ A : ℝ, A₀ ≤ A → ∀ (n₁ n₂ : ℤ) (x : Rd d), WindowsSep (fun j : Finset.Icc n₁ n₂ => win a b A (fun j => site s A n₂ j x) j) K := by
  obtain ⟨κ, A₀, hκ, hA₀, h⟩ := windowsSep_annuli hd ha hab hK
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  refine ⟨κ / d, A₀, by positivity, hA₀, fun A hA n₁ n₂ x => ?_⟩
  have hA1 : 1 ≤ A := by linarith
  have hA0 : 0 < A := by linarith
  refine h A x (fun j : Finset.Icc n₁ n₂ => site (κ / d) A n₂ j x) (fun j => A ^ (-(j : ℤ))) (fun j => j) hA (fun j => by positivity) Subtype.val_injective (fun i j _ => ?_) fun j => ?_
  · rw [← zpow_add₀ hA0.ne']; refine (congrArg (A ^ ·) ?_).le; ring
  · have h1 := norm_site_sub_le (d := d) (s := κ / d) (by positivity) hA1 (Finset.mem_Icc.1 j.2).2 x
    rwa [mul_div_cancel₀ _ hd0.ne'] at h1

open Classical in
/-- **Abundance of scales, whole-space field.** `E z j` is the failure at the center `z` and scale `A^{-j}`. -/
theorem abundance (hd : 1 ≤ d) {a b : ℝ} (ha : 0 < a) (hab : a < b) : ∃ s A₀ : ℝ, 0 < s ∧ 1 < A₀ ∧ ∀ A : ℝ, A₀ ≤ A → ∀ α C₁ : ℝ, 0 < α → 0 ≤ C₁ → ∃ q : ℝ, 0 < q ∧
    ∀ R : ℝ, 0 ≤ R → ∃ C : ℝ, 0 < C ∧ ∀ {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (h : Ω → DistRd d), IsWholeSpaceLGF h P →
      ∀ (n₁ n₂ : ℤ) (E : Rd d → ℤ → Set Ω), (∀ j ∈ Finset.Icc n₁ n₂, ∀ z, Loc P (restrictionSigma h (ann z (a * A ^ (-j)) (b * A ^ (-j)))) (E z j)) → (∀ j ∈ Finset.Icc n₁ n₂, ∀ z, P.real (E z j) ≤ q) →
      P {ω | ∃ x : Rd d, ‖x‖ ≤ R ∧ α * (Finset.Icc n₁ n₂).card ≤ (((Finset.Icc n₁ n₂).filter fun j => ω ∈ E (site s A n₂ j x) j).card : ℝ)} ≤
        ENNReal.ofReal (C * (1 + A ^ n₂) ^ d * Real.exp (-(C₁ * (Finset.Icc n₁ n₂).card))) := by
  obtain ⟨s, A₀, hs, hA₀, h⟩ := windowsSep_sites hd ha hab one_lt_two
  refine ⟨s, A₀, hs, hA₀, fun A hA α C₁ hα hC₁ => ⟨qOf α C₁, qOf_pos _ _, fun R hR => ⟨(2 * (R / s) + 5) ^ d, by positivity, ?_⟩⟩⟩
  intro Ω _ P _ f hf n₁ n₂ E hE hq
  exact abundance_of_blocks hs (by linarith) hR hα hC₁ hf.measurable (fun x _ => (h A hA n₁ n₂ x).blockBound one_le_two hf) hE hq

open Classical in
/-- **Abundance of scales, stationary field `X = H_{0,∞}`**, for the levels `j ≥ j₀`. -/
theorem abundance_stationary [NeZero d] (K : NoiseKernel d) {a b : ℝ} (ha : 0 < a) (hab : a < b) : ∃ s A₀ : ℝ, 0 < s ∧ 1 < A₀ ∧ ∀ A : ℝ, A₀ ≤ A → ∀ α C₁ : ℝ, 0 < α → 0 ≤ C₁ → ∃ q : ℝ, 0 < q ∧
    ∀ R : ℝ, 0 ≤ R → ∃ (C : ℝ) (j₀ : ℤ), 0 < C ∧ ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} (S : Setup K P),
      ∀ (n₁ n₂ : ℤ) (E : Rd d → ℤ → Set Ω), j₀ ≤ n₁ → (∀ j ∈ Finset.Icc n₁ n₂, ∀ z, Loc P (restrictionSigma S.Hfine (ann z (a * A ^ (-j)) (b * A ^ (-j)))) (E z j)) → (∀ j ∈ Finset.Icc n₁ n₂, ∀ z, P.real (E z j) ≤ q) →
      P {ω | ∃ x : Rd d, ‖x‖ ≤ R ∧ α * (Finset.Icc n₁ n₂).card ≤ (((Finset.Icc n₁ n₂).filter fun j => ω ∈ E (site s A n₂ j x) j).card : ℝ)} ≤
        ENNReal.ofReal (C * (1 + A ^ n₂) ^ d * Real.exp (-(C₁ * (Finset.Icc n₁ n₂).card))) := by
  have hd : 1 ≤ d := NeZero.one_le
  have hb : 0 < b := ha.trans hab
  obtain ⟨s, A₀, hs, hA₀, h⟩ := windowsSep_sites hd ha hab (K := 3 / 2) (by norm_num)
  refine ⟨s, A₀, hs, hA₀, fun A hA α C₁ hα hC₁ => ⟨qOf α C₁, qOf_pos _ _, fun R hR => ?_⟩⟩
  have hA1 : 1 < A := by linarith
  have hA0 : 0 < A := by linarith
  obtain ⟨ρ, hρ, hst⟩ := stationary_blockBound K (p := 3 / 2) (p' := 2) (by norm_num) (by norm_num) (R + d * s + b)
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one (show 0 < ρ / b by positivity) (inv_lt_one_of_one_lt₀ hA1)
  refine ⟨(2 * (R / s) + 5) ^ d, k, by positivity, ?_⟩
  intro Ω _ P S n₁ n₂ E hn hE hq
  have hP := S.isProbabilityMeasure
  refine abundance_of_blocks hs hA1.le hR hα hC₁ S.fine.measurable (fun x hx => ?_) hE hq
  have hr : ∀ j : Finset.Icc n₁ n₂, A ^ (-(j : ℤ)) ≤ A⁻¹ ^ k := by
    intro j
    rw [inv_pow, ← zpow_natCast, ← zpow_neg]
    exact zpow_le_zpow_right₀ hA1.le (by have := (Finset.mem_Icc.1 j.2).1; omega)
  have hr1 : ∀ j : Finset.Icc n₁ n₂, A ^ (-(j : ℤ)) ≤ 1 := fun j => (hr j).trans (pow_le_one₀ (inv_nonneg.2 hA0.le) (inv_le_one_of_one_le₀ hA1.le))
  refine hst S _ (fun j => site s A n₂ j x) (fun j y hy => ?_) (fun j y hy => ?_) (h A hA n₁ n₂ x)
  · rw [Metric.mem_closedBall, dist_eq_norm]
    have h1 := ((hr j).trans hk.le)
    rw [le_div_iff₀ hb, mul_comm] at h1
    exact hy.2.le.trans h1
  · rw [mem_closedBall_zero_iff]
    have h1 := norm_site_sub_le (d := d) hs hA1.le (Finset.mem_Icc.1 j.2).2 x
    have h2 : (d : ℝ) * s * A ^ (-(j : ℤ)) ≤ d * s * 1 := mul_le_mul_of_nonneg_left (hr1 j) (by positivity)
    have h3 : b * A ^ (-(j : ℤ)) ≤ b * 1 := mul_le_mul_of_nonneg_left (hr1 j) hb.le
    have h4 : ‖y - site s A n₂ j x‖ < b * A ^ (-(j : ℤ)) := hy.2
    have e : y = (y - site s A n₂ j x) + (site s A n₂ j x - x) + x := by abel
    rw [e]
    refine (norm_add_le _ _).trans ?_
    linarith [norm_add_le (y - site s A n₂ j x) (site s A n₂ j x - x)]

end ChargeContinuity.Sep
