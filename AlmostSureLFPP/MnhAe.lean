import AlmostSureLFPP.MnhMesh

/-!
# Step J6 (many good scales, field model), part 3: all large numbers of levels at once, almost sure forms

* `tail_all`: one centre; with probability `≥ 1 - 2·2^{-An₁}` at most `δ|𝒥_n|` of the levels in `𝒥_n` are bad for ALL `n ≥ n₁`. `eventually_ae`: almost surely for all large `n`.
* `mesh_eventually_ae`: the same around all mesh points of every cube.
* `infinite_ae`: if `P(E j) ≥ p₀` for `j` in an infinite set of levels (small or large scales), then almost surely infinitely many of these events occur.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology
open PositiveQMetric
open HigherDimLQGMetric (IsWholeSpaceLGF IsNormalizedLGF DistRd gridPts)
open HigherDimLFPP.DGZ (cbox obox)
open scoped ENNReal

namespace AlmostSureLFPP.Mnh

variable {d : ℕ}

theorem tsum_tail : ∑' k : ℕ, ENNReal.ofReal ((2⁻¹ : ℝ) ^ k) = 2 := by
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun k => by positivity) (summable_geometric_of_lt_one (by norm_num) (by norm_num)), tsum_geometric_inv_two]
  norm_num

open Classical in
/-- **One centre, all `n ≥ n₁` at once.** The events may depend on `n`. -/
theorem tail_all (hd : 1 ≤ d) {a b δ c : ℝ} (ha : 0 < a) (hab : a < b) (hδ : 0 < δ) (hc : 0 < c) (A : ℝ) :
    ∃ p₀ : ℝ, 0 ≤ p₀ ∧ p₀ < 1 ∧
      ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (h : Ω → DistRd d), IsWholeSpaceLGF h P →
      ∀ (z : Space d) (s : ℝ), 0 < s → ∀ (𝒥 : ℕ → Finset ℤ) (E : ℕ → ℤ → Set Ω) (n₁ : ℕ), (∀ n ≥ n₁, c * n ≤ (𝒥 n).card) →
      (∀ n ≥ n₁, ∀ j ∈ 𝒥 n, IsLoc P h (lshl z (a * rad s j) (b * rad s j)) (E n j) ∧ ENNReal.ofReal p₀ ≤ P (E n j)) →
      P {ω | ∃ n ≥ n₁, δ * (𝒥 n).card < (((𝒥 n).filter fun j => ω ∉ E n j).card : ℝ)} ≤ ENNReal.ofReal (2 * (2 : ℝ) ^ (-(A * n₁))) := by
  obtain ⟨p₀, h0, h1, H⟩ := count_bound hd ha hab hδ (max A 1 / c)
  refine ⟨p₀, h0, h1, fun {Ω _} P _ h hh z s hs 𝒥 E n₁ h𝒥 hE => ?_⟩
  have hB : 1 ≤ max A 1 := le_max_right _ _
  have hone : ∀ k : ℕ, P {ω | δ * (𝒥 (n₁ + k)).card < (((𝒥 (n₁ + k)).filter fun j => ω ∉ E (n₁ + k) j).card : ℝ)} ≤ ENNReal.ofReal ((2 : ℝ) ^ (-(A * n₁))) * ENNReal.ofReal ((2⁻¹ : ℝ) ^ k) := fun k => by
    have hk : n₁ + k ≥ n₁ := Nat.le_add_right _ _
    refine (H P h hh z s hs _ _ (fun j hj => (hE _ hk j hj).1) fun j hj => (hE _ hk j hj).2).trans ?_
    have e : (2⁻¹ : ℝ) ^ k = (2 : ℝ) ^ (-(k : ℝ)) := by rw [Real.rpow_neg zero_le_two, Real.rpow_natCast, inv_pow]
    rw [← ENNReal.ofReal_mul (by positivity), e, ← Real.rpow_add two_pos]
    refine ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow_of_exponent_le one_le_two ?_)
    have h2 : max A 1 * ((n₁ + k : ℕ) : ℝ) ≤ max A 1 / c * (𝒥 (n₁ + k)).card := by
      calc max A 1 * ((n₁ + k : ℕ) : ℝ) = max A 1 / c * (c * ((n₁ + k : ℕ) : ℝ)) := by field_simp
        _ ≤ _ := mul_le_mul_of_nonneg_left (h𝒥 _ hk) (by positivity)
    push_cast at h2
    have h3 := mul_le_mul_of_nonneg_right (le_max_left A 1) (Nat.cast_nonneg (α := ℝ) n₁)
    have h4 := mul_le_mul_of_nonneg_right hB (Nat.cast_nonneg (α := ℝ) k)
    linarith
  calc _ ≤ P (⋃ k : ℕ, {ω | δ * (𝒥 (n₁ + k)).card < (((𝒥 (n₁ + k)).filter fun j => ω ∉ E (n₁ + k) j).card : ℝ)}) := measure_mono fun ω hω => by
        obtain ⟨n, hn, h3⟩ := hω
        obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
        exact mem_iUnion.2 ⟨k, h3⟩
    _ ≤ ∑' k : ℕ, ENNReal.ofReal ((2 : ℝ) ^ (-(A * n₁))) * ENNReal.ofReal ((2⁻¹ : ℝ) ^ k) := (measure_iUnion_le _).trans (ENNReal.tsum_le_tsum hone)
    _ = _ := by
        rw [ENNReal.tsum_mul_left, tsum_tail, mul_comm 2, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_ofNat]

open Classical in
/-- **One centre, almost surely for all large `n`.** -/
theorem eventually_ae (hd : 1 ≤ d) {a b δ c : ℝ} (ha : 0 < a) (hab : a < b) (hδ : 0 < δ) (hc : 0 < c) :
    ∃ p₀ : ℝ, 0 ≤ p₀ ∧ p₀ < 1 ∧
      ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (h : Ω → DistRd d), IsWholeSpaceLGF h P →
      ∀ (z : Space d) (s : ℝ), 0 < s → ∀ (𝒥 : ℕ → Finset ℤ) (E : ℕ → ℤ → Set Ω), (∀ᶠ n : ℕ in atTop, c * n ≤ (𝒥 n).card) →
      (∀ᶠ n in atTop, ∀ j ∈ 𝒥 n, IsLoc P h (lshl z (a * rad s j) (b * rad s j)) (E n j) ∧ ENNReal.ofReal p₀ ≤ P (E n j)) →
      ∀ᵐ ω ∂P, ∀ᶠ n in atTop, (((𝒥 n).filter fun j => ω ∉ E n j).card : ℝ) ≤ δ * (𝒥 n).card := by
  obtain ⟨p₀, h0, h1, H⟩ := tail_all hd ha hab hδ hc 1
  refine ⟨p₀, h0, h1, fun {Ω _} P _ h hh z s hs 𝒥 E h𝒥 hE => ?_⟩
  obtain ⟨N, hN⟩ := eventually_atTop.1 (h𝒥.and hE)
  have hb : ∀ k : ℕ, P {ω | ¬ ∀ᶠ n in atTop, (((𝒥 n).filter fun j => ω ∉ E n j).card : ℝ) ≤ δ * (𝒥 n).card} ≤ ENNReal.ofReal (2 * (2⁻¹ : ℝ) ^ k) := fun k => by
    have h2 := H P h hh z s hs 𝒥 E (N + k) (fun n hn => (hN n (by omega)).1) fun n hn => (hN n (by omega)).2
    refine (measure_mono fun ω hω => ?_).trans (h2.trans (ENNReal.ofReal_le_ofReal ?_))
    · by_contra h3
      refine hω (eventually_atTop.2 ⟨N + k, fun n hn => ?_⟩)
      by_contra h4
      exact h3 ⟨n, hn, not_le.1 h4⟩
    · rw [one_mul, Real.rpow_neg zero_le_two, Real.rpow_natCast, ← inv_pow]
      gcongr 2 * ?_
      exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
  have hlim : Tendsto (fun k : ℕ => ENNReal.ofReal (2 * (2⁻¹ : ℝ) ^ k)) atTop (𝓝 0) := by
    have := ENNReal.tendsto_ofReal ((tendsto_pow_atTop_nhds_zero_of_lt_one (r := (2⁻¹ : ℝ)) (by norm_num) (by norm_num)).const_mul 2)
    simpa using this
  exact le_antisymm (ge_of_tendsto' hlim hb) zero_le

open Classical in
/-- **All mesh points of every cube, almost surely for all large `n`**: mesh `s2^{-βn}/100`, `|𝒥_n| ≥ cβn`. `p₀` does not depend on the cube. -/
theorem mesh_eventually_ae (hd : 1 ≤ d) {a b δ c β : ℝ} (ha : 0 < a) (hab : a < b) (hδ : 0 < δ) (hc : 0 < c) (hβ : 0 < β) :
    ∃ p₀ : ℝ, 0 ≤ p₀ ∧ p₀ < 1 ∧
      ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (h : Ω → DistRd d), IsWholeSpaceLGF h P →
      ∀ (w : Space d) (s : ℝ), 0 < s → ∀ (𝒥 : ℕ → Finset ℤ) (E : ℕ → Space d → ℤ → Set Ω), (∀ n : ℕ, c * (β * n) ≤ (𝒥 n).card) →
      (∀ n, ∀ z, ∀ j ∈ 𝒥 n, IsLoc P h (lshl z (a * rad s j) (b * rad s j)) (E n z j) ∧ ENNReal.ofReal p₀ ≤ P (E n z j)) →
      ∀ᵐ ω ∂P, ∀ R : ℕ, ∀ᶠ n : ℕ in atTop, ∀ z ∈ gridPts (s * (2 : ℝ) ^ (-(β * n)) / 100) ∩ cbox w (s * R), (((𝒥 n).filter fun j => ω ∉ E n z j).card : ℝ) ≤ δ * (𝒥 n).card := by
  obtain ⟨p₀, h0, h1, H⟩ := many_scales hd ha hab hδ hc (1 / β)
  refine ⟨p₀, h0, h1, fun {Ω _} P _ h hh w s hs 𝒥 E h𝒥 hE => ae_all_iff.2 fun R => ?_⟩
  have hb : ∀ n : ℕ, P {ω | ∃ z ∈ gridPts (s * (2 : ℝ) ^ (-(β * n)) / 100) ∩ cbox w (s * R), δ * (𝒥 n).card < (((𝒥 n).filter fun j => ω ∉ E n z j).card : ℝ)} ≤
      ENNReal.ofReal (201 ^ d * (1 + (R : ℝ)) ^ d) * ENNReal.ofReal ((2⁻¹ : ℝ) ^ n) := fun n => by
    refine (H P h hh w s R (β * n) hs (Nat.cast_nonneg R) (by positivity) (𝒥 n) (h𝒥 n) (E n) fun z _ j hj => hE n z j hj).trans_eq ?_
    rw [← ENNReal.ofReal_mul (by positivity)]
    congr 2
    rw [show 1 / β * (β * n) = (n : ℝ) by field_simp, Real.rpow_neg zero_le_two, Real.rpow_natCast, inv_pow]
  have hs' : ∑' n : ℕ, P {ω | ∃ z ∈ gridPts (s * (2 : ℝ) ^ (-(β * n)) / 100) ∩ cbox w (s * R), δ * (𝒥 n).card < (((𝒥 n).filter fun j => ω ∉ E n z j).card : ℝ)} ≠ ∞ := by
    refine ((ENNReal.tsum_le_tsum hb).trans_lt ?_).ne
    rw [ENNReal.tsum_mul_left, tsum_tail]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (by norm_num)
  filter_upwards [ae_eventually_notMem hs'] with ω hω
  filter_upwards [hω] with n hn z hz
  by_contra h3
  exact hn ⟨z, hz, not_le.1 h3⟩

/-- `n` elements of an infinite set of integers outside `[-n,n]` -/
theorem exists_far {S : Set ℤ} (hS : S.Infinite) (n : ℕ) : ∃ 𝒥 : Finset ℤ, (𝒥 : Set ℤ) ⊆ S ∧ 𝒥.card = n ∧ ∀ j ∈ 𝒥, n < |j| := by
  obtain ⟨T, hT, hn⟩ := (hS.sdiff (Finset.Icc (-(n : ℤ)) n).finite_toSet).exists_subset_card_eq n
  refine ⟨T, hT.trans sdiff_subset, hn, fun j hj => ?_⟩
  have h1 := (hT hj).2
  simp only [Finset.coe_Icc, mem_Icc, ← abs_le, not_le] at h1
  exact h1

/-- **Infinitely many good levels, almost surely**, in any infinite set `S ⊂ ℤ` of levels at which the events have probability `≥ p₀`. For large scales take `S ⊂ (-∞,0]`: the radius is `s2^{|j|}`. `p₀` depends on `(d,a,b)` only. -/
theorem infinite_ae (hd : 1 ≤ d) {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    ∃ p₀ : ℝ, 0 ≤ p₀ ∧ p₀ < 1 ∧
      ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (h : Ω → DistRd d), IsWholeSpaceLGF h P →
      ∀ (z : Space d) (s : ℝ), 0 < s → ∀ (S : Set ℤ) (E : ℤ → Set Ω), S.Infinite →
      (∀ j ∈ S, IsLoc P h (lshl z (a * rad s j) (b * rad s j)) (E j) ∧ ENNReal.ofReal p₀ ≤ P (E j)) →
      ∀ᵐ ω ∂P, {j ∈ S | ω ∈ E j}.Infinite := by
  classical
  obtain ⟨p₀, h0, h1, H⟩ := eventually_ae hd ha hab (δ := 1 / 2) (c := 1) (by norm_num) one_pos
  refine ⟨p₀, h0, h1, fun {Ω _} P _ h hh z s hs S E hS hE => ?_⟩
  choose 𝒥 h𝒥 hcard hfar using exists_far hS
  filter_upwards [H P h hh z s hs 𝒥 (fun _ => E) (Eventually.of_forall fun n => by rw [hcard, one_mul]) (Eventually.of_forall fun n j hj => hE j (h𝒥 n hj))] with ω hω hfin
  obtain ⟨M, hM⟩ : ∃ M : ℕ, ∀ j ∈ {j ∈ S | ω ∈ E j}, |j| ≤ M := by
    obtain ⟨M, hM⟩ := (hfin.image fun j => |j|).bddAbove
    exact ⟨M.toNat, fun j hj => (hM (mem_image_of_mem _ hj)).trans (Int.self_le_toNat M)⟩
  obtain ⟨n, hn, hnM⟩ := (hω.and (eventually_ge_atTop (M + 1))).exists
  have h2 : ((𝒥 n).filter fun j => ω ∉ E j) = 𝒥 n := Finset.filter_true_of_mem fun j hj h3 => by
    have h4 := hM j ⟨h𝒥 n hj, h3⟩
    have h5 := hfar n j hj
    omega
  rw [h2, hcard] at hn
  have : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  linarith

end AlmostSureLFPP.Mnh
