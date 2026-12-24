import StrongConfluence.ResClip

/-!
# The resampling, the final statements

`η = 2^{-n}`, `log(1/η) = Lg n`, `𝔟 = bb n = (log 1/η)^{-2}`, `T = TT C n = C √(log 1/η)`, `C = C_T = cT A κ`, where the family has at most `η^{-κ}` labels and the exceptional probability is `≤ 4 e² η^A`.

* `resampling_coef`, `resampling`: the resampling for every finite family `J` of labels with depth `≤ B n` and sides `≤ η^β`. Order of the constants: `A`, `κ`, then `C_T = cT A κ`, then `n₀` (it depends on all of them and on `B`, `β`, `ξ`, the constants `Q`), then `J` and the noise.
* `rsv F B β n`: the labels of the cubes of depth `≤ B n` and side `≤ η^β` which meet `F`; `card_rsv`: `κ = B d + 1`; `overlap_rsv`: overlap `≤ C log(1/η)`
* `reserved_family`: both together
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology ProbabilityTheory
open PositiveQMetric hiding Test
open NonposCharge NonposCharge.Proofs
open HigherDimLFPP.DGZ (cbox obox)
open StrongConfluence.Nrm StrongConfluence.Noi
open scoped ENNReal NNReal

namespace StrongConfluence.Res

variable {d : ℕ} {ξ q : ℝ} {ρ : PinDensity (Space d)} {D : Dist (Space d) → LSCMetric (Space d)}

/-! ### Constants -/

/-- `log(1/η)` for `η = 2^{-n}` -/
def Lg (n : ℕ) : ℝ := n * Real.log 2
/-- `𝔟 = (log 1/η)^{-2}` -/
def bb (n : ℕ) : ℝ := (Lg n ^ 2)⁻¹
/-- `T = C √(log 1/η)` -/
def TT (C : ℝ) (n : ℕ) : ℝ := C * √(Lg n)
/-- `C_T` -/
def cT (A κ : ℝ) : ℝ := 2 * √(A + κ)

theorem Lg_nonneg (n : ℕ) : 0 ≤ Lg n := mul_nonneg (Nat.cast_nonneg n) (Real.log_nonneg one_le_two)
theorem bb_nonneg (n : ℕ) : 0 ≤ bb n := by unfold bb; positivity
theorem cT_nonneg (A κ : ℝ) : 0 ≤ cT A κ := by unfold cT; positivity
theorem TT_nonneg {C : ℝ} (hC : 0 ≤ C) (n : ℕ) : 0 ≤ TT C n := mul_nonneg hC (Real.sqrt_nonneg _)
theorem two_rpow_eq (x : ℝ) (n : ℕ) : (2 : ℝ) ^ (x * n) = Real.exp (x * Lg n) := by
  rw [Real.rpow_def_of_pos two_pos, Lg]; congr 1; ring

/-- `e^{-T²/4} = η^{A+κ}` -/
theorem exp_TT {A κ : ℝ} (h : 0 ≤ A + κ) (n : ℕ) : Real.exp (-TT (cT A κ) n ^ 2 / 4) = (2 : ℝ) ^ (-(A + κ) * n) := by
  rw [two_rpow_eq]; congr 1
  rw [TT, cT, mul_pow, mul_pow, Real.sq_sqrt h, Real.sq_sqrt (Lg_nonneg n)]; ring

/-- `log(1/η) 𝔟 T → 0` -/
theorem exists_small {c C : ℝ} (hc : 0 ≤ c) (hC : 0 ≤ C) (B : ℕ) : ∃ n₀ : ℕ, ∀ n ≥ n₀, bb n < 1 ∧ c * (B * n + 1) * (2 * bb n * TT C n) ≤ Real.log 2 := by
  have hl : 0 < Real.log 2 := Real.log_pos one_lt_two
  set c' : ℝ := 2 * c * C * (B / Real.log 2 + 1) with hc'
  have hc0 : 0 ≤ c' := by positivity
  set m : ℝ := max 2 (c' / Real.log 2)
  have hm : 2 ≤ m := le_max_left _ _
  obtain ⟨n₀, hn₀⟩ := exists_nat_ge (m ^ 2 / Real.log 2)
  refine ⟨n₀, fun n hn => ?_⟩
  have h1 : m ^ 2 ≤ Lg n := by
    rw [div_le_iff₀ hl] at hn₀
    exact hn₀.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hn) hl.le)
  obtain ⟨s, hs, hs2⟩ : ∃ s, m ≤ s ∧ s ^ 2 = Lg n := ⟨√(Lg n), Real.le_sqrt_of_sq_le h1, Real.sq_sqrt (Lg_nonneg n)⟩
  have hs0 : 0 < s := by linarith
  have hsq : √(Lg n) = s := by rw [← hs2, Real.sqrt_sq hs0.le]
  have h3 : (1 : ℝ) < Lg n ^ 2 := by
    have h2 : 4 ≤ Lg n := by nlinarith
    nlinarith
  refine ⟨inv_lt_one_of_one_lt₀ h3, ?_⟩
  have h4 : (B : ℝ) * n + 1 ≤ (B / Real.log 2 + 1) * s ^ 2 := by
    have h5 : (B : ℝ) * n = B / Real.log 2 * s ^ 2 := by rw [hs2, Lg]; field_simp
    rw [h5, add_mul, one_mul]; gcongr; nlinarith
  have h6 : c' / s ≤ Real.log 2 := by
    rw [div_le_iff₀ hs0, mul_comm]
    exact (div_le_iff₀ hl).1 ((le_max_right _ _).trans hs)
  refine le_trans ?_ h6
  have h7 : 0 ≤ c * (2 * bb n * TT C n) := mul_nonneg hc (mul_nonneg (mul_nonneg two_pos.le (bb_nonneg n)) (TT_nonneg hC n))
  calc c * (B * n + 1) * (2 * bb n * TT C n) = c * (2 * bb n * TT C n) * (B * n + 1) := by ring
    _ ≤ c * (2 * bb n * TT C n) * ((B / Real.log 2 + 1) * s ^ 2) := mul_le_mul_of_nonneg_left h4 h7
    _ = c' / s := by rw [bb, TT, hsq, ← hs2, hc']; field_simp

theorem exists_side (a : ℝ) {β : ℝ} (hβ : 0 < β) : ∃ n₀ : ℕ, ∀ n ≥ n₀, a * (2 : ℝ) ^ (-β * n) ≤ 1 := by
  have hl : 0 < Real.log 2 := Real.log_pos one_lt_two
  obtain ⟨n₀, hn₀⟩ := exists_nat_ge (a / (β * Real.log 2))
  refine ⟨n₀, fun n hn => ?_⟩
  rw [two_rpow_eq, neg_mul, Real.exp_neg, ← div_eq_mul_inv, div_le_one (Real.exp_pos _)]
  have h1 : a ≤ β * Lg n := by
    rw [div_le_iff₀ (by positivity)] at hn₀
    have h2 : (n₀ : ℝ) ≤ n := by exact_mod_cast hn
    refine hn₀.trans ((mul_le_mul_of_nonneg_right h2 (by positivity)).trans (le_of_eq ?_))
    rw [Lg]; ring
  linarith [Real.add_one_le_exp (β * Lg n)]

/-! ### The family -/

theorem card_sub {α : Type*} (J : Finset α) (p r : α → Prop) [DecidablePred r] [Fintype {i : J // p i}] (h : ∀ i, p i → r i) : Fintype.card {i : J // p i} ≤ (J.filter r).card := by
  classical
  rw [← Fintype.card_coe]
  refine Fintype.card_le_of_injective (fun i : {i : J // p i} => (⟨(i.1 : α), Finset.mem_filter.2 ⟨i.1.2, h _ i.2⟩⟩ : {x // x ∈ J.filter r})) fun i j hij => ?_
  exact Subtype.ext (Subtype.ext (congrArg (fun y : {x // x ∈ J.filter r} => (y : α)) hij))

/-- the overlap of the supports of the fields of a family -/
theorem Par.card_support {K : NoiseKernel d} (Q : Par K) (J : Finset (Idx d)) {N : ℕ} (hJ : ∀ i ∈ J, i.1.1 ≤ N) (x : Space d) :
    (Fintype.card {i : J // Q.g i x ≠ 0} : ℝ) ≤ 2 * (N + 1) * (2 * Q.C + 1) ^ d := by
  classical
  exact (Nat.cast_le.2 (card_sub J (fun i => Q.g i x ≠ 0) (fun i => x ∈ cbox (ctr i.1) (Q.C * side i.1)) fun i hi => not_not.1 fun h => hi (Q.g_eq_zero i h))).trans (overlap J hJ Q.C_pos.le x)

/-- **The resampling, for any frame.** Given `A` (the exponent of the probability) and `κ` (the exponent of the number of labels), let `C_T = cT A κ`. For all large `n`, `η = 2^{-n}`, every finite family `J` of labels with depth `≤ B n`
and at most `η^{-κ}` elements, and every field `h = R + Σ_{i ∈ J} Z_i g_i` (`Coef`), all clauses of `Reserve` hold with `𝔟 = (log 1/η)^{-2}`, `T = C_T √(log 1/η)` and the exceptional probability `4 e² η^A`. -/
theorem resampling_coef (hd : 2 ≤ d) (hD : IsExponentialMetric ξ q ρ D) {K : NoiseKernel d} (Q : Par K) {A κ : ℝ} (hA : 0 ≤ A) (hκ : 0 ≤ κ) (B : ℕ) :
    ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ J : Finset (Idx d), (∀ i ∈ J, i.1.1 ≤ B * n) → (J.card : ℝ) ≤ (2 : ℝ) ^ (κ * n) →
      ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {h : Ω → Dist (Space d)} {Z : Ω → J → ℝ} {R : Ω → Dist (Space d)}, Coef P h (fun i : J => Q.g i) Z R →
        Reserve ξ ρ D P h (fun i : J => Q.g i) Z R (bb n) (TT (cT A κ) n) (4 * Real.exp 2 * (2 : ℝ) ^ (-A * n)) := by
  obtain ⟨n₁, h1⟩ := exists_small (c := |ξ| * (2 * (2 * Q.C + 1) ^ d * Q.up)) (by have := Q.up_pos; have := Q.C_pos; positivity) (cT_nonneg A κ) B
  refine ⟨n₁, fun n hn J hJ hJc Ω _ P _ h Z R H => ?_⟩
  obtain ⟨hb, hs⟩ := h1 n hn
  have R := reserve_of hd hD H (N := 2 * ((B * n : ℕ) + 1) * (2 * Q.C + 1) ^ d) Q.up_pos.le (fun i x => by rw [abs_of_nonneg (Q.g_nonneg _ x)]; exact Q.g_le _ x) (Q.card_support J hJ) (bb_nonneg n) hb (TT_nonneg (cT_nonneg A κ) n)
    (by refine le_trans (le_of_eq ?_) hs; push_cast; ring)
  refine { R with prob := R.prob.trans ?_ }
  rw [exp_TT (add_nonneg hA hκ), Fintype.card_coe]
  have h3 : (2 : ℝ) ^ (κ * n) * (2 : ℝ) ^ (-(A + κ) * n) = (2 : ℝ) ^ (-A * n) := by rw [← Real.rpow_add two_pos]; congr 1; ring
  calc (J.card : ℝ) * (4 * Real.exp 2 * (2 : ℝ) ^ (-(A + κ) * n)) ≤ (2 : ℝ) ^ (κ * n) * (4 * Real.exp 2 * (2 : ℝ) ^ (-(A + κ) * n)) := mul_le_mul_of_nonneg_right hJc (by positivity)
    _ = 4 * Real.exp 2 * ((2 : ℝ) ^ (κ * n) * (2 : ℝ) ^ (-(A + κ) * n)) := by ring
    _ = _ := by rw [h3]

/-- the frame of a family with sides `≤ η^β`, for the field of the noise -/
theorem exists_frame [NeZero d] {K : NoiseKernel d} (Q : Par K) {β : ℝ} (hβ : 0 < β) : ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ J : Finset (Idx d), (∀ i ∈ J, side i.1 ≤ (2 : ℝ) ^ (-β * n)) →
    ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} (S : Setup K P), Coef P (field S) (fun i : J => Q.g i) (fun ω (i : J) => S.W (Q.e i) ω) (rst S (fun i : J => Q.e i) fun i : J => Q.g i) := by
  obtain ⟨n₂, h2⟩ := exists_side (3 / 2 * Q.A) hβ
  have hA0 := Q.A_pos
  exact ⟨n₂, fun n hn J hJs Ω _ P S => coef_field S Q J fun i hi => (mul_le_mul_of_nonneg_left (hJs i hi) (by positivity)).trans (h2 n hn)⟩

/-- **The resampling, for the field of the noise**: `resampling_coef` with `exists_frame`. -/
theorem resampling [NeZero d] (hd : 2 ≤ d) (hD : IsExponentialMetric ξ q ρ D) {K : NoiseKernel d} (Q : Par K) {A κ : ℝ} (hA : 0 ≤ A) (hκ : 0 ≤ κ) (B : ℕ) {β : ℝ} (hβ : 0 < β) :
    ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ J : Finset (Idx d), (∀ i ∈ J, i.1.1 ≤ B * n) → (∀ i ∈ J, side i.1 ≤ (2 : ℝ) ^ (-β * n)) → (J.card : ℝ) ≤ (2 : ℝ) ^ (κ * n) →
      ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} (S : Setup K P),
        Reserve ξ ρ D P (field S) (fun i : J => Q.g i) (fun ω (i : J) => S.W (Q.e i) ω) (rst S (fun i : J => Q.e i) fun i : J => Q.g i) (bb n) (TT (cT A κ) n) (4 * Real.exp 2 * (2 : ℝ) ^ (-A * n)) := by
  obtain ⟨n₁, h1⟩ := resampling_coef (ξ := ξ) (ρ := ρ) hd hD Q hA hκ B
  obtain ⟨n₂, h2⟩ := exists_frame Q hβ
  refine ⟨max n₁ n₂, fun n hn J hJ hJs hJc Ω _ P S => ?_⟩
  have := S.whiteNoise.isProbabilityMeasure
  exact h1 n ((le_max_left _ _).trans hn) J hJ hJc (h2 n ((le_max_right _ _).trans hn) J hJs S)

/-- the reserved labels: cubes of depth `≤ B n` and side `≤ η^β` which meet `F`, both labels -/
def rsv (F : Set (Space d)) (B : ℕ) (β : ℝ) (n : ℕ) : Finset (Idx d) := by
  classical exact ((cubes F (B * n)).filter fun c => side c ≤ (2 : ℝ) ^ (-β * n)) ×ˢ Finset.univ

theorem mem_rsv {F : Set (Space d)} {R : ℝ} (hF : F ⊆ cbox 0 R) {B : ℕ} {β : ℝ} {n : ℕ} {i : Idx d} : i ∈ rsv F B β n ↔ i.1.1 ≤ B * n ∧ side i.1 ≤ (2 : ℝ) ^ (-β * n) ∧ (cub i.1 ∩ F).Nonempty := by
  classical
  rw [rsv, Finset.mem_product, Finset.mem_filter, mem_cubes hF]
  simp only [Finset.mem_univ, and_true]; tauto

/-- **Count**: at most `η^{-(B d + 1)}` reserved labels for large `n` -/
theorem card_rsv {F : Set (Space d)} {R : ℝ} (hR : 0 ≤ R) (hF : F ⊆ cbox 0 R) (B : ℕ) (β : ℝ) : ∃ n₀ : ℕ, ∀ n ≥ n₀, ((rsv F B β n).card : ℝ) ≤ (2 : ℝ) ^ (((B * d + 1 : ℕ) : ℝ) * n) := by
  classical
  set c : ℝ := 2 * (2 * R + 3) ^ d
  have h1 : Tendsto (fun n : ℕ => c * ((B : ℝ) * ((n : ℝ) ^ 1 / 2 ^ n) + (n : ℝ) ^ 0 / 2 ^ n)) atTop (𝓝 (c * (B * 0 + 0))) :=
    (((tendsto_pow_const_div_const_pow_of_one_lt 1 one_lt_two).const_mul _).add (tendsto_pow_const_div_const_pow_of_one_lt 0 one_lt_two)).const_mul _
  rw [mul_zero, add_zero, mul_zero] at h1
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.1 (h1.eventually (ge_mem_nhds one_pos))
  refine ⟨n₀, fun n hn => ?_⟩
  have h2 : c * (B * n + 1) ≤ 2 ^ n := by
    have := hn₀ n hn
    have hp : (0 : ℝ) < 2 ^ n := by positivity
    rw [pow_one, pow_zero, ← mul_div_assoc, ← add_div, ← mul_div_assoc, div_le_one hp] at this
    exact this
  have h3 : ((rsv F B β n).card : ℝ) ≤ 2 * ((cubes F (B * n)).card : ℝ) := by
    rw [rsv, Finset.card_product, Finset.card_univ, Fintype.card_fin, Nat.cast_mul, mul_comm]
    exact mul_le_mul_of_nonneg_left (Nat.cast_le.2 (Finset.card_filter_le _ _)) (by norm_num)
  have h4 : 2 * ((R + 1) * 2 ^ (B * n)) + 1 ≤ (2 * R + 3) * (2 : ℝ) ^ (B * n) := by
    have : (1 : ℝ) ≤ 2 ^ (B * n) := one_le_pow₀ one_le_two
    linarith
  calc ((rsv F B β n).card : ℝ) ≤ 2 * ((cubes F (B * n)).card : ℝ) := h3
    _ ≤ 2 * (((B * n : ℕ) + 1) * (2 * ((R + 1) * 2 ^ (B * n)) + 1) ^ d) := by gcongr; exact card_cubes hR hF (B * n)
    _ ≤ 2 * (((B * n : ℕ) + 1) * ((2 * R + 3) * (2 : ℝ) ^ (B * n)) ^ d) := by gcongr
    _ = c * (B * n + 1) * (2 : ℝ) ^ (B * n * d) := by simp only [c]; rw [mul_pow, ← pow_mul]; push_cast; ring
    _ ≤ 2 ^ n * (2 : ℝ) ^ (B * n * d) := mul_le_mul_of_nonneg_right h2 (by positivity)
    _ = _ := by rw [← pow_add, ← Nat.cast_mul, Real.rpow_natCast]; congr 1; ring

/-- **Overlap**: at most `C log(1/η)` reserved fields are different from `0` at a point -/
theorem overlap_rsv {F : Set (Space d)} {R : ℝ} (hF : F ⊆ cbox 0 R) {K : NoiseKernel d} (Q : Par K) (B : ℕ) (β : ℝ) {n : ℕ} (hn : 1 ≤ n) (x : Space d) :
    (Fintype.card {i : rsv F B β n // Q.g i x ≠ 0} : ℝ) ≤ 2 * (B + 1) * (2 * Q.C + 1) ^ d / Real.log 2 * Lg n := by
  refine (Q.card_support _ (fun i hi => ((mem_rsv hF).1 hi).1) x).trans ?_
  have hl : 0 < Real.log 2 := Real.log_pos one_lt_two
  have h1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have h2 : 2 * (B + 1) * (2 * Q.C + 1) ^ d / Real.log 2 * Lg n = 2 * ((B + 1) * n) * (2 * Q.C + 1) ^ d := by rw [Lg]; field_simp
  have := Q.C_pos
  rw [h2]; push_cast; gcongr; nlinarith

/-- **The resampling for the reserved family of a bounded set `F`**, with `C_T = cT A (B d + 1)`. -/
theorem reserved_family [NeZero d] (hd : 2 ≤ d) (hD : IsExponentialMetric ξ q ρ D) {K : NoiseKernel d} (Q : Par K) {A : ℝ} (hA : 0 ≤ A) (B : ℕ) {β : ℝ} (hβ : 0 < β) {F : Set (Space d)} (hF : Bornology.IsBounded F) :
    ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} (S : Setup K P),
      Reserve ξ ρ D P (field S) (fun i : rsv F B β n => Q.g i) (fun ω (i : rsv F B β n) => S.W (Q.e i) ω) (rst S (fun i : rsv F B β n => Q.e i) fun i : rsv F B β n => Q.g i)
        (bb n) (TT (cT A (B * d + 1 : ℕ)) n) (4 * Real.exp 2 * (2 : ℝ) ^ (-A * n)) := by
  obtain ⟨R, hR⟩ := hF.subset_closedBall 0
  have hF' : F ⊆ cbox 0 (max R 0) := hR.trans ((Metric.closedBall_subset_closedBall (le_max_left _ _)).trans (closedBall_subset_cbox _ _))
  obtain ⟨n₁, h1⟩ := card_rsv (le_max_right R 0) hF' B β
  obtain ⟨n₂, h2⟩ := resampling (ξ := ξ) (ρ := ρ) hd hD Q hA (Nat.cast_nonneg (B * d + 1)) B hβ
  exact ⟨max n₁ n₂, fun n hn Ω _ P S => h2 n ((le_max_right _ _).trans hn) _ (fun i hi => ((mem_rsv hF').1 hi).1) (fun i hi => ((mem_rsv hF').1 hi).2.1) (h1 n ((le_max_left _ _).trans hn)) S⟩

end StrongConfluence.Res
