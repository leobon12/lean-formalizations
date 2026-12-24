import ChargeContinuity.SkelRJoin2

/-!
# The derivation of `StR8`, probability of a large count, for one pair of end points and one bin

* `card_fam_le`, `card_output_le`: `|𝒵_m| ≤ (NJ)^m`; if the centres of a family of labelled `m`-sets are at most `U` points, the family has at most `(UJ)^m` members.
* `prob_cnt`: Markov.
* `sum_prob_le`: `StR5` (null-measurable), `StR6` (common output) and `StR7a`: `Σ_{Z ∈ 𝒵_m} P(A_Z) ≤ exp(ζ(kM)²/(2(1-ζ))) (NJ)^{m(1-ζ)} (UJ)^{mζ}`.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory TopologicalSpace Set Filter Topology
open PositiveQMetric StrongConfluence
open NonposCharge (Setup intDist intSetDist)
open HigherDimLQGMetric (IsCMBounded)
open scoped Distributions ENNReal NNReal

namespace ChargeContinuity.SkelR
open ChargeContinuity.Skel

variable {d : ℕ}

theorem mem_fam {cen : Finset (Space d)} {𝓛 : Finset C(Space d, ℝ)} {r : ℝ} {m : ℕ} {Z : Finset (Space d × C(Space d, ℝ))} : Z ∈ fam cen 𝓛 r m ↔ (Z ⊆ cen ×ˢ 𝓛 ∧ Z.card = m) ∧ IsLbl r Z := by
  classical
  rw [fam, Finset.mem_filter, Finset.mem_powersetCard]

theorem card_fam_le (cen : Finset (Space d)) (𝓛 : Finset C(Space d, ℝ)) (r : ℝ) (m : ℕ) : (fam cen 𝓛 r m).card ≤ (cen.card * 𝓛.card) ^ m := by
  classical
  refine (Finset.card_filter_le _ _).trans ?_
  rw [Finset.card_powersetCard, Finset.card_product]
  exact Nat.choose_le_pow _ _

open scoped Classical in
theorem card_output_le {𝒵 : Finset (Finset (Space d × C(Space d, ℝ)))} {cen : Finset (Space d)} {𝓛 : Finset C(Space d, ℝ)} {m : ℕ} (h : ∀ Z ∈ 𝒵, Z ⊆ cen ×ˢ 𝓛 ∧ Z.card = m) {U : ℝ} (hU : ((𝒵.biUnion fun Z => Z.image Prod.fst).card : ℝ) ≤ U) :
    (𝒵.card : ℝ) ≤ (U * 𝓛.card) ^ m := by
  set W := 𝒵.biUnion fun Z => Z.image Prod.fst with hW
  have h1 : 𝒵 ⊆ (W ×ˢ 𝓛).powersetCard m := fun Z hZ => Finset.mem_powersetCard.2 ⟨fun p hp => Finset.mem_product.2 ⟨Finset.mem_biUnion.2 ⟨Z, hZ, Finset.mem_image_of_mem _ hp⟩, (Finset.mem_product.1 ((h Z hZ).1 hp)).2⟩, (h Z hZ).2⟩
  have h2 : 𝒵.card ≤ (W.card * 𝓛.card) ^ m := by
    refine (Finset.card_le_card h1).trans ?_
    rw [Finset.card_powersetCard, Finset.card_product]
    exact Nat.choose_le_pow _ _
  calc (𝒵.card : ℝ) ≤ ((W.card : ℝ) * 𝓛.card) ^ m := by exact_mod_cast h2
    _ ≤ _ := by gcongr

section Prob
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

open scoped Classical in
/-- **Markov** for the weighted count -/
theorem prob_cnt {cen : Finset (Space d)} {𝓛 : Finset C(Space d, ℝ)} {r u T : ℝ} {m₀ k : ℕ} (𝒜 : Finset (Space d × C(Space d, ℝ)) → Ω → Prop) (hA : ∀ Z, NullMeasurableSet {ω | 𝒜 Z ω} μ) (hu : 0 ≤ u) (hT : 0 < T) :
    μ {ω | T ≤ cnt cen 𝓛 r u m₀ k fun Z => 𝒜 Z ω} ≤ ENNReal.ofReal (T⁻¹ * ∑ m ∈ Finset.Icc m₀ k, u ^ m * ∑ Z ∈ fam cen 𝓛 r m, μ.real {ω | 𝒜 Z ω}) := by
  have h1 : ∀ ω, cnt cen 𝓛 r u m₀ k (fun Z => 𝒜 Z ω) = ∑ m ∈ Finset.Icc m₀ k, u ^ m * ∑ Z ∈ fam cen 𝓛 r m, {ω | 𝒜 Z ω}.indicator (fun _ => (1 : ℝ)) ω := fun ω => by
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [Finset.card_filter]; push_cast
    exact congrArg _ (Finset.sum_congr rfl fun Z _ => by simp [indicator_apply])
  have hi : ∀ Z, Integrable ({ω | 𝒜 Z ω}.indicator fun _ => (1 : ℝ)) μ := fun Z => (integrable_const 1).indicator₀ (hA Z)
  have hI : Integrable (fun ω => cnt cen 𝓛 r u m₀ k fun Z => 𝒜 Z ω) μ := by
    simp only [h1]
    exact integrable_finsetSum _ fun m _ => (integrable_finsetSum _ fun Z _ => hi Z).const_mul _
  have hint : ∫ ω, cnt cen 𝓛 r u m₀ k (fun Z => 𝒜 Z ω) ∂μ = ∑ m ∈ Finset.Icc m₀ k, u ^ m * ∑ Z ∈ fam cen 𝓛 r m, μ.real {ω | 𝒜 Z ω} := by
    simp only [h1]
    rw [integral_finsetSum _ fun m _ => (integrable_finsetSum _ fun Z _ => hi Z).const_mul _]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [integral_const_mul, integral_finsetSum _ fun Z _ => hi Z]
    refine congrArg _ (Finset.sum_congr rfl fun Z _ => ?_)
    rw [integral_indicator₀ (hA Z), setIntegral_const, smul_eq_mul, mul_one]
  have h2 := mul_meas_ge_le_integral_of_nonneg (μ := μ) (f := fun ω => cnt cen 𝓛 r u m₀ k fun Z => 𝒜 Z ω) (ae_of_all _ fun ω => Finset.sum_nonneg fun m _ => mul_nonneg (pow_nonneg hu m) (Nat.cast_nonneg _)) hI T
  rw [hint] at h2
  rw [← ofReal_measureReal]
  refine ENNReal.ofReal_le_ofReal ?_
  rwa [inv_mul_eq_div, le_div_iff₀ hT, mul_comm]

end Prob

variable [NeZero d]

open scoped Classical in
/-- **`StR5`, `StR6`, `StR7a`**: the sum of the probabilities of `A_Z` over the labelled sets with `m` elements. `hout` is the conclusion of `StR6`. -/
theorem sum_prob_le (hd : 2 ≤ d) {K : NoiseKernel d} {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} (S : Setup K μ) {cen : Finset (Space d)} {𝓛 : Finset C(Space d, ℝ)} {r a b lam M U ζ : ℝ} {m k : ℕ} (hmk : m ≤ k)
    (hr : 0 < r) (hr' : r ≤ 1 / 240) (hL : IsList a b lam M 𝓛) (hM : 0 ≤ M) (hU : 0 ≤ U) (h0 : 0 < ζ) (h1 : ζ < 1) (𝒜 : Finset (Space d × C(Space d, ℝ)) → Distr d → Prop) (hA : ∀ Z, NullMeasurableSet {g | 𝒜 Z g} (μ.map S.h))
    (hout : ∀ᵐ ω ∂μ, ∀ 𝒵 : Finset (Finset (Space d × C(Space d, ℝ))), (∀ Z ∈ 𝒵, Z.card ≤ k ∧ (∀ p ∈ Z, p.1 ∈ cen ∧ ∀ x, p.2 x ≠ 0 → 1 / 20 < ‖x‖ ∧ ‖x‖ < 1) ∧ 𝒜 Z (addF (S.h ω) (-(fsum Z r)))) → ((𝒵.biUnion fun Z => Z.image Prod.fst).card : ℝ) ≤ U) :
    ∑ Z ∈ fam cen 𝓛 r m, μ.real {ω | 𝒜 Z (S.h ω)} ≤ Real.exp (ζ * (k * M) ^ 2 / (2 * (1 - ζ))) * (((cen.card * 𝓛.card : ℕ) : ℝ) ^ m) ^ (1 - ζ) * ((U * 𝓛.card) ^ m) ^ ζ := by
  have key := stR7a hd K S (fam cen 𝓛 r m) (fun Z => {g | 𝒜 Z g}) (fun Z => fsum Z r) (k * M) ((U * 𝓛.card) ^ m) ζ (fun Z _ => hA Z) (fun Z hZ x hx => (mem_fam.1 hZ).2.unit hr hr' x hx)
    (fun Z hZ => (isCM_fsum hr fun p hp => hL.cm _ (Finset.mem_product.1 ((mem_fam.1 hZ).1.1 hp)).2).mono (by rw [(mem_fam.1 hZ).1.2]; gcongr)) h0 h1 (by positivity) ?_
  · refine key.trans ?_
    gcongr
    exact_mod_cast card_fam_le cen 𝓛 r m
  · filter_upwards [hout] with ω hω
    refine card_output_le (cen := cen) (𝓛 := 𝓛) (fun Z hZ => (mem_fam.1 (Finset.mem_filter.1 hZ).1).1) (hω _ fun Z hZ => ?_)
    obtain ⟨h2, h3⟩ := Finset.mem_filter.1 hZ
    obtain ⟨⟨h4, h5⟩, h6⟩ := mem_fam.1 h2
    exact ⟨h5.trans_le hmk, fun p hp => ⟨(Finset.mem_product.1 (h4 hp)).1, h6.support p hp⟩, h3⟩

theorem pow_rpow {x : ℝ} (hx : 0 ≤ x) (m : ℕ) (s : ℝ) : (x ^ m) ^ s = (x ^ s) ^ m := by
  rw [← Real.rpow_natCast x m, ← Real.rpow_mul hx, mul_comm (m : ℝ) s, Real.rpow_mul hx, Real.rpow_natCast]

/-- the elementary estimate of one summand: `u (NJ)^{1-ζ} (UJ)^ζ ≤ G 2^{-θn/2}` and its `m`-th power -/
theorem term_le {u N J U ζ G Y C D₃ θ : ℝ} {m n : ℕ} (hu : 0 ≤ u) (hN : 0 ≤ N) (hJ : 0 ≤ J) (hU : 1 ≤ U) (h0 : 0 < ζ) (h1 : ζ < 1) (hY : 1 ≤ Y) (hC : 1 ≤ C) (hun : u ≤ (2 : ℝ) ^ (-(θ * n))) (hNn : N ≤ C * (2 : ℝ) ^ (D₃ * n))
    (hJY : J ≤ Y) (hζ : (1 - ζ) * D₃ ≤ θ / 2) (hG : G = C * Y * (U * Y)) : u ^ m * (((N * J) ^ m) ^ (1 - ζ) * ((U * J) ^ m) ^ ζ) ≤ (G * (2 : ℝ) ^ (-(θ / 2 * n))) ^ m := by
  have h2 : (0 : ℝ) < 2 := by norm_num
  rw [pow_rpow (by positivity), pow_rpow (by positivity), ← mul_pow, ← mul_pow]
  refine pow_le_pow_left₀ (by positivity) ?_ m
  have hCY : 1 ≤ C * Y := one_le_mul_of_one_le_of_one_le hC hY
  have hUY : 1 ≤ U * Y := one_le_mul_of_one_le_of_one_le hU hY
  have h3 : (N * J) ^ (1 - ζ) ≤ C * Y * (2 : ℝ) ^ (θ / 2 * n) := by
    calc (N * J) ^ (1 - ζ) ≤ (C * Y * (2 : ℝ) ^ (D₃ * n)) ^ (1 - ζ) := by
          refine Real.rpow_le_rpow (by positivity) ?_ (by linarith)
          calc N * J ≤ C * (2 : ℝ) ^ (D₃ * n) * Y := by gcongr
            _ = _ := by ring
      _ = (C * Y) ^ (1 - ζ) * (2 : ℝ) ^ ((1 - ζ) * D₃ * n) := by
          rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul h2.le]; congr 2; ring
      _ ≤ (C * Y) ^ (1 : ℝ) * (2 : ℝ) ^ (θ / 2 * n) := by
          gcongr <;> linarith
      _ = _ := by rw [Real.rpow_one]
  have h4 : (U * J) ^ ζ ≤ U * Y := by
    calc (U * J) ^ ζ ≤ (U * Y) ^ ζ := by gcongr
      _ ≤ (U * Y) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hUY h1.le
      _ = _ := Real.rpow_one _
  calc u * ((N * J) ^ (1 - ζ) * (U * J) ^ ζ) ≤ (2 : ℝ) ^ (-(θ * n)) * (C * Y * (2 : ℝ) ^ (θ / 2 * n) * (U * Y)) := by gcongr
    _ = G * ((2 : ℝ) ^ (-(θ * n)) * (2 : ℝ) ^ (θ / 2 * n)) := by rw [hG]; ring
    _ = _ := by rw [← Real.rpow_add h2]; congr 2; ring

end ChargeContinuity.SkelR
