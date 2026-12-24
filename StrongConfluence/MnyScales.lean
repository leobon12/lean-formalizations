import StrongConfluence.MnyGrid

/-!
# Small scales `2^{-j}` and large scales `2^j`, `j ∈ [m, 2m]`

For events `E z j` which are almost surely equal to events of the field on the shell `z + 2^{∓j}·A(a,b)` modulo constants and have probability at least `p₀`:

* `small_scales`, `large_scales`: with probability `≥ 1 - C 2^{-Am}`, for every `x` of the box at least `(1-δ)(m+1)` of the events `E (z_j(x)) j`, `j ∈ [m,2m]`, hold (`δ = 1/2` gives "at least `m/2`");
* `small_scales_ae`, `large_scales_ae`: almost surely this holds for every box and all large `m`;
* `z_j(x) = siteS c₀ m j x`, resp. `siteL c₀ m j x`, is a deterministic point of `c₀2^{∓j}ℤ^d` within `c₀2^{∓j}` of `x`;
* `nullMeasurableSet_many`: the event is null-measurable.
The order of the constants: `p₀` from `d, a, b, c₀, δ, A`; then `C` from the box; then the field, the events and `m`.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter
open PositiveQMetric NonposCharge.Proofs
open HigherDimLQGMetric (IsWholeSpaceLGF DistRd)
open HigherDimLFPP.DGZ (cbox)
open scoped ENNReal

namespace StrongConfluence.Mny

open Nrm

variable {d : ℕ}

theorem rad_nat (j : ℕ) : rad (j : ℤ) = (2⁻¹ : ℝ) ^ j := by rw [rad, zpow_neg, zpow_natCast, inv_pow]
theorem rad_neg_nat (j : ℕ) : rad (-(j : ℤ)) = (2 : ℝ) ^ j := by rw [rad, neg_neg, zpow_natCast]

/-- the site of scale `2^{-j}` for `x`, `m ≤ j ≤ 2m` -/
def siteS (c₀ : ℝ) (m j : ℕ) (x : Space d) : Space d := site c₀ (2 * m : ℕ) j x
/-- the site of scale `2^j` for `x`, `m ≤ j ≤ 2m` -/
def siteL (c₀ : ℝ) (m j : ℕ) (x : Space d) : Space d := site c₀ (-(m : ℤ)) (-(j : ℤ)) x

theorem supD_siteS {c₀ : ℝ} (hc₀ : 0 < c₀) {m j : ℕ} (hj : j ≤ 2 * m) (x : Space d) : supD (siteS c₀ m j x) x ≤ c₀ * (2⁻¹ : ℝ) ^ j := by
  rw [← rad_nat]; exact supD_site hc₀ (by exact_mod_cast hj) x
theorem supD_siteL {c₀ : ℝ} (hc₀ : 0 < c₀) {m j : ℕ} (hj : m ≤ j) (x : Space d) : supD (siteL c₀ m j x) x ≤ c₀ * (2 : ℝ) ^ j := by
  rw [← rad_neg_nat]; exact supD_site hc₀ (by omega) x
theorem siteS_grid (c₀ : ℝ) (m j : ℕ) (x : Space d) : ∃ k : Fin d → ℤ, ∀ i, siteS c₀ m j x i = c₀ * (2⁻¹ : ℝ) ^ j * k i := by
  rw [← rad_nat]; exact site_grid _ _ _ _
theorem siteL_grid (c₀ : ℝ) (m j : ℕ) (x : Space d) : ∃ k : Fin d → ℤ, ∀ i, siteL c₀ m j x i = c₀ * (2 : ℝ) ^ j * k i := by
  rw [← rad_neg_nat]; exact site_grid _ _ _ _

open Classical in
/-- **Small scales.** -/
theorem small_scales (hd : 1 ≤ d) {a b c₀ δ : ℝ} (hab : a < b) (hc₀ : 0 < c₀) (hc : c₀ < a) (hδ : 0 < δ) (A : ℝ) :
    ∃ p₀ : ℝ, 0 ≤ p₀ ∧ p₀ < 1 ∧ ∀ R : ℝ, 0 ≤ R → ∃ C : ℝ, 0 ≤ C ∧
      ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (h : Ω → DistRd d), IsWholeSpaceLGF h P → ∀ (E : Space d → ℕ → Set Ω) (m : ℕ),
      (∀ j ∈ Finset.Icc m (2 * m), ∀ z, (∃ x ∈ cbox (0 : Space d) R, supD z x ≤ c₀ * (2⁻¹ : ℝ) ^ j) → IsLocal P h (shl z ((2⁻¹ : ℝ) ^ j) a b) (E z j) ∧ ENNReal.ofReal p₀ ≤ P (E z j)) →
      P {ω | ¬ ∀ x ∈ cbox (0 : Space d) R, (1 - δ) * (m + 1) ≤ (((Finset.Icc m (2 * m)).filter fun j => ω ∈ E (siteS c₀ m j x) j).card : ℝ)} ≤ ENNReal.ofReal (C * (2 : ℝ) ^ (-(A * m))) := by
  obtain ⟨p₀, h0, h1, H⟩ := many_scales hd hab hc₀ hc hδ (max A 0 + 2 * d)
  refine ⟨p₀, h0, h1, fun R hR => ?_⟩
  obtain ⟨C, hC, H⟩ := H R hR
  refine ⟨C * 2 ^ d, by positivity, ?_⟩
  intro Ω _ P _ h hh E m hE
  have h2 := H P h hh (fun z j => E z j.toNat) (m : ℤ) ((2 * m : ℕ) : ℤ) (by omega) fun j hj z hz => by
    lift j to ℕ using (by have := (Finset.mem_Icc.1 hj).1; omega)
    rw [rad_nat] at hz ⊢
    exact hE j (by rw [Finset.mem_Icc] at hj ⊢; omega) z hz
  have hN : (((2 * m : ℕ) : ℤ) - (m : ℤ) + 1 : ℤ) = ((m + 1 : ℕ) : ℤ) := by omega
  rw [hN, Int.cast_natCast] at h2
  have himg : Finset.Icc (m : ℤ) ((2 * m : ℕ) : ℤ) = (Finset.Icc m (2 * m)).image fun k : ℕ => (k : ℤ) := by
    ext j
    simp only [Finset.mem_Icc, Finset.mem_image]
    constructor
    · intro hj; exact ⟨j.toNat, by omega, by omega⟩
    · rintro ⟨k, hk, rfl⟩; omega
  have hset : ∀ (ω : Ω) (x : Space d), ((Finset.Icc (m : ℤ) ((2 * m : ℕ) : ℤ)).filter fun j => ω ∈ E (site c₀ ((2 * m : ℕ) : ℤ) j x) j.toNat).card = ((Finset.Icc m (2 * m)).filter fun j => ω ∈ E (siteS c₀ m j x) j).card := fun ω x => by
    rw [himg, Finset.filter_image, Finset.card_image_of_injective _ Nat.cast_injective]
    simp only [Int.toNat_natCast]; rfl
  simp only [hset, Nat.cast_add, Nat.cast_one] at h2
  refine h2.trans (ENNReal.ofReal_le_ofReal ?_)
  have hA := le_max_left A 0
  have hA0 := le_max_right A 0
  have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have e1 : (1 + (2 : ℝ) ^ ((2 * m : ℕ) : ℤ)) ^ d ≤ 2 ^ d * (2 : ℝ) ^ (2 * (d : ℝ) * m) := by
    have e2 : (2 : ℝ) ^ (2 * (d : ℝ) * m) = ((2 : ℝ) ^ (2 * m)) ^ d := by rw [← pow_mul, ← Real.rpow_natCast]; congr 1; push_cast; ring
    rw [zpow_natCast, e2, ← mul_pow]
    refine pow_le_pow_left₀ (by positivity) ?_ _
    linarith [one_le_pow₀ (M₀ := ℝ) one_le_two (n := 2 * m)]
  calc C * (1 + (2 : ℝ) ^ ((2 * m : ℕ) : ℤ)) ^ d * (2 : ℝ) ^ (-((max A 0 + 2 * d) * ((m : ℝ) + 1)))
      ≤ C * (2 ^ d * (2 : ℝ) ^ (2 * (d : ℝ) * m)) * (2 : ℝ) ^ (-((A + 2 * d) * m)) := by
        gcongr
        · exact one_le_two
        · nlinarith
    _ = C * 2 ^ d * (2 : ℝ) ^ (-(A * m)) := by
        rw [mul_assoc, mul_assoc, ← Real.rpow_add two_pos, ← mul_assoc]; congr 2; ring

open Classical in
/-- **Large scales.** -/
theorem large_scales (hd : 1 ≤ d) {a b c₀ δ : ℝ} (hab : a < b) (hc₀ : 0 < c₀) (hc : c₀ < a) (hδ : 0 < δ) (A : ℝ) :
    ∃ p₀ : ℝ, 0 ≤ p₀ ∧ p₀ < 1 ∧ ∀ R : ℝ, 0 ≤ R → ∃ C : ℝ, 0 ≤ C ∧
      ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (h : Ω → DistRd d), IsWholeSpaceLGF h P → ∀ (E : Space d → ℕ → Set Ω) (m : ℕ),
      (∀ j ∈ Finset.Icc m (2 * m), ∀ z, (∃ x ∈ cbox (0 : Space d) R, supD z x ≤ c₀ * (2 : ℝ) ^ j) → IsLocal P h (shl z ((2 : ℝ) ^ j) a b) (E z j) ∧ ENNReal.ofReal p₀ ≤ P (E z j)) →
      P {ω | ¬ ∀ x ∈ cbox (0 : Space d) R, (1 - δ) * (m + 1) ≤ (((Finset.Icc m (2 * m)).filter fun j => ω ∈ E (siteL c₀ m j x) j).card : ℝ)} ≤ ENNReal.ofReal (C * (2 : ℝ) ^ (-(A * m))) := by
  obtain ⟨p₀, h0, h1, H⟩ := many_scales hd hab hc₀ hc hδ (max A 0)
  refine ⟨p₀, h0, h1, fun R hR => ?_⟩
  obtain ⟨C, hC, H⟩ := H R hR
  refine ⟨C * 2 ^ d, by positivity, ?_⟩
  intro Ω _ P _ h hh E m hE
  have h2 := H P h hh (fun z j => E z (-j).toNat) (-((2 * m : ℕ) : ℤ)) (-(m : ℤ)) (by omega) fun j hj z hz => by
    obtain ⟨k, rfl⟩ : ∃ k : ℕ, j = -(k : ℤ) := ⟨(-j).toNat, by have := (Finset.mem_Icc.1 hj).2; omega⟩
    rw [rad_neg_nat] at hz ⊢
    rw [neg_neg]
    exact hE k (by rw [Finset.mem_Icc] at hj ⊢; omega) z hz
  have hN : (-(m : ℤ) - -((2 * m : ℕ) : ℤ) + 1 : ℤ) = ((m + 1 : ℕ) : ℤ) := by omega
  rw [hN, Int.cast_natCast] at h2
  have himg : Finset.Icc (-((2 * m : ℕ) : ℤ)) (-(m : ℤ)) = (Finset.Icc m (2 * m)).image fun k : ℕ => -(k : ℤ) := by
    ext j
    simp only [Finset.mem_Icc, Finset.mem_image]
    constructor
    · intro hj; exact ⟨(-j).toNat, by omega, by omega⟩
    · rintro ⟨k, hk, rfl⟩; omega
  have hset : ∀ (ω : Ω) (x : Space d), ((Finset.Icc (-((2 * m : ℕ) : ℤ)) (-(m : ℤ))).filter fun j => ω ∈ E (site c₀ (-(m : ℤ)) j x) (-j).toNat).card = ((Finset.Icc m (2 * m)).filter fun j => ω ∈ E (siteL c₀ m j x) j).card := fun ω x => by
    rw [himg, Finset.filter_image, Finset.card_image_of_injective _ fun _ _ h => Nat.cast_injective (neg_injective h)]
    simp only [neg_neg, Int.toNat_natCast]; rfl
  simp only [hset, Nat.cast_add, Nat.cast_one] at h2
  refine h2.trans (ENNReal.ofReal_le_ofReal ?_)
  have hA := le_max_left A 0
  have hA0 := le_max_right A 0
  have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have e1 : (1 + (2 : ℝ) ^ (-(m : ℤ))) ^ d ≤ 2 ^ d := by
    refine pow_le_pow_left₀ (by positivity) ?_ _
    linarith [zpow_le_one_of_nonpos₀ (one_le_two (α := ℝ)) (show -(m : ℤ) ≤ 0 by omega)]
  gcongr
  · exact one_le_two
  · nlinarith

/-! ## Almost surely for all large `m` -/

theorem ae_eventually_of_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {p : ℕ → Ω → Prop} {C : ℝ} (hC : 0 ≤ C) (h : ∀ m, P {ω | ¬ p m ω} ≤ ENNReal.ofReal (C * (2 : ℝ) ^ (-(1 * (m : ℝ))))) :
    ∀ᵐ ω ∂P, ∀ᶠ m in atTop, p m ω := by
  have hs : Summable fun m : ℕ => C * (2 : ℝ) ^ (-(1 * (m : ℝ))) := by
    refine ((summable_geometric_of_lt_one (r := (2⁻¹ : ℝ)) (by norm_num) (by norm_num)).mul_left C).congr fun m => ?_
    rw [one_mul, Real.rpow_neg zero_le_two, Real.rpow_natCast, inv_pow]
  have h1 : ∑' m, P {ω | ¬ p m ω} ≠ ⊤ :=
    ((ENNReal.tsum_le_tsum h).trans_lt (by rw [← ENNReal.ofReal_tsum_of_nonneg (fun m => by positivity) hs]; exact ENNReal.ofReal_lt_top)).ne
  filter_upwards [ae_eventually_notMem h1] with ω hω
  exact hω.mono fun m hm => not_not.1 hm

open Classical in
/-- **Small scales, almost surely**: in every box, for all large `m`, around every point. -/
theorem small_scales_ae (hd : 1 ≤ d) {a b c₀ δ : ℝ} (hab : a < b) (hc₀ : 0 < c₀) (hc : c₀ < a) (hδ : 0 < δ) :
    ∃ p₀ : ℝ, 0 ≤ p₀ ∧ p₀ < 1 ∧ ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (h : Ω → DistRd d), IsWholeSpaceLGF h P → ∀ E : Space d → ℕ → Set Ω,
      (∀ z j, IsLocal P h (shl z ((2⁻¹ : ℝ) ^ j) a b) (E z j)) → (∀ z j, ENNReal.ofReal p₀ ≤ P (E z j)) →
      ∀ᵐ ω ∂P, ∀ R : ℕ, ∀ᶠ m : ℕ in atTop, ∀ x ∈ cbox (0 : Space d) R, (1 - δ) * (m + 1) ≤ (((Finset.Icc m (2 * m)).filter fun j => ω ∈ E (siteS c₀ m j x) j).card : ℝ) := by
  obtain ⟨p₀, h0, h1, H⟩ := small_scales hd hab hc₀ hc hδ 1
  refine ⟨p₀, h0, h1, fun P _ h hh E hE hp => ae_all_iff.2 fun R => ?_⟩
  obtain ⟨C, hC, H⟩ := H R (Nat.cast_nonneg R)
  exact ae_eventually_of_le hC fun m => H P h hh E m fun j _ z _ => ⟨hE z j, hp z j⟩

open Classical in
/-- **Large scales, almost surely.** -/
theorem large_scales_ae (hd : 1 ≤ d) {a b c₀ δ : ℝ} (hab : a < b) (hc₀ : 0 < c₀) (hc : c₀ < a) (hδ : 0 < δ) :
    ∃ p₀ : ℝ, 0 ≤ p₀ ∧ p₀ < 1 ∧ ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (h : Ω → DistRd d), IsWholeSpaceLGF h P → ∀ E : Space d → ℕ → Set Ω,
      (∀ z j, IsLocal P h (shl z ((2 : ℝ) ^ j) a b) (E z j)) → (∀ z j, ENNReal.ofReal p₀ ≤ P (E z j)) →
      ∀ᵐ ω ∂P, ∀ R : ℕ, ∀ᶠ m : ℕ in atTop, ∀ x ∈ cbox (0 : Space d) R, (1 - δ) * (m + 1) ≤ (((Finset.Icc m (2 * m)).filter fun j => ω ∈ E (siteL c₀ m j x) j).card : ℝ) := by
  obtain ⟨p₀, h0, h1, H⟩ := large_scales hd hab hc₀ hc hδ 1
  refine ⟨p₀, h0, h1, fun P _ h hh E hE hp => ae_all_iff.2 fun R => ?_⟩
  obtain ⟨C, hC, H⟩ := H R (Nat.cast_nonneg R)
  exact ae_eventually_of_le hC fun m => H P h hh E m fun j _ z _ => ⟨hE z j, hp z j⟩

/-! ## Measurability -/

open Classical in
theorem nullMeasurableSet_count {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω} (J : Finset ι) {F : ι → Set Ω} (hF : ∀ j ∈ J, NullMeasurableSet (F j) P) (t : ℝ) :
    NullMeasurableSet {ω | t ≤ ((J.filter fun j => ω ∈ F j).card : ℝ)} P := by
  have h1 : AEMeasurable (fun ω => ∑ j ∈ J, (F j).indicator (fun _ => (1 : ℝ)) ω) P := Finset.aemeasurable_fun_sum _ fun j hj => aemeasurable_const.indicator₀ (hF j hj)
  have h2 := h1.nullMeasurableSet_preimage (measurableSet_Ici (a := t))
  convert h2 using 1
  ext ω
  simp only [mem_ofPred_eq, mem_preimage, mem_Ici, Finset.card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero, indicator_apply]

open Classical in
/-- The event of `many_scales` (hence of `small_scales`, `large_scales`) is null-measurable. -/
theorem nullMeasurableSet_many {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {c₀ R : ℝ} (hc₀ : 0 < c₀) (hR : 0 ≤ R) {E : Space d → ℤ → Set Ω} (n₂ : ℤ) (J : Finset ℤ) (hE : ∀ z, ∀ j ∈ J, NullMeasurableSet (E z j) P) (t : ℝ) :
    NullMeasurableSet {ω | ∀ x ∈ cbox (0 : Space d) R, t ≤ ((J.filter fun j => ω ∈ E (site c₀ n₂ j x) j).card : ℝ)} P := by
  obtain ⟨G, -, hG⟩ := exists_grid (d := d) (mul_pos hc₀ (rad_pos n₂)) hR
  have hc : (rnd (c₀ * rad n₂) '' cbox (0 : Space d) R).Countable := (G.countable_toSet).mono (by rintro _ ⟨x, hx, rfl⟩; exact hG x hx)
  have h1 := NullMeasurableSet.biInter hc fun g _ => nullMeasurableSet_count J (fun j hj => hE (rnd (c₀ * rad j) g) j hj) t
  convert h1 using 1
  ext ω
  simp only [mem_iInter, forall_mem_image]; rfl

end StrongConfluence.Mny
