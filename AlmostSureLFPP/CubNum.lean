import AlmostSureLFPP.CubTree

/-!
# Step CUb, part 2: the windows and the numbers

`bt i₀ 0 = i₀`, `tp i₀ q = 2·4^q i₀`, `bt i₀ (q+1) = tp i₀ q + 10`, `wn i₀ q` = the multiples of `7` in `[bt, tp]`; so all radii `2^s e` have ratios `≥ 128`. `win_wn`: they satisfy `Win` with `A₀ = 16(d+1)` as soon as `i₀ ≥ c₀(d,p₀,C)`.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter

namespace AlmostSureLFPP.Cub

def tp (i₀ q : ℕ) : ℕ := 2 * 4 ^ q * i₀

def bt (i₀ : ℕ) : ℕ → ℕ
  | 0 => i₀
  | q + 1 => tp i₀ q + 10

def wn (i₀ q : ℕ) : Finset ℕ := (Finset.Icc (bt i₀ q) (tp i₀ q)).filter fun s => 7 ∣ s

theorem tp_succ (i₀ q : ℕ) : tp i₀ (q + 1) = 4 * tp i₀ q := by unfold tp; rw [pow_succ]; ring

theorem tp_ge {i₀ : ℕ} (q : ℕ) : 2 * i₀ ≤ tp i₀ q := by
  unfold tp; have := Nat.one_le_pow q 4 (by norm_num); nlinarith

theorem four_pow_le {i₀ : ℕ} (h : 50 ≤ i₀) (q : ℕ) : (42 ≤ tp i₀ q - bt i₀ q ∧ 4 ^ q ≤ tp i₀ q - bt i₀ q) ∧ i₀ ≤ tp i₀ q - bt i₀ q ∧ tp i₀ (q + 1) ≤ 8 * (tp i₀ q - bt i₀ q) ∧ tp i₀ q ≤ 2 * (tp i₀ q - bt i₀ q) := by
  cases q with
  | zero => simp only [tp, bt]; omega
  | succ q =>
    have h1 := tp_ge (i₀ := i₀) q
    have h2 : 100 * 4 ^ q ≤ tp i₀ q := by unfold tp; nlinarith [Nat.one_le_pow q 4 (by norm_num)]
    rw [tp_succ i₀ (q + 1), tp_succ, bt, pow_succ]; omega

theorem card_mult (a w : ℕ) (hw : 42 ≤ w) : w ≤ 8 * ((Finset.Icc a (a + w)).filter fun s => 7 ∣ s).card := by
  have h1 : (Finset.range (w / 7)).image (fun i => 7 * (a / 7 + 1 + i)) ⊆ (Finset.Icc a (a + w)).filter fun s => 7 ∣ s := by
    intro s hs
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hs
    have := Finset.mem_range.1 hi
    exact Finset.mem_filter.2 ⟨Finset.mem_Icc.2 ⟨by omega, by omega⟩, Dvd.intro _ rfl⟩
  have h2 := Finset.card_le_card h1
  rw [Finset.card_image_of_injective _ fun i j h => by simpa using h, Finset.card_range] at h2
  omega

theorem win_wn (d : ℕ) {p₀ C : ℝ} (hp : 0 < p₀) (hC : 0 ≤ C) : ∃ c₀ : ℕ, 50 ≤ c₀ ∧ ∀ i₀ : ℕ, c₀ ≤ i₀ → ∀ π₀ : ℝ, 0 ≤ π₀ → (20 * 2 ^ (2 * i₀)) ^ d * π₀ ≤ p₀ / 2 → Win d i₀ (wn i₀) (bt i₀) (tp i₀) p₀ (16 * (d + 1)) C π₀ := by
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (20 ^ d * C / (p₀ / 2)) (one_lt_two (α := ℝ))
  refine ⟨max 50 n, le_max_left _ _, fun i₀ hi π₀ hπ hnum => ?_⟩
  have h50 : 50 ≤ i₀ := (le_max_left _ _).trans hi
  refine ⟨fun q s hs => Finset.mem_Icc.1 (Finset.mem_filter.1 hs).1, le_rfl, fun q => ?_, fun q => le_rfl, fun q => ?_, ⟨hC, hπ⟩, by simpa [tp] using hnum, fun q => ?_⟩
  · have := (four_pow_le h50 q).1.1; omega
  · have h1 := (four_pow_le h50 q).1.1
    have h2 := card_mult (bt i₀ q) (tp i₀ q - bt i₀ q) (by omega)
    rwa [show bt i₀ q + (tp i₀ q - bt i₀ q) = tp i₀ q by omega] at h2
  · obtain ⟨-, h2, h3, -⟩ := four_pow_le h50 q
    set w := tp i₀ q - bt i₀ q
    have h4 : (20 : ℝ) ^ d * C ≤ p₀ / 2 * 2 ^ w := by
      rw [div_lt_iff₀ (by positivity)] at hn
      refine hn.le.trans ?_
      rw [mul_comm]
      have : (2 : ℝ) ^ n ≤ 2 ^ w := pow_le_pow_right₀ one_le_two (((le_max_right _ _).trans hi).trans h2)
      gcongr
    have h5 : ((2 : ℝ) ^ tp i₀ (q + 1)) ^ d ≤ 2 ^ (8 * w * d) := by rw [← pow_mul]; exact pow_le_pow_right₀ one_le_two (Nat.mul_le_mul_right d h3)
    have h6 : (2 : ℝ) ^ (-(16 * ((d : ℝ) + 1) * (w : ℝ))) = ((2 : ℝ) ^ (16 * (d + 1) * w))⁻¹ := by
      rw [Real.rpow_neg two_pos.le, ← Real.rpow_natCast]; push_cast; rfl
    rw [h6, mul_pow, ← div_eq_mul_inv, ← mul_div_assoc, div_le_iff₀ (by positivity)]
    calc (20 : ℝ) ^ d * (2 ^ tp i₀ (q + 1)) ^ d * C = 20 ^ d * C * (2 ^ tp i₀ (q + 1)) ^ d := by ring
      _ ≤ p₀ / 2 * 2 ^ w * 2 ^ (8 * w * d) := mul_le_mul h4 h5 (by positivity) (by positivity)
      _ = p₀ / 2 * 2 ^ (w + 8 * w * d) := by rw [pow_add]; ring
      _ ≤ _ := by gcongr; · exact one_le_two
                  · nlinarith

/-- the number of good levels which is guaranteed in the window `q` -/
def nq (i₀ q : ℕ) : ℕ := ((wn i₀ q).card + 1) / 2

theorem nq_ge {i₀ : ℕ} (h : 50 ≤ i₀) (q : ℕ) : 4 ^ q ≤ 16 * nq i₀ q := by
  obtain ⟨h0, h1⟩ := (four_pow_le h q).1
  have h2 := card_mult (bt i₀ q) (tp i₀ q - bt i₀ q) (by omega)
  rw [show bt i₀ q + (tp i₀ q - bt i₀ q) = tp i₀ q by omega] at h2
  change _ ≤ 8 * (wn i₀ q).card at h2
  unfold nq; omega

theorem nq_pos {i₀ : ℕ} (h : 50 ≤ i₀) (q : ℕ) : 0 < nq i₀ q := by have := nq_ge h q; have := Nat.one_le_pow q 4 (by norm_num); omega

/-- the factor of all windows is bounded, uniformly in `i₀` -/
theorem prod_le {i₀ : ℕ} (h : 50 ≤ i₀) {L : ℝ} (hL : 0 ≤ L) (Q : ℕ) (N : ℕ → ℕ) (hN : ∀ q ∈ Finset.Icc 1 Q, N q = nq i₀ (q - 1)) :
    ∏ q ∈ Finset.Icc 1 Q, (1 + 2 * (L + 1) / N q) ≤ Real.exp (64 * (L + 1)) := by
  have h1 : ∀ q ∈ Finset.Icc 1 Q, 1 + 2 * (L + 1) / N q ≤ Real.exp (32 * (L + 1) * (1 / 4) ^ (q - 1)) := fun q hq => by
    rw [hN q hq]
    have h2 : (4 : ℝ) ^ (q - 1) ≤ 16 * nq i₀ (q - 1) := by exact_mod_cast nq_ge h (q - 1)
    have h3 : (0 : ℝ) < nq i₀ (q - 1) := by exact_mod_cast nq_pos h (q - 1)
    refine le_trans ?_ (Real.add_one_le_exp _)
    rw [add_comm]
    gcongr
    rw [one_div_pow, mul_one_div, div_le_div_iff₀ h3 (by positivity)]
    nlinarith
  refine (Finset.prod_le_prod₀ (fun q hq => by rw [hN q hq]; positivity) h1).trans ?_
  rw [← Real.exp_sum]
  refine Real.exp_le_exp.2 ?_
  rw [← Finset.mul_sum]
  have h2 : ∑ q ∈ Finset.Icc 1 Q, ((1 : ℝ) / 4) ^ (q - 1) = ∑ i ∈ Finset.range Q, (1 / 4 : ℝ) ^ i := by
    rw [← Finset.sum_image (f := fun i => (1 / 4 : ℝ) ^ i) (g := fun q => q - 1) (s := Finset.Icc 1 Q) (fun a ha b hb hab => by
      simp only [Finset.coe_Icc, Set.mem_Icc] at ha hb; simp only at hab; omega)]
    congr 1
    ext i; simp only [Finset.mem_image, Finset.mem_Icc, Finset.mem_range]
    exact ⟨fun ⟨a, ha, hi⟩ => by omega, fun hi => ⟨i + 1, by omega, by omega⟩⟩
  have h3 : ∑ i ∈ Finset.range Q, (1 / 4 : ℝ) ^ i ≤ 2 := by
    have := Summable.sum_le_tsum (Finset.range Q) (fun i _ => by positivity) (summable_geometric_of_lt_one (r := (1 / 4 : ℝ)) (by norm_num) (by norm_num))
    rw [tsum_geometric_of_lt_one (by norm_num) (by norm_num)] at this
    linarith
  rw [h2]
  nlinarith

end AlmostSureLFPP.Cub
