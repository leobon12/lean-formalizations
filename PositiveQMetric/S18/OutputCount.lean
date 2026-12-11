import HigherDimLQGMetric.Count.ImageOut
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Tactic

/-!
# Finite fibre counting for SV-18.19

Proposition 13.31, display (13.30), paper text lines 4454–4461. The input
family may be any allowed subfamily of the `k`-subsets. Output sizes stay
separate, so the weighted count does not require all `k`-subsets to be allowed.
This is the metric-free adapter to `HigherDimLQGMetric.card_image_out_ge`.
-/

set_option autoImplicit false
noncomputable section
namespace PositiveQMetric

/-- Each output has at most the number of `k`-subsets containing it as input
preimages; this remains valid for an arbitrary allowed input subfamily. -/
theorem output_fiber_card_le {α : Type*} [DecidableEq α]
    (s : Finset α) (I : Finset (Finset α)) (k : ℕ)
    (hI : I ⊆ s.powersetCard k) (out : Finset α → Finset α)
    (hout : ∀ t ∈ I, out t ⊆ t) {o : Finset α} (ho : o ∈ I.image out) :
    (I.filter (fun t => out t = o)).card ≤
      (s.card - o.card).choose (k - o.card) := by
  obtain ⟨t, ht, hto⟩ := Finset.mem_image.mp ho
  have hos : o ⊆ s := hto ▸ (hout t ht).trans (Finset.mem_powersetCard.mp (hI ht)).1
  have hok : o.card ≤ k := hto ▸
    (Finset.card_le_card (hout t ht)).trans_eq (Finset.mem_powersetCard.mp (hI ht)).2
  rw [← Finset.card_filter_powersetCard_subset o s k hos hok]
  apply Finset.card_le_card
  intro t ht
  obtain ⟨htI, htout⟩ := Finset.mem_filter.mp ht
  exact Finset.mem_filter.mpr ⟨hI htI, htout ▸ hout t htI⟩

/-- The exact unweighted fibre sum before normalizing (13.30). -/
theorem input_card_le_sum_output_fibers {α : Type*} [DecidableEq α]
    (s : Finset α) (I : Finset (Finset α)) (k : ℕ)
    (hI : I ⊆ s.powersetCard k) (out : Finset α → Finset α)
    (hout : ∀ t ∈ I, out t ⊆ t) :
    I.card ≤ ∑ o ∈ I.image out, (s.card - o.card).choose (k - o.card) := by
  rw [Finset.card_eq_sum_card_image out I]
  exact Finset.sum_le_sum fun o ho => output_fiber_card_le s I k hI out hout ho

/-- The weighted pointwise count of SV-18.19. The quantitative lower bound on
the allowed input family is explicit; geometric construction of that family
and measurability of the output events are separate obligations. -/
theorem weighted_output_count_of_large_input_family {α : Type*} [DecidableEq α]
    (s : Finset α) (I : Finset (Finset α)) (k : ℕ)
    (hI : I ⊆ s.powersetCard k) (out : Finset α → Finset α)
    (hout : ∀ t ∈ I, out t ⊆ t)
    {q v c : ℝ} (_hq : 0 ≤ q) (hv : 0 < v) (hv1 : v ≤ 1)
    (hunit : v ≤ (s.card : ℝ) * q) (hN : 0 < s.card)
    (hlarge : c * (s.card : ℝ) ^ k ≤ I.card) :
    c * v ^ k ≤ ∑ o ∈ I.image out, q ^ o.card := by
  let O := I.image out
  have hok (o : Finset α) (ho : o ∈ O) : o.card ≤ k := by
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp ho
    exact (Finset.card_le_card (hout t ht)).trans_eq (Finset.mem_powersetCard.mp (hI ht)).2
  have hpre (o : Finset α) (ho : o ∈ O) :
      ((I.filter (fun t => out t = o)).card : ℝ) ≤ (s.card : ℝ) ^ (k - o.card) := by
    have hf := output_fiber_card_le s I k hI out hout ho
    have hb := (Nat.choose_le_pow (s.card - o.card) (k - o.card)).trans
      (Nat.pow_le_pow_left (Nat.sub_le s.card o.card) _)
    exact_mod_cast hf.trans hb
  have hterm (o : Finset α) (ho : o ∈ O) :
      ((I.filter (fun t => out t = o)).card : ℝ) * v ^ k ≤
        (s.card : ℝ) ^ k * q ^ o.card := by
    have hmk := hok o ho
    have hvpow : v ^ k ≤ ((s.card : ℝ) * q) ^ o.card :=
      (pow_le_pow_of_le_one hv.le hv1 hmk).trans (pow_le_pow_left₀ hv.le hunit _)
    calc
      _ ≤ (s.card : ℝ) ^ (k - o.card) * v ^ k :=
        mul_le_mul_of_nonneg_right (hpre o ho) (pow_nonneg hv.le _)
      _ ≤ (s.card : ℝ) ^ (k - o.card) * (((s.card : ℝ) * q) ^ o.card) :=
        mul_le_mul_of_nonneg_left hvpow (by positivity)
      _ = (s.card : ℝ) ^ k * q ^ o.card := by
        rw [mul_pow, ← mul_assoc, ← pow_add, Nat.sub_add_cancel hmk]
  have hsum : (I.card : ℝ) * v ^ k ≤
      (s.card : ℝ) ^ k * ∑ o ∈ O, q ^ o.card := by
    calc
      _ = ∑ o ∈ O, ((I.filter (fun t => out t = o)).card : ℝ) * v ^ k := by
        rw [← Finset.sum_mul]
        congr 1
        exact_mod_cast Finset.card_eq_sum_card_image out I
      _ ≤ ∑ o ∈ O, (s.card : ℝ) ^ k * q ^ o.card :=
        Finset.sum_le_sum hterm
      _ = _ := (Finset.mul_sum _ _ _).symm
  have hscale := (mul_le_mul_of_nonneg_right hlarge (pow_nonneg hv.le k)).trans hsum
  have hNpow : 0 < (s.card : ℝ) ^ k := pow_pos (by exact_mod_cast hN) _
  apply le_of_mul_le_mul_left (a := (s.card : ℝ) ^ k) _ hNpow
  nlinarith [hscale]

/-- The weighted count with output sizes kept separate, as in (13.30). -/
theorem weighted_output_count_by_size {α : Type*} [DecidableEq α]
    (s : Finset α) (I : Finset (Finset α)) (k m₀ : ℕ)
    (hI : I ⊆ s.powersetCard k) (out : Finset α → Finset α)
    (hout : ∀ t ∈ I, out t ⊆ t) (hmin : ∀ t ∈ I, m₀ ≤ (out t).card)
    {q v c : ℝ} (hq : 0 ≤ q) (hv : 0 < v) (hv1 : v ≤ 1)
    (hunit : v ≤ (s.card : ℝ) * q) (hN : 0 < s.card)
    (hlarge : c * (s.card : ℝ) ^ k ≤ I.card) :
    c * v ^ k ≤ ∑ m ∈ Finset.Icc m₀ k,
      q ^ m * (((I.image out).filter (fun o => o.card = m)).card : ℝ) := by
  classical
  have hmap : ∀ o ∈ I.image out, o.card ∈ Finset.Icc m₀ k := by
    intro o ho
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp ho
    exact Finset.mem_Icc.mpr ⟨hmin t ht,
      (Finset.card_le_card (hout t ht)).trans_eq (Finset.mem_powersetCard.mp (hI ht)).2⟩
  have heq : (∑ m ∈ Finset.Icc m₀ k,
      q ^ m * (((I.image out).filter (fun o => o.card = m)).card : ℝ)) =
      ∑ o ∈ I.image out, q ^ o.card := by
    simpa only [Finset.sum_const, nsmul_eq_mul, mul_comm] using
      (Finset.sum_fiberwise_of_maps_to' hmap (fun m => q ^ m))
  rw [heq]
  exact weighted_output_count_of_large_input_family s I k hI out hout hq hv hv1 hunit hN hlarge

/-- A half-family of k-subsets has a fixed-k polynomial lower bound whenever
N ≥ 2k. This is the quantitative source of the constant in (13.30). -/
theorem half_subsets_card_lower_bound {N k M : ℕ} (hNk : 2 * k ≤ N)
    (hhalf : (N.choose k : ℝ) ≤ 2 * M) :
    ((2 : ℝ) ^ (k + 1) * (k.factorial : ℝ))⁻¹ * (N : ℝ) ^ k ≤ M := by
  have hfac : (0 : ℝ) < k.factorial := by exact_mod_cast Nat.factorial_pos k
  have hden : 0 < (2 : ℝ) ^ k * k.factorial := by positivity
  have hn : (N : ℝ) / 2 ≤ ((N + 1 - k : ℕ) : ℝ) := by
    have hnat : N ≤ 2 * (N + 1 - k) := by omega
    have hreal : (N : ℝ) ≤ 2 * ((N + 1 - k : ℕ) : ℝ) := by exact_mod_cast hnat
    linarith
  have hchoose : (N : ℝ) ^ k / ((2 : ℝ) ^ k * k.factorial) ≤ (N.choose k : ℝ) := by
    calc
      _ = ((N : ℝ) / 2) ^ k / k.factorial := by rw [div_pow, div_div]
      _ ≤ (((N + 1 - k : ℕ) : ℝ) ^ k) / k.factorial := by gcongr
      _ ≤ (N.choose k : ℝ) := Nat.pow_le_choose k N
  have heq : ((2 : ℝ) ^ (k + 1) * (k.factorial : ℝ))⁻¹ * (N : ℝ) ^ k =
      ((N : ℝ) ^ k / ((2 : ℝ) ^ k * k.factorial)) / 2 := by
    rw [pow_succ]
    field_simp
  rw [heq]
  linarith

end PositiveQMetric

#print axioms PositiveQMetric.output_fiber_card_le
#print axioms PositiveQMetric.input_card_le_sum_output_fibers
#print axioms PositiveQMetric.weighted_output_count_of_large_input_family
#print axioms PositiveQMetric.weighted_output_count_by_size
#print axioms PositiveQMetric.half_subsets_card_lower_bound
