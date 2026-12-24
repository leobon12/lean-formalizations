import ChargeContinuity.B10Small
import ChargeContinuity.SkelB2

/-!
# Many good scales

`main : Skel.StB10 d K`. Part (i) is `Abd` on the window `[n₁,n₂]`. Part (ii): for each pair `(m₁,m₂)` the events outside `[m₁,m₂]` are replaced by `∅`, and `Abd` is used on one window `[k,2n]`, `k` fixed (`k = 1` for whole-space fields); the `k` coarsest scales are counted as failures. Then a union over the `≤ 4n²` pairs.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set HigherDimLQGMetric ChargeContinuity.Sep ChargeContinuity.Skel
open PositiveQMetric StrongConfluence
open NonposCharge (Setup)
open AllChargeCovariance (IsWholeSpaceField)
open scoped ENNReal

namespace ChargeContinuity.B10

variable {d : ℕ}

open Classical in
theorem natCard_eq (n₁ n₂ : ℤ) (p : ℤ → Prop) : Nat.card {j : ℤ // j ∈ Finset.Icc n₁ n₂ ∧ p j} = ((Finset.Icc n₁ n₂).filter p).card :=
  Nat.subtype_card _ fun j => by simp

theorem loc_empty {Ω : Type} (m : MeasurableSpace Ω) [MeasurableSpace Ω] (P : Measure Ω) : Loc P m ∅ := ⟨∅, @MeasurableSet.empty _ m, Filter.EventuallyEq.rfl⟩

/-- the numbers of the union bound -/
theorem numbers {A C C₁ : ℝ} (hA : 1 < A) (hC : 0 < C) (n : ℕ) {N : ℝ} (hN : (n : ℝ) ≤ N) (hC₁ : 0 ≤ C₁) :
    (2 * (n : ℝ)) ^ 2 * (C * (1 + A ^ (2 * (n : ℤ))) ^ d * Real.exp (-((C₁ + 2 * d * Real.log A + 1) * N))) ≤ 8 * 2 ^ d * C * Real.exp (-C₁ * n) := by
  have hA0 : 0 < A := by linarith
  have hl : 0 ≤ Real.log A := Real.log_nonneg hA.le
  have h1 : (1 + A ^ (2 * (n : ℤ))) ^ d ≤ 2 ^ d * Real.exp (2 * d * Real.log A * n) := by
    have e : Real.exp (2 * d * Real.log A * n) = (A ^ (2 * (n : ℤ))) ^ d := by
      have : A ^ (2 * (n : ℤ)) = Real.exp (2 * n * Real.log A) := by
        rw [← Real.rpow_intCast, Real.rpow_def_of_pos hA0]; congr 1; push_cast; ring
      rw [this, ← Real.exp_nat_mul]; congr 1; ring
    rw [e, ← mul_pow]
    have h2 : 1 ≤ A ^ (2 * (n : ℤ)) := one_le_zpow₀ hA.le (by omega)
    exact pow_le_pow_left₀ (by linarith) (by linarith) _
  have h2 : (2 * (n : ℝ)) ^ 2 ≤ 8 * Real.exp n := by
    have := Real.quadratic_le_exp_of_nonneg (Nat.cast_nonneg (α := ℝ) n)
    nlinarith [Nat.cast_nonneg (α := ℝ) n]
  have h3 : Real.exp (-((C₁ + 2 * d * Real.log A + 1) * N)) ≤ Real.exp (-((C₁ + 2 * d * Real.log A + 1) * n)) :=
    Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_left hN (by positivity)))
  calc _ ≤ 8 * Real.exp n * (C * (2 ^ d * Real.exp (2 * d * Real.log A * n)) * Real.exp (-((C₁ + 2 * d * Real.log A + 1) * n))) := by gcongr
    _ = 8 * 2 ^ d * C * (Real.exp n * Real.exp (2 * d * Real.log A * n) * Real.exp (-((C₁ + 2 * d * Real.log A + 1) * n))) := by ring
    _ = _ := by rw [← Real.exp_add, ← Real.exp_add]; congr 2; ring

/-- **All long windows at once**, from the bound for the window `[k,2n]`. -/
theorem all_windows {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {Y : Ω → Distr d} {a b s A κ C₁ q p R C : ℝ} (hA : 1 < A) (hκ : 0 < κ) (hC₁ : 0 ≤ C₁) (hC : 0 < C) (hq : 0 ≤ q) (hpq : p ≤ q)
    {k n : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) (hkn' : 2 * (k : ℝ) ≤ κ ^ 2 * n) (H : Abd P Y a b s A (κ ^ 2 / 4) (C₁ + 2 * d * Real.log A + 1) q R C k (2 * n)) (E : Space d → ℤ → Set Ω)
    (hE : ∀ j ∈ Finset.Icc (1 : ℤ) (2 * n), ∀ z, Loc P (restrictionSigma Y (ann z (a * A ^ (-j)) (b * A ^ (-j)))) (E z j) ∧ P (E z j) ≤ ENNReal.ofReal p) :
    Off P (8 * 2 ^ d * C * Real.exp (-C₁ * n)) fun ω => ∀ x : Space d, ‖x‖ ≤ R → ∀ m₁ m₂ : ℤ, 1 ≤ m₁ → m₂ ≤ 2 * n → κ * n ≤ (Finset.Icc m₁ m₂).card →
        (Nat.card {j : ℤ // j ∈ Finset.Icc m₁ m₂ ∧ ω ∈ E (site s A (2 * n) j x) j} : ℝ) ≤ κ * (Finset.Icc m₁ m₂).card := by
  classical
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  let E' : ℤ × ℤ → Space d → ℤ → Set Ω := fun m z j => if j ∈ Finset.Icc m.1 m.2 then E z j else ∅
  let B : ℤ × ℤ → Set Ω := fun m => {ω | ∃ x : Space d, ‖x‖ ≤ R ∧ κ ^ 2 / 4 * (Finset.Icc (k : ℤ) (2 * n)).card ≤ (((Finset.Icc (k : ℤ) (2 * n)).filter fun j => ω ∈ E' m (site s A (2 * n) j x) j).card : ℝ)}
  let M : Finset (ℤ × ℤ) := Finset.Icc (1 : ℤ) (2 * (n : ℤ)) ×ˢ Finset.Icc (1 : ℤ) (2 * (n : ℤ))
  have hc1 : ((Finset.Icc (k : ℤ) (2 * n)).card : ℝ) ≤ 2 * n := by
    have : (Finset.Icc (k : ℤ) (2 * n)).card ≤ 2 * n := by rw [Int.card_Icc]; omega
    exact_mod_cast this
  have hc2 : (n : ℝ) ≤ (Finset.Icc (k : ℤ) (2 * n)).card := by
    have : n ≤ (Finset.Icc (k : ℤ) (2 * n)).card := by rw [Int.card_Icc]; omega
    exact_mod_cast this
  have hsub : {ω | ¬ ∀ x : Space d, ‖x‖ ≤ R → ∀ m₁ m₂ : ℤ, 1 ≤ m₁ → m₂ ≤ 2 * n → κ * n ≤ (Finset.Icc m₁ m₂).card →
        (Nat.card {j : ℤ // j ∈ Finset.Icc m₁ m₂ ∧ ω ∈ E (site s A (2 * n) j x) j} : ℝ) ≤ κ * (Finset.Icc m₁ m₂).card} ⊆ ⋃ m ∈ M, B m := by
    intro ω hω
    simp only [mem_ofPred_eq, not_forall, not_le] at hω
    obtain ⟨x, hx, m₁, m₂, h1, h2, h3, h4⟩ := hω
    rw [natCard_eq] at h4
    have h5 : 0 < (Finset.Icc m₁ m₂).card := by
      have : (0 : ℝ) < (Finset.Icc m₁ m₂).card := (mul_pos hκ hn0).trans_le h3
      exact_mod_cast this
    have h6 : m₁ ≤ m₂ := Finset.nonempty_Icc.1 (Finset.card_pos.1 h5)
    refine mem_iUnion₂.2 ⟨(m₁, m₂), Finset.mem_product.2 ⟨Finset.mem_Icc.2 ⟨h1, h6.trans h2⟩, Finset.mem_Icc.2 ⟨h1.trans h6, h2⟩⟩, x, hx, ?_⟩
    have h7 : (Finset.Icc m₁ m₂).filter (fun j => ω ∈ E (site s A (2 * n) j x) j) ⊆
        Finset.Ico (1 : ℤ) k ∪ (Finset.Icc (k : ℤ) (2 * n)).filter fun j => ω ∈ E' (m₁, m₂) (site s A (2 * n) j x) j := by
      intro j hj
      obtain ⟨h8, h9⟩ := Finset.mem_filter.1 hj
      have h10 := Finset.mem_Icc.1 h8
      rcases lt_or_ge j k with h11 | h11
      · exact Finset.mem_union_left _ (Finset.mem_Ico.2 ⟨h1.trans h10.1, h11⟩)
      · refine Finset.mem_union_right _ (Finset.mem_filter.2 ⟨Finset.mem_Icc.2 ⟨h11, h10.2.trans h2⟩, ?_⟩)
        change ω ∈ if j ∈ Finset.Icc m₁ m₂ then E (site s A (2 * n) j x) j else ∅
        rwa [ite_eq_left h8]
    have h8 : (((Finset.Icc m₁ m₂).filter fun j => ω ∈ E (site s A (2 * n) j x) j).card : ℝ) ≤ k + (((Finset.Icc (k : ℤ) (2 * n)).filter fun j => ω ∈ E' (m₁, m₂) (site s A (2 * n) j x) j).card : ℝ) := by
      have h9 := (Finset.card_le_card h7).trans (Finset.card_union_le _ _)
      rw [Int.card_Ico] at h9
      have h10 : ((k : ℤ) - 1).toNat ≤ k := by omega
      exact_mod_cast h9.trans (Nat.add_le_add_right h10 _)
    have h9 : κ ^ 2 * n ≤ κ * (Finset.Icc m₁ m₂).card := by
      have := mul_le_mul_of_nonneg_left h3 hκ.le
      linarith [show κ * (κ * n) = κ ^ 2 * n by ring]
    have h10 : κ ^ 2 / 4 * (Finset.Icc (k : ℤ) (2 * n)).card ≤ κ ^ 2 / 4 * (2 * n) := mul_le_mul_of_nonneg_left hc1 (by positivity)
    linarith
  have hB : ∀ m ∈ M, P (B m) ≤ ENNReal.ofReal (C * (1 + A ^ (2 * (n : ℤ))) ^ d * Real.exp (-((C₁ + 2 * d * Real.log A + 1) * (Finset.Icc (k : ℤ) (2 * n)).card))) := by
    intro m _
    refine H (E' m) (fun j hj z => ?_) fun j hj z => ?_
    all_goals
      have hj' : j ∈ Finset.Icc (1 : ℤ) (2 * n) := by have := Finset.mem_Icc.1 hj; exact Finset.mem_Icc.2 ⟨by omega, this.2⟩
      by_cases h : j ∈ Finset.Icc m.1 m.2
    · simpa only [E', ite_eq_left h] using (hE j hj' z).1
    · simpa only [E', ite_eq_right h] using loc_empty _ P
    · simpa only [E', ite_eq_left h] using (show P.real (E z j) ≤ q from ENNReal.toReal_le_of_le_ofReal hq ((hE j hj' z).2.trans (ENNReal.ofReal_le_ofReal hpq)))
    · simpa only [E', ite_eq_right h, measureReal_empty] using hq
  have hM : (M.card : ℝ) = (2 * (n : ℝ)) ^ 2 := by
    have : M.card = (2 * n) * (2 * n) := by rw [Finset.card_product, Int.card_Icc]; congr 1 <;> omega
    rw [this]; push_cast; ring
  calc _ ≤ P (⋃ m ∈ M, B m) := measure_mono hsub
    _ ≤ ∑ m ∈ M, P (B m) := measure_biUnion_finset_le _ _
    _ ≤ _ := Finset.sum_le_sum hB
    _ = ENNReal.ofReal M.card * _ := by rw [Finset.sum_const, nsmul_eq_mul, ENNReal.ofReal_natCast]
    _ ≤ _ := by
      rw [← ENNReal.ofReal_mul (Nat.cast_nonneg _), hM]
      exact ENNReal.ofReal_le_ofReal (numbers hA hC n hc2 hC₁)

/-- **`StB10`.** -/
theorem main [NeZero d] (K : NoiseKernel d) : StB10 d K := by
  classical
  intro hd α α' hα hαα
  obtain ⟨s₁, A₁, hs₁, hA₁, h1⟩ := abundance_small (d := d) (by omega) hα hαα
  obtain ⟨s₂, A₂, hs₂, hA₂, h2⟩ := abundance_stationary_small K hα hαα
  refine ⟨min s₁ s₂, max A₁ A₂, lt_min hs₁ hs₂, hA₁.trans_le (le_max_left _ _), fun s A hs hss hA κ C₁ hκ hC₁ => ?_⟩
  have hsa := hss.trans (min_le_left _ _)
  have hsb := hss.trans (min_le_right _ _)
  have hAa := (le_max_left _ _).trans hA
  have hAb := (le_max_right _ _).trans hA
  have hA1 : 1 < A := hA₁.trans_le hAa
  have hl : 0 ≤ Real.log A := Real.log_nonneg hA1.le
  have hC' : 0 ≤ C₁ + 2 * d * Real.log A + 1 := by positivity
  have hκ' : 0 < κ ^ 2 / 4 := by positivity
  set q₁ := qOf κ C₁
  set q₂ := qOf (κ ^ 2 / 4) (C₁ + 2 * d * Real.log A + 1)
  have hq₁ : 0 < q₁ := qOf_pos _ _
  have hq₂ : 0 < q₂ := qOf_pos _ _
  refine ⟨min q₁ q₂, lt_min hq₁ hq₂, fun R hR => ?_⟩
  obtain ⟨j₀, h2⟩ := h2 s hs hsb A hAb R hR
  set C₀ : ℝ := (2 * (R / s) + 5) ^ d
  have hC₀ : 0 < C₀ := by positivity
  let k : ℕ := j₀ + 1
  obtain ⟨n₀, hn₀⟩ := exists_nat_ge (2 * (k : ℝ) / κ ^ 2)
  have hC : C₀ ≤ 8 * 2 ^ d * C₀ := by
    have : (1 : ℝ) ≤ 2 ^ d := one_le_pow₀ one_le_two
    nlinarith
  refine ⟨8 * 2 ^ d * C₀, max n₀ k, by positivity, fun {Ω} _ P _ h hh n₁ n₂ E _ hE => ?_, fun {Ω} _ P _ g hg n E hn hE => ?_⟩
  · have h3 := h1 s hs hsa A hAa κ C₁ R hκ hC₁ hR P h ((AllChargeCovariance.ST.isWholeSpaceField_iff_LGF _ _).1 hh) n₁ n₂ E (fun j hj z => (hE j hj z).1)
      fun j hj z => ENNReal.toReal_le_of_le_ofReal hq₁.le ((hE j hj z).2.trans (ENNReal.ofReal_le_ofReal (min_le_left _ _)))
    refine (measure_mono fun ω hω => ?_).trans (h3.trans (ENNReal.ofReal_le_ofReal ?_))
    · simp only [mem_ofPred_eq, not_forall, not_le] at hω
      obtain ⟨x, hx, h4⟩ := hω
      rw [natCard_eq] at h4
      exact ⟨x, hx, h4.le⟩
    · rw [neg_mul]; have : 0 < A := by linarith
      gcongr
  · have hnk : k ≤ n := (le_max_right _ _).trans hn
    have hn1 : 2 * (k : ℝ) ≤ κ ^ 2 * n := by
      have : (n₀ : ℝ) ≤ n := by exact_mod_cast (le_max_left _ _).trans hn
      have h5 := hn₀.trans this
      rwa [div_le_iff₀ (by positivity), mul_comm (n : ℝ)] at h5
    refine all_windows hA1 hκ hC₁ hC₀ hq₂.le (min_le_right q₁ q₂) (by omega : 1 ≤ k) hnk hn1 ?_ E hE
    rcases hg with hg | ⟨-, S, rfl⟩
    · exact h1 s hs hsa A hAa _ _ R hκ' hC' hR P g ((AllChargeCovariance.ST.isWholeSpaceField_iff_LGF _ _).1 hg) _ _
    · exact h2 _ _ hκ' hC' S _ _ (by push_cast [k]; omega)

end ChargeContinuity.B10
