import NonposCharge.Proofs.S11CntAB
import NonposCharge.Proofs.S11CntZ

/-!
# Proposition 11.17 (`prop:count`), Step 6: the probability of one type
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology TopologicalSpace
open PositiveQMetric HigherDimLQGMetric
open HigherDimLFPP.DGZ (cbox obox latPt)
open HigherDimLFPP.Perc (Zd)
open scoped NNReal ENNReal Nat

namespace NonposCharge.Proofs.Cnt
open NonposCharge.Proofs.Sys NonposCharge.Proofs.Con NonposCharge.Proofs.Ext

variable {d : ℕ} [NeZero d] {K : NoiseKernel d} {ξ : ℝ} {O : Type*} {A : ScaleData d O}

/-- The number of the types is at most `CR (m+1)²`. -/
def CR (d : ℕ) (γ Ac : ℝ) (M : ℕ) : ℝ := 2 * Ac * ((⌈1 + Ac + 5 * γ⌉₊ + 1) * ((M + 1) * Fintype.card (Color d)))

theorem type_final (hd : 2 ≤ d) (hξ : 0 < ξ) (hA : IsScaleFamily K ξ A) {v : ℕ → TestNoise d} (hv : ∀ i, ∀ p : ℝ × Space d, 1 ≤ p.1 → (v i).toFun p = 0) (hb : ∀ i, NonposCharge.IsBump ((v i).T K))
    {γ θ b₂ Ac ℓ₀ ε₀ As b₁ AQ K₁ g : ℝ} {M k : ℕ} (hγ : 1 ≤ γ) (hθ : θ ∈ Ioo (0 : ℝ) 1) (hb₂ : b₂ ∈ Ioo (0 : ℝ) 1) (hAc : 1 ≤ Ac) (hℓ₀ : ℓ₀ ∈ Ioo (0 : ℝ) 1) (hε : ε₀ = ℓ₀ / 16) (hAs : 1 ≤ As) (hb₁ : 0 < b₁)
    (hAQ : 1 ≤ AQ) (hK₁ : 0 ≤ K₁) (hM : 2 ≤ M) (hk : 1 ≤ k) (hg : g ≤ 1 / 2 * (ℓ₀ / (8 * As)) * θ * k) :
    ∃ (C : ℝ) (m₁ : ℕ), 0 ≤ C ∧ ∀ m : ℕ, m₁ ≤ m → ∀ (ω : O) (V : A.Field K ω) (b' : ℕ), (∀ᵐ p ∂V.windowLaw b', RegW V ξ p) → ∀ {B₁ B₂ : Set (Space d)}, IsCompact B₁ → IsCompact B₂ →
      ∀ (j q i : ℕ) (𝒵 : Finset (Space d)), Sep (twoPow (-(j : ℝ))) 𝒵 → (∀ z ∈ 𝒵, Disjoint (cbox z (8 * twoPow (-(j : ℝ)))) B₁) → (∀ z ∈ 𝒵, Disjoint (cbox z (8 * twoPow (-(j : ℝ)))) B₂) →
      q ∈ 𝒬s γ θ b₂ Ac m → i ∈ Finset.range (M + 1) →
      V.windowLaw b' (FT V ξ B₁ B₂ (v i) j 𝒵 ((2 : ℝ) ^ (-(q : ℝ))) As b₁ ε₀ ℓ₀ ((2 : ℝ) ^ (-(6 * γ * m))) AQ K₁ M
        ⌈(2 : ℝ) ^ (-(1 / 2 * (ℓ₀ / (8 * As)) * θ * m)) / (CR d γ Ac M * ((m : ℝ) + 1) ^ 2 * (2 : ℝ) ^ (-(q : ℝ)))⌉₊) ≤ ENNReal.ofReal (C * ((m : ℝ) + 1) ^ (2 * k) * (2 : ℝ) ^ (-(g * m))) := by
  classical
  obtain ⟨κ, hκ⟩ : ∃ κ, κ = ℓ₀ / (8 * As) := ⟨_, rfl⟩
  rw [← hκ] at hg ⊢
  have hℓ := hℓ₀.1
  have hℓ1 := hℓ₀.2
  have hκ0 : 0 < κ := by rw [hκ]; positivity
  have hκ1 : κ ≤ 1 := by rw [hκ, div_le_one (by positivity)]; linarith
  have hb20 := hb₂.1
  have hθ0 := hθ.1
  have hCR : 1 ≤ CR d γ Ac M := by
    rw [CR]
    have h1 : (1 : ℝ) ≤ Fintype.card (Color d) := by exact_mod_cast Fintype.card_pos
    have h2 : (1 : ℝ) ≤ (M : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) M]
    have h3 : (1 : ℝ) ≤ (⌈1 + Ac + 5 * γ⌉₊ : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) ⌈1 + Ac + 5 * γ⌉₊]
    exact one_le_mul_of_one_le_of_one_le (by linarith) (one_le_mul_of_one_le_of_one_le h3 (one_le_mul_of_one_le_of_one_le h2 h1))
  obtain ⟨N₃, hN₃⟩ : ∃ N₃ : ℕ, 5 * (M : ℝ) ^ 2 * (k + 4 * As * k) ≤ N₃ := exists_nat_ge _
  obtain ⟨n₁, hn₁⟩ : ∃ n₁, n₁ = ⌈κ * k⌉₊ := ⟨_, rfl⟩
  have hk0 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hn1 : κ * k ≤ n₁ := hn₁ ▸ Nat.le_ceil _
  have hn2 : (n₁ : ℝ) < κ * k + 1 := hn₁ ▸ Nat.ceil_lt_add_one (by positivity)
  have hn3 : n₁ ≤ k := hn₁ ▸ Nat.ceil_le.2 (by nlinarith)
  obtain ⟨CV, hCV⟩ : ∃ CV, CV = 2 + AQ / b₁ := ⟨_, rfl⟩
  have hAQb : 0 ≤ AQ / b₁ := by positivity
  let S : ℝ := (∑ i ∈ Finset.range (M + 1), Real.exp (k * K₁ + (k * ‖(v i).toL2‖) ^ 2)) * (2 ^ N₃ * (k + 1))
  have hS0 : 0 ≤ S := mul_nonneg (Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le) (by positivity)
  obtain ⟨m₁, h1⟩ := num_conds (κ := κ) hγ hθ0 hAc hℓ hκ1 hCR hk0
  refine ⟨S * CV ^ k * k ! * 2 ^ k * CR d γ Ac M ^ k * b₂⁻¹ ^ k, m₁, by rw [hCV]; positivity, fun m hm ω V b' hreg B₁ B₂ hB₁ hB₂ j q i 𝒵 hs hd1 hd2 hq hi => ?_⟩
  obtain ⟨-, q1, q2⟩ := Finset.mem_filter.1 hq
  have hu : (0 : ℝ) < (2 : ℝ) ^ (-(q : ℝ)) := Real.rpow_pos_of_pos two_pos _
  obtain ⟨u, hu'⟩ : ∃ u, u = (2 : ℝ) ^ (-(q : ℝ)) := ⟨_, rfl⟩
  rw [← hu'] at q1 q2 hu ⊢
  obtain ⟨hsm, h2⟩ := h1 m hm
  obtain ⟨c3, c4⟩ := h2 u hu q1 q2
  have hu1 : u ≤ 1 := q2.trans hsm
  obtain ⟨τ₀, hτ⟩ : ∃ τ₀, τ₀ = (2 : ℝ) ^ (-(1 / 2 * κ * θ * m)) := ⟨_, rfl⟩
  obtain ⟨R, hR⟩ : ∃ R, R = CR d γ Ac M * ((m : ℝ) + 1) ^ 2 := ⟨_, rfl⟩
  rw [← hτ, ← hR] at c3 ⊢
  have hτ0 : 0 < τ₀ := hτ ▸ Real.rpow_pos_of_pos two_pos _
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg _
  have hκm : 0 ≤ 1 / 2 * κ * θ * m := by positivity
  have hτ1 : τ₀ ≤ 1 := hτ ▸ Real.rpow_le_one_of_one_le_of_nonpos one_le_two (by linarith)
  have hR1 : 1 ≤ R := hR ▸ one_le_mul_of_one_le_of_one_le hCR (one_le_pow₀ (by linarith))
  have hR0 : 0 < R := by linarith
  obtain ⟨n, hn⟩ : ∃ n, n = ⌈τ₀ / (R * u)⌉₊ := ⟨_, rfl⟩
  rw [← hn]
  obtain ⟨c1, c2⟩ := num_n hn hu hu1 hR1 hτ0 hτ1 hAQb
  rw [← hCV] at c2
  have hty := type_bound (n := n) (k := k) (n₁ := n₁) (N₃ := N₃) (Q := CV / u) (AQ := AQ) hd hξ hA V b' hreg hB₁ hB₂ (hv i) (hb i) hs hd1 hd2 hu hAs hb₁ hε hℓ₀.1 (by linarith) hK₁ hM (Real.rpow_nonneg two_pos.le _) c4 (hκ ▸ hn2)
    (by rw [le_div_iff₀ hu, hCV]; linarith) (by rw [hCV, mul_comm u, ← div_div]; gcongr; linarith) c2 (num_N₃ hN₃ hu hℓ1.le c4)
  have := Win.isProbabilityMeasure_window hA V b'
  obtain ⟨F, hF⟩ : ∃ F, F = FT V ξ B₁ B₂ (v i) j 𝒵 u As b₁ ε₀ ℓ₀ ((2 : ℝ) ^ (-(6 * γ * m))) AQ K₁ M n := ⟨_, rfl⟩
  rw [← hF] at hty ⊢
  obtain ⟨x, hx⟩ : ∃ x, x = (V.windowLaw b' F).toReal := ⟨_, rfl⟩
  have hx' : V.windowLaw b' F = ENNReal.ofReal x := by rw [hx, ENNReal.ofReal_toReal (measure_ne_top _ _)]
  have hx0 : 0 ≤ x := hx ▸ ENNReal.toReal_nonneg
  have hQ0 : 0 ≤ (CV / u) ^ (k - n₁) := by rw [hCV]; positivity
  have hty' : (n.choose k : ℝ) * x ≤ S * (CV / u) ^ (k - n₁) := by
    rw [hx', ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_le_ofReal_iff (by positivity)] at hty
    refine hty.trans ?_
    have a1 : Real.exp (k * K₁ + (k * ‖(v i).toL2‖) ^ 2) ≤ ∑ i ∈ Finset.range (M + 1), Real.exp (k * K₁ + (k * ‖(v i).toL2‖) ^ 2) :=
      Finset.single_le_sum (f := fun i => Real.exp (k * K₁ + (k * ‖(v i).toL2‖) ^ 2)) (fun _ _ => (Real.exp_pos _).le) hi
    simp only [S]
    rw [mul_assoc, mul_assoc]
    exact mul_le_mul_of_nonneg_right a1 (by positivity)
  have hCV1 : 1 ≤ CV := by rw [hCV]; linarith
  have hSR : 0 ≤ S * CV ^ k * k ! * 2 ^ k * R ^ k :=
    mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hS0 (pow_nonneg (by linarith) _)) (Nat.cast_nonneg _)) (pow_nonneg two_pos.le _)) (pow_nonneg hR0.le _)
  have hfin := num_type hty' hx0 hS0 hCV1 hu hR0 hτ0 c1 c3 hn3
  have hpow := num_pow (C := S * CV ^ k * k ! * 2 ^ k * R ^ k) hb₂ hu q2 hsm hn1 hκ1 hSR hg
  rw [hx']
  refine ENNReal.ofReal_le_ofReal ((hfin.trans (hτ ▸ hpow)).trans (le_of_eq ?_))
  rw [hR, mul_pow, ← pow_mul]; ring

end NonposCharge.Proofs.Cnt
