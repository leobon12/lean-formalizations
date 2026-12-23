import NonposCharge.Proofs.S11CntAA

/-!
# Proposition 11.17 (`prop:count`), Step 6: the sum over the types
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology TopologicalSpace
open PositiveQMetric HigherDimLQGMetric
open HigherDimLFPP.DGZ (cbox obox latPt)
open HigherDimLFPP.Perc (Zd)
open scoped NNReal ENNReal

namespace NonposCharge.Proofs.Cnt
open NonposCharge.Proofs.Sys NonposCharge.Proofs.Con NonposCharge.Proofs.Ext

variable {d : ℕ} [NeZero d] {K : NoiseKernel d} {ξ : ℝ} {O : Type*} {A : ScaleData d O}

/-- The number `n` for a type. -/
def nT (d : ℕ) (γ Ac κ θ : ℝ) (M m q : ℕ) : ℕ := ⌈(2 : ℝ) ^ (-(1 / 2 * κ * θ * m)) / (CR d γ Ac M * ((m : ℝ) + 1) ^ 2 * (2 : ℝ) ^ (-(q : ℝ)))⌉₊

omit [NeZero d] in
theorem card_types {γ θ b₂ Ac : ℝ} (hAc : 1 ≤ Ac) (M m : ℕ) : 2 * Ac * (((m : ℝ) + 1) * ((𝒬s γ θ b₂ Ac m).card * ((M + 1) * Fintype.card (Color d)))) ≤ CR d γ Ac M * ((m : ℝ) + 1) ^ 2 := by
  have h1 : (𝒬s γ θ b₂ Ac m).card ≤ ⌈1 + Ac + 5 * γ⌉₊ * m + 1 := (Finset.card_filter_le _ _).trans_eq (Finset.card_range _)
  have h2 : ((𝒬s γ θ b₂ Ac m).card : ℝ) ≤ ⌈1 + Ac + 5 * γ⌉₊ * m + 1 := by exact_mod_cast h1
  have h3 : ((𝒬s γ θ b₂ Ac m).card : ℝ) ≤ (⌈1 + Ac + 5 * γ⌉₊ + 1) * (m + 1) := h2.trans (by nlinarith [Nat.cast_nonneg (α := ℝ) m, Nat.cast_nonneg (α := ℝ) ⌈1 + Ac + 5 * γ⌉₊])
  calc _ ≤ 2 * Ac * (((m : ℝ) + 1) * (((⌈1 + Ac + 5 * γ⌉₊ + 1) * (m + 1)) * ((M + 1) * Fintype.card (Color d)))) := by gcongr
    _ = _ := by rw [CR]; ring

theorem count_prob (hd : 2 ≤ d) (hξ : 0 < ξ) (hA : IsScaleFamily K ξ A) {v : ℕ → TestNoise d} (hv : ∀ i, ∀ p : ℝ × Space d, 1 ≤ p.1 → (v i).toFun p = 0) (hb : ∀ i, NonposCharge.IsBump ((v i).T K))
    {γ θ b₂ Ac ℓ₀ ε₀ As b₁ AQ K₁ B : ℝ} {M : ℕ} (hγ : 1 ≤ γ) (hθ : θ ∈ Ioo (0 : ℝ) 1) (hb₂ : b₂ ∈ Ioo (0 : ℝ) 1) (hAc : 1 ≤ Ac) (hℓ₀ : ℓ₀ ∈ Ioo (0 : ℝ) 1) (hε : ε₀ = ℓ₀ / 16) (hAs : 1 ≤ As) (hb₁ : 0 < b₁)
    (hAQ : 1 ≤ AQ) (hK₁ : 0 ≤ K₁) (hM : 2 ≤ M) {𝒵 : ℕ → Color d → Finset (Space d)} (hZ1 : ∀ j c, ∀ z ∈ 𝒵 j c, z ∉ obox 0 5.4 ∧ z ∈ cbox 0 6.6) (hZ2 : ∀ (j : ℕ) c, Sep (twoPow (-(j : ℝ))) (𝒵 j c)) :
    ∃ m₁ : ℕ, ∀ m : ℕ, m₁ ≤ m → ∀ (ω : O) (V : A.Field K ω) (b' : ℕ), (∀ᵐ p ∂V.windowLaw b', RegW V ξ p) → ∀ {B₁ B₂ : Set (Space d)}, IsCompact B₁ → IsCompact B₂ → B₁ ⊆ cbox 0 4.6 \ obox 0 4.4 → B₂ ⊆ cbox 0 7.6 \ obox 0 7.4 →
      V.windowLaw b' {p | ∃ j ∈ Finset.Icc m (2 * m), ∃ q ∈ 𝒬s γ θ b₂ Ac m, ∃ i ∈ Finset.range (M + 1), ∃ c, p ∈ FT V ξ B₁ B₂ (v i) j (𝒵 j c) ((2 : ℝ) ^ (-(q : ℝ))) As b₁ ε₀ ℓ₀ ((2 : ℝ) ^ (-(6 * γ * m))) AQ K₁ M
        (nT d γ Ac (ℓ₀ / (8 * As)) θ M m q)} ≤ ENNReal.ofReal (1 / 2 * (2 : ℝ) ^ (-(B * m))) := by
  classical
  have hκ0 : 0 < 1 / 2 * (ℓ₀ / (8 * As)) * θ := by have := hℓ₀.1; have := hθ.1; positivity
  obtain ⟨k, hk⟩ := exists_nat_ge (max 1 ((B + 2) / (1 / 2 * (ℓ₀ / (8 * As)) * θ)))
  have hk1 : 1 ≤ k := by exact_mod_cast (le_max_left _ _).trans hk
  have hk2 : B + 2 ≤ 1 / 2 * (ℓ₀ / (8 * As)) * θ * k := by
    have := (le_max_right _ _).trans hk
    rw [div_le_iff₀ hκ0] at this; linarith
  obtain ⟨C, m₁, hC, h⟩ := type_final hd hξ hA hv hb (b₁ := b₁) (AQ := AQ) (K₁ := K₁) (M := M) (ε₀ := ε₀) hγ hθ hb₂ hAc hℓ₀ hε hAs hb₁ hAQ hK₁ hM hk1 hk2
  obtain ⟨m₂, h2⟩ := exists_poly two_pos (2 * CR d γ Ac M * C) (2 * k + 2)
  refine ⟨max 4 (max m₁ m₂), fun m hm ω V b' hreg B₁ B₂ hB₁ hB₂ hB₁' hB₂' => ?_⟩
  have hm4 : 4 ≤ m := (le_max_left _ _).trans hm
  replace h := h m (((le_max_left _ _).trans (le_max_right _ _)).trans hm) ω V b' hreg hB₁ hB₂
  replace h2 := h2 m (((le_max_right _ _).trans (le_max_right _ _)).trans hm)
  let 𝒯 : Finset (ℕ × ℕ × ℕ × Color d) := Finset.Icc m (2 * m) ×ˢ 𝒬s γ θ b₂ Ac m ×ˢ Finset.range (M + 1) ×ˢ Finset.univ
  have hcard : (𝒯.card : ℝ) ≤ CR d γ Ac M * ((m : ℝ) + 1) ^ 2 := by
    have e : 𝒯.card = (m + 1) * ((𝒬s γ θ b₂ Ac m).card * ((M + 1) * Fintype.card (Color d))) := by
      simp only [𝒯, Finset.card_product, Nat.card_Icc, Finset.card_range, Finset.card_univ]
      congr 1; omega
    refine le_trans ?_ (card_types (d := d) (γ := γ) (θ := θ) (b₂ := b₂) hAc M m)
    rw [e]; push_cast
    exact le_mul_of_one_le_left (by positivity) (by linarith)
  have hdis : ∀ j, m ≤ j → ∀ c, ∀ z ∈ 𝒵 j c, Disjoint (cbox z (8 * twoPow (-(j : ℝ)))) B₁ ∧ Disjoint (cbox z (8 * twoPow (-(j : ℝ)))) B₂ := fun j hj c z hz => by
    have e0 : (2 : ℝ) ^ (-(j : ℝ)) ≤ 1 / 16 := (Ext.scale_le (m := 4) (hm4.trans hj)).trans_eq (show (2 : ℝ) ^ (-((4 : ℕ) : ℝ)) = 1 / 16 by rw [Real.rpow_neg two_pos.le, Real.rpow_natCast]; norm_num)
    have e1 : ∀ x ∈ cbox z (8 * twoPow (-(j : ℝ))), x ∈ obox z 0.8 := fun x hx i => (hx i).trans_lt (by
      change 8 * (2 : ℝ) ^ (-(j : ℝ)) < _
      linarith)
    obtain ⟨z1, z2⟩ := hZ1 j c z hz
    refine ⟨disjoint_left.2 fun x hx hx' => ?_, disjoint_left.2 fun x hx hx' => ?_⟩
    · exact (notMem_obox_of z1 (hB₁' hx').1 (by norm_num)).1 (e1 x hx)
    · exact (notMem_obox_of (hB₂' hx').2 z2 (by norm_num)).2 (e1 x hx)
  have hsub : {p | ∃ j ∈ Finset.Icc m (2 * m), ∃ q ∈ 𝒬s γ θ b₂ Ac m, ∃ i ∈ Finset.range (M + 1), ∃ c, p ∈ FT V ξ B₁ B₂ (v i) j (𝒵 j c) ((2 : ℝ) ^ (-(q : ℝ))) As b₁ ε₀ ℓ₀ ((2 : ℝ) ^ (-(6 * γ * m))) AQ K₁ M
        (nT d γ Ac (ℓ₀ / (8 * As)) θ M m q)} ⊆ ⋃ τ ∈ 𝒯, FT V ξ B₁ B₂ (v τ.2.2.1) τ.1 (𝒵 τ.1 τ.2.2.2) ((2 : ℝ) ^ (-(τ.2.1 : ℝ))) As b₁ ε₀ ℓ₀ ((2 : ℝ) ^ (-(6 * γ * m))) AQ K₁ M (nT d γ Ac (ℓ₀ / (8 * As)) θ M m τ.2.1) := by
    rintro p ⟨j, hj, q, hq, i, hi, c, hp⟩
    exact mem_iUnion₂.2 ⟨(j, q, i, c), Finset.mem_product.2 ⟨hj, Finset.mem_product.2 ⟨hq, Finset.mem_product.2 ⟨hi, Finset.mem_univ _⟩⟩⟩, hp⟩
  refine (measure_mono hsub).trans ((measure_biUnion_finset_le _ _).trans ((Finset.sum_le_sum (g := fun _ => ENNReal.ofReal (C * ((m : ℝ) + 1) ^ (2 * k) * (2 : ℝ) ^ (-((B + 2) * m)))) fun τ hτ => ?_).trans ?_))
  · obtain ⟨hj, hτ⟩ := Finset.mem_product.1 hτ
    obtain ⟨hq, hτ⟩ := Finset.mem_product.1 hτ
    obtain ⟨hi, -⟩ := Finset.mem_product.1 hτ
    have hj' := (Finset.mem_Icc.1 hj).1
    exact h τ.1 τ.2.1 τ.2.2.1 (𝒵 τ.1 τ.2.2.2) (hZ2 _ _) (fun z hz => (hdis _ hj' _ z hz).1) (fun z hz => (hdis _ hj' _ z hz).2) hq hi
  · rw [Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    refine ENNReal.ofReal_le_ofReal ?_
    have p1 : (0 : ℝ) < (2 : ℝ) ^ (-((B + 2) * m)) := Real.rpow_pos_of_pos two_pos _
    calc (𝒯.card : ℝ) * (C * ((m : ℝ) + 1) ^ (2 * k) * (2 : ℝ) ^ (-((B + 2) * m))) ≤ CR d γ Ac M * ((m : ℝ) + 1) ^ 2 * (C * ((m : ℝ) + 1) ^ (2 * k) * (2 : ℝ) ^ (-((B + 2) * m))) := by gcongr
      _ = 1 / 2 * (2 * CR d γ Ac M * C * ((m : ℝ) + 1) ^ (2 * k + 2)) * (2 : ℝ) ^ (-((B + 2) * m)) := by rw [pow_add]; ring
      _ ≤ 1 / 2 * (2 : ℝ) ^ (2 * (m : ℝ)) * (2 : ℝ) ^ (-((B + 2) * m)) := by gcongr
      _ = _ := by rw [mul_assoc, ← Real.rpow_add two_pos]; congr 2; ring

end NonposCharge.Proofs.Cnt
