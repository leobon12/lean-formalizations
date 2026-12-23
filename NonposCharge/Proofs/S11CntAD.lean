import NonposCharge.Proofs.S11CntAC

/-!
# Proposition 11.17 (`prop:count`), Step 3: the exceptional events, and the event of the proposition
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

variable {d : ℕ} [NeZero d] {K : NoiseKernel d} {ξ : ℝ} {O : Type*} {A : ScaleData d O} {ω : O}

/-- The bound for the union over the centers, with `B' = B + 3 + 2d`. -/
theorem num_centers {B X : ℝ} (d m : ℕ) (hX : 0 ≤ X) : (2 : ℝ) ^ (12 * d) * (12 : ℕ) ^ d * 2 ^ (d * (2 * m)) * (X * (3 * (2 : ℝ) ^ (-((B + 3 + 2 * d) * m)))) ≤
    (2 : ℝ) ^ (12 * d) * (12 : ℕ) ^ d * (X * 3) * (2 : ℝ) ^ (-((B + 1) * m)) := by
  have h1 : (2 : ℝ) ^ (d * (2 * m)) * (2 : ℝ) ^ (-((B + 3 + 2 * d) * m)) ≤ (2 : ℝ) ^ (-((B + 1) * m)) := by
    rw [← Real.rpow_natCast, ← Real.rpow_add two_pos]
    refine Real.rpow_le_rpow_of_exponent_le one_le_two ?_
    push_cast
    nlinarith [Nat.cast_nonneg (α := ℝ) m]
  calc _ = (2 : ℝ) ^ (12 * d) * (12 : ℕ) ^ d * (X * 3) * ((2 : ℝ) ^ (d * (2 * m)) * (2 : ℝ) ^ (-((B + 3 + 2 * d) * m))) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left h1 (by positivity)

theorem good_prob {μ : Measure (C(Space d, ℝ) × Triple d)} {V : A.Field K ω} {v : ℕ → TestNoise d} {Bd : Set O} {γ AQ Ac θ b₂ ℓ₀ ε₀ K₁ κ₀ B Y : ℝ} {LE M m : ℕ} (hY : 0 ≤ Y) (hreg : ∀ᵐ p ∂μ, RegW V ξ p)
    (h1 : μ {p | ¬ V.ExtremalPaths ξ γ AQ LE Ac θ b₂ m p} ≤ ENNReal.ofReal ((2 : ℝ) ^ (-((B + 1) * m))))
    (h2 : μ {p | ¬ ∀ x ∈ cbox (0 : Space d) 12, (Set.ncard {j : ℕ | m ≤ j ∧ j ≤ 2 * m ∧ ¬ A.shift^[j] ω ∈ Bd ∧
      ¬ IsContracted K ξ v Ac ℓ₀ ε₀ M (V.subTriple ξ p (centerAt j x) j).2.1 (V.subTriple ξ p (centerAt j x) j).2.2} : ℝ) ≤ 1 / 10 * m} ≤ ENNReal.ofReal (Y * (2 : ℝ) ^ (-((B + 1) * m))))
    (h3 : μ {p | ¬ ∀ x ∈ cbox (0 : Space d) 12, (Set.ncard {j : ℕ | m ≤ j ∧ j ≤ 2 * m ∧ p.2 ∈ bigN v M K₁ (centerAt j x) j} : ℝ) ≤ 1 / 10 * m} ≤ ENNReal.ofReal (Y * (2 : ℝ) ^ (-((B + 1) * m))))
    (h4 : μ {p | ¬ ∀ x ∈ cbox (0 : Space d) 12, ∀ y, y ∉ obox x 1 → ENNReal.ofReal ((2 : ℝ) ^ (-(κ₀ * m))) ≤ V.winD ξ p (x, y)} ≤ ENNReal.ofReal ((2 : ℝ) ^ (-((B + 2) * m))))
    (hm : 2 * (2 + 2 * Y) ≤ (2 : ℝ) ^ (m : ℝ)) :
    μ {p | ¬ GoodEv V ξ v Bd γ AQ Ac θ b₂ ℓ₀ ε₀ K₁ κ₀ LE M m p} ≤ ENNReal.ofReal (1 / 2 * (2 : ℝ) ^ (-(B * m))) := by
  have p1 : (0 : ℝ) < (2 : ℝ) ^ (-((B + 1) * m)) := Real.rpow_pos_of_pos two_pos _
  have h4' := h4.trans (ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow_of_exponent_le one_le_two (show -((B + 2) * (m : ℝ)) ≤ -((B + 1) * m) by nlinarith [Nat.cast_nonneg (α := ℝ) m])))
  refine (measure_mono_ae (t := (({p | ¬ V.ExtremalPaths ξ γ AQ LE Ac θ b₂ m p} ∪ {p | ¬ ∀ x ∈ cbox (0 : Space d) 12, (Set.ncard {j : ℕ | m ≤ j ∧ j ≤ 2 * m ∧ ¬ A.shift^[j] ω ∈ Bd ∧
      ¬ IsContracted K ξ v Ac ℓ₀ ε₀ M (V.subTriple ξ p (centerAt j x) j).2.1 (V.subTriple ξ p (centerAt j x) j).2.2} : ℝ) ≤ 1 / 10 * m}) ∪
      {p | ¬ ∀ x ∈ cbox (0 : Space d) 12, (Set.ncard {j : ℕ | m ≤ j ∧ j ≤ 2 * m ∧ p.2 ∈ bigN v M K₁ (centerAt j x) j} : ℝ) ≤ 1 / 10 * m}) ∪
      {p | ¬ ∀ x ∈ cbox (0 : Space d) 12, ∀ y, y ∉ obox x 1 → ENNReal.ofReal ((2 : ℝ) ^ (-(κ₀ * m))) ≤ V.winD ξ p (x, y)}) ?_).trans ?_
  · filter_upwards [hreg] with p hp hn
    by_contra hcon
    obtain ⟨hcon, n4⟩ := not_or.1 hcon
    obtain ⟨hcon, n3⟩ := not_or.1 hcon
    obtain ⟨n1, n2⟩ := not_or.1 hcon
    exact hn ⟨hp, not_not.1 n1, not_not.1 n2, not_not.1 n3, not_not.1 n4⟩
  · refine (measure_union_le _ _).trans ((add_le_add ((measure_union_le _ _).trans (add_le_add ((measure_union_le _ _).trans (add_le_add h1 h2)) h3)) h4').trans ?_)
    rw [← ENNReal.ofReal_add p1.le (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_add (by positivity) p1.le]
    refine ENNReal.ofReal_le_ofReal ?_
    calc _ = 1 / 2 * (2 * (2 + 2 * Y)) * (2 : ℝ) ^ (-((B + 1) * m)) := by ring
      _ ≤ 1 / 2 * (2 : ℝ) ^ (m : ℝ) * (2 : ℝ) ^ (-((B + 1) * m)) := by gcongr
      _ = _ := by rw [mul_assoc, ← Real.rpow_add two_pos]; congr 2; ring

/-- On the good event, the event of the proposition gives a type. -/
theorem event_sub (hd : 2 ≤ d) (hξ : 0 < ξ) (V : A.Field K ω) {v : ℕ → TestNoise d} (hv : ∀ i, NonposCharge.IsBump ((v i).T K)) {Bd : Set O} {γ AQ Ac θ b₂ ℓ₀ ε₀ K₁ As b₁ : ℝ} {LE L M m : ℕ} {p : C(Space d, ℝ) × Triple d}
    (hg : GoodEv V ξ v Bd γ AQ Ac θ b₂ ℓ₀ ε₀ K₁ (1 / 2 * (ℓ₀ / (8 * As)) * θ) LE M m p) (hL : LE ≤ L) (hres : ResL d ξ (charge K ξ) L As b₁) (hγ : 0 ≤ γ) (hAc : 1 ≤ Ac) (hb₂ : b₂ ∈ Ioo (0 : ℝ) 1) (hAQ : 1 ≤ AQ) (hm : 6 ≤ m)
    (hsm : b₂⁻¹ * (2 : ℝ) ^ (-(θ * m)) ≤ 1) (henv : (Set.ncard {j : ℕ | m ≤ j ∧ j ≤ 2 * m ∧ A.shift^[j] ω ∈ Bd} : ℝ) ≤ 1 / 20 * (2 * m + 1))
    {𝒵 : ℕ → Color d → Finset (Space d)} (h𝒵 : ∀ (j : ℕ) (x : Space d), centerAt j x ∉ obox 0 5.4 → centerAt j x ∈ cbox 0 6.6 → ∃ c, centerAt j x ∈ 𝒵 j c)
    {B₁ B₂ : Set (Space d)} (h1 : IsCompact B₁) (h2 : IsCompact B₂) (hB₁ : B₁ ⊆ cbox 0 4.6 \ obox 0 4.4) (hB₂ : B₂ ⊆ cbox 0 7.6 \ obox 0 7.4)
    (hp1 : intSetDist (V.winD ξ p) ringU B₁ B₂ ≤ ENNReal.ofReal AQ) (hp2 : intSetDist (V.winD ξ p) ringU B₁ B₂ ≤ intSetDist (V.winE ξ p) ringU B₁ B₂ + ENNReal.ofReal ((2 : ℝ) ^ (-(6 * γ * m)))) :
    ∃ j ∈ Finset.Icc m (2 * m), ∃ q ∈ 𝒬s γ θ b₂ Ac m, ∃ i ∈ Finset.range (M + 1), ∃ c, p ∈ FT V ξ B₁ B₂ (v i) j (𝒵 j c) ((2 : ℝ) ^ (-(q : ℝ))) As b₁ ε₀ ℓ₀ ((2 : ℝ) ^ (-(6 * γ * m))) AQ K₁ M
        (nT d γ Ac (ℓ₀ / (8 * As)) θ M m q) := by
  obtain ⟨P, l, hP⟩ := exists_geo hd hg.reg.regD isCompact_ringU ringU_subset_annA h1 h2 (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hp1)
  have hl : l ≤ AQ := (ENNReal.ofReal_le_ofReal_iff (by linarith)).1 (hP.eq ▸ hp1)
  have hδ : (0 : ℝ) < (2 : ℝ) ^ (-(6 * γ * m)) := Real.rpow_pos_of_pos two_pos _
  have hext : ENNReal.ofReal (l - (2 : ℝ) ^ (-(6 * γ * m))) ≤ intSetDist (V.winE ξ p) ringU B₁ B₂ := by
    rw [ENNReal.ofReal_sub _ hδ.le, tsub_le_iff_right, ← hP.eq]; exact hp2
  have hτ : (0 : ℝ) < (2 : ℝ) ^ (-(1 / 2 * (ℓ₀ / (8 * As)) * θ * m)) := Real.rpow_pos_of_pos two_pos _
  obtain ⟨j, hj, q, hq, i, hi, c, h⟩ := exists_type (A := A) (δ := (2 : ℝ) ^ (-(6 * γ * m))) (M := M) (K₁ := K₁) hg.reg hP hl hext (by omega) (by linarith : 0 < Ac) hτ h𝒵 (vol_shell hg.reg hg.far hB₁ hB₂ hP)
    fun t ht e1 e2 => center_ok hξ V hv hg hL hres hγ hAc hb₂ hm hsm henv hB₁ hB₂ hP hl hext ht e1 e2
  refine ⟨j, hj, q, hq, i, hi, c, h _ ?_⟩
  have hu : (0 : ℝ) < (2 : ℝ) ^ (-(q : ℝ)) := Real.rpow_pos_of_pos two_pos _
  have hc := card_types (d := d) (γ := γ) (θ := θ) (b₂ := b₂) hAc M m
  have hq0 : (0 : ℝ) < (𝒬s γ θ b₂ Ac m).card := by exact_mod_cast Finset.card_pos.2 ⟨q, hq⟩
  have hc0 : (0 : ℝ) < Fintype.card (Color d) := by exact_mod_cast Fintype.card_pos
  have hT : 0 < 2 * Ac * (((m : ℝ) + 1) * ((𝒬s γ θ b₂ Ac m).card * ((M + 1) * Fintype.card (Color d)))) := by positivity
  refine (Nat.ceil_lt_add_one (by have := hT.trans_le hc; positivity)).trans_le (add_le_add_left (div_le_div_of_nonneg_left hτ.le ?_ ?_) 1)
  · rw [mul_right_comm]; exact mul_pos hT hu
  · rw [mul_right_comm]; exact mul_le_mul_of_nonneg_right hc hu.le

end NonposCharge.Proofs.Cnt
