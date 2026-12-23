import NonposCharge.Proofs.S10Den

/-!
# Proposition 11.17 (`prop:count`), part B1: density of label events, general form

`exists_density`: Lemma 9.10(c) (`label_density`) with `ε = 1` for one sequence of centers and all levels in `[J₀,J₀+J]`, with an arbitrary exponent `B`, a set `Ex` of exceptional levels, and events which may depend on the noise in the
region of the label.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology TopologicalSpace
open PositiveQMetric HigherDimLQGMetric
open HigherDimLFPP.DGZ (cbox obox latPt)
open HigherDimLFPP.Perc (Zd)
open scoped NNReal ENNReal

namespace NonposCharge.Proofs.Cnt
open NonposCharge.Proofs.Sys

variable {d : ℕ}

/-- `X (n + a) ≤ 2^n` for large `n`. -/
theorem exists_big (X a : ℝ) : ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → X * (n + a) ≤ (2 : ℝ) ^ n := by
  have h1 := tendsto_pow_const_div_const_pow_of_one_lt 1 (one_lt_two (α := ℝ))
  have h2 := tendsto_pow_const_div_const_pow_of_one_lt 0 (one_lt_two (α := ℝ))
  have h3 : Tendsto (fun n : ℕ => X * ((n : ℝ) ^ 1 / 2 ^ n) + X * a * ((n : ℝ) ^ 0 / 2 ^ n)) atTop (𝓝 (X * 0 + X * a * 0)) := (h1.const_mul X).add (h2.const_mul (X * a))
  rw [mul_zero, mul_zero, add_zero] at h3
  obtain ⟨n₀, h4⟩ := eventually_atTop.1 (h3.eventually (Iio_mem_nhds one_pos))
  refine ⟨n₀, fun n hn => ?_⟩
  have h5 : X * ((n : ℝ) ^ 1 / 2 ^ n) + X * a * ((n : ℝ) ^ 0 / 2 ^ n) < 1 := h4 n hn
  have h6 : (0 : ℝ) < 2 ^ n := by positivity
  have h7 : X * ((n : ℝ) ^ 1 / 2 ^ n) + X * a * ((n : ℝ) ^ 0 / 2 ^ n) = X * (n + a) / 2 ^ n := by rw [pow_one, pow_zero]; ring
  rw [h7, div_lt_one h6] at h5
  exact h5.le

variable [NeZero d]

/-- The noise in the region of the label, the internal metrics and the fields of the scales between `j - b` and `j`. -/
@[reducible] def sigN {O : Type*} {A : ScaleData d O} {K : NoiseKernel d} (ξ : ℝ) {ω : O} (S : Setup K (A.law ω)) (b₀ b₁ b : ℕ) (z : Space d) (j : ℕ) : MeasurableSpace (Triple d) :=
  (noiseBlockSigma (A.law ω) S.W (labelRegion b₀ z j) ⊔ sigY ξ S z j b₁) ⊔ Cor.sig S (j - b) j z

theorem exists_density (hd : 3 ≤ d) (K : NoiseKernel d) {b₀ : ℕ} (hb₀ : IsBaseShift K b₀) {ϑ B : ℝ} (hϑ : ϑ ∈ Ioo (0 : ℝ) 1) (hB : 0 ≤ B) :
    ∃ (b : ℕ) (p₀ : ℝ), 12 ≤ b ∧ 0 < p₀ ∧ ∀ {ξ : ℝ} {O : Type*} (A : ScaleData d O), IsScaleFamily K ξ A → ∀ (ω : O) (V : A.Field K ω) (b₁ J₀ J : ℕ) (z : ℕ → Space d), b₀ ≤ b₁ →
      (∀ j j' : ℕ, j < j' → z j' ∈ cbox (z j) ((2 : ℝ) ^ (-(8 : ℝ)) * (2 : ℝ) ^ (-(j : ℝ)))) → b + b₀ ≤ J → J ≤ J₀ → ∀ (Ex : ℕ → Prop) (Bad Ev : ℕ → Set (Triple d)),
      (∀ j, J₀ ≤ j → DeterminedBy (A.law ω) (sigN ξ V.1 b₀ b₁ b (z j) j) (Ev j)) →
      (∀ j, J₀ ≤ j → ∀ᵐ p ∂A.law ω, p ∈ Bad j → starNorm (V.1.coarseIncr b (z j) j p) ≤ 1 → p ∈ Ev j) →
      (∀ j, J₀ ≤ j → ¬ Ex j → A.law ω (Ev j) ≤ ENNReal.ofReal p₀) →
        A.law ω {p | ϑ * J < (Set.ncard {j : ℕ | J₀ ≤ j ∧ j ≤ J₀ + J ∧ ¬ Ex j ∧ p ∈ Bad j} : ℝ)} ≤ ENNReal.ofReal ((b + b₀ : ℕ) * (3 * (2 : ℝ) ^ (-(B * J)))) := by
  classical
  obtain ⟨c, C, hc, hC, hden⟩ := label_density.{0} hd K
  obtain ⟨T, hTdef⟩ : ∃ T : ℝ, T = ϑ / 4 := ⟨_, rfl⟩
  have hT0 : 0 < T := by rw [hTdef]; linarith [hϑ.1]
  have hT1 : T < 1 := by rw [hTdef]; linarith [hϑ.2]
  obtain ⟨n₁, hn₁⟩ := exists_big (2 * B / (c * T ^ 2)) b₀
  obtain ⟨n₂, hn₂⟩ := exists_big (C / T) 0
  obtain ⟨b, hbdef⟩ : ∃ b, b = max 12 (max n₁ n₂) := ⟨_, rfl⟩
  have hb12 : 12 ≤ b := hbdef ▸ le_max_left _ _
  have hb1 := hn₁ b (hbdef ▸ (le_max_left _ _).trans (le_max_right _ _))
  have hb2 := hn₂ b (hbdef ▸ (le_max_right _ _).trans (le_max_right _ _))
  obtain ⟨L, hL⟩ : ∃ L, L = b + b₀ := ⟨_, rfl⟩
  have hLb : L - b₀ = b := by omega
  have hL1 : 1 ≤ L := by omega
  have hLR : (b : ℝ) + b₀ = L := by rw [hL, Nat.cast_add]
  have hCε : C ≤ 1 * T * (2 : ℝ) ^ (L - b₀) := by
    rw [hLb, one_mul, ← div_le_iff₀' hT0]
    refine le_trans ?_ hb2
    have h1 : (1 : ℝ) ≤ b := by exact_mod_cast (by omega : 1 ≤ b)
    rw [add_zero]
    exact le_mul_of_one_le_right (by positivity) h1
  have hε2 : 2 * L * B / (c * T ^ 2) ≤ (2 : ℝ) ^ b := by
    refine le_trans (le_of_eq ?_) hb1
    rw [hLR]; ring
  refine ⟨b, (2 : ℝ) ^ (-((1 + 2 * L * B) / T)), hb12, Real.rpow_pos_of_pos two_pos _, fun {ξ O} A hA ω V b₁ J₀ J z hb₁ hz hJ hJ₀ Ex Bad Ev h1 h3 hE => ?_⟩
  rw [← hL] at hJ ⊢
  have := hA.isProbabilityMeasure ω
  obtain ⟨N, hNdef⟩ : ∃ N, N = J / L + 1 := ⟨_, rfl⟩
  have hN1 : J < L * N := by rw [hNdef]; exact Nat.lt_mul_div_succ _ hL1
  have hN2 : L * N ≤ 2 * J := by rw [hNdef, mul_add, mul_one]; have := Nat.mul_div_le J L; omega
  have hres : ∀ r : ℕ, A.law ω {p | 2 * T * N ≤ (Set.ncard {k : Fin N | k ∈ Finset.univ.filter (fun k : Fin N => ¬ Ex (J₀ + r + k * L)) ∧ p ∈ Bad (J₀ + r + k * L)} : ℝ)} ≤
      ENNReal.ofReal (3 * (2 : ℝ) ^ (-(B * J))) := by
    intro r
    have hz' : ∀ i i' : Fin N, i < i' → z (J₀ + r + i' * L) ∈ cbox (z (J₀ + r + i * L))
        ((2 : ℝ) ^ (-(8 : ℝ)) * (2 : ℝ) ^ (-((J₀ + r + i * L : ℕ) : ℝ))) := fun i i' h =>
      hz _ _ (Nat.add_lt_add_left (Nat.mul_lt_mul_of_pos_right (Fin.lt_def.1 h) hL1) _)
    have hind := indep_labels hA ω V (b₁ := b₁) (J₁ := J₀ + r) (N := N) hb₀ hb₁ (by omega : b₀ + 12 ≤ L) (fun i => z (J₀ + r + i * L)) hz'
    have hD := hden b₀ hb₀ L (by omega) (J₀ + r) N (by omega) (fun i => z (J₀ + r + i * L)) hz' V.1
      (fun i => noiseBlockSigma (A.law ω) V.1.W (labelRegion b₀ (z (J₀ + r + i * L)) (J₀ + r + i * L)) ⊔ sigY ξ V.1 (z (J₀ + r + i * L)) (J₀ + r + i * L) b₁)
      (fun i => sup_le (wnsComplete_le _ _) (wnsComplete_le _ _)) (by
        convert hind using 2 with o
        cases o with
        | none => rfl
        | some i => exact (sup_assoc _ _ _).symm.trans (congrArg (· ⊔ _) (sup_idem _))) 1 one_pos
      (fun i => Bad (J₀ + r + i * L)) (fun i => Ev (J₀ + r + i * L)) (fun i => by
        have := h1 (J₀ + r + i * L) (by omega)
        rw [sigN, ← hLb] at this
        rw [sup_assoc]; exact this) (fun i => by
        have := h3 (J₀ + r + i * L) (by omega)
        rw [← hLb] at this
        rw [ENNReal.ofReal_one]; exact this)
    refine ((hD.2 T ⟨hT0, hT1⟩ hCε).2 _ _ (Real.rpow_pos_of_pos two_pos _).le fun i hi => hE _ (by omega) (Finset.mem_filter.1 hi).2).trans (ENNReal.ofReal_le_ofReal ?_)
    have h5 := Cor.num_bound (c := c) (ε := (2 : ℝ) ^ b) (T := T) (B := B) (w := 1) (L := L) (N := N) (J := J) hc hT0 hB le_rfl (one_le_pow₀ one_le_two) hε2 (by rw [mul_assoc]; omega)
    refine le_trans (le_of_eq ?_) h5
    rw [hLb, pow_mul' (2 : ℝ) 2 b]; ring_nf
  have hsub : {p | ϑ * J < (Set.ncard {j : ℕ | J₀ ≤ j ∧ j ≤ J₀ + J ∧ ¬ Ex j ∧ p ∈ Bad j} : ℝ)} ⊆ ⋃ r ∈ Finset.range L,
      {p | 2 * T * N ≤ (Set.ncard {k : Fin N | k ∈ Finset.univ.filter (fun k : Fin N => ¬ Ex (J₀ + r + k * L)) ∧ p ∈ Bad (J₀ + r + k * L)} : ℝ)} := by
    intro p hp
    have h1 : (L : ℝ) * (2 * T * N) ≤ ϑ * J := by
      have h2 : (L : ℝ) * N ≤ 2 * J := by exact_mod_cast hN2
      rw [hTdef]
      nlinarith [mul_le_mul_of_nonneg_left h2 hϑ.1.le]
    obtain ⟨r, hr, h2⟩ := exists_residue hL1 hN1 (fun j => ¬ Ex j ∧ p ∈ Bad j) (h1.trans_lt hp)
    refine mem_iUnion₂.2 ⟨r, Finset.mem_range.2 hr, ?_⟩
    simpa only [mem_ofPred_eq, Finset.mem_filter, Finset.mem_univ, true_and] using h2
  refine (measure_mono hsub).trans ((measure_biUnion_finset_le _ _).trans ((Finset.sum_le_sum fun r _ => hres r).trans_eq ?_))
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]

end NonposCharge.Proofs.Cnt
