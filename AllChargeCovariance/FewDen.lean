import AllChargeCovariance.FewDefs
import NonposCharge.Proofs.S11CntF

/-!
# Density of label events for one setup

`exists_density` is `NonposCharge.Proofs.Cnt.exists_density` (Lemma 9.10(c) for one sequence of centres and all depths in `[J₀, J₀ + J]`) for a setup in place of a scale family, with a parameter `ε₁` for the size of
the coarse field; the events are functions of the noise in the region of the label and of the band fields. In addition the constant `b` is so large that one coarse field `g_j` is larger than `ε₁` with probability at most `p₀/2`.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology TopologicalSpace
open PositiveQMetric HigherDimLQGMetric
open HigherDimLFPP.DGZ (cbox obox latPt)
open NonposCharge NonposCharge.Proofs
open scoped NNReal ENNReal

namespace AllChargeCovariance.Few
open NonposCharge.Proofs.Sys

variable {d : ℕ} [NeZero d] {K : NoiseKernel d}

/-- The noise in the region of the label and the fields of the scales between `j - b` and `j`. -/
@[reducible] def sigN {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} (S : Setup K P) (b₀ b : ℕ) (z : Space d) (j : ℕ) : MeasurableSpace Ω :=
  noiseBlockSigma P S.W (labelRegion b₀ z j) ⊔ Cor.sig S (j - b) j z

/-- The noise in the regions of the labels and off all regions is independent. -/
theorem indep_regions {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} (S : Setup K P) {b₀ L J₁ N : ℕ} (hL : b₀ + 12 ≤ L) (z : Fin N → Space d)
    (hz : ∀ i i' : Fin N, i < i' → z i' ∈ cbox (z i) ((2 : ℝ) ^ (-(8 : ℝ)) * (2 : ℝ) ^ (-((J₁ + i * L : ℕ) : ℝ)))) :
    iIndep (fun o : Option (Fin N) => o.elim
      (noiseBlockSigma P S.W ((Ioi (0 : ℝ) ×ˢ univ) \ ⋃ i : Fin N, labelRegion b₀ (z i) (J₁ + i * L)))
      fun i => noiseBlockSigma P S.W (labelRegion b₀ (z i) (J₁ + i * L)) ⊔ noiseBlockSigma P S.W (labelRegion b₀ (z i) (J₁ + i * L))) P := by
  have h := iIndep_noiseBlockSigma S.whiteNoise (fun o : Option (Fin N) => o.elim ((Ioi (0 : ℝ) ×ˢ (univ : Set (Space d))) \ ⋃ i : Fin N, labelRegion b₀ (z i) (J₁ + i * L))
    fun i => labelRegion b₀ (z i) (J₁ + i * L)) (by
      rintro (_ | i) (_ | i') hii
      · exact absurd rfl hii
      · exact Set.disjoint_left.2 fun p hp hp' => hp.2 (mem_iUnion.2 ⟨i', hp'⟩)
      · exact Set.disjoint_left.2 fun p hp hp' => hp'.2 (mem_iUnion.2 ⟨i, hp⟩)
      · rcases lt_or_gt_of_ne (fun h : i = i' => hii (by rw [h])) with h | h
        · exact Cor.disjoint_labelRegions hL hz h
        · exact (Cor.disjoint_labelRegions hL hz h).symm)
  convert h using 2 with o
  cases o with
  | none => rfl
  | some i => exact sup_idem _

theorem exists_density (hd : 3 ≤ d) (K : NoiseKernel d) {b₀ : ℕ} (hb₀ : IsBaseShift K b₀) {ϑ B ε₁ : ℝ} (hϑ : ϑ ∈ Ioo (0 : ℝ) 1) (hB : 0 ≤ B) (hε₁ : 0 < ε₁) :
    ∃ (b : ℕ) (p₀ : ℝ), 12 ≤ b ∧ 0 < p₀ ∧ ∀ {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} (S : Setup K P),
      (∀ (z : Space d) (j : ℕ), b ≤ j → P {ω | ENNReal.ofReal ε₁ < starNorm (S.coarseIncr b z j ω)} ≤ ENNReal.ofReal (p₀ / 2)) ∧
      ∀ (J₀ J : ℕ) (z : ℕ → Space d), (∀ j j' : ℕ, j < j' → z j' ∈ cbox (z j) ((2 : ℝ) ^ (-(8 : ℝ)) * (2 : ℝ) ^ (-(j : ℝ)))) → b + b₀ ≤ J → J ≤ J₀ → ∀ (Bad Ev : ℕ → Set Ω),
      (∀ j, J₀ ≤ j → DeterminedBy P (sigN S b₀ b (z j) j) (Ev j)) →
      (∀ j, J₀ ≤ j → ∀ᵐ ω ∂P, ω ∈ Bad j → starNorm (S.coarseIncr b (z j) j ω) ≤ ENNReal.ofReal ε₁ → ω ∈ Ev j) →
      (∀ j, J₀ ≤ j → P (Ev j) ≤ ENNReal.ofReal p₀) →
        P {ω | ϑ * J < (Set.ncard {j : ℕ | J₀ ≤ j ∧ j ≤ J₀ + J ∧ ω ∈ Bad j} : ℝ)} ≤ ENNReal.ofReal ((b + b₀ : ℕ) * (3 * (2 : ℝ) ^ (-(B * J)))) := by
  classical
  obtain ⟨c, C, hc, hC, hden⟩ := Proofs.label_density.{0} hd K
  obtain ⟨T, hTdef⟩ : ∃ T : ℝ, T = ϑ / 4 := ⟨_, rfl⟩
  have hT0 : 0 < T := by rw [hTdef]; linarith [hϑ.1]
  have hT1 : T < 1 := by rw [hTdef]; linarith [hϑ.2]
  obtain ⟨c', hc'def⟩ : ∃ c' : ℝ, c' = c * ε₁ ^ 2 := ⟨_, rfl⟩
  have hc' : 0 < c' := by rw [hc'def]; positivity
  obtain ⟨n₁, hn₁⟩ := Cnt.exists_big (2 * B / (c' * T ^ 2)) b₀
  obtain ⟨n₂, hn₂⟩ := Cnt.exists_big (C / (ε₁ * T)) 0
  obtain ⟨n₃, hn₃⟩ := Cnt.exists_big (((2 * B + 1) / T + 2) / (c' * T ^ 2)) (b₀ + 1)
  obtain ⟨b, hbdef⟩ : ∃ b, b = max 12 (max n₁ (max n₂ n₃)) := ⟨_, rfl⟩
  have hb12 : 12 ≤ b := hbdef ▸ le_max_left _ _
  have hb1 := hn₁ b (by omega)
  have hb2 := hn₂ b (by omega)
  have hb3 := hn₃ b (by omega)
  obtain ⟨L, hL⟩ : ∃ L, L = b + b₀ := ⟨_, rfl⟩
  have hLb : L - b₀ = b := by omega
  have hL1 : 1 ≤ L := by omega
  have hLR : (b : ℝ) + b₀ = L := by rw [hL, Nat.cast_add]
  have hCε : C ≤ ε₁ * T * (2 : ℝ) ^ (L - b₀) := by
    rw [hLb, ← div_le_iff₀' (by positivity)]
    refine le_trans ?_ hb2
    have h1 : (1 : ℝ) ≤ b := by exact_mod_cast (by omega : 1 ≤ b)
    rw [add_zero]
    exact le_mul_of_one_le_right (by positivity) h1
  have hε2 : 2 * L * B / (c' * T ^ 2) ≤ (2 : ℝ) ^ b := by
    refine le_trans (le_of_eq ?_) hb1
    rw [hLR]; ring
  obtain ⟨p₀, hp₀def⟩ : ∃ p₀ : ℝ, p₀ = (2 : ℝ) ^ (-((1 + 2 * L * B) / T)) := ⟨_, rfl⟩
  have hp₀ : 0 < p₀ := by rw [hp₀def]; exact Real.rpow_pos_of_pos two_pos _
  refine ⟨b, p₀, hb12, hp₀, fun {Ω _ P} S => ⟨fun z j hj => ?_, fun J₀ J z hz hJ hJ₀ Bad Ev h1 h3 hE => ?_⟩⟩
  · -- one coarse field
    have hz1 : ∀ i i' : Fin 1, i < i' → z ∈ cbox z ((2 : ℝ) ^ (-(8 : ℝ)) * (2 : ℝ) ^ (-((j + i * L : ℕ) : ℝ))) := fun i i' h => absurd h (by omega)
    have hD := hden b₀ hb₀ L (by omega) j 1 (by omega) (fun _ => z) hz1 S (fun i => noiseBlockSigma P S.W (labelRegion b₀ z (j + i * L)))
      (fun i => wnsComplete_le _ _) (indep_regions S (by omega) (fun _ => z) hz1) ε₁ hε₁ (fun _ => ∅) (fun _ => ∅) (fun i => ⟨∅, @MeasurableSet.empty _ (_), ae_eq_refl _⟩)
      (fun i => Eventually.of_forall fun ω h => absurd h (notMem_empty ω))
    have h2 := (hD.2 T ⟨hT0, hT1⟩ hCε).1
    refine (measure_mono fun ω hω => ?_).trans (h2.trans (ENNReal.ofReal_le_ofReal ?_))
    · have e : {i : Fin 1 | ENNReal.ofReal ε₁ < starNorm (S.coarseIncr (L - b₀) z (j + i * L) ω)} = univ := eq_univ_of_forall fun i => by
        have h0 : (i : ℕ) = 0 := by omega
        rw [mem_ofPred_eq, h0, zero_mul, add_zero, hLb]; exact hω
      change T * ((1 : ℕ) : ℝ) ≤ _
      rw [e, Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fin, Nat.cast_one, mul_one]
      exact hT1.le
    · have h4 : Real.log p₀ = -((1 + 2 * L * B) / T) * Real.log 2 := by rw [hp₀def, Real.log_rpow two_pos]
      have hl2 := Real.log_two_lt_d9
      have hl0 : 0 < Real.log 2 := Real.log_pos one_lt_two
      have hL0 : (0 : ℝ) ≤ L := Nat.cast_nonneg L
      have h5 : ((2 * B + 1) / T + 2) * (L + 1) ≤ c' * T ^ 2 * (2 : ℝ) ^ b := by
        rw [← div_le_iff₀' (by positivity)]
        refine le_trans (le_of_eq ?_) hb3
        rw [← hLR]; ring
      have h6 : (1 + 2 * L * B) / T + 2 ≤ ((2 * B + 1) / T + 2) * (L + 1) := by
        have h7 : (1 + 2 * L * B) / T ≤ (2 * B + 1) / T * (L + 1) := by
          rw [div_mul_eq_mul_div]
          exact div_le_div_of_nonneg_right (by nlinarith) hT0.le
        nlinarith
      have h8 : (2 : ℝ) ^ b ≤ (2 : ℝ) ^ (2 * b) := pow_le_pow_right₀ one_le_two (by omega)
      have h9 : (1 + 2 * L * B) / T + 2 ≤ c * ε₁ ^ 2 * T ^ 2 * (2 : ℝ) ^ (2 * b) := by
        rw [← hc'def]
        exact (h6.trans h5).trans (mul_le_mul_of_nonneg_left h8 (by positivity))
      have h10 : 0 ≤ (1 + 2 * L * B) / T := by positivity
      have h11 : Real.exp (-c * ε₁ ^ 2 * T ^ 2 * (2 : ℝ) ^ (2 * (L - b₀)) * ((1 : ℕ) : ℝ)) ≤ p₀ / 4 := by
        rw [← Real.le_log_iff_exp_le (by positivity), Real.log_div hp₀.ne' (by norm_num), h4, show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow, hLb, Nat.cast_one, mul_one]
        push_cast
        nlinarith [mul_le_mul_of_nonneg_left hl2.le h10]
      linarith
  have := S.isProbabilityMeasure
  rw [← hL] at hJ ⊢
  obtain ⟨N, hNdef⟩ : ∃ N, N = J / L + 1 := ⟨_, rfl⟩
  have hN1 : J < L * N := by rw [hNdef]; exact Nat.lt_mul_div_succ _ hL1
  have hN2 : L * N ≤ 2 * J := by rw [hNdef, mul_add, mul_one]; have := Nat.mul_div_le J L; omega
  have hres : ∀ r : ℕ, P {ω | 2 * T * N ≤ (Set.ncard {k : Fin N | k ∈ (Finset.univ : Finset (Fin N)) ∧ ω ∈ Bad (J₀ + r + k * L)} : ℝ)} ≤ ENNReal.ofReal (3 * (2 : ℝ) ^ (-(B * J))) := by
    intro r
    have hz' : ∀ i i' : Fin N, i < i' → z (J₀ + r + i' * L) ∈ cbox (z (J₀ + r + i * L))
        ((2 : ℝ) ^ (-(8 : ℝ)) * (2 : ℝ) ^ (-((J₀ + r + i * L : ℕ) : ℝ))) := fun i i' h =>
      hz _ _ (Nat.add_lt_add_left (Nat.mul_lt_mul_of_pos_right (Fin.lt_def.1 h) hL1) _)
    have hD := hden b₀ hb₀ L (by omega) (J₀ + r) N (by omega) (fun i => z (J₀ + r + i * L)) hz' S
      (fun i => noiseBlockSigma P S.W (labelRegion b₀ (z (J₀ + r + i * L)) (J₀ + r + i * L)))
      (fun i => wnsComplete_le _ _) (indep_regions S (by omega) _ hz') ε₁ hε₁
      (fun i => Bad (J₀ + r + i * L)) (fun i => Ev (J₀ + r + i * L)) (fun i => by
        have := h1 (J₀ + r + i * L) (by omega)
        rw [sigN, ← hLb] at this
        rw [sup_assoc]; exact this) (fun i => by
        have := h3 (J₀ + r + i * L) (by omega)
        rw [← hLb] at this
        exact this)
    refine ((hD.2 T ⟨hT0, hT1⟩ hCε).2 _ _ hp₀.le fun i _ => hE _ (by omega)).trans (ENNReal.ofReal_le_ofReal ?_)
    have h5 := Cor.num_bound (c := c') (ε := (2 : ℝ) ^ b) (T := T) (B := B) (w := 1) (L := L) (N := N) (J := J) hc' hT0 hB le_rfl (one_le_pow₀ one_le_two) hε2 (by rw [mul_assoc]; omega)
    refine le_trans (le_of_eq ?_) h5
    rw [hLb, pow_mul' (2 : ℝ) 2 b, hp₀def, hc'def]; ring_nf
  have hsub : {ω | ϑ * J < (Set.ncard {j : ℕ | J₀ ≤ j ∧ j ≤ J₀ + J ∧ ω ∈ Bad j} : ℝ)} ⊆ ⋃ r ∈ Finset.range L,
      {ω | 2 * T * N ≤ (Set.ncard {k : Fin N | k ∈ (Finset.univ : Finset (Fin N)) ∧ ω ∈ Bad (J₀ + r + k * L)} : ℝ)} := by
    intro ω hω
    have h1 : (L : ℝ) * (2 * T * N) ≤ ϑ * J := by
      have h2 : (L : ℝ) * N ≤ 2 * J := by exact_mod_cast hN2
      rw [hTdef]
      nlinarith [mul_le_mul_of_nonneg_left h2 hϑ.1.le]
    obtain ⟨r, hr, h2⟩ := exists_residue hL1 hN1 (fun j => ω ∈ Bad j) (h1.trans_lt hω)
    refine mem_iUnion₂.2 ⟨r, Finset.mem_range.2 hr, ?_⟩
    simpa only [mem_ofPred_eq, Finset.mem_univ, true_and] using h2
  refine (measure_mono hsub).trans ((measure_biUnion_finset_le _ _).trans ((Finset.sum_le_sum fun r _ => hres r).trans_eq ?_))
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]

end AllChargeCovariance.Few
