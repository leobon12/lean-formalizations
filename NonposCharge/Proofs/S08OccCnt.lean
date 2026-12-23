import NonposCharge.Proofs.S08OccOne
import NonposCharge.Proofs.S09Den

/-!
# Proposition 8.2 (`prop:occupation`), part 12: Step 2, half of the annuli are good
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology Set
open PositiveQMetric HigherDimLQGMetric
open HigherDimLFPP.DGZ (cbox obox)
open HigherDimLFPP.Perc (Zd)
open scoped NNReal ENNReal Pointwise

namespace NonposCharge.Proofs.Occ

theorem measurableSet_sup_left {Ω : Type*} {m m' : MeasurableSpace Ω} {s : Set Ω} (h : MeasurableSet[m] s) : MeasurableSet[m ⊔ m'] s :=
  (le_sup_left : m ≤ m ⊔ m') _ h

variable {d : ℕ}

/-- The sets of the noise in Lemma 9.10. -/
def regE (b₀ : ℕ) (z : Space d) (J L N : ℕ) : Option (Fin N) → Set (ℝ × Space d) :=
  fun o => o.elim ((Ioi (0 : ℝ) ×ˢ univ) \ ⋃ i : Fin N, labelRegion b₀ z (J + i * L)) fun i => labelRegion b₀ z (J + i * L)

theorem regE_disjoint (b₀ : ℕ) (z : Space d) (J N : ℕ) {L : ℕ} (hL : 12 ≤ L) : Pairwise fun i j => Disjoint (regE b₀ z J L N i) (regE b₀ z J L N j) := by
  have h1 : ∀ i j : Fin N, i < j → Disjoint (regE b₀ z J L N (some i)) (regE b₀ z J L N (some j)) := fun i j hij => disjoint_labels b₀ z (by
    have h2 : ((i : ℕ) + 1) * L ≤ j * L := Nat.mul_le_mul_right _ hij
    nlinarith)
  have h0 : ∀ i : Fin N, Disjoint (regE b₀ z J L N none) (regE b₀ z J L N (some i)) := fun i =>
    disjoint_sdiff_left.mono_right (subset_iUnion (fun i : Fin N => labelRegion b₀ z (J + i * L)) i)
  rintro (_ | i) (_ | j) hij
  · exact absurd rfl hij
  · exact h0 j
  · exact (h0 i).symm
  · rcases lt_trichotomy i j with h | h | h
    · exact h1 i j h
    · exact absurd (congrArg some h) hij
    · exact (h1 j i h).symm

/-- `N = ⌊k/(4L)⌋` scales between `k/2` and `k`. -/
theorem scale_bounds {L k : ℕ} (hL : 1 ≤ L) {i : ℕ} (hi : i < k / (4 * L)) : 4 * (i * L) + 4 * L ≤ k := by
  have h1 : (i + 1) * (4 * L) ≤ k := (Nat.le_div_iff_mul_le (by omega)).1 hi
  nlinarith

theorem scale_count_le {L k : ℕ} (hL : 1 ≤ L) (hk : 8 * L ≤ k) : (k : ℝ) ≤ 8 * L * ((k / (4 * L) : ℕ) : ℝ) := by
  have h1 := Nat.lt_div_mul_add (a := k) (b := 4 * L) (by omega)
  have h2 : k ≤ 8 * L * (k / (4 * L)) := by nlinarith
  exact_mod_cast h2

/-- The numbers in Step 2. -/
theorem count_num {A cL ε κ : ℝ} (hcL : 0 < cL) (hε : 1 ≤ ε) (hεA : A ≤ cL * ε) {N : ℕ} (hκ : κ ≤ A * N) :
    (2 : ℝ) ^ N * ((Real.exp (-A) / 2) ^ 4) ^ ((1 / 4 : ℝ) * N) + 2 * Real.exp (-cL * ε ^ 2 * (1 / 4) ^ 2 * (2 : ℝ) ^ (2 * 12) * N) ≤ 3 * Real.exp (-κ) := by
  have hN0 : (0 : ℝ) ≤ N := N.cast_nonneg
  have h4 : (2 : ℝ) ^ N * ((Real.exp (-A) / 2) ^ 4) ^ ((1 / 4 : ℝ) * N) = Real.exp (-(A * N)) := by
    rw [← Real.rpow_natCast (Real.exp (-A) / 2) 4, ← Real.rpow_mul (by positivity), show ((4 : ℕ) : ℝ) * (1 / 4 * N) = N by push_cast; ring, Real.rpow_natCast, ← mul_pow,
      mul_div_cancel₀ _ two_ne_zero, ← Real.exp_nat_mul]
    congr 1; ring
  have h5 : A * N ≤ cL * ε ^ 2 * (1 / 4) ^ 2 * (2 : ℝ) ^ (2 * 12) * N := by
    refine mul_le_mul_of_nonneg_right ?_ hN0
    have h7 : ε ≤ ε ^ 2 := by nlinarith
    norm_num
    nlinarith [mul_le_mul_of_nonneg_left h7 hcL.le, mul_pos hcL (by positivity : 0 < ε ^ 2)]
  rw [h4]
  have h8 : Real.exp (-(A * N)) ≤ Real.exp (-κ) := Real.exp_le_exp.2 (by linarith)
  have h9 : Real.exp (-cL * ε ^ 2 * (1 / 4) ^ 2 * (2 : ℝ) ^ (2 * 12) * N) ≤ Real.exp (-κ) := Real.exp_le_exp.2 (by linarith)
  linarith

variable [NeZero d]

theorem envR_eq (hd : 3 ≤ d) {K : NoiseKernel d} {ξ : ℝ} (hξ : 0 < ξ) (η : ℝ) {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω'] {P : Measure Ω} {P' : Measure Ω'}
    (S : Setup K P) (T : Setup K P') (n : ℕ) : S.envR ξ η n = T.envR ξ η n := by
  simp only [Setup.envR, Setup.envC, S.a_eq T, Setup_A_eq hd hξ S T]

/-- **Step 2.** For a fixed `z` at least half of the annuli are good, up to probability `C e^{-(d+1)k}`. -/
theorem scales_count (hd : 3 ≤ d) (K : NoiseKernel d) {ξ : ℝ} (hξ : 0 < ξ) (hq : charge K ξ ≤ 0) :
    ∃ (L : ℕ) (C ρ₁ : ℝ), 2 ≤ L ∧ 0 < C ∧ 0 < ρ₁ ∧ ∀ η ∈ Ioc (0 : ℝ) (1 / 200), ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} (S : Setup K P) (n k : ℕ) (z : Space d),
      C ≤ k → (k : ℝ) + C ≤ n →
      P {ω | 1 / 2 * ((k / (4 * L) : ℕ) : ℝ) ≤ Set.ncard {i : Fin (k / (4 * L)) | ¬ AnnGood ξ (fun x => S.H 0 (n : ℝ) x ω) z
        ((2 : ℝ) ^ (-((k / 2 + 1 + i * L : ℕ) : ℝ))) (ρ₁ * S.envR ξ η n)}} ≤ ENNReal.ofReal (3 * Real.exp (-(((d + 1 : ℕ) : ℝ) * k))) := by
  obtain ⟨b₀, hbase, hone⟩ := one_scale hd K hξ hq
  obtain ⟨cL, CL, hcL, hCL, hLD⟩ := label_density hd K
  obtain ⟨L, hL⟩ : ∃ L : ℕ, L = b₀ + 12 := ⟨_, rfl⟩
  have hLb : L - b₀ = 12 := by omega
  have hL0 : (0 : ℝ) < L := by exact_mod_cast (by omega : 0 < L)
  obtain ⟨A, hA⟩ : ∃ A : ℝ, A = 8 * L * ((d + 1 : ℕ) : ℝ) := ⟨_, rfl⟩
  have hA0 : 0 < A := by rw [hA]; positivity
  obtain ⟨ε, hε⟩ : ∃ ε : ℝ, ε = 1 + CL + A / cL := ⟨_, rfl⟩
  have hAc : 0 < A / cL := div_pos hA0 hcL
  have hε1 : 1 ≤ ε := by rw [hε]; linarith
  have hεA : A ≤ cL * ε := by rw [← div_le_iff₀' hcL, hε]; linarith
  obtain ⟨Λ, ρ₁, hρ₁, hone⟩ := hone ε (one_pos.trans_le hε1) ((Real.exp (-A) / 2) ^ 4) (by positivity)
  refine ⟨L, 100 + 8 * L + Λ, ρ₁, by omega, by positivity, hρ₁, fun η hη {Ω} _ {P} S n k z hCk hkn => ?_⟩
  have hP := S.isProbabilityMeasure
  have hk1 : 100 + 8 * L + Λ ≤ k := by exact_mod_cast hCk
  have hkn' : k + (100 + 8 * L + Λ) ≤ n := by exact_mod_cast hkn
  have hNk := scale_count_le (L := L) (k := k) (by omega) (by omega)
  have hiL : ∀ i : Fin (k / (4 * L)), k / 2 + 1 + i * L + b₀ + Λ ≤ n := fun i => by
    have h1 := scale_bounds (k := k) (by omega : 1 ≤ L) i.2
    omega
  have hJ : 12 ≤ k / 2 + 1 := by omega
  generalize k / (4 * L) = N at *
  generalize k / 2 + 1 = J at *
  obtain ⟨Q, hQ, T, S', X, mY, hTS, hS', hmY, hYu, hind⟩ := exists_ext ξ S (fun i : Fin N => J + i * L + b₀) z (regE b₀ z J L N) (regE_disjoint b₀ z J N (by omega))
  choose Bε hB1 hB2 hB3 using fun i : Fin N => hone η hη (mY := mY i) T (S' i) (X i) z (J + i * L) n (by omega) (hiL i) (hS' i).1 (hS' i).2 (hYu i)
  have key := (hLD b₀ hbase L hL.ge J N (by omega) (fun _ => z) (fun i j _ => fun l => by
      rw [sub_self, abs_zero]; positivity) T (fun i => noiseBlockSigma (P.prod Q) T.W (labelRegion b₀ z (J + i * L)) ⊔ mY i) (fun i => sup_le (wnsComplete_le _ _) (hmY i)) (by
        convert hind using 2 with o
        cases o with
        | none => rfl
        | some i => exact (sup_assoc _ _ _).symm.trans (by rw [sup_idem]; rfl))
      ε (one_pos.trans_le hε1) (fun i => {ω | ¬ AnnGood ξ (fun x => T.H 0 (n : ℝ) x ω) z ((2 : ℝ) ^ (-((J + i * L : ℕ) : ℝ))) (ρ₁ * T.envR ξ η n)}) Bε
      (fun i => ⟨Bε i, by rw [hLb]; exact measurableSet_sup_left (hB1 i), Filter.EventuallyEq.rfl⟩) (fun i => by rw [hLb]; exact hB3 i)).2 (1 / 4) ⟨by norm_num, by norm_num⟩ (by
        rw [hLb, hε]; norm_num; linarith)
  have hcnt := key.2 Finset.univ ((Real.exp (-A) / 2) ^ 4) (by positivity) fun i _ => hB2 i
  rw [hLb] at hcnt
  have h1 : ∀ Z : Set Ω, P Z = (P.prod Q) (Z ×ˢ univ) := fun Z => by rw [Measure.prod_prod, measure_univ, mul_one]
  rw [h1]
  refine (measure_mono_ae ?_).trans (hcnt.trans (ENNReal.ofReal_le_ofReal (count_num hcL hε1 hεA ?_)))
  · filter_upwards [hTS 0 n n.cast_nonneg] with ω hω hωZ
    have h2 := hωZ.1
    rw [mem_ofPred_eq] at h2
    change 2 * (1 / 4) * (N : ℝ) ≤ Set.ncard _
    rw [show (2 : ℝ) * (1 / 4) = 1 / 2 by norm_num]
    refine h2.trans_eq ?_
    have h4 : (fun x => T.H 0 (n : ℝ) x ω) = fun x => S.H 0 (n : ℝ) x ω.1 := funext hω
    congr 2
    ext i
    simp only [Finset.mem_univ, true_and, mem_ofPred_eq, h4, envR_eq hd hξ η T S]
  · rw [hA, show 8 * (L : ℝ) * ((d + 1 : ℕ) : ℝ) * N = ((d + 1 : ℕ) : ℝ) * (8 * L * N) by ring]
    exact mul_le_mul_of_nonneg_left hNk (Nat.cast_nonneg _)

end NonposCharge.Proofs.Occ
