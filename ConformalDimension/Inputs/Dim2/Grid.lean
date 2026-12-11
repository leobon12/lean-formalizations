import HigherDimLQGMetric.Sharp.W2Events
import HigherDimLQGMetric.Sharp.W2Gaussian

/-!
# Relaxed copies, `3 ≤ d` → `2 ≤ d`: grid count, Gaussian grid control, good scales on a grid

Ruling C5 (`planning/RULINGS.md`). Verbatim copies of declarations of the HigherDimLQGMetric library
(the released `HigherDimLQGMetric` sources, development checkout 945f42c64) in which ONLY the hypothesis
`hd : 3 ≤ d` was relaxed to `hd : 2 ≤ d`; statements and proofs are otherwise unchanged. The proofs use `hd` only
through `omega` (to get `0 < d`, `1 ≤ d` or `2 ≤ d`) or by passing it to other relaxed copies, which name resolution
inside the namespace `ConformalDimension.Dim2` selects before the opened originals.

Originals (file:line of the `theorem` line):
* `card_shellGridBox_scaled` — `HigherDimLQGMetric/Sharp/GridCount.lean:71`;
* `w2_lemma49_grid` — `HigherDimLQGMetric/Sharp/W2Gaussian.lean:250`;
* `w2_lemma49_grid_shifted` — `HigherDimLQGMetric/Sharp/W2Gaussian.lean:351`;
* `w2_exp_dyadic_block_bound`, `w2_radius_eq` (private helpers, copied because private, no `hd`) —
  `HigherDimLQGMetric/Sharp/W2GoodScales.lean:23, 51`;
* `w2_goodScales_shifted` — `HigherDimLQGMetric/Sharp/W2GoodScales.lean:58`;
* `w2_goodSphere_everywhere` — `HigherDimLQGMetric/Sharp/W2Events.lean:152`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

namespace ConformalDimension.Dim2

universe u

open MeasureTheory ProbabilityTheory Set
open HigherDimLQGMetric
open HigherDimLFPP (Rd)
open scoped ENNReal NNReal

variable {d : ℕ}

/-- A coarse count sufficient for every polynomial good-scale union bound. -/
theorem card_shellGridBox_scaled (hd : 2 ≤ d) {𝕣 ε : ℝ} (h𝕣 : 0 < 𝕣)
    (hε0 : 0 < ε) (hε1 : ε < 1) :
    ((shellGridBox d (⌈(𝕣 / ε) / (ε ^ 2 * 𝕣 / (10 * d))⌉₊ + 1)
      (ε ^ 2 * 𝕣 / (10 * d))).card : ℝ) * ε ^ (3 * d) ≤ (25 * d : ℝ) ^ d := by
  let s : ℝ := ε ^ 2 * 𝕣 / (10 * d)
  let B : ℝ := 𝕣 / ε
  let N : ℕ := ⌈B / s⌉₊ + 1
  have hdR : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  have hs : 0 < s := by dsimp [s]; positivity
  have hε3 : 0 < ε ^ 3 := pow_pos hε0 _
  have hε3le : ε ^ 3 ≤ 1 := pow_le_one₀ hε0.le hε1.le
  have hquot : B / s = 10 * (d : ℝ) / ε ^ 3 := by
    dsimp [B, s]
    field_simp
  have hN : (N : ℝ) < B / s + 2 := by
    dsimp [N]
    push_cast
    linarith [Nat.ceil_lt_add_one (le_of_lt (div_pos (div_pos h𝕣 hε0) hs))]
  have hNε : (N : ℝ) * ε ^ 3 < 10 * d + 2 := by
    rw [hquot] at hN
    have hm := mul_lt_mul_of_pos_right hN hε3
    have hcancel : (10 * (d : ℝ) / ε ^ 3 + 2) * ε ^ 3 = 10 * d + 2 * ε ^ 3 := by
      field_simp
    rw [hcancel] at hm
    linarith
  have hN₁ : (2 * (N : ℝ) + 1) * ε ^ 3 ≤ 25 * d := by
    have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast (by omega : 1 ≤ d)
    nlinarith
  have hcard := card_shellGridBox_le d N s
  have hcardR : ((shellGridBox d N s).card : ℝ) ≤ (2 * (N : ℝ) + 1) ^ d := by
    exact_mod_cast hcard
  have hpow : ((2 * (N : ℝ) + 1) * ε ^ 3) ^ d ≤ (25 * d : ℝ) ^ d :=
    pow_le_pow_left₀ (by positivity) hN₁ d
  have heq : (2 * (N : ℝ) + 1) ^ d * ε ^ (3 * d) =
      ((2 * (N : ℝ) + 1) * ε ^ 3) ^ d := by rw [pow_mul, mul_pow]
  change ((shellGridBox d N s).card : ℝ) * ε ^ (3 * d) ≤ (25 * d : ℝ) ^ d
  calc
    ((shellGridBox d N s).card : ℝ) * ε ^ (3 * d) ≤
        (2 * (N : ℝ) + 1) ^ d * ε ^ (3 * d) :=
      mul_le_mul_of_nonneg_right hcardR (by positivity)
    _ = ((2 * (N : ℝ) + 1) * ε ^ 3) ^ d := heq
    _ ≤ (25 * d : ℝ) ^ d := hpow

/-- [1] Lemma 4.9 on W1's spatial grid. The dyadic-index count is bounded by
`2 ε⁻²`, so the final exponent is `M/8 - 3d - 2`. -/
theorem w2_lemma49_grid {d : ℕ} (hd : 2 ≤ d) :
    ∃ K : ℝ, ∀ {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω)
      [IsProbabilityMeasure P] (h : Ω → DistRd d), IsWholeSpaceLGF h P →
      ∀ {𝕣 ε M : ℝ}, 0 < 𝕣 → ε ∈ Ioo (0 : ℝ) 1 → 0 ≤ M →
      P {ω | ∃ w ∈ gridPts (ε ^ 2 * 𝕣 / (10 * d)) ∩
        Metric.ball (0 : Rd d) (𝕣 / ε), ∃ k : ℕ,
        ε ^ 2 * 𝕣 ≤ 𝕣 / 2 ^ k ∧ 𝕣 / 2 ^ k ≤ ε * 𝕣 ∧
        Real.sqrt M * Real.log ε⁻¹ <
          |sphereAvg (h ω) (𝕣 / 2 ^ k) w - sphereAvg (h ω) 𝕣 0|} ≤
        ENNReal.ofReal ((4 * (25 * d : ℝ) ^ d * Real.exp (M * K / 32)) *
          ε ^ (M / 8 - (3 * d + 2))) := by
  classical
  obtain ⟨K, hK⟩ := w2_lemma49_card (by omega : 2 ≤ d)
  refine ⟨K, ?_⟩
  intro Ω _ P _ h hh 𝕣 ε M h𝕣 hε hM
  have hε0 : 0 < ε := hε.1
  have hε1 : ε < 1 := hε.2
  have hdR : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  let s : ℝ := ε ^ 2 * 𝕣 / (10 * d)
  let B : ℝ := 𝕣 / ε
  let N : ℕ := ⌈B / s⌉₊ + 1
  let J : ℕ := ⌊(ε ^ 2)⁻¹⌋₊ + 1
  let S : Finset (Rd d) := shellGridBox d N s
  let I0 : Finset (Rd d × ℕ) := S ×ˢ Finset.range J
  let good : Rd d × ℕ → Prop := fun q =>
    ε ^ 2 * 𝕣 ≤ 𝕣 / 2 ^ q.2 ∧ 𝕣 / 2 ^ q.2 ≤ ε * 𝕣 ∧ ‖q.1‖ ≤ B
  let I : Finset (Rd d × ℕ) := I0.filter good
  let F : Finset (Rd d × ℝ) := I.image (fun q => (q.1, 𝕣 / 2 ^ q.2))
  have hs : 0 < s := by dsimp [s]; positivity
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hgrid : gridPts s ∩ Metric.ball (0 : Rd d) B ⊆ (S : Set (Rd d)) :=
    grid_ball_subset_shellGridBox hs hB
  have hF : ∀ q ∈ F, 0 < q.2 ∧ ε ^ 2 * 𝕣 ≤ q.2 ∧
      q.2 ≤ ε * 𝕣 ∧ ‖q.1‖ ≤ 𝕣 / ε := by
    intro q hq
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hq
    obtain ⟨_, hlo, hhi, hw⟩ := Finset.mem_filter.mp hp
    exact ⟨by positivity, hlo, hhi, hw⟩
  have hcardS : (S.card : ℝ) * ε ^ (3 * d) ≤ (25 * d : ℝ) ^ d :=
    card_shellGridBox_scaled hd h𝕣 hε0 hε1
  have hJ : (J : ℝ) * ε ^ 2 ≤ 2 := by
    have hf : (⌊(ε ^ 2)⁻¹⌋₊ : ℝ) ≤ (ε ^ 2)⁻¹ := Nat.floor_le (by positivity)
    have hε2 : ε ^ 2 ≤ 1 := pow_le_one₀ hε0.le hε1.le
    have hcancel : (ε ^ 2)⁻¹ * ε ^ 2 = 1 := inv_mul_cancel₀ (sq_pos_of_pos hε0).ne'
    dsimp [J]
    push_cast
    nlinarith only [hf, hε2, hcancel, sq_nonneg ε]
  have hcardF : (F.card : ℝ) ≤ (S.card : ℝ) * J := by
    have hnat : F.card ≤ S.card * J := by
      calc
        F.card ≤ I.card := Finset.card_image_le
        _ ≤ I0.card := Finset.card_filter_le _ _
        _ = S.card * J := by simp only [I0, Finset.card_product, Finset.card_range]
    exact_mod_cast hnat
  have hcard : (F.card : ℝ) * ε ^ ((3 * d : ℕ) + 2 : ℝ) ≤
      2 * (25 * d : ℝ) ^ d := by
    have he : ε ^ ((3 * d : ℕ) + 2 : ℝ) = ε ^ (3 * d) * ε ^ 2 := by
      rw [Real.rpow_add hε0]
      simp only [Real.rpow_natCast]
      norm_num [Real.rpow_natCast]
    rw [he]
    calc
      (F.card : ℝ) * (ε ^ (3 * d) * ε ^ 2) ≤
          ((S.card : ℝ) * J) * (ε ^ (3 * d) * ε ^ 2) :=
        mul_le_mul_of_nonneg_right hcardF (by positivity)
      _ = ((S.card : ℝ) * ε ^ (3 * d)) * ((J : ℝ) * ε ^ 2) := by ring
      _ ≤ (25 * d : ℝ) ^ d * 2 :=
        mul_le_mul hcardS hJ (by positivity) (by positivity)
      _ = 2 * (25 * d : ℝ) ^ d := by ring
  have hsub : {ω | ∃ w ∈ gridPts s ∩ Metric.ball (0 : Rd d) B,
      ∃ k : ℕ, ε ^ 2 * 𝕣 ≤ 𝕣 / 2 ^ k ∧ 𝕣 / 2 ^ k ≤ ε * 𝕣 ∧
        Real.sqrt M * Real.log ε⁻¹ <
          |sphereAvg (h ω) (𝕣 / 2 ^ k) w - sphereAvg (h ω) 𝕣 0|} ⊆
      {ω | ∃ q ∈ F, Real.sqrt M * Real.log ε⁻¹ <
        |sphereAvg (h ω) q.2 q.1 - sphereAvg (h ω) 𝕣 0|} := by
    rintro ω ⟨w, hw, k, hlo, hhi, hbad⟩
    have hk : ε ^ 2 ≤ ((2 : ℝ) ^ k)⁻¹ := by
      have h' : ε ^ 2 * 𝕣 ≤ ((2 : ℝ) ^ k)⁻¹ * 𝕣 := by
        simpa only [div_eq_mul_inv, mul_comm] using hlo
      exact le_of_mul_le_mul_right h' h𝕣
    have hkJ : k < J := Nat.lt_succ_of_le (w2_le_floor_of_dyadic hε0 hk)
    have hp : (w, k) ∈ I := by
      apply Finset.mem_filter.mpr
      exact ⟨Finset.mem_product.mpr ⟨hgrid hw, Finset.mem_range.mpr hkJ⟩,
        ⟨hlo, hhi, (by simpa only [Metric.mem_ball, dist_zero_right] using hw.2 : ‖w‖ < B).le⟩⟩
    exact ⟨(w, 𝕣 / 2 ^ k), Finset.mem_image.mpr ⟨(w, k), hp, rfl⟩, hbad⟩
  have htail := hK P h hh h𝕣 hε hM (C := 2 * (25 * d : ℝ) ^ d)
    (N := ((3 * d : ℕ) + 2 : ℝ)) (by positivity) F hF hcard
  have hreal : (2 * (25 * d : ℝ) ^ d * (2 * Real.exp (M * K / 32))) *
      ε ^ (M / 8 - ((3 * d : ℕ) + 2 : ℝ)) =
      (4 * (25 * d : ℝ) ^ d * Real.exp (M * K / 32)) *
        ε ^ (M / 8 - (3 * d + 2)) := by
    push_cast
    ring
  change P {ω | ∃ w ∈ gridPts s ∩ Metric.ball (0 : Rd d) B,
      ∃ k : ℕ, ε ^ 2 * 𝕣 ≤ 𝕣 / 2 ^ k ∧ 𝕣 / 2 ^ k ≤ ε * 𝕣 ∧
        Real.sqrt M * Real.log ε⁻¹ <
          |sphereAvg (h ω) (𝕣 / 2 ^ k) w - sphereAvg (h ω) 𝕣 0|} ≤ _
  exact (measure_mono hsub).trans (by simpa only [hreal] using htail)

/-- Lemma 4.9 after a deterministic translation of the LGF. -/
theorem w2_lemma49_grid_shifted {d : ℕ} (hd : 2 ≤ d) :
    ∃ K : ℝ, ∀ {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω)
      [IsProbabilityMeasure P] (h : Ω → DistRd d), IsWholeSpaceLGF h P →
      ∀ {𝕣 ε M : ℝ}, 0 < 𝕣 → ε ∈ Ioo (0 : ℝ) 1 → 0 ≤ M → ∀ z : Rd d,
      P {ω | ∃ w ∈ gridPts (ε ^ 2 * 𝕣 / (10 * d)) ∩
        Metric.ball (0 : Rd d) (𝕣 / ε), ∃ k : ℕ,
        ε ^ 2 * 𝕣 ≤ 𝕣 / 2 ^ k ∧ 𝕣 / 2 ^ k ≤ ε * 𝕣 ∧
        Real.sqrt M * Real.log ε⁻¹ <
          |sphereAvg (h ω) (𝕣 / 2 ^ k) (z + w) - sphereAvg (h ω) 𝕣 z|} ≤
        ENNReal.ofReal ((4 * (25 * d : ℝ) ^ d * Real.exp (M * K / 32)) *
          ε ^ (M / 8 - (3 * d + 2))) := by
  obtain ⟨K, hK⟩ := w2_lemma49_grid hd
  refine ⟨K, ?_⟩
  intro Ω _ P _ h hh 𝕣 ε M h𝕣 hε hM z
  let g : Ω → DistRd d := fun ω => affineComp 1 z (h ω)
  have hg : IsWholeSpaceLGF g P := hh.affineComp one_pos z
  have hbound := hK P g hg h𝕣 hε hM
  have hevent : {ω | ∃ w ∈ gridPts (ε ^ 2 * 𝕣 / (10 * d)) ∩
        Metric.ball (0 : Rd d) (𝕣 / ε), ∃ k : ℕ,
        ε ^ 2 * 𝕣 ≤ 𝕣 / 2 ^ k ∧ 𝕣 / 2 ^ k ≤ ε * 𝕣 ∧
        Real.sqrt M * Real.log ε⁻¹ <
          |sphereAvg (h ω) (𝕣 / 2 ^ k) (z + w) - sphereAvg (h ω) 𝕣 z|} =
      {ω | ∃ w ∈ gridPts (ε ^ 2 * 𝕣 / (10 * d)) ∩
        Metric.ball (0 : Rd d) (𝕣 / ε), ∃ k : ℕ,
        ε ^ 2 * 𝕣 ≤ 𝕣 / 2 ^ k ∧ 𝕣 / 2 ^ k ≤ ε * 𝕣 ∧
        Real.sqrt M * Real.log ε⁻¹ <
          |sphereAvg (g ω) (𝕣 / 2 ^ k) w - sphereAvg (g ω) 𝕣 0|} := by
    ext ω
    simp only [Set.mem_ofPred_eq, g, sphereAvg_affineComp_one, zero_add]
    simp_rw [add_comm z]
  rw [hevent]
  exact hbound

private theorem w2_exp_dyadic_block_bound {m n k : ℕ} {ε : ℝ}
    (_hε0 : 0 < ε) (hnk : n + 1 = k) (hk : (1 / 2 : ℝ) ^ k < ε) :
    Real.exp (-((m : ℝ) * Real.log 2) * n) ≤ (2 : ℝ) ^ m * ε ^ m := by
  have hlog : Real.exp (-Real.log 2) = (1 / 2 : ℝ) := by
    rw [Real.exp_neg, Real.exp_log (by norm_num)]
    norm_num
  have heq : Real.exp (-((m : ℝ) * Real.log 2) * n) =
      ((1 / 2 : ℝ) ^ n) ^ m := by
    calc
      Real.exp (-((m : ℝ) * Real.log 2) * n) =
          Real.exp (((m * n : ℕ) : ℝ) * (-Real.log 2)) := by
            congr 1
            push_cast
            ring_nf
      _ = (Real.exp (-Real.log 2)) ^ (m * n) := Real.exp_nat_mul _ _
      _ = (1 / 2 : ℝ) ^ (m * n) := by rw [hlog]
      _ = ((1 / 2 : ℝ) ^ n) ^ m := by rw [← pow_mul, mul_comm]
  have hqn : (1 / 2 : ℝ) ^ n ≤ 2 * ε := by
    have hpow : (1 / 2 : ℝ) ^ k = ((1 / 2 : ℝ) ^ n) / 2 := by
      rw [← hnk, pow_succ]
      ring_nf
    linarith
  rw [heq]
  calc
    ((1 / 2 : ℝ) ^ n) ^ m ≤ (2 * ε) ^ m :=
      pow_le_pow_left₀ (by positivity) hqn m
    _ = (2 : ℝ) ^ m * ε ^ m := mul_pow 2 ε m

private theorem w2_radius_eq (𝕣 : ℝ) (j : ℕ) :
    𝕣 * (1 / 2 : ℝ) ^ j = 𝕣 / 2 ^ j := by
  rw [one_div_pow]
  ring_nf

/-- MA6 P4: every point of the shell grid has a good dyadic radius with polynomially high
probability. The probability threshold depends only on `d` and `M`. -/
theorem w2_goodScales_shifted {d : ℕ} (hA1 : ShellInputA1 d) (hd : 2 ≤ d)
    {M : ℝ} (hM : 0 < M) :
    ∃ p : ℝ, p < 1 ∧ ∃ K : ℝ,
      ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (h : Ω → DistRd d), IsWholeSpaceLGF h P →
      ∀ E : Rd d → ℝ → Set Ω,
        (∀ z r, 0 < r → AEEventIn P (fieldSigma0 h (ann z (r / 4) (4 * r))) (E z r)) →
        (∀ z r, 0 < r → ENNReal.ofReal p ≤ P (E z r)) →
      ∀ 𝕣 : ℝ, 0 < 𝕣 → ∀ z : Rd d, ∀ ε ∈ Ioo (0 : ℝ) 1,
        P {ω | ∃ w ∈ gridPts (ε ^ 2 * 𝕣 / (10 * d)) ∩
          Metric.ball (0 : Rd d) (𝕣 / ε),
          ∀ k : ℕ, ε ^ 2 * 𝕣 ≤ 𝕣 / 2 ^ k → 𝕣 / 2 ^ k ≤ ε * 𝕣 →
            ω ∉ E (z + w) (𝕣 / 2 ^ k)} ≤ ENNReal.ofReal (K * ε ^ M) := by
  classical
  let t : ℕ := ⌈M⌉₊ + 1
  let m : ℕ := t + 3 * d
  let A : ℝ := m * Real.log 2
  have hm0 : 0 < m := by dsimp [m, t]; omega
  have hA : 0 < A := mul_pos (by exact_mod_cast hm0) (Real.log_pos (by norm_num))
  obtain ⟨p, hp, Hp⟩ := goodScales_finite hA1 hA
  let K : ℝ := (25 * d : ℝ) ^ d * 2 ^ m + (8 : ℝ) ^ M
  refine ⟨p, hp, K, ?_⟩
  intro Ω _ P _ h hh E hE hpE 𝕣 h𝕣 z ε hε
  have hε0 : 0 < ε := hε.1
  have hε1 : ε < 1 := hε.2
  have hεM : 0 < ε ^ M := Real.rpow_pos_of_pos hε0 _
  have hKsmall : 0 ≤ (25 * d : ℝ) ^ d * 2 ^ m := by positivity
  by_cases hε8 : ε < 1 / 8
  · obtain ⟨k, n, hnk, hn, hk, -, hblock⟩ := exists_dyadic_block hε0 hε8
    let s : ℝ := ε ^ 2 * 𝕣 / (10 * d)
    let B : ℝ := 𝕣 / ε
    let N : ℕ := ⌈B / s⌉₊ + 1
    let S : Finset (Rd d) := shellGridBox d N s
    let F : Finset (Rd d) := S.image (fun w => z + w)
    have hdR : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
    have hs : 0 < s := by dsimp [s]; positivity
    have hB : 0 ≤ B := by dsimp [B]; positivity
    have hS : gridPts s ∩ Metric.ball (0 : Rd d) B ⊆ (S : Set (Rd d)) :=
      grid_ball_subset_shellGridBox hs hB
    have hF : ∀ w ∈ gridPts s ∩ Metric.ball (0 : Rd d) B, z + w ∈ F := by
      intro w hw
      exact Finset.mem_image.mpr ⟨w, hS hw, rfl⟩
    let r : ℕ → ℝ := fun i => 𝕣 * (1 / 2 : ℝ) ^ (k + i)
    have hr : ∀ i, 0 < r i := fun i => by dsimp [r]; positivity
    have hratio : ∀ i, r (i + 1) ≤ (1 / 2 : ℝ) * r i := by
      intro i
      dsimp [r]
      have he : k + (i + 1) = (k + i) + 1 := by omega
      rw [he, pow_succ]
      apply le_of_eq
      ring_nf
    have hE' : ∀ w ∈ F, ∀ i,
        AEEventIn P (fieldSigma0 h (ann w ((1 / 4) * r i) (4 * r i))) (E w (r i)) := by
      intro w _ i
      convert hE w (r i) (hr i) using 1
      ring_nf
    have hpE' : ∀ w ∈ F, ∀ i, ENNReal.ofReal p ≤ P (E w (r i)) := by
      intro w _ i
      exact hpE w (r i) (hr i)
    have hfinite := Hp P h hh F r hr hratio E hE' hpE' n hn
    have hsub : {ω | ∃ w ∈ gridPts s ∩ Metric.ball (0 : Rd d) B,
        ∀ j : ℕ, ε ^ 2 * 𝕣 ≤ 𝕣 / 2 ^ j → 𝕣 / 2 ^ j ≤ ε * 𝕣 →
          ω ∉ E (z + w) (𝕣 / 2 ^ j)} ⊆
        {ω | ∃ w ∈ F, ∀ i ∈ Finset.range n, ω ∉ E w (r i)} := by
      intro ω hω
      obtain ⟨w, hw, hbad⟩ := hω
      refine ⟨z + w, hF w hw, ?_⟩
      intro i hi
      have hii : i < n := Finset.mem_range.mp hi
      have hbi := hblock i hii
      have hre : r i = 𝕣 / 2 ^ (k + i) := w2_radius_eq 𝕣 (k + i)
      have hlow : ε ^ 2 * 𝕣 ≤ r i := by
        simpa only [r, mul_comm] using mul_le_mul_of_nonneg_right hbi.1 h𝕣.le
      have hupp : r i ≤ ε * 𝕣 := by
        simpa only [r, mul_comm] using mul_le_mul_of_nonneg_right hbi.2 h𝕣.le
      rw [hre] at hlow hupp ⊢
      exact hbad (k + i) hlow hupp
    have hcount : (F.card : ℝ) * ε ^ (3 * d) ≤ (25 * d : ℝ) ^ d := by
      have hcard : F.card ≤ S.card := Finset.card_image_le
      calc
        (F.card : ℝ) * ε ^ (3 * d) ≤ (S.card : ℝ) * ε ^ (3 * d) := by
          gcongr
        _ ≤ (25 * d : ℝ) ^ d := card_shellGridBox_scaled hd h𝕣 hε0 hε1
    have htM : M ≤ (t : ℝ) := by
      have hceil : M ≤ (⌈M⌉₊ : ℝ) := Nat.le_ceil M
      dsimp [t]
      push_cast
      linarith
    have hpow : ε ^ t ≤ ε ^ M := by
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_ge hε0 hε1.le htM
    have hexp : Real.exp (-A * n) ≤ (2 : ℝ) ^ m * ε ^ m := by
      exact w2_exp_dyadic_block_bound hε0 hnk hk
    have hreal : (F.card : ℝ) * Real.exp (-A * n) ≤
        ((25 * d : ℝ) ^ d * 2 ^ m) * ε ^ M := by
      calc
        (F.card : ℝ) * Real.exp (-A * n) ≤
            (F.card : ℝ) * ((2 : ℝ) ^ m * ε ^ m) :=
          mul_le_mul_of_nonneg_left hexp (by positivity)
        _ = ((F.card : ℝ) * ε ^ (3 * d)) * 2 ^ m * ε ^ t := by
          dsimp [m]
          rw [pow_add]
          ring_nf
        _ ≤ ((25 * d : ℝ) ^ d * 2 ^ m) * ε ^ t := by
          gcongr
        _ ≤ ((25 * d : ℝ) ^ d * 2 ^ m) * ε ^ M :=
          mul_le_mul_of_nonneg_left hpow hKsmall
    have hK : ((25 * d : ℝ) ^ d * 2 ^ m) * ε ^ M ≤ K * ε ^ M := by
      dsimp [K]
      exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) hεM.le
    have hcast : (F.card : ℝ≥0∞) * ENNReal.ofReal (Real.exp (-A * n)) =
        ENNReal.ofReal ((F.card : ℝ) * Real.exp (-A * n)) := by
      rw [ENNReal.ofReal_mul (p := (F.card : ℝ)) (by positivity), ENNReal.ofReal_natCast]
    change P {ω | ∃ w ∈ gridPts s ∩ Metric.ball (0 : Rd d) B,
        ∀ j : ℕ, ε ^ 2 * 𝕣 ≤ 𝕣 / 2 ^ j → 𝕣 / 2 ^ j ≤ ε * 𝕣 →
          ω ∉ E (z + w) (𝕣 / 2 ^ j)} ≤ ENNReal.ofReal (K * ε ^ M)
    calc
      P _ ≤ P {ω | ∃ w ∈ F, ∀ i ∈ Finset.range n, ω ∉ E w (r i)} := measure_mono hsub
      _ ≤ (F.card : ℝ≥0∞) * ENNReal.ofReal (Real.exp (-A * n)) := hfinite
      _ = ENNReal.ofReal ((F.card : ℝ) * Real.exp (-A * n)) := hcast
      _ ≤ ENNReal.ofReal (((25 * d : ℝ) ^ d * 2 ^ m) * ε ^ M) :=
        ENNReal.ofReal_le_ofReal hreal
      _ ≤ ENNReal.ofReal (K * ε ^ M) := ENNReal.ofReal_le_ofReal hK
  · have hε8' : 1 / 8 ≤ ε := le_of_not_gt hε8
    have h8 : 1 ≤ (8 * ε) ^ M :=
      Real.one_le_rpow (by nlinarith) hM.le
    have hlarge : 1 ≤ K * ε ^ M := by
      have heq : (8 * ε) ^ M = (8 : ℝ) ^ M * ε ^ M :=
        Real.mul_rpow (by norm_num) hε0.le
      rw [heq] at h8
      dsimp [K]
      nlinarith [mul_nonneg hKsmall hεM.le]
    calc
      P _ ≤ 1 := by
        exact (measure_mono (Set.subset_univ _)).trans (by simp)
      _ = ENNReal.ofReal 1 := by norm_num
      _ ≤ ENNReal.ofReal (K * ε ^ M) := ENNReal.ofReal_le_ofReal hlarge

/-- Uniform upper-diameter good scales on a translated grid. -/
theorem w2_goodSphere_everywhere (hA1 : ShellInputA1 d) (hd : 2 ≤ d)
    {ξ Q : ℝ} {D : DistRd d → ContMetric d}
    (hD : IsSharpWeakExpMetric d ξ Q D) {M : ℝ} (hM : 0 < M) :
    ∃ C K : ℝ, 0 < C ∧
      ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (h : Ω → DistRd d), IsWholeSpaceLGF h P →
      ∀ 𝕣 : ℝ, 0 < 𝕣 → ∀ z : Rd d, ∀ ε ∈ Ioo (0 : ℝ) 1,
        P {ω | ∃ w ∈ gridPts (ε ^ 2 * 𝕣 / (10 * d)) ∩
          Metric.ball (0 : Rd d) (𝕣 / ε),
          ∀ k : ℕ, ε ^ 2 * 𝕣 ≤ 𝕣 / 2 ^ k → 𝕣 / 2 ^ k ≤ ε * 𝕣 →
            ¬ w2GoodSphere ξ Q D (h ω) C (z + w) (𝕣 / 2 ^ k)} ≤
          ENNReal.ofReal (K * ε ^ M) := by
  obtain ⟨p, hp, K, hGrid⟩ := w2_goodScales_shifted hA1 hd hM
  obtain ⟨C, hC, hPoint⟩ := w2_goodSphere_prob_ge hD (by omega : 2 ≤ d) hp
  refine ⟨C, K, hC, ?_⟩
  intro Ω _ P _ h hh 𝕣 h𝕣 z ε hε
  let E : Rd d → ℝ → Set Ω := fun w r =>
    {ω | w2GoodSphere ξ Q D (h ω) C w r}
  have hE : ∀ w r, 0 < r → AEEventIn P
      (fieldSigma0 h (ann w (r / 4) (4 * r))) (E w r) := by
    intro w r hr
    exact w2GoodSphere_aeEventIn hD (by omega : 2 ≤ d) hh w hr hC.le
  have hpE : ∀ w r, 0 < r → ENNReal.ofReal p ≤ P (E w r) := by
    intro w r hr
    exact hPoint P h hh w r hr
  have hbound := hGrid P h hh E hE hpE 𝕣 h𝕣 z ε hε
  simpa only [E, Set.mem_ofPred_eq] using hbound

end ConformalDimension.Dim2
