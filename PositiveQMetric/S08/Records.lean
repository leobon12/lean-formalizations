import PositiveQMetric.S08.UpperRecordTail
import PositiveQMetric.S08.Cells
import PositiveQMetric.S08.Inputs
import PositiveQMetric.S07.Inputs
import PositiveQMetric.S04.Crossing
import HigherDimLQGMetric.DGZ.FunctionalsLaw
import HigherDimLQGMetric.DGZ.FunctionalsMeas

/-!
# SV-08.4: the simultaneous records and the depth tail (8.3)

Proposition 8.2, (8.3), paper text lines 1692–1701 (PDF pp. 31–32), corrected blueprint SV-08.4.

The success event at depth `m` for the cutoff `N` (with `m < N`) is the finite intersection
* the §3 source good/nice event from depth `m+1` through `N` (levels `[m, N)`; regular split, small
  good and nice bad clusters), with thresholds `2^{-ℓ} b_{N-ℓ}(q)`;
* the **lower records** at the levels `ℓ ∈ [m+1, N)`: every fine shell around a level-`ℓ` cell of the
  working cube is crossed at cost at least `2^{-ℓ} C_{N-ℓ} e^{-εℓ}` by the fine field `F_{ℓ,N}`;
* the **oscillation records** of the sharp field `H_ℓ` on polynomial neighbourhoods at those levels,
  and the **terminal record**: the same for the terminal field `X_N` at scale `N`.

Its failure probability is at most `C exp(-c m²/log(m+2))` for `m ≥ L₀`, uniformly in `N > m`
(`s08Success_tail`). The proof uses no independence between levels: it adds the §3 tail
(`upperRecord_tail`), the inverse crossing tail (5.5) over the `C 2^{dℓ}` cells of each level
(transported to unit scale by the exact fine scaling law of (2.10)), and the oscillation tails (2.14),
and sums over levels. The first successful depth is S04's `firstGoodDepth` over `[L, N-1]`, with `N`
as the failure value (the blueprint's index shift by one, allowed there).
-/

noncomputable section
open Set MeasureTheory ProbabilityTheory HigherDimLFPP HigherDimLFPP.Perc HigherDimLQGMetric.DGZ
open HigherDimLFPP.DGZ (latPt cbox obox)
open scoped ENNReal NNReal

namespace PositiveQMetric

variable {d : ℕ}

/-- The level-`ℓ` cells of the working cube `[-R_w, R_w]^d`. -/
def s08Cells (Rw : ℝ) (ℓ : ℕ) : Finset (Zd d) := boxF 0 (⌈Rw / rscale ℓ⌉₊ + 1)

/-- Every cell containing a point of the working cube is listed. -/
theorem armCellIndex_mem_s08Cells {Rw : ℝ} (ℓ : ℕ) {x : Space d}
    (hx : ∀ i, |x i| ≤ Rw) : armCellIndex ℓ x ∈ s08Cells Rw ℓ := by
  unfold s08Cells
  apply mem_boxF.mpr
  intro i
  simp only [Pi.zero_apply, sub_zero, abs_le]
  have hs := rscale_pos ℓ
  have h := abs_le.mp (hx i)
  have hlo : -Rw / rscale ℓ ≤ x.ofLp i / rscale ℓ := div_le_div_of_nonneg_right h.1 hs.le
  have hhi : x.ofLp i / rscale ℓ ≤ Rw / rscale ℓ := div_le_div_of_nonneg_right h.2 hs.le
  have hc := Nat.le_ceil (Rw / rscale ℓ)
  unfold armCellIndex
  constructor
  · have hf := Int.lt_floor_add_one (x.ofLp i / rscale ℓ)
    have : -((⌈Rw / rscale ℓ⌉₊ : ℝ) + 1) < (⌊x.ofLp i / rscale ℓ⌋ : ℝ) + 1 := by
      rw [neg_div] at hlo; linarith
    have h2 : -((⌈Rw / rscale ℓ⌉₊ : ℤ) + 1) ≤ ⌊x.ofLp i / rscale ℓ⌋ := by
      have : -((⌈Rw / rscale ℓ⌉₊ : ℝ) + 1) - 1 < (⌊x.ofLp i / rscale ℓ⌋ : ℝ) := by linarith
      have h3 : -((⌈Rw / rscale ℓ⌉₊ : ℤ) + 1) - 1 < ⌊x.ofLp i / rscale ℓ⌋ := by exact_mod_cast this
      omega
    exact_mod_cast h2
  · have hf := Int.floor_le (x.ofLp i / rscale ℓ)
    have : (⌊x.ofLp i / rscale ℓ⌋ : ℝ) ≤ (⌈Rw / rscale ℓ⌉₊ : ℝ) + 1 := by linarith
    exact_mod_cast this

theorem card_s08Cells_le (Rw : ℝ) (hRw : 0 ≤ Rw) (ℓ : ℕ) :
    ((s08Cells (d := d) Rw ℓ).card : ℝ) ≤ (2 * Rw + 5) ^ d * (2 : ℝ) ^ (d * ℓ) := by
  unfold s08Cells
  rw [card_boxF]
  push_cast
  have hs : rscale ℓ = ((2 : ℝ) ^ ℓ)⁻¹ := by unfold rscale; rw [inv_pow]
  have hdiv : Rw / rscale ℓ = Rw * (2 : ℝ) ^ ℓ := by rw [hs, div_inv_eq_mul]
  have hc := Nat.ceil_lt_add_one (div_nonneg hRw (rscale_pos ℓ).le)
  rw [hdiv] at hc
  have hp : (1 : ℝ) ≤ (2 : ℝ) ^ ℓ := one_le_pow₀ (by norm_num)
  calc (2 * ((⌈Rw / rscale ℓ⌉₊ : ℝ) + 1) + 1) ^ d ≤ ((2 * Rw + 5) * (2 : ℝ) ^ ℓ) ^ d := by
        apply pow_le_pow_left₀ (by positivity)
        rw [hdiv]
        nlinarith
    _ = (2 * Rw + 5) ^ d * (2 : ℝ) ^ (d * ℓ) := by rw [mul_pow, ← pow_mul, mul_comm ℓ d]

/-- The lower record at level `ℓ` for the cutoff `N`: every fine shell `(R_in s, 2R_in s)` around a
cell corner of the working cube is crossed by the fine field `F_{ℓ,N}` at cost at least
`s · C_{N-ℓ} e^{-εℓ}`, `s = 2^{-ℓ}`. (Vacuous for `ℓ > N`.) -/
def s08LowerRec {Ω : Type*} (F : CutoffPair → Ω → C(Space d, ℝ)) (ξ ε : ℝ) (Cn : ℕ → ℝ)
    (Rin : ℕ) (Rw : ℝ) (N ℓ : ℕ) : Set Ω :=
  ⋂ h : ℓ ≤ N, {ω | ∀ z ∈ s08Cells (d := d) Rw ℓ,
    rscale ℓ * (Cn (N - ℓ) * Real.exp (-(ε * ℓ))) ≤
      acrossDist ξ (F (natCutoffs ℓ N h) ω) (latPt (rscale ℓ) z)
        (2 * Rin * rscale ℓ) (Rin * rscale ℓ)}

/-- The oscillation record of a continuous random field at scale `ℓ` on the working cube. -/
def s08OscRec {Ω : Type*} (G : Ω → C(Space d, ℝ)) (Rw A δ : ℝ) (ℓ : ℕ) : Set Ω :=
  {ω | ∀ x ∈ cbox 0 Rw, ∀ y ∈ cbox 0 Rw, ‖x - y‖ ≤ A * (1 + (ℓ : ℝ)) ^ (2 : ℝ) * rscale ℓ →
    |G ω x - G ω y| ≤ δ * ℓ}

/-- **The success event at depth `m` for the cutoff `N`** (SV-08.4 records). -/
def s08Success {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (ρ : Mollifier d)
    (H X : ℝ≥0 → Ω → C(Space d, ℝ)) (F : CutoffPair → Ω → C(Space d, ℝ)) (ξ q : ℝ)
    (Wplus : Set (Space d)) (ε δ A : ℝ) (Cn : ℕ → ℝ) (Rin : ℕ) (Rw : ℝ) (N m : ℕ) : Set Ω :=
  sourceGoodMeshEvent P ρ H X F ξ q Wplus (m + 1) N ∩
    (⋂ ℓ ∈ Finset.Ico (m + 1) N,
      s08LowerRec F ξ ε Cn Rin Rw N ℓ ∩ s08OscRec (H ℓ) Rw A δ ℓ) ∩
    s08OscRec (X N) Rw A δ N

/-- The law of one fine shell crossing is the law of the unit-shell crossing at cutoff `N-ℓ`. -/
theorem fineShell_crossing_prob {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (ρ : Mollifier d) (H X : ℝ≥0 → Ω → C(Space d, ℝ)) (F : CutoffPair → Ω → C(Space d, ℝ))
    (h210 : ConvolutionDecompositionInput P ρ H X F) (ξ : ℝ) {ℓ N : ℕ} (h : ℓ ≤ N)
    (Rin : ℕ) (z : Zd d) (c : ℝ) :
    P {ω | acrossDist ξ (F (natCutoffs ℓ N h) ω) (latPt (rscale ℓ) z)
        (2 * Rin * rscale ℓ) (Rin * rscale ℓ) < rscale ℓ * c} =
      P {ω | acrossDist ξ (X ((N - ℓ : ℕ) : ℝ≥0) ω) 0 (2 * Rin) Rin < c} := by
  have hs := rscale_pos ℓ
  have hlaw := (h210 (natCutoffs ℓ N h)).2.2 (latPt (rscale ℓ) z)
  have hscale : (dyadicScale ((natCutoffs ℓ N h).1.1)).1 = rscale ℓ := by
    simpa [natCutoffs] using dyadicScale_nat ℓ
  have hsub : (natCutoffs ℓ N h).1.2 - (natCutoffs ℓ N h).1.1 = ((N - ℓ : ℕ) : ℝ≥0) := by
    simp only [natCutoffs]
    exact (Nat.cast_tsub N ℓ).symm
  rw [hscale, hsub] at hlaw
  have hm : Measurable (fun φ : C(Space d, ℝ) => acrossDist ξ φ 0 (2 * Rin) Rin) :=
    measurable_acrossDist_continuousMap ξ 0 _ _
  have heq := (hlaw.comp hm).measure_mem_eq (measurableSet_Iio (a := c))
  have hsets : {ω | acrossDist ξ (F (natCutoffs ℓ N h) ω) (latPt (rscale ℓ) z)
      (2 * Rin * rscale ℓ) (Rin * rscale ℓ) < rscale ℓ * c} =
      (fun ω => acrossDist ξ (fieldPullback (rscale ℓ) (latPt (rscale ℓ) z)
        (F (natCutoffs ℓ N h) ω)) 0 (2 * Rin) Rin) ⁻¹' Iio c := by
    ext ω
    have hsc := acrossDist_smul_add (latPt (rscale ℓ) z) ξ (F (natCutoffs ℓ N h) ω) hs
      (0 : Space d) (2 * Rin) Rin
    simp only [smul_zero, add_zero] at hsc
    simp only [mem_ofPred_eq, mem_preimage, mem_Iio]
    rw [show 2 * (Rin : ℝ) * rscale ℓ = rscale ℓ * (2 * Rin) by ring,
      show (Rin : ℝ) * rscale ℓ = rscale ℓ * Rin by ring, hsc]
    exact mul_lt_mul_iff_right₀ hs
  rw [hsets]
  exact heq

/-- The inverse crossing tail (5.5) in the across-distance form. -/
theorem inverseCrossingTail_across {Ω : Type*} [MeasurableSpace Ω] (hd : 0 < d)
    (μ : Measure Ω) (X : ℕ → Ω → C(Space d, ℝ)) (ξ : ℝ) (Cn : ℕ → ℝ) (hC : ∀ n, 0 < Cn n)
    (htail : S08InverseCrossingTailInput μ X ξ Cn) (Rin : ℕ) (hRin : 0 < Rin) :
    ∃ Cₐ cₐ t₀ : ℝ, 0 < Cₐ ∧ 0 < cₐ ∧ 0 ≤ t₀ ∧ ∀ (n : ℕ) (t : ℝ), t₀ ≤ t →
      μ {ω | acrossDist ξ (X n ω) 0 (2 * Rin) Rin < Real.exp (-t) * Cn n} ≤
        ENNReal.ofReal (Cₐ * Real.exp (-cₐ * t ^ 2 / Real.log (t + 2))) := by
  have hR : (0 : ℝ) < Rin := Nat.cast_pos.mpr hRin
  obtain ⟨Cₐ, cₐ, t₀, hCₐ, hcₐ, ht₀, h⟩ := htail 0 Rin (2 * Rin) hR (by linarith)
  refine ⟨Cₐ, cₐ, t₀, hCₐ, hcₐ, ht₀, fun n t ht => le_trans (measure_mono ?_) (h n t ht)⟩
  intro ω hω
  simp only [mem_ofPred_eq] at hω ⊢
  have heq := closed_crossing_eq_ofReal_acrossDist hd ξ (X n ω).continuous (0 : Space d)
    hR.le (show (Rin : ℝ) < 2 * Rin by linarith)
  rw [closed_crossing_eq_shell ξ (X n ω).continuous 0 (show (Rin : ℝ) < 2 * Rin by linarith)]
    at heq
  rw [heq]
  exact (ENNReal.ofReal_lt_ofReal_iff (mul_pos (Real.exp_pos _) (hC n))).mpr hω

/-- A linear exponential is dominated by any fixed fraction of the (8.3) rate. -/
theorem exp_linear_le_rate {a c : ℝ} (hc : 0 < c) :
    ∃ K : ℝ, 0 < K ∧ ∀ ℓ : ℕ, Real.exp (a * ℓ - c * armDepthRate ℓ) ≤ K := by
  have hs := summable_armDepth_weight (A := a) hc
  have h0 := lt_of_lt_of_le (Real.exp_pos _) (hs.le_tsum 0 (fun n _ => (Real.exp_pos _).le))
  refine ⟨(∑' n, Real.exp (a * n - c * armDepthRate n)) + 1, by linarith, fun ℓ => ?_⟩
  have := hs.le_tsum ℓ (fun n _ => (Real.exp_pos _).le)
  linarith

/-- The fine-shell part of `log(εℓ+2) ≤ log(ℓ+2)` for `ε ≤ 1`. -/
theorem rate_scaled_ge {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) (ℓ : ℕ) :
    ε ^ 2 * armDepthRate ℓ ≤ (ε * ℓ) ^ 2 / Real.log (ε * ℓ + 2) := by
  unfold armDepthRate
  have hℓ : (0 : ℝ) ≤ ℓ := Nat.cast_nonneg ℓ
  have hl1 : 0 < Real.log (ε * ℓ + 2) := Real.log_pos (by nlinarith)
  have hl2 : Real.log (ε * ℓ + 2) ≤ Real.log ((ℓ : ℝ) + 2) :=
    Real.log_le_log (by nlinarith) (by nlinarith)
  rw [mul_pow, mul_div_assoc]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg ε)
  exact div_le_div_of_nonneg_left (sq_nonneg _) hl1 hl2

/-- **Lower record failure at one level.** For `εℓ ≥ t₀` the level-`ℓ` lower record fails with
probability at most `(2R_w+5)^d 2^{dℓ} C_a e^{-c_a ε² ℓ²/log(ℓ+2)}`. -/
theorem s08LowerRec_fail_le {Ω : Type*} [MeasurableSpace Ω] (hd : 0 < d) (P : Measure Ω)
    (ρ : Mollifier d) (H X : ℝ≥0 → Ω → C(Space d, ℝ)) (F : CutoffPair → Ω → C(Space d, ℝ))
    (h210 : ConvolutionDecompositionInput P ρ H X F) (ξ : ℝ) (Cn : ℕ → ℝ) (hC : ∀ n, 0 < Cn n)
    (htail : S08InverseCrossingTailInput P (fun n => X n) ξ Cn) (Rin : ℕ) (hRin : 0 < Rin)
    {Rw : ℝ} (hRw : 0 ≤ Rw) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) :
    ∃ Cₐ cₐ t₀ : ℝ, 0 < Cₐ ∧ 0 < cₐ ∧ 0 ≤ t₀ ∧ ∀ N ℓ : ℕ, t₀ ≤ ε * ℓ →
      P (s08LowerRec (d := d) F ξ ε Cn Rin Rw N ℓ)ᶜ ≤
        ENNReal.ofReal ((2 * Rw + 5) ^ d * Cₐ *
          Real.exp ((d : ℝ) * Real.log 2 * ℓ - cₐ * ε ^ 2 * armDepthRate ℓ)) := by
  obtain ⟨Cₐ, cₐ, t₀, hCₐ, hcₐ, ht₀, hT⟩ :=
    inverseCrossingTail_across hd P (fun n => X n) ξ Cn hC htail Rin hRin
  refine ⟨Cₐ, cₐ, t₀, hCₐ, hcₐ, ht₀, fun N ℓ hℓ => ?_⟩
  by_cases hℓN : ℓ ≤ N
  · have hsub : (s08LowerRec (d := d) F ξ ε Cn Rin Rw N ℓ)ᶜ ⊆
        ⋃ z ∈ s08Cells (d := d) Rw ℓ, {ω | acrossDist ξ (F (natCutoffs ℓ N hℓN) ω)
          (latPt (rscale ℓ) z) (2 * Rin * rscale ℓ) (Rin * rscale ℓ) <
            rscale ℓ * (Real.exp (-(ε * ℓ)) * Cn (N - ℓ))} := by
      intro ω hω
      by_contra hcon
      apply hω
      simp only [s08LowerRec, mem_iInter, mem_ofPred_eq]
      intro h z hz
      by_contra hlt
      apply hcon
      refine mem_iUnion₂.mpr ⟨z, hz, ?_⟩
      simp only [mem_ofPred_eq]
      push Not at hlt
      rw [mul_comm (Real.exp _)]
      exact hlt
    have hcell : ∀ z ∈ s08Cells (d := d) Rw ℓ,
        P {ω | acrossDist ξ (F (natCutoffs ℓ N hℓN) ω) (latPt (rscale ℓ) z)
          (2 * Rin * rscale ℓ) (Rin * rscale ℓ) < rscale ℓ * (Real.exp (-(ε * ℓ)) * Cn (N - ℓ))}
          ≤ ENNReal.ofReal (Cₐ * Real.exp (-cₐ * (ε * ℓ) ^ 2 / Real.log (ε * ℓ + 2))) := by
      intro z _
      rw [fineShell_crossing_prob P ρ H X F h210 ξ hℓN Rin z]
      exact hT (N - ℓ) (ε * ℓ) hℓ
    calc P (s08LowerRec (d := d) F ξ ε Cn Rin Rw N ℓ)ᶜ
        ≤ ∑ z ∈ s08Cells (d := d) Rw ℓ, P {ω | acrossDist ξ (F (natCutoffs ℓ N hℓN) ω)
          (latPt (rscale ℓ) z) (2 * Rin * rscale ℓ) (Rin * rscale ℓ) <
            rscale ℓ * (Real.exp (-(ε * ℓ)) * Cn (N - ℓ))} :=
          (measure_mono hsub).trans (measure_biUnion_finset_le _ _)
      _ ≤ ∑ _z ∈ s08Cells (d := d) Rw ℓ,
          ENNReal.ofReal (Cₐ * Real.exp (-cₐ * (ε * ℓ) ^ 2 / Real.log (ε * ℓ + 2))) :=
          Finset.sum_le_sum hcell
      _ = ENNReal.ofReal ((s08Cells (d := d) Rw ℓ).card *
          (Cₐ * Real.exp (-cₐ * (ε * ℓ) ^ 2 / Real.log (ε * ℓ + 2)))) := by
          rw [Finset.sum_const, nsmul_eq_mul, ENNReal.ofReal_mul (Nat.cast_nonneg _),
            ENNReal.ofReal_natCast]
      _ ≤ _ := by
          apply ENNReal.ofReal_le_ofReal
          have hcard := card_s08Cells_le (d := d) Rw hRw ℓ
          have hrate := rate_scaled_ge hε0 hε1 ℓ
          have hexp : Real.exp (-cₐ * (ε * ℓ) ^ 2 / Real.log (ε * ℓ + 2)) ≤
              Real.exp (-(cₐ * ε ^ 2 * armDepthRate ℓ)) := by
            apply Real.exp_le_exp.mpr
            rw [neg_mul, neg_div, neg_le_neg_iff, mul_div_assoc]
            nlinarith
          have h2 : (2 : ℝ) ^ (d * ℓ) = Real.exp ((d : ℝ) * Real.log 2 * ℓ) := by
            rw [← Real.rpow_natCast, Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
            congr 1; push_cast; ring
          calc ((s08Cells (d := d) Rw ℓ).card : ℝ) *
                (Cₐ * Real.exp (-cₐ * (ε * ℓ) ^ 2 / Real.log (ε * ℓ + 2)))
              ≤ ((2 * Rw + 5) ^ d * (2 : ℝ) ^ (d * ℓ)) *
                (Cₐ * Real.exp (-(cₐ * ε ^ 2 * armDepthRate ℓ))) := by
                gcongr
            _ = _ := by
                rw [h2, sub_eq_add_neg, Real.exp_add]; ring
  · have : (s08LowerRec (d := d) F ξ ε Cn Rin Rw N ℓ) = univ := by
      simp [s08LowerRec, hℓN]
    rw [this, compl_univ, measure_empty]
    exact bot_le

/-- The oscillation-record failure is the event of (2.14). -/
theorem s08OscRec_fail_le {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (G : ℕ → Ω → C(Space d, ℝ))
    (hosc : E21PolynomialOscillationInput P (fun m x ω => G m ω x))
    {Rw A δ : ℝ} (hRw : 0 < Rw) (hA : 0 < A) (hδ : 0 < δ) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∃ m0 : ℕ, ∀ ℓ : ℕ, m0 ≤ ℓ →
      MeasurableSet (s08OscRec (G ℓ) Rw A δ ℓ) ∧
      P (s08OscRec (G ℓ) Rw A δ ℓ)ᶜ ≤ ENNReal.ofReal (C * Real.exp (-c * armDepthRate ℓ)) := by
  obtain ⟨C, c, hC, hc, m0, h⟩ := hosc Rw A 2 hRw hA (by norm_num) δ hδ
  refine ⟨C, c, hC, hc, m0, fun ℓ hℓ => ?_⟩
  obtain ⟨hmeas, hbound⟩ := h ℓ hℓ
  have hcompl : (s08OscRec (G ℓ) Rw A δ ℓ)ᶜ = {ω | ∃ x ∈ cbox 0 Rw, ∃ y ∈ cbox 0 Rw,
      ‖x - y‖ ≤ A * (1 + (ℓ : ℝ)) ^ (2 : ℝ) * rscale ℓ ∧ δ * ℓ < |G ℓ ω x - G ℓ ω y|} := by
    ext ω
    simp only [s08OscRec, mem_compl_iff, mem_ofPred_eq, not_forall, not_le, exists_prop]
  refine ⟨?_, ?_⟩
  · have : MeasurableSet (s08OscRec (G ℓ) Rw A δ ℓ)ᶜ := by rw [hcompl]; exact hmeas
    exact this.of_compl
  · rw [hcompl]
    refine hbound.trans (le_of_eq ?_)
    congr 2
    unfold armDepthRate
    ring

/-- The lower record is measurable when the fine field is a measurable random continuous field. -/
theorem measurableSet_s08LowerRec {Ω : Type*} [MeasurableSpace Ω]
    {F : CutoffPair → Ω → C(Space d, ℝ)} (hFm : ∀ p, Measurable (F p)) (ξ ε : ℝ)
    (Cn : ℕ → ℝ) (Rin : ℕ) (Rw : ℝ) (N ℓ : ℕ) :
    MeasurableSet (s08LowerRec (d := d) F ξ ε Cn Rin Rw N ℓ) := by
  unfold s08LowerRec
  refine MeasurableSet.iInter fun h => ?_
  have heq : {ω | ∀ z ∈ s08Cells (d := d) Rw ℓ,
      rscale ℓ * (Cn (N - ℓ) * Real.exp (-(ε * ℓ))) ≤
        acrossDist ξ (F (natCutoffs ℓ N h) ω) (latPt (rscale ℓ) z)
          (2 * Rin * rscale ℓ) (Rin * rscale ℓ)} =
      ⋂ z ∈ s08Cells (d := d) Rw ℓ, {ω | rscale ℓ * (Cn (N - ℓ) * Real.exp (-(ε * ℓ))) ≤
        acrossDist ξ (F (natCutoffs ℓ N h) ω) (latPt (rscale ℓ) z)
          (2 * Rin * rscale ℓ) (Rin * rscale ℓ)} := by
    ext ω; simp
  rw [heq]
  refine MeasurableSet.biInter (Finset.countable_toSet _) fun z _ => ?_
  exact measurableSet_le measurable_const
    ((measurable_acrossDist_continuousMap ξ _ _ _).comp (hFm _))

theorem exp_neg_rate_anti {c : ℝ} (hc : 0 ≤ c) {m n : ℕ} (hmn : m ≤ n) :
    Real.exp (-c * armDepthRate n) ≤ Real.exp (-c * armDepthRate m) := by
  apply Real.exp_le_exp.mpr
  have := armDepthRate_monotone hmn
  nlinarith

/-- **SV-08.4, (8.3) for the success event.** Under the §3 field inputs, the inverse crossing tail
(5.5) and the oscillation tails (2.14) for the sharp and the terminal fields, there are a quantile
level `q₀ < 1` and, for every `q ∈ (q₀,1)`, constants `C, c > 0` and `L₀` such that the success
event at any depth `m ≥ L₀` fails with probability at most `C exp(-c m²/log(m+2))`, uniformly in the
cutoff `N > m`. No independence between levels is used. -/
theorem s08Success_tail (hd : 3 ≤ d) {Ω : Type} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] {W : WhiteNoiseIndex d → Ω → ℝ}
    (hW : IsWhiteNoise P W) {ρ : Mollifier d}
    {H X : ℝ≥0 → Ω → C(Space d, ℝ)} {F : CutoffPair → Ω → C(Space d, ℝ)}
    (h210 : ConvolutionDecompositionInput P ρ H X F)
    (hsym : ConvolutionSymmetryInput P X) (hX : ∀ t, Measurable (X t))
    {R_K Rρ : ℝ} (hloc : FineRestrictionInput P W F R_K Rρ) (zW : Space d) (RW : ℝ)
    (ξ : ℝ) (Cn : ℕ → ℝ) (hC : ∀ n, 0 < Cn n)
    (htail : S08InverseCrossingTailInput P (fun n => X n) ξ Cn)
    (hoscH : E21PolynomialOscillationInput P (fun m x ω => H m ω x))
    (hoscX : E21PolynomialOscillationInput P (fun m x ω => X m ω x))
    (Rin : ℕ) (hRin : 0 < Rin) {Rw : ℝ} (hRw : 0 < Rw) {ε δ A : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (hδ : 0 < δ) (hA : 0 < A) (hFm : ∀ p, Measurable (F p)) :
    ∃ q₀ : ℝ, 0 < q₀ ∧ q₀ < 1 ∧ ∀ q : ℝ, q₀ < q → q < 1 →
      ∃ C c : ℝ, ∃ L₀ : ℕ, 0 < C ∧ 0 < c ∧ ∀ N m : ℕ, L₀ ≤ m → m < N →
        MeasurableSet (s08Success P ρ H X F ξ q (HigherDimLFPP.DGZ.cbox zW RW) ε δ A Cn Rin Rw
          N m) ∧
        P (s08Success P ρ H X F ξ q (HigherDimLFPP.DGZ.cbox zW RW) ε δ A Cn Rin Rw N m)ᶜ ≤
          ENNReal.ofReal (C * Real.exp (-c * armDepthRate m)) := by
  obtain ⟨q₀, C₁, c₁, hq₀, hq₀1, hC₁, hc₁, hsrc⟩ :=
    upperRecord_tail hd P hW h210 hsym hX hloc zW RW
  refine ⟨q₀, hq₀, hq₀1, fun q hq hq1 => ?_⟩
  obtain ⟨Cₐ, cₐ, t₀, hCₐ, hcₐ, ht₀, hlow⟩ := s08LowerRec_fail_le (by omega) P ρ H X F h210 ξ Cn hC
    htail Rin hRin hRw.le hε0 hε1
  obtain ⟨C₂, c₂, hC₂, hc₂, m₂, hoH⟩ := s08OscRec_fail_le P (fun m => H m) hoscH hRw hA hδ
  obtain ⟨C₃, c₃, hC₃, hc₃, m₃, hoX⟩ := s08OscRec_fail_le P (fun m => X m) hoscX hRw hA hδ
  -- linear growth of the cell count absorbed into half of the lower-record rate
  set cL := cₐ * ε ^ 2 with hcL
  have hcL0 : 0 < cL := by positivity
  obtain ⟨K, hK, hKb⟩ := exp_linear_le_rate (a := (d : ℝ) * Real.log 2) (c := cL / 2) (by positivity)
  set c₄ := min (cL / 2) c₂ with hc₄
  have hc₄0 : 0 < c₄ := lt_min (by positivity) hc₂
  set C₄ := (2 * Rw + 5) ^ d * Cₐ * K + C₂ with hC₄
  have hC₄0 : 0 < C₄ := by positivity
  obtain ⟨K', hK', hsum⟩ := armDepth_exp_tail_le hc₄0
  let c := min c₁ (min (c₄ / 2) c₃)
  have hc : 0 < c := lt_min hc₁ (lt_min (by positivity) hc₃)
  let L₀ : ℕ := max (max m₂ m₃) ⌈t₀ / ε⌉₊
  refine ⟨C₁ + C₄ * K' + C₃, c, L₀, by positivity, hc, fun N m hm hmN => ⟨?_, ?_⟩⟩
  · have hm₂ : m₂ ≤ m := le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hm)
    have hm₃ : m₃ ≤ m := le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hm)
    refine ((hsrc ξ q hq hq1 (m + 1) N (by omega)).1.inter ?_).inter (hoX N (by omega)).1
    refine MeasurableSet.biInter (Finset.countable_toSet _) fun ℓ hℓ => ?_
    have hℓm : m < ℓ := (Finset.mem_Ico.mp hℓ).1
    exact (measurableSet_s08LowerRec hFm ξ ε Cn Rin Rw N ℓ).inter
      (hoH ℓ (by omega)).1
  have hm₂ : m₂ ≤ m := le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hm)
  have hm₃ : m₃ ≤ m := le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hm)
  have hmt : t₀ / ε ≤ m := le_trans (Nat.le_ceil _) (by exact_mod_cast (le_max_right _ _).trans hm)
  -- per-level bound
  have hlevel : ∀ ℓ ∈ Finset.Ico (m + 1) N,
      P (s08LowerRec (d := d) F ξ ε Cn Rin Rw N ℓ ∩ s08OscRec (H ℓ) Rw A δ ℓ)ᶜ ≤
        ENNReal.ofReal (C₄ * Real.exp (-c₄ * armDepthRate ℓ)) := by
    intro ℓ hℓ
    have hℓm : m < ℓ := (Finset.mem_Ico.mp hℓ).1
    have htℓ : t₀ ≤ ε * ℓ := by
      have h1 : t₀ / ε ≤ ℓ := hmt.trans (by exact_mod_cast hℓm.le)
      have := (div_le_iff₀ hε0).mp h1
      linarith
    rw [compl_inter]
    refine (measure_union_le _ _).trans ?_
    have hL := hlow N ℓ htℓ
    have hO := (hoH ℓ (le_trans hm₂ hℓm.le)).2
    have hLb : (2 * Rw + 5) ^ d * Cₐ *
        Real.exp ((d : ℝ) * Real.log 2 * ℓ - cₐ * ε ^ 2 * armDepthRate ℓ) ≤
        (2 * Rw + 5) ^ d * Cₐ * K * Real.exp (-c₄ * armDepthRate ℓ) := by
      have hsplit : Real.exp ((d : ℝ) * Real.log 2 * ℓ - cₐ * ε ^ 2 * armDepthRate ℓ) =
          Real.exp ((d : ℝ) * Real.log 2 * ℓ - cL / 2 * armDepthRate ℓ) *
            Real.exp (-(cL / 2) * armDepthRate ℓ) := by
        rw [← Real.exp_add]; congr 1; rw [hcL]; ring
      have hle4 : Real.exp (-(cL / 2) * armDepthRate ℓ) ≤ Real.exp (-c₄ * armDepthRate ℓ) := by
        apply Real.exp_le_exp.mpr
        have := armDepthRate_nonneg ℓ
        have : c₄ ≤ cL / 2 := min_le_left _ _
        nlinarith
      rw [hsplit]
      have hprod : Real.exp ((d : ℝ) * Real.log 2 * ℓ - cL / 2 * armDepthRate ℓ) *
          Real.exp (-(cL / 2) * armDepthRate ℓ) ≤ K * Real.exp (-c₄ * armDepthRate ℓ) :=
        mul_le_mul (hKb ℓ) hle4 (Real.exp_pos _).le hK.le
      calc (2 * Rw + 5) ^ d * Cₐ * (Real.exp ((d : ℝ) * Real.log 2 * ℓ - cL / 2 * armDepthRate ℓ)
            * Real.exp (-(cL / 2) * armDepthRate ℓ))
          ≤ (2 * Rw + 5) ^ d * Cₐ * (K * Real.exp (-c₄ * armDepthRate ℓ)) :=
            mul_le_mul_of_nonneg_left hprod (by positivity)
        _ = _ := by ring
    have hOb : C₂ * Real.exp (-c₂ * armDepthRate ℓ) ≤ C₂ * Real.exp (-c₄ * armDepthRate ℓ) := by
      have h1 := armDepthRate_nonneg ℓ
      have h2 : c₄ ≤ c₂ := min_le_right _ _
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith)) hC₂.le
    calc P (s08LowerRec (d := d) F ξ ε Cn Rin Rw N ℓ)ᶜ + P (s08OscRec (H ℓ) Rw A δ ℓ)ᶜ
        ≤ ENNReal.ofReal ((2 * Rw + 5) ^ d * Cₐ * K * Real.exp (-c₄ * armDepthRate ℓ)) +
          ENNReal.ofReal (C₂ * Real.exp (-c₄ * armDepthRate ℓ)) :=
          add_le_add (hL.trans (ENNReal.ofReal_le_ofReal hLb)) (hO.trans
            (ENNReal.ofReal_le_ofReal hOb))
      _ = ENNReal.ofReal (C₄ * Real.exp (-c₄ * armDepthRate ℓ)) := by
          rw [← ENNReal.ofReal_add (by positivity) (by positivity), hC₄]
          congr 1; ring
  -- the union bound
  have hsub : (s08Success P ρ H X F ξ q (HigherDimLFPP.DGZ.cbox zW RW) ε δ A Cn Rin Rw N m)ᶜ ⊆
      (sourceGoodMeshEvent P ρ H X F ξ q (HigherDimLFPP.DGZ.cbox zW RW) (m + 1) N)ᶜ ∪
        (⋃ ℓ ∈ Finset.Ico (m + 1) N,
          (s08LowerRec (d := d) F ξ ε Cn Rin Rw N ℓ ∩ s08OscRec (H ℓ) Rw A δ ℓ)ᶜ) ∪
        (s08OscRec (X N) Rw A δ N)ᶜ := by
    intro ω hω
    simp only [s08Success, mem_compl_iff, mem_inter_iff, mem_iInter, not_and_or] at hω
    simp only [mem_union, mem_compl_iff, mem_iUnion, exists_prop]
    rcases hω with (h | h) | h
    · exact Or.inl (Or.inl h)
    · obtain ⟨ℓ, hℓ, h⟩ := not_forall₂.mp h
      exact Or.inl (Or.inr ⟨ℓ, hℓ, h⟩)
    · exact Or.inr h
  have hS := (hsrc ξ q hq hq1 (m + 1) N (by omega)).2
  have hX3 := (hoX N (by omega)).2
  have hsumlev : ∑ ℓ ∈ Finset.Ico (m + 1) N, ENNReal.ofReal (C₄ * Real.exp (-c₄ * armDepthRate ℓ))
      ≤ ENNReal.ofReal (C₄ * (K' * Real.exp (-(c₄ / 2) * armDepthRate m))) := by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun ℓ _ => by positivity), ← Finset.mul_sum]
    apply ENNReal.ofReal_le_ofReal
    apply mul_le_mul_of_nonneg_left _ hC₄0.le
    refine le_trans ?_ (hsum m N)
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro ℓ hℓ
      simp only [Finset.mem_Ico, Finset.mem_Icc] at hℓ ⊢
      omega
    · intro _ _ _; positivity
  calc P (s08Success P ρ H X F ξ q (HigherDimLFPP.DGZ.cbox zW RW) ε δ A Cn Rin Rw N m)ᶜ
      ≤ P (sourceGoodMeshEvent P ρ H X F ξ q (HigherDimLFPP.DGZ.cbox zW RW) (m + 1) N)ᶜ +
        ∑ ℓ ∈ Finset.Ico (m + 1) N,
          P (s08LowerRec (d := d) F ξ ε Cn Rin Rw N ℓ ∩ s08OscRec (H ℓ) Rw A δ ℓ)ᶜ +
        P (s08OscRec (X N) Rw A δ N)ᶜ := by
        refine (measure_mono hsub).trans ?_
        refine (measure_union_le _ _).trans (add_le_add ?_ le_rfl)
        exact (measure_union_le _ _).trans (add_le_add le_rfl (measure_biUnion_finset_le _ _))
    _ ≤ ENNReal.ofReal (C₁ * Real.exp (-c₁ * armDepthRate (m + 1))) +
        ENNReal.ofReal (C₄ * (K' * Real.exp (-(c₄ / 2) * armDepthRate m))) +
        ENNReal.ofReal (C₃ * Real.exp (-c₃ * armDepthRate N)) :=
        add_le_add (add_le_add hS ((Finset.sum_le_sum hlevel).trans hsumlev)) hX3
    _ ≤ ENNReal.ofReal (C₁ * Real.exp (-c * armDepthRate m)) +
        ENNReal.ofReal (C₄ * (K' * Real.exp (-c * armDepthRate m))) +
        ENNReal.ofReal (C₃ * Real.exp (-c * armDepthRate m)) := by
        have hr := armDepthRate_nonneg m
        have hc1 : c ≤ c₁ := min_le_left _ _
        have hc4 : c ≤ c₄ / 2 := (min_le_right _ _).trans (min_le_left _ _)
        have hc3 : c ≤ c₃ := (min_le_right _ _).trans (min_le_right _ _)
        have e1 : Real.exp (-c₁ * armDepthRate (m + 1)) ≤ Real.exp (-c * armDepthRate m) :=
          (exp_neg_rate_anti hc₁.le (Nat.le_succ m)).trans
            (Real.exp_le_exp.mpr (by nlinarith))
        have e4 : Real.exp (-(c₄ / 2) * armDepthRate m) ≤ Real.exp (-c * armDepthRate m) :=
          Real.exp_le_exp.mpr (by nlinarith)
        have e3 : Real.exp (-c₃ * armDepthRate N) ≤ Real.exp (-c * armDepthRate m) :=
          (exp_neg_rate_anti hc₃.le hmN.le).trans (Real.exp_le_exp.mpr (by nlinarith))
        refine add_le_add (add_le_add ?_ ?_) ?_
        · exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left e1 hC₁.le)
        · exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left e4 hK'.le) hC₄0.le)
        · exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left e3 hC₃.le)
    _ = ENNReal.ofReal ((C₁ + C₄ * K' + C₃) * Real.exp (-c * armDepthRate m)) := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity),
          ← ENNReal.ofReal_add (by positivity) (by positivity)]
        congr 1; ring

end PositiveQMetric

#print axioms PositiveQMetric.s08Success_tail
#print axioms PositiveQMetric.s08LowerRec_fail_le
#print axioms PositiveQMetric.s08OscRec_fail_le
