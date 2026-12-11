import PositiveQMetric.S08.DepthArithmetic
import PositiveQMetric.S03.SourceProbability

/-!
# SV-08.4: the upper (good/nice) part of the depth tail (8.3) from §3

Proposition 8.2, (8.3), paper text lines 1692–1701 (PDF pp. 31–32): "Apply the successive-level
nice construction, not merely separate good components at each level. Its bad-component bounds ...
imply that the first depth `M ≥ L` from which all these events hold through cutoff `N` satisfies
`P[M > m] ≤ C exp[-c m²/log(m+2)]`."

The §3 source event `sourceGoodMeshEvent … M n` is already simultaneous over all levels
`m ∈ [M-1, n)` (small good and nice bad-clusters of diameter `B(1+m)²` and the regular split), and
`good_mesh_event` (S03) bounds its failure by `C ∑_{m ≥ M-1} 2^{dm} e^{-c(1+m)²}`. Here this Gaussian
tail is shown to be at most `C' exp(-c' M²/log(M+2))`, so the upper/nice records of §8 inherit the
rate of (8.3) with no per-level union bound and no independence between levels. The thresholds of
these labels are the §3 quantiles `2^{-ℓ} b_{N-ℓ}(q)`, compared with `2^{-ℓ} B_{N-ℓ}` by
`pointQuantile_le_envelope` (QuantileMarkov).
-/

noncomputable section
open MeasureTheory Set
open scoped ENNReal NNReal

namespace PositiveQMetric

/-- The §3 Gaussian tail is dominated by the rate of (8.3). -/
theorem sourceMesh_tail_le_depthRate (d : ℕ) {c : ℝ} (hc : 0 < c) :
    ∃ C c' : ℝ, 0 < C ∧ 0 < c' ∧ ∀ M : ℕ,
      (∑' m : ℕ, if M - 1 ≤ m then (2 : ℝ) ^ (d * m) * Real.exp (-c * (1 + (m : ℝ)) ^ 2) else 0)
        ≤ C * Real.exp (-c' * armDepthRate M) := by
  obtain ⟨C₀, hC₀, hgauss⟩ := gaussian_mesh_tail_bound hc ((d : ℝ) * Real.log 2)
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨C₀ * Real.exp (c / 2), c / 4 * Real.log 2, by positivity, by positivity, fun M => ?_⟩
  set j := M - 1
  let f : ℕ → ℝ := fun m => (2 : ℝ) ^ (d * m) * Real.exp (-c * (1 + (m : ℝ)) ^ 2)
  let g : ℕ → ℝ := fun m => if j ≤ m then f m else 0
  have hfle : ∀ m : ℕ, f m ≤ Real.exp ((d : ℝ) * Real.log 2 * (m : ℝ) - c * (m : ℝ) ^ 2) := by
    intro m
    dsimp only [f]
    rw [show (2 : ℝ) ^ (d * m) = Real.exp ((d : ℝ) * Real.log 2 * (m : ℝ)) by
      rw [← Real.rpow_natCast, Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
      congr 1; push_cast; ring, ← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    nlinarith
  have hf0 : ∀ m, 0 ≤ f m := fun m => by dsimp only [f]; positivity
  have hg0 : ∀ m, 0 ≤ g m := fun m => by dsimp only [g]; split_ifs <;> simp [hf0]
  -- summability of the shifted Gaussian series
  have hs0 : Summable (fun m : ℕ => Real.exp ((d : ℝ) * Real.log 2 * (m : ℝ) - c * (m : ℝ) ^ 2)) := by
    have := summable_goodDepth_weight (C := (d : ℝ) * Real.log 2) (by linarith : 0 < c / 2)
    refine Summable.of_nonneg_of_le (fun _ => Real.exp_nonneg _) (fun m => ?_) this
    apply Real.exp_le_exp.mpr
    have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    have hlog : 0 < Real.log ((m : ℝ) + 2) := Real.log_pos (by linarith)
    have hhalf : (1 / 2 : ℝ) ≤ Real.log ((m : ℝ) + 2) := by
      have h := Real.one_sub_inv_le_log_of_pos (by positivity : (0 : ℝ) < (m : ℝ) + 2)
      have h2 : (1 : ℝ) / 2 ≤ 1 - ((m : ℝ) + 2)⁻¹ := by
        rw [inv_eq_one_div, le_sub_iff_add_le, div_add_div _ _ (by norm_num) (by positivity),
          div_le_one (by positivity)]
        nlinarith
      linarith
    have hle : c / 2 * (m : ℝ) ^ 2 / Real.log ((m : ℝ) + 2) ≤ c * (m : ℝ) ^ 2 := by
      rw [div_le_iff₀ hlog]
      have : 0 ≤ c * (m : ℝ) ^ 2 := by positivity
      nlinarith
    nlinarith
  have hsumshift : Summable (fun k : ℕ => Real.exp
      ((d : ℝ) * Real.log 2 * ((k + j : ℕ) : ℝ) - c * ((k + j : ℕ) : ℝ) ^ 2)) :=
    (summable_nat_add_iff j).mpr hs0
  have hgsum : Summable g := by
    refine (summable_nat_add_iff j).mp ?_
    refine Summable.of_nonneg_of_le (fun k => hg0 _) (fun k => ?_) hsumshift
    dsimp only [g]
    rw [if_pos (by omega)]
    exact hfle (k + j)
  rw [← hgsum.sum_add_tsum_nat_add j]
  have hfirst : ∑ i ∈ Finset.range j, g i = 0 :=
    Finset.sum_eq_zero fun i hi => by
      dsimp only [g]; rw [if_neg (by simp at hi; omega)]
  rw [hfirst, zero_add]
  calc ∑' k, g (k + j)
      ≤ ∑' k : ℕ, Real.exp
          ((d : ℝ) * Real.log 2 * ((k + j : ℕ) : ℝ) - c * ((k + j : ℕ) : ℝ) ^ 2) := by
        apply Summable.tsum_le_tsum _ ((summable_nat_add_iff j).mpr hgsum) hsumshift
        intro k
        dsimp only [g]
        rw [if_pos (by omega)]
        exact hfle (k + j)
    _ ≤ C₀ * Real.exp (-(c / 2) * (j : ℝ) ^ 2) := hgauss j
    _ ≤ C₀ * Real.exp (c / 2) * Real.exp (-(c / 4 * Real.log 2) * armDepthRate M) := by
        rw [mul_assoc]
        apply mul_le_mul_of_nonneg_left _ hC₀.le
        rw [← Real.exp_add]
        apply Real.exp_le_exp.mpr
        -- `(M-1)² ≥ M²/2 - 1` and `M² ≥ log 2 · rate(M)`
        have hM : (0 : ℝ) ≤ M := Nat.cast_nonneg M
        have hjM : (M : ℝ) - 1 ≤ (j : ℝ) := by
          have : (M : ℝ) ≤ (j : ℝ) + 1 := by exact_mod_cast (by omega : M ≤ j + 1)
          linarith
        have hj0 : (0 : ℝ) ≤ j := Nat.cast_nonneg j
        have hsq : (M : ℝ) ^ 2 / 2 - 1 ≤ (j : ℝ) ^ 2 := by
          rcases le_or_gt (M : ℝ) 1 with h | h
          · nlinarith
          · nlinarith [mul_self_le_mul_self (by linarith : 0 ≤ (M : ℝ) - 1) hjM,
              sq_nonneg ((M : ℝ) - 2)]
        have hrate : Real.log 2 * armDepthRate M ≤ (M : ℝ) ^ 2 := by
          unfold armDepthRate
          have hl : Real.log 2 ≤ Real.log ((M : ℝ) + 2) :=
            Real.log_le_log (by norm_num) (by linarith)
          have hpos : 0 < Real.log ((M : ℝ) + 2) := lt_of_lt_of_le hlog2 hl
          rw [mul_div_assoc', div_le_iff₀ hpos]
          nlinarith [sq_nonneg (M : ℝ)]
        nlinarith

/-- **SV-08.4, upper/nice records.** Under §3's three field inputs, the simultaneous §3 good/nice
event from depth `M` through cutoff `n` fails with probability at most `C exp(-c M²/log(M+2))`,
uniformly in `n ≥ M` and in the endpoints, for every quantile level above `q₀`. -/
theorem upperRecord_tail {d : ℕ} (hd : 3 ≤ d) {Ω : Type} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] {W : WhiteNoiseIndex d → Ω → ℝ}
    (hW : IsWhiteNoise P W) {ρ : Mollifier d}
    {H X : ℝ≥0 → Ω → C(Space d, ℝ)} {F : CutoffPair → Ω → C(Space d, ℝ)}
    (h210 : ConvolutionDecompositionInput P ρ H X F)
    (hsym : ConvolutionSymmetryInput P X) (hX : ∀ t, Measurable (X t))
    {R_K Rρ : ℝ} (hloc : FineRestrictionInput P W F R_K Rρ) (z : Space d) (R : ℝ) :
    ∃ q₀ C c : ℝ, 0 < q₀ ∧ q₀ < 1 ∧ 0 < C ∧ 0 < c ∧
      ∀ ξ q : ℝ, q₀ < q → q < 1 → ∀ M n : ℕ, M ≤ n →
        MeasurableSet (sourceGoodMeshEvent P ρ H X F ξ q (HigherDimLFPP.DGZ.cbox z R) M n) ∧
        P (sourceGoodMeshEvent P ρ H X F ξ q (HigherDimLFPP.DGZ.cbox z R) M n)ᶜ ≤
          ENNReal.ofReal (C * Real.exp (-c * armDepthRate M)) := by
  obtain ⟨q₀, c, C, B, hq₀, hq₀1, hc, hC, -, hev⟩ :=
    good_mesh_event hd P hW h210 hsym hX hloc z R
  obtain ⟨C', c', hC', hc', htail⟩ := sourceMesh_tail_le_depthRate d hc
  refine ⟨q₀, C * C', c', hq₀, hq₀1, by positivity, hc', fun ξ q hq hq1 M n hMn => ?_⟩
  obtain ⟨hmeas, hbound, -⟩ := hev ξ q hq hq1 M n hMn
  refine ⟨hmeas, ?_⟩
  rw [← ENNReal.ofReal_toReal (measure_ne_top P _)]
  apply ENNReal.ofReal_le_ofReal
  calc _ ≤ _ := hbound
    _ ≤ C * (C' * Real.exp (-c' * armDepthRate M)) :=
        mul_le_mul_of_nonneg_left (htail M) hC.le
    _ = C * C' * Real.exp (-c' * armDepthRate M) := by ring

end PositiveQMetric

#print axioms PositiveQMetric.sourceMesh_tail_le_depthRate
#print axioms PositiveQMetric.upperRecord_tail
