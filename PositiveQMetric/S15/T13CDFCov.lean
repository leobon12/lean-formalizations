import PositiveQMetric.S15.BridgedCentreDense

/-!
# T13-CDF, part 1: decay of the covariances between levels of the centre chain

For the whole-space log-correlated field (exact log covariance,
`IsWholeSpaceLGF.covariance_sphereAvg_sub`) the level variables
`G(t, x, z) = h_{4t}(x) - h_t(z)` (`‖x - z‖ ≤ √d t`) of two levels `t ≥ t'` have
`|Cov(G(t, x, z), G(t', x', z'))| ≤ C (√d + 3) √(t'/t)`, by the transport bound of the field library
(`HigherDimLFPP.transport_logCov_bound`, Lemma 3.1 of the LFPP paper: growth bounds of the sphere
measures at the scales `t`, `t'`, displacement couplings of sizes `(√d + 3) t`, `(√d + 3) t'`).
No geometric condition relates the two pairs of spheres: the fine spheres may pass through the
coarse ones, which is exactly the `d ≥ 4` situation of Lemma 13.14's all-point step.

Consequence (`t13cdf_variance_sum_le`): along a 64-adic chain, every sum of one level variable per
level of a finite set `S` has variance `≤ V · #S`, uniformly.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace PositiveQMetric.S15

open HigherDimLQGMetric

/-- **Covariance decay between two levels** (`d ≥ 2`, any LGF): for `‖x - z‖ ≤ √d t` and
`‖x' - z'‖ ≤ √d t'`, `|Cov(h_{4t}(x) - h_t(z), h_{4t'}(x') - h_{t'}(z'))| ≤ C (√d + 3) √(t'/t)`. -/
theorem t13cdf_abs_cov_le {d : ℕ} (hd : 2 ≤ d) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {h : Ω → DistRd d},
      IsWholeSpaceLGF h P → ∀ (x z x' z' : Space d) (t t' : ℝ), 0 < t → 0 < t' →
      ‖x - z‖ ≤ Real.sqrt d * t → ‖x' - z'‖ ≤ Real.sqrt d * t' →
      |cov[fun ω => sphereAvg (h ω) (4 * t) x - sphereAvg (h ω) t z,
          fun ω => sphereAvg (h ω) (4 * t') x' - sphereAvg (h ω) t' z'; P]| ≤
        C * (Real.sqrt d + 3) * Real.sqrt (t' / t) := by
  obtain ⟨C, hC0, hC⟩ := HigherDimLFPP.transport_logCov_bound d (2 ^ d)
  refine ⟨C, hC0, fun {Ω} _ {P} {h} hh x z x' z' t t' ht ht' hxz hxz' => ?_⟩
  have h4t : 0 < 4 * t := by positivity
  have h4t' : 0 < 4 * t' := by positivity
  have hd1 : 1 ≤ d := by omega
  rw [hh.covariance_sphereAvg_sub hd h4t ht h4t' ht' x z x' z', ← sphLaw_zero, ← sphLaw_zero,
    ← sphLaw_zero, ← sphLaw_zero]
  have := isProbabilityMeasure_sphLaw hd1 (4 * t) x 0
  have := isProbabilityMeasure_sphLaw hd1 t z 0
  have := isProbabilityMeasure_sphLaw hd1 (4 * t') x' 0
  have := isProbabilityMeasure_sphLaw hd1 t' z' 0
  have hB : (0 : ℝ) ≤ 2 ^ d := by positivity
  have g1 : HigherDimLFPP.GrowthBound (sphLaw (4 * t) x 0) (2 ^ d) t :=
    growthBound_mono_scale (growthBound_sphLaw hd h4t x 0) hB ht (by linarith)
  have g2 : HigherDimLFPP.GrowthBound (sphLaw t z 0) (2 ^ d) t := growthBound_sphLaw hd ht z 0
  have g3 : HigherDimLFPP.GrowthBound (sphLaw (4 * t') x' 0) (2 ^ d) t' :=
    growthBound_mono_scale (growthBound_sphLaw hd h4t' x' 0) hB ht' (by linarith)
  have g4 : HigherDimLFPP.GrowthBound (sphLaw t' z' 0) (2 ^ d) t' := growthBound_sphLaw hd ht' z' 0
  have c1 := coupledWithin_sphLaw (4 * t) x 0 t z 0
  have c2 := coupledWithin_sphLaw (4 * t') x' 0 t' z' 0
  have hlog := logPairable_sphLaw hd h4t ht h4t' ht' x z x' z' 0 0 0 0
  have hb := hC _ _ _ _ t t' _ _ ht ht' (by positivity) (by positivity) g1 g2 g3 g4 c1 c2 hlog
  refine hb.trans ?_
  have hu : ‖x - z‖ + |4 * t - t| + |(0 : ℝ) - 0| ≤ (Real.sqrt d + 3) * t := by
    rw [sub_self, abs_zero, add_zero, abs_of_nonneg (by linarith)]
    nlinarith
  have hv : ‖x' - z'‖ + |4 * t' - t'| + |(0 : ℝ) - 0| ≤ (Real.sqrt d + 3) * t' := by
    rw [sub_self, abs_zero, add_zero, abs_of_nonneg (by linarith)]
    nlinarith
  have hs0 : 0 ≤ Real.sqrt d := Real.sqrt_nonneg _
  have hkey : Real.sqrt ((‖x - z‖ + |4 * t - t| + |(0 : ℝ) - 0|) *
      (‖x' - z'‖ + |4 * t' - t'| + |(0 : ℝ) - 0|)) ≤
      (Real.sqrt d + 3) * t * Real.sqrt (t' / t) := by
    have e : (Real.sqrt d + 3) * t * Real.sqrt (t' / t) =
        Real.sqrt (((Real.sqrt d + 3) * t) ^ 2 * (t' / t)) := by
      rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
    rw [e]
    apply Real.sqrt_le_sqrt
    calc (‖x - z‖ + |4 * t - t| + |(0 : ℝ) - 0|) * (‖x' - z'‖ + |4 * t' - t'| + |(0 : ℝ) - 0|)
        ≤ ((Real.sqrt d + 3) * t) * ((Real.sqrt d + 3) * t') :=
          mul_le_mul hu hv (by positivity) (by positivity)
      _ = ((Real.sqrt d + 3) * t) ^ 2 * (t' / t) := by field_simp
  calc C * Real.sqrt ((‖x - z‖ + |4 * t - t| + |(0 : ℝ) - 0|) *
        (‖x' - z'‖ + |4 * t' - t'| + |(0 : ℝ) - 0|)) / t
      ≤ C * ((Real.sqrt d + 3) * t * Real.sqrt (t' / t)) / t := by
        gcongr
    _ = C * (Real.sqrt d + 3) * Real.sqrt (t' / t) := by field_simp

/-- A two-sided geometric sum over a finite set of levels: `∑_{k' ∈ S} 8^{-|k - k'|} ≤ 16/7`. -/
theorem t13cdf_geom_sum_le (S : Finset ℕ) (k : ℕ) :
    ∑ k' ∈ S, (1 / 8 : ℝ) ^ (k - k' + (k' - k)) ≤ 16 / 7 := by
  have hsum : Summable fun m : ℕ => (1 / 8 : ℝ) ^ m :=
    summable_geometric_of_lt_one (by norm_num) (by norm_num)
  have htsum : ∑' m : ℕ, (1 / 8 : ℝ) ^ m = 8 / 7 := by
    rw [tsum_geometric_of_lt_one (by norm_num) (by norm_num)]; norm_num
  rw [← Finset.sum_filter_add_sum_filter_not S (fun k' => k' ≤ k)]
  have h1 : ∑ k' ∈ S.filter (fun k' => k' ≤ k), (1 / 8 : ℝ) ^ (k - k' + (k' - k)) ≤ 8 / 7 := by
    have e : ∀ k' ∈ S.filter (fun k' => k' ≤ k),
        (1 / 8 : ℝ) ^ (k - k' + (k' - k)) = (1 / 8 : ℝ) ^ (k - k') := by
      intro k' hk'
      rw [Finset.mem_filter] at hk'
      rw [Nat.sub_eq_zero_of_le hk'.2, add_zero]
    rw [Finset.sum_congr rfl e, ← Finset.sum_image (f := fun m => (1 / 8 : ℝ) ^ m)
      (g := fun k' => k - k') (fun a ha b hb hab => by
        simp only [Finset.coe_filter, mem_ofPred_eq] at ha hb
        simp only at hab
        omega)]
    rw [← htsum]
    exact hsum.sum_le_tsum _ (fun _ _ => by positivity)
  have h2 : ∑ k' ∈ S.filter (fun k' => ¬ k' ≤ k), (1 / 8 : ℝ) ^ (k - k' + (k' - k)) ≤ 8 / 7 := by
    have e : ∀ k' ∈ S.filter (fun k' => ¬ k' ≤ k),
        (1 / 8 : ℝ) ^ (k - k' + (k' - k)) = (1 / 8 : ℝ) ^ (k' - k) := by
      intro k' hk'
      rw [Finset.mem_filter] at hk'
      rw [Nat.sub_eq_zero_of_le (by omega), zero_add]
    rw [Finset.sum_congr rfl e, ← Finset.sum_image (f := fun m => (1 / 8 : ℝ) ^ m)
      (g := fun k' => k' - k) (fun a ha b hb hab => by
        simp only [Finset.coe_filter, mem_ofPred_eq] at ha hb
        simp only at hab
        omega)]
    rw [← htsum]
    exact hsum.sum_le_tsum _ (fun _ _ => by positivity)
  linarith

/-- **Variance of one level variable per level along a 64-adic chain**: for scales with
`t_{k'} = 64^{-(k'-k)} t_k` (`k ≤ k'`) and sites `‖x - z_k‖ ≤ √d t_k`,
`Var(∑_{k ∈ S} (h_{4t_k}(x) - h_{t_k}(z_k))) ≤ (16/7) C (√d + 3) #S`, with `C` from
`t13cdf_abs_cov_le`. -/
theorem t13cdf_variance_sum_le {d : ℕ} (hd : 2 ≤ d) :
    ∃ V : ℝ, 0 < V ∧ ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {h : Ω → DistRd d},
      IsWholeSpaceLGF h P → ∀ (x : Space d) (t : ℕ → ℝ) (z : ℕ → Space d),
      (∀ k, 0 < t k) → (∀ k k', k ≤ k' → t k' / t k = (1 / 64 : ℝ) ^ (k' - k)) →
      (∀ k, ‖x - z k‖ ≤ Real.sqrt d * t k) → ∀ S : Finset ℕ,
      Var[fun ω => ∑ k ∈ S, (sphereAvg (h ω) (4 * t k) x - sphereAvg (h ω) (t k) (z k)); P] ≤
        V * S.card := by
  obtain ⟨C, hC0, hC⟩ := t13cdf_abs_cov_le hd
  set K : ℝ := C * (Real.sqrt d + 3) with hK
  have hK0 : 0 ≤ K := mul_nonneg hC0 (by positivity)
  refine ⟨16 / 7 * K + 1, by positivity, fun {Ω} _ {P} {h} hh x t z ht hrat hz S => ?_⟩
  set G : ℕ → Ω → ℝ := fun k ω => sphereAvg (h ω) (4 * t k) x - sphereAvg (h ω) (t k) (z k)
    with hG
  have hmem : ∀ k, MemLp (G k) 2 P := fun k =>
    (hh.hasGaussianLaw_sphereAvg_sub hd (by linarith [ht k]) (ht k) x (z k)).1.memLp_two
  have hP : IsProbabilityMeasure P := hh.gaussian.isProbabilityMeasure
  have e : (fun ω => ∑ k ∈ S, G k ω) = ∑ k ∈ S, G k := by
    funext ω; simp [Finset.sum_apply]
  have hcov : ∀ k k', |cov[G k, G k'; P]| ≤ K * (1 / 8 : ℝ) ^ (k - k' + (k' - k)) := by
    have hle : ∀ k k', k ≤ k' → |cov[G k, G k'; P]| ≤ K * (1 / 8 : ℝ) ^ (k - k' + (k' - k)) := by
      intro k k' hkk
      have h1 := hC hh x (z k) x (z k') (t k) (t k') (ht k) (ht k') (hz k) (hz k')
      refine h1.trans (le_of_eq ?_)
      rw [hrat k k' hkk, Nat.sub_eq_zero_of_le hkk, zero_add, hK]
      congr 1
      rw [show (1 / 64 : ℝ) = (1 / 8) ^ 2 by norm_num, ← pow_mul, mul_comm 2,
        pow_mul, Real.sqrt_sq (by positivity)]
    intro k k'
    rcases le_total k k' with hkk | hkk
    · exact hle k k' hkk
    · rw [covariance_comm, add_comm]
      exact hle k' k hkk
  show Var[fun ω => ∑ k ∈ S, G k ω; P] ≤ _
  rw [e, variance_sum' (fun k _ => hmem k)]
  calc ∑ k ∈ S, ∑ k' ∈ S, cov[G k, G k'; P]
      ≤ ∑ k ∈ S, ∑ k' ∈ S, K * (1 / 8 : ℝ) ^ (k - k' + (k' - k)) :=
        Finset.sum_le_sum fun k _ => Finset.sum_le_sum fun k' _ =>
          (le_abs_self _).trans (hcov k k')
    _ ≤ ∑ _k ∈ S, (16 / 7 * K + 1) := by
        refine Finset.sum_le_sum fun k _ => ?_
        rw [← Finset.mul_sum]
        have := mul_le_mul_of_nonneg_left (t13cdf_geom_sum_le S k) hK0
        linarith
    _ = (16 / 7 * K + 1) * S.card := by
        rw [Finset.sum_const, nsmul_eq_mul, mul_comm]

end PositiveQMetric.S15
