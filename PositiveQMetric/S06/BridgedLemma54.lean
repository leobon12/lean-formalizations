import PositiveQMetric.S06.BridgedI03
import PositiveQMetric.S05.B_SharpLemma54

/-!
# Lemma 5.4 (source form) for the sharp field, with no input (PR-SV-05-B, landed)

PR-SV-05-B's `lemma54_sharp` (`S05/B_SharpLemma54.lean`, fb22088c6) proves Lemma 5.4 in the
source form for the sharp field `sharpX hH` built from F-0's real-indexed sharp versions, with no
input; only the source's parameter choices remain. This file

* fixes those choices for the `4d` slabs of SV-06.12 (`R = 1`, working cube `B̄₂`, cost factor
  `3/2`): `θ = 1/(2·3ᵈ)`, `p₀ = θᴺ/2` with `N = (⌈2(2 + R_K)⌉ + 1)ᵈ` (`R_K` a support radius of
  the kernel), the ambient cube `B₃`, `a₁ = 0`, `κ = 1/4`, `a₂ = 1`, and `C₀` with
  `2^{-C₀} < 1/(100d)`;
* transfers the conclusion to any other continuous version of the sharp field
  (`s06_lemma54Source_congr`: the two versions agree almost surely at every cutoff; the event is
  intersected with a measurable conull set and the low crossing quantiles only depend on the law);
* proves the hypothesis `hsrc` of `s06_proposition62_bridged` (`s06_lemma54Source_sharp`) and
  I03's named input `S05SharpLemma54Input` (`s06_sharpLemma54Input_holds`).
-/

set_option autoImplicit false

noncomputable section

open Set MeasureTheory Filter Topology
open HigherDimLFPP HigherDimLQGMetric.DGZ
open HigherDimLFPP.DGZ (latPt cbox obox)
open scoped ENNReal NNReal

namespace PositiveQMetric

/-- A support radius of the noise kernel. -/
theorem s06_kernel_radius {d : ℕ} (K : NoiseKernel d) :
    ∃ R_K : ℝ, ∀ v : Space d, R_K ≤ ‖v‖ → K.1 v = 0 := by
  obtain ⟨r, hr⟩ := K.2.hasCompactSupport.isCompact.isBounded.subset_closedBall 0
  refine ⟨r + 1, fun v hv => ?_⟩
  by_contra h
  have hv' := hr (subset_tsupport _ (Function.mem_support.mpr h))
  rw [mem_closedBall_zero_iff] at hv'
  linarith

/-- The low crossing quantile only depends on the law of the field. -/
theorem s06_lowCrossingQuantile_congr {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X Y : ℕ → Ω → C(Space d, ℝ)} (hXY : ∀ k, X k =ᵐ[P] Y k) (xi p₀ : ℝ) (R : ℕ) :
    lowCrossingQuantile P X xi p₀ R = lowCrossingQuantile P Y xi p₀ R := by
  funext n
  unfold lowCrossingQuantile
  congr 1
  refine Measure.map_congr ?_
  filter_upwards [hXY n] with ω hω
  rw [hω]

/-- **Transfer of Lemma 5.4 (source form) between almost surely equal versions.** -/
theorem s06_lemma54Source_congr {d : ℕ} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    {X Y : ℕ → Ω → C(Space d, ℝ)} (hXY : ∀ k, X k =ᵐ[P] Y k)
    {xi Qa p₀ : ℝ} {R : ℕ} {RW : ℝ} {i₀ : Fin d} {a b alpha L eps : ℝ}
    (h : S05Lemma54SourceInput P X (fun k x ω => X k ω x) xi Qa p₀ R RW i₀ a b alpha L eps) :
    S05Lemma54SourceInput P Y (fun k x ω => Y k ω x) xi Qa p₀ R RW i₀ a b alpha L eps := by
  obtain ⟨Cmesh, hC, σ, N, hN, delta, hdelta, zeta, hzeta, eta0, heta0, hmain⟩ := h
  refine ⟨Cmesh, hC, σ, N, hN, delta, hdelta, zeta, hzeta, eta0, heta0, ?_⟩
  intro eta he1 he2 pe hpe
  obtain ⟨Mm, hMm⟩ := hmain eta he1 he2 pe hpe
  -- a measurable conull set on which the two versions agree at every cutoff
  set Bad : Set Ω := {ω | ¬ ∀ k, X k ω = Y k ω} with hBad
  have hBad0 : P Bad = 0 := ae_iff.mp (ae_all_iff.mpr hXY)
  set G : Set Ω := (toMeasurable P Bad)ᶜ with hG
  have hGm : MeasurableSet G := (measurableSet_toMeasurable P Bad).compl
  have hGc : P Gᶜ = 0 := by rw [hG, compl_compl, measure_toMeasurable, hBad0]
  have hGgood : ∀ ω ∈ G, ∀ k, X k ω = Y k ω := by
    intro ω hω
    by_contra hne
    exact hω (subset_toMeasurable P Bad hne)
  have hq := s06_lowCrossingQuantile_congr hXY xi p₀ R
  refine ⟨Mm, fun m hm n hmn => ?_⟩
  obtain ⟨E, hEm, hEp, hE⟩ := hMm m hm n hmn
  refine ⟨E ∩ G, hEm.inter hGm, ?_, fun ω hω => ?_⟩
  · rw [measureReal_def, measure_inter_conull hGc, ← measureReal_def]
    exact hEp
  · have hgood := hGgood ω hω.2
    have hω' := hE ω hω.1
    unfold S05Lemma54Good at hω' ⊢
    simp only [hq, hgood] at hω'
    exact hω'

/-- The parameter `θ = 1/(2·3ᵈ)` of Lemma 5.4. -/
theorem s06_theta_count (d : ℕ) :
    (3 : ℝ≥0∞) ^ d * ENNReal.ofReal (1 / (2 * 3 ^ d)) ≤ 2⁻¹ := by
  have h3 : (3 : ℝ≥0∞) ^ d = ENNReal.ofReal ((3 : ℝ) ^ d) := by
    rw [ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_ofNat]
  have hpos : (0 : ℝ) < 3 ^ d := by positivity
  rw [h3, ← ENNReal.ofReal_mul hpos.le]
  have he : (3 : ℝ) ^ d * (1 / (2 * 3 ^ d)) = 2⁻¹ := by
    field_simp
  rw [he, ENNReal.ofReal_inv_of_pos two_pos, ENNReal.ofReal_ofNat]

/-- A cutoff `C₀` with `2^{-C₀} < 1/(100d)`. -/
theorem s06_exists_C0 (d : ℕ) : ∃ C0 : ℕ, (1 : ℝ) * rscale C0 < 1 / (100 * (d : ℝ) + 1) := by
  have hpos : (0 : ℝ) < 1 / (100 * (d : ℝ) + 1) := by positivity
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hpos (by norm_num : (1 / 2 : ℝ) < 1)
  refine ⟨n, ?_⟩
  rw [one_mul, s06_rscale_eq, Real.rpow_neg (by norm_num), Real.rpow_natCast, ← inv_pow,
    ← one_div]
  exact hn

/-- **The hypothesis `hsrc` of `s06_proposition62_bridged`, with no input**: Lemma 5.4 (source
form) for every slab of SV-06.12, every admissible barrier slope and tolerance, at one low
crossing level `p₀`, for any continuous version of the sharp field. -/
theorem s06_lemma54Source_sharp {d : ℕ} (hd : 3 ≤ d) {Ω : Type} [MeasurableSpace Ω]
    (P : Measure Ω) {W : WhiteNoiseIndex d → Ω → ℝ} (hW : IsWhiteNoise P W) (K : NoiseKernel d)
    (H : ℕ → Ω → C(Space d, ℝ))
    (hsharp : ∀ k : ℕ, IsSharpVersion P W K (k : ℝ≥0) (fun x ω => H k ω x)) {ξ : ℝ} (hξ : 0 < ξ) :
    ∃ p₀ : ℝ, 0 < p₀ ∧ p₀ < 1 ∧ ∀ alpha : ℝ, 0 ≤ alpha →
      0 < 1 + ξ * alpha - ξ * annularQ K ξ → ∀ eps : ℝ, 0 < eps →
      ∀ l : Fin d × Bool × Bool, S05Lemma54SourceInput P H (fun k x ω => H k ω x) ξ
        (annularQ K ξ) p₀ 1 2 l.1 (s06SlabLo l.2.1 l.2.2) (s06SlabHi l.2.1 l.2.2) alpha
        (3 / 2) eps := by
  have hP : IsProbabilityMeasure P := hW.isProbabilityMeasure
  choose Hs hHs using fun t : ℝ≥0 => exists_sharpVersion hW K t
  obtain ⟨R_K, hK⟩ := s06_kernel_radius K
  set c : ℝ := 1 / (2 * 3 ^ d) with hc
  have hc0 : 0 < c := by positivity
  have hc1 : c ≤ 1 := by
    rw [hc, div_le_one (by positivity)]
    have : (1 : ℝ) ≤ 3 ^ d := one_le_pow₀ (by norm_num)
    linarith
  set Nn : ℕ := (⌈2 * (2 * ((1 : ℕ) : ℝ) + R_K)⌉₊ + 1) ^ d with hNn
  have hp0 : 0 < c ^ Nn / 2 := by positivity
  have hp1 : c ^ Nn / 2 < 1 := by
    have : c ^ Nn ≤ 1 := pow_le_one₀ hc0.le hc1
    linarith
  have htheta : ENNReal.ofReal c ≤ 1 := ENNReal.ofReal_le_one.mpr hc1
  have hsmall : ENNReal.ofReal (c ^ Nn / 2) ≤ ENNReal.ofReal c ^ Nn := by
    rw [← ENNReal.ofReal_pow hc0.le]
    exact ENNReal.ofReal_le_ofReal (half_le_self (by positivity))
  refine ⟨c ^ Nn / 2, hp0, hp1, fun alpha halpha hβ eps heps l => ?_⟩
  obtain ⟨C0, hC0⟩ := s06_exists_C0 d
  have hd0 : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  have hC0' : (1 : ℝ) * rscale C0 < 1 / (100 * (d : ℝ)) :=
    hC0.trans_le (one_div_le_one_div_of_le (by positivity) (by linarith))
  have hA : cbox (0 : Space d) (1 - 1 / 4) ⊆ obox (0 : Space d) 3 :=
    cbox_subset_obox (by norm_num)
  have hboxsh : cbox (0 : Space d) (2 + (s06SlabHi l.2.1 l.2.2 - s06SlabLo l.2.1 l.2.2) / 2) ⊆
      obox (0 : Space d) 3 := by
    refine cbox_subset_obox ?_
    simp only [s06SlabHi, add_sub_cancel_left]
    norm_num
  have h54 := lemma54_sharp hd P hW K hHs hK hξ (R := 1) one_pos hp0 hp1 htheta
    (s06_theta_count d) hsmall (M := 3) (by norm_num) (a₁ := 0) (κ := 1 / 4) (a₂ := 1) le_rfl
    (by norm_num) (by norm_num) hA (RW := 2) (by norm_num) l.1 (s06SlabLo_lt_hi l.2.1 l.2.2)
    hboxsh hC0' halpha hβ (by norm_num : (0 : ℝ) < 3 / 2) heps
  have hXY : ∀ k, sharpX hHs k =ᵐ[P] H k := by
    intro k
    filter_upwards [sharpVersion_unique K (k : ℝ≥0) (sharpX_isSharpVersion hHs k) (hsharp k)]
      with ω hω
    exact ContinuousMap.ext hω
  exact s06_lemma54Source_congr hXY h54

/-- **I03's named input `S05SharpLemma54Input` holds** (Lemma 5.4 for every dyadic realization). -/
theorem s06_sharpLemma54Input_holds (p : Assembly.Parameters) : S05SharpLemma54Input p := by
  intro K Ω _ P W Y hY
  exact s06_lemma54Source_sharp p.dimension P hY.whiteNoise K (s06SharpOf hY)
    (s06_isSharpVersion_of_dyadic hY) p.ξ.2

end PositiveQMetric

#print axioms PositiveQMetric.s06_kernel_radius
#print axioms PositiveQMetric.s06_lemma54Source_congr
#print axioms PositiveQMetric.s06_lemma54Source_sharp
#print axioms PositiveQMetric.s06_sharpLemma54Input_holds
