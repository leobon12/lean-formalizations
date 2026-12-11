import PositiveQMetric.S07.LargeGap
import LQGMetric.Papers.DDDF.FieldOscExp

/-!
# SV-10.1: fixed deletion comparison for the low crossing quantile

Paper, proof of Lemma 10.1, text lines 1989–1997 (PDF p. 37); blueprint step
SV-10.1: with the once-chosen large `k₀` and small `p₀`,
`c_{n-k₀} ≤ K_del c_n` for every `n ≥ k₀`, where `c_n` is the lower
`p₀`-quantile of the crossing of the reference shell `B_{2R} \ B_R`,
`R = 4·2^{k₀}`. No positive exponent is used.

The proof is the first-exit/bad-chain argument at the fixed depth `k₀`, run
through the already proved §7 machinery (convolution model):
* the fine shells at depth `k₀` have radius `R 2^{-k₀}` (= 4 for the paper's
  `R`), an order-one mesh, and the Peierls error of
  `S07.fineShell_good_event`, `(2·4·2^{k₀}+1)^d 2^{-(k₀+1)²}`, does not depend
  on `R`; the low level `p₀` is chosen once by the counting condition with the
  `R`-free exponent `(⌈2(5+R_K+R_ρ)⌉+1)^d`, valid for every `R ≥ 1`;
* on the good event, `S07.crossing_lower_of_shellLabels` (the deterministic
  first-exit erasure, SV-07.3, from Lemma 4.3) bounds every full crossing below
  by `c_{n-k₀}` times the coarse crossing at depth `k₀` and an oscillation loss;
* at the fixed depth `k₀` the coarse supremum on the working cube and the coarse
  crossing are fixed random variables: their quantiles give a finite
  oscillation bound and a positive crossing floor, each failing with probability
  at most `p₀/8` (the "coarse infimum bounded below by a deterministic constant
  except with probability `p₀/4`" of the paper);
* a strict probability margin `p₀/2 < p₀` gives the quantile comparison
  without any atomlessness.
The order "`p₀` first, then `k₀` large" is the order forced by the counting
condition of `fineShell_good_event`; the paper's "choose `k₀` first so that the
exponent exceeds one, then `p₀` small" yields the same pair of global choices.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open HigherDimLFPP
open HigherDimLFPP.DGZ (cbox latPt)
open HigherDimLQGMetric.DGZ
open scoped ENNReal NNReal

namespace PositiveQMetric

open S07

variable {d : ℕ} {Ω : Type}

/-- The counting condition of `fineShell_good_event` at any shell radius
`R ≥ 1` follows from the `R`-free one. -/
theorem s10_pSmall_of_R {RK Rρ R : ℝ} (hRK : 0 ≤ RK) (hRρ : 0 ≤ Rρ) (hR : 1 ≤ R)
    {p θ : ℝ≥0∞} (hθ1 : θ ≤ 1) (hpSmall : 7^d*p ≤ θ^((⌈2*(5+RK+Rρ)⌉₊+1)^d)) :
    7^d*p ≤ θ^((⌈2*(5*R+RK+Rρ)/R⌉₊+1)^d) := by
  refine hpSmall.trans (pow_le_pow_right_of_le_one' hθ1 ?_)
  apply Nat.pow_le_pow_left
  apply Nat.add_le_add_right
  apply Nat.ceil_mono
  have hRpos : 0 < R := by linarith
  rw [mul_div_assoc]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  rw [div_le_iff₀ hRpos]
  nlinarith

/-- **SV-10.1** (convolution model). -/
theorem s10_fixed_deletion [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {W : WhiteNoiseIndex d → Ω → ℝ}
    (hW : IsWhiteNoise P W) (hd : 0 < d) {ρ : Mollifier d}
    {H X : ℝ≥0 → Ω → C(Space d, ℝ)} {F : CutoffPair → Ω → C(Space d, ℝ)}
    (h210 : ConvolutionDecompositionInput P ρ H X F) {RK Rρ : ℝ}
    (hRestrict : FineRestrictionInput P W F RK Rρ) (hRK : 0 ≤ RK) (hRρ : 0 < Rρ)
    (hSupport : ∀ z, Rρ ≤ ‖z‖ → ρ.1 z = 0)
    (hErase : S04WeightedErasureInput d) {ξ : ℝ} (hξ : 0 < ξ)
    {p θ : ℝ≥0∞} (hp0 : 0 < p) (hp1 : p < 1) (hθ1 : θ ≤ 1)
    (hpSmall : 7^d*p ≤ θ^((⌈2*(5+RK+Rρ)⌉₊+1)^d))
    (hθ : (3 : ℝ≥0∞)^d*θ ≤ 2⁻¹)
    (hXm : ∀ n : ℕ, ∀ x, Measurable (fun ω => X n ω x))
    (hHm : ∀ n : ℕ, ∀ x, Measurable (fun ω => H n ω x))
    (hFm : ∀ q : CutoffPair, ∀ x, Measurable (fun ω => F q ω x)) :
    ∃ k₁ : ℕ, ∀ k₀ : ℕ, k₁ ≤ k₀ → ∀ R : ℝ, 1 ≤ R → ∃ Kdel : ℝ, 0 < Kdel ∧ ∀ s : ℕ,
      LQGMetric.lowerQuantile (P.map (fun ω => shellCrossing ξ R (X s ω))) p ≤
        Kdel * LQGMetric.lowerQuantile
          (P.map (fun ω => shellCrossing ξ R (X ((s+k₀ : ℕ) : ℝ≥0) ω))) p := by
  have hpR : 0 < p.toReal := ENNReal.toReal_pos hp0.ne' (hp1.trans ENNReal.one_lt_top).ne
  have hpne : p ≠ ⊤ := (hp1.trans ENNReal.one_lt_top).ne
  -- the depth threshold: Peierls error and the order-one mesh condition
  have hgeo := eventually_largeGap_geometry (d := d) (R := 1) one_pos one_pos
  have hpeier := eventually_peierls_largeGap_le (d := d)
  have hexp : ∀ᶠ m : ℕ in atTop, Real.exp (-(m : ℝ)) ≤ p.toReal / 4 := by
    have h := Real.tendsto_exp_neg_atTop_nhds_zero.comp tendsto_natCast_atTop_atTop
    exact h.eventually (ge_mem_nhds (by positivity))
  obtain ⟨k₁, hk₁⟩ := eventually_atTop.mp ((hgeo.and hpeier).and
    (hexp.and (eventually_ge_atTop 1)))
  refine ⟨k₁, fun m hm R hR => ?_⟩
  obtain ⟨⟨⟨hmesh1, -⟩, hpeim⟩, hexpm, hm1⟩ := hk₁ m hm
  have hRpos : 0 < R := by linarith
  have hmesh : 6*((largeGapClusterSize d m : ℝ)+1)*(R*rscale m) < R := by
    have h := mul_lt_mul_of_pos_left hmesh1 hRpos
    nlinarith
  have hmpos : (0 : ℝ) < m := by exact_mod_cast hm1
  set c : ℕ → ℝ := fun n => LQGMetric.lowerQuantile
    (P.map (fun ω => shellCrossing ξ R (X n ω))) p with hcdef
  have hc : ∀ n, 0 < c n := fun n => HigherDimLFPP.Conc.lowerQuantile_map_pos
    (measurable_acrossDist (fun ω => (X n ω).continuous) (hXm n) ξ 0 (2*R) R).aemeasurable
    (ae_of_all _ fun ω => acrossDist_pos hd (X n ω).continuous hRpos.le (by linarith)) hp0 hp1
  -- the coarse supremum on the working cube, at the fixed depth `m`
  set T : Set (Space d) := cbox (0 : Space d) (2*R+Rρ) with hT
  have hTc : IsCompact T := isCompact_cbox _ _
  have hTne : T.Nonempty := ⟨0, fun i => by simp only [PiLp.zero_apply, sub_zero, abs_zero]; positivity⟩
  have : CompactSpace T := isCompact_iff_compactSpace.mp hTc
  have : Nonempty T := hTne.to_subtype
  set Sup : Ω → ℝ := fun ω => ⨆ x : T, |H m ω x| with hSup
  have hSupm : Measurable Sup := LQGMetric.DDDF.measurable_iSup_of_continuous
    (X := fun (x : T) ω => |H m ω x|)
    (fun ω => ((H m ω).continuous.comp continuous_subtype_val).abs) (fun x => (hHm m x).abs)
  have hSupbd : ∀ ω, ∀ x ∈ T, |H m ω x| ≤ Sup ω := by
    intro ω x hx
    have hbdd : BddAbove (Set.range fun y : T => |H m ω y|) :=
      (isCompact_range ((H m ω).continuous.comp continuous_subtype_val).abs).bddAbove
    exact le_ciSup hbdd ⟨x, hx⟩
  set pr := p.toReal with hprdef
  have hpr1 : pr < 1 := by
    have := ENNReal.toReal_mono ENNReal.one_ne_top hp1.le
    have h2 : pr ≠ 1 := fun h => by
      have : p = 1 := by rw [← ENNReal.ofReal_toReal hpne, ← hprdef, h, ENNReal.ofReal_one]
      exact hp1.ne this
    simp only [ENNReal.toReal_one] at this
    exact lt_of_le_of_ne this h2
  have hpofr : p = ENNReal.ofReal pr := (ENNReal.ofReal_toReal hpne).symm
  -- the oscillation level, from the `1 - p/8` quantile of the supremum
  have hl1 : (0 : ℝ≥0∞) < ENNReal.ofReal (1 - pr / 8) := ENNReal.ofReal_pos.mpr (by linarith)
  have hl1' : ENNReal.ofReal (1 - pr / 8) < 1 := ENNReal.ofReal_lt_one.mpr (by linarith)
  set Mq := LQGMetric.lowerQuantile (P.map Sup) (ENNReal.ofReal (1 - pr / 8)) with hMq
  have hSupT : P {ω | Mq < Sup ω} ≤ ENNReal.ofReal (pr / 8) := by
    have h := (LQGMetric.le_measure_Iic_iff_lowerQuantile_le (μ := P.map Sup) hl1 hl1').2 le_rfl
    rw [Measure.map_apply hSupm measurableSet_Iic] at h
    have hcompl : {ω | Mq < Sup ω} = (Sup ⁻¹' Iic Mq)ᶜ := by
      ext ω; simp only [mem_ofPred_eq, mem_compl_iff, mem_preimage, mem_Iic, not_le]
    rw [hcompl, prob_compl_eq_one_sub (hSupm measurableSet_Iic)]
    calc 1 - P (Sup ⁻¹' Iic Mq) ≤ 1 - ENNReal.ofReal (1 - pr / 8) := tsub_le_tsub_left h 1
      _ = ENNReal.ofReal (pr / 8) := by
        rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ (by linarith)]; congr 1; ring
  set t := (2 * |Mq| + 1) / m with htdef
  have ht : 0 < t := by positivity
  have htm : t * m = 2 * |Mq| + 1 := by rw [htdef]; field_simp
  -- the positive coarse crossing floor, from the `p/8` quantile
  have hHc : Measurable (fun ω => shellCrossing ξ R (H m ω)) :=
    measurable_acrossDist (fun ω => (H m ω).continuous) (hHm m) ξ 0 (2*R) R
  have hl2 : (0 : ℝ≥0∞) < ENNReal.ofReal (pr / 8) := ENNReal.ofReal_pos.mpr (by positivity)
  have hl2' : ENNReal.ofReal (pr / 8) < 1 := ENNReal.ofReal_lt_one.mpr (by linarith)
  set τ := LQGMetric.lowerQuantile (P.map fun ω => shellCrossing ξ R (H m ω))
    (ENNReal.ofReal (pr / 8)) with hτdef
  have hτ : 0 < τ := HigherDimLFPP.Conc.lowerQuantile_map_pos hHc.aemeasurable
    (ae_of_all _ fun ω => acrossDist_pos hd (H m ω).continuous hRpos.le (by linarith)) hl2 hl2'
  have hτP : P {ω | shellCrossing ξ R (H m ω) < τ} ≤ ENNReal.ofReal (pr / 8) :=
    measure_lt_lowerQuantile_le P hHc hl2 hl2'
  -- the deletion constant
  set den := 12*Real.sqrt d*R*((largeGapClusterSize d m : ℝ)+1) with hden
  have hdenpos : 0 < den := by
    have hd' : (0 : ℝ) < d := by exact_mod_cast hd
    rw [hden]; positivity
  set κ := τ * Real.exp (-3*ξ*t*m) / den with hκ
  have hκpos : 0 < κ := by rw [hκ]; positivity
  refine ⟨κ⁻¹, inv_pos.mpr hκpos, fun s => ?_⟩
  rw [le_inv_mul_iff₀ hκpos]
  obtain ⟨G, hGm, hGprob, hGgood⟩ := fineShell_good_event hW h210 hRestrict ξ hRpos
    (by positivity) hp0 hp1 hθ1 (s10_pSmall_of_R hRK hRρ.le hR hθ1 hpSmall) hθ hXm hFm s m
  have hsplit := fine_convolution_split h210 (Nat.le_add_left m s)
  obtain ⟨Bn, hBsub, hBm, hBzero⟩ := exists_measurable_superset_of_null (ae_iff.mp hsplit)
  apply threshold_le_lowerQuantile P (measurable_acrossDist
    (fun ω => (X ((s+m : ℕ) : ℝ≥0) ω).continuous) (hXm (s+m)) ξ 0 (2*R) R) hp0 hp1
  have hsub : {ω | shellCrossing ξ R (X ((s+m : ℕ) : ℝ≥0) ω) < κ * c s} ⊆
      ((Gᶜ ∪ {ω | Mq < Sup ω}) ∪ Bn) ∪ {ω | shellCrossing ξ R (H m ω) < τ} := by
    intro ω hω
    by_contra hnot
    simp only [mem_union, mem_compl_iff, not_or, not_not, mem_ofPred_eq, not_lt] at hnot hω
    obtain ⟨⟨⟨hωG, hωS⟩, hωB⟩, hωτ⟩ := hnot
    have hosc : ∀ x ∈ cbox (0 : Space d) (2*R+Rρ), ∀ y ∈ cbox 0 (2*R+Rρ),
        |H m ω x - H m ω y| ≤ t*m := by
      intro x hx y hy
      have h1 := hSupbd ω x hx
      have h2 := hSupbd ω y hy
      have h3 := le_abs_self Mq
      calc |H m ω x - H m ω y| ≤ |H m ω x| + |H m ω y| := abs_sub _ _
        _ ≤ t * m := by rw [htm]; linarith
    have hregular : ∀ x, X ((s+m : ℕ) : ℝ≥0) ω x =
        coarseConvolution ρ (fun u => H u ω) m ((s+m : ℕ) : ℝ≥0) x + convolutionFine F s m x ω := by
      by_contra h
      apply hωB
      apply hBsub
      simpa only [mem_ofPred_eq, convolutionFine] using h
    have hgood : ShellLabelsAndCoarseBounds ξ R c H X F s m t ω := by
      refine ⟨hGgood ω hωG, ?_, ?_⟩
      · intro x hx y hy _
        exact hosc x (fun i => (hx i).trans (by linarith)) y (fun i => (hy i).trans (by linarith))
      · intro x hx
        have hmoll := mollified_ofCont_deviation_le ρ (dyadicScale ((s+m : ℕ) : ℝ≥0)) (H m ω) x
          (b := t*m) (fun y hy => ?_)
        · rw [hregular]
          simpa only [coarseConvolution, sub_add_sub_cancel, add_sub_add_right_eq_sub, abs_sub_comm]
            using hmoll
        · have hdist := norm_sub_lt_of_mollifierTest_ne_zero ρ (dyadicScale ((s+m : ℕ) : ℝ≥0))
            hSupport hy
          have hscale : (dyadicScale ((s+m : ℕ) : ℝ≥0)).1 ≤ rscale m := by
            rw [dyadicScale_nat]
            exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.le_add_left m s)
          have hdist' : ‖x-y‖ ≤ Rρ*rscale m := hdist.le.trans
            (mul_le_mul_of_nonneg_left hscale hRρ.le)
          have hx' : x ∈ cbox (0 : Space d) (2*R+Rρ) := fun i => (hx i).trans (by linarith)
          have hy' : y ∈ cbox (0 : Space d) (2*R+Rρ) := by
            intro i
            have hi := HigherDimLFPP.DGZ.abs_apply_le_norm (x-y) i
            rw [PiLp.sub_apply] at hi
            have hxi := hx i
            simp only [PiLp.zero_apply, sub_zero] at hxi ⊢
            have hr1 : rscale m ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
            have hi' : |y i-x i| ≤ Rρ := by
              rw [abs_sub_comm]
              exact hi.trans (hdist'.trans (mul_le_of_le_one_right hRρ.le hr1))
            have := abs_sub_abs_le_abs_sub (y i) (x i)
            linarith
          rw [abs_sub_comm]
          exact hosc x hx' y hy'
    have hlow := crossing_lower_of_shellLabels hErase hd hξ hRpos hc ht.le hgood hmesh
    have hcs := (hc s).le
    have hkey : κ * c s ≤ shellCrossing ξ R (X ((s+m : ℕ) : ℝ≥0) ω) := by
      calc κ * c s = c s / den * Real.exp (-3*ξ*t*m) * τ := by rw [hκ]; ring
        _ ≤ c s / den * Real.exp (-3*ξ*t*m) * shellCrossing ξ R (H m ω) := by
          apply mul_le_mul_of_nonneg_left hωτ; positivity
        _ ≤ _ := hlow
    linarith
  have hGc : P Gᶜ ≤ ENNReal.ofReal (pr / 4) :=
    hGprob.trans (hpeim.trans (ENNReal.ofReal_le_ofReal hexpm))
  calc P {ω | shellCrossing ξ R (X ((s+m : ℕ) : ℝ≥0) ω) < κ * c s}
      ≤ P (((Gᶜ ∪ {ω | Mq < Sup ω}) ∪ Bn) ∪ {ω | shellCrossing ξ R (H m ω) < τ}) :=
        measure_mono hsub
    _ ≤ P Gᶜ + P {ω | Mq < Sup ω} + P Bn + P {ω | shellCrossing ξ R (H m ω) < τ} := by
        refine (measure_union_le _ _).trans ?_
        gcongr
        refine (measure_union_le _ _).trans ?_
        gcongr
        exact measure_union_le _ _
    _ ≤ ENNReal.ofReal (pr / 4) + ENNReal.ofReal (pr / 8) + 0 + ENNReal.ofReal (pr / 8) := by
        gcongr
        exact hBzero.le
    _ = ENNReal.ofReal (pr / 2) := by
        rw [add_zero, ← ENNReal.ofReal_add (by positivity) (by positivity),
          ← ENNReal.ofReal_add (by positivity) (by positivity)]
        congr 1; ring
    _ < p := by
        rw [hpofr]
        exact (ENNReal.ofReal_lt_ofReal_iff hpR).mpr (by linarith)

end PositiveQMetric

#print axioms PositiveQMetric.s10_pSmall_of_R
#print axioms PositiveQMetric.s10_fixed_deletion
