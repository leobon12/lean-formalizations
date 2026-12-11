import PositiveQMetric.S10.OrderedPeierls
import PositiveQMetric.S10.FixedDeletion

/-!
# SV-10.1 in the paper's order: the depth `k₀` first, then the crossing level `p₀`

Packet PR-SV-10 (round 3), repair of PR-SV-10-B2's finding F1. Paper text lines 1181–1185 ("Fix a
sufficiently large integer `k₀` … `p₀` is small enough for every finite-range bad-site estimate")
and 1991–1997; blueprint SV-10.1 ("Choose `k₀` first so that the exponent exceeds one, then `p₀`
sufficiently small to make this at most `p₀/4`").

`s10_fixed_deletion` (`FixedDeletion.lean`, kept unchanged) chooses its depth `k₁` after the
level `p`, because the landed Peierls bound weakens the bad-chain probability to `2^{-(m+1)²}`.
§5's Lemma 5.2 at the shell radius `R ≥ 2^{k₁}` then needs `p ≤ θ^{(cR)^d}`, which is
incompatible (F1). Here the bad-chain bound keeps its power of `θ` (`OrderedPeierls.lean`),
and `θ` is chosen from `p` as `θ = (7^d p)^{1/N₀}` with `N₀ = (⌈2(5+R_K+R_ρ)⌉+1)^d` (the
counting condition holds with equality). Then the error `(8·2^m+1)^d (3^dθ)^{(m+1)²} θ` is at most
`C_m p²` once `(m+1)² + 1 ≥ 2N₀`, a condition on `m` alone:

* `s10o_fineShell_good_event`: §7's `fineShell_good_event` with the explicit error;
* `s10o_small_error`: the arithmetic (for each `m` with `(m+1)²+1 ≥ 2N₀` there is `p̄ > 0`
  making the error at most `p/4` for every `p ≤ p̄`);
* `s10o_fixed_deletion`: **SV-10.1 with `∃ k₁, ∀ k₀ ≥ k₁, ∃ p̄ > 0, ∀ p ≤ p̄, ∀ R ≥ 1,
  ∃ K_del, c_s ≤ K_del c_{s+k₀}`**, from the same inputs as `s10_fixed_deletion` minus `(p, θ)`.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open HigherDimLFPP HigherDimLFPP.Perc
open HigherDimLFPP.DGZ (cbox latPt)
open HigherDimLQGMetric.DGZ
open scoped ENNReal NNReal

namespace PositiveQMetric

open S07

variable {d : ℕ} {Ω : Type}

/-- **§7's fine-shell good event with the explicit error** `(8·2^m+1)^d (3^dθ)^{(m+1)²} θ`. -/
theorem s10o_fineShell_good_event [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {W : WhiteNoiseIndex d → Ω → ℝ}
    (hW : IsWhiteNoise P W) {ρ : Mollifier d}
    {H X : ℝ≥0 → Ω → C(Space d, ℝ)} {F : CutoffPair → Ω → C(Space d, ℝ)}
    (h210 : ConvolutionDecompositionInput P ρ H X F) {RK Rρ : ℝ}
    (hRestrict : FineRestrictionInput P W F RK Rρ)
    (ξ : ℝ) {R : ℝ} (hR : 0 < R) (hA : 0 ≤ 5*R+RK+Rρ)
    {p θ : ℝ≥0∞} (hp0 : 0 < p) (hp1 : p < 1) (hθ1 : θ ≤ 1)
    (hpSmall : 7^d*p ≤ θ^((⌈2*(5*R+RK+Rρ)/R⌉₊+1)^d))
    (hXm : ∀ n : ℕ, ∀ x, Measurable (fun ω => X n ω x))
    (hFm : ∀ p : CutoffPair, ∀ x, Measurable (fun ω => F p ω x))
    (s m : ℕ) :
    ∃ E : Set Ω, MeasurableSet E ∧
      P Eᶜ ≤ (2*((4*2^m : ℕ) : ℝ≥0∞)+1)^d * (((3 : ℝ≥0∞)^d*θ)^((m+1)^2) * θ) ∧
      ∀ ω ∈ E, S04.BadComponentsSmall
        (fun z => ω ∈ fineShellBad ξ R (fun n => LQGMetric.lowerQuantile
          (P.map (fun ω => shellCrossing ξ R (X n ω))) p)
          (convolutionFine F) (fun m => 4*2^m) s m z) (largeGapClusterSize d m) := by
  let c : ℕ → ℝ := fun n => LQGMetric.lowerQuantile
    (P.map (fun ω => shellCrossing ξ R (X n ω))) p
  let closed := fineShellBad ξ R c (convolutionFine F) (fun m => 4*2^m) s m
  let E := {ω | S04.BadComponentsSmall (fun z => ω ∈ closed z) ((2*(m+1)^2+1)^d)}
  have hm : ∀ z, MeasurableSet (closed z) :=
    measurableSet_fineShellBad ξ R c (convolutionFine F) _ s m
      (fun ω => (F (natCutoffs m (s+m) (Nat.le_add_left m s)) ω).continuous)
      (hFm _)
  have hmem : ∀ z, P (closed z) ≤ p :=
    measure_fineShellBad_le P h210 ξ hR hp0 hp1 hXm _ s m
  have hevent : MeasurableSet E := measurableSet_badComponentsSmall hm
    (fun z hz => fineShellBad_exterior ξ R c (convolutionFine F) _ s m hz)
  have htail := s10o_badComponentsSmall_compl_le P
    (N := 4*2^m) (D := (m+1)^2)
    (fun z ω hz => hz.1) (measure_thickenBad_le P hmem)
    (fineShellBad_productBound hW hRestrict ξ hR hA c _ s m) hθ1 hpSmall
  exact ⟨E, hevent, htail, fun ω hω =>
    badComponentsSmall_mono hω (cluster_count_le_largeGapClusterSize m)⟩

/-- The counting exponent `N₀ = (⌈2(5+R_K+R_ρ)⌉+1)^d` of SV-10.1 (independent of the shell radius). -/
def s10oN0 (d : ℕ) (RK Rρ : ℝ) : ℕ := (⌈2*(5+RK+Rρ)⌉₊+1)^d

/-- The explicit level threshold `p̄(d, N₀, m)` of the paper's order. -/
def s10oPbar (d N₀ m : ℕ) : ℝ :=
  min (min (1 / (2 * (7 : ℝ)^d)) (1 / (4 * ((2*((4*2^m : ℕ) : ℝ)+1)^d * ((3 : ℝ)^d)^((m+1)^2) *
    ((7 : ℝ)^d)^2)))) (1/2)

theorem s10oPbar_pos (d N₀ m : ℕ) : 0 < s10oPbar d N₀ m := by
  unfold s10oPbar; positivity

theorem s10oPbar_lt_one (d N₀ m : ℕ) : s10oPbar d N₀ m < 1 :=
  (min_le_right _ _).trans_lt (by norm_num)

/-- **The arithmetic of the paper's order.** If `(m+1)² + 1 ≥ 2N₀`, then for every
`p ∈ (0, p̄(d,N₀,m)]`, `θ = (7^d p)^{1/N₀}` satisfies `θ ≤ 1`, `7^d p ≤ θ^{N₀}` and
`(8·2^m+1)^d (3^dθ)^{(m+1)²} θ ≤ p/4`. -/
theorem s10o_small_error (d N₀ m : ℕ) (hN₀ : 1 ≤ N₀) (hD : 2 * N₀ ≤ (m+1)^2 + 1) :
    ∀ pr : ℝ, 0 < pr → pr ≤ s10oPbar d N₀ m →
      ((7 : ℝ)^d * pr) ^ ((1 : ℝ) / N₀) ≤ 1 ∧
      (7 : ℝ)^d * pr ≤ (((7 : ℝ)^d * pr) ^ ((1 : ℝ) / N₀)) ^ N₀ ∧
      (2*((4*2^m : ℕ) : ℝ)+1)^d * (((3 : ℝ)^d * ((7 : ℝ)^d * pr) ^ ((1 : ℝ) / N₀))^((m+1)^2) *
        ((7 : ℝ)^d * pr) ^ ((1 : ℝ) / N₀)) ≤ pr / 4 := by
  set D := (m+1)^2 with hDdef
  set C : ℝ := (2*((4*2^m : ℕ) : ℝ)+1)^d * ((3 : ℝ)^d)^D * ((7 : ℝ)^d)^2 with hC
  have h7 : (0 : ℝ) < (7 : ℝ)^d := by positivity
  have hCpos : 0 < C := by rw [hC]; positivity
  intro pr hpr hprb
  change pr ≤ min (min (1 / (2 * (7 : ℝ)^d)) (1 / (4 * C))) (1/2) at hprb
  have hb1 : pr ≤ 1 / (2 * (7 : ℝ)^d) := hprb.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hb2 : pr ≤ 1 / (4 * C) := hprb.trans ((min_le_left _ _).trans (min_le_right _ _))
  set x : ℝ := (7 : ℝ)^d * pr with hx
  have hx0 : 0 < x := by positivity
  have hx1 : x ≤ 1 := by
    rw [hx]
    have : (7 : ℝ)^d * pr ≤ (7 : ℝ)^d * (1 / (2 * (7 : ℝ)^d)) := mul_le_mul_of_nonneg_left hb1 h7.le
    have e : (7 : ℝ)^d * (1 / (2 * (7 : ℝ)^d)) = 1 / 2 := by field_simp
    linarith
  have hN₀r : (0 : ℝ) < N₀ := by exact_mod_cast hN₀
  set θ : ℝ := x ^ ((1 : ℝ) / N₀) with hθ
  have hθ0 : 0 < θ := Real.rpow_pos_of_pos hx0 _
  have hθ1 : θ ≤ 1 := Real.rpow_le_one hx0.le hx1 (by positivity)
  have hθN : θ ^ N₀ = x := by
    rw [hθ, ← Real.rpow_natCast, ← Real.rpow_mul hx0.le, one_div_mul_cancel hN₀r.ne', Real.rpow_one]
  refine ⟨hθ1, hθN.ge, ?_⟩
  -- `θ^{D+1} ≤ x²`
  have hθD : θ ^ (D + 1) ≤ x ^ 2 := by
    have e1 : θ ^ (D + 1) = x ^ (((D + 1 : ℕ) : ℝ) / N₀) := by
      rw [hθ, ← Real.rpow_natCast, ← Real.rpow_mul hx0.le]; congr 1; ring
    have e2 : x ^ 2 = x ^ ((2 : ℕ) : ℝ) := (Real.rpow_natCast x 2).symm
    rw [e1, e2]
    apply Real.rpow_le_rpow_of_exponent_ge hx0 hx1
    rw [le_div_iff₀ hN₀r]
    have : (2 * N₀ : ℝ) ≤ ((D + 1 : ℕ) : ℝ) := by exact_mod_cast hD
    push_cast at this ⊢; linarith
  have hkey : ((3 : ℝ)^d * θ)^D * θ = ((3 : ℝ)^d)^D * θ ^ (D + 1) := by
    rw [mul_pow, pow_succ]; ring
  rw [hkey]
  have hA0 : (0 : ℝ) ≤ (2*((4*2^m : ℕ) : ℝ)+1)^d * ((3 : ℝ)^d)^D := by positivity
  calc (2*((4*2^m : ℕ) : ℝ)+1)^d * (((3 : ℝ)^d)^D * θ ^ (D + 1))
      = ((2*((4*2^m : ℕ) : ℝ)+1)^d * ((3 : ℝ)^d)^D) * θ ^ (D + 1) := by ring
    _ ≤ ((2*((4*2^m : ℕ) : ℝ)+1)^d * ((3 : ℝ)^d)^D) * x ^ 2 :=
        mul_le_mul_of_nonneg_left hθD hA0
    _ = C * pr * pr := by rw [hC, hx]; ring
    _ ≤ C * (1 / (4 * C)) * pr := by
        have := mul_le_mul_of_nonneg_left hb2 hCpos.le
        nlinarith
    _ = pr / 4 := by field_simp

/-- **SV-10.1 in the paper's order at an explicit depth** (convolution model): for a depth `m`
with the mesh condition, `2N₀ ≤ m` and `m ≥ 1` (conditions on `m`, `d`, `R_K`, `R_ρ` only), every
level `p ∈ (0, p̄(d,N₀,m)]` and every shell radius `R ≥ 1` give `c_s ≤ K_del c_{s+m}`. -/
theorem s10o_fixed_deletion_at [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {W : WhiteNoiseIndex d → Ω → ℝ}
    (hW : IsWhiteNoise P W) (hd : 0 < d) {ρ : Mollifier d}
    {H X : ℝ≥0 → Ω → C(Space d, ℝ)} {F : CutoffPair → Ω → C(Space d, ℝ)}
    (h210 : ConvolutionDecompositionInput P ρ H X F) {RK Rρ : ℝ}
    (hRestrict : FineRestrictionInput P W F RK Rρ) (hRK : 0 ≤ RK) (hRρ : 0 < Rρ)
    (hSupport : ∀ z, Rρ ≤ ‖z‖ → ρ.1 z = 0)
    (hErase : S04WeightedErasureInput d) {ξ : ℝ} (hξ : 0 < ξ)
    (hXm : ∀ n : ℕ, ∀ x, Measurable (fun ω => X n ω x))
    (hHm : ∀ n : ℕ, ∀ x, Measurable (fun ω => H n ω x))
    (hFm : ∀ q : CutoffPair, ∀ x, Measurable (fun ω => F q ω x))
    (m : ℕ) (hmesh1 : 6*((largeGapClusterSize d m : ℝ)+1)*(1*rscale m) < 1)
    (hmN : 2 * s10oN0 d RK Rρ ≤ m) (hm1 : 1 ≤ m)
    (pr : ℝ) (hpr : 0 < pr) (hprb : pr ≤ s10oPbar d (s10oN0 d RK Rρ) m)
    (R : ℝ) (hR : 1 ≤ R) : ∃ Kdel : ℝ, 0 < Kdel ∧ ∀ s : ℕ,
        LQGMetric.lowerQuantile (P.map (fun ω => shellCrossing ξ R (X s ω)))
            (ENNReal.ofReal pr) ≤
          Kdel * LQGMetric.lowerQuantile
            (P.map (fun ω => shellCrossing ξ R (X ((s+m : ℕ) : ℝ≥0) ω))) (ENNReal.ofReal pr) := by
  set N₀ : ℕ := s10oN0 d RK Rρ with hN₀def
  have hN₀ : 1 ≤ N₀ := Nat.one_le_pow _ _ (Nat.succ_pos _)
  have hD : 2 * N₀ ≤ (m+1)^2 + 1 := by nlinarith
  obtain ⟨hθ1r, hpNr, herrr⟩ := s10o_small_error d N₀ m hN₀ hD pr hpr hprb
  have hpbar1 := s10oPbar_lt_one d N₀ m
  set θr : ℝ := ((7 : ℝ)^d * pr) ^ ((1 : ℝ) / N₀) with hθr
  have hθr0 : 0 ≤ θr := by positivity
  set p : ℝ≥0∞ := ENNReal.ofReal pr with hpdef
  have hpr1 : pr < 1 := hprb.trans_lt hpbar1
  have hp0 : 0 < p := ENNReal.ofReal_pos.mpr hpr
  have hp1 : p < 1 := ENNReal.ofReal_lt_one.mpr hpr1
  have hpR : 0 < p.toReal := by rw [hpdef, ENNReal.toReal_ofReal hpr.le]; exact hpr
  set θ : ℝ≥0∞ := ENNReal.ofReal θr with hθdef
  have hθ1 : θ ≤ 1 := ENNReal.ofReal_le_one.mpr hθ1r
  have h7 : (7 : ℝ≥0∞)^d * p = ENNReal.ofReal ((7 : ℝ)^d * pr) := by
    rw [hpdef, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow (by norm_num),
      ENNReal.ofReal_ofNat]
  have hpSmall : 7^d*p ≤ θ^((⌈2*(5+RK+Rρ)⌉₊+1)^d) := by
    rw [h7, hθdef, ← ENNReal.ofReal_pow hθr0]
    exact ENNReal.ofReal_le_ofReal hpNr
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
  obtain ⟨G, hGm, hGprob, hGgood⟩ := s10o_fineShell_good_event hW h210 hRestrict ξ hRpos
    (by positivity) hp0 hp1 hθ1 (s10_pSmall_of_R hRK hRρ.le hR hθ1 hpSmall) hXm hFm s m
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
  -- the explicit error is at most `p/4`
  have hGc : P Gᶜ ≤ ENNReal.ofReal (pr / 4) := by
    refine hGprob.trans (le_of_eq_of_le ?_ (ENNReal.ofReal_le_ofReal herrr))
    rw [hθdef]
    have e1 : (2*((4*2^m : ℕ) : ℝ≥0∞)+1) = ENNReal.ofReal (2*((4*2^m : ℕ) : ℝ)+1) := by
      rw [ENNReal.ofReal_add (by positivity) zero_le_one, ENNReal.ofReal_mul (by norm_num),
        ENNReal.ofReal_natCast, ENNReal.ofReal_one, ENNReal.ofReal_ofNat]
    have e2 : (3 : ℝ≥0∞)^d * ENNReal.ofReal θr = ENNReal.ofReal ((3 : ℝ)^d * θr) := by
      rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow (by norm_num),
        ENNReal.ofReal_ofNat]
    rw [e1, e2, ← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_pow (by positivity),
      ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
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
        rw [hpdef]
        exact (ENNReal.ofReal_lt_ofReal_iff hpr).mpr (by linarith)

/-- The depth conditions of SV-10.1 hold for all large `m` (they depend on `d, R_K, R_ρ` only). -/
theorem s10o_depth_exists (d : ℕ) (RK Rρ : ℝ) : ∃ k₁ : ℕ, ∀ m : ℕ, k₁ ≤ m →
    6*((largeGapClusterSize d m : ℝ)+1)*(1*rscale m) < 1 ∧ 2 * s10oN0 d RK Rρ ≤ m ∧ 1 ≤ m := by
  have hgeo := eventually_largeGap_geometry (d := d) (R := 1) one_pos one_pos
  obtain ⟨k₁, hk₁⟩ := eventually_atTop.mp (hgeo.and
    ((eventually_ge_atTop (2 * s10oN0 d RK Rρ)).and (eventually_ge_atTop 1)))
  exact ⟨k₁, fun m hm => ⟨(hk₁ m hm).1.1, (hk₁ m hm).2.1, (hk₁ m hm).2.2⟩⟩

/-- **SV-10.1 in the paper's order** (convolution model): the depth threshold `k₁` does not
depend on the crossing level; for every `k₀ ≥ k₁` there is `p̄ > 0` such that for every level
`p ∈ (0, p̄]` and every shell radius `R ≥ 1`, `c_s ≤ K_del c_{s+k₀}` for all `s`. -/
theorem s10o_fixed_deletion [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {W : WhiteNoiseIndex d → Ω → ℝ}
    (hW : IsWhiteNoise P W) (hd : 0 < d) {ρ : Mollifier d}
    {H X : ℝ≥0 → Ω → C(Space d, ℝ)} {F : CutoffPair → Ω → C(Space d, ℝ)}
    (h210 : ConvolutionDecompositionInput P ρ H X F) {RK Rρ : ℝ}
    (hRestrict : FineRestrictionInput P W F RK Rρ) (hRK : 0 ≤ RK) (hRρ : 0 < Rρ)
    (hSupport : ∀ z, Rρ ≤ ‖z‖ → ρ.1 z = 0)
    (hErase : S04WeightedErasureInput d) {ξ : ℝ} (hξ : 0 < ξ)
    (hXm : ∀ n : ℕ, ∀ x, Measurable (fun ω => X n ω x))
    (hHm : ∀ n : ℕ, ∀ x, Measurable (fun ω => H n ω x))
    (hFm : ∀ q : CutoffPair, ∀ x, Measurable (fun ω => F q ω x)) :
    ∃ k₁ : ℕ, ∀ k₀ : ℕ, k₁ ≤ k₀ → ∃ pbar : ℝ, 0 < pbar ∧ pbar < 1 ∧ ∀ pr : ℝ, 0 < pr →
      pr ≤ pbar → ∀ R : ℝ, 1 ≤ R → ∃ Kdel : ℝ, 0 < Kdel ∧ ∀ s : ℕ,
        LQGMetric.lowerQuantile (P.map (fun ω => shellCrossing ξ R (X s ω)))
            (ENNReal.ofReal pr) ≤
          Kdel * LQGMetric.lowerQuantile
            (P.map (fun ω => shellCrossing ξ R (X ((s+k₀ : ℕ) : ℝ≥0) ω))) (ENNReal.ofReal pr) := by
  obtain ⟨k₁, hk₁⟩ := s10o_depth_exists d RK Rρ
  refine ⟨k₁, fun m hm => ⟨s10oPbar d (s10oN0 d RK Rρ) m, s10oPbar_pos _ _ _,
    s10oPbar_lt_one _ _ _, fun pr hpr hprb R hR => ?_⟩⟩
  obtain ⟨hgeo, hmN, hm1⟩ := hk₁ m hm
  exact s10o_fixed_deletion_at hW hd h210 hRestrict hRK hRρ hSupport hErase hξ hXm hHm hFm m hgeo
    hmN hm1 pr hpr hprb R hR

end PositiveQMetric

#print axioms PositiveQMetric.s10o_fineShell_good_event
#print axioms PositiveQMetric.s10o_small_error
#print axioms PositiveQMetric.s10oPbar_pos
#print axioms PositiveQMetric.s10o_fixed_deletion_at
#print axioms PositiveQMetric.s10o_depth_exists
#print axioms PositiveQMetric.s10o_fixed_deletion
