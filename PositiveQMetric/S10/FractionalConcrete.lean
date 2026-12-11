import PositiveQMetric.S10.FractionalBridge
import PositiveQMetric.S07.LargeGap
import LQGMetric.Papers.DDDF.FieldOscExp
import HigherDimLQGMetric.DGZ.TightDistInfTools
import HigherDimLQGMetric.DGZ.FunctionalsLaw
import HigherDimLFPP.Exist.Scaling
import PositiveQMetric.S10.InverseCrossing
import PositiveQMetric.S10.EndpointMoments

/-!
# SV-10.9/10.10: the fractional crossing bridge for the actual convolution field

Paper, proof of Theorem 11.1 (fractional-gap bridge), text lines 2113–2121 (PDF
p. 39); blueprint steps SV-10.9–SV-10.10. This file removes the abstract split
hypotheses of `s10_crossing_fractional_lower` for the stationary convolution
model: with `p = (θ, n+θ)` the exact split (2.10) at real coarse depth `θ ∈ [0,1]`,
* `X_{n+θ} = G + F_p` a.s., and on the closed shell `|F_p - X_{n+θ}| = |G| ≤
  3 sup_{cbox(0,2R+R_ρ)} |H_θ|` (positive unit-mass mollifier of compact support);
* `cross(F_p; R,2R) = 2^{-θ} cross(F_p(2^{-θ}·); 2^θR, 2^{θ+1}R)` (exact similarity
  covariance `acrossDist_smul_add`);
* the dilated shell contains the fixed thin shell `[√2R,2R]` (`θ ≤ 1/2`) or
  `[2R,2√2R]` (`θ ≥ 1/2`), so its crossing dominates the thin crossing
  (`acrossDist_ge_sum_shells`);
* `F_p(2^{-θ}·)` has the law of `X_n` ((2.10)), and the thin crossing is a Borel
  functional of the field (`measurable_acrossDist_continuousMap`), so it has the
  law of the thin crossing at cutoff `n`, whose inverse tail is Lemma 5.2.
The bounded-depth supremum is controlled by Lemma 2.5(1) at real depth `t ≤ 1`
(`E21RealDepthSupMomentInput`).
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open HigherDimLFPP
open HigherDimLFPP.DGZ (cbox obox)
open HigherDimLQGMetric.DGZ
open scoped ENNReal NNReal

namespace PositiveQMetric

open S07

variable {d : ℕ}

/-- The two thin shells used for the fractional part `θ`. -/
def s10ThinInner (R θ : ℝ) : ℝ := if θ ≤ 1 / 2 then Real.sqrt 2 * R else 2 * R

def s10ThinOuter (R θ : ℝ) : ℝ := if θ ≤ 1 / 2 then 2 * R else 2 * Real.sqrt 2 * R

/-- **Deterministic split bound for the shell crossing.** -/
theorem s10_crossing_split_lower (hd : 0 < d) {ξ : ℝ} (hξ : 0 < ξ) {R : ℝ} (hR : 0 < R)
    {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) (X F : Space d → ℝ) (hX : Continuous X)
    (hF : Continuous F) {M : ℝ} (hM : ∀ z ∈ cbox (0 : Rd d) (2 * R), |F z - X z| ≤ M) :
    Real.exp (-(ξ * M)) * (2 : ℝ) ^ (-θ) *
        acrossDist ξ (fun z => F ((2 : ℝ) ^ (-θ) • z)) 0 (s10ThinOuter R θ) (s10ThinInner R θ) ≤
      acrossDist ξ X 0 (2 * R) R := by
  set r : ℝ := (2 : ℝ) ^ (-θ) with hr
  have hrpos : 0 < r := by positivity
  have hrinv : r⁻¹ = (2 : ℝ) ^ θ := by rw [hr, Real.rpow_neg (by norm_num), inv_inv]
  have h2θ1 : 1 ≤ (2 : ℝ) ^ θ := Real.one_le_rpow (by norm_num) hθ0
  have h2θ2 : (2 : ℝ) ^ θ ≤ 2 := by
    calc (2 : ℝ) ^ θ ≤ (2 : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hθ1
      _ = 2 := Real.rpow_one 2
  have hsqrt : Real.sqrt 2 = (2 : ℝ) ^ (1 / 2 : ℝ) := Real.sqrt_eq_rpow 2
  -- (1) the coarse comparison on the closed shell
  have h1 := acrossDist_le_exp_mul (ξ := ξ) (c := (0 : Rd d)) hF hX (show R < 2 * R by linarith)
    (fun z hz => hM z hz.1)
  rw [abs_of_pos hξ] at h1
  -- (2) the exact scaling
  have h2 := acrossDist_smul_add (ξ := ξ) (φ := F) (x₀ := (0 : Rd d)) hrpos (0 : Rd d)
    (2 * R / r) (R / r)
  simp only [smul_zero, add_zero, zero_add] at h2
  rw [show r * (2 * R / r) = 2 * R by field_simp, show r * (R / r) = R by field_simp] at h2
  -- (3) the thin shell inside the dilated shell
  have hthin : acrossDist ξ (fun z => F (r • z)) 0 (s10ThinOuter R θ) (s10ThinInner R θ) ≤
      acrossDist ξ (fun z => F (r • z)) 0 (2 * R / r) (R / r) := by
    have hRr : R / r = (2 : ℝ) ^ θ * R := by rw [div_eq_mul_inv, hrinv]; ring
    have h2Rr : 2 * R / r = 2 * (2 : ℝ) ^ θ * R := by rw [div_eq_mul_inv, hrinv]; ring
    have key := acrossDist_ge_sum_shells hd (ξ := ξ) (φ := fun z => F (r • z))
      (hF.comp (continuous_const_smul r))
      (r := R / r) (R := 2 * R / r) (by positivity) 1 (fun _ => s10ThinInner R θ)
      (fun _ => s10ThinOuter R θ)
      (fun i _ => by
        unfold s10ThinInner s10ThinOuter
        split_ifs <;> nlinarith [Real.sqrt_nonneg 2, Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)])
      (fun i _ => by
        rw [hRr]; unfold s10ThinInner
        split_ifs with h
        · have : (2 : ℝ) ^ θ ≤ Real.sqrt 2 := by
            rw [hsqrt]; exact Real.rpow_le_rpow_of_exponent_le (by norm_num) h
          nlinarith
        · nlinarith)
      (fun i _ => by
        rw [h2Rr]; unfold s10ThinOuter
        split_ifs with h
        · nlinarith
        · have : Real.sqrt 2 ≤ (2 : ℝ) ^ θ := by
            rw [hsqrt]; exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
          nlinarith)
      (fun i j hij hj => by omega)
    simpa using key
  calc Real.exp (-(ξ * M)) * r *
        acrossDist ξ (fun z => F (r • z)) 0 (s10ThinOuter R θ) (s10ThinInner R θ)
      ≤ Real.exp (-(ξ * M)) * r * acrossDist ξ (fun z => F (r • z)) 0 (2 * R / r) (R / r) :=
        mul_le_mul_of_nonneg_left hthin (by positivity)
    _ = Real.exp (-(ξ * M)) * acrossDist ξ F 0 (2 * R) R := by rw [h2]; ring
    _ ≤ Real.exp (-(ξ * M)) * (Real.exp (ξ * M) * acrossDist ξ X 0 (2 * R) R) :=
        mul_le_mul_of_nonneg_left h1 (by positivity)
    _ = acrossDist ξ X 0 (2 * R) R := by
        rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]

/-- **SV-10.10, fractional lower bridge for the crossing quantile, concrete.**
For the stationary convolution field, `k' c_n ≤ c_{n+θ}` for all `n ∈ ℕ`,
`θ ∈ [0,1]`, from (2.10), Lemma 2.5(1) at depth `≤ 1`, Lemma 5.2 for the two thin
shells, and the comparability `k c_n ≤ C_n` (Theorem 10.3 / SV-10.8). -/
theorem s10_crossing_fractional_lower_conv {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] (hd : 0 < d) {ρ : Mollifier d}
    {H X : ℝ≥0 → Ω → C(Space d, ℝ)} {F : CutoffPair → Ω → C(Space d, ℝ)}
    (h210 : ConvolutionDecompositionInput P ρ H X F)
    {Rρ : ℝ} (hRρ : 0 < Rρ) (hSupport : ∀ z, Rρ ≤ ‖z‖ → ρ.1 z = 0)
    (hXm : ∀ t : ℝ≥0, ∀ x, Measurable (fun ω => X t ω x))
    (hHm : ∀ t : ℝ≥0, ∀ x, Measurable (fun ω => H t ω x))
    (hE21 : E21RealDepthSupMomentInput P H)
    {ξ : ℝ} (hξ : 0 < ξ) {R : ℝ} (hR : 0 < R) {p₀ : ℝ≥0∞} (hp0 : 0 < p₀) (hp1 : p₀ < 1)
    (Cn : ℕ → ℝ) (hCn : ∀ n, 0 < Cn n)
    (htail0 : S05InverseCrossingTailInput P
      (fun n ω => acrossDist ξ (X n ω) 0 (2 * R) (Real.sqrt 2 * R)) Cn)
    (htail1 : S05InverseCrossingTailInput P
      (fun n ω => acrossDist ξ (X n ω) 0 (2 * Real.sqrt 2 * R) (2 * R)) Cn)
    {k : ℝ} (hk : 0 < k)
    (hcomp : ∀ n : ℕ, k * LQGMetric.lowerQuantile
      (P.map (fun ω => shellCrossing ξ R (X n ω))) p₀ ≤ Cn n) :
    ∃ k' : ℝ, 0 < k' ∧ ∀ (n : ℕ) (θ : ℝ≥0), θ ≤ 1 →
      k' * LQGMetric.lowerQuantile (P.map (fun ω => shellCrossing ξ R (X n ω))) p₀ ≤
        LQGMetric.lowerQuantile (P.map (fun ω => shellCrossing ξ R (X ((n : ℝ≥0) + θ) ω))) p₀ := by
  classical
  have hpR : 0 < p₀.toReal := ENNReal.toReal_pos hp0.ne' (hp1.trans ENNReal.one_lt_top).ne
  set ε := p₀.toReal / 4 with hε
  have hεpos : 0 < ε := by positivity
  -- the bounded-depth coarse supremum
  set T : Set (Space d) := cbox (0 : Space d) (2 * R + Rρ) with hT
  have hTc : IsCompact T := isCompact_cbox _ _
  have hTne : T.Nonempty := ⟨0, fun i => by simp only [PiLp.zero_apply, sub_zero, abs_zero]; positivity⟩
  have : CompactSpace T := isCompact_iff_compactSpace.mp hTc
  have : Nonempty T := hTne.to_subtype
  set Sup : ℝ≥0 → Ω → ℝ := fun t ω => ⨆ x : T, |H t ω x| with hSup
  have hSupm : ∀ t, Measurable (Sup t) := fun t => LQGMetric.DDDF.measurable_iSup_of_continuous
    (X := fun (x : T) ω => |H t ω x|)
    (fun ω => ((H t ω).continuous.comp continuous_subtype_val).abs) (fun x => (hHm t x).abs)
  have hSupbd : ∀ t ω, ∀ x ∈ T, |H t ω x| ≤ Sup t ω := by
    intro t ω x hx
    have hbdd : BddAbove (Set.range fun y : T => |H t ω y|) :=
      (isCompact_range ((H t ω).continuous.comp continuous_subtype_val).abs).bddAbove
    exact le_ciSup hbdd ⟨x, hx⟩
  obtain ⟨C₁, hC₁, hmom⟩ := hE21 1 (2 * R + Rρ) one_pos (by positivity)
  set M := max 0 (2 * C₁ + Real.log (1 / ε)) with hM
  have hM0 : 0 ≤ M := le_max_left _ _
  have hSupP : ∀ θ : ℝ≥0, θ ≤ 1 → P {ω | M < Sup θ ω} ≤ ENNReal.ofReal ε := by
    intro θ hθ
    have hint := (hmom θ).1
    have hle := (hmom θ).2
    simp only [one_mul] at hint hle
    have hmark := mul_meas_ge_le_integral_of_nonneg
      (ae_of_all _ fun ω => (Real.exp_pos (⨆ x : cbox (0 : Space d) (2 * R + Rρ), |H θ ω x|)).le)
      hint (Real.exp M)
    have hsub : {ω | M < Sup θ ω} ⊆
        {ω | Real.exp M ≤ Real.exp (⨆ x : cbox (0 : Space d) (2 * R + Rρ), |H θ ω x|)} :=
      fun ω hω => Real.exp_le_exp.mpr (le_of_lt hω)
    rw [← ofReal_measureReal]
    apply ENNReal.ofReal_le_ofReal
    have hθr : (θ : ℝ) ≤ 1 := by exact_mod_cast hθ
    have hθ1 : (θ : ℝ) + 1 ≤ 2 := by linarith
    have hexp2 : Real.exp (C₁ * ((θ : ℝ) + 1)) ≤ Real.exp (2 * C₁) :=
      Real.exp_le_exp.mpr (by nlinarith)
    have hstep : Real.exp M * P.real {ω | M < Sup θ ω} ≤ Real.exp (2 * C₁) :=
      (mul_le_mul_of_nonneg_left (measureReal_mono hsub) (Real.exp_pos _).le).trans
        (hmark.trans (hle.trans hexp2))
    have hMge : 2 * C₁ + Real.log (1 / ε) ≤ M := le_max_right _ _
    have hexpM : Real.exp (2 * C₁) / ε ≤ Real.exp M := by
      calc Real.exp (2 * C₁) / ε = Real.exp (2 * C₁ + Real.log (1 / ε)) := by
            rw [Real.exp_add, Real.exp_log (by positivity)]; field_simp
        _ ≤ Real.exp M := Real.exp_le_exp.mpr hMge
    rw [div_le_iff₀ hεpos] at hexpM
    have hP0 := measureReal_nonneg (μ := P) (s := {ω | M < Sup θ ω})
    nlinarith [Real.exp_pos M]
  -- thresholds for the two thin shells
  have hT0 : ∃ t : ℝ, ∀ n : ℕ, P {ω | acrossDist ξ (X n ω) 0 (2 * R) (Real.sqrt 2 * R) <
      Real.exp (-t) * Cn n} ≤ ENNReal.ofReal ε := by
    obtain ⟨CA, hCA, cA, hcA, tA, -, hti⟩ := htail0
    obtain ⟨t, htA, -, hsmall⟩ := s10_stretched_tail_small (tA := tA) hCA hcA hεpos
    refine ⟨t, fun n => ?_⟩
    rw [← ofReal_measureReal]
    exact ENNReal.ofReal_le_ofReal ((hti n t htA).trans hsmall)
  have hT1 : ∃ t : ℝ, ∀ n : ℕ, P {ω | acrossDist ξ (X n ω) 0 (2 * Real.sqrt 2 * R) (2 * R) <
      Real.exp (-t) * Cn n} ≤ ENNReal.ofReal ε := by
    obtain ⟨CA, hCA, cA, hcA, tA, -, hti⟩ := htail1
    obtain ⟨t, htA, -, hsmall⟩ := s10_stretched_tail_small (tA := tA) hCA hcA hεpos
    refine ⟨t, fun n => ?_⟩
    rw [← ofReal_measureReal]
    exact ENNReal.ofReal_le_ofReal ((hti n t htA).trans hsmall)
  obtain ⟨t₀, ht₀⟩ := hT0
  obtain ⟨t₁, ht₁⟩ := hT1
  set tt := max t₀ t₁ with htt
  have hthin : ∀ (n : ℕ) (θ : ℝ), P {ω | acrossDist ξ (X n ω) 0 (s10ThinOuter R θ)
      (s10ThinInner R θ) < Real.exp (-tt) * Cn n} ≤ ENNReal.ofReal ε := by
    intro n θ
    have hmono : ∀ s : ℝ, s ≤ tt → ∀ A : Ω → ℝ, {ω | A ω < Real.exp (-tt) * Cn n} ⊆
        {ω | A ω < Real.exp (-s) * Cn n} := fun s hs A ω hω =>
      lt_of_lt_of_le hω (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by linarith))
        (hCn n).le)
    unfold s10ThinOuter s10ThinInner
    split_ifs
    · exact (measure_mono (hmono t₀ (le_max_left _ _) _)).trans (ht₀ n)
    · exact (measure_mono (hmono t₁ (le_max_right _ _) _)).trans (ht₁ n)
  set k' := Real.exp (-(ξ * (3 * M))) * (1 / 2) * Real.exp (-tt) * k with hk'
  refine ⟨k', by positivity, fun n θ hθ => ?_⟩
  set c := LQGMetric.lowerQuantile (P.map (fun ω => shellCrossing ξ R (X n ω))) p₀ with hcdef
  have hc0 : 0 ≤ c := by
    have := HigherDimLFPP.Conc.lowerQuantile_map_pos (P := P)
      (measurable_acrossDist (fun ω => (X n ω).continuous) (hXm n) ξ 0 (2*R) R).aemeasurable
      (ae_of_all _ fun ω => acrossDist_pos hd (X n ω).continuous hR.le (by linarith)) hp0 hp1
    exact this.le
  set pp : CutoffPair := ⟨((θ : ℝ≥0), (n : ℝ≥0) + θ), le_add_self⟩ with hpp
  -- the null set of the split, and the law of the thin crossing of the fine field
  set Null : Set Ω := {ω | ¬ (X pp.1.2 ω = coarseConvolution ρ (fun t => H t ω) pp.1.1 pp.1.2 +
    F pp ω)} with hNull
  have hNull0 : P Null = 0 := ae_iff.mp (h210 pp).1
  set Thin : Ω → ℝ := fun ω => acrossDist ξ (fun z => F pp ω ((2 : ℝ) ^ (-(θ : ℝ)) • z)) 0
    (s10ThinOuter R θ) (s10ThinInner R θ) with hThin
  have hlaw : P {ω | Thin ω < Real.exp (-tt) * Cn n} =
      P {ω | acrossDist ξ (X n ω) 0 (s10ThinOuter R θ) (s10ThinInner R θ) <
        Real.exp (-tt) * Cn n} := by
    have hid := (h210 pp).2.2 0
    have he : pp.1.2 - pp.1.1 = (n : ℝ≥0) := by simp [hpp]
    rw [he] at hid
    have hset : MeasurableSet {g : C(Space d, ℝ) | acrossDist ξ g 0 (s10ThinOuter R θ)
        (s10ThinInner R θ) < Real.exp (-tt) * Cn n} :=
      measurableSet_lt (measurable_acrossDist_continuousMap ξ 0 _ _) measurable_const
    have := hid.measure_mem_eq hset
    have hpull : ∀ ω, (⇑(fieldPullback (dyadicScale pp.1.1).1 0 (F pp ω)) : Space d → ℝ) =
        fun z => F pp ω ((2 : ℝ) ^ (-(θ : ℝ)) • z) := by
      intro ω; funext z
      simp only [fieldPullback, ContinuousMap.coe_mk, zero_add, dyadicScale, hpp]
    simp only [preimage, mem_ofPred_eq, hpull] at this
    exact this
  apply threshold_le_lowerQuantile P (measurable_acrossDist
    (fun ω => (X ((n : ℝ≥0) + θ) ω).continuous) (hXm _) ξ 0 (2*R) R) hp0 hp1
  have hsub : {ω | shellCrossing ξ R (X ((n : ℝ≥0) + θ) ω) < k' * c} ⊆
      ({ω | M < Sup θ ω} ∪ Null) ∪ {ω | Thin ω < Real.exp (-tt) * Cn n} := by
    intro ω hω
    by_contra hnot
    simp only [mem_union, mem_ofPred_eq, not_or, not_lt] at hnot hω
    obtain ⟨⟨hSω, hsplit⟩, hthinω⟩ := hnot
    have hsplit' : X pp.1.2 ω = coarseConvolution ρ (fun t => H t ω) pp.1.1 pp.1.2 + F pp ω := by
      simpa [hNull] using hsplit
    -- the coarse bound on the closed shell
    have hco : ∀ z ∈ cbox (0 : Rd d) (2 * R), |F pp ω z - X ((n : ℝ≥0) + θ) ω z| ≤ 3 * M := by
      intro z hz
      have hzT : z ∈ T := fun i => by have := hz i; linarith
      have hHz : |H θ ω z| ≤ M := (hSupbd θ ω z hzT).trans hSω
      have hdev := mollified_ofCont_deviation_le ρ (dyadicScale ((n : ℝ≥0) + θ)) (H θ ω) z
        (b := 2 * M) (fun y hy => by
          have hdist := norm_sub_lt_of_mollifierTest_ne_zero ρ (dyadicScale ((n : ℝ≥0) + θ))
            hSupport hy
          have hscale : (dyadicScale ((n : ℝ≥0) + θ)).1 ≤ 1 := by
            change (2 : ℝ) ^ (-(((n : ℝ≥0) + θ : ℝ≥0) : ℝ)) ≤ 1
            exact Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by
              have := ((n : ℝ≥0) + θ).2; linarith)
          have hd' : ‖z - y‖ ≤ Rρ := hdist.le.trans (mul_le_of_le_one_right hRρ.le hscale)
          have hyT : y ∈ T := by
            intro i
            have hi := HigherDimLFPP.DGZ.abs_apply_le_norm (z - y) i
            rw [PiLp.sub_apply] at hi
            have hzi := hz i
            simp only [PiLp.zero_apply, sub_zero] at hzi ⊢
            have := abs_sub_abs_le_abs_sub (y i) (z i)
            rw [abs_sub_comm] at hi
            linarith
          have hHy : |H θ ω y| ≤ M := (hSupbd θ ω y hyT).trans hSω
          calc |H θ ω y - H θ ω z| ≤ |H θ ω y| + |H θ ω z| := abs_sub _ _
            _ ≤ 2 * M := by linarith)
      have hX : X ((n : ℝ≥0) + θ) ω z = coarseConvolution ρ (fun t => H t ω) θ
          ((n : ℝ≥0) + θ) z + F pp ω z := by
        have := congrArg (fun f : C(Space d, ℝ) => f z) hsplit'
        simpa only [hpp, ContinuousMap.add_apply] using this
      rw [hX]
      have hc' : coarseConvolution ρ (fun t => H t ω) θ ((n : ℝ≥0) + θ) z =
          mollifiedField ρ (dyadicScale ((n : ℝ≥0) + θ)) (HigherDimLQGMetric.ofCont (H θ ω)) z := rfl
      rw [hc']
      have := abs_sub_abs_le_abs_sub
        (mollifiedField ρ (dyadicScale ((n : ℝ≥0) + θ)) (HigherDimLQGMetric.ofCont (H θ ω)) z)
        (H θ ω z)
      rw [show F pp ω z - (mollifiedField ρ (dyadicScale ((n : ℝ≥0) + θ))
        (HigherDimLQGMetric.ofCont (H θ ω)) z + F pp ω z) = -(mollifiedField ρ
          (dyadicScale ((n : ℝ≥0) + θ)) (HigherDimLQGMetric.ofCont (H θ ω)) z) by ring, abs_neg]
      linarith
    have hθ0 : (0 : ℝ) ≤ (θ : ℝ) := θ.2
    have hθ1 : (θ : ℝ) ≤ 1 := by exact_mod_cast hθ
    have hsl := s10_crossing_split_lower hd hξ hR hθ0 hθ1 (X ((n : ℝ≥0) + θ) ω) (F pp ω)
      (X ((n : ℝ≥0) + θ) ω).continuous (F pp ω).continuous hco
    have hr : (1 / 2 : ℝ) ≤ (2 : ℝ) ^ (-(θ : ℝ)) := by
      calc (1 / 2 : ℝ) = (2 : ℝ) ^ (-(1 : ℝ)) := by rw [Real.rpow_neg_one]; norm_num
        _ ≤ (2 : ℝ) ^ (-(θ : ℝ)) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
    have hthin_pos : 0 ≤ Thin ω := acrossDist_nonneg _ _ _ _ _
    have hthin_ge : Real.exp (-tt) * k * c ≤ Thin ω := by
      have := mul_le_mul_of_nonneg_left (hcomp n) (Real.exp_pos (-tt)).le
      have h2 : Real.exp (-tt) * Cn n ≤ Thin ω := hthinω
      nlinarith
    have : k' * c ≤ shellCrossing ξ R (X ((n : ℝ≥0) + θ) ω) := by
      have hE := Real.exp_pos (-(ξ * (3 * M)))
      calc k' * c = Real.exp (-(ξ * (3 * M))) * (1 / 2) * (Real.exp (-tt) * k * c) := by
            rw [hk']; ring
        _ ≤ Real.exp (-(ξ * (3 * M))) * (2 : ℝ) ^ (-(θ : ℝ)) * Thin ω := by
            apply mul_le_mul (mul_le_mul_of_nonneg_left hr hE.le) hthin_ge (by positivity)
              (by positivity)
        _ ≤ _ := hsl
    linarith
  calc P {ω | shellCrossing ξ R (X ((n : ℝ≥0) + θ) ω) < k' * c}
      ≤ P (({ω | M < Sup θ ω} ∪ Null) ∪ {ω | Thin ω < Real.exp (-tt) * Cn n}) := measure_mono hsub
    _ ≤ P {ω | M < Sup θ ω} + P Null + P {ω | Thin ω < Real.exp (-tt) * Cn n} :=
        (measure_union_le _ _).trans (add_le_add (measure_union_le _ _) le_rfl)
    _ ≤ ENNReal.ofReal ε + 0 + ENNReal.ofReal ε := by
        rw [hNull0, hlaw]
        exact add_le_add (add_le_add (hSupP θ hθ) le_rfl) (hthin n θ)
    _ = ENNReal.ofReal (p₀.toReal / 2) := by
        rw [add_zero, ← ENNReal.ofReal_add hεpos.le hεpos.le]
        congr 1; rw [hε]; ring
    _ < p₀ := ((ENNReal.ofReal_lt_ofReal_iff hpR).mpr (by linarith)).trans_eq
        (ENNReal.ofReal_toReal (hp1.trans ENNReal.one_lt_top).ne)

/-- **SV-10.9, concrete** (stationary convolution field): with `c_t` the lower
`p₀`-quantile of the reference shell crossing at real cutoff `t`, for every
`δ'>0` there is an integer `M ≥ 1` such that `c_s 2^{-(χ+δ')v} ≤ c_{s+v}` for
every integer `s` and real `v ≥ M`. Inputs: the integer large gap (Lemma 7.1),
plus the inputs of `s10_crossing_fractional_lower_conv`. -/
theorem s10_real_depth_large_gap_conv {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] (hd : 0 < d) {ρ : Mollifier d}
    {H X : ℝ≥0 → Ω → C(Space d, ℝ)} {F : CutoffPair → Ω → C(Space d, ℝ)}
    (h210 : ConvolutionDecompositionInput P ρ H X F)
    {Rρ : ℝ} (hRρ : 0 < Rρ) (hSupport : ∀ z, Rρ ≤ ‖z‖ → ρ.1 z = 0)
    (hXm : ∀ t : ℝ≥0, ∀ x, Measurable (fun ω => X t ω x))
    (hHm : ∀ t : ℝ≥0, ∀ x, Measurable (fun ω => H t ω x))
    (hE21 : E21RealDepthSupMomentInput P H)
    {ξ : ℝ} (hξ : 0 < ξ) {R : ℝ} (hR : 0 < R) {p₀ : ℝ≥0∞} (hp0 : 0 < p₀) (hp1 : p₀ < 1)
    (Cn : ℕ → ℝ) (hCn : ∀ n, 0 < Cn n)
    (htail0 : S05InverseCrossingTailInput P
      (fun n ω => acrossDist ξ (X n ω) 0 (2 * R) (Real.sqrt 2 * R)) Cn)
    (htail1 : S05InverseCrossingTailInput P
      (fun n ω => acrossDist ξ (X n ω) 0 (2 * Real.sqrt 2 * R) (2 * R)) Cn)
    {k : ℝ} (hk : 0 < k)
    (hcomp : ∀ n : ℕ, k * LQGMetric.lowerQuantile
      (P.map (fun ω => shellCrossing ξ R (X n ω))) p₀ ≤ Cn n)
    {χ : ℝ} (hgap : S07CrossingLargeGapInput
      (fun n : ℕ => LQGMetric.lowerQuantile (P.map (fun ω => shellCrossing ξ R (X n ω))) p₀) χ) :
    ∀ δ' : ℝ, 0 < δ' → ∃ M : ℕ, 1 ≤ M ∧ ∀ s : ℕ, ∀ v : ℝ, (M : ℝ) ≤ v →
      LQGMetric.lowerQuantile (P.map (fun ω => shellCrossing ξ R (X s ω))) p₀ *
          pow2 (-(χ + δ') * v) ≤
        LQGMetric.lowerQuantile
          (P.map (fun ω => shellCrossing ξ R (X ((s : ℝ) + v).toNNReal ω))) p₀ := by
  obtain ⟨k', hk', hbr⟩ := s10_crossing_fractional_lower_conv hd h210 hRρ hSupport hXm hHm hE21
    hξ hR hp0 hp1 Cn hCn htail0 htail1 hk hcomp
  set c : ℝ → ℝ := fun t => LQGMetric.lowerQuantile
    (P.map (fun ω => shellCrossing ξ R (X t.toNNReal ω))) p₀ with hcdef
  have hcn : ∀ n : ℕ, c n = LQGMetric.lowerQuantile
      (P.map (fun ω => shellCrossing ξ R (X n ω))) p₀ := fun n => by
    simp only [hcdef, Real.toNNReal_coe_nat]
  have hcpos : ∀ t, 0 ≤ t → 0 < c t := fun t _ => HigherDimLFPP.Conc.lowerQuantile_map_pos (P := P)
    (measurable_acrossDist (fun ω => (X t.toNNReal ω).continuous) (hXm _) ξ 0 (2*R) R).aemeasurable
    (ae_of_all _ fun ω => acrossDist_pos hd (X t.toNNReal ω).continuous hR.le (by linarith)) hp0 hp1
  have hgap' : S07CrossingLargeGapInput (fun n : ℕ => c n) χ := by
    intro δ hδ
    obtain ⟨M, hM⟩ := hgap δ hδ
    exact ⟨M, fun s m hm => by simpa only [hcn] using hM s m hm⟩
  have hbridge : ∀ (n : ℕ) (θ : ℝ), 0 ≤ θ → θ ≤ 1 → k' * c n ≤ c ((n : ℝ) + θ) := by
    intro n θ hθ0 hθ1
    have h := hbr n θ.toNNReal (by
      rw [Real.toNNReal_le_iff_le_coe]; simpa using hθ1)
    have he : ((n : ℝ) + θ).toNNReal = (n : ℝ≥0) + θ.toNNReal := by
      rw [Real.toNNReal_add (Nat.cast_nonneg n) hθ0, Real.toNNReal_coe_nat]
    rw [hcn]
    simpa only [hcdef, he] using h
  intro δ' hδ'
  obtain ⟨M, hM1, hM⟩ := s10_real_depth_large_gap c hcpos hgap' hk' hbridge δ' hδ'
  refine ⟨M, hM1, fun s v hv => ?_⟩
  have h := hM s v hv
  rwa [hcn] at h

/-- **Deterministic split bound for the reference point distance.** -/
theorem s10_point_split_upper {ξ : ℝ} (hξ : 0 < ξ) {θ : ℝ} (hθ0 : 0 ≤ θ)
    (X F : Space d → ℝ) (hX : Continuous X) (hF : Continuous F) {M : ℝ}
    (hM : ∀ z ∈ obox (0 : Rd d) 2, |X z - F z| ≤ M) :
    lfppDistOn ξ X (obox 0 2) 0 (e₁ d) ≤ Real.exp (ξ * M) *
      lfppDistOn ξ (fun z => F ((2 : ℝ) ^ (-θ) • z)) (obox (0 : Rd d) (2 * (2 : ℝ) ^ θ)) 0
        (((2 : ℝ) ^ θ) • e₁ d) := by
  set r : ℝ := (2 : ℝ) ^ (-θ) with hr
  have hrpos : 0 < r := by positivity
  have hrinv : r⁻¹ = (2 : ℝ) ^ θ := by rw [hr, Real.rpow_neg (by norm_num), inv_inv]
  have hr1 : r ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by linarith)
  have h1 := lfppDistOn_le_exp_mul (ζ := ξ) (x := (0 : Rd d)) (y := e₁ d) hX hF hM
  rw [abs_of_pos hξ] at h1
  have hsim := lfppDistOn_sim_image (LinearIsometryEquiv.refl ℝ (Rd d)) (0 : Rd d) hrpos ξ F
    (obox (0 : Rd d) (2 * (2 : ℝ) ^ θ)) 0 (((2 : ℝ) ^ θ) • e₁ d)
  simp only [LinearIsometryEquiv.coe_refl, id, zero_add, smul_zero] at hsim
  have himg : (fun z : Rd d => r • z) '' obox (0 : Rd d) (2 * (2 : ℝ) ^ θ) = obox 0 2 := by
    have := image_obox_smul_add (x₀ := (0 : Rd d)) (c := (0 : Rd d)) hrpos (2 * (2 : ℝ) ^ θ)
    simp only [zero_add, smul_zero] at this
    rw [this, ← hrinv, show r * (2 * r⁻¹) = 2 by field_simp]
  have hpt : r • (((2 : ℝ) ^ θ) • e₁ d) = e₁ d := by
    rw [smul_smul, ← hrinv, mul_inv_cancel₀ hrpos.ne', one_smul]
  rw [himg, hpt] at hsim
  have hnn : 0 ≤ lfppDistOn ξ (fun z => F (r • z)) (obox (0 : Rd d) (2 * (2 : ℝ) ^ θ)) 0
      (((2 : ℝ) ^ θ) • e₁ d) := lfppDistOn_nonneg _ _ _ _ _
  calc lfppDistOn ξ X (obox 0 2) 0 (e₁ d) ≤ Real.exp (ξ * M) * lfppDistOn ξ F (obox 0 2) 0 (e₁ d) := h1
    _ = Real.exp (ξ * M) * (r * lfppDistOn ξ (fun z => F (r • z))
          (obox (0 : Rd d) (2 * (2 : ℝ) ^ θ)) 0 (((2 : ℝ) ^ θ) • e₁ d)) := by rw [hsim]
    _ ≤ _ := by
        apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
        nlinarith

/-- **SV-10.10, upper point bridge, concrete** (stationary convolution field):
`b_{n+θ} ≤ K_f b_n` for all `n ∈ ℕ`, `θ ∈ [0,1]`, where `b_t` is the lower
`q`-quantile of `D_t(0,e₁;B₂)`. Inputs: (2.10), Lemma 2.5(1) at depth `≤ 1`, (7.4)
for the dilated reference geometries, and `B_n ≤ K₁ b_n` (SV-10.8). -/
theorem s10_point_fractional_upper_conv {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {ρ : Mollifier d}
    {H X : ℝ≥0 → Ω → C(Space d, ℝ)} {F : CutoffPair → Ω → C(Space d, ℝ)}
    (h210 : ConvolutionDecompositionInput P ρ H X F)
    {Rρ : ℝ} (hRρ : 0 < Rρ) (hSupport : ∀ z, Rρ ≤ ‖z‖ → ρ.1 z = 0)
    (hXm : ∀ t : ℝ≥0, ∀ x, Measurable (fun ω => X t ω x))
    (hHm : ∀ t : ℝ≥0, ∀ x, Measurable (fun ω => H t ω x))
    (hE21 : E21RealDepthSupMomentInput P H)
    {ξ : ℝ} (hξ : 0 < ξ) {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (B : ℕ → ℝ) (hB : ∀ n, 0 < B n) {p : ℝ} (hp : 0 < p)
    (hmom : S07DilatedReferenceMomentInput P X ξ B p)
    {K₁ : ℝ} (hK₁ : 0 < K₁)
    (hBb : ∀ n : ℕ, B n ≤ K₁ * LQGMetric.lowerQuantile
      (P.map fun ω => lfppDistOn ξ (X n ω) (obox 0 2) 0 (e₁ d)) (ENNReal.ofReal q)) :
    ∃ Kf : ℝ, 0 < Kf ∧ ∀ (n : ℕ) (θ : ℝ≥0), θ ≤ 1 →
      LQGMetric.lowerQuantile (P.map fun ω => lfppDistOn ξ (X ((n : ℝ≥0) + θ) ω) (obox 0 2) 0
          (e₁ d)) (ENNReal.ofReal q) ≤
        Kf * LQGMetric.lowerQuantile
          (P.map fun ω => lfppDistOn ξ (X n ω) (obox 0 2) 0 (e₁ d)) (ENNReal.ofReal q) := by
  classical
  set ε := (1 - q) / 2 with hε
  have hεpos : 0 < ε := by rw [hε]; linarith
  -- the bounded-depth coarse supremum
  set T : Set (Space d) := cbox (0 : Space d) (2 + Rρ) with hT
  have hTc : IsCompact T := isCompact_cbox _ _
  have hTne : T.Nonempty := ⟨0, fun i => by simp only [PiLp.zero_apply, sub_zero, abs_zero]; positivity⟩
  have : CompactSpace T := isCompact_iff_compactSpace.mp hTc
  have : Nonempty T := hTne.to_subtype
  set Sup : ℝ≥0 → Ω → ℝ := fun t ω => ⨆ x : T, |H t ω x| with hSup
  have hSupbd : ∀ t ω, ∀ x ∈ T, |H t ω x| ≤ Sup t ω := by
    intro t ω x hx
    have hbdd : BddAbove (Set.range fun y : T => |H t ω y|) :=
      (isCompact_range ((H t ω).continuous.comp continuous_subtype_val).abs).bddAbove
    exact le_ciSup hbdd ⟨x, hx⟩
  obtain ⟨C₁, hC₁, hmomH⟩ := hE21 1 (2 + Rρ) one_pos (by positivity)
  set M := max 0 (2 * C₁ + Real.log (1 / ε)) with hM
  have hM0 : 0 ≤ M := le_max_left _ _
  have hSupP : ∀ θ : ℝ≥0, θ ≤ 1 → P {ω | M < Sup θ ω} ≤ ENNReal.ofReal ε := by
    intro θ hθ
    have hint := (hmomH θ).1
    have hle := (hmomH θ).2
    simp only [one_mul] at hint hle
    have hmark := mul_meas_ge_le_integral_of_nonneg
      (ae_of_all _ fun ω => (Real.exp_pos (⨆ x : cbox (0 : Space d) (2 + Rρ), |H θ ω x|)).le)
      hint (Real.exp M)
    have hsub : {ω | M < Sup θ ω} ⊆
        {ω | Real.exp M ≤ Real.exp (⨆ x : cbox (0 : Space d) (2 + Rρ), |H θ ω x|)} :=
      fun ω hω => Real.exp_le_exp.mpr (le_of_lt hω)
    rw [← ofReal_measureReal]
    apply ENNReal.ofReal_le_ofReal
    have hθr : (θ : ℝ) ≤ 1 := by exact_mod_cast hθ
    have hexp2 : Real.exp (C₁ * ((θ : ℝ) + 1)) ≤ Real.exp (2 * C₁) :=
      Real.exp_le_exp.mpr (by nlinarith)
    have hstep : Real.exp M * P.real {ω | M < Sup θ ω} ≤ Real.exp (2 * C₁) :=
      (mul_le_mul_of_nonneg_left (measureReal_mono hsub) (Real.exp_pos _).le).trans
        (hmark.trans (hle.trans hexp2))
    have hMge : 2 * C₁ + Real.log (1 / ε) ≤ M := le_max_right _ _
    have hexpM : Real.exp (2 * C₁) / ε ≤ Real.exp M := by
      calc Real.exp (2 * C₁) / ε = Real.exp (2 * C₁ + Real.log (1 / ε)) := by
            rw [Real.exp_add, Real.exp_log (by positivity)]; field_simp
        _ ≤ Real.exp M := Real.exp_le_exp.mpr hMge
    rw [div_le_iff₀ hεpos] at hexpM
    have hP0 := measureReal_nonneg (μ := P) (s := {ω | M < Sup θ ω})
    nlinarith [Real.exp_pos M]
  -- the Markov threshold for the dilated reference distances
  obtain ⟨K, hK⟩ := hmom
  set Tt := (|K| / ε + 1) ^ (1 / p) with hTt
  have hTtpos : 0 < Tt := Real.rpow_pos_of_pos (by positivity) _
  have hTtp : Tt ^ p = |K| / ε + 1 := by
    rw [hTt, ← Real.rpow_mul (by positivity), show 1 / p * p = 1 by field_simp, Real.rpow_one]
  have hKT : K / Tt ^ p ≤ ε := by
    rw [hTtp, div_le_iff₀ (by positivity)]
    have := le_abs_self K
    have : |K| = |K| / ε * ε := by field_simp
    nlinarith [abs_nonneg K]
  refine ⟨Real.exp (ξ * (3 * M)) * Tt * K₁, by positivity, fun n θ hθ => ?_⟩
  set bn := LQGMetric.lowerQuantile
    (P.map fun ω => lfppDistOn ξ (X n ω) (obox 0 2) 0 (e₁ d)) (ENNReal.ofReal q) with hbn
  set pp : CutoffPair := ⟨((θ : ℝ≥0), (n : ℝ≥0) + θ), le_add_self⟩ with hpp
  set Null : Set Ω := {ω | ¬ (X pp.1.2 ω = coarseConvolution ρ (fun t => H t ω) pp.1.1 pp.1.2 +
    F pp ω)} with hNull
  have hNull0 : P Null = 0 := ae_iff.mp (h210 pp).1
  set Dp : Ω → ℝ := fun ω => lfppDistOn ξ (fun z => F pp ω ((2 : ℝ) ^ (-(θ : ℝ)) • z))
    (obox (0 : Rd d) (2 * (2 : ℝ) ^ (θ : ℝ))) 0 (((2 : ℝ) ^ (θ : ℝ)) • e₁ d) with hDp
  have hlaw : P {ω | Tt * B n < Dp ω} = P {ω | Tt * B n < lfppDistOn ξ (X n ω)
      (obox (0 : Rd d) (2 * (2 : ℝ) ^ (θ : ℝ))) 0 (((2 : ℝ) ^ (θ : ℝ)) • e₁ d)} := by
    have hid := (h210 pp).2.2 0
    have he : pp.1.2 - pp.1.1 = (n : ℝ≥0) := by simp [hpp]
    rw [he] at hid
    have hset : MeasurableSet {g : C(Space d, ℝ) | Tt * B n < lfppDistOn ξ g
        (obox (0 : Rd d) (2 * (2 : ℝ) ^ (θ : ℝ))) 0 (((2 : ℝ) ^ (θ : ℝ)) • e₁ d)} :=
      measurableSet_lt measurable_const (measurable_lfppDistOn_continuousMap
        (HigherDimLFPP.DGZ.isOpen_obox _ _) ξ _ _)
    have := hid.measure_mem_eq hset
    have hpull : ∀ ω, (⇑(fieldPullback (dyadicScale pp.1.1).1 0 (F pp ω)) : Space d → ℝ) =
        fun z => F pp ω ((2 : ℝ) ^ (-(θ : ℝ)) • z) := by
      intro ω; funext z
      simp only [fieldPullback, ContinuousMap.coe_mk, zero_add, dyadicScale, hpp]
    simp only [preimage, mem_ofPred_eq, hpull] at this
    exact this
  have hmark : P {ω | Tt * B n < lfppDistOn ξ (X n ω)
      (obox (0 : Rd d) (2 * (2 : ℝ) ^ (θ : ℝ))) 0 (((2 : ℝ) ^ (θ : ℝ)) • e₁ d)} ≤
      ENNReal.ofReal ε := by
    rw [← ofReal_measureReal]
    exact ENNReal.ofReal_le_ofReal ((s10_markov_power (fun ω => lfppDistOn_nonneg _ _ _ _ _)
      hp (hB n) hTtpos (hK n θ hθ).1 (hK n θ hθ).2).trans hKT)
  apply s10_lowerQuantile_le_of_le (measurable_lfppDistOn
    (H := fun z ω => X ((n : ℝ≥0) + θ) ω z) (fun ω => (X _ ω).continuous) (fun z => hXm _ z)
    (HigherDimLFPP.DGZ.isOpen_obox _ _) ξ _ _) (ENNReal.ofReal_pos.mpr hq0)
    (ENNReal.ofReal_lt_one.mpr hq1)
  apply s10_prob_le_of_bad (measurable_lfppDistOn
    (H := fun z ω => X ((n : ℝ≥0) + θ) ω z) (fun ω => (X _ ω).continuous) (fun z => hXm _ z)
    (HigherDimLFPP.DGZ.isOpen_obox _ _) ξ _ _) hq1.le
  have hsub : {ω | Real.exp (ξ * (3 * M)) * Tt * K₁ * bn <
      lfppDistOn ξ (X ((n : ℝ≥0) + θ) ω) (obox 0 2) 0 (e₁ d)} ⊆
      ({ω | M < Sup θ ω} ∪ Null) ∪ {ω | Tt * B n < Dp ω} := by
    intro ω hω
    by_contra hnot
    simp only [mem_union, mem_ofPred_eq, not_or, not_lt] at hnot hω
    obtain ⟨⟨hSω, hsplit⟩, hDω⟩ := hnot
    have hsplit' : X pp.1.2 ω = coarseConvolution ρ (fun t => H t ω) pp.1.1 pp.1.2 + F pp ω := by
      simpa [hNull] using hsplit
    have hco : ∀ z ∈ obox (0 : Rd d) 2, |X ((n : ℝ≥0) + θ) ω z - F pp ω z| ≤ 3 * M := by
      intro z hz
      have hzT : z ∈ T := fun i => by have := hz i; linarith
      have hHz : |H θ ω z| ≤ M := (hSupbd θ ω z hzT).trans hSω
      have hdev := mollified_ofCont_deviation_le ρ (dyadicScale ((n : ℝ≥0) + θ)) (H θ ω) z
        (b := 2 * M) (fun y hy => by
          have hdist := norm_sub_lt_of_mollifierTest_ne_zero ρ (dyadicScale ((n : ℝ≥0) + θ))
            hSupport hy
          have hscale : (dyadicScale ((n : ℝ≥0) + θ)).1 ≤ 1 := by
            change (2 : ℝ) ^ (-(((n : ℝ≥0) + θ : ℝ≥0) : ℝ)) ≤ 1
            exact Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by
              have := ((n : ℝ≥0) + θ).2; linarith)
          have hd' : ‖z - y‖ ≤ Rρ := hdist.le.trans (mul_le_of_le_one_right hRρ.le hscale)
          have hyT : y ∈ T := by
            intro i
            have hi := HigherDimLFPP.DGZ.abs_apply_le_norm (z - y) i
            rw [PiLp.sub_apply] at hi
            have hzi := hz i
            simp only [PiLp.zero_apply, sub_zero] at hzi ⊢
            have := abs_sub_abs_le_abs_sub (y i) (z i)
            rw [abs_sub_comm] at hi
            linarith
          have hHy : |H θ ω y| ≤ M := (hSupbd θ ω y hyT).trans hSω
          calc |H θ ω y - H θ ω z| ≤ |H θ ω y| + |H θ ω z| := abs_sub _ _
            _ ≤ 2 * M := by linarith)
      have hX : X ((n : ℝ≥0) + θ) ω z = coarseConvolution ρ (fun t => H t ω) θ
          ((n : ℝ≥0) + θ) z + F pp ω z := by
        have := congrArg (fun f : C(Space d, ℝ) => f z) hsplit'
        simpa only [hpp, ContinuousMap.add_apply] using this
      rw [hX, add_sub_cancel_right]
      have hc' : coarseConvolution ρ (fun t => H t ω) θ ((n : ℝ≥0) + θ) z =
          mollifiedField ρ (dyadicScale ((n : ℝ≥0) + θ)) (HigherDimLQGMetric.ofCont (H θ ω)) z := rfl
      rw [hc']
      have := abs_sub_abs_le_abs_sub
        (mollifiedField ρ (dyadicScale ((n : ℝ≥0) + θ)) (HigherDimLQGMetric.ofCont (H θ ω)) z)
        (H θ ω z)
      linarith
    have hsp := s10_point_split_upper hξ θ.2 (X ((n : ℝ≥0) + θ) ω) (F pp ω)
      (X _ ω).continuous (F pp ω).continuous hco
    have hBbn := hBb n
    have hE := Real.exp_pos (ξ * (3 * M))
    have h1 : lfppDistOn ξ (X ((n : ℝ≥0) + θ) ω) (obox 0 2) 0 (e₁ d) ≤
        Real.exp (ξ * (3 * M)) * (Tt * B n) := hsp.trans (mul_le_mul_of_nonneg_left hDω hE.le)
    have h2 : Real.exp (ξ * (3 * M)) * (Tt * B n) ≤ Real.exp (ξ * (3 * M)) * Tt * K₁ * bn := by
      have := mul_le_mul_of_nonneg_left hBbn (mul_nonneg hE.le hTtpos.le)
      nlinarith
    linarith
  calc _ ≤ P (({ω | M < Sup θ ω} ∪ Null) ∪ {ω | Tt * B n < Dp ω}) := measure_mono hsub
    _ ≤ P {ω | M < Sup θ ω} + P Null + P {ω | Tt * B n < Dp ω} :=
        (measure_union_le _ _).trans (add_le_add (measure_union_le _ _) le_rfl)
    _ ≤ ENNReal.ofReal ε + 0 + ENNReal.ofReal ε := by
        rw [hNull0, hlaw]
        exact add_le_add (add_le_add (hSupP θ hθ) le_rfl) hmark
    _ = ENNReal.ofReal (1 - q) := by
        rw [add_zero, ← ENNReal.ofReal_add hεpos.le hεpos.le]
        congr 1; rw [hε]; ring

/-- **SV-10.10, lower point bridge, concrete**: `k_frac b_n ≤ b_{n+θ}` from the
concrete crossing bridge, (5.1) at real cutoffs (`c_t ≤ J b_t`, the same finite
concatenation at every real cutoff) and Theorem 10.3 at integer cutoffs
(`κ b_n ≤ c_n`). -/
theorem s10_point_fractional_lower_conv (b c : ℝ≥0 → ℝ) {J κ k' : ℝ} (hJ : 0 < J)
    (hk' : 0 < k')
    (h51 : ∀ t, c t ≤ J * b t) (h103 : ∀ n : ℕ, κ * b n ≤ c n)
    (hbridge : ∀ (n : ℕ) (θ : ℝ≥0), θ ≤ 1 → k' * c n ≤ c ((n : ℝ≥0) + θ)) :
    ∀ (n : ℕ) (θ : ℝ≥0), θ ≤ 1 → (k' * κ / J) * b n ≤ b ((n : ℝ≥0) + θ) := by
  intro n θ hθ
  have h1 := h51 ((n : ℝ≥0) + θ)
  have h2 := hbridge n θ hθ
  have h3 := mul_le_mul_of_nonneg_left (h103 n) hk'.le
  rw [div_mul_eq_mul_div, div_le_iff₀ hJ]
  nlinarith

/-- **SV-10.11, inverse moments, concrete** (stationary convolution field, the
shells `B_{2R} \ B_R`, e.g. the reference shell or the I05 annulus with `R = 1/4`):
for every `q' > 0`, `E[(b_t / D_t(across))^{q'}]` is bounded uniformly over all
real `t ≥ 0`. Pointwise, `b_{n+θ}/D_{n+θ} ≤ 2K_fK e^{3ξ sup|H_θ|} · C_n/D^{fine}`
(split, `b_{n+θ} ≤ K_f b_n ≤ K_f K C_n`); Cauchy–Schwarz separates the coarse
exponential moment (Lemma 2.5(1)) from the inverse moment of the thin-shell
crossing of the fine field, which has the law of the thin-shell crossing at cutoff
`n` ((2.10)) and the uniform inverse moments of Lemma 5.2 (`s10_inverse_moment_of_tail`).
-/
theorem s10_real_inverse_moment_conv {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] (hd : 0 < d) {ρ : Mollifier d}
    {H X : ℝ≥0 → Ω → C(Space d, ℝ)} {F : CutoffPair → Ω → C(Space d, ℝ)}
    (h210 : ConvolutionDecompositionInput P ρ H X F)
    {Rρ : ℝ} (hRρ : 0 < Rρ) (hSupport : ∀ z, Rρ ≤ ‖z‖ → ρ.1 z = 0)
    (hXm : ∀ t : ℝ≥0, ∀ x, Measurable (fun ω => X t ω x))
    (hHm : ∀ t : ℝ≥0, ∀ x, Measurable (fun ω => H t ω x))
    (hFm : ∀ q : CutoffPair, ∀ x, Measurable (fun ω => F q ω x))
    (hE21 : E21RealDepthSupMomentInput P H)
    {ξ : ℝ} (hξ : 0 < ξ) {R : ℝ} (hR : 0 < R)
    (Cn : ℕ → ℝ) (hCn : ∀ n, 0 < Cn n)
    (htail0 : S05InverseCrossingTailInput P
      (fun n ω => acrossDist ξ (X n ω) 0 (2 * R) (Real.sqrt 2 * R)) Cn)
    (htail1 : S05InverseCrossingTailInput P
      (fun n ω => acrossDist ξ (X n ω) 0 (2 * Real.sqrt 2 * R) (2 * R)) Cn)
    (b : ℝ≥0 → ℝ) (hb : ∀ t, 0 < b t) {Kf K : ℝ} (hKf : 0 < Kf) (hK : 0 < K)
    (hfrac : ∀ (n : ℕ) (θ : ℝ≥0), θ ≤ 1 → b ((n : ℝ≥0) + θ) ≤ Kf * b n)
    (hbC : ∀ n : ℕ, b n ≤ K * Cn n) {q' : ℝ} (hq' : 0 < q') :
    ∃ Kq : ℝ≥0∞, Kq < ⊤ ∧ ∀ t : ℝ≥0,
      (∫⁻ ω, ENNReal.ofReal (b t / acrossDist ξ (X t ω) 0 (2 * R) R) ^ q' ∂P) ≤ Kq := by
  classical
  -- the thin-shell inverse moments at integer cutoffs (Lemma 5.2)
  have hthin_mom : ∀ (A₁ A₂ : ℝ), A₂ < A₁ → 0 ≤ A₂ →
      S05InverseCrossingTailInput P (fun n ω => acrossDist ξ (X n ω) 0 A₁ A₂) Cn →
      ∃ M : ℝ, 0 < M ∧ ∀ n : ℕ,
        Integrable (fun ω => (Cn n / acrossDist ξ (X n ω) 0 A₁ A₂) ^ (2 * q')) P ∧
        (∫ ω, (Cn n / acrossDist ξ (X n ω) 0 A₁ A₂) ^ (2 * q') ∂P) ≤ M := by
    intro A₁ A₂ hA hA2 htl
    obtain ⟨CA, hCA, cA, hcA, tA, htA, hti⟩ := htl
    exact s10_inverse_moment_of_tail (ι := ℕ) P Cn (fun n ω => acrossDist ξ (X n ω) 0 A₁ A₂)
      hCn (fun n ω => acrossDist_pos hd (X n ω).continuous hA2 hA)
      (fun n => measurable_acrossDist (fun ω => (X n ω).continuous) (hXm n) ξ 0 A₁ A₂)
      hCA hcA htA hti (by positivity)
  have hs2 : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hs2' : 1 < Real.sqrt 2 := by
    rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hs2'' : Real.sqrt 2 < 2 := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  obtain ⟨M₀, hM₀, hm₀⟩ := hthin_mom (2 * R) (Real.sqrt 2 * R) (by nlinarith) (by positivity) htail0
  obtain ⟨M₁, hM₁, hm₁⟩ := hthin_mom (2 * Real.sqrt 2 * R) (2 * R) (by nlinarith) (by positivity)
    htail1
  -- the coarse exponential moment
  obtain ⟨C₁, hC₁, hmomH⟩ := hE21 (2 * q' * (3 * ξ)) (2 * R + Rρ) (by positivity) (by positivity)
  set T : Set (Space d) := cbox (0 : Space d) (2 * R + Rρ) with hT
  have hTc : IsCompact T := isCompact_cbox _ _
  have hTne : T.Nonempty := ⟨0, fun i => by simp only [PiLp.zero_apply, sub_zero, abs_zero]; positivity⟩
  have : CompactSpace T := isCompact_iff_compactSpace.mp hTc
  have : Nonempty T := hTne.to_subtype
  set Sup : ℝ≥0 → Ω → ℝ := fun t ω => ⨆ x : T, |H t ω x| with hSup
  have hSupm : ∀ t, Measurable (Sup t) := fun t => LQGMetric.DDDF.measurable_iSup_of_continuous
    (X := fun (x : T) ω => |H t ω x|)
    (fun ω => ((H t ω).continuous.comp continuous_subtype_val).abs) (fun x => (hHm t x).abs)
  have hSupbd : ∀ t ω, ∀ x ∈ T, |H t ω x| ≤ Sup t ω := by
    intro t ω x hx
    have hbdd : BddAbove (Set.range fun y : T => |H t ω y|) :=
      (isCompact_range ((H t ω).continuous.comp continuous_subtype_val).abs).bddAbove
    exact le_ciSup hbdd ⟨x, hx⟩
  set A := 2 * Kf * K with hA
  have hApos : 0 < A := by positivity
  set KW : ℝ≥0∞ := ENNReal.ofReal (A ^ (2 * q')) * ENNReal.ofReal (Real.exp (C₁ * 2)) with hKW
  set KF : ℝ≥0∞ := ENNReal.ofReal (max M₀ M₁) with hKF
  refine ⟨KW ^ (1 / (2 : ℝ)) * KF ^ (1 / (2 : ℝ)), by
    apply ENNReal.mul_lt_top <;> apply ENNReal.rpow_lt_top_of_nonneg (by norm_num) <;>
      simp [hKW, hKF, ENNReal.mul_eq_top], fun t => ?_⟩
  set n := ⌊(t : ℝ)⌋₊ with hn
  set θ : ℝ≥0 := t - (n : ℝ≥0) with hθ
  have hnt : (n : ℝ≥0) ≤ t := by
    have h : ((n : ℝ)) ≤ (t : ℝ) := Nat.floor_le t.2
    exact_mod_cast h
  have htn : t = (n : ℝ≥0) + θ := by rw [hθ, add_tsub_cancel_of_le hnt]
  have hθ1 : θ ≤ 1 := by
    have h1 : (t : ℝ) < (n : ℝ) + 1 := Nat.lt_floor_add_one (t : ℝ)
    have : (θ : ℝ) = (t : ℝ) - n := by rw [hθ, NNReal.coe_sub hnt]; simp
    have h2 : (θ : ℝ) ≤ 1 := by rw [this]; linarith
    exact_mod_cast h2
  set pp : CutoffPair := ⟨((θ : ℝ≥0), (n : ℝ≥0) + θ), le_add_self⟩ with hpp
  set Good : Set Ω := {ω | X pp.1.2 ω = coarseConvolution ρ (fun t => H t ω) pp.1.1 pp.1.2 +
    F pp ω} with hGood
  have hGood1 : ∀ᵐ ω ∂P, ω ∈ Good := (h210 pp).1
  set r : ℝ := (2 : ℝ) ^ (-(θ : ℝ)) with hr
  have hr12 : (1 / 2 : ℝ) ≤ r := by
    calc (1 / 2 : ℝ) = (2 : ℝ) ^ (-(1 : ℝ)) := by rw [Real.rpow_neg_one]; norm_num
      _ ≤ r := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by
          have : (θ : ℝ) ≤ 1 := by exact_mod_cast hθ1
          linarith)
  set Thin : Ω → ℝ := fun ω => acrossDist ξ (fun z => F pp ω (r • z)) 0
    (s10ThinOuter R θ) (s10ThinInner R θ) with hThin
  have hthin_ord : s10ThinInner R θ < s10ThinOuter R θ ∧ 0 ≤ s10ThinInner R θ := by
    unfold s10ThinInner s10ThinOuter
    split_ifs <;> constructor <;> nlinarith [hs2', hs2'', hR]
  have hThinpos : ∀ ω, 0 < Thin ω := fun ω => acrossDist_pos hd
    ((F pp ω).continuous.comp (continuous_const_smul r)) hthin_ord.2 hthin_ord.1
  -- the pointwise product bound
  set W : Ω → ℝ≥0∞ := fun ω => ENNReal.ofReal (A * Real.exp (3 * ξ * Sup θ ω)) with hW
  set Fz : Ω → ℝ≥0∞ := fun ω => if ω ∈ Good then ENNReal.ofReal (Cn n / Thin ω) else ⊤ with hFz
  have hZ : ∀ ω, ENNReal.ofReal (b t / acrossDist ξ (X t ω) 0 (2 * R) R) ≤ W ω * Fz ω := by
    intro ω
    by_cases hω : ω ∈ Good
    · simp only [hFz, if_pos hω, hW]
      rw [← ENNReal.ofReal_mul (by positivity)]
      apply ENNReal.ofReal_le_ofReal
      have hsplit' : X pp.1.2 ω = coarseConvolution ρ (fun t => H t ω) pp.1.1 pp.1.2 + F pp ω :=
        hω
      have hco : ∀ z ∈ cbox (0 : Rd d) (2 * R), |F pp ω z - X t ω z| ≤ 3 * Sup θ ω := by
        intro z hz
        have hzT : z ∈ T := fun i => by have := hz i; linarith
        have hHz : |H θ ω z| ≤ Sup θ ω := hSupbd θ ω z hzT
        have hdev := mollified_ofCont_deviation_le ρ (dyadicScale ((n : ℝ≥0) + θ)) (H θ ω) z
          (b := 2 * Sup θ ω) (fun y hy => by
            have hdist := norm_sub_lt_of_mollifierTest_ne_zero ρ (dyadicScale ((n : ℝ≥0) + θ))
              hSupport hy
            have hscale : (dyadicScale ((n : ℝ≥0) + θ)).1 ≤ 1 := by
              change (2 : ℝ) ^ (-(((n : ℝ≥0) + θ : ℝ≥0) : ℝ)) ≤ 1
              exact Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by
                have := ((n : ℝ≥0) + θ).2; linarith)
            have hd' : ‖z - y‖ ≤ Rρ := hdist.le.trans (mul_le_of_le_one_right hRρ.le hscale)
            have hyT : y ∈ T := by
              intro i
              have hi := HigherDimLFPP.DGZ.abs_apply_le_norm (z - y) i
              rw [PiLp.sub_apply] at hi
              have hzi := hz i
              simp only [PiLp.zero_apply, sub_zero] at hzi ⊢
              have := abs_sub_abs_le_abs_sub (y i) (z i)
              rw [abs_sub_comm] at hi
              linarith
            have hHy : |H θ ω y| ≤ Sup θ ω := hSupbd θ ω y hyT
            calc |H θ ω y - H θ ω z| ≤ |H θ ω y| + |H θ ω z| := abs_sub _ _
              _ ≤ 2 * Sup θ ω := by linarith)
        have hX : X t ω z = coarseConvolution ρ (fun t => H t ω) θ ((n : ℝ≥0) + θ) z + F pp ω z := by
          have := congrArg (fun f : C(Space d, ℝ) => f z) hsplit'
          rw [htn]
          simpa only [hpp, ContinuousMap.add_apply] using this
        rw [hX]
        have hc' : coarseConvolution ρ (fun t => H t ω) θ ((n : ℝ≥0) + θ) z =
            mollifiedField ρ (dyadicScale ((n : ℝ≥0) + θ)) (HigherDimLQGMetric.ofCont (H θ ω)) z := rfl
        rw [hc']
        have := abs_sub_abs_le_abs_sub
          (mollifiedField ρ (dyadicScale ((n : ℝ≥0) + θ)) (HigherDimLQGMetric.ofCont (H θ ω)) z)
          (H θ ω z)
        rw [show F pp ω z - (mollifiedField ρ (dyadicScale ((n : ℝ≥0) + θ))
          (HigherDimLQGMetric.ofCont (H θ ω)) z + F pp ω z) = -(mollifiedField ρ
            (dyadicScale ((n : ℝ≥0) + θ)) (HigherDimLQGMetric.ofCont (H θ ω)) z) by ring, abs_neg]
        linarith
      have hθ0' : (0 : ℝ) ≤ (θ : ℝ) := θ.2
      have hθ1' : (θ : ℝ) ≤ 1 := by exact_mod_cast hθ1
      have hsl := s10_crossing_split_lower hd hξ hR hθ0' hθ1' (X t ω) (F pp ω)
        (X t ω).continuous (F pp ω).continuous hco
      -- `cross ≥ e^{-3ξ Sup} (1/2) Thin`
      have hcross : Real.exp (-(ξ * (3 * Sup θ ω))) * (1 / 2) * Thin ω ≤
          acrossDist ξ (X t ω) 0 (2 * R) R := by
        refine le_trans ?_ hsl
        apply mul_le_mul_of_nonneg_right _ (hThinpos ω).le
        exact mul_le_mul_of_nonneg_left hr12 (Real.exp_pos _).le
      have hcpos : 0 < acrossDist ξ (X t ω) 0 (2 * R) R :=
        acrossDist_pos hd (X t ω).continuous hR.le (by linarith)
      have hbt : b t ≤ Kf * K * Cn n := by
        rw [htn]
        calc b ((n : ℝ≥0) + θ) ≤ Kf * b n := hfrac n θ hθ1
          _ ≤ Kf * (K * Cn n) := mul_le_mul_of_nonneg_left (hbC n) hKf.le
          _ = Kf * K * Cn n := by ring
      rw [div_le_iff₀ hcpos]
      have hTh := hThinpos ω
      have hE : Real.exp (3 * ξ * Sup θ ω) * Real.exp (-(ξ * (3 * Sup θ ω))) = 1 := by
        rw [← Real.exp_add]; ring_nf; exact Real.exp_zero
      calc b t ≤ Kf * K * Cn n := hbt
        _ = A * Real.exp (3 * ξ * Sup θ ω) * (Cn n / Thin ω) *
            (Real.exp (-(ξ * (3 * Sup θ ω))) * (1 / 2) * Thin ω) := by
            have key : A * Real.exp (3 * ξ * Sup θ ω) * (Cn n / Thin ω) *
                (Real.exp (-(ξ * (3 * Sup θ ω))) * (1 / 2) * Thin ω) =
                A / 2 * Cn n * (Real.exp (3 * ξ * Sup θ ω) *
                  Real.exp (-(ξ * (3 * Sup θ ω)))) * (Thin ω / Thin ω) := by ring
            rw [key, hE, div_self hTh.ne', hA]; ring
        _ ≤ A * Real.exp (3 * ξ * Sup θ ω) * (Cn n / Thin ω) *
            acrossDist ξ (X t ω) 0 (2 * R) R :=
            mul_le_mul_of_nonneg_left hcross (by have := hCn n; positivity)
    · simp only [hFz, if_neg hω, hW]
      rw [ENNReal.mul_top (by simp only [ne_eq, ENNReal.ofReal_eq_zero, not_le]; positivity)]
      exact le_top
  -- measurability
  have hWm : Measurable W :=
    (((Real.measurable_exp.comp (measurable_const.mul (hSupm θ))).const_mul A)).ennreal_ofReal
  have hThinm : Measurable Thin := measurable_acrossDist (H := fun z ω => F pp ω (r • z))
    (fun ω => (F pp ω).continuous.comp (continuous_const_smul r)) (fun z => hFm pp _) ξ 0 _ _
  have hFz_ae : Fz =ᵐ[P] fun ω => ENNReal.ofReal (Cn n / Thin ω) := by
    filter_upwards [hGood1] with ω hω
    simp only [hFz, if_pos hω]
  have hFzm : AEMeasurable Fz P :=
    ((measurable_const.div hThinm).ennreal_ofReal).aemeasurable.congr hFz_ae.symm
  have hcs := s10_split_lintegral_moment P hWm.aemeasurable hFzm hZ hq'
  -- the coarse exponential moment
  have hW2 : (∫⁻ ω, W ω ^ (2 * q') ∂P) ≤ KW := by
    have hθr : (θ : ℝ) ≤ 1 := by exact_mod_cast hθ1
    have hpt : ∀ ω, W ω ^ (2 * q') = ENNReal.ofReal (A ^ (2 * q')) *
        ENNReal.ofReal (Real.exp (2 * q' * (3 * ξ) * Sup θ ω)) := by
      intro ω
      simp only [hW]
      rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity),
        Real.mul_rpow hApos.le (Real.exp_pos _).le, ← Real.exp_mul,
        ENNReal.ofReal_mul (by positivity)]
      congr 2; ring
    simp_rw [hpt]
    have hmeasE : Measurable fun ω => ENNReal.ofReal (Real.exp (2 * q' * (3 * ξ) * Sup θ ω)) :=
      (Real.measurable_exp.comp ((hSupm θ).const_mul _)).ennreal_ofReal
    rw [lintegral_const_mul _ hmeasE, hKW]
    gcongr
    have hint := (hmomH θ).1
    have hle := (hmomH θ).2
    rw [← ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun ω => (Real.exp_pos _).le)]
    apply ENNReal.ofReal_le_ofReal
    refine hle.trans (Real.exp_le_exp.mpr ?_)
    nlinarith
  -- the fine inverse moment, through the law of the fine field
  have hF2 : (∫⁻ ω, Fz ω ^ (2 * q') ∂P) ≤ KF := by
    rw [lintegral_congr_ae (hFz_ae.mono fun ω hω => by rw [hω])]
    have hpt : ∀ ω, ENNReal.ofReal (Cn n / Thin ω) ^ (2 * q') =
        ENNReal.ofReal ((Cn n / Thin ω) ^ (2 * q')) := fun ω =>
      ENNReal.ofReal_rpow_of_nonneg (div_nonneg (hCn n).le (hThinpos ω).le) (by positivity)
    simp_rw [hpt]
    have hid := (h210 pp).2.2 0
    have he : pp.1.2 - pp.1.1 = (n : ℝ≥0) := by simp [hpp]
    rw [he] at hid
    set u : C(Space d, ℝ) → ℝ≥0∞ := fun g => ENNReal.ofReal ((Cn n / acrossDist ξ g 0
      (s10ThinOuter R θ) (s10ThinInner R θ)) ^ (2 * q')) with hu
    have hum : Measurable u :=
      ((measurable_const.div (measurable_acrossDist_continuousMap ξ 0 _ _)).pow_const _).ennreal_ofReal
    have hlaw := (hid.comp hum).lintegral_eq
    have hpull : ∀ ω, u (fieldPullback (dyadicScale pp.1.1).1 0 (F pp ω)) =
        ENNReal.ofReal ((Cn n / Thin ω) ^ (2 * q')) := by
      intro ω
      have hf : (⇑(fieldPullback (dyadicScale pp.1.1).1 0 (F pp ω)) : Space d → ℝ) =
          fun z => F pp ω (r • z) := by
        funext z
        simp only [fieldPullback, ContinuousMap.coe_mk, zero_add, dyadicScale, hpp, hr]
      simp only [hu, hf, hThin]
    simp only [Function.comp_apply, hpull] at hlaw
    rw [hlaw]
    have hbound : ∀ (A₁ A₂ : ℝ) (Mi : ℝ), (∀ n : ℕ,
        Integrable (fun ω => (Cn n / acrossDist ξ (X n ω) 0 A₁ A₂) ^ (2 * q')) P ∧
        (∫ ω, (Cn n / acrossDist ξ (X n ω) 0 A₁ A₂) ^ (2 * q') ∂P) ≤ Mi) → Mi ≤ max M₀ M₁ →
        (∫⁻ ω, ENNReal.ofReal ((Cn n / acrossDist ξ (X n ω) 0 A₁ A₂) ^ (2 * q')) ∂P) ≤ KF := by
      intro A₁ A₂ Mi hm hMi
      rw [← ofReal_integral_eq_lintegral_ofReal (hm n).1 (ae_of_all _ fun ω => by
        apply Real.rpow_nonneg
        exact div_nonneg (hCn n).le (acrossDist_nonneg _ _ _ _ _))]
      exact ENNReal.ofReal_le_ofReal ((hm n).2.trans hMi)
    show (∫⁻ ω, u (X (n : ℝ≥0) ω) ∂P) ≤ KF
    simp only [hu]
    unfold s10ThinOuter s10ThinInner
    split_ifs
    · exact hbound _ _ M₀ hm₀ (le_max_left _ _)
    · exact hbound _ _ M₁ hm₁ (le_max_right _ _)
  calc (∫⁻ ω, ENNReal.ofReal (b t / acrossDist ξ (X t ω) 0 (2 * R) R) ^ q' ∂P)
      ≤ (∫⁻ ω, W ω ^ (2 * q') ∂P) ^ (1 / (2 : ℝ)) * (∫⁻ ω, Fz ω ^ (2 * q') ∂P) ^ (1 / (2 : ℝ)) :=
        hcs
    _ ≤ KW ^ (1 / (2 : ℝ)) * KF ^ (1 / (2 : ℝ)) := by
        gcongr

end PositiveQMetric

#print axioms PositiveQMetric.s10_crossing_split_lower
#print axioms PositiveQMetric.s10_crossing_fractional_lower_conv
#print axioms PositiveQMetric.s10_real_depth_large_gap_conv
#print axioms PositiveQMetric.s10_point_split_upper
#print axioms PositiveQMetric.s10_point_fractional_upper_conv
#print axioms PositiveQMetric.s10_point_fractional_lower_conv
#print axioms PositiveQMetric.s10_real_inverse_moment_conv
