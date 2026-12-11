import PositiveQMetric.Interfaces.I05BoundedComparison
import PositiveQMetric.S10.InverseCrossing
import PositiveQMetric.S10.FractionalConcrete
import PositiveQMetric.Bridges.F0.S03
import PositiveQMetric.S05.B_CoarseInfimum

/-!
# I05 closed through SV-10.11

`I05StationaryInverseCrossingInput` (the first inverse crossing moment of the
reference shell in stationary `b_t` units, uniformly over real cutoffs) is
derived here from §10's SV-10.11 theorems `s10_real_inverse_tail` and
`s10_real_inverse_moments` (`S10/InverseCrossing.lean`), instantiated for the
actual stationary convolution field and the reference shell (radii `1/4,1/2`).

Premises of `s10_real_inverse_tail` **proved here** for the actual field:
* `hsplit`: the exact (2.10) split at real coarse depth `θ ∈ [0,1]`
  (F-0, `Bridges.ConvolutionDecompositionInput_holds`, every sample) and §10's
  deterministic `s10_crossing_split_lower`;
* `hdom`: the dilated fine field has the law of `X_n` ((2.10) scaling), and the
  thin-shell crossing is a Borel functional;
* `hgauss`: the Gaussian lower tail of the bounded-depth coarse field, from
  Lemma 2.4/2.5 (E-21 `sharp_field_enlarged_sup_mean` and the band Gaussian
  concentration) at real depth `θ ≤ 1`.

Premises **carried** as named inputs (`I05Section10Input`): Lemma 5.2 for the two
fixed thin shells (§10's own input `S05InverseCrossingTailInput`), the integer
comparison `b_n ≤ K C_n` (SV-10.8) and the upper fractional point bridge
`b_{n+θ} ≤ K_f b_n` (SV-10.10), all for the actual stationary field.

The pinned-median transfer (XR-F01) is not needed from §10: `i05_holds` does it
with the correction bound `i05_correction_bound` (`I05Coupling.lean`).
-/

set_option autoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Metric
open scoped ENNReal NNReal

namespace PositiveQMetric.Interfaces

open Assembly HigherDimLQGMetric.DGZ
open HigherDimLFPP.DGZ (cbox)

/-! ### The carried §5/§10 inputs, for the actual stationary field -/

/-- The stationary point quantile `b_t`: the lower `q`-quantile of
`D_t(0,e₁;(-2,2)^d)` for the field `X_t`, exactly as in
`I05StationaryInverseCrossingInput`. -/
def i05PointQuantile {d : ℕ} (ξ : ℝ) {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (X : ℝ≥0 → Space d → Ω → ℝ) (q : ℝ) (t : ℝ≥0) : ℝ :=
  LQGMetric.lowerQuantile (P.map fun ω => HigherDimLFPP.lfppDistance d ξ (fun x => X t x ω))
    (ENNReal.ofReal q)

/-- Producing steps **SV-05.4–05.5**, Lemma 5.2 / (5.5), text lines 1221–1226 (the
input `S05InverseCrossingTailInput` that §10's `s10_real_inverse_tail` consumes):
"For every fixed nondegenerate annulus A,
`P[D_n(across A) < e^{-t} C_n] ≤ C_A exp(-c_A t²/log(t+2))` for sufficiently
large t, uniformly in n."
Specialization: the two fixed thin cubical shells `[√2/4, 1/2]` and `[1/2, √2/2]`
about `0` that §10 uses for the fractional part `θ` (`s10ThinInner`,
`s10ThinOuter` with `R = 1/4`), the actual stationary field at integer cutoffs,
and the envelope `C_n` of (5.2). -/
def I05ThinShellTailInput {d : ℕ} (ξ : ℝ) {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (X : ℝ≥0 → Space d → Ω → ℝ) (Cn : ℕ → ℝ) : Prop :=
  S05InverseCrossingTailInput P
      (fun n ω => acrossDist ξ (fun x => X n x ω) 0 (2 * (1 / 4)) (Real.sqrt 2 * (1 / 4))) Cn ∧
    S05InverseCrossingTailInput P
      (fun n ω => acrossDist ξ (fun x => X n x ω) 0 (2 * Real.sqrt 2 * (1 / 4)) (2 * (1 / 4)))
      Cn

/-- Producing step **SV-10.8** (Theorem 11.1 proof, text lines 2093–2096: "For
integer cutoffs, (5.1), Theorem 10.3, and `A_n ≤ B_n = R_n C_n` show
`b_n ≍ c_n ≍ C_n ≍ B_n`"), upper half `b_n ≤ K C_n`. §10 proves it abstractly as
`s10_integer_normalizer_ratios` (with `s10_theorem_10_3`), from
`S05PointCrossingComparisonInput`, `S07CrossingLargeGapInput`,
`S07SimultaneousRecordsInput`, `S07ShortBridgeInput` and the SV-10.6 data; it is
not yet instantiated for the actual field. -/
def I05IntegerComparisonInput {d : ℕ} (ξ : ℝ) {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (X : ℝ≥0 → Space d → Ω → ℝ) (q : ℝ) (Cn : ℕ → ℝ) : Prop :=
  ∃ K : ℝ, 0 < K ∧ ∀ n : ℕ, i05PointQuantile ξ P X q n ≤ K * Cn n

/-- Producing step **SV-10.10** (Theorem 11.1 proof, text lines 2114–2117: "For a
remaining fractional scale gap `u ∈ [0,1]` … The uniform point moments yield
`b_{t+u} ≤ C b_t`"), at integer `t = n`. §10 proves it as
`s10_point_fractional_upper` / `s10_point_fractional_upper_conv`, from (2.10),
Lemma 2.5(1) at depth `≤ 1`, (7.4) on the dilated reference geometries and SV-10.8;
not yet instantiated for the actual field. -/
def I05FractionalPointInput {d : ℕ} (ξ : ℝ) {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (X : ℝ≥0 → Space d → Ω → ℝ) (q : ℝ) : Prop :=
  ∃ Kf : ℝ, 0 < Kf ∧ ∀ (n : ℕ) (θ : ℝ≥0), θ ≤ 1 →
    i05PointQuantile ξ P X q (n + θ) ≤ Kf * i05PointQuantile ξ P X q n

/-- The §5/§10 results carried by the closed form of I05, for the actual
stationary convolution field of every white noise, at one high point level `q`
(the paper's "q < 1 sufficiently close to one", fixed in §5) and one envelope
`C_n` of (5.2). The realization quantifiers are those of
`I05StationaryInverseCrossingInput`. -/
def I05Section10Input (p : Parameters) : Prop :=
  letI : NeZero p.d := ⟨by have := p.dimension; omega⟩
  ExponentStatement p → 0 < Q p →
  ∀ K : NoiseKernel p.d,
    ∃ q : ℝ, 3 / 4 < q ∧ q < 1 ∧
      ∀ {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
        {W : WhiteNoiseIndex p.d → Ω → ℝ}, IsWhiteNoise P W →
        ∀ X : ℝ≥0 → Space p.d → Ω → ℝ,
          (∀ t ω, Continuous fun x => X t x ω) →
          (∀ t x, Measurable (X t x)) →
          (∀ t x, X t x =ᵐ[P] stationaryIntegral W K p.ρ t x) →
          ∃ Cn : ℕ → ℝ, (∀ n, 0 < Cn n) ∧
            I05ThinShellTailInput p.ξ.1 P X Cn ∧
            I05IntegerComparisonInput p.ξ.1 P X q Cn ∧
            I05FractionalPointInput p.ξ.1 P X q

/-! ### Helpers -/

/-- Two continuous random fields that agree almost surely at each point agree
almost surely as functions. -/
theorem i05_versions_ae_eq {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {f g : Space d → Ω → ℝ} (hf : ∀ ω, Continuous fun x => f x ω)
    (hg : ∀ ω, Continuous fun x => g x ω) (h : ∀ x, f x =ᵐ[P] g x) :
    ∀ᵐ ω ∂P, (fun x => f x ω) = fun x => g x ω := by
  obtain ⟨D, hDc, hDd⟩ := TopologicalSpace.exists_countable_dense (Space d)
  have : Countable D := hDc.to_subtype
  have h' : ∀ᵐ ω ∂P, ∀ z : D, f z ω = g z ω := ae_all_iff.2 fun z => h z
  filter_upwards [h'] with ω hω
  exact Continuous.ext_on hDd (hf ω) (hg ω) fun z hz => hω ⟨z, hz⟩

/-- **Lemma 2.4/2.5 at real depth `≤ 1`.** Gaussian lower tail of the infimum on a
ball of a band field whose lower scale is in `[1/2,1]`, with constants uniform in
the scale and in the realization. (Real-depth version of §5's
`sharp_infimum_lower_tail`, same proof.) -/
theorem i05_band_infimum_lower_tail {d : ℕ} [NeZero d] (K : NoiseKernel d) {R : ℝ}
    (hR : 0 ≤ R) :
    ∃ Kc : ℝ, 1 ≤ Kc ∧ ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
      [IsProbabilityMeasure P] {Wn : WhiteNoiseIndex d → Ω → ℝ}, IsWhiteNoise P Wn →
      ∀ {a : ℝ}, 0 < a → a ≤ 1 → 1 / 2 ≤ a → ∀ {H : Space d → Ω → ℝ},
      HigherDimLFPP.IsBandVersion P Wn K.1 a 1 H →
      ∀ u : ℝ, 0 ≤ u →
      P.real {ω | ∃ x ∈ closedBall (0 : Space d) (R * 1), H x ω < -Kc - u} ≤
        2 * Real.exp (-u ^ 2 / (2 * Kc)) := by
  obtain ⟨C₁, hC₁, hmean⟩ := sharp_field_enlarged_sup_mean K.2 hR
  refine ⟨2 * C₁ + 1, by linarith, ?_⟩
  intro Ω _ P _ Wn hW a ha0 ha1 ha2 H hH u hu
  have hL1 : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
    linarith
  rcases eq_or_lt_of_le ha1 with ha | ha
  · -- `a = 1`: the band is empty and the field vanishes almost surely
    subst ha
    have hzero : HigherDimLFPP.IsBandVersion P Wn K.1 1 1 (fun _ _ => 0) := by
      refine ⟨fun _ => continuous_const, fun _ => measurable_const, fun x => ?_⟩
      have hnorm : ‖HigherDimLFPP.bandVec K.1 1 1 x‖ = 0 := by
        have hh := HigherDimLFPP.norm_bandVec_sq K.2 (a := 1) (b := 1) zero_lt_one le_rfl x
        norm_num at hh
        rw [hh, norm_zero]
      have hh := hW.ae_eq_zero_of_norm_eq_zero
        (fun _ : Fin 1 => HigherDimLFPP.bandVec K.1 1 1 x) (fun _ => (1 : ℝ))
        (by simpa using hnorm)
      filter_upwards [hh] with ω hω
      simpa using hω.symm
    have hae := hH.ae_eq_forall hzero
    have hnull : P {ω | ∃ x ∈ closedBall (0 : Space d) (R * 1),
        H x ω < -(2 * C₁ + 1) - u} = 0 := by
      rw [← compl_compl {ω | _}, ← mem_ae_iff]
      filter_upwards [hae] with ω hω
      simp only [mem_compl_iff, mem_ofPred_eq, not_exists, not_and, not_lt]
      intro x _
      rw [hω x]
      linarith
    rw [measureReal_def, hnull, ENNReal.toReal_zero]
    positivity
  · -- `1/2 ≤ a < 1`: Gaussian concentration around a mean at least `-2C₁`
    have hloga0 : 0 < Real.log (1 / a) :=
      Real.log_pos (by rw [lt_div_iff₀ ha0]; linarith)
    have hloga1 : Real.log (1 / a) ≤ Real.log 2 :=
      Real.log_le_log (by positivity) (by rw [div_le_iff₀ ha0]; linarith)
    set F : (Space d → ℝ) → ℝ := fun f => -⨆ z : closedBall (0 : Space d) (R * 1), -f z
      with hF
    have hFlip : IsSupLipschitzOn (closedBall (0 : Space d) (R * 1)) 1 F :=
      B_isSupLipschitzOn_negSupNeg (by positivity)
    obtain ⟨_, hint⟩ := hmean (isWhiteNoise_neg hW) ha0 ha1 ha1
      (isBandVersion_neg hH) 0
    have hmeanF : -(C₁ * (Real.log (1 / a) + 1)) ≤ ∫ ω, F (fun z => H z ω) ∂P := by
      simp only [hF]
      rw [integral_neg]
      linarith
    have hmeanK : -(2 * C₁ + 1) ≤ ∫ ω, F (fun z => H z ω) ∂P := by
      refine le_trans ?_ hmeanF
      have : C₁ * (Real.log (1 / a) + 1) ≤ C₁ * 2 :=
        mul_le_mul_of_nonneg_left (by linarith) hC₁.le
      linarith
    have hconc := measure_abs_sub_integral_ge_le_of_isSupLipschitzOn
      K.2 hW ha0 ha1 hH (isCompact_closedBall (0 : Space d) (R * 1)) hFlip hu
    have hsub : {ω | ∃ x ∈ closedBall (0 : Space d) (R * 1),
        H x ω < -(2 * C₁ + 1) - u} ⊆
        {ω | u ≤ |F (fun z => H z ω) - ∫ ω', F (fun z => H z ω') ∂P|} := by
      rintro ω ⟨x, hx, hlt⟩
      have hb : BddAbove (range fun z : closedBall (0 : Space d) (R * 1) => -H z ω) := by
        refine ((isCompact_closedBall (0 : Space d) (R * 1)).image
          (hH.continuous ω).neg).bddAbove.mono ?_
        rintro _ ⟨z, rfl⟩
        exact ⟨z, z.2, rfl⟩
      have hFx : F (fun z => H z ω) ≤ H x ω := by
        simp only [hF]
        have := le_ciSup hb ⟨x, hx⟩
        simp only at this
        linarith
      simp only [mem_ofPred_eq]
      rw [abs_sub_comm]
      refine le_trans ?_ (le_abs_self _)
      linarith
    rw [measureReal_def]
    refine ENNReal.toReal_le_of_le_ofReal (by positivity) ((measure_mono hsub).trans
      (hconc.trans (ENNReal.ofReal_le_ofReal ?_)))
    apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by norm_num)
    rw [one_pow, mul_one, neg_div, neg_div, neg_le_neg_iff]
    apply div_le_div_of_nonneg_left (sq_nonneg u) (by positivity)
    linarith

/-- A shifted Gaussian tail for a family of variables, rewritten uniformly in the
SV-10.11 form `P(Z_i>u) ≤ C exp(-c u²)` for all `u ≥ 0`. -/
theorem i05_gaussian_tail_family {ι Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (Z : ι → Ω → ℝ) {A v : ℝ} (hv : 0 < v)
    (h : ∀ i, ∀ t : ℝ, 0 ≤ t → P.real {ω | A + 2 * t < Z i ω} ≤
      4 * Real.exp (-t ^ 2 / (2 * v))) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ i, ∀ u : ℝ, 0 ≤ u →
      P.real {ω | u < Z i ω} ≤ C * Real.exp (-c * u ^ 2) := by
  set c : ℝ := 1 / (32 * v) with hcdef
  have hc : 0 < c := by positivity
  have hexp1 : 1 ≤ Real.exp (c * (2 * A) ^ 2) := Real.one_le_exp (by positivity)
  refine ⟨4 * Real.exp (c * (2 * A) ^ 2), c, by positivity, hc, fun i u hu => ?_⟩
  by_cases huA : 2 * A ≤ u
  · have ht : 0 ≤ (u - A) / 2 := by linarith
    have hP := h i ((u - A) / 2) ht
    rw [show A + 2 * ((u - A) / 2) = u by ring] at hP
    refine hP.trans ?_
    have h2 : Real.exp (-((u - A) / 2) ^ 2 / (2 * v)) ≤ Real.exp (-c * u ^ 2) := by
      apply Real.exp_le_exp.mpr
      have hq : u / 4 ≤ (u - A) / 2 := by linarith
      have hsq : (u / 4) ^ 2 ≤ ((u - A) / 2) ^ 2 := pow_le_pow_left₀ (by positivity) hq 2
      have hcu : -c * u ^ 2 = -(u / 4) ^ 2 / (2 * v) := by
        rw [hcdef]; field_simp; ring
      rw [hcu, neg_div, neg_div, neg_le_neg_iff]
      exact div_le_div_of_nonneg_right hsq (by positivity)
    exact mul_le_mul (by linarith) h2 (Real.exp_pos _).le (by positivity)
  · replace huA := lt_of_not_ge huA
    calc P.real {ω | u < Z i ω} ≤ 1 := by
          rw [measureReal_def]
          exact ENNReal.toReal_le_of_le_ofReal zero_le_one
            (by rw [ENNReal.ofReal_one]; exact prob_le_one)
      _ ≤ _ := by
        rw [mul_assoc, ← Real.exp_add]
        have hsq : u ^ 2 ≤ (2 * A) ^ 2 := pow_le_pow_left₀ hu huA.le 2
        have hnn : 0 ≤ c * (2 * A) ^ 2 + -c * u ^ 2 := by nlinarith
        have := Real.one_le_exp hnn
        linarith


/-! ### SV-10.11 for the actual field and the reference shell -/

/-- **`I05StationaryInverseCrossingInput` from SV-10.11.** For every realization of
the stationary field, §10's `s10_real_inverse_tail` and
`s10_real_inverse_moments` (at `q' = 1`) are instantiated for the reference shell
`[1/4,1/2]`, with the split, domination and coarse Gaussian premises proved here
from F-0's (2.10), and the remaining premises taken from `I05Section10Input`. -/
theorem i05_stationaryInverseCrossing_of_s10 (p : Parameters)
    (hs10 : I05Section10Input p) : I05StationaryInverseCrossingInput p := by
  have hNZ : NeZero p.d := ⟨by have := p.dimension; omega⟩
  have hd : 0 < p.d := by have := p.dimension; omega
  have hξ : 0 < p.ξ.1 := p.ξ.2
  intro hexp hQ K
  obtain ⟨q, hq, hq1, hrest⟩ := hs10 hexp hQ K
  refine ⟨q, hq, hq1, ?_⟩
  intro Ω _ P W hW X hXc hXm hXeq
  have hPprob := hW.isProbabilityMeasure
  obtain ⟨Cn, hCn, ⟨htail0, htail1⟩, ⟨Kc, hKc, hbC⟩, ⟨Kf, hKf, hfrac⟩⟩ :=
    hrest hW X hXc hXm hXeq
  -- F-0 objects on the given white noise
  obtain ⟨Fd, -, hF, -, -, -, -⟩ := exists_joint_fine_coarse hW K
  choose Hs hHs using fun k : ℝ≥0 => exists_sharpVersion hW K k
  have hHc : ∀ k ω, Continuous fun x => Hs k x ω := fun k => (hHs k).continuous
  have h210 := Bridges.ConvolutionDecompositionInput_holds hW K hF p.ρ hHs
  obtain ⟨Xs, hXs⟩ : ∃ Xs, Xs = sourceStationary p.ρ Fd := ⟨_, rfl⟩
  obtain ⟨Fp, hFp⟩ : ∃ Fp, Fp = sourceFine p.ρ Fd Hs (fun k => (hHs k).continuous) :=
    ⟨_, rfl⟩
  rw [← hXs, ← hFp] at h210
  -- the given version agrees with the F-0 stationary field
  have hXae : ∀ t : ℝ≥0, ∀ᵐ ω ∂P, (fun x => X t x ω) = ⇑(Xs t ω) := by
    intro t
    subst hXs
    apply i05_versions_ae_eq (hXc t) (fun ω => (sourceStationary p.ρ Fd t ω).continuous)
    intro x
    refine (hXeq t x).trans ?_
    exact (stationaryField_ae_eq_integral K p.ρ t (P := P) (Hfine := Fd)
      (fun φ => by simpa only [fineVector_eq_wnsFine] using hF.ae_pairing φ) x).symm
  have htn : ∀ (n : ℕ) (θ : ℝ), 0 ≤ θ →
      Real.toNNReal ((n : ℝ) + θ) = (n : ℝ≥0) + Real.toNNReal θ := fun n θ hθ => by
    rw [Real.toNNReal_add (Nat.cast_nonneg n) hθ, Real.toNNReal_natCast]
  -- the objects of SV-10.11
  obtain ⟨pp, hpp⟩ : ∃ pp : ℕ → ℝ → CutoffPair, pp = fun n θ =>
      ⟨(Real.toNNReal θ, (n : ℝ≥0) + Real.toNNReal θ), le_add_self⟩ := ⟨_, rfl⟩
  have hpp1 : ∀ n θ, (pp n θ).1.1 = Real.toNNReal θ := fun n θ => by rw [hpp]
  have hpp2 : ∀ n θ, (pp n θ).1.2 = (n : ℝ≥0) + Real.toNNReal θ := fun n θ => by rw [hpp]
  obtain ⟨cross, hcross⟩ : ∃ cross : ℝ → Ω → ℝ, cross = fun t ω =>
      acrossDist p.ξ.1 (fun x => X (Real.toNNReal t) x ω) 0 (2 * (1 / 4)) (1 / 4) :=
    ⟨_, rfl⟩
  obtain ⟨b, hbdef⟩ : ∃ b : ℝ → ℝ, b = fun t => i05PointQuantile p.ξ.1 P X q (Real.toNNReal t) :=
    ⟨_, rfl⟩
  obtain ⟨M, hMdef⟩ : ∃ M : ℕ → ℝ → Ω → ℝ, M = fun n θ ω =>
      ⨆ z : cbox (0 : Space p.d) (2 * (1 / 4)),
        |Fp (pp n θ) ω z - X (Real.toNNReal ((n : ℝ) + θ)) z ω| := ⟨_, rfl⟩
  obtain ⟨fine, hfine⟩ : ∃ fine : ℕ → ℝ → Ω → ℝ, fine = fun n θ ω =>
      acrossDist p.ξ.1 (fun z => Fp (pp n θ) ω ((2 : ℝ) ^ (-θ) • z)) 0
        (s10ThinOuter (1 / 4) θ) (s10ThinInner (1 / 4) θ) := ⟨_, rfl⟩
  let T0 : ℕ → Ω → ℝ := fun n ω =>
    acrossDist p.ξ.1 (fun x => X n x ω) 0 (2 * (1 / 4)) (Real.sqrt 2 * (1 / 4))
  let T1 : ℕ → Ω → ℝ := fun n ω =>
    acrossDist p.ξ.1 (fun x => X n x ω) 0 (2 * Real.sqrt 2 * (1 / 4)) (2 * (1 / 4))
  let thin : Fin 2 → ℕ → Ω → ℝ := ![T0, T1]
  -- measurability and positivity
  have hcrossm : ∀ t, Measurable (cross t) := fun t => by
    rw [hcross]; exact measurable_acrossDist (hXc _) (hXm _) _ _ _ _
  have hcrpos : ∀ t ω, 0 < cross t ω := fun t ω => by
    rw [hcross]; exact acrossDist_pos hd (hXc _ ω) (by norm_num) (by norm_num)
  have hbpos : ∀ t : ℝ≥0, 0 < i05PointQuantile p.ξ.1 P X q t := fun t =>
    HigherDimLFPP.Conc.lowerQuantile_map_pos
      (HigherDimLFPP.measurable_lfppDistance (hXc t) (hXm t) p.ξ.1).aemeasurable
      (ae_of_all _ fun ω => HigherDimLFPP.lfppDistance_pos hd (hXc t ω))
      (ENNReal.ofReal_pos.mpr (by linarith)) (ENNReal.ofReal_lt_one.mpr hq1)
  have hb : ∀ t, 0 ≤ t → 0 < b t := fun t _ => by rw [hbdef]; exact hbpos _
  -- the bound of the split difference by its supremum
  have hMle : ∀ n θ ω, ∀ z ∈ cbox (0 : Space p.d) (2 * (1 / 4)),
      |Fp (pp n θ) ω z - X (Real.toNNReal ((n : ℝ) + θ)) z ω| ≤ M n θ ω := by
    intro n θ ω z hz
    rw [hMdef]
    have : CompactSpace (cbox (0 : Space p.d) (2 * (1 / 4))) :=
      isCompact_iff_compactSpace.mp (isCompact_cbox _ _)
    have hc : Continuous fun z : cbox (0 : Space p.d) (2 * (1 / 4)) =>
        |Fp (pp n θ) ω z - X (Real.toNNReal ((n : ℝ) + θ)) z ω| :=
      (((Fp (pp n θ) ω).continuous.sub (hXc _ ω)).abs).comp continuous_subtype_val
    exact le_ciSup (isCompact_range hc).bddAbove ⟨z, hz⟩
  -- (hsplit)
  have hsplit : ∀ (n : ℕ) (θ : ℝ) (ω : Ω), 0 ≤ θ → θ ≤ 1 →
      Real.exp (p.ξ.1 * (-M n θ ω)) * fine n θ ω / 2 ≤ cross ((n : ℝ) + θ) ω := by
    intro n θ ω hθ0 hθ1
    have hsl := s10_crossing_split_lower hd hξ (R := 1 / 4) (by norm_num) hθ0 hθ1
      (fun x => X (Real.toNNReal ((n : ℝ) + θ)) x ω) (Fp (pp n θ) ω) (hXc _ ω)
      (Fp (pp n θ) ω).continuous (hMle n θ ω)
    have hr : (1 / 2 : ℝ) ≤ (2 : ℝ) ^ (-θ) := by
      calc (1 / 2 : ℝ) = (2 : ℝ) ^ (-(1 : ℝ)) := by rw [Real.rpow_neg_one]; norm_num
        _ ≤ (2 : ℝ) ^ (-θ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
    have hfine0 : 0 ≤ fine n θ ω := by rw [hfine]; exact acrossDist_nonneg _ _ _ _ _
    have hE := Real.exp_pos (-(p.ξ.1 * M n θ ω))
    rw [hcross]
    rw [hfine] at hfine0 ⊢
    calc Real.exp (p.ξ.1 * -M n θ ω) * _ / 2
        = Real.exp (-(p.ξ.1 * M n θ ω)) * (1 / 2) * acrossDist p.ξ.1
            (fun z => Fp (pp n θ) ω ((2 : ℝ) ^ (-θ) • z)) 0
            (s10ThinOuter (1 / 4) θ) (s10ThinInner (1 / 4) θ) := by
          rw [mul_neg]; ring
      _ ≤ Real.exp (-(p.ξ.1 * M n θ ω)) * (2 : ℝ) ^ (-θ) * acrossDist p.ξ.1
            (fun z => Fp (pp n θ) ω ((2 : ℝ) ^ (-θ) • z)) 0
            (s10ThinOuter (1 / 4) θ) (s10ThinInner (1 / 4) θ) := by
          gcongr
      _ ≤ _ := hsl
  -- (hdom)
  have hdom : ∀ (n : ℕ) (θ : ℝ), 0 ≤ θ → θ ≤ 1 → ∃ i : Fin 2, ∀ y : ℝ,
      P {ω | fine n θ ω < y} ≤ P {ω | thin i n ω < y} := by
    intro n θ hθ0 hθ1
    have hid := (h210 (pp n θ)).2.2 0
    have he : (pp n θ).1.2 - (pp n θ).1.1 = (n : ℝ≥0) := by
      rw [hpp1, hpp2, add_tsub_cancel_right]
    rw [he] at hid
    have hpull : ∀ ω, (⇑(fieldPullback (dyadicScale (pp n θ).1.1).1 0 (Fp (pp n θ) ω)) :
        Space p.d → ℝ) = fun z => Fp (pp n θ) ω ((2 : ℝ) ^ (-θ) • z) := by
      intro ω; funext z
      simp only [fieldPullback, ContinuousMap.coe_mk, zero_add, dyadicScale, hpp1,
        Real.coe_toNNReal _ hθ0]
    have hlaw : ∀ y : ℝ, P {ω | fine n θ ω < y} = P {ω | acrossDist p.ξ.1 (⇑(Xs n ω)) 0
        (s10ThinOuter (1 / 4) θ) (s10ThinInner (1 / 4) θ) < y} := by
      intro y
      have hset : MeasurableSet {f : C(Space p.d, ℝ) | acrossDist p.ξ.1 f 0
          (s10ThinOuter (1 / 4) θ) (s10ThinInner (1 / 4) θ) < y} :=
        measurableSet_lt (measurable_acrossDist_continuousMap p.ξ.1 0 _ _) measurable_const
      have := hid.measure_mem_eq hset
      simp only [preimage, mem_ofPred_eq, hpull] at this
      rw [hfine]
      exact this
    have hver : ∀ y : ℝ, P {ω | acrossDist p.ξ.1 (⇑(Xs n ω)) 0
        (s10ThinOuter (1 / 4) θ) (s10ThinInner (1 / 4) θ) < y} =
        P {ω | acrossDist p.ξ.1 (fun x => X n x ω) 0
          (s10ThinOuter (1 / 4) θ) (s10ThinInner (1 / 4) θ) < y} := by
      intro y
      apply measure_congr
      filter_upwards [hXae n] with ω hω
      rw [hω]
    by_cases hθh : θ ≤ 1 / 2
    · refine ⟨0, fun y => ?_⟩
      rw [hlaw, hver]
      simp only [s10ThinOuter, s10ThinInner, hθh, ↓reduceIte]
      exact le_rfl
    · refine ⟨1, fun y => ?_⟩
      rw [hlaw, hver]
      simp only [s10ThinOuter, s10ThinInner, hθh, ↓reduceIte]
      exact le_rfl
  -- (htail)
  have htail : ∀ i, S05InverseCrossingTailInput P (thin i) Cn := by
    intro i
    fin_cases i
    · exact htail0
    · exact htail1
  -- (hgauss): the bounded-depth coarse field
  obtain ⟨Rρ, hRρ⟩ := (isBounded_iff_subset_closedBall (0 : Space p.d)).1
    p.ρ.1.hasCompactSupport.isCompact.isBounded
  obtain ⟨R₀, hR₀⟩ := (isBounded_iff_subset_closedBall (0 : Space p.d)).1
    (isCompact_cbox (0 : Space p.d) (2 * (1 / 4))).isBounded
  obtain ⟨Kg, hKg1, hKg⟩ :=
    i05_band_infimum_lower_tail K (R := max (R₀ + Rρ) 0) (le_max_right _ _)
  have hcoarse : ∀ (i : {nθ : ℕ × ℝ // 0 ≤ nθ.2 ∧ nθ.2 ≤ 1}) (t : ℝ), 0 ≤ t →
      P.real {ω | Kg + 2 * t < M i.1.1 i.1.2 ω} ≤ 4 * Real.exp (-t ^ 2 / (2 * Kg)) := by
    rintro ⟨⟨n, θ⟩, hθ0, hθ1⟩ t ht
    dsimp only at hθ0 hθ1 ⊢
    have hHb : HigherDimLFPP.IsBandVersion P W K.1 (dyadicScale (Real.toNNReal θ)).1 1
        (Hs (Real.toNNReal θ)) := hHs _
    have ha0 : 0 < (dyadicScale (Real.toNNReal θ)).1 := (dyadicScale _).2
    have ha1 : (dyadicScale (Real.toNNReal θ)).1 ≤ 1 := dyadicScale_le_one _
    have ha2 : 1 / 2 ≤ (dyadicScale (Real.toNNReal θ)).1 := by
      change (1 / 2 : ℝ) ≤ (2 : ℝ) ^ (-((Real.toNNReal θ : ℝ)))
      rw [Real.coe_toNNReal _ hθ0]
      calc (1 / 2 : ℝ) = (2 : ℝ) ^ (-(1 : ℝ)) := by rw [Real.rpow_neg_one]; norm_num
        _ ≤ _ := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
    have hlow := hKg hW ha0 ha1 ha2 hHb t ht
    have hup := hKg (isWhiteNoise_neg hW) ha0 ha1 ha2 (isBandVersion_neg hHb) t ht
    have hgood := (hXae (Real.toNNReal ((n : ℝ) + θ))).and (h210 (pp n θ)).1
    let Null : Set Ω := {ω | ¬ ((fun x => X (Real.toNNReal ((n : ℝ) + θ)) x ω) =
        ⇑(Xs (Real.toNNReal ((n : ℝ) + θ)) ω) ∧
        Xs (pp n θ).1.2 ω = coarseConvolution p.ρ
          (fun s => sourceSharp Hs (fun k => (hHs k).continuous) s ω) (pp n θ).1.1
          (pp n θ).1.2 + Fp (pp n θ) ω)}
    have hNull : P Null = 0 := ae_iff.mp hgood
    have hsub : {ω | Kg + 2 * t < M n θ ω} ⊆ Null ∪
        ({ω | ∃ x ∈ closedBall (0 : Space p.d) (max (R₀ + Rρ) 0 * 1),
            Hs (Real.toNNReal θ) x ω < -Kg - t} ∪
          {ω | ∃ x ∈ closedBall (0 : Space p.d) (max (R₀ + Rρ) 0 * 1),
            -Hs (Real.toNNReal θ) x ω < -Kg - t}) := by
      intro ω hω
      by_contra hnot
      simp only [mem_union, mem_ofPred_eq, not_or] at hnot hω
      obtain ⟨hN, hlo, hhi⟩ := hnot
      obtain ⟨hXω, hspω⟩ : _ ∧ _ := not_not.mp hN
      simp only [not_exists, not_and, not_lt] at hlo hhi
      have hHu : ∀ u ∈ closedBall (0 : Space p.d) (max (R₀ + Rρ) 0 * 1),
          |Hs (Real.toNNReal θ) u ω| ≤ Kg + t := by
        intro u hu
        have h1 := hlo u hu
        have h2 := hhi u hu
        rw [abs_le]; constructor <;> linarith
      have hMle' : M n θ ω ≤ Kg + t := by
        rw [hMdef]
        have : Nonempty (cbox (0 : Space p.d) (2 * (1 / 4))) :=
          ⟨⟨0, fun i => by simp⟩⟩
        apply ciSup_le
        rintro ⟨z, hz⟩
        have hXz : X (Real.toNNReal ((n : ℝ) + θ)) z ω =
            Xs (Real.toNNReal ((n : ℝ) + θ)) ω z := congrFun hXω z
        have hsp : Xs (pp n θ).1.2 ω z = coarseConvolution p.ρ
            (fun s => sourceSharp Hs (fun k => (hHs k).continuous) s ω) (pp n θ).1.1
            (pp n θ).1.2 z + Fp (pp n θ) ω z := by
          rw [hspω]; rfl
        rw [hpp2, ← htn n θ hθ0] at hsp
        dsimp only
        rw [hXz, hsp, show ∀ a c : ℝ, c - (a + c) = -a by intros; ring, abs_neg]
        have hcv : coarseConvolution p.ρ
            (fun s => sourceSharp Hs (fun k => (hHs k).continuous) s ω) (pp n θ).1.1
            (Real.toNNReal ((n : ℝ) + θ)) z =
            ∫ u, mollifierTest p.ρ (dyadicScale (Real.toNNReal ((n : ℝ) + θ))) z u *
              (sourceSharp Hs (fun k => (hHs k).continuous) (pp n θ).1.1 ω) u :=
          HigherDimLQGMetric.ofCont_apply _ _
        rw [hcv]
        refine i05_abs_integral_mollifierTest_mul_le p.ρ (dyadicScale_le_one _) hRρ _ z
          (fun u hu => ?_)
        rw [hpp1]
        apply hHu u
        rw [mem_closedBall, mul_one]
        have hz0 := mem_closedBall.mp (hR₀ hz)
        have huz := mem_closedBall.mp hu
        exact (dist_triangle u z 0).trans
          (le_trans (by linarith) (le_max_left _ _))
      linarith
    calc P.real {ω | Kg + 2 * t < M n θ ω}
        ≤ P.real (Null ∪ ({ω | ∃ x ∈ closedBall (0 : Space p.d) (max (R₀ + Rρ) 0 * 1),
            Hs (Real.toNNReal θ) x ω < -Kg - t} ∪
          {ω | ∃ x ∈ closedBall (0 : Space p.d) (max (R₀ + Rρ) 0 * 1),
            -Hs (Real.toNNReal θ) x ω < -Kg - t})) := measureReal_mono hsub
      _ ≤ P.real Null + (2 * Real.exp (-t ^ 2 / (2 * Kg)) +
            2 * Real.exp (-t ^ 2 / (2 * Kg))) :=
          (measureReal_union_le _ _).trans
            (add_le_add le_rfl ((measureReal_union_le _ _).trans (add_le_add hlow hup)))
      _ = 4 * Real.exp (-t ^ 2 / (2 * Kg)) := by
          rw [measureReal_def, hNull, ENNReal.toReal_zero]; ring
  obtain ⟨Cg, cg, hCg, hcg, hZ⟩ := i05_gaussian_tail_family P
    (fun i : {nθ : ℕ × ℝ // 0 ≤ nθ.2 ∧ nθ.2 ≤ 1} => M i.1.1 i.1.2)
    (by linarith : (0 : ℝ) < Kg) hcoarse
  have hgauss : ∃ Cg cg : ℝ, 0 < Cg ∧ 0 < cg ∧ ∀ (n : ℕ) (θ : ℝ), 0 ≤ θ → θ ≤ 1 →
      ∀ x : ℝ, 0 ≤ x → P.real {ω | -M n θ ω < -x} ≤ Cg * Real.exp (-cg * x ^ 2) := by
    refine ⟨Cg, cg, hCg, hcg, fun n θ hθ0 hθ1 x hx => ?_⟩
    simpa only [neg_lt_neg_iff] using hZ ⟨(n, θ), hθ0, hθ1⟩ x hx
  -- (hbC), (hfrac)
  have hbC' : ∀ n : ℕ, b n ≤ Kc * Cn n := fun n => by
    rw [hbdef]; dsimp only; rw [Real.toNNReal_natCast]; exact hbC n
  have hfrac' : ∀ (n : ℕ) (θ : ℝ), 0 ≤ θ → θ ≤ 1 → b ((n : ℝ) + θ) ≤ Kf * b n :=
    fun n θ hθ0 hθ1 => by
      rw [hbdef]; dsimp only
      rw [htn n θ hθ0, Real.toNNReal_natCast]
      exact hfrac n _ (Real.toNNReal_le_one.mpr hθ1)
  -- SV-10.11
  obtain ⟨Ct, ct, u₀, hCt, hct, hu₀, htailX⟩ := s10_real_inverse_tail (μ := P) hξ cross b hb
    (fun n θ ω => -M n θ ω) fine hsplit thin hdom Cn hCn htail hgauss hKc hKf hbC' hfrac'
  obtain ⟨K', -, hmom⟩ := s10_real_inverse_moments cross hcrossm hcrpos b hb hCt hct hu₀
    htailX (q' := 1) one_pos
  refine ⟨ENNReal.ofReal K', ENNReal.ofReal_lt_top, fun t => ?_⟩
  obtain ⟨hint, hle⟩ := hmom t t.2
  have hct' : ∀ ω, cross t ω = acrossDist p.ξ.1 (fun x => X t x ω) 0 (1 / 2) (1 / 4) := by
    intro ω; rw [hcross]; dsimp only; rw [Real.toNNReal_coe]; norm_num
  have hbt : b t = i05PointQuantile p.ξ.1 P X q t := by
    rw [hbdef]; dsimp only; rw [Real.toNNReal_coe]
  calc (∫⁻ ω, ENNReal.ofReal (LQGMetric.lowerQuantile
          (P.map fun ω => HigherDimLFPP.lfppDistance p.d p.ξ.1 (fun x => X t x ω))
          (ENNReal.ofReal q)) /
        ENNReal.ofReal (acrossDist p.ξ.1 (fun x => X t x ω) 0 (1 / 2) (1 / 4)) ∂P)
      = ∫⁻ ω, ENNReal.ofReal ((b t / cross t ω) ^ (1 : ℝ)) ∂P := by
        apply lintegral_congr
        intro ω
        rw [Real.rpow_one, ENNReal.ofReal_div_of_pos (hcrpos t ω), hct', hbt]
        rfl
    _ = ENNReal.ofReal (∫ ω, (b t / cross t ω) ^ (1 : ℝ) ∂P) :=
        (ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun ω =>
          Real.rpow_nonneg (div_nonneg (hb t t.2).le (hcrpos t ω).le) _)).symm
    _ ≤ ENNReal.ofReal K' := ENNReal.ofReal_le_ofReal hle

/-! ### I05 with SV-10.11 discharged -/

/-- **I05 (`BoundedComparisonStatement`), closed through SV-10.11.** The same
statement and the same assembly premises as `i05_holds`; the SV-10.11 input is
replaced by the §5/§10 results it rests on (`I05Section10Input`). -/
theorem i05_holds_closed (p : Parameters) (hQ : 0 < Q p)
    (exponent : ExponentStatement p) (section10 : I05Section10Input p) :
    BoundedComparisonStatement p :=
  i05_holds p hQ exponent (i05_stationaryInverseCrossing_of_s10 p section10)

end PositiveQMetric.Interfaces

#print axioms PositiveQMetric.Interfaces.i05_holds_closed
