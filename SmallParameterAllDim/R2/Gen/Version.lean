import HigherDimLQGContinuity.Version.Glue
import SmallParameterAllDim.R2.Gen.Grid
import SmallParameterAllDim.R2.Gen.Prop37

/-!
# The continuous mean-log version, every `d ≥ 2`, from named inputs

Packet RB-P37V (route R2, `blueprint/RB.md` §6 row RB-VER). Verbatim copies of HDLC's `Grid/Stochastic.lean`,
`Grid/Version.lean` and `Version/Glue.lean` declarations that depend on `strongAt` (directly or through the grid
profiles of `Gen/Grid.lean`), with `strongAt` → `strongAtAll`, `strongAt_spec` → `strongAtAll_spec` (packet RB-EX,
`R2/Inputs/Strong.lean`) and `(hd : 3 ≤ d)` → `(hd : 2 ≤ d)`; the private helper `e1b_eq_on_window_of_nodes` (no
`hd`) is copied because private declarations of HDLC are not accessible here.

* `posVersion_of` (fork): `2 ≤ d` and `Prop37Shape d` give a family `X` with `PosVersionStmt d X`.
* `posVersion_with_good_of_inputs`, `posVersion_of_inputs`: the same from `LeadsInput d` and the uniform-estimates
  family, through `prop37Shape_of_inputs` (`Gen/Prop37.lean`).
* `posVersion_of_three`, `gridProfile_of_three`, `windowVersion_of_three`: at `d ≥ 3` the inputs are discharged by
  HDLC and the forked grid objects are literally HDLC's (`strongAtAll_of_three`).

The only `d`-dependent input of HDLC's `posVersion_of` is the existence half of `theorem12` inside `strongAt`; at
`d = 2` it is replaced by `SmallParameterAllDim.exists_strong_two` (through `strongAtAll_spec`). Uniqueness of strong
metrics is not used here: the identification of the version with every strong `D` comes from `Prop37Shape d` at
`η = ξ` (`ae_limitProfile_eq_logProfile`). Properness is not used either.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

namespace SmallParameterAllDim.R2.Gen

open HigherDimLQGContinuity
open SmallParameterAllDim.R2.Inputs (strongAtAll strongAtAll_spec)

/-! ### Fork of `HigherDimLQGContinuity/Grid/Stochastic.lean` -/

section

open MeasureTheory Filter Topology Set
open scoped ENNReal
open HigherDimLQGMetric

/-- For every fixed profile threshold, comparison of a convergent deterministic sequence with
an arbitrary strong metric at its limit has probability tending to zero. -/
theorem tendstoInMeasure_profile_of_tendsto {d : ℕ} (hd : 2 ≤ d) (hP : Prop37Shape d)
    {lo hi ξ : ℝ} (hlo : 0 < lo) (hlohi : lo < hi)
    (hhi : 0 < hi ∧ Real.sqrt (2 * d) < distExp d hi)
    (hξ : ξ ∈ Icc lo hi) {t : ℕ → ℝ} (ht : ∀ k, t k ∈ Icc lo hi)
    (htend : Tendsto t atTop (𝓝 ξ))
    (D : DistRd d → ContMetric d) (hD : IsStrongExpMetric d ξ (distExp d ξ) D)
    {R δ : ℝ} (hR : 1 ≤ R) (hδ : 0 < δ) (hδ8 : δ < 1 / 8) :
    ∀ η : ℝ, 0 < η → ∀ᶠ k : ℕ in atTop,
      normLGFLaw d {g | ENNReal.ofReal δ <
        supDistLU d R (gridProfile d (t k) g) (logProfile (rho D g).1)} ≤ ENNReal.ofReal η := by
  obtain ⟨ps, c', _hps, _hps1, _hc', hshape⟩ := hP hi hhi.1 hhi.2
  obtain ⟨B, M, C, c, hB, hM, hc, _hc1, hC, hcmp⟩ := hshape R hR
  have hhiS : hi ∈ subcritSet d := ⟨hhi.1, hhi.2⟩
  obtain ⟨μ, _hμ, _hμ1, _hμ2, hsub, _⟩ := gap24 (by omega : 2 ≤ d) hhiS
  have hloI : lo ∈ Ioc (0 : ℝ) hi := ⟨hlo, hlohi.le⟩
  have hnode (k : ℕ) : t k ∈ subcritSet d :=
    hsub ⟨hlo.trans_le (ht k).1, (ht k).2⟩
  have hcoeff : 0 < c * δ ^ M := mul_pos hc (Real.rpow_pos_of_pos hδ _)
  have hfac : 0 ≤ C * δ ^ (-M) := by positivity
  have hdecay : Tendsto (fun n : ℝ => C * δ ^ (-M) * Real.exp (-(c * δ ^ M * n)))
      atTop (𝓝 0) := by
    have hneg : -(c * δ ^ M) < 0 := neg_neg_iff_pos.mpr hcoeff
    have hexp := Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg hneg)
    have h := hexp.const_mul (C * δ ^ (-M))
    simpa only [Function.comp_def, id_eq, neg_mul, mul_zero] using h
  intro η hη
  have hsmall : ∀ᶠ n : ℝ in atTop,
      C * δ ^ (-M) * Real.exp (-(c * δ ^ M * n)) < η :=
    hdecay.eventually (Iio_mem_nhds hη)
  have hlarge : ∀ᶠ n : ℝ in atTop,
      C * δ ^ (-M) * Real.log (C / δ) ≤ n := eventually_ge_atTop _
  obtain ⟨n, hnsmall, hnlarge⟩ := (hsmall.and hlarge).exists
  have hNpos : 0 < n := by
    have hlog : 0 < Real.log (C / δ) := Real.log_pos (by
      have : (1 : ℝ) < C / δ := (lt_div_iff₀ hδ).2 (by linarith [hC, hδ8])
      exact this)
    have : 0 < C * δ ^ (-M) * Real.log (C / δ) := by positivity
    linarith
  have htgap : Tendsto (fun k => |t k - ξ|) atTop (𝓝 0) := by
    convert (htend.sub tendsto_const_nhds).abs using 1; simp
  have hbound : 0 < min (Real.exp (-(C * lo ^ (-B) * δ ^ (-B)))) (c * δ / n) := by
    apply lt_min
    · exact Real.exp_pos _
    · exact div_pos (mul_pos hc hδ) hNpos
  have hev : ∀ᶠ k : ℕ in atTop,
      |t k - ξ| ≤ min (Real.exp (-(C * lo ^ (-B) * δ ^ (-B)))) (c * δ / n) :=
    htgap.eventually_le_const hbound
  filter_upwards [hev] with k hk
  have hnodeI := ht k
  have hstrong := strongAtAll_spec hd (hnode k)
  have hgap1 : |t k - ξ| ≤ Real.exp (-(C * lo ^ (-B) * δ ^ (-B))) := hk.trans (min_le_left _ _)
  have hgap2 : |t k - ξ| * n ≤ c * δ := by
    have hn := hk.trans (min_le_right _ _)
    have := mul_le_mul_of_nonneg_right hn hNpos.le
    rwa [div_mul_cancel₀ _ hNpos.ne'] at this
  have hcmp' := hcmp lo hloI (t k) hnodeI ξ hξ (strongAtAll d (t k)) D
    hstrong hD δ hδ hδ8 n hnlarge hgap2 (Or.inl hgap1)
  change normLGFLaw d {g | ENNReal.ofReal δ <
      supDistLU d R (gridProfile d (t k) g) (logProfile (rho D g).1)} ≤ _ at hcmp'
  exact hcmp'.trans (ENNReal.ofReal_le_ofReal hnsmall.le)

end

/-! ### Fork of `HigherDimLQGContinuity/Grid/Version.lean` -/

section

open MeasureTheory Filter Topology Set Metric
open scoped ENNReal
open HigherDimLQGMetric
open HigherDimLFPP (Rd)

/-- A deterministic parameter sequence converging to `ξ` has the canonical log profiles
converging in measure at every fixed spatial pair. -/
theorem gridProfile_eval_tendstoInMeasure {d : ℕ} (hd : 2 ≤ d)
    (hP : Prop37Shape d) {lo hi ξ : ℝ} (hlo : 0 < lo) (hlohi : lo < hi)
    (hhi : 0 < hi ∧ Real.sqrt (2 * d) < distExp d hi)
    (hξ : ξ ∈ Icc lo hi) {t : ℕ → ℝ} (ht : ∀ k, t k ∈ Icc lo hi)
    (htend : Tendsto t atTop (𝓝 ξ))
    (D : DistRd d → ContMetric d) (hD : IsStrongExpMetric d ξ (distExp d ξ) D)
    (p : Rd d × Rd d) :
    TendstoInMeasure (normLGFLaw d)
      (fun k g => gridProfile d (t k) g p) atTop
      (fun g => logProfile (rho D g).1 p) := by
  rw [tendstoInMeasure_iff_dist]
  intro ε hε
  let δ : ℝ := min (ε / 2) (1 / 16)
  have hδ : 0 < δ := lt_min (half_pos hε) (by norm_num)
  have hδ8 : δ < 1 / 8 := (min_le_right _ _).trans_lt (by norm_num)
  have hδε : δ < ε := (min_le_left _ _).trans_lt (half_lt_self hε)
  let R : ℝ := ‖p‖ + 1
  have hR : 1 ≤ R := by dsimp [R]; linarith [norm_nonneg p]
  have hpR : p ∈ closedBall (0 : Rd d) R ×ˢ closedBall (0 : Rd d) R := by
    constructor
    · rw [mem_closedBall, dist_zero_right]
      dsimp [R]
      linarith [norm_fst_le p]
    · rw [mem_closedBall, dist_zero_right]
      dsimp [R]
      linarith [norm_snd_le p]
  apply ENNReal.tendsto_atTop_zero.mpr
  intro b hb
  let η : ℝ := (min b 1).toReal
  have hb0 : 0 < min b (1 : ℝ≥0∞) := lt_min hb (by norm_num)
  have hbfin : min b (1 : ℝ≥0∞) ≠ ∞ :=
    ne_top_of_le_ne_top (by norm_num) (min_le_right _ _)
  have hη : 0 < η := ENNReal.toReal_pos hb0.ne' hbfin
  obtain ⟨N, hN⟩ := eventually_atTop.1
    (tendstoInMeasure_profile_of_tendsto hd hP hlo hlohi hhi hξ ht htend D hD
      hR hδ hδ8 η hη)
  refine ⟨N, fun k hk => ?_⟩
  have hincl : {g | ε ≤ dist (gridProfile d (t k) g p) (logProfile (rho D g).1 p)} ⊆
      {g | ENNReal.ofReal δ < supDistLU d R
        (gridProfile d (t k) g) (logProfile (rho D g).1)} := by
    intro g hg
    have he := endpt_edist_le_supDistLU (d := d) (R := R) hpR
      (F := gridProfile d (t k) g) (G := logProfile (rho D g).1)
    have hsmall : ENNReal.ofReal δ < edist
        (gridProfile d (t k) g p) (logProfile (rho D g).1 p) := by
      rw [edist_dist]
      exact (ENNReal.ofReal_lt_ofReal_iff (hε.trans_le hg)).2 (hδε.trans_le hg)
    exact hsmall.trans_le he
  calc
    normLGFLaw d {g | ε ≤ dist (gridProfile d (t k) g p)
      (logProfile (rho D g).1 p)} ≤
      normLGFLaw d {g | ENNReal.ofReal δ < supDistLU d R
        (gridProfile d (t k) g) (logProfile (rho D g).1)} := measure_mono hincl
    _ ≤ ENNReal.ofReal η := hN k hk
    _ = min b 1 := ENNReal.ofReal_toReal hbfin
    _ ≤ b := min_le_left _ _

/-- The compact-open limit is the logarithmic profile of every strong metric
at each deterministic parameter, almost surely. -/
theorem ae_limitProfile_eq_logProfile {d : ℕ} (hd : 2 ≤ d)
    (hP : Prop37Shape d) {lo hi ξ : ℝ} (hlo : 0 < lo) (hlohi : lo < hi)
    (hhi : 0 < hi ∧ Real.sqrt (2 * d) < distExp d hi)
    (hξ : ξ ∈ Icc lo hi)
    (D : DistRd d → ContMetric d) (hD : IsStrongExpMetric d ξ (distExp d ξ) D) :
    ∀ᵐ g ∂(normLGFLaw d),
      limitProfile d lo hi ξ g = logProfile (rho D g).1 := by
  classical
  choose m hm hnear using fun k : ℕ => exists_posNode_near hlohi hξ k
  let t : ℕ → ℝ := fun k => posNode lo hi k (m k)
  have ht (k : ℕ) : t k ∈ Icc lo hi := posNode_mem hlohi (hm k)
  have htend : Tendsto t atTop (𝓝 ξ) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun k => norm_nonneg _) (fun k => ?_)
      (tendsto_posWidth (lo := lo) (hi := hi))
    rw [Real.norm_eq_abs]
    exact hnear k
  have hsub : Ioc (0 : ℝ) hi ⊆ subcritSet d :=
    (gap24 (by omega : 2 ≤ d) ⟨hhi.1, hhi.2⟩).choose_spec.2.2.2.1
  have htS (k : ℕ) : t k ∈ subcritSet d :=
    hsub ⟨hlo.trans_le (ht k).1, (ht k).2⟩
  let q := TopologicalSpace.denseSeq (Rd d × Rd d)
  have hpoint (p : Rd d × Rd d) :
      ∀ᵐ g ∂(normLGFLaw d),
        limitProfile d lo hi ξ g p = logProfile (rho D g).1 p := by
    have hf (k : ℕ) : AEStronglyMeasurable
        (fun g : DistRd d => gridProfile d (t k) g p) (normLGFLaw d) :=
      (((continuous_eval_const p).measurable.comp
        (measurable_gridProfile hd (htS k))).aestronglyMeasurable)
    have hae : ∀ᵐ g ∂(normLGFLaw d),
        Tendsto (fun k : ℕ => gridProfile d (t k) g p) atTop
          (𝓝 (limitProfile d lo hi ξ g p)) := by
      filter_upwards [ae_posGood hd hP hlo hlohi hhi] with g hg
      have hpath : Tendsto (fun k : ℕ => limitProfile d lo hi (t k) g) atTop
          (𝓝 (limitProfile d lo hi ξ g)) :=
        ((continuous_limitProfile d hlohi hg).tendsto ξ).comp htend
      have heval : Tendsto (fun k : ℕ => limitProfile d lo hi (t k) g p) atTop
          (𝓝 (limitProfile d lo hi ξ g p)) :=
        (continuous_eval_const p).tendsto _ |>.comp hpath
      apply heval.congr'
      exact Eventually.of_forall fun k =>
        congrArg (fun F : C(Rd d × Rd d, ℝ) => F p)
          (limitProfile_node d hlohi hg k (hm k))
    let _ : IsProbabilityMeasure (normLGFLaw d) :=
      (normLGFLaw_spec_holds d (by omega : 2 ≤ d)).1
    have h₁ := tendstoInMeasure_of_tendsto_ae hf hae
    have h₂ := gridProfile_eval_tendstoInMeasure hd hP hlo hlohi hhi hξ ht htend D hD p
    exact tendstoInMeasure_ae_unique h₁ h₂
  have hall : ∀ᵐ g ∂(normLGFLaw d), ∀ n : ℕ,
      limitProfile d lo hi ξ g (q n) = logProfile (rho D g).1 (q n) := by
    rw [ae_all_iff]
    intro n
    exact hpoint (q n)
  filter_upwards [hall] with g hg
  apply ContinuousMap.ext
  have heq := (TopologicalSpace.denseRange_denseSeq (Rd d × Rd d)).equalizer
    (limitProfile d lo hi ξ g).continuous (logProfile (rho D g).1).continuous
    (funext fun n => hg n)
  exact congrFun heq

/-- A continuous version on `[lo,hi]`, with the Euclidean fallback on the null
complement of the good event. -/
def windowVersion (d : ℕ) (lo hi : ℝ) (ξ : ℝ) (g : DistRd d) :
    C(Rd d × Rd d, ℝ) := by
  classical
  exact if g ∈ posGood d lo hi then expProfile (limitProfile d lo hi ξ g)
    else euclidDistC d

theorem measurable_windowVersion (d : ℕ) (hd : 2 ≤ d)
    {lo hi : ℝ} (hlo : 0 < lo) (hlohi : lo < hi)
    (hhi : 0 < hi ∧ Real.sqrt (2 * d) < distExp d hi) :
    Measurable (Function.uncurry (windowVersion d lo hi)) := by
  have hset : MeasurableSet {z : ℝ × DistRd d | z.2 ∈ posGood d lo hi} :=
    (measurable_posGood hd hlo hlohi hhi).preimage measurable_snd
  exact Measurable.ite hset
    (continuous_expProfile.measurable.comp
      (measurable_limitProfile d hd hlo hlohi hhi)) measurable_const

theorem windowVersion_spec {d : ℕ} (hd : 2 ≤ d) (hP : Prop37Shape d)
    {lo hi : ℝ} (hlo : 0 < lo) (hlohi : lo < hi)
    (hhi : 0 < hi ∧ Real.sqrt (2 * d) < distExp d hi) :
    ∃ (V : ℝ → DistRd d → C(Rd d × Rd d, ℝ)) (Good : Set (DistRd d)),
      MeasurableSet Good ∧ normLGFLaw d Goodᶜ = 0 ∧
      Measurable (Function.uncurry V) ∧
      (∀ g ∈ Good, ContinuousOn (fun ξ => V ξ g) (Icc lo hi) ∧
        ∀ ξ, 0 ≤ V ξ g) ∧
      ∀ ξ ∈ Icc lo hi, ∀ D : DistRd d → ContMetric d,
        IsStrongExpMetric d ξ (distExp d ξ) D →
        ∀ᵐ g ∂(normLGFLaw d), V ξ g = (rho D g).1 := by
  refine ⟨windowVersion d lo hi, posGood d lo hi,
    measurable_posGood hd hlo hlohi hhi,
    null_posGood_compl hd hP hlo hlohi hhi,
    measurable_windowVersion d hd hlo hlohi hhi, ?_, ?_⟩
  · intro g hg
    constructor
    · have hcont : Continuous (fun ξ => windowVersion d lo hi ξ g) := by
        have h := (continuous_expProfile (d := d)).comp
          (continuous_limitProfile d hlohi hg)
        simpa [windowVersion, hg, Function.comp_def] using h
      exact hcont.continuousOn
    · intro ξ
      simp only [windowVersion, hg, ite_true]
      exact expProfile_nonneg _ (limitProfile_nonneg d hlohi ξ g)
  · intro ξ hξ D hD
    filter_upwards [ae_posGood hd hP hlo hlohi hhi,
      ae_limitProfile_eq_logProfile hd hP hlo hlohi hhi hξ D hD] with g hg heq
    simp only [windowVersion, hg, ite_true, heq]
    exact expProfile_logProfile (rho D g).1 (fun p => ContMetric.nonneg (rho D g) p.1 p.2)

end

/-! ### Fork of `HigherDimLQGContinuity/Version/Glue.lean` -/

section

open MeasureTheory Filter Topology Set
open HigherDimLQGMetric
open HigherDimLFPP (Rd)

/-- Equality on all interpolation nodes extends across the closed window. -/
private theorem e1b_eq_on_window_of_nodes {d : ℕ} {lo hi : ℝ} (hlohi : lo < hi)
    {F G : ℝ → C(Rd d × Rd d, ℝ)}
    (hF : ContinuousOn F (Icc lo hi)) (hG : ContinuousOn G (Icc lo hi))
    (hnodes : ∀ k i : ℕ, i ≤ 2 ^ posLevel k →
      F (posNode lo hi k i) = G (posNode lo hi k i)) :
    EqOn F G (Icc lo hi) := by
  intro ξ hξ
  choose m hm hnear using fun k : ℕ => exists_posNode_near hlohi hξ k
  let t : ℕ → ℝ := fun k => posNode lo hi k (m k)
  have ht (k : ℕ) : t k ∈ Icc lo hi := posNode_mem hlohi (hm k)
  have htend : Tendsto t atTop (𝓝 ξ) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun k => norm_nonneg _) (fun k => ?_)
      (tendsto_posWidth (lo := lo) (hi := hi))
    rw [Real.norm_eq_abs]
    exact hnear k
  have htwithin : Tendsto t atTop (𝓝[Icc lo hi] ξ) :=
    tendsto_nhdsWithin_iff.mpr ⟨htend, Eventually.of_forall ht⟩
  have hft := (hF ξ hξ).tendsto.comp htwithin
  have hgt := (hG ξ hξ).tendsto.comp htwithin
  have heq : (fun k => F (t k)) = (fun k => G (t k)) :=
    funext fun k => hnodes k (m k) (hm k)
  change Tendsto (fun k => F (t k)) atTop (𝓝 (F ξ)) at hft
  rw [heq] at hft
  exact tendsto_nhds_unique hft hgt

/-- Gluing lemma for any nested countable exhaustion by positive subcritical windows. -/
private theorem e1b_glue_of_windows {d : ℕ} (hd : 2 ≤ d) (hP : Prop37Shape d)
    (lo hi : ℕ → ℝ)
    (hdata : ∀ n, 0 < lo n ∧ lo n < hi n ∧ hi n ∈ subcritSet d)
    (hstep : ∀ n, Icc (lo n) (hi n) ⊆ Icc (lo (n + 1)) (hi (n + 1)))
    (hcover : subcritSet d = ⋃ n, Ioo (lo n) (hi n)) :
    ∃ (X : ℝ → DistRd d → C(Rd d × Rd d, ℝ)) (Good : Set (DistRd d)),
      PosVersionStmt d X ∧ MeasurableSet Good ∧ normLGFLaw d Goodᶜ = 0 ∧
      (∀ g ∈ Good, ContinuousOn (fun ξ => X ξ g) (subcritSet d) ∧
        ∀ ξ ∈ subcritSet d, 0 ≤ X ξ g) ∧
      (∀ ξ g, ξ ∉ subcritSet d ∨ g ∉ Good → X ξ g = euclidDistC d) := by
  classical
  let μ := normLGFLaw d
  have hhi (n : ℕ) : 0 < hi n ∧ Real.sqrt (2 * d) < distExp d (hi n) :=
    (hdata n).2.2
  choose V good hgoodMeas hgoodNull hVmeas hVgood hVversion using
    fun n : ℕ => windowVersion_spec hd hP (hdata n).1 (hdata n).2.1 (hhi n)
  have hsub (n : ℕ) : Icc (lo n) (hi n) ⊆ subcritSet d := by
    intro ξ hξ
    have hmargin := gap24 (by omega : 2 ≤ d) (hhi n)
    exact hmargin.choose_spec.2.2.2.1 ⟨(hdata n).1.trans_le hξ.1, hξ.2⟩
  have hinc (n m : ℕ) (hnm : n ≤ m) :
      Icc (lo n) (hi n) ⊆ Icc (lo m) (hi m) := by
    induction m, hnm using Nat.le_induction with
    | base => exact Subset.rfl
    | succ m _ ih => exact ih.trans (hstep m)
  have hAEgoodWin : ∀ᵐ g ∂μ, ∀ n : ℕ, g ∈ good n := by
    apply ae_all_iff.mpr
    intro n
    exact mem_ae_iff.mpr (hgoodNull n)
  have hAEagree : ∀ᵐ g ∂μ, ∀ n k i : ℕ,
      i ≤ 2 ^ posLevel k →
      V n (posNode (lo n) (hi n) k i) g =
        V (n + 1) (posNode (lo n) (hi n) k i) g := by
    apply ae_all_iff.mpr
    intro n
    apply ae_all_iff.mpr
    intro k
    apply ae_all_iff.mpr
    intro i
    by_cases hvalid : i ≤ 2 ^ posLevel k
    · let ξ := posNode (lo n) (hi n) k i
      have hξ : ξ ∈ Icc (lo n) (hi n) := posNode_mem (hdata n).2.1 hvalid
      have hξ' : ξ ∈ Icc (lo (n + 1)) (hi (n + 1)) := hstep n hξ
      have hD := strongAtAll_spec hd (hsub n hξ)
      filter_upwards [hVversion n ξ hξ (strongAtAll d ξ) hD,
        hVversion (n + 1) ξ hξ' (strongAtAll d ξ) hD] with g h₁ h₂
      intro _
      exact h₁.trans h₂.symm
    · exact Filter.Eventually.of_forall (fun _ hv => (hvalid hv).elim)
  have hAEraw : ∀ᵐ g ∂μ,
      (∀ n, g ∈ good n) ∧
      (∀ n k i, i ≤ 2 ^ posLevel k →
        V n (posNode (lo n) (hi n) k i) g =
          V (n + 1) (posNode (lo n) (hi n) k i) g) := by
    filter_upwards [hAEgoodWin, hAEagree] with g hg ha
    exact ⟨hg, ha⟩
  obtain ⟨bad, hbadSub, hbadMeas, hbadNull⟩ :=
    exists_measurable_superset_of_null (ae_iff.mp hAEraw)
  let Good : Set (DistRd d) := badᶜ
  have hGoodMeas : MeasurableSet Good := hbadMeas.compl
  have hGoodNull : μ Goodᶜ = 0 := by simpa only [Good, compl_compl] using hbadNull
  have hGoodAE : ∀ᵐ g ∂μ, g ∈ Good := mem_ae_iff.mpr hGoodNull
  have hGoodProps {g : DistRd d} (hg : g ∈ Good) :
      (∀ n, g ∈ good n) ∧
      (∀ n k i, i ≤ 2 ^ posLevel k →
        V n (posNode (lo n) (hi n) k i) g =
          V (n + 1) (posNode (lo n) (hi n) k i) g) := by
    by_contra hn
    exact hg (hbadSub hn)
  have hEqStep {g : DistRd d} (hg : g ∈ Good) (n : ℕ) :
      EqOn (fun ξ => V n ξ g) (fun ξ => V (n + 1) ξ g) (Icc (lo n) (hi n)) := by
    apply e1b_eq_on_window_of_nodes (hdata n).2.1
      (hVgood n g ((hGoodProps hg).1 n)).1
      ((hVgood (n + 1) g ((hGoodProps hg).1 (n + 1))).1.mono (hstep n))
    intro k i hvalid
    exact (hGoodProps hg).2 n k i hvalid
  have hEqWindows {g : DistRd d} (hg : g ∈ Good) (n m : ℕ) (hnm : n ≤ m) :
      EqOn (fun ξ => V n ξ g) (fun ξ => V m ξ g) (Icc (lo n) (hi n)) := by
    induction m, hnm using Nat.le_induction with
    | base => intro _ _; rfl
    | succ m _ ih =>
      intro ξ hξ
      exact (ih hξ).trans (hEqStep hg m (hinc n m (by omega) hξ))
  have hSmeas : MeasurableSet (subcritSet d) := by
    rw [subcritSet_eq_Ioo (by omega : 2 ≤ d)]
    exact isOpen_Ioo.measurableSet
  let p (n : ℕ) (z : ℝ × DistRd d) : Prop :=
    z.1 ∉ subcritSet d ∨ z.1 ∈ Ioo (lo n) (hi n)
  have hp (z : ℝ × DistRd d) : ∃ n, p n z := by
    by_cases hz : z.1 ∈ subcritSet d
    · rw [hcover] at hz
      obtain ⟨n, hn⟩ := mem_iUnion.mp hz
      exact ⟨n, Or.inr hn⟩
    · exact ⟨0, Or.inl hz⟩
  have hpMeas (n : ℕ) : MeasurableSet {z : ℝ × DistRd d | p n z} := by
    have h₁ : MeasurableSet {z : ℝ × DistRd d | z.1 ∉ subcritSet d} :=
      hSmeas.compl.preimage measurable_fst
    have h₂ : MeasurableSet {z : ℝ × DistRd d | z.1 ∈ Ioo (lo n) (hi n)} :=
      isOpen_Ioo.measurableSet.preimage measurable_fst
    simpa only [p, ofPred_or] using h₁.union h₂
  have hSelectMeas : Measurable (fun z : ℝ × DistRd d =>
      V (Nat.find (hp z)) z.1 z.2) :=
    Measurable.find (fun n => hVmeas n) hpMeas hp
  let X (ξ : ℝ) (g : DistRd d) : C(Rd d × Rd d, ℝ) :=
    if ξ ∈ subcritSet d ∧ g ∈ Good then V (Nat.find (hp (ξ, g))) ξ g
    else euclidDistC d
  have hXMeas : Measurable (Function.uncurry X) := by
    have hset : MeasurableSet
        {z : ℝ × DistRd d | z.1 ∈ subcritSet d ∧ z.2 ∈ Good} :=
      (hSmeas.preimage measurable_fst).inter
        (hGoodMeas.preimage measurable_snd)
    convert (hSelectMeas.ite hset measurable_const) using 1
    funext z
    rcases z with ⟨ξ, g⟩
    rfl
  have hIdxMem {ξ : ℝ} (hξ : ξ ∈ subcritSet d) (g : DistRd d) :
      ξ ∈ Ioo (lo (Nat.find (hp (ξ, g)))) (hi (Nat.find (hp (ξ, g)))) := by
    have h := Nat.find_spec (hp (ξ, g))
    rcases h with hnot | hmem
    · exact (hnot hξ).elim
    · exact hmem
  have hXeq {g : DistRd d} (hg : g ∈ Good) {ξ : ℝ}
      (hξ : ξ ∈ subcritSet d) (n : ℕ) (hn : ξ ∈ Ioo (lo n) (hi n)) :
      X ξ g = V n ξ g := by
    have hidx := hIdxMem hξ g
    have hiClosed : ξ ∈ Icc (lo (Nat.find (hp (ξ, g))))
        (hi (Nat.find (hp (ξ, g)))) := ⟨le_of_lt hidx.1, le_of_lt hidx.2⟩
    have hnClosed : ξ ∈ Icc (lo n) (hi n) := ⟨le_of_lt hn.1, le_of_lt hn.2⟩
    have hEq : V (Nat.find (hp (ξ, g))) ξ g = V n ξ g := by
      rcases le_total (Nat.find (hp (ξ, g))) n with hle | hle
      · exact hEqWindows hg _ _ hle hiClosed
      · exact (hEqWindows hg _ _ hle hnClosed).symm
    simpa only [X, hξ, hg, and_self, ite_true] using hEq
  have hXcont {g : DistRd d} (hg : g ∈ Good) :
      ContinuousOn (fun ξ => X ξ g) (subcritSet d) := by
    intro ξ hξ
    have hξunion : ξ ∈ ⋃ n, Ioo (lo n) (hi n) := hcover ▸ hξ
    obtain ⟨n, hn⟩ := mem_iUnion.mp hξunion
    have hVopen : ContinuousOn (fun t => V n t g) (Ioo (lo n) (hi n)) :=
      (hVgood n g ((hGoodProps hg).1 n)).1.mono Ioo_subset_Icc_self
    have hVat : ContinuousAt (fun t => V n t g) ξ :=
      hVopen.continuousAt (isOpen_Ioo.mem_nhds hn)
    have hlocal : (fun t => X t g) =ᶠ[𝓝 ξ] (fun t => V n t g) := by
      filter_upwards [isOpen_Ioo.mem_nhds hn] with t ht
      exact hXeq hg (hsub n ⟨le_of_lt ht.1, le_of_lt ht.2⟩) n ht
    exact (hVat.congr_of_eventuallyEq hlocal).continuousWithinAt
  have hXnonneg {g : DistRd d} (hg : g ∈ Good) {ξ : ℝ}
      (hξ : ξ ∈ subcritSet d) : 0 ≤ X ξ g := by
    have hidx := hIdxMem hξ g
    have hgn := (hGoodProps hg).1 (Nat.find (hp (ξ, g)))
    rw [hXeq hg hξ (Nat.find (hp (ξ, g))) hidx]
    exact (hVgood _ g hgn).2 ξ
  have hXVersion : ∀ ξ : ℝ, 0 < ξ → Real.sqrt (2 * d) < distExp d ξ →
      ∀ D : DistRd d → ContMetric d,
        IsStrongExpMetric d ξ (distExp d ξ) D →
        ∀ᵐ g ∂μ, X ξ g = (rho D g).1 := by
    intro ξ hξpos hξgap D hD
    have hξ : ξ ∈ subcritSet d := ⟨hξpos, hξgap⟩
    have hξunion : ξ ∈ ⋃ n, Ioo (lo n) (hi n) := hcover ▸ hξ
    obtain ⟨n, hn⟩ := mem_iUnion.mp hξunion
    have hclosed : ξ ∈ Icc (lo n) (hi n) := ⟨le_of_lt hn.1, le_of_lt hn.2⟩
    filter_upwards [hGoodAE, hVversion n ξ hclosed D hD] with g hg hv
    exact (hXeq hg hξ n hn).trans hv
  have hXcontAE : ∀ᵐ g ∂μ, ContinuousOn (fun ξ => X ξ g) (subcritSet d) :=
    hGoodAE.mono fun _ hg => hXcont hg
  refine ⟨X, Good, ⟨hXMeas, hXVersion, hXcontAE⟩, hGoodMeas,
    hGoodNull, ?_, ?_⟩
  · intro g hg
    exact ⟨hXcont hg, fun ξ hξ => hXnonneg hg hξ⟩
  · intro ξ g h
    rcases h with hξ | hg
    · simp [X, hξ]
    · simp [X, hg]

/-- The glued positive version has one measurable full-measure good event,
with continuity, nonnegativity and a deterministic Euclidean fallback. -/
theorem posVersion_with_good (d : ℕ) (hd : 2 ≤ d) (hP : Prop37Shape d) :
    ∃ (X : ℝ → DistRd d → C(Rd d × Rd d, ℝ)) (Good : Set (DistRd d)),
      PosVersionStmt d X ∧ MeasurableSet Good ∧ normLGFLaw d Goodᶜ = 0 ∧
      (∀ g ∈ Good, ContinuousOn (fun ξ => X ξ g) (subcritSet d) ∧
        ∀ ξ ∈ subcritSet d, 0 ≤ X ξ g) ∧
      (∀ ξ g, ξ ∉ subcritSet d ∨ g ∉ Good → X ξ g = euclidDistC d) := by
  obtain ⟨qlo, qhi, hdata, _, _, _, _, _, hstep, hcover⟩ :=
    exists_window_exhaustion (by omega : 2 ≤ d)
  let lo : ℕ → ℝ := fun n => (qlo n : ℝ)
  let hi : ℕ → ℝ := fun n => (qhi n : ℝ)
  have hdata' (n : ℕ) : 0 < lo n ∧ lo n < hi n ∧ hi n ∈ subcritSet d :=
    hdata n
  have hstep' (n : ℕ) :
      Icc (lo n) (hi n) ⊆ Icc (lo (n + 1)) (hi (n + 1)) :=
    hstep n
  have hcover' : subcritSet d = ⋃ n, Ioo (lo n) (hi n) := hcover
  exact e1b_glue_of_windows hd hP lo hi hdata' hstep' hcover'

/-- One jointly measurable family of positive-parameter metric versions is
almost surely continuous throughout the subcritical parameter interval. -/
theorem posVersion_of (d : ℕ) (hd : 2 ≤ d) (hP : Prop37Shape d) :
    ∃ X, PosVersionStmt d X := by
  obtain ⟨X, _, hX, _, _, _, _⟩ := posVersion_with_good d hd hP
  exact ⟨X, hX⟩

end

/-! ### The continuous version from the named inputs -/

section

open MeasureTheory Set
open HigherDimLQGMetric
open HigherDimLFPP (Rd)

/-- **RB-P37V (2), with the good event.** For every `d ≥ 2`, the two-leads input and the uniform-estimates family give
one jointly measurable family `X`, a version of `ρ^ξ` at every positive subcritical `ξ`, with one measurable full-measure
good event on which it is continuous and nonnegative on the subcritical set, and Euclidean off it (HDLC's
`posVersion_with_good`, `Version/Glue.lean:227`). -/
theorem posVersion_with_good_of_inputs {d : ℕ} (hd : 2 ≤ d) (hlead : LeadsInput d)
    (hU : ∀ ξbar ∈ subcritSet d, ∀ s ∈ Set.Icc (1 : ℝ) 10, UniformEstimates d ξbar s) :
    ∃ (X : ℝ → DistRd d → C(Rd d × Rd d, ℝ)) (Good : Set (DistRd d)),
      PosVersionStmt d X ∧ MeasurableSet Good ∧ normLGFLaw d Goodᶜ = 0 ∧
      (∀ g ∈ Good, ContinuousOn (fun ξ => X ξ g) (subcritSet d) ∧
        ∀ ξ ∈ subcritSet d, 0 ≤ X ξ g) ∧
      (∀ ξ g, ξ ∉ subcritSet d ∨ g ∉ Good → X ξ g = euclidDistC d) :=
  posVersion_with_good d hd (prop37Shape_of_inputs hd hlead hU)

/-- **RB-P37V (2).** For every `d ≥ 2`, the two-leads input and the uniform-estimates family give HDLC's continuous
mean-log version: a family `X` with `PosVersionStmt d X` (HDLC's `posVersion_of`, `Version/Glue.lean:247`). -/
theorem posVersion_of_inputs {d : ℕ} (hd : 2 ≤ d) (hlead : LeadsInput d)
    (hU : ∀ ξbar ∈ subcritSet d, ∀ s ∈ Set.Icc (1 : ℝ) 10, UniformEstimates d ξbar s) :
    ∃ X, PosVersionStmt d X :=
  posVersion_of d hd (prop37Shape_of_inputs hd hlead hU)

/-- At `d ≥ 3` the named inputs are discharged by HDLC (`leadsInput_of_three`, `uniformEstimates_holds`): the fork
reproduces HDLC's `posVersion_of d hd (prop37Shape_of_prop35 …)`. -/
theorem posVersion_of_three {d : ℕ} (hd : 3 ≤ d) : ∃ X, PosVersionStmt d X :=
  posVersion_of_inputs (by omega) (leadsInput_of_three hd)
    (fun _ hbar _ hs => uniformEstimates_holds hd hbar hs.1 hs.2)

/-- At `d ≥ 3` the forked grid profile is HDLC's (`strongAtAll_of_three`). -/
theorem gridProfile_of_three {d : ℕ} (hd : 3 ≤ d) :
    gridProfile d = HigherDimLQGContinuity.gridProfile d := by
  funext ξ g
  simp only [gridProfile, HigherDimLQGContinuity.gridProfile,
    SmallParameterAllDim.R2.Inputs.strongAtAll_of_three hd]

/-- At `d ≥ 3` the forked interpolated profile is HDLC's. -/
theorem interpProfile_of_three {d : ℕ} (hd : 3 ≤ d) :
    interpProfile d = HigherDimLQGContinuity.interpProfile d := by
  funext lo hi j ξ g
  unfold interpProfile HigherDimLQGContinuity.interpProfile
  rw [gridProfile_of_three hd]

/-- At `d ≥ 3` the forked good event is HDLC's. -/
theorem posGood_of_three {d : ℕ} (hd : 3 ≤ d) :
    posGood d = HigherDimLQGContinuity.posGood d := by
  funext lo hi
  unfold posGood HigherDimLQGContinuity.posGood posBad HigherDimLQGContinuity.posBad posLowerBad
    HigherDimLQGContinuity.posLowerBad posUpperBad HigherDimLQGContinuity.posUpperBad
  rw [gridProfile_of_three hd]

/-- At `d ≥ 3` the forked window version is HDLC's: every grid object built from `gridProfile` coincides. -/
theorem windowVersion_of_three {d : ℕ} (hd : 3 ≤ d) :
    windowVersion d = HigherDimLQGContinuity.windowVersion d := by
  funext lo hi ξ g
  unfold windowVersion HigherDimLQGContinuity.windowVersion limitProfile HigherDimLQGContinuity.limitProfile
  rw [posGood_of_three hd, interpProfile_of_three hd]

end

end SmallParameterAllDim.R2.Gen
