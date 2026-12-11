import PositiveQMetric.S06.BridgedLemma54
import PositiveQMetric.S06.BridgedCorollary63
import PositiveQMetric.S05.B_TameAttachment

/-!
# Proposition 6.2 assembled from the landed producers of §§3–5 (sharp model)

`s06_proposition62_bridged` (`BridgedProposition62.lean`) consumes §5's first-prover forms of
Lemmas 5.1 and 5.5, whose §4 inputs (`PointMomentGrowthInput`, `RawChainInput`) and §2 input
(`TubeOscillationInput`) are carried. Since then:

* IF-04 proved (4.10) for the sharp model (`Interfaces.I04SharpPointMomentsInput_holds`), hence
  `SV04PointMomentsInput` on the reference triple (`s06_sv04_reference`) and
  `PointMomentGrowthInput` for every continuous sharp version (`s06_pointMomentGrowth`);
* PR-SV-05-B proved Lemma 5.5 for the actual sharp field from Proposition 3.3
  (`SV03RawSuccessiveMeshInput`) and (4.10) (`tame_points_attach_actual_sharp`), giving
  `S05AttachmentInput` at the §6 menu centers (`s06_attachment_of_tame`);
* PR-SV-05-B's Lemma 5.4 discharges the source hypothesis (`BridgedLemma54.lean`).

`s06_proposition62_assembled` is Proposition 6.2 (`Qa = Qp`) for the sharp field with the §4/§5
inputs replaced by these producers. Besides the realization (F-0) and the order `Qa ≤ Qp` and
upper rate (4.3) (law-level facts, supplied in the I03 form below), its only input is
Proposition 3.3 for the sharp field with the proximity constant `C₀ = 12d` of §6's menu
(`SV03RawSuccessiveMeshInput … (12 * d)`). PR-SV-03's landed `sv03RawSuccessiveMeshInput_sharp`
gives every `C₀ ≤ 1`; Lemma 5.4's arms have size `2⁻ᵐ`, so §6's targets need `C₀ ≥ 2` and the
landed form cannot be used as it stands (the paper's Lemma 5.5 is stated for a general constant).
The named input `S03SharpRawMeshInput` records exactly the missing constant, for the canonical
sharp field `sharpX`; `s06_sv03_congr` moves it to any other continuous version.

`s06_annularPointExponentInput_of_raw` is I03's `S06AnnularPointExponentInput` from the
realization and `S03SharpRawMeshInput` only.
-/

set_option autoImplicit false

noncomputable section

open Set MeasureTheory Filter Topology
open HigherDimLFPP HigherDimLQGMetric.DGZ
open HigherDimLFPP.DGZ (latPt cbox obox)
open scoped ENNReal NNReal

namespace PositiveQMetric

open Interfaces Assembly

/-- Producing steps SV-03.8 and SV-03.11 (Proposition 3.3, (3.4)–(3.5)) for the canonical sharp
field `sharpX` (`X_n = H_n`), on the working cube `B̄₃` of §6, with the proximity constant
`C₀ = 12d` of §6's target menu (Lemma 5.5 is used for targets within `12d·2⁻ᵐ` of the centers).
Owner: PR-SV-03 (`sv03RawSuccessiveMeshInput_sharp` proves every `C₀ ≤ 1`). -/
def S03SharpRawMeshInput (d : ℕ) : Prop :=
  ∀ {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {W : WhiteNoiseIndex d → Ω → ℝ},
    IsWhiteNoise P W → ∀ (K : NoiseKernel d) {Hs : ℝ≥0 → Space d → Ω → ℝ}
    (hH : ∀ k, IsSharpVersion P W K k (Hs k)) {ξ : ℝ}, 0 < ξ →
    SV03RawSuccessiveMeshInput P ξ (sharpX hH) (sharpX hH) (cbox (0 : Space d) 3) (12 * d)

/-- **Transfer of Proposition 3.3's raw mesh input between almost surely equal versions.** -/
theorem s06_sv03_congr {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X Y : ℕ → Ω → C(Space d, ℝ)} (hXY : ∀ k, X k =ᵐ[P] Y k) {ξ : ℝ} {Wset : Set (Space d)}
    {C₀ : ℝ} (h : SV03RawSuccessiveMeshInput P ξ X X Wset C₀) :
    SV03RawSuccessiveMeshInput P ξ Y Y Wset C₀ := by
  obtain ⟨q₀, C, c, A, hq₀, hq₀1, hC, hc, hA, hmain⟩ := h
  refine ⟨q₀, C, c, A, hq₀, hq₀1, hC, hc, hA, fun q hq hq1 => ?_⟩
  obtain ⟨E, hEm, hEc, hE⟩ := hmain q hq hq1
  set Bad : Set Ω := {ω | ¬ ∀ k, X k ω = Y k ω} with hBad
  have hBad0 : P Bad = 0 := ae_iff.mp (ae_all_iff.mpr hXY)
  set G : Set Ω := (toMeasurable P Bad)ᶜ with hG
  have hGm : MeasurableSet G := (measurableSet_toMeasurable P Bad).compl
  have hGc : P Gᶜ = 0 := by rw [hG, compl_compl, measure_toMeasurable, hBad0]
  have hGgood : ∀ ω ∈ G, ∀ k, X k ω = Y k ω := by
    intro ω hω
    by_contra hne
    exact hω (subset_toMeasurable P Bad hne)
  have hpq : pointQuantile P X ξ q = pointQuantile P Y ξ q := by
    funext n
    unfold pointQuantile
    congr 1
    refine Measure.map_congr ?_
    filter_upwards [hXY n] with ω hω
    simp only [pointDistance, hω]
  refine ⟨fun m n => E m n ∩ G, fun m n => (hEm m n).inter hGm, fun m n hmn => ?_, ?_⟩
  · rw [compl_inter]
    refine (measure_union_le _ _).trans ?_
    rw [hGc, add_zero]
    exact hEc m n hmn
  · intro m n hmn ω hω r hmr hrn S U hU hS hSb hfit x hx y hy hxy
    have hgood := hGgood ω hω.2
    have h := hE m n hmn ω hω.1 r hmr hrn S U hU hS hSb hfit x hx y hy hxy
    simp only [hpq, hgood] at h
    exact h

/-- **(4.10) on the reference triple** `(0, e₁, (-2,2)ᵈ)` (IF-04), as `SV04PointMomentsInput`. -/
theorem s06_sv04_reference (pr : Parameters) (K : NoiseKernel pr.d) {Ω : Type}
    [MeasurableSpace Ω] {P : Measure Ω} {W : WhiteNoiseIndex pr.d → Ω → ℝ}
    (hW : IsWhiteNoise P W) (H : ℕ → Ω → C(Space pr.d, ℝ))
    (hsharp : ∀ k : ℕ, IsSharpVersion P W K (k : ℝ≥0) (fun x ω => H k ω x))
    {Q : ℝ} (hQ : 0 < Q)
    (hlim : S04PointLimsupInput (i04SharpReference P pr.ξ.1 (fun n z ω => H n ω z)) pr.ξ.1 Q) :
    SV04PointMomentsInput P pr.ξ.1 Q H
      {((0 : Space pr.d), HigherDimLFPP.e₁ pr.d, HigherDimLFPP.cube pr.d)} := by
  intro p hp hpQ δ hδ
  have hd0 : 0 < pr.d := by have := pr.dimension; omega
  obtain ⟨hint, hb⟩ := s06_pointMomentUpper_triple pr K hW H hsharp hQ hlim
    (HigherDimLFPP.isOpen_cube pr.d) (HigherDimLFPP.Conc.isBounded_cube pr.d)
    (HigherDimLFPP.pcwJoined_cube pr.d) (HigherDimLFPP.e₁_ne_zero hd0).symm hp hpQ
  obtain ⟨C, hC, hCb⟩ := hb δ hδ
  refine ⟨C, hC, fun n g hg => ?_⟩
  rw [Finset.mem_singleton] at hg
  subst hg
  exact ⟨hint n, hCb n⟩

/-- **`PointMomentGrowthInput` (Lemma 4.5, (4.10)–(4.11)) for any continuous sharp version**, from
`SV04PointMomentsInput` (as PR-SV-05-B's `pointMomentGrowth_sharp`, for the reference median
`s06_sharpReference`). -/
theorem s06_pointMomentGrowth {d : ℕ} (hd : 3 ≤ d) {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (ξ Q : ℝ) (H : ℕ → Ω → C(Space d, ℝ))
    (hHm : ∀ n, Measurable (H n)) (G : Finset (Space d × Space d × Set (Space d)))
    (hG : G.Nonempty) (href : (0, HigherDimLFPP.e₁ d, HigherDimLFPP.cube d) ∈ G)
    (hmom : SV04PointMomentsInput P ξ Q H G) {p : ℝ} (hp : 0 < p) (hpQ : p < 2 * Q / ξ)
    {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    PointMomentGrowthInput (s06_sharpReference P ξ H q) (s04PointMomentMaximum P ξ H p G hG)
      (1 - ξ * Q) p q := by
  have hb : ∀ n, s06_sharpReference P ξ H q n = pointQuantile P H ξ q n := by
    intro n
    unfold s06_sharpReference pointQuantile
    congr 2
    funext ω
    exact HigherDimLFPP.lfppDistance_eq_lfppDistOn d ξ _
  refine ⟨fun n => ?_, fun δ hδ => ?_⟩
  · rw [hb]
    have h := s04_pointQuantile_le_momentMaximum hd P ξ Q H hHm G hG href hmom hp hpQ hq0 hq1 n
    have hpos : 0 < (1 - q) ^ (1 / p) := Real.rpow_pos_of_pos (by linarith) _
    calc (1 - q) ^ (1 / p) * pointQuantile P H ξ q n
        ≤ (1 - q) ^ (1 / p) * (((1 - q) ^ (1 / p))⁻¹ * s04PointMomentMaximum P ξ H p G hG n) :=
          mul_le_mul_of_nonneg_left h hpos.le
      _ = s04PointMomentMaximum P ξ H p G hG n := by
          rw [← mul_assoc, mul_inv_cancel₀ hpos.ne', one_mul]
  · obtain ⟨C, hC, hbound⟩ := hmom p hp hpQ δ hδ
    refine ⟨C, hC, fun n => ?_⟩
    unfold s04PointMomentMaximum
    refine Finset.sup'_le hG _ fun g hg => ?_
    refine (hbound n g hg).2.trans (le_of_eq ?_)
    congr 2
    ring

/-- **`S05AttachmentInput` at the §6 menu centers from PR-SV-05-B's Lemma 5.5** (sharp field),
with the point envelope of the moment maximum `s04PointMomentMaximum`. -/
theorem s06_attachment_of_tame {d : ℕ} (hd : 3 ≤ d) {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {W : WhiteNoiseIndex d → Ω → ℝ}
    (hW : IsWhiteNoise P W) (K : NoiseKernel d) (H : ℕ → Ω → C(Space d, ℝ))
    (hHm : ∀ n, Measurable (H n))
    (hsharp : ∀ k : ℕ, IsSharpVersion P W K (k : ℝ≥0) (fun x ω => H k ω x))
    {ξ Qp : ℝ} (hξ : 0 < ξ) (G : Finset (Space d × Space d × Set (Space d)))
    (hG : G.Nonempty) (href : (0, HigherDimLFPP.e₁ d, HigherDimLFPP.cube d) ∈ G)
    (hraw : SV03RawSuccessiveMeshInput P ξ H H (cbox (0 : Space d) 3) (12 * d))
    (hmom : SV04PointMomentsInput P ξ Qp H G) {p : ℝ} (hp : 0 < p) (hpQ : p < 2 * Qp / ξ)
    {alpha eps1 : ℝ} (halpha : 0 < alpha) (halphaQ : alpha < Qp) (heps1 : 0 < eps1) :
    ∃ etaP0 : ℝ, 0 < etaP0 ∧ ∀ etaP, 0 < etaP → etaP ≤ etaP0 →
      S05AttachmentInput P ξ alpha Qp eps1 (12 * d) H H (obox (0 : Space d) 3)
        (cbox (0 : Space d) (5 / 2))
        (fun n => pointMomentEnvelope (s04PointMomentMaximum P ξ H p G hG) (1 - ξ * Qp) etaP n) := by
  have hr : |(5 / 2 : ℝ)| + 1 / 4 < 3 := by
    rw [abs_of_pos (by norm_num : (0 : ℝ) < 5 / 2)]; norm_num
  have hbuf : ∀ z ∈ cbox (0 : Space d) (5 / 2), ∀ y : Space d, maxDistance y z ≤ 1 / 4 →
      y ∈ obox (0 : Space d) 3 ∩ cbox (0 : Space d) 3 := by
    intro z hz y hy
    have h := B_mem_cbox_of_maxDistance hz hy (by norm_num)
    exact ⟨cbox_subset_obox hr h, cbox_mono hr.le h⟩
  obtain ⟨etaP0, h0, h⟩ := tame_points_attach_actual_sharp hd hW K hξ H hHm hsharp
    (cbox (0 : Space d) 3) (12 * d) G hG href hraw hmom hp hpQ halpha halphaQ heps1
    (cbox (0 : Space d) (5 / 2)) (obox (0 : Space d) 3) (HigherDimLFPP.DGZ.isOpen_obox 0 3)
    (by norm_num : (0 : ℝ) < 1 / 4) subset_rfl hbuf
  refine ⟨etaP0, h0, fun etaP he1 he2 a ha => ?_⟩
  obtain ⟨M, hM⟩ := h etaP he1 he2 a ha
  refine ⟨M, fun m n hm hmn z hz => ?_⟩
  obtain ⟨E, hEm, hEp, hE⟩ := hM m hm n hmn z hz
  refine ⟨E, hEm, hEp, fun ω hω x hx u hu hZ => hE ω hω x ?_ u hu ?_⟩
  · rw [Metric.mem_closedBall, dist_eq_norm] at hx
    rw [s06_rscale_eq]
    exact hx
  · rw [s06_barrier_eq_S05]
    exact hZ

/-- **Proposition 6.2, `Qa = Qp` (SV-06.16), sharp field, assembled from the landed producers.**
Inputs: the coordinate realization (F-0), the order `Qa ≤ Qp` and upper rate (4.3) (law-level),
(4.10) on the reference triple (`SV04PointMomentsInput`, proved by IF-04, see
`s06_sv04_reference`) and Proposition 3.3 at `C₀ = 12d` (`SV03RawSuccessiveMeshInput`). -/
theorem s06_proposition62_assembled {d : ℕ} (hd : 3 ≤ d) {Ω : Type} [MeasurableSpace Ω]
    (P : Measure Ω) {W : WhiteNoiseIndex d → Ω → ℝ} (hW : IsWhiteNoise P W) (K : NoiseKernel d)
    (H : ℕ → Ω → C(Space d, ℝ))
    (hsharp : ∀ k : ℕ, IsSharpVersion P W K (k : ℝ≥0) (fun x ω => H k ω x))
    (qk : ℕ → C(Space d, WhiteNoiseIndex d))
    (hreal : S02CoordinateRealizationInput P W K qk H H)
    {ξ Qp : ℝ} (hξ : 0 < ξ) (hQp : 0 < Qp)
    (hQaQp : S04ExponentOrderInput (annularQ K ξ) Qp)
    (hupper : UpperPointRateInput (s06_sharpReference P ξ H (1 / 2)) (1 - ξ * Qp))
    (hmomG : SV04PointMomentsInput P ξ Qp H
      {((0 : Space d), HigherDimLFPP.e₁ d, HigherDimLFPP.cube d)})
    (hraw : SV03RawSuccessiveMeshInput P ξ H H (cbox (0 : Space d) 3) (12 * d)) :
    annularQ K ξ = Qp := by
  have hPprob : IsProbabilityMeasure P := hW.isProbabilityMeasure
  have hd0 : 0 < d := by omega
  have hHm (k : ℕ) : Measurable (H k) :=
    ContinuousMap.measurable_iff_eval.mpr (fun x => (hsharp k).measurable x)
  have hq0 : (0 : ℝ) < 1 / 2 := by norm_num
  have hq1 : (1 / 2 : ℝ) < 1 := by norm_num
  -- the moment maximum on the reference triple (IF-04)
  set G : Finset (Space d × Space d × Set (Space d)) :=
    {((0 : Space d), HigherDimLFPP.e₁ d, HigherDimLFPP.cube d)} with hGdef
  have hG : G.Nonempty := Finset.singleton_nonempty _
  have href : ((0 : Space d), HigherDimLFPP.e₁ d, HigherDimLFPP.cube d) ∈ G :=
    Finset.mem_singleton_self _
  set pm : ℝ := Qp / ξ with hpmdef
  have hpm : 0 < pm := div_pos hQp hξ
  have hpmQ : pm < 2 * Qp / ξ := by
    rw [hpmdef, mul_div_assoc]; linarith
  set A := s04PointMomentMaximum P ξ H pm G hG with hAdef
  have hmoment := s06_pointMomentGrowth hd P ξ Qp H hHm G hG href hmomG hpm hpmQ hq0 hq1
  have hbpos := s06_sharpReference_pos hd H hsharp ξ hq0 hq1
  have hA : ∀ n, 0 < A n := fun n => by
    have h1 := hmoment.1 n
    have hpos : 0 < (1 - (1 / 2 : ℝ)) ^ (1 / pm) := Real.rpow_pos_of_pos (by norm_num) _
    have := mul_pos hpos (hbpos n)
    linarith
  -- the barrier slope (5.8)
  set Qa := annularQ K ξ with hQa
  set alpha : ℝ := (max 0 (Qa - 1 / ξ) + Qp) / 2 with halpha
  have hmax : max 0 (Qa - 1 / ξ) < Qp := by
    rcases max_choice 0 (Qa - 1 / ξ) with h | h <;> rw [h]
    · exact hQp
    · have : 0 < 1 / ξ := by positivity
      have := hQaQp; unfold S04ExponentOrderInput at this; linarith
  have hα0 : 0 < alpha := by
    rw [halpha]; have := le_max_left 0 (Qa - 1 / ξ); linarith
  have hαQ : alpha < Qp := by rw [halpha]; linarith
  have hβ : 0 < 1 + ξ * alpha - ξ * Qa := by
    have h1 : Qa - 1 / ξ < alpha := by
      rw [halpha]; have := le_max_right 0 (Qa - 1 / ξ); linarith
    have h2 := mul_lt_mul_of_pos_left h1 hξ
    rw [mul_sub, mul_one_div_cancel hξ.ne'] at h2
    linarith
  -- Lemma 5.4 (PR-SV-05-B)
  obtain ⟨p₀, hp₀, hp₁, hsrcα⟩ := s06_lemma54Source_sharp hd P hW K H hsharp hξ
  have hR : (0 : ℝ) < 3 * d := by
    have : (0 : ℝ) < d := by exact_mod_cast hd0
    positivity
  refine s06_crossingExponent_eq_upperPointExponent_sharp (by omega) P hW K H hsharp qk hreal
    (obox (0 : Space d) 3) (cbox (0 : Space d) (5 / 2)) (HigherDimLFPP.DGZ.isOpen_obox 0 3)
    hR s06_obox_norm_le (α := alpha) hξ hQp hq0 hq1 hQaQp ?_
  intro ε ε₁ hε hε₁ hε₁2
  obtain ⟨σ, N, Amenu, eta0, heta0, hmenu, hsepm, hcheap⟩ :=
    s06_cheapArms_of_source hd0 P H (hsrcα alpha hα0.le hβ ε hε)
  obtain ⟨etaP0, hetaP0, hatt⟩ := s06_attachment_of_tame hd hW K H hHm hsharp hξ G hG href
    hraw hmomG hpm hpmQ hα0 hαQ hε₁
  have hc : ∀ n, 0 < lowCrossingQuantile P H ξ p₀ 1 n :=
    fun n => lowCrossingQuantile_pos hd0 P H hHm ξ hp₀ hp₁ one_pos n
  have hrate := s06_annularRate_sharp hd hW K H hsharp hξ hp₀ hp₁
  obtain ⟨Nc, hcont, hseq⟩ := s06_contactSequence_of_S05 hc hbpos hA heta0 hetaP0 hpm hq1 hrate
    hupper (s06_slowChange_sharp hd hW K H hsharp hξ hq0 hq1) hmoment
  refine ⟨fun n => crossingEnvelope (lowCrossingQuantile P H ξ p₀ 1) (1 - ξ * Qa - eta0) n,
    fun n => pointMomentEnvelope A (1 - ξ * Qp) etaP0 n, Nc, s06Menu σ N, s06Crosses, Amenu,
    12 * d, 1 / (100 * d), 0, fun n => crossingEnvelope_pos hc _ n,
    fun n => pointMomentEnvelope_pos A _ _ hA n, by positivity, by positivity,
    s06_crossingEnvelopeExponent_of_rate hc heta0 hrate, hseq,
    s06_contactCrossing_of_quantile hd0 P H hHm ξ hp₀ hp₁ _ Nc hcont, hmenu, hsepm,
    hcheap eta0 heta0 le_rfl, hatt etaP0 hetaP0 le_rfl⟩

/-- **I03's `S06AnnularPointExponentInput` from the realization and Proposition 3.3 at `C₀ = 12d`
only** (Proposition 6.2 assembled from the landed producers of §§3–5 and IF-04). -/
theorem s06_annularPointExponentInput_of_raw (p : Parameters)
    (hreal : S02SharpCoordinateRealizationInput p) (hraw : S03SharpRawMeshInput p.d) :
    S06AnnularPointExponentInput p := by
  intro K Ω _ P W Y hY γ hγ hpos
  have hd := p.dimension
  have hξ := p.ξ.2
  set ξ := p.ξ.1 with hξdef
  have hW := hY.whiteNoise
  have hPprob : IsProbabilityMeasure P := hW.isProbabilityMeasure
  set H := s06SharpOf hY with hH
  have hsharp := s06_isSharpVersion_of_dyadic hY
  set Qp := (1 + γ) / ξ with hQp
  have hb : ∀ n, s06_sharpReference P ξ H (1 / 2) n = LQGMetric.lowerQuantile
      (P.map fun ω => HigherDimLFPP.lfppDistance p.d ξ (fun z => Y n z ω)) 2⁻¹ := by
    intro n
    have : ENNReal.ofReal (1 / 2 : ℝ) = 2⁻¹ := by
      rw [one_div, ENNReal.ofReal_inv_of_pos two_pos, ENNReal.ofReal_ofNat]
    simp only [s06_sharpReference, this]
    rfl
  -- the upper point rate (4.3) from the given limit
  have hlim : Tendsto (fun n : ℕ => Real.log (s06_sharpReference P ξ H (1 / 2) n) /
      ((n : ℝ) * Real.log 2)) atTop (𝓝 γ) := by
    refine hγ.congr fun n => ?_
    rw [hb, div_div, mul_comm]
  have hχ : -(1 - ξ * Qp) = γ := by
    rw [hQp]; field_simp; ring
  have hupper : UpperPointRateInput (s06_sharpReference P ξ H (1 / 2)) (1 - ξ * Qp) := by
    refine ⟨?_, ?_⟩
    · obtain ⟨C, hC⟩ := (Metric.isBounded_range_of_tendsto _ hlim).exists_norm_le
      exact ⟨C, fun n => by simpa only [Real.norm_eq_abs] using hC _ ⟨n, rfl⟩⟩
    · rw [hχ]; exact hlim.limsup_eq
  -- `Qa ≤ Qp` (§4)
  have horder : S04ExponentOrderInput (annularQ K ξ) Qp := by
    have h := annularQ_le_upperPointQ hd K hξ (q := 1 / 2) (by norm_num) (by norm_num) hY
    obtain ⟨γ', hγ'⟩ := sharp_point_quantile_tendsto hd K hξ
    obtain ⟨h1, h2⟩ := hγ' (q := 1 / 2) (by norm_num) (by norm_num) hY
    have heq : γ' = γ := tendsto_nhds_unique h2 hγ
    have hup : upperPointExponent P (sharpPointField Y (dyadicRealization_continuous hY)) ξ
        (1 / 2) = γ := by
      rw [upperPointExponent, h1.limsup_eq, heq]
    unfold S04ExponentOrderInput
    rw [hup] at h
    exact h
  -- (4.10) on the reference triple (IF-04)
  have hmomG := s06_sv04_reference p K hW H hsharp hpos (s06_pointLimsup_of_dyadic p hY hγ)
  -- Proposition 3.3 at `C₀ = 12d`, moved from the canonical version
  choose Hs hHs using fun t : ℝ≥0 => exists_sharpVersion hW K t
  have hXY : ∀ k, sharpX hHs k =ᵐ[P] H k := by
    intro k
    filter_upwards [sharpVersion_unique K (k : ℝ≥0) (sharpX_isSharpVersion hHs k) (hsharp k)]
      with ω hω
    exact ContinuousMap.ext hω
  have hrawH := s06_sv03_congr hXY (hraw hW K hHs hξ)
  obtain ⟨qk, hrealY⟩ := hreal K hY
  exact s06_proposition62_assembled hd P hW K H hsharp qk hrealY hξ hpos horder hupper hmomG
    hrawH

end PositiveQMetric

#print axioms PositiveQMetric.s06_sv03_congr
#print axioms PositiveQMetric.s06_sv04_reference
#print axioms PositiveQMetric.s06_pointMomentGrowth
#print axioms PositiveQMetric.s06_attachment_of_tame
#print axioms PositiveQMetric.s06_proposition62_assembled
#print axioms PositiveQMetric.s06_annularPointExponentInput_of_raw
