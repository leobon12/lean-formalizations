import NonposCharge.Proofs.S14Sys
import NonposCharge.Proofs.S10One
import NonposCharge.Proofs.S11Rig
import NonposCharge.Proofs.S15Sca

/-!
# Theorem 14.5 (`thm:unique`): uniqueness

* `cstar_pos`, `cstar_mem`: `0 < C_* < ∞` for the comparison system of Proposition 14.4.
* `ae_bar_eq`: `X_{H_{0,∞}} = c D_{H_{0,∞}}` almost surely, from rigidity.
* `uniqueness`: the passage to `h` and to every admissible input with (A3).
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology TopologicalSpace
open PositiveQMetric HigherDimLQGMetric LQGMetric.MetricGeometry
open scoped NNReal ENNReal

namespace NonposCharge.Proofs.S14Unq
open S10Loc S10Lim S10Can Sys14

variable {d : ℕ} [NeZero d] {K : NoiseKernel d} {ξ : ℝ} {X D : Distribution d → LSCMetric (Space d)}
  {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}

omit [NeZero d] in
/-- (A5s): almost surely there are two different points at finite distance. -/
theorem ae_exists_finite (hd : 3 ≤ d) {q : ℝ} (hX : IsStrongExpMetric ξ q X) [IsProbabilityMeasure P] (η : Ω → Distribution d)
    (hη : IsLGFPlusCont η P) : ∀ᵐ ω ∂P, ∃ x y : Space d, x ≠ y ∧ (X (η ω)).toExtMetric (x, y) < ∞ := by
  have : Nonempty (Fin d) := ⟨⟨0, by omega⟩⟩
  obtain ⟨z, hz⟩ : ∃ z : Space d, ‖z‖ = 3 := ⟨EuclideanSpace.single (Classical.arbitrary _) 3, by simp⟩
  have hdis : Disjoint (Metric.closedBall (0 : Space d) 1) (Metric.closedBall z 1) :=
    Metric.closedBall_disjoint_closedBall (by rw [dist_zero_left, hz]; norm_num)
  have h := hX.ball_finite P η hη ⊤ (by simpa using isConnected_univ) 0 z 1 1 one_pos one_pos (subset_univ _) (subset_univ _) hdis
  filter_upwards [h] with ω hω
  obtain ⟨x, hω⟩ := iInf_lt_iff.1 hω
  obtain ⟨hx, hω⟩ := iInf_lt_iff.1 hω
  obtain ⟨y, hω⟩ := iInf_lt_iff.1 hω
  obtain ⟨hy, hω⟩ := iInf_lt_iff.1 hω
  exact ⟨x, y, fun e => Set.disjoint_left.1 hdis hx (e ▸ hy), (edist_le_internalEDist _ _ _).trans_lt hω⟩

/-- `C_* > 0`: otherwise `Ē(x,y) = 0` whenever `D̄(x,y) < ∞`. -/
theorem cstar_pos (hd : 3 ≤ d) (hξ : 0 < ξ) (hq : charge K ξ ≤ 0) (hX : IsStrongExpMetric ξ (charge K ξ) X) (hD : IsLimitMetric K ξ D)
    (S : Setup K P) : 0 < (S.axData ξ X D).Cstar () := by
  have hA := comparison_scaleSystem hd K hξ hq hX hD S
  obtain ⟨B, hB⟩ := exists_bar hd hξ hX S
  obtain ⟨B', hB'⟩ := exists_bar hd hξ hD.1 S
  have := (setup₀ S).isProbabilityMeasure
  by_contra h0
  have h0 : (S.axData ξ X D).Cstar () = 0 := by simpa using h0
  have h1 : ∀ n : ℕ, ∀ᵐ p ∂(S.axData ξ X D).law (), LeMul (1 / ((n : ℝ) + 1)) p := fun n => by
    have hlt : (S.axData ξ X D).Cstar () < ENNReal.ofReal (1 / ((n : ℝ) + 1)) := by
      rw [h0]; exact ENNReal.ofReal_pos.2 (by positivity)
    obtain ⟨c, hc⟩ := iInf_lt_iff.1 hlt
    obtain ⟨-, hc⟩ := iInf_lt_iff.1 hc
    obtain ⟨hc1, hc⟩ := iInf_lt_iff.1 hc
    filter_upwards [hc1] with p hp x y
    exact (hp x y).trans (mul_le_mul' hc.le le_rfl)
  rw [law_eq hB hB'] at h1
  have h2 := ae_of_ae_map (measurable_trp hB hB').aemeasurable (ae_all_iff.2 h1)
  have h3 := ae_exists_finite hd hX _ (isLGFPlusCont_Hfine hd (setup₀ S))
  obtain ⟨w, hw2, ⟨x, y, hxy, hw3⟩, hw⟩ := (h2.and (h3.and hB.ae_eq)).exists
  have hfin : B w (x, y) < ∞ := by rw [hw]; exact hw3
  have h4 : B' w (x, y) = 0 := by
    have ht : Tendsto (fun n : ℕ => ENNReal.ofReal (1 / ((n : ℝ) + 1)) * B w (x, y)) atTop (𝓝 0) := by
      have h := ENNReal.Tendsto.mul_const (ENNReal.tendsto_ofReal (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)))
        (Or.inr hfin.ne)
      simpa using h
    exact le_antisymm (ge_of_tendsto' ht fun n => hw2 n x y) bot_le
  exact hxy (((B' w).eq_zero_iff _ _).1 h4)

/-- `C_* ∈ [C₁⁻¹, C₁]` for some `C₁`. -/
theorem cstar_mem (hd : 3 ≤ d) (hξ : 0 < ξ) (hq : charge K ξ ≤ 0) (hX : IsStrongExpMetric ξ (charge K ξ) X) (hD : IsLimitMetric K ξ D)
    (S : Setup K P) : ∃ C₁ : ℝ, 0 < C₁ ∧ (S.axData ξ X D).Cstar () ∈ Icc (ENNReal.ofReal C₁⁻¹) (ENNReal.ofReal C₁) := by
  have hA := comparison_scaleSystem hd K hξ hq hX hD S
  obtain ⟨C₀, hC₀, h⟩ := one_sided_comparison hd hξ hq _ hA.toIsScaleFamily
  have h1 := h () 1 one_pos (Eventually.frequently (Eventually.of_forall fun J => by
    have e : {j : ℕ | J ≤ j ∧ j ≤ 2 * J ∧ ((S.axData ξ X D).kE j () : ℝ) / (S.axData ξ X D).kD j () ≤ 1} = Icc J (2 * J) := by
      ext j
      refine ⟨fun h => ⟨h.1, h.2.1⟩, fun h => ⟨h.1, h.2, (div_self ?_).le⟩⟩
      exact (twoPow (chi K ξ * j)).2.ne'
    rw [e, ← Finset.coe_Icc, Set.ncard_coe_finset, Nat.card_Icc]
    have : (J : ℝ) ≤ ((2 * J + 1 - J : ℕ) : ℝ) := by exact_mod_cast (by omega : J ≤ 2 * J + 1 - J)
    have hJ : (0 : ℝ) ≤ J := Nat.cast_nonneg _
    linarith))
  obtain ⟨c, hc⟩ := exists_rat_gt C₀
  have hc0 : (0 : ℝ) < c := hC₀.trans hc
  have h2 : (S.axData ξ X D).Cstar () ≤ ENNReal.ofReal c :=
    iInf_le_of_le c (iInf_le_of_le (by exact_mod_cast hc0) (iInf_le_of_le (h1.mono fun p hp x y =>
      (hp x y).trans (mul_le_mul' (ENNReal.ofReal_le_ofReal (by rw [mul_one]; exact hc.le)) le_rfl)) le_rfl))
  have hpos := cstar_pos hd hξ hq hX hD S
  have hne : (S.axData ξ X D).Cstar () ≠ ∞ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top h2
  have hr := ENNReal.toReal_pos hpos.ne' hne
  refine ⟨max c ((S.axData ξ X D).Cstar ()).toReal⁻¹, lt_max_of_lt_left hc0, ?_, h2.trans (ENNReal.ofReal_le_ofReal (le_max_left _ _))⟩
  rw [← ENNReal.ofReal_toReal hne]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [ENNReal.toReal_ofReal hr.le]
  exact inv_le_of_inv_le₀ hr (le_max_right _ _)

/-- `D̄ = c Ē` almost surely on the space of noises. -/
theorem ae_bar_eq (hd : 3 ≤ d) (hξ : 0 < ξ) (hq : charge K ξ ≤ 0) (hX : IsStrongExpMetric ξ (charge K ξ) X) (hD : IsLimitMetric K ξ D)
    (S : Setup K P) : ∃ c : PosReal, ∀ᵐ w ∂noiseLaw S, (setup₀ S).barMet X w = smulMet c ((setup₀ S).barMet D w) := by
  have hA := comparison_scaleSystem hd K hξ hq hX hD S
  obtain ⟨B, hB⟩ := exists_bar hd hξ hX S
  obtain ⟨B', hB'⟩ := exists_bar hd hξ hD.1 S
  obtain ⟨C₁, hC₁, hC⟩ := cstar_mem hd hξ hq hX hD S
  obtain ⟨⟨O', hm, h0, hmaps, hO⟩, hN⟩ := normalized_scaleSystem hd hξ hq _ _ hA hC₁ (Eventually.of_forall fun _ => hC)
  obtain ⟨h1, h2⟩ := hN O' hmaps hm h0 hO
  have h3 : ∀ᵐ u : O' ∂(Measure.dirac ()).comap Subtype.val, ∀ᵐ p ∂(S.axData ξ X D).law u,
      p.2.1 = smulMet (Nor.cst (S.axData ξ X D) u)⁻¹ p.2.2 := by
    filter_upwards [rigidity hd hξ hq h1 h2] with u hu
    rw [Nor.normalize_law, (Nor.scE d _).measurableEmbedding.ae_map_iff] at hu
    exact hu
  have h4 := (ae_restrict_iff_subtype hm (p := fun u => ∀ᵐ p ∂(S.axData ξ X D).law u,
    p.2.1 = smulMet (Nor.cst (S.axData ξ X D) u)⁻¹ p.2.2)).2 h3
  rw [Measure.restrict_eq_self_of_ae_mem (mem_ae_iff.2 h0)] at h4
  obtain ⟨u, h5⟩ := h4.exists
  rw [law_eq hB hB'] at h5
  refine ⟨(Nor.cst (S.axData ξ X D) u)⁻¹, ?_⟩
  filter_upwards [ae_of_ae_map (measurable_trp hB hB').aemeasurable h5, hB.ae_eq, hB'.ae_eq] with w hw e e'
  rw [← e, ← e']; exact hw

omit [NeZero d] in
/-- `X_{η+f} = c D_{η+f}` for all continuous `f`, if `X_η = c D_η`. -/
theorem ae_addFun {q : ℝ} (hX : IsStrongExpMetric ξ q X) (hD : IsStrongExpMetric ξ q D) [IsProbabilityMeasure P] (η : Ω → Distribution d)
    (hη : IsLGFPlusCont η P) (c : PosReal) (h : ∀ᵐ ω ∂P, (X (η ω)).toExtMetric = smulMet c (D (η ω)).toExtMetric) :
    ∀ᵐ ω ∂P, ∀ (f : C(Space d, ℝ)) (x y : Space d), X (addFun (η ω) f) (x, y) = ENNReal.ofReal c * D (addFun (η ω) f) (x, y) := by
  filter_upwards [h, hX.weyl P η hη, hD.weyl P η hη] with ω h1 h2 h3 f x y
  rw [h2, h3, h1, weyl_smulMet]

omit [NeZero d] in
/-- The set of the distributions with `X_η = c D_η`, for the internal metrics on polycubes. -/
theorem measurableSet_eq (hX : Measurable X) (hD : Measurable D) (c : PosReal) :
    MeasurableSet {η : Distribution d | (X η).toExtMetric.fam = (smulMet c (D η).toExtMetric).fam} := by
  have := S10Can.std (d := d)
  refine measurableSet_eq_fun (measurable_pi_iff.2 fun F => (measurable_fam_lsc F).comp hX) (measurable_pi_iff.2 fun F => ?_)
  have e : (fun η => (smulMet c (D η).toExtMetric).fam F) = fun η => Nor.smulLSC c ((D η).toExtMetric.fam F) :=
    funext fun η => Nor.fam_smulMet c _ F
  rw [e]
  have hc : Continuous fun f : LSCOn F.1 => Nor.smulLSC c f := (Nor.continuous_smulLSC F.1).comp (continuous_const.prodMk continuous_id)
  exact hc.measurable.comp ((measurable_fam_lsc F).comp hD)

end NonposCharge.Proofs.S14Unq

namespace NonposCharge.Proofs
open S14Unq S10Loc S10Lim S10Can

variable {d : ℕ} [NeZero d]

/-- **Theorem 14.5** (`thm:unique`): there is a deterministic `c ∈ (0,∞)` such that for every admissible input `η` almost surely `X_η = c D_η`. -/
theorem uniqueness (hd : 3 ≤ d) (K : NoiseKernel d) {ξ : ℝ} (hξ : 0 < ξ) (hq : charge K ξ ≤ 0)
    {X D : Distribution d → LSCMetric (Space d)} (hX : IsStrongExpMetric ξ (charge K ξ) X) (hD : IsLimitMetric K ξ D) :
    ∃ c : ℝ, 0 < c ∧ ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (η : Ω → Distribution d), IsLGFPlusCont η P →
        ∀ᵐ ω ∂P, ∀ x y : Space d, X (η ω) (x, y) = ENNReal.ofReal c * D (η ω) (x, y) := by
  obtain ⟨Ω₀, _, P₀, ⟨S⟩⟩ := Setup.exists_probabilitySpace (d := d) (by omega) K
  obtain ⟨c, hc⟩ := ae_bar_eq hd hξ hq hX hD S
  refine ⟨c, c.2, fun {Ω} _ P _ η hη => ?_⟩
  have := (setup₀ S).isProbabilityMeasure
  -- the field `h` of the setup on the space of noises
  have h1 : ∀ᵐ w ∂noiseLaw S, (X ((setup₀ S).h w)).toExtMetric = smulMet c (D ((setup₀ S).h w)).toExtMetric := by
    filter_upwards [ae_addFun hX hD.1 _ (isLGFPlusCont_Hfine hd (setup₀ S)) c hc] with w hw
    refine ExtMetric.ext fun ⟨x, y⟩ => ?_
    rw [smulMet_apply]
    exact hw ((setup₀ S).G w) x y
  obtain ⟨h', f, hh, hlaw, hf, he⟩ := (isLGFPlusCont_iff hd (setup₀ S) η).1 hη
  have hη' : IsLGFPlusCont h' P := (isLGFPlusCont_iff hd (setup₀ S) h').2 ⟨h', fun _ => 0, hh, hlaw, measurable_const, fun ω => by
    simp [addFun]⟩
  have hhm : Measurable (setup₀ S).h := ((setup₀ S).isNormalizedLGF_h hd).1.measurable
  have hM := measurableSet_eq hX.measurable hD.1.measurable c
  have h2 : ∀ᵐ ω ∂P, (X (h' ω)).toExtMetric.fam = (smulMet c (D (h' ω)).toExtMetric).fam := by
    refine ae_of_ae_map (p := fun η => (X η).toExtMetric.fam = (smulMet c (D η).toExtMetric).fam) hh.aemeasurable ?_
    rw [hlaw]
    exact (ae_map_iff hhm.aemeasurable hM).2 (h1.mono fun w hw => congrArg _ hw)
  have h3 : ∀ᵐ ω ∂P, (X (h' ω)).toExtMetric = smulMet c (D (h' ω)).toExtMetric := by
    filter_upwards [h2, axioms_locallyRegular hd hξ hX P h' hη', axioms_locallyRegular hd hξ hD.1 P h' hη'] with ω e r r'
    rw [← NonposCharge.famMet_fam r, e, NonposCharge.famMet_fam (Nor.isLocallyRegular_smulMet r' c)]
  filter_upwards [ae_addFun hX hD.1 h' hη' c h3] with ω hω x y
  rw [he ω]
  exact hω (f ω) x y

end NonposCharge.Proofs
