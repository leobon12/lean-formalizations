import PositiveQMetric.Prelim.E21SharpLocalMean
import PositiveQMetric.Prelim.E21SupMoment
import PositiveQMetric.Prelim.E21TailMoment
import PositiveQMetric.Prelim.E21StationaryIncrement
import PositiveQMetric.Prelim.E21StationaryComparison
import PositiveQMetric.Field.StationaryRealization
import HigherDimLQGMetric.KernelIndep.GenericSup

/-! Lemma 2.5(2), (2.13), for the stationary convolution field `X_t`: on the
enlarged ball `closedBall(g, R b)`, `b ≥ 2^(-t)`,
`E exp(u sup X_t) ≤ exp(C (log(b 2^t) + 1) + u² t log 2 / 2)`.

Route (no Hölder loss in the Gaussian factor):
* `E sup X_t ≤ E sup H_t + E sup |X_t − H_t|`. The first term is
  `O(log(b/a)+1)` (`sharp_field_enlarged_sup_mean`). The difference has bounded
  variance (P3) and cutoff-scale increments (P2), so its supremum on the box of
  radius `R b` has mean `O(log(b/a)+1)` (`vecSup_tail`).
* Gaussian supremum MGF (`gaussian_sup_exp_moment`) with the point variance
  `t log 2 + O(1)` (P1). -/

set_option autoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Set Metric
open scoped NNReal

namespace PositiveQMetric

/-- (2.13) for the stationary field, in logarithmic-width form. -/
theorem stationary_field_enlarged_exp_sup {d : ℕ} [NeZero d] (K : NoiseKernel d)
    (ρ : Mollifier d) {R u : ℝ} (hR : 0 ≤ R) (hu : 0 < u) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {W : WhiteNoiseIndex d → Ω → ℝ},
      IsWhiteNoise P W → ∀ {Hfine : Ω → Distribution d},
      IsFineVersion P W K ⟨1, zero_lt_one⟩ Hfine →
      ∀ (t : ℝ≥0) {b : ℝ}, (dyadicScale t).1 ≤ b → ∀ g : Space d,
      Integrable (fun ω => Real.exp (u *
        ⨆ z : closedBall g (R * b), stationaryField ρ t (Hfine ω) z)) P ∧
      ∫ ω, Real.exp (u * ⨆ z : closedBall g (R * b), stationaryField ρ t (Hfine ω) z) ∂P ≤
        Real.exp (C * (Real.log (b / (dyadicScale t).1) + 1) +
          u ^ 2 * ((t : ℝ) * Real.log 2) / 2) := by
  obtain ⟨CH, hCH, hmeanH⟩ := sharp_field_enlarged_sup_mean K.2 hR
  obtain ⟨L, hL, hincX⟩ := convolutionVector_sub_norm_sq_le K ρ
  obtain ⟨V₁, hV₁, hdiff⟩ := convolutionVector_sub_bandVec_norm_sq_le K ρ
  obtain ⟨C₁, hC₁, hvar⟩ := convolutionVector_norm_sq_le K ρ
  obtain ⟨L₀, hL₀, hband⟩ := HigherDimLFPP.exists_norm_bandVec_sub_sq_le K.2
  let L' := 2 * L + 2 * L₀ + 1
  have hL' : 0 < L' := by positivity
  let c := (d : ℝ) * Real.log (2 * R + 1)
  have hc : 0 ≤ c := mul_nonneg (Nat.cast_nonneg d) (Real.log_nonneg (by linarith))
  obtain ⟨C₀, hC₀, hmeanD⟩ := supMean_le_linear d L' hc
  let W₁ := max V₁ 1
  have hW₁ : 1 ≤ W₁ := le_max_right _ _
  have hVW : V₁ ≤ W₁ := le_max_left _ _
  let C := u * (CH + C₀ * W₁) + u * (2 * V₁ + 2) + u ^ 2 * C₁ / 2 + 1
  have hC : 0 < C := by positivity
  refine ⟨C, hC, fun {Ω} _ {P W} hW {Hfine} hF t {b} hab g => ?_⟩
  have := hW.isProbabilityMeasure
  let a := (dyadicScale t).1
  have ha : 0 < a := (dyadicScale t).2
  have ha1 : a ≤ 1 := dyadicScale_le_one t
  have hb : 0 < b := ha.trans_le hab
  have hloga : Real.log (1 / a) = (t : ℝ) * Real.log 2 := log_inv_dyadicScale t
  let v := Real.log (b / a)
  have hv : 0 ≤ v := Real.log_nonneg ((one_le_div ha).mpr hab)
  obtain ⟨H, hH⟩ := HigherDimLFPP.exists_isBandVersion K.2 hW ha 1
  let X : Space d → Ω → ℝ := fun z ω => stationaryField ρ t (Hfine ω) z
  let Kb := closedBall g (R * b)
  let B := HigherDimLFPP.Osc.box g (R * b)
  have : CompactSpace Kb := isCompact_iff_compactSpace.mp (isCompact_closedBall g _)
  have : Nonempty Kb := ⟨⟨g, mem_closedBall_self (by positivity)⟩⟩
  have : CompactSpace B := isCompact_iff_compactSpace.mp (HigherDimLFPP.Osc.isCompact_box g _)
  have : Nonempty B := ⟨⟨g, fun _ => by simpa using (mul_nonneg hR hb.le)⟩⟩
  have hKB : ∀ z : Kb, (z : Space d) ∈ B := by
    intro z i
    have hn : ‖(z : Space d) - g‖ ≤ R * b := by
      simpa only [Kb, mem_closedBall, dist_eq_norm] using z.property
    exact (show |z.val i - g i| ≤ ‖(z : Space d) - g‖ from
      PiLp.norm_apply_le (z.val - g) i).trans hn
  -- the sharp part
  obtain ⟨hiH, hmH⟩ := hmeanH hW ha ha1 hab hH g
  -- the representation of `X`
  have hp : ∀ φ : Test d, (fun ω => Hfine ω φ) =ᵐ[P] W (KernelBand.wnsFine K 1 φ) := by
    intro φ
    have h := hF.ae_pairing φ
    rwa [fineVector_eq_wnsFine] at h
  let cv := convolutionVector K ⟨1, zero_lt_one⟩ ρ (dyadicScale t)
  have hXrep : ∀ z, X z =ᵐ[P] W (cv z) := fun z => stationaryField_ae_eq_integral K ρ t hp z
  have hXc : ∀ ω, Continuous fun z => X z ω := fun ω =>
    continuous_stationaryField ρ t (Hfine ω)
  have hXm : ∀ z, Measurable (X z) := fun z =>
    (measurable_stationaryField ρ t).comp (hF.measurable.prodMk measurable_const)
  -- the difference field
  let vD : Space d → WhiteNoiseIndex d := fun z => cv z - HigherDimLFPP.bandVec K.1 a 1 z
  have hvD : ∀ z, ‖vD z‖ ^ 2 ≤ V₁ := fun z =>
    hdiff (dyadicScale t) (dyadicScale t) ha1 le_rfl (by linarith) z
  have hvDL : ∀ z w, ‖vD z - vD w‖ ^ 2 ≤ L' * ‖z - w‖ ^ 2 / a ^ 2 := by
    intro z w
    have hsq : ∀ x y : WhiteNoiseIndex d, ‖x - y‖ ^ 2 ≤ 2 * ‖x‖ ^ 2 + 2 * ‖y‖ ^ 2 := by
      intro x y
      nlinarith [norm_sub_le x y, norm_nonneg (x - y), sq_nonneg (‖x‖ - ‖y‖),
        norm_nonneg x, norm_nonneg y]
    have hid : vD z - vD w = (cv z - cv w) -
        (HigherDimLFPP.bandVec K.1 a 1 z - HigherDimLFPP.bandVec K.1 a 1 w) := by
      dsimp [vD]; abel
    rw [hid]
    refine (hsq _ _).trans ?_
    have h1 := hincX (dyadicScale t) ha1 z w
    have h2 := hband a ha 1 z w
    have hq : 0 ≤ ‖z - w‖ ^ 2 / a ^ 2 := by positivity
    have e1 : L * ‖z - w‖ ^ 2 / a ^ 2 = L * (‖z - w‖ ^ 2 / a ^ 2) := by ring
    have e2 : L₀ * ‖z - w‖ ^ 2 / a ^ 2 = L₀ * (‖z - w‖ ^ 2 / a ^ 2) := by ring
    have e3 : L' * ‖z - w‖ ^ 2 / a ^ 2 = L' * (‖z - w‖ ^ 2 / a ^ 2) := by ring
    rw [e1] at h1; rw [e2] at h2; rw [e3]
    dsimp [L']
    nlinarith
  let D : Space d → Ω → ℝ := fun z ω => X z ω - H z ω
  have hDc : ∀ ω, Continuous fun z => D z ω := fun ω => (hXc ω).sub (hH.continuous ω)
  have hDm : ∀ z, Measurable (D z) := fun z => (hXm z).sub (hH.measurable z)
  have hDrep : ∀ z, D z =ᵐ[P] W (vD z) := by
    intro z
    filter_upwards [hXrep z, hH.ae_eq z, hW.sub_ae (cv z) (HigherDimLFPP.bandVec K.1 a 1 z)]
      with ω h1 h2 h3
    show X z ω - H z ω = W (vD z) ω
    rw [h3, h1, h2]
  let S : Ω → ℝ := fun ω => ⨆ z : B, |D z ω|
  have hS0 : ∀ ω, 0 ≤ S ω := fun ω => Real.iSup_nonneg fun _ => abs_nonneg _
  have hSm : Measurable S := by
    obtain ⟨q, hq⟩ := TopologicalSpace.exists_dense_seq B
    have hseq : S = fun ω => ⨆ k : ℕ, |D (q k) ω| := by
      funext ω
      exact LQGMetric.SupTail.iSup_eq_iSup_seq (X := fun (z : B) ω => |D z ω|)
        (fun ω => ((hDc ω).comp continuous_subtype_val).abs) hq ω
    rw [hseq]
    exact Measurable.iSup fun k => continuous_abs.measurable.comp (hDm (q k))
  let M := HigherDimLFPP.SupB.supMean d L' V₁ (d * Real.log (2 * (R * b) / a + 1))
  have hM0 : 0 ≤ M := by
    have hlog : 0 ≤ Real.log (2 * (R * b) / a + 1) := Real.log_nonneg (by
      have : 0 ≤ 2 * (R * b) / a := by positivity
      linarith)
    have hblock := HigherDimLFPP.Osc.blockConst_nonneg d (L := L') (Real.sqrt_nonneg (d : ℝ))
    dsimp only [M]
    unfold HigherDimLFPP.SupB.supMean
    positivity
  have htail : ∀ s : ℝ, 0 ≤ s → P.real {ω | M + s ≤ S ω} ≤
      2 * Real.exp (-s ^ 2 / (2 * V₁)) := fun s hs =>
    ENNReal.toReal_le_of_le_ofReal (by positivity)
      (HigherDimLQGMetric.vecSup_tail hW vD ha hL' hV₁ hvD hvDL hDc hDm hDrep g
        (by positivity) hs)
  obtain ⟨hiE, hE⟩ := exp_moment_of_gaussian_upper_tail hS0 hSm.aemeasurable hM0 hV₁
    one_pos htail
  have hiS : Integrable S P := by
    refine hiE.mono' hSm.aestronglyMeasurable (Filter.Eventually.of_forall fun ω => ?_)
    rw [Real.norm_of_nonneg (hS0 ω)]
    have := Real.add_one_le_exp (1 * S ω)
    linarith
  have hES : ∫ ω, S ω ∂P ≤ M + 2 * V₁ + 2 := by
    let c₀ := M + 2 * V₁
    have hpt : ∀ ω, S ω ≤ c₀ + Real.exp (-c₀ - 1) * Real.exp (1 * S ω) := by
      intro ω
      have h := Real.add_one_le_exp (S ω - c₀ - 1)
      have he : Real.exp (S ω - c₀ - 1) = Real.exp (-c₀ - 1) * Real.exp (1 * S ω) := by
        rw [← Real.exp_add]; congr 1; ring
      linarith
    have hint2 : Integrable (fun ω => c₀ + Real.exp (-c₀ - 1) * Real.exp (1 * S ω)) P :=
      (integrable_const _).add (hiE.const_mul _)
    calc ∫ ω, S ω ∂P ≤ ∫ ω, (c₀ + Real.exp (-c₀ - 1) * Real.exp (1 * S ω)) ∂P :=
          integral_mono hiS hint2 hpt
      _ = c₀ + Real.exp (-c₀ - 1) * ∫ ω, Real.exp (1 * S ω) ∂P := by
          rw [integral_add (integrable_const _) (hiE.const_mul _), integral_const,
            probReal_univ, one_smul, integral_const_mul]
      _ ≤ c₀ + Real.exp (-c₀ - 1) * ((1 + 2 * 1) * Real.exp (1 * M + V₁ * (1 + 1) ^ 2 / 2)) :=
          by gcongr
      _ ≤ M + 2 * V₁ + 2 := by
          have hexp : Real.exp (-c₀ - 1) * ((1 + 2 * 1) * Real.exp (1 * M + V₁ * (1 + 1) ^ 2 / 2))
              = 3 * Real.exp (-1) := by
            rw [mul_comm (1 + 2 * 1 : ℝ), ← mul_assoc, ← Real.exp_add]
            have : -c₀ - 1 + (1 * M + V₁ * (1 + 1) ^ 2 / 2) = -1 := by dsimp [c₀]; ring
            rw [this]; ring
          rw [hexp]
          have he1 : Real.exp (-1) ≤ 1 / 2 := by
            rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos 1) (by norm_num)]
            have := Real.exp_one_gt_d9
            norm_num
            linarith
          dsimp [c₀]
          linarith
  have hMlin : M ≤ C₀ * W₁ * (v + 1) := by
    have hℓ : (d : ℝ) * Real.log (2 * (R * b) / a + 1) ≤ d * (v + 1) + c := by
      have h := HigherDimLQGMetric.DGZ.log_two_mul_div_add_one_le ha hab hR
      have hd : (0 : ℝ) ≤ d := Nat.cast_nonneg d
      dsimp [v, c]
      nlinarith [mul_le_mul_of_nonneg_left h hd]
    have hv1 : 1 ≤ W₁ * (v + 1) := one_le_mul_of_one_le_of_one_le hW₁ (by linarith)
    have hℓ' : (d : ℝ) * Real.log (2 * (R * b) / a + 1) ≤ d * (W₁ * (v + 1)) + c := by
      have hd : (0 : ℝ) ≤ d := Nat.cast_nonneg d
      have : (d : ℝ) * (v + 1) ≤ d * (W₁ * (v + 1)) :=
        mul_le_mul_of_nonneg_left (le_mul_of_one_le_left (by linarith) hW₁) hd
      linarith
    have hmono := HigherDimLFPP.SupB.supMean_mono d (L := L')
      (show V₁ ≤ W₁ * (v + 1) from hVW.trans (le_mul_of_one_le_right (by linarith)
        (by linarith))) hℓ'
    have hlin := hmeanD (v := W₁ * (v + 1) - 1) (by linarith)
    simp only [sub_add_cancel] at hlin
    calc M ≤ _ := hmono
      _ ≤ C₀ * (W₁ * (v + 1)) := hlin
      _ = C₀ * W₁ * (v + 1) := by ring
  -- pathwise comparison and integrability of `sup X`
  have hbddH : ∀ ω, BddAbove (range fun z : Kb => H z ω) := fun ω =>
    (isCompact_range ((hH.continuous ω).comp continuous_subtype_val)).bddAbove
  have hbddD : ∀ ω, BddAbove (range fun z : B => |D z ω|) := fun ω =>
    (isCompact_range ((hDc ω).comp continuous_subtype_val).abs).bddAbove
  have hbddX : ∀ ω, BddAbove (range fun z : Kb => X z ω) := fun ω =>
    (isCompact_range ((hXc ω).comp continuous_subtype_val)).bddAbove
  have hcmp : ∀ ω, (⨆ z : Kb, X z ω) ≤ (⨆ z : Kb, H z ω) + S ω := by
    intro ω
    refine ciSup_le fun z => ?_
    have h1 := le_ciSup (hbddH ω) z
    have h2 := le_ciSup (hbddD ω) (⟨z, hKB z⟩ : B)
    have h3 : X z ω = H z ω + D z ω := by simp only [D]; ring
    have h4 := le_abs_self (D z ω)
    change |D z ω| ≤ S ω at h2
    linarith
  have hg_mem : g ∈ Kb := mem_closedBall_self (by positivity)
  have hlow : ∀ ω, X g ω ≤ ⨆ z : Kb, X z ω := fun ω => le_ciSup (hbddX ω) ⟨g, hg_mem⟩
  have hXg : Integrable (X g) P :=
    ((hW.memLp (cv g) 1 ENNReal.one_ne_top).integrable le_rfl).congr (hXrep g).symm
  have hsupXm : Measurable fun ω => ⨆ z : Kb, X z ω := by
    obtain ⟨q, hq⟩ := TopologicalSpace.exists_dense_seq Kb
    have hseq : (fun ω => ⨆ z : Kb, X z ω) = fun ω => ⨆ k : ℕ, X (q k) ω := by
      funext ω
      exact LQGMetric.SupTail.iSup_eq_iSup_seq (X := fun (z : Kb) ω => X z ω)
        (fun ω => (hXc ω).comp continuous_subtype_val) hq ω
    rw [hseq]
    exact Measurable.iSup fun k => hXm (q k)
  have hiX : Integrable (fun ω => ⨆ z : Kb, X z ω) P := by
    refine (hXg.abs.add (hiH.abs.add hiS)).mono' hsupXm.aestronglyMeasurable
      (Filter.Eventually.of_forall fun ω => ?_)
    rw [Real.norm_eq_abs, abs_le]
    have h1 := hcmp ω
    have h2 := hlow ω
    have h3 := le_abs_self (X g ω)
    have h4 := neg_abs_le (X g ω)
    have h5 := le_abs_self (⨆ z : Kb, H z ω)
    have h6 := hS0 ω
    simp only [Pi.add_apply]
    constructor <;> linarith [abs_nonneg (⨆ z : Kb, H z ω)]
  have hmX : ∫ ω, (⨆ z : Kb, X z ω) ∂P ≤ CH * (v + 1) + (C₀ * W₁ * (v + 1) + 2 * V₁ + 2) := by
    calc ∫ ω, (⨆ z : Kb, X z ω) ∂P ≤ ∫ ω, ((⨆ z : Kb, H z ω) + S ω) ∂P :=
          integral_mono hiX (hiH.add hiS) hcmp
      _ = ∫ ω, (⨆ z : Kb, H z ω) ∂P + ∫ ω, S ω ∂P := integral_add hiH hiS
      _ ≤ _ := add_le_add hmH (by linarith [hES, hMlin])
  -- Gaussian supremum MGF
  have hGP : IsGaussianProcess (fun (z : Kb) ω => X z ω) P :=
    (isGaussianProcess_stationaryField hW K hF ρ t).comp_right Subtype.val
  have h0 : ∀ z : Kb, ∫ ω, X z ω ∂P = 0 := fun z => by
    rw [integral_congr_ae (hXrep z), hW.integral_eq_zero]
  have hvarX : ∀ z : Kb, Var[X z; P] ≤ (Real.sqrt ((t : ℝ) * Real.log 2 + C₁)) ^ 2 := by
    intro z
    have ht0 : 0 ≤ (t : ℝ) * Real.log 2 := mul_nonneg t.2 (Real.log_pos one_lt_two).le
    rw [Real.sq_sqrt (by linarith), variance_congr (hXrep z), hW.variance_eq]
    have h := hvar ⟨1, zero_lt_one⟩ (dyadicScale t) ha1 z
    rw [hloga] at h
    exact h
  obtain ⟨hi, he⟩ := gaussian_sup_exp_moment hGP h0
    (fun ω => (hXc ω).comp continuous_subtype_val) hiX (Real.sqrt_nonneg _) hvarX hu.le
  refine ⟨hi, he.trans (Real.exp_le_exp.mpr ?_)⟩
  have ht0 : 0 ≤ (t : ℝ) * Real.log 2 := mul_nonneg t.2 (Real.log_pos one_lt_two).le
  rw [Real.sq_sqrt (by linarith)]
  have hmul := mul_le_mul_of_nonneg_left hmX hu.le
  have hv1 : 1 ≤ v + 1 := by linarith
  have hconst : u * (2 * V₁ + 2) + u ^ 2 * C₁ / 2 ≤
      (u * (2 * V₁ + 2) + u ^ 2 * C₁ / 2 + 1) * (v + 1) := by
    have : 0 ≤ u * (2 * V₁ + 2) + u ^ 2 * C₁ / 2 := by positivity
    nlinarith
  change u * (∫ ω, (⨆ z : Kb, X z ω) ∂P) + u ^ 2 * ((t : ℝ) * Real.log 2 + C₁) / 2 ≤
    C * (Real.log (b / a) + 1) + u ^ 2 * ((t : ℝ) * Real.log 2) / 2
  dsimp [C]
  change u * (∫ ω, (⨆ z : Kb, X z ω) ∂P) + u ^ 2 * ((t : ℝ) * Real.log 2 + C₁) / 2 ≤
    (u * (CH + C₀ * W₁) + u * (2 * V₁ + 2) + u ^ 2 * C₁ / 2 + 1) * (v + 1) +
      u ^ 2 * ((t : ℝ) * Real.log 2) / 2
  nlinarith

end PositiveQMetric

#print axioms PositiveQMetric.stationary_field_enlarged_exp_sup
