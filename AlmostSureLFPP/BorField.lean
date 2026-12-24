import AlmostSureLFPP.BorCan
import AlmostSureLFPP.SkelD4
import AlmostSureLFPP.TgtMain
import AlmostSureLFPP.DirShift
import AlmostSureLFPP.LimMain

/-!
# Step C11: the field: from `ℂ` back to `ℝ²`, normalization, the cutoffs as local cutoffs

* `back`: inverse of `toPlane`; `kk g = back g - (sphere average)`; `Tgt.pin h = h ∘ A - (circle average)`. The two libraries define the averages with different mollifiers, so the constants are kept.
* `isNormalized_kk`: under `normGFFLaw` the field `kk` is a normalized field on `ℝ²`; `ae_kk_pin`: `kk (pin h) = h`.
* `cutoff_J`: `g ↦ (back g) ∗ κ_ε` is a local cutoff in the sense of `Cutoff`.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology PositiveQMetric NonposCharge AlmostSureLFPP.Skel
open HigherDimLQGMetric (IsNormalizedLGF normLGFLaw sphereAvg)
open LQGMetric (DistC TestC normGFFLaw)
open scoped ENNReal

namespace AlmostSureLFPP.Bor

/-! ### Back to `ℝ²` -/

/-- the distribution on `ℝ²` which corresponds to `g` on `ℂ` -/
def back (g : DistC) : Distribution 2 := g.comp ST.pullTest

theorem back_apply (g : DistC) (φ : Test 2) : back g φ = g (ST.pullTest φ) := rfl

theorem back_toPlane (h : Distribution 2) : back (toPlane h) = h := by
  ext φ
  change h (pushTest (ST.pullTest φ)) = h φ
  rw [ST.pushTest_pullTest]

theorem measurable_back : Measurable back := HigherDimLQGMetric.measurable_distOn_iff.2 fun φ => LQGMetric.measurable_distOn_apply (ST.pullTest φ)

theorem back_ofCont (w : C(ℂ, ℝ)) : back (LQGMetric.ofCont w) = HigherDimLQGMetric.ofCont (w.comp ⟨planeIso.symm, planeIso.symm.continuous⟩) := by
  ext φ
  rw [back_apply, LQGMetric.ofCont_apply, HigherDimLQGMetric.ofCont_apply, ← ST.integral_planeIso]
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  change φ (planeIso z) * w z = φ (planeIso z) * w (planeIso.symm (planeIso z))
  rw [planeIso.symm_apply_apply]

theorem back_addConst (g : DistC) (c : ℝ) : back (LQGMetric.addConst g c) = HigherDimLQGMetric.addConst (back g) c := by
  have h := back_ofCont (ContinuousMap.const ℂ c)
  change back g + back (LQGMetric.ofCont (ContinuousMap.const ℂ c)) = back g + _
  rw [h]; rfl

/-! ### The two normalizations -/

/-- the average over the unit sphere, in the sense of the library for `ℝ^d` -/
def sa (g : DistC) : ℝ := sphereAvg (back g) 1 0

theorem measurable_sa : Measurable sa := (HigherDimLQGMetric.measurable_sphereAvg_left 1 0).comp measurable_back

/-- the normalized field on `ℝ²` -/
def kk (g : DistC) : Distribution 2 := HigherDimLQGMetric.addConst (back g) (-sa g)

theorem addConst_addConst (h : Distribution 2) (a b : ℝ) : HigherDimLQGMetric.addConst (HigherDimLQGMetric.addConst h a) b = HigherDimLQGMetric.addConst h (a + b) := by
  ext φ
  simp only [HigherDimLQGMetric.addConst, HigherDimLQGMetric.addFun]
  change (h φ + HigherDimLQGMetric.ofCont _ φ) + HigherDimLQGMetric.ofCont _ φ = h φ + HigherDimLQGMetric.ofCont _ φ
  simp only [HigherDimLQGMetric.ofCont_apply, ContinuousMap.const_apply, integral_mul_const]
  ring

theorem addConst_zero (h : Distribution 2) : HigherDimLQGMetric.addConst h 0 = h := by
  ext φ
  change h φ + HigherDimLQGMetric.ofCont _ φ = h φ
  simp only [HigherDimLQGMetric.ofCont_apply, ContinuousMap.const_apply, mul_zero, integral_zero, add_zero]

/-- **`kk (pin h) = h`** almost surely -/
theorem ae_kk_pin {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {h : Ω → Distribution 2} (hh : IsNormalizedLGF h P) : ∀ᵐ ω ∂P, kk (Tgt.pin (h ω)) = h ω := by
  filter_upwards [hh.2, hh.1.ae_exists_tendsto_sphereAvgSeq le_rfl one_pos 0] with ω h1 h2
  obtain ⟨a, ha⟩ := h2
  have h3 := fun c => HigherDimLQGMetric.sphereAvg_addConst_of_tendsto (by omega : 1 ≤ 2) ha c
  rw [kk, sa, Tgt.pin, back_addConst, back_toPlane, h3, h1, zero_add, addConst_addConst, add_neg_cancel, addConst_zero]

theorem isProb : IsProbabilityMeasure normGFFLaw := SupercriticalLQGUniqueness.B2.PfeAxioms.normalized_canonical_model.1

theorem isNorm_id : SupercriticalLQGUniqueness.IsNormalizedWholePlaneGFF (id : DistC → DistC) normGFFLaw := SupercriticalLQGUniqueness.B2.PfeAxioms.normalized_canonical_model.2

theorem measurable_kk : Measurable kk := by
  refine HigherDimLQGMetric.measurable_distOn_iff.2 fun φ => ?_
  have e : (fun g => kk g φ) = fun g => back g φ + (∫ x, φ x) * -sa g := funext fun g => by
    change back g φ + HigherDimLQGMetric.ofCont _ φ = _
    simp only [HigherDimLQGMetric.ofCont_apply, ContinuousMap.const_apply, integral_mul_const]
  rw [e]
  exact ((HigherDimLQGMetric.measurable_distOn_apply φ).comp measurable_back).add (measurable_sa.neg.const_mul _)

/-- the law of `pin h` -/
theorem map_pin {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {h : Ω → Distribution 2} (hh : IsNormalizedLGF h P) : P.map (fun ω => Tgt.pin (h ω)) = normGFFLaw := by
  have : IsProbabilityMeasure normGFFLaw := isProb
  have h1 := SupercriticalLQGUniqueness.map_eq_of_candidate_normalized (Tgt.pin_normalized hh) isNorm_id
  rwa [Measure.map_id] at h1

/-- **`kk` is a normalized field.** -/
theorem isNormalized_kk : IsNormalizedLGF kk normGFFLaw := by
  have h0 := (HigherDimLQGMetric.normLGFLaw_spec 2 le_rfl).2.1
  have : IsProbabilityMeasure (normLGFLaw 2) := (HigherDimLQGMetric.normLGFLaw_spec 2 le_rfl).1
  refine HigherDimLQGMetric.l8_isNormalizedLGF_of_map_eq measurable_kk h0 ?_
  have hm : Measurable (Tgt.pin : Distribution 2 → DistC) := (Tgt.pin_normalized h0).1.measurable
  have h1 : (normLGFLaw 2).map Tgt.pin = normGFFLaw := map_pin h0
  rw [← h1, Measure.map_map measurable_kk hm]
  exact Measure.map_congr (ae_kk_pin h0)

/-! ### The cutoffs -/

/-- the cutoff field on `ℂ`, before the normalization -/
def J (κ : Mollifier 2) (ε : Scale) (g : DistC) : C(ℂ, ℝ) := onC (mollifiedField κ ε (back g))

theorem moll_kk (κ : Mollifier 2) (ε : Scale) (g : DistC) : mollifiedField κ ε (kk g) = mollifiedField κ ε (back g) + ContinuousMap.const _ (-sa g) := by
  ext x
  change mollify κ ε (back g) x + mollify κ ε (HigherDimLQGMetric.ofCont (ContinuousMap.const _ (-sa g))) x = mollify κ ε (back g) x + -sa g
  rw [Dir.mollify_const]

theorem nfld_kk (ψ a : ℝ) (κ : Mollifier 2) (ε : Scale) (g : DistC) : nfld ψ a (mollifiedField κ ε (kk g)) = nfld ψ a (mollifiedField κ ε (back g)) + ContinuousMap.const _ (-sa g) := by
  rw [moll_kk, nfld, nfld]; abel

theorem continuous_onC : Continuous onC := ContinuousMap.continuous_precomp _

theorem supp_test (κ : Mollifier 2) (ε : Scale) {ρ : ℝ} (hκ : tsupport κ.1 ⊆ Metric.closedBall 0 ρ) (x : ℂ) : tsupport (ST.pullTest (mollifierTest κ ε (planeIso x)) : ℂ → ℝ) ⊆ Metric.closedBall x (ε.1 * (1 + ρ)) := by
  refine closure_minimal (fun y hy => ?_) Metric.isClosed_closedBall
  have h1 : (ε.1 ^ 2)⁻¹ * κ.1 (ε.1⁻¹ • (planeIso x - planeIso y)) ≠ 0 := hy
  have h2 := hκ (subset_tsupport _ (right_ne_zero_of_mul h1))
  have h3 : 0 < ε.1 := ε.2
  rw [mem_closedBall_zero_iff, norm_smul, norm_inv, Real.norm_of_nonneg h3.le, ← map_sub, planeIso.norm_map, inv_mul_le_iff₀ h3] at h2
  rw [Metric.mem_closedBall, dist_comm, dist_eq_norm]
  linarith

/-- **The cutoffs are local.** -/
theorem cutoff_J {κ : ℕ → Mollifier 2} {ε : ℕ → Scale} {ρ : ℕ → ℝ} {e : ℕ → Ioi (0 : ℝ)} (hκ : ∀ n, tsupport (κ n).1 ⊆ Metric.closedBall 0 (ρ n)) (he : ∀ n, √(e n : ℝ) = (ε n).1 * (1 + ρ n)) (h0 : Tendsto (fun n => (e n : ℝ)) atTop (𝓝 0)) :
    Cutoff (fun n => J (κ n) (ε n)) e where
  meas n := continuous_onC.measurable.comp ((measurable_mollifiedField _ _).comp measurable_back)
  sub n f w := rfl
  const n f c := by
    ext x
    change mollify (κ n) (ε n) (back (LQGMetric.addConst f c)) (planeIso x) = mollify (κ n) (ε n) (back f) (planeIso x) + c
    rw [back_addConst]
    change mollify (κ n) (ε n) (back f) (planeIso x) + mollify (κ n) (ε n) (HigherDimLQGMetric.ofCont (ContinuousMap.const _ c)) (planeIso x) = _
    rw [Dir.mollify_const]
  loc n U f f' hf x hx := by
    refine LQGMetric.DFGPS.L217.apply_eq_of_restrictTo_eq hf _ ((supp_test (κ n) (ε n) (hκ n) x).trans ?_)
    rwa [← he n]
  conv w := by
    have hs : Tendsto (fun n => √(e n : ℝ)) atTop (𝓝 0) := by
      have h1 := (Real.continuous_sqrt.tendsto 0).comp h0
      rw [Real.sqrt_zero] at h1; exact h1
    set F : C(Space 2, ℝ) := w.comp ⟨planeIso.symm, planeIso.symm.continuous⟩ with hF
    refine ContinuousMap.tendsto_iff_forall_isCompact_tendstoUniformlyOn.2 fun K hK => Metric.tendstoUniformlyOn_iff.2 fun η hη => ?_
    have hK1 : IsCompact (Metric.cthickening 1 (planeIso '' K)) := (hK.image planeIso.continuous).cthickening
    obtain ⟨δ, hδ, hu⟩ := Metric.uniformContinuousOn_iff.1 (hK1.uniformContinuousOn_of_continuous F.continuous.continuousOn) (η / 2) (by positivity)
    filter_upwards [hs.eventually (gt_mem_nhds (lt_min hδ one_pos))] with n hn x hx
    rw [he n] at hn
    have hε : 0 < (ε n).1 := (ε n).2
    have h1 : |mollify (κ n) (ε n) (HigherDimLQGMetric.ofCont F) (planeIso x) - F (planeIso x)| ≤ η / 2 := by
      refine Dir.abs_mollify_sub_le' _ _ _ _ fun y hy => ?_
      have h2 : ‖y‖ ≤ ρ n := by simpa using hκ n hy
      have h3 : dist (planeIso x - (ε n).1 • y) (planeIso x) < min δ 1 := by
        rw [dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_smul, Real.norm_of_nonneg hε.le]
        nlinarith
      have h4 : planeIso x ∈ planeIso '' K := mem_image_of_mem _ hx
      exact (hu _ (Metric.mem_cthickening_of_dist_le _ _ _ _ h4 (h3.le.trans (min_le_right _ _))) _ (Metric.self_subset_cthickening _ h4) (h3.trans_le (min_le_left _ _))).le
    have h5 : F (planeIso x) = w x := by change w (planeIso.symm (planeIso x)) = w x; rw [planeIso.symm_apply_apply]
    have h6 : J (κ n) (ε n) (LQGMetric.ofCont w) x = mollify (κ n) (ε n) (HigherDimLQGMetric.ofCont F) (planeIso x) := by
      change mollify _ _ (back (LQGMetric.ofCont w)) (planeIso x) = _
      rw [back_ofCont]
    rw [dist_comm, Real.dist_eq, h6, ← h5]
    linarith

end AlmostSureLFPP.Bor
