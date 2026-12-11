import PositiveQMetric.S10.LimitInverse
import PositiveQMetric.S14.BridgedSrcPinId
import PositiveQMetric.S14.BridgedSrcSingle
import PositiveQMetric.Field.Realization
import HigherDimLQGMetric.Sphere.Conv

/-!
# PR-SV-10 round 4: Theorem 11.1(3) for the pin-free limit metric of a source coupling

PR-SV-14's `SrcMeshPinFree C` asks, for the pin-free metric `e^{ξπ}·E₁ = D(H)` of a source
coupling (`i09E1pf`, `H = srcHc(noise)` the pre-pinned field), for a first inverse moment of the
annulus crossing in the unit `c_r e^{ξ H_r(z)}`, uniformly in `z` and in every scale `r > 0`, with
ONE profile `c` satisfying (13.2) (`hinv`, `hc`, `hprof`).

* `s10l_hlim_eq_limitField_ae`: on every noise-keeping coupling the two limiting field
  coordinates agree a.s. (the A.1 coordinate and its I08 model copy are graph-related at every
  index, and the joint law passes to the limit);
* `s10l_annulusCross_scaleR`: the crossing of `l·D` is `l` times the crossing of `D`;
* `s10l_srcHinv`: `SrcMeshPinFree.hinv` in exactly its form, with the tight profile
  `c = s10lProfile p (ε ∘ C.φ)` of `S10/LimitProfile.lean`: the pin cancels (the limit field is
  `H − π` a.s., `i09h1_eq_srcField_ae`; sphere averages of the LGF `H` converge a.s.);
* `s10l_srcProfile_fields`: `hc` and `hprof` for the same profile, with `Q = Q p`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace PositiveQMetric.S14

open S11 Bridges Interfaces Assembly

attribute [local instance] epigraphBorel

/-! ## The two limiting field coordinates agree -/

/-- **The limiting A.1 field coordinate is the limiting field of the pairing coupling**, a.s. -/
theorem s10l_hlim_eq_limitField_ae {p : Parameters} {ε : ℕ → Scale} {I2 : S11Prop112 p ε}
    {I8 : S11Prop82 p ε} {N : S11NoiseModel p} (C : S11LFPPNoiseCoupling p ε I2 I8 N) :
    ∀ᵐ x ∂C.P, C.toPairing.base.hlim x = C.toPairing.limitField x := by
  let A := S11NCoordinateValue p.d I8.Core N.J (.inr (some (.inl ())))
  let B := S11NCoordinateValue p.d I8.Core N.J (.inr none)
  let F : S11NArray p.d I8.Core N.J → A × B := fun y =>
    (y (.inr (some (.inl ()))), y (.inr none))
  have hF : Measurable F := (measurable_pi_apply _).prodMk (measurable_pi_apply _)
  have hFc : Continuous F := (continuous_apply _).prodMk (continuous_apply _)
  let G : Set (A × B) := {y | (y.2 : I08FieldModel p.d) =
    I08FieldModel.ofDist (y.1 : Distribution p.d)}
  have hG : MeasurableSet G := measurableSet_eq_fun measurable_snd
    ((I08FieldModel.measurable_ofDist p.d).comp measurable_fst)
  let law : ProbabilityMeasure (A × B) :=
    ⟨N.PW.map (fun ω => F (noiseArray N I2 I8 C.θ C.M 0 ω)), inferInstance⟩
  have hlaw : ∀ k, C.P.map (fun x => F (x.1 k)) = (law : Measure (A × B)) := fun k => by
    rw [C.map_law k hF]
    rfl
  have h := limit_law_of_ae_tendsto C.P (fun k x => F (x.1 k)) (fun x => F x.2)
    (fun k => hF.comp ((measurable_pi_apply k).comp measurable_fst)) (hF.comp measurable_snd)
    (C.conv.mono fun x hx => (hFc.tendsto _).comp hx) law hlaw
  have himg : ∀ᵐ y ∂(law : Measure (A × B)), y ∈ G := by
    change ∀ᵐ y ∂N.PW.map (fun ω => F (noiseArray N I2 I8 C.θ C.M 0 ω)), y ∈ G
    exact (ae_map_iff (hF.comp (measurable_noiseArray N I2 I8 C.θ C.M 0)).aemeasurable hG).mpr
      (ae_of_all _ fun ω => rfl)
  rw [← h] at himg
  filter_upwards [ae_of_ae_map (hF.comp measurable_snd).aemeasurable himg] with x hx
  change x.2 (.inr (some (.inl ()))) = I08FieldModel.toDist (x.2 (.inr none))
  have hx' : (x.2 (.inr none) : I08FieldModel p.d) =
      I08FieldModel.ofDist (x.2 (.inr (some (.inl ()))) : Distribution p.d) := hx
  rw [hx']
  rfl

/-! ## Crossings of a rescaled metric -/

/-- The annulus crossing of `l·M` is `l` times that of `M`. -/
theorem s10l_annulusCross_scaleR {d : ℕ} (M : LSCMetric (Fin d → ℝ)) {l : ℝ} (hl : 0 < l)
    (z : Fin d → ℝ) (r : ℝ) :
    annulusCross (M.scaleR hl).toExtMetric z r = ENNReal.ofReal l * annulusCross M.toExtMetric z r := by
  have h0 : ENNReal.ofReal l ≠ 0 := (ENNReal.ofReal_pos.mpr hl).ne'
  have ht : ENNReal.ofReal l ≠ ⊤ := ENNReal.ofReal_ne_top
  rw [LSCMetric.toExtMetric_scaleR]
  simp only [annulusCross, ExtMetric.scaleR_apply, ENNReal.mul_iInf_of_ne h0 ht]

/-! ## `SrcMeshPinFree.hinv`, `hc`, `hprof` with the tight profile -/

variable {p : Parameters} {ε : ℕ → Scale} {I2 : S11Prop112 p ε} {I8 : S11Prop82 p ε}

/-- The pre-pinned field of the noise coordinates is a whole-space LGF under the noise law. -/
theorem s10l_srcHc_isWholeSpaceLGF (d : ℕ) [NeZero d] :
    HigherDimLQGMetric.IsWholeSpaceLGF (srcHc d) (srcNoiseLaw d) :=
  isWholeSpaceLGF_of_smoothPinned_realization (isWhiteNoise_srcWc d) (srcKernel d)
    (measurable_srcHc d) (srcHc_pairing d)

/-- **`SrcMeshPinFree.hinv` with the tight profile** (Theorem 11.1(3) for the pin-free limit
metric `D(H)` at every scale `r > 0`, one profile). -/
theorem s10l_srcHinv (hd : 2 ≤ p.d) [NeZero p.d] (H : XferS11Inputs p) (est : UniformEstimates p)
    (hε : Tendsto ε atTop smallScales) (C : SrcCoupling p ε I2 I8) :
    DInverseCrossingInput (i09P1 C) (i09E1pf C) (fun z r ws =>
      s10lProfile p (ε ∘ C.φ) r *
        Real.exp (p.ξ.1 * HigherDimLQGMetric.sphereAvg (i09H1 C ws) r (coordEquiv p.d z))) := by
  obtain ⟨M, hM, hmom⟩ := s10l_raw_cross_moment H est (q := 1) one_pos (by norm_num)
  obtain ⟨k₀, hCraw, heq⟩ := src_assembly_metric_ae H hε C
  have hμW : C.P.map C.noiseLim = srcNoiseLaw p.d := C.noiseLim_law
  have hpin : ∀ᵐ s ∂C.P, C.toPairing.base.hlim s = S13.srcField (srcHc p.d) (C.noiseLim s) :=
    ae_of_ae_map (C.measurable_noiseLim.prodMk measurable_id).aemeasurable
      (i09h1_eq_srcField_ae C)
  refine ⟨M, hM, fun z r hr => ?_⟩
  set x : Space p.d := coordEquiv p.d z with hx
  set c : ℝ → ℝ := s10lProfile p (ε ∘ C.φ) with hc
  let g : (ℕ → ℝ) × S11NSpace p.d I8.Core (srcModel p ε).J → ℝ≥0∞ := fun ws =>
    ENNReal.ofReal (c r * Real.exp (p.ξ.1 * HigherDimLQGMetric.sphereAvg (srcHc p.d ws.1) r x)) /
      (ENNReal.ofReal (pinScale p ws.1) *
        S13.cross (i09CloseCode C ws.2).toExtMetric x r (2 * r))
  have hpt : (fun ws => ENNReal.ofReal (c r * Real.exp (p.ξ.1 *
      HigherDimLQGMetric.sphereAvg (i09H1 C ws) r x)) /
      annulusCross (i09E1pf C ws).toExtMetric z r) = g := by
    funext ws
    simp only [g, i09E1pf, s10l_annulusCross_scaleR, i09E1, annulusCross_toFin _ _ hr, i09H1]
    rfl
  have hgm : Measurable g := by
    refine Measurable.div ?_ ?_
    · exact ENNReal.measurable_ofReal.comp (measurable_const.mul (Real.measurable_exp.comp
        (measurable_const.mul ((HigherDimLQGMetric.measurable_sphereAvg_left r x).comp
          ((measurable_srcHc p.d).comp measurable_fst)))))
    · exact (ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp (measurable_const.mul
        ((measurable_srcPinN p.d).comp measurable_fst)))).mul
        ((measurable_cross_of_epi (i09_close_measurable_epi C) x r (2 * r)).comp measurable_snd)
  rw [hpt]
  refine ⟨hgm.aemeasurable, ?_⟩
  change ∫⁻ ws, g ws ∂(C.P.map fun s => (C.noiseLim s, s)) ≤ M
  rw [lintegral_map hgm (C.measurable_noiseLim.prodMk measurable_id :
    Measurable fun s => (C.noiseLim s, s))]
  have hconv0 := (s10l_srcHc_isWholeSpaceLGF p.d).ae_exists_tendsto_sphereAvgSeq hd hr x
  rw [← hμW] at hconv0
  have hconv := ae_of_ae_map C.measurable_noiseLim.aemeasurable hconv0
  refine le_trans (le_of_eq (lintegral_congr_ae ?_)) (hmom (ε ∘ C.φ) _ hCraw ⟨r, hr⟩ x)
  filter_upwards [hconv, hpin, s10l_hlim_eq_limitField_ae C, heq] with s hs1 hs2 hs3 hs4
  obtain ⟨a, ha⟩ := hs1
  rw [ENNReal.rpow_one]
  change _ = ENNReal.ofReal (s10lPUnit p (ε ∘ C.φ) r x (C.toPairing.limitField s)) /
    S13.cross ((C.toPairing.assemblyCoupling k₀).metric s).toExtMetric x r (2 * r)
  rw [hs4, ← hs3, hs2]
  simp only [g, s10lPUnit, S13.srcField,
    HigherDimLQGMetric.sphereAvg_addConst_of_tendsto (by omega : 1 ≤ p.d) ha]
  set sA := HigherDimLQGMetric.sphereAvg (srcHc p.d (C.noiseLim s)) r x
  set X := S13.cross (i09CloseCode C s).toExtMetric x r (2 * r)
  have hB : 0 < pinScale p (C.noiseLim s) := pinScale_pos p _
  have h0 : ENNReal.ofReal (pinScale p (C.noiseLim s)) ≠ 0 := (ENNReal.ofReal_pos.mpr hB).ne'
  have ht : ENNReal.ofReal (pinScale p (C.noiseLim s)) ≠ ⊤ := ENNReal.ofReal_ne_top
  have e1 : c r * Real.exp (p.ξ.1 * (sA + -S13.srcPin (srcHc p.d) (C.noiseLim s))) =
      c r * Real.exp (p.ξ.1 * sA) / pinScale p (C.noiseLim s) := by
    rw [mul_add, Real.exp_add, mul_neg, Real.exp_neg, pinScale, srcPinN, S13.srcPin]
    field_simp
  rw [e1, ENNReal.ofReal_div_of_pos hB, div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv,
    ENNReal.mul_inv (Or.inl h0) (Or.inl ht), mul_assoc]

/-- **`SrcMeshPinFree.hc` and `hprof` with the tight profile** (`Q = Q p`). -/
theorem s10l_srcProfile_fields (est : UniformEstimates p) (hε : Tendsto ε atTop smallScales)
    (φ : ℕ → ℕ) (hφ : StrictMono φ) :
    (∀ r, 0 < r → 0 < s10lProfile p (ε ∘ φ) r) ∧
      ∃ C₀ : ℝ, 0 < C₀ ∧ ∀ s r : ℝ, 0 < s → s ≤ r →
        s10lProfile p (ε ∘ φ) s / s10lProfile p (ε ∘ φ) r ≤ C₀ * (s / r) ^ (p.ξ.1 * Q p - 1) := by
  have hε0 : Tendsto (fun n => (ε (φ n)).1) atTop (𝓝 0) :=
    tendsto_comap_iff.mp (hε.comp hφ.tendsto_atTop)
  exact ⟨fun r hr => s10lProfile_pos p est hε0 hr, s10l_profile_ratio p est hε0⟩

end PositiveQMetric.S14

#print axioms PositiveQMetric.S14.s10l_hlim_eq_limitField_ae
#print axioms PositiveQMetric.S14.s10l_annulusCross_scaleR
#print axioms PositiveQMetric.S14.s10l_srcHinv
#print axioms PositiveQMetric.S14.s10l_srcProfile_fields
