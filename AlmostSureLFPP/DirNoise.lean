import AlmostSureLFPP.DirShift
import AlmostSureLFPP.JshJoint
import NonposCharge.Proofs.S14Str
import NonposCharge.Proofs.S14SysB

/-!
# J20, fifth part: the shift of the white noise

For a test function `v` of the noise which lives on scales `u < 1`: the setup `sh S v` of the noise `W + v` has the sharp fields `H_t + T_t v`, the distribution `H_{0,∞} + Tv` and the same coarse part `g`. It is a setup for an equivalent probability measure, `exists_noise_shift`.
So its pinned field is `h + Tv - ⟨Tv,σ⟩` and its cutoffs are those of `S` plus `T_t v - ⟨Tv,σ⟩`, `ae_shift`; and `T_t v = Tv` as soon as `v` vanishes on the scales `≤ 2^{-t}`.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology Set
open PositiveQMetric NonposCharge NonposCharge.Proofs
open HigherDimLQGMetric (IsNormalizedLGF addFun ofCont addConst unitSphereProb sphereAvg)
open scoped ENNReal NNReal RealInnerProductSpace

namespace AlmostSureLFPP.Dir

variable {d : ℕ}

/-! ### The shifts of the sharp fields -/

theorem continuous_sharpVec (K : NoiseKernel d) : Continuous fun p : ℝ≥0 × Space d => Jsh.sharpVec K.1 p.1 p.2 := by
  have h1 : Continuous fun p : ℝ≥0 × Space d => Jsh.pt (p.1 : ℝ) p.2 := Jsh.continuous_pt.comp ((NNReal.continuous_coe.comp continuous_fst).prodMk continuous_snd)
  have h2 : Continuous fun q : Fin (d + 1) → ℝ => Jsh.sharpVec K.1 (Jsh.depth q) (Jsh.pos q) := by
    refine continuous_iff_continuousAt.2 fun q => ?_
    obtain ⟨C, hC, h⟩ := Jsh.exists_norm_sharpVec_sub_le K.2 (‖q‖ + 1)
    refine tendsto_iff_norm_sub_tendsto_zero.2 ?_
    have h3 : Tendsto (fun q' : Fin (d + 1) → ℝ => √(C * ‖q' - q‖)) (𝓝 q) (𝓝 0) := by
      have h4 : Continuous fun q' : Fin (d + 1) → ℝ => √(C * ‖q' - q‖) := by fun_prop
      simpa using h4.tendsto q
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ h3
    filter_upwards [Metric.ball_mem_nhds q one_pos] with q' hq'
    refine Real.le_sqrt_of_sq_le (h q' q ?_ (by linarith))
    have h5 : ‖q' - q‖ < 1 := by simpa [dist_eq_norm] using hq'
    have h6 := norm_le_norm_add_norm_sub' q' q
    linarith
  have h3 := h2.comp h1
  refine h3.congr fun p => ?_
  change Jsh.sharpVec K.1 (Jsh.depth (Jsh.pt (p.1 : ℝ) p.2)) p.2 = _
  rw [Jsh.depth_pt (NNReal.coe_nonneg p.1)]

/-- `T_t v(x) = ⟨v, v_{t,x}⟩` -/
def ipv (v : WhiteNoiseIndex d) (K : NoiseKernel d) (p : ℝ≥0 × Space d) : ℝ := ⟪v, Jsh.sharpVec K.1 p.1 p.2⟫

theorem continuous_ipv (v : WhiteNoiseIndex d) (K : NoiseKernel d) : Continuous (ipv v K) := (innerSL ℝ v).continuous.comp (continuous_sharpVec K)

/-- `T_t v`, the shift of `H_t` -/
def TS (v : TestNoise d) (K : NoiseKernel d) (t : ℝ≥0) : C(Space d, ℝ) := ⟨fun x => ipv v.toL2 K (t, x), (continuous_ipv v.toL2 K).comp (Continuous.prodMk_right t)⟩

theorem continuous_TS (v : TestNoise d) (K : NoiseKernel d) : Continuous fun p : ℝ≥0 × Space d => TS v K p.1 p.2 := continuous_ipv v.toL2 K

theorem sharpVec_eq (K : NoiseKernel d) (t : ℝ) (x : Space d) : Jsh.sharpVec K.1 t x = bandKer K 0 t x := by
  rw [bandKer, neg_zero, Real.rpow_zero]; rfl

variable [NeZero d]

omit [NeZero d] in
theorem TS_eq (v : TestNoise d) (K : NoiseKernel d) (t : ℝ≥0) (h : ∀ p : ℝ × Space d, p.1 ≤ (2 : ℝ) ^ (-(t : ℝ)) → v.toFun p = 0) : TS v K t = shiftC v K := by
  ext x
  change ⟪v.toL2, Jsh.sharpVec K.1 t x⟫ = v.T K x
  rw [sharpVec_eq, v.T_eq_inner K h]

omit [NeZero d] in
/-- the coarse part is not changed -/
theorem inner_coarse (v : TestNoise d) (K : NoiseKernel d) (h : ∀ p : ℝ × Space d, 1 ≤ p.1 → v.toFun p = 0) (x : Space d) : ⟪v.toL2, coarseVector K ⟨1, zero_lt_one⟩ x⟫ = 0 := by
  rw [MeasureTheory.L2.inner_def]
  refine integral_eq_zero_of_ae ?_
  filter_upwards [coeFn_coarseVector K ⟨1, zero_lt_one⟩ x, (v.smooth.continuous.memLp_of_hasCompactSupport v.compact (p := 2)).coeFn_toLp] with p e1 e2
  rw [e1, TestNoise.toL2, e2, coarseRepresentative]
  by_cases hp : (1 : ℝ) ≤ p.1
  · rw [h p hp, inner_zero_left]; rfl
  · rw [indicator_of_notMem (show p.1 ∉ Ici (1 : ℝ) from hp), inner_zero_right]; rfl

/-! ### The shifted setup -/

variable {K : NoiseKernel d} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}

/-- the setup of the noise `W + v`, for a probability measure under which `W + v` is a white noise -/
def sh (S : Setup K P) (v : TestNoise d) (hv : ∀ p : ℝ × Space d, 1 ≤ p.1 → v.toFun p = 0) {P' : Measure Ω} (hac : P' ≪ P) (hW : IsWhiteNoise P' fun u ω => S.W u ω + ⟪v.toL2, u⟫) : Setup K P' where
  W := fun u ω => S.W u ω + ⟪v.toL2, u⟫
  H := fun s t x ω => S.H s t x ω + if s = t then 0 else ⟪v.toL2, bandKer K s t x⟫
  Hfine := fun ω => addFun (S.Hfine ω) (shiftC v K)
  g := S.g
  whiteNoise := hW
  band := fun s t hst => by
    have hb := S.band s t hst
    simp only [ite_eq_right hst.ne]
    refine ⟨fun ω => (hb.continuous ω).add ((innerSL ℝ v.toL2).continuous.comp (HigherDimLFPP.Upper.continuous_bandVec K.2 (Real.rpow_pos_of_pos two_pos _) _)), fun x => (hb.measurable x).add_const _, fun x => ?_⟩
    filter_upwards [hac.ae_le (hb.ae_eq x)] with ω h
    exact congrArg (· + _) h
  band_self := fun s x ω => by rw [S.band_self, ite_eq_left rfl, add_zero]
  fine := by
    refine ⟨(HigherDimLQGMetric.measurable_addFun_left _).comp S.fine.measurable, fun φ => ?_⟩
    filter_upwards [hac.ae_le (S.fine.ae_pairing φ)] with ω h
    change S.Hfine ω φ + ofCont (shiftC v K) φ = _
    rw [h, inner_fineVector_eq]
  coarse := by
    refine ⟨S.coarse.continuous, S.coarse.measurable, fun x => ?_⟩
    filter_upwards [hac.ae_le (S.coarse.ae_eq x)] with ω h
    change S.g ω x = S.W _ ω + ⟪v.toL2, _⟫
    rw [inner_coarse v K hv x, add_zero]; exact h

theorem sh_sharp (S : Setup K P) (v : TestNoise d) (hv : ∀ p : ℝ × Space d, 1 ≤ p.1 → v.toFun p = 0) {P' : Measure Ω} (hac : P' ≪ P) (hW : IsWhiteNoise P' fun u ω => S.W u ω + ⟪v.toL2, u⟫) (t : ℝ≥0) (ω : Ω) :
    (sh S v hv hac hW).sharp t ω = S.sharp t ω + TS v K t := by
  ext x
  change S.H 0 t x ω + (if (0 : ℝ) = t then 0 else ⟪v.toL2, bandKer K 0 t x⟫) = S.H 0 t x ω + ⟪v.toL2, Jsh.sharpVec K.1 t x⟫
  rw [sharpVec_eq]
  split_ifs with h
  · rw [← h, ← sharpVec_eq, Jsh.sharpVec_zero K.2, inner_zero_right]
  · rfl

theorem sh_joint (S : Setup K P) (hS : HasJointSharpField S) (v : TestNoise d) (hv : ∀ p : ℝ × Space d, 1 ≤ p.1 → v.toFun p = 0) {P' : Measure Ω} (hac : P' ≪ P) (hW : IsWhiteNoise P' fun u ω => S.W u ω + ⟪v.toL2, u⟫) :
    HasJointSharpField (sh S v hv hac hW) := by
  filter_upwards [hac.ae_le hS] with ω h
  simp only [sh_sharp]
  exact h.add (continuous_TS v K)

/-- the pinned field and the cutoffs of the shifted setup -/
theorem ae_shift (hd : 3 ≤ d) (S : Setup K P) (v : TestNoise d) (hv : ∀ p : ℝ × Space d, 1 ≤ p.1 → v.toFun p = 0) {P' : Measure Ω} (hac : P' ≪ P) (hW : IsWhiteNoise P' fun u ω => S.W u ω + ⟪v.toL2, u⟫) :
    ∀ᵐ ω ∂P, (sh S v hv hac hW).hp .sphere ω = addFun (S.hp .sphere ω) (shiftC v K - ContinuousMap.const _ (sav (shiftC v K))) ∧
      ∀ ε : ℝ, (sh S v hv hac hW).hcut .sphere ε ω = S.hcut .sphere ε ω + (TS v K (cutT ε) - ContinuousMap.const _ (sav (shiftC v K))) := by
  filter_upwards [S.ae_sphereLimit hd] with ω h
  have h1 : fineCoarseSum (sh S v hv hac hW).Hfine (sh S v hv hac hW).g ω = addFun (fineCoarseSum S.Hfine S.g ω) (shiftC v K) := by
    change S.Hfine ω + ofCont (shiftC v K) + ofCont (S.g ω) = S.Hfine ω + ofCont (S.g ω) + ofCont (shiftC v K)
    abel
  have h2 : (sh S v hv hac hW).pinConst .sphere ω = S.pinConst .sphere ω + sav (shiftC v K) := by
    change sphereAvg (fineCoarseSum _ _ ω) 1 0 = _
    rw [h1, HigherDimLQGMetric.sphereAvg_addFun_of_tendsto h]
    simp only [zero_add, one_smul]; rfl
  have h3 : (sh S v hv hac hW).Gp .sphere ω = S.Gp .sphere ω - ContinuousMap.const _ (sav (shiftC v K)) := by
    ext x
    change S.g ω x - (sh S v hv hac hW).pinConst .sphere ω = S.g ω x - S.pinConst .sphere ω - sav (shiftC v K)
    rw [h2]; ring
  refine ⟨?_, fun ε => ?_⟩
  · change addFun (addFun (S.Hfine ω) (shiftC v K)) ((sh S v hv hac hW).Gp .sphere ω) = addFun (addFun (S.Hfine ω) (S.Gp .sphere ω)) _
    rw [addFun_add, addFun_add, h3]; congr 1; abel
  · change (sh S v hv hac hW).sharp (cutT ε) ω + (sh S v hv hac hW).Gp .sphere ω = S.sharp (cutT ε) ω + S.Gp .sphere ω + _
    rw [sh_sharp, h3]; abel

/-- **the change of measure for the noise** -/
theorem exists_noise_shift (S : Setup K P) (v : TestNoise d) : ∃ P' : Measure Ω, IsProbabilityMeasure P' ∧ P' ≪ P ∧ P ≪ P' ∧ IsWhiteNoise P' fun u ω => S.W u ω + ⟪v.toL2, u⟫ := by
  have := S.isProbabilityMeasure
  have hN := S10Lim.measurable_noise S
  have hs := Sys14.measurable_shiftNoise v.toL2
  have e : P.map (fun ω => shiftNoise v.toL2 fun u => S.W u ω) = (S10Lim.noiseLaw S).withDensity (cmDensity v.toL2) := by
    rw [← Sys14.noiseLaw_shift, S10Lim.noiseLaw, Measure.map_map hs hN]; rfl
  obtain ⟨P', h1, h2, h3, h4⟩ := exists_measure P hN (hs.comp hN) (by rw [show (shiftNoise v.toL2 ∘ fun ω u => S.W u ω) = fun ω => shiftNoise v.toL2 fun u => S.W u ω from rfl, e]; exact withDensity_absolutelyContinuous _ _)
    (by
      rw [show (shiftNoise v.toL2 ∘ fun ω u => S.W u ω) = fun ω => shiftNoise v.toL2 fun u => S.W u ω from rfl, e]
      exact withDensity_absolutelyContinuous' (Sys14.measurable_cmDensity _).aemeasurable (Eventually.of_forall fun w => (ENNReal.ofReal_pos.2 (Real.exp_pos _)).ne'))
  refine ⟨P', h1, h2, h3, fun f => (S.whiteNoise.measurable f).add_const _, fun {ι} _ f c => ?_⟩
  have hm : Measurable fun w : Noise d => ∑ i, c i * w (f i) := Finset.measurable_sum _ fun i _ => measurable_const.mul (measurable_pi_apply (f i))
  refine ⟨(hm.comp (hs.comp hN)).aemeasurable, ?_⟩
  have h5 := (S10Can.noiseLaw_isWhiteNoise S).hasLaw f c
  have h6 := h5.map_eq
  rw [show S10Lim.noiseLaw S = P'.map (shiftNoise v.toL2 ∘ fun ω u => S.W u ω) from h4.symm, Measure.map_map hm (hs.comp hN)] at h6
  exact h6

end AlmostSureLFPP.Dir
