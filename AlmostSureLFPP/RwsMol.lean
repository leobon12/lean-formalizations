import AlmostSureLFPP.RwsBar
import AlmostSureLFPP.DirShift
import AlmostSureLFPP.SkelC6
import AlmostSureLFPP.SlfZoom

/-!
# C7: the cutoff fields as functions of the noise

`bas`: the field before the convolution, `H_{0,∞}` or `H_t`. On the space of noises:
* `sharp_shift`, `bas_shift`: a shift of the noise by a smooth `v` adds `Tv`;
* `sharp_sim`, `bas_sim`: the scaled noise gives `(H_t - H_j)(z + 2^{-j}·)`;
* `bas_local`: the pairing of `bas - H_j` with a test function with support in `U` is a function of the noise near `U` at `u ≤ 2^{-j}`.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology TopologicalSpace
open PositiveQMetric NonposCharge NonposCharge.Proofs
open HigherDimLQGMetric (addFun ofCont affineComp affinePt)
open NonposCharge.Proofs.S10Loc NonposCharge.Proofs.S10Scl NonposCharge.Proofs.S10Lcl NonposCharge.Proofs.S10Lim
open scoped NNReal ENNReal RealInnerProductSpace Pointwise

namespace AlmostSureLFPP.Rws
variable {d : ℕ} [NeZero d] {K : NoiseKernel d}

/-- the field before the convolution -/
def bas {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} (S : Setup K P) (θ : Bool) (t : ℝ≥0) (ω : Ω) : Distribution d := match θ with
  | true => S.Hfine ω
  | false => ofCont (S.sharp t ω)

variable {γ : Measure (Noise d)} {S₀ : Setup K γ}

theorem shift_ac (hW : S₀.W = fun v w => w v) (v : WhiteNoiseIndex d) : γ.map (shiftNoise v) ≪ γ := by
  have h := Sys14.noiseLaw_shift S₀ v
  rw [noiseLaw_self hW] at h
  rw [h]; exact withDensity_absolutelyContinuous _ _

omit [NeZero d] in
/-- almost sure equality of two random continuous functions -/
theorem ae_eq_of_points {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {f g : Ω → C(Space d, ℝ)} (h : ∀ x, ∀ᵐ ω ∂P, f ω x = g ω x) : ∀ᵐ ω ∂P, f ω = g ω := by
  filter_upwards [ae_all_iff.2 fun n => h (denseSeq (Space d) n)] with ω hω
  exact ContinuousMap.ext fun x => congrFun ((denseRange_denseSeq (Space d)).equalizer (f ω).continuous (g ω).continuous (funext hω)) x

theorem sharp_shift (hW : S₀.W = fun v w => w v) (v : TestNoise d) {t : ℝ≥0} (ht : ∀ p : ℝ × Space d, p.1 ≤ (2 : ℝ) ^ (-(t : ℝ)) → v.toFun p = 0) :
    ∀ᵐ w ∂γ, S₀.sharp t (shiftNoise v.toL2 w) = S₀.sharp t w + TC v K := by
  refine ae_eq_of_points fun x => ?_
  have h1 := (S₀.band_le t.2).ae_eq x
  rw [hW] at h1
  filter_upwards [h1, ae_of_ae_map (S10Loc.measurable_shiftNoise v.toL2).aemeasurable ((shift_ac hW v.toL2).ae_le h1)] with w h2 h3
  change S₀.H 0 t x (shiftNoise v.toL2 w) = S₀.H 0 t x w + v.T K x
  refine h3.trans ?_
  rw [v.T_eq_inner K ht x]
  exact congrArg (· + _) h2.symm

theorem fine_shift (hW : S₀.W = fun v w => w v) (v : TestNoise d) : ∀ᵐ w ∂γ, S₀.Hfine (shiftNoise v.toL2 w) = addFun (S₀.Hfine w) (TC v K) := by
  refine fine_shift_ae_eq S₀ v (F := fun w => S₀.Hfine (shiftNoise v.toL2 w)) ⟨S₀.fine.measurable.comp (S10Loc.measurable_shiftNoise _), fun φ => ?_⟩
  have h := S₀.fine.ae_pairing φ
  rw [hW] at h ⊢
  exact ae_of_ae_map (S10Loc.measurable_shiftNoise v.toL2).aemeasurable ((shift_ac hW v.toL2).ae_le h)

theorem bas_shift (hW : S₀.W = fun v w => w v) (θ : Bool) (v : TestNoise d) {t : ℝ≥0} (ht : ∀ p : ℝ × Space d, p.1 ≤ (2 : ℝ) ^ (-(t : ℝ)) → v.toFun p = 0) :
    ∀ᵐ w ∂γ, bas S₀ θ t (shiftNoise v.toL2 w) = addFun (bas S₀ θ t w) (TC v K) := by
  cases θ with
  | true => exact fine_shift hW v
  | false =>
    filter_upwards [sharp_shift hW v ht] with w h
    change ofCont _ = ofCont _ + ofCont _
    rw [h, HigherDimLQGMetric.ofCont_add]

/-- the affine map `x ↦ z + 2^{-j} x` -/
def af (z : Space d) (j : ℕ) : C(Space d, Space d) := ⟨fun x => z + (2 : ℝ) ^ (-(j : ℝ)) • x, by fun_prop⟩

theorem noiseR_ac (hW : S₀.W = fun v w => w v) (z : Space d) (j : ℕ) : γ.map (noiseR (simN z j)) = γ := noise_sim hW z j

theorem sharp_sim (hd : 3 ≤ d) (hW : S₀.W = fun v w => w v) (z : Space d) (j : ℕ) {t : ℝ≥0} (hjt : (j : ℝ≥0) ≤ t) :
    ∀ᵐ w ∂γ, S₀.sharp (t - j) (noiseR (simN z j) w) = (S₀.sharp t w - S₀.sharp j w).comp (af z j) := by
  have hjt' : (j : ℝ) ≤ t := by exact_mod_cast hjt
  have hsub : ((t - j : ℝ≥0) : ℝ) = t - j := by rw [NNReal.coe_sub hjt, NNReal.coe_natCast]
  refine ae_eq_of_points fun x => ?_
  have h2 := (S₀.band_le (t - (j : ℝ≥0)).2).ae_eq x
  rw [hW] at h2
  have h3 := ae_of_ae_map (μ := γ) (f := noiseR (simN z j)) (measurable_noiseR (simN z j)).aemeasurable (by rw [noiseR_ac hW]; exact h2)
  have h4 : ∀ᵐ w ∂γ, S₀.H j t (z + (2 : ℝ) ^ (-(j : ℝ)) • x) w = S₀.H 0 ((t - j : ℝ≥0) : ℝ) x (noiseR (simN z j) w) := by
    rcases hjt'.eq_or_lt with h | h
    · have e : ((t - j : ℝ≥0) : ℝ) = 0 := by rw [hsub, h, sub_self]
      rw [e, ← h]
      exact Eventually.of_forall fun w => by rw [S₀.band_self, S₀.band_self]
    · have h5 := ((NonposCharge.Proofs.noise_scaling hd S₀ j z (LinearIsometryEquiv.refl ℝ (Space d))).2.1 h).ae_eq x
      rw [hW] at h5
      filter_upwards [h3, h5] with w h6 h7
      refine Eq.trans (h7.trans ?_) h6.symm
      rw [← hsub, sub_self]; rfl
  filter_upwards [h4, ae_band_split hd S₀ t] with w h6 h7
  change S₀.H 0 ((t - j : ℝ≥0) : ℝ) x (noiseR (simN z j) w) = S₀.H 0 t (z + (2 : ℝ) ^ (-(j : ℝ)) • x) w - S₀.H 0 ((j : ℝ≥0) : ℝ) (z + (2 : ℝ) ^ (-(j : ℝ)) • x) w
  rw [← h6, h7 j hjt]
  simp

theorem fine_sim (hd : 3 ≤ d) (hW : S₀.W = fun v w => w v) (z : Space d) (j : ℕ) :
    ∀ᵐ w ∂γ, S₀.Hfine (noiseR (simN z j) w) = affineComp ((2 : ℝ) ^ (-(j : ℝ))) z (S₀.Hfine w - ofCont (S₀.sharp j w)) := by
  have hF : IsFineVersion γ (fun v => S₀.W (noiseSim (j : ℝ) z (LinearIsometryEquiv.refl ℝ (Space d)) v)) K ⟨1, zero_lt_one⟩ fun w => S₀.Hfine (noiseR (simN z j) w) := by
    refine ⟨S₀.fine.measurable.comp (measurable_noiseR _), fun φ => ?_⟩
    have h := S₀.fine.ae_pairing φ
    rw [hW] at h ⊢
    exact ae_of_ae_map (measurable_noiseR (simN z j)).aemeasurable (by rw [noiseR_ac hW z j]; exact h)
  have hj : (j : ℝ).toNNReal = (j : ℝ≥0) := Real.toNNReal_natCast j
  filter_upwards [(NonposCharge.Proofs.noise_scaling hd S₀ j z (LinearIsometryEquiv.refl ℝ (Space d))).2.2.2 (Nat.cast_nonneg j) _ hF] with w h
  rw [hj] at h
  ext φ
  rw [h φ]; rfl

theorem bas_sim (hd : 3 ≤ d) (hW : S₀.W = fun v w => w v) (θ : Bool) (z : Space d) (j : ℕ) {t : ℝ≥0} (hjt : (j : ℝ≥0) ≤ t) :
    ∀ᵐ w ∂γ, bas S₀ θ (t - j) (noiseR (simN z j) w) = affineComp ((2 : ℝ) ^ (-(j : ℝ))) z (bas S₀ θ t w - ofCont (S₀.sharp j w)) := by
  cases θ with
  | true => exact fine_sim hd hW z j
  | false =>
    filter_upwards [sharp_sim hd hW z j hjt] with w h
    change ofCont _ = affineComp _ _ (ofCont _ - ofCont _)
    rw [h, ← HigherDimLQGMetric.ofCont_sub, HigherDimLQGMetric.affineComp_ofCont (Real.rpow_pos_of_pos two_pos _)]
    congr 1
    ext x
    change (S₀.sharp t w - S₀.sharp j w) _ = (S₀.sharp t w - S₀.sharp j w) _
    congr 1
    exact add_comm _ _

omit [NeZero d] in
theorem box_mono {U : Set (Space d)} {R s t : ℝ} (hR : 0 ≤ R) (h : s ≤ t) : noiseBox U (R * (2 : ℝ) ^ (-t)) 0 ((2 : ℝ) ^ (-t)) ⊆ noiseBox U (R * (2 : ℝ) ^ (-s)) 0 ((2 : ℝ) ^ (-s)) := by
  have h1 : (2 : ℝ) ^ (-t) ≤ (2 : ℝ) ^ (-s) := Real.rpow_le_rpow_of_exponent_le one_le_two (neg_le_neg h)
  exact Set.prod_mono (Ioc_subset_Ioc_right h1) (Set.add_subset_add_left (Metric.closedBall_subset_closedBall (mul_le_mul_of_nonneg_left h1 hR)))

theorem bas_local {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} (S : Setup K P) (θ : Bool) {R : ℝ} (hR : IsKernelRadius K R) {U : Set (Space d)} (j : ℕ) {t : ℝ≥0} (hjt : (j : ℝ≥0) ≤ t)
    (φ : Test d) (hφ : ∀ x, x ∉ U → φ x = 0) :
    Measurable[noiseBlockSigma P S.W (noiseBox U (R * (2 : ℝ) ^ (-(j : ℝ))) 0 ((2 : ℝ) ^ (-(j : ℝ))))] fun ω => (bas S θ t ω - ofCont (S.sharp j ω)) φ := by
  have h1 : ∀ s : ℝ≥0, (j : ℝ≥0) ≤ s → Measurable[noiseBlockSigma P S.W (noiseBox U (R * (2 : ℝ) ^ (-(j : ℝ))) 0 ((2 : ℝ) ^ (-(j : ℝ))))] fun ω => fineBelow (S.Hfine ω) (S.sharp s ω) φ := fun s hs => by
    have h2 := measurable_noiseBlockSigma ((HigherDimLQGMetric.measurable_distOn_apply φ).comp (measurable_fineBelow S s)) (fineVector_supported hR (scaleOf s) φ hφ) (fineBelow_ae_eq S s φ)
    exact h2.mono (Sys.noise_mono (box_mono (by linarith [hR.1]) (by exact_mod_cast hs))) le_rfl
  cases θ with
  | true => exact h1 j le_rfl
  | false =>
    have e : (fun ω => (bas S false t ω - ofCont (S.sharp j ω)) φ) = fun ω => fineBelow (S.Hfine ω) (S.sharp j ω) φ - fineBelow (S.Hfine ω) (S.sharp t ω) φ := funext fun ω => by
      change ofCont (S.sharp t ω) φ - ofCont (S.sharp j ω) φ = (S.Hfine ω φ - ofCont (S.sharp j ω) φ) - (S.Hfine ω φ - ofCont (S.sharp t ω) φ)
      ring
    rw [e]
    exact @Measurable.sub _ _ _ _ _ (_) _ _ (h1 j le_rfl) (h1 t hjt)

theorem bas_low {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} (S : Setup K P) (θ : Bool) (t : ℝ≥0) : Measurable[noiseBlockSigma P S.W (lowS d)] (bas S θ t) := by
  cases θ with
  | true => exact Sys14.measurable_Hfine_low S
  | false => exact HigherDimLQGMetric.measurable_ofCont.comp (measurable_sharp_low S t)

end AlmostSureLFPP.Rws
