import AlmostSureLFPP.RwsMol
import AlmostSureLFPP.RwsDef

/-!
# C7: one cutoff field

`mo o t f`: the convolution of `f` which belongs to the cutoff `o` at the depth `t` (nothing for `o = none`). For one cutoff `o` with radius `ρ` at one depth `t`:
* `fin_shift`, `fin_sim`, `fin_low`: the shift adds `mo o t (Tv)`; the scaled noise gives `(φ_t - mo o t H_j)(z + 2^{-j}·)`;
* `fin_local`: `(φ_t - mo o t H_j)(x)` is a function of the noise near `U` if the ball of radius `ρ 2^{-t}` about `x` lies in `U`;
* `mo_tendsto`: `mo (o n) (t n) f → f` if `ρ_n 2^{-t_n} → 0`.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology TopologicalSpace
open PositiveQMetric NonposCharge NonposCharge.Proofs AlmostSureLFPP.Skel
open HigherDimLQGMetric (addFun ofCont affineComp affinePt)
open NonposCharge.Proofs.S10Loc NonposCharge.Proofs.S10Scl NonposCharge.Proofs.S10Lcl NonposCharge.Proofs.S10Lim
open scoped NNReal ENNReal

namespace AlmostSureLFPP.Rws
variable {d : ℕ}

/-- the convolution of the cutoff -/
def mo (o : Option (Mollifier d)) (t : ℝ≥0) (f : C(Space d, ℝ)) : C(Space d, ℝ) := match o with
  | none => f
  | some κ => mollifiedField κ (dep t) (ofCont f)

/-- the radius of the cutoff is at most `ρ` -/
def Rad (o : Option (Mollifier d)) (ρ : ℝ) : Prop := ∀ κ, o = some κ → tsupport κ.1 ⊆ Metric.closedBall 0 ρ

theorem measurable_mo (o : Option (Mollifier d)) (t : ℝ≥0) : Measurable (mo o t) := by
  cases o with
  | none => exact measurable_id
  | some κ => exact (measurable_mollifiedField κ _).comp HigherDimLQGMetric.measurable_ofCont

theorem abs_mo_sub_le {o : Option (Mollifier d)} {ρ : ℝ} (ho : Rad o ρ) (t : ℝ≥0) (f : C(Space d, ℝ)) (x : Space d) {η : ℝ} (hη : 0 ≤ η)
    (h : ∀ y, dist y x ≤ (2 : ℝ) ^ (-(t : ℝ)) * ρ → |f y - f x| ≤ η) : |mo o t f x - f x| ≤ η := by
  cases o with
  | none => change |f x - f x| ≤ η; rwa [sub_self, abs_zero]
  | some κ =>
    refine Dir.abs_mollify_sub_le' κ (dep t) f x fun w hw => h _ ?_
    have h1 : ‖w‖ ≤ ρ := by simpa using ho κ rfl hw
    have h0 : 0 ≤ (dep (t : ℝ)).1 := (dep (t : ℝ)).2.le
    rw [dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_smul, Real.norm_of_nonneg h0]
    exact mul_le_mul_of_nonneg_left h1 h0

theorem mo_tendsto {o : ℕ → Option (Mollifier d)} {ρ : ℕ → ℝ} {t : ℕ → ℝ≥0} (ho : ∀ n, Rad (o n) (ρ n)) (h : Tendsto (fun n => (2 : ℝ) ^ (-(t n : ℝ)) * ρ n) atTop (𝓝 0)) (f : C(Space d, ℝ)) :
    Tendsto (fun n => mo (o n) (t n) f) atTop (𝓝 f) := by
  refine ContinuousMap.tendsto_iff_forall_isCompact_tendstoUniformlyOn.2 fun A hA => Metric.tendstoUniformlyOn_iff.2 fun ε hε => ?_
  have h1 : UniformContinuousOn f (Metric.cthickening 1 A) := hA.cthickening.uniformContinuousOn_of_continuous f.continuous.continuousOn
  obtain ⟨δ, hδ, h2⟩ := Metric.uniformContinuousOn_iff.1 h1 (ε / 2) (half_pos hε)
  filter_upwards [h.eventually (gt_mem_nhds (lt_min hδ one_pos))] with n hn x hx
  rw [dist_comm, Real.dist_eq]
  refine (abs_mo_sub_le (ho n) (t n) f x (half_pos hε).le fun y hy => ?_).trans_lt (half_lt_self hε)
  have h3 : y ∈ Metric.cthickening 1 A := Metric.mem_cthickening_of_dist_le y x 1 A hx (hy.trans (hn.le.trans (min_le_right _ _)))
  exact (h2 y h3 x (Metric.self_subset_cthickening A hx) (hy.trans_lt (hn.trans_le (min_le_left _ _)))).le

variable [NeZero d] {K : NoiseKernel d}

theorem finF_some {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} (S : Setup K P) (θ : Bool) (κ : Mollifier d) (t : ℝ≥0) (ω : Ω) : finF S θ (some κ) t ω = mollifiedField κ (dep t) (bas S θ t ω) := by
  cases θ <;> rfl

theorem finF_none {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} (S : Setup K P) (θ : Bool) (t : ℝ≥0) (ω : Ω) : finF S θ none t ω = S.sharp t ω := by
  cases θ <;> rfl

theorem fin_low {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} (S : Setup K P) (θ : Bool) (o : Option (Mollifier d)) (t : ℝ≥0) : Measurable[noiseBlockSigma P S.W (lowS d)] (finF S θ o t) := by
  cases o with
  | none => rw [show finF S θ none t = S.sharp t from funext (finF_none S θ t)]; exact measurable_sharp_low S t
  | some κ => rw [show finF S θ (some κ) t = fun ω => mollifiedField κ (dep t) (bas S θ t ω) from funext (finF_some S θ κ t)]; exact (measurable_mollifiedField κ _).comp (bas_low S θ t)

section Noise
variable {γ : Measure (Noise d)} {S₀ : Setup K γ}

theorem fin_shift (hW : S₀.W = fun v w => w v) (θ : Bool) (o : Option (Mollifier d)) (v : TestNoise d) {t : ℝ≥0} (ht : ∀ p : ℝ × Space d, p.1 ≤ (2 : ℝ) ^ (-(t : ℝ)) → v.toFun p = 0) :
    ∀ᵐ w ∂γ, finF S₀ θ o t (shiftNoise v.toL2 w) = finF S₀ θ o t w + mo o t (TC v K) := by
  cases o with
  | none => simp only [finF_none]; exact sharp_shift hW v ht
  | some κ =>
    filter_upwards [bas_shift hW θ v ht] with w h
    rw [finF_some, finF_some, h]
    exact ContinuousMap.ext fun x => rfl

theorem fin_sim (hd : 3 ≤ d) (hW : S₀.W = fun v w => w v) (θ : Bool) (o : Option (Mollifier d)) (z : Space d) (j : ℕ) {t : ℝ≥0} (hjt : (j : ℝ≥0) ≤ t) :
    ∀ᵐ w ∂γ, finF S₀ θ o (t - j) (noiseR (simN z j) w) = (finF S₀ θ o t w - mo o t (S₀.sharp j w)).comp (af z j) := by
  cases o with
  | none => simp only [finF_none]; exact sharp_sim hd hW z j hjt
  | some κ =>
    have hsub : ((t - j : ℝ≥0) : ℝ) = t - j := by rw [NNReal.coe_sub hjt, NNReal.coe_natCast]
    filter_upwards [bas_sim hd hW θ z j hjt] with w h
    rw [finF_some, finF_some, h]
    refine ContinuousMap.ext fun x => ?_
    change mollify κ (dep ((t - j : ℝ≥0) : ℝ)) (affineComp ((2 : ℝ) ^ (-(j : ℝ))) z _) x = mollify κ (dep t) (bas S₀ θ t w) (z + (2 : ℝ) ^ (-(j : ℝ)) • x) - mollify κ (dep t) (ofCont (S₀.sharp j w)) (z + (2 : ℝ) ^ (-(j : ℝ)) • x)
    have e : S11.divScale (dep t) (dep j) = dep ((t - j : ℝ≥0) : ℝ) := Subtype.ext <| by
      change (2 : ℝ) ^ (-(t : ℝ)) / (2 : ℝ) ^ (-(j : ℝ)) = (2 : ℝ) ^ (-((t - j : ℝ≥0) : ℝ))
      rw [← Real.rpow_sub two_pos, hsub]; congr 1; ring
    have h1 := S11.mollify_affine κ (dep t) (dep j) (bas S₀ θ t w - ofCont (S₀.sharp j w)) z x
    rw [e] at h1
    rw [add_comm z]
    exact h1.symm.trans rfl

end Noise

theorem fin_local {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} (hd : 3 ≤ d) (S : Setup K P) (θ : Bool) {o : Option (Mollifier d)} {ρ : ℝ} (ho : Rad o ρ) {R : ℝ} (hR : IsKernelRadius K R) {U : Set (Space d)} (j : ℕ) {t : ℝ≥0} (hjt : (j : ℝ≥0) ≤ t) (x : Space d) (hxU : x ∈ U)
    (hx : ∀ y, dist y x ≤ (2 : ℝ) ^ (-(t : ℝ)) * ρ → y ∈ U) :
    Measurable[noiseBlockSigma P S.W (noiseBox U (R * (2 : ℝ) ^ (-(j : ℝ))) 0 ((2 : ℝ) ^ (-(j : ℝ))))] fun ω => (finF S θ o t ω - mo o t (S.sharp j ω)) x := by
  have hjt' : (j : ℝ) ≤ t := by exact_mod_cast hjt
  cases o with
  | none =>
    simp only [finF_none]
    have hsub : noiseBox U (R * (2 : ℝ) ^ (-(j : ℝ))) ((2 : ℝ) ^ (-(t : ℝ))) ((2 : ℝ) ^ (-(j : ℝ))) ⊆ noiseBox U (R * (2 : ℝ) ^ (-(j : ℝ))) 0 ((2 : ℝ) ^ (-(j : ℝ))) :=
      Set.prod_mono (Ioc_subset_Ioc_left (Real.rpow_pos_of_pos two_pos _).le) Subset.rfl
    have h2 := (measurable_noiseBlockSigma (S.measurable_H hjt' x) (bandKer_supported hR hxU j t) ((S.band_le hjt').ae_eq x)).mono (Sys.noise_mono hsub) le_rfl
    refine measurable_block_of_ae ?_ h2 ?_
    · exact ((ContinuousMap.measurable_iff_eval.1 (S.measurable_sharp t)) x).sub ((ContinuousMap.measurable_iff_eval.1 (S.measurable_sharp j)) x)
    · filter_upwards [ae_band_split hd S t] with ω h
      change S.H 0 t x ω - S.H 0 ((j : ℝ≥0) : ℝ) x ω = _
      rw [h j hjt]; simp
  | some κ =>
    simp only [finF_some]
    refine bas_local S θ hR j hjt (mollifierTest κ (dep t) x) fun y hy => ?_
    rw [mollifierTest_apply]
    have h1 : (dep (t : ℝ)).1⁻¹ • (x - y) ∉ tsupport κ.1 := fun h => hy <| hx y <| by
      have h2 : ‖(dep (t : ℝ)).1⁻¹ • (x - y)‖ ≤ ρ := by simpa using ho κ rfl h
      have h0 : 0 < (dep (t : ℝ)).1 := (dep (t : ℝ)).2
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 h0.le), inv_mul_le_iff₀ h0] at h2
      rwa [dist_comm, dist_eq_norm]
    rw [image_eq_zero_of_notMem_tsupport h1, mul_zero]

end AlmostSureLFPP.Rws
