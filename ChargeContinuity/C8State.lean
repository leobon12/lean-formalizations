import ChargeContinuity.C8Basis
import ChargeContinuity.A2Field
import ChargeContinuity.SkelC
import StrongConfluence.NrmTransfer
import NonposCharge.Proofs.S08MeanAsm

/-!
# `StC8`, part 4: shifts and translations of the state

`shSt_addSt`: a translation turns the shift by `w` into the shift by the translated `w`. `exists_shift`: the translated state is the state of another noise on the same space. `measurable_shSt`: the translations act measurably in both variables.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology Set TopologicalSpace
open PositiveQMetric StrongConfluence
open HigherDimLQGMetric (affineComp ofCont testAffinePull)
open scoped NNReal ENNReal RealInnerProductSpace

namespace ChargeContinuity.C8
open Skel Skel.Sec3 NonposCharge NonposCharge.Proofs NonposCharge.Proofs.Mean

variable {d : ℕ}

/-- `v ↦ (g(· + v), φ)` is continuous -/
theorem continuous_pull (φ : Test d) (g : Distribution d) : Continuous fun v : Space d => g (testAffinePull 1 v φ) := by
  refine continuous_iff_continuousAt.2 fun y₀ => ?_
  let φ₀ : Test d := testAffinePull 1 y₀ φ
  obtain ⟨R, -, hR⟩ := StrongConfluence.Gbd.exists_supp φ₀
  have h1 : Continuous fun y : Space d => g (testAffinePull 1 (HigherDimLQGMetric.l2b_unitProj (y - y₀)) φ₀) :=
    g.continuous.comp ((HigherDimLQGMetric.l2b_continuous_projected_translate φ₀ R hR).comp (continuous_id.sub continuous_const))
  refine h1.continuousAt.congr ?_
  filter_upwards [Metric.closedBall_mem_nhds y₀ one_pos] with y hy
  have h2 : ‖y - y₀‖ ≤ 1 := by rwa [Metric.mem_closedBall, dist_eq_norm] at hy
  rw [HigherDimLQGMetric.l2b_unitProj_eq_self h2]
  congr 1
  ext x
  rw [HigherDimLQGMetric.testAffinePull_one_apply, HigherDimLQGMetric.testAffinePull_one_apply, HigherDimLQGMetric.testAffinePull_one_apply]
  congr 1; abel

theorem measurable_shSt : Measurable fun p : Space d × St d => shSt p.1 p.2 := by
  refine Measurable.prodMk ?_ (measurable_shp.comp (measurable_fst.prodMk measurable_snd.snd))
  refine HigherDimLQGMetric.measurable_distOn_iff.2 fun φ => ?_
  have h1 : Measurable (Function.uncurry fun (v : Space d) (g : Distr d) => g (testAffinePull 1 v φ)) :=
    measurable_uncurry_of_continuous_of_measurable (fun g => continuous_pull φ g) fun v => HigherDimLQGMetric.measurable_distOn_apply _
  have h2 : (fun p : Space d × St d => affineComp 1 p.1 p.2.1 φ) = fun p => ((1 : ℝ) ^ d)⁻¹ * (Function.uncurry fun (v : Space d) (g : Distr d) => g (testAffinePull 1 v φ)) (p.1, p.2.1) := by
    funext p; rw [HigherDimLQGMetric.affineComp_apply]; rfl
  change Measurable fun p : Space d × St d => affineComp 1 p.1 p.2.1 φ
  rw [h2]
  exact (h1.comp (measurable_fst.prodMk measurable_snd.fst)).const_mul _

theorem addSt_addSt (K : NoiseKernel d) (v w : WhiteNoiseIndex d) (L : ℕ) (x : St d) : addSt K w L (addSt K v L x) = addSt K (v + w) L x := by
  refine Prod.ext ?_ ?_
  · change x.1 + ofCont (kf K v L) + ofCont (kf K w L) = x.1 + ofCont (kf K (v + w) L)
    rw [kf_add, Pi.add_apply, HigherDimLQGMetric.ofCont_add, add_assoc]
  · change x.2 + kf K v + kf K w = x.2 + kf K (v + w)
    rw [kf_add, add_assoc]

theorem kf_tr (K : NoiseKernel d) (v : Space d) (w : WhiteNoiseIndex d) (L : ℕ) (z : Space d) : kf K (tr v w) L z = kf K w L (z + v) := by
  rw [kf_apply, kf_apply, inner_tr]

theorem shSt_addSt (K : NoiseKernel d) (v : Space d) (w : WhiteNoiseIndex d) (L : ℕ) (x : St d) : shSt v (addSt K w L x) = addSt K (tr v w) L (shSt v x) := by
  refine Prod.ext ?_ (sh_add_kf K v x.2 w)
  change affineComp 1 v (addF x.1 (kf K w L)) = addF (affineComp 1 v x.1) (kf K (tr v w) L)
  rw [Nrm.affineComp_addF one_pos]
  congr 1
  funext z
  rw [kf_tr, one_smul, add_comm]

theorem bandL_symm_tr {L : ℕ} (v : Space d) {w : WhiteNoiseIndex d} (h : BandL L w) : BandL L (tr v w) := by
  have h0 : tr v w = HigherDimLFPP.simL2 (LinearIsometryEquiv.refl ℝ (Space d)) (-v) one_pos w := by
    refine (LinearIsometryEquiv.symm_apply_eq _).2 ?_
    apply Lp.ext
    have q1 := HigherDimLFPP.qmp_simST (LinearIsometryEquiv.refl ℝ (Space d)) v one_pos
    filter_upwards [HigherDimLFPP.coeFn_simL2 (LinearIsometryEquiv.refl ℝ (Space d)) v one_pos (HigherDimLFPP.simL2 (LinearIsometryEquiv.refl ℝ (Space d)) (-v) one_pos w),
      q1.ae (HigherDimLFPP.coeFn_simL2 (LinearIsometryEquiv.refl ℝ (Space d)) (-v) one_pos w)] with p h1 h2
    rw [h1, HigherDimLFPP.simFun, h2, HigherDimLFPP.simFun]
    simp only [HigherDimLFPP.simST, inv_one, one_mul, one_smul, Real.one_rpow]
    congr 1
    refine Prod.ext rfl ?_
    change p.2 = p.2 - v - -v
    abel
  rw [h0]
  filter_upwards [HigherDimLFPP.coeFn_simL2 (LinearIsometryEquiv.refl ℝ (Space d)) (-v) one_pos w, (HigherDimLFPP.qmp_simST (LinearIsometryEquiv.refl ℝ (Space d)) (-v) one_pos).ae h] with p h1 h2 h3 h4
  rw [h1, HigherDimLFPP.simFun, h2, mul_zero]
  · simpa [HigherDimLFPP.simST] using h3
  · simpa [HigherDimLFPP.simST] using h4

variable [NeZero d] {K : NoiseKernel d} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- the translated state is the state of another noise on the same space -/
theorem exists_shift (S : Setup K P) (v : Space d) : ∃ S' : Setup K P, ∀ ω, stX S' ω = shSt v (stX S ω) := by
  obtain ⟨S', h1, h2, -, -⟩ := A2.exists_zoom S 0 v
  refine ⟨S', fun ω => Prod.ext ?_ ?_⟩
  · change S'.Hfine ω = affineComp 1 v (S.Hfine ω)
    rw [h1, Can.similar_eq (NeZero.pos d), A2.Xk_zero, pow_zero]
  · funext j; ext x
    change S'.bandC 0 j ω x = S.bandC 0 j ω (x + v)
    rw [S'.bandC_apply (Nat.cast_nonneg j), S.bandC_apply (Nat.cast_nonneg j), h2]
    simp [add_comm]

/-- the state with the coordinates `x` instead of `ξ` -/
theorem addSt_perpSt (S : Setup K P) {N : ℕ} (e : Fin N → WhiteNoiseIndex d) (L : ℕ) (x : GSpace N) (ω : Ω) :
    addSt K (Vb e x) L (perpSt S e L ω) = addSt K (Vb e x - Vb e (xi S.W e ω)) L (stX S ω) := by
  rw [perpSt, addSt_addSt, neg_add_eq_sub]

end ChargeContinuity.C8
