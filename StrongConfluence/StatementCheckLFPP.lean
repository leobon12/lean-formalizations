import StrongConfluence.StatementLFPP
import StrongConfluence.StatementCheckCanonical
import PositiveQMetric.Field.ExponentBounds
import PositiveQMetric.S11.LFPPScaling
import PositiveQMetric.S12.PrelimitWeyl

/-!
# Tests of `StatementLFPP.lean`

* `tendsto_iff`: convergence of a sequence in the epigraph topology is the usual pair of conditions (lower bound and recovery sequence).
* `isNormalizer_iff`: `a_ε = ε^{1-ξq+o(1)}`, written out.
* `isRegularization_convolution`: `h ↦ h * φ_ε` with a smooth compactly supported radial density `φ` is a regularization in the sense of `IsRegularization`, in every dimension.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory TopologicalSpace Set Filter Topology
open PositiveQMetric AllChargeCovariance
open HigherDimLQGMetric (affineComp ofCont)
open scoped Distributions ENNReal

namespace StrongConfluence.LFPP

variable {d : ℕ}

theorem tendsto_iff (F : ℕ → Appendix.EpigraphFun (Space d × Space d)) (D : LSCMetric (Space d)) :
    Tendsto F atTop (𝓝 D.toEpigraph) ↔
      (∀ (p : ℕ → Space d × Space d) (q : Space d × Space d), Tendsto p atTop (𝓝 q) → D q ≤ liminf (fun n => F n (p n)) atTop) ∧
      ∀ q : Space d × Space d, ∃ p : ℕ → Space d × Space d, Tendsto p atTop (𝓝 q) ∧ Tendsto (fun n => F n (p n)) atTop (𝓝 (D q)) :=
  (Appendix.epigraph_topology (Space d × Space d)).2.2.2 F D.toEpigraph

/-- `a_ε = ε^{1-ξq+o(1)}`. -/
theorem isNormalizer_iff {ξ q : ℝ} {a : ℝ → ℝ} (ha : ∀ ε, 0 < ε → 0 < a ε) :
    IsNormalizer ξ q a ↔ ∃ o : ℝ → ℝ, Tendsto o (𝓝[>] 0) (𝓝 0) ∧ ∀ ε ∈ Ioo (0 : ℝ) 1, a ε = ε ^ (1 - ξ * q + o ε) := by
  constructor
  · intro h
    refine ⟨fun ε => Real.log (a ε) / Real.log ε - (1 - ξ * q), by simpa using h.exponent.sub_const (1 - ξ * q), fun ε hε => ?_⟩
    have hl := (Real.log_neg hε.1 hε.2).ne
    rw [Real.rpow_def_of_pos hε.1, add_sub_cancel, mul_div_cancel₀ _ hl, Real.exp_log (ha ε hε.1)]
  · rintro ⟨o, ho, h⟩
    refine ⟨ha, ?_⟩
    have h1 : Tendsto (fun ε => 1 - ξ * q + o ε) (𝓝[>] 0) (𝓝 (1 - ξ * q)) := by simpa using ho.const_add (1 - ξ * q)
    refine h1.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with ε hε
    rw [h ε hε, Real.log_rpow hε.1, mul_div_cancel_right₀ _ (Real.log_neg hε.1 hε.2).ne]

/-- `h ↦ h * φ_ε`. (For `ε ≤ 0`, never used, the value is `0`.) -/
def conv (φ : Mollifier d) (ε : ℝ) (h : Dist (Space d)) : C(Space d, ℝ) := if hε : 0 < ε then ⟨mollify φ ⟨ε, hε⟩ h, continuous_mollify φ _ h⟩ else 0

theorem conv_apply (φ : Mollifier d) {ε : ℝ} (hε : 0 < ε) (h : Dist (Space d)) (x : Space d) : conv φ ε h x = h (mollifierTest φ ⟨ε, hε⟩ x) := by
  simp only [conv, hε, dite_true]; rfl

theorem tendstoUniformly_conv (φ : Mollifier d) (f : C(Space d, ℝ)) (hf : UniformContinuous f) : TendstoUniformly (fun ε x => conv φ ε (ofCont f) x) f (𝓝[>] 0) := by
  obtain ⟨M, hM, hb⟩ := φ.1.hasCompactSupport.isCompact.isBounded.exists_pos_norm_le
  have hS : ∀ z, M + 1 ≤ ‖z‖ → φ.1 z = 0 := fun z hz => by
    by_contra hne
    have := hb z (subset_tsupport _ hne)
    linarith
  rw [Metric.tendstoUniformly_iff]
  intro η hη
  obtain ⟨δ, hδ, hδf⟩ := Metric.uniformContinuous_iff.1 hf (η / 2) (half_pos hη)
  have h1 : Tendsto (fun ε : ℝ => (M + 1) * ε) (𝓝[>] 0) (𝓝 0) := by
    have := ((continuous_const_mul (M + 1)).tendsto (0 : ℝ)).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
    simpa using this
  filter_upwards [h1.eventually (gt_mem_nhds hδ), self_mem_nhdsWithin] with ε h2 (hε : 0 < ε) x
  have h3 : |mollify φ ⟨ε, hε⟩ (ofCont f) x - f x| ≤ η / 2 := by
    refine S07.mollified_ofCont_deviation_le φ ⟨ε, hε⟩ f x fun y hy => ?_
    have h4 := S07.norm_sub_lt_of_mollifierTest_ne_zero φ ⟨ε, hε⟩ hS hy
    have h5 := hδf (a := y) (b := x) (by rw [dist_comm, dist_eq_norm]; exact h4.trans h2)
    rw [Real.dist_eq] at h5; exact h5.le
  rw [dist_comm, Real.dist_eq, conv_apply φ hε]
  exact h3.trans_lt (half_lt_self hη)

/-- **Convolution is a regularization**, for every `d ≥ 1` and every smooth compactly supported radial probability density. All identities hold for every distribution, not only almost surely. -/
theorem isRegularization_convolution (hd : 0 < d) (φ : Mollifier d) : IsRegularization (conv φ) where
  measurable ε hε Ω _ P _ g hg := by
    refine Measurable.aemeasurable (ContinuousMap.measurable_iff_eval.2 fun x => ?_)
    simp only [conv_apply φ hε]
    exact (HigherDimLQGMetric.measurable_distOn_apply _).comp ((ST.isWholeSpaceField_iff_LGF _ _).1 hg).measurable
  add_const ε hε Ω _ P _ g _ c _ := Eventually.of_forall fun ω x => by
    rw [conv_apply φ hε, conv_apply φ hε]; exact mollify_addConst φ ⟨ε, hε⟩ (g ω) (c ω) x
  similar ε hε Ω _ P _ g _ z r hr := Eventually.of_forall fun ω u => by
    have h := S11.mollify_affine φ ⟨r * ε, mul_pos hr hε⟩ ⟨r, hr⟩ (g ω) z u
    have e : S11.divScale ⟨r * ε, mul_pos hr hε⟩ ⟨r, hr⟩ = ⟨ε, hε⟩ := Subtype.ext (mul_div_cancel_left₀ ε hr.ne')
    rw [e] at h
    rw [conv_apply φ hε, conv_apply φ (mul_pos hr hε), Can.similar_eq hd hr, add_comm z]
    exact h.symm
  add_smooth f := by
    let F : C(Space d, ℝ) := ⟨f, f.contDiff.continuous⟩
    refine ⟨fun ε => conv φ ε (ofCont F), tendstoUniformly_conv φ F (f.hasCompactSupport.uniformContinuous_of_continuous f.contDiff.continuous), fun ε hε Ω _ P _ g _ => Eventually.of_forall fun ω x => ?_⟩
    rw [conv_apply φ hε, conv_apply φ hε, conv_apply φ hε]; rfl

end StrongConfluence.LFPP
