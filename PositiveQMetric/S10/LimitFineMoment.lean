import PositiveQMetric.S10.LimitUpper
import PositiveQMetric.S10.LimitPairG
import PositiveQMetric.S10.LimitShellMoment
import PositiveQMetric.Bridges.F0.S14
import PositiveQMetric.S14.MeshAssemblyBase

/-!
# PR-SV-10 round 4 (ruling Q28): the fine-edge moments `hmomY` of `PairSrcInputsG`

For a canonical rule `E` with its tight profile `c = s10lRuleProfile p E`, the guarded fine-edge
labels of the pin-free metric have a bounded moment of order `pm = q/4 > 0`, uniformly in
`z`, `r > 0`, `m`, the node `b` and the signed direction (`s10l_ruleFineMoment`):

  `∫ (e^{-ξ G}·E(b, b ± e_i; B(b, 2ρ)) / c_ρ)^{pm} dsrcP ≤ Cm`,  `ρ = r 2^{-m}`,

with `G = srcPairG p.d z r m` the coarse field above scale `ρ`. Proof (the paper's: Theorem
11.1(3) plus Gaussian control of the coarse field, as for `hmom`):

* (Theorem 11.1(3) on `srcP`, `s10l_srcUpperMoment`) the unweighted constrained distance
  `E(x₀, y₀; B(x₀, 2ρ)) / (c_ρ e^{ξ h_ρ(x₀)})` of the canonical metric of the pinned field has a
  bounded `q`-th moment: the law of `srcField` is the field law, so this is the moment of the
  coupled limit, bounded by `s10l_raw_upper_moment` with the unit geometry
  `V = B_∞(0, 3/2) ∋ 0, ±e_i` (finitely many directions);
* (weights) on the edge buffer `e^{-ξ G(x)} ≤ e^{-ξ G(x₀)} e^{ξ T}` when the oscillation of `G` on
  `B(x₀, 2√d ρ)` is at most `T`, and the pin factor and the sphere-average shift combine to
  `label ≤ e^{ξ T} · e^{ξ(H_ρ(x₀) − G(x₀))} · E(x₀,y₀)/(c_ρ e^{ξ h_ρ(x₀)})`;
* `H_ρ(x₀) − G(x₀)` is centred Gaussian with bounded variance (scale ratio `1`), so it has
  Gaussian exponential moments in this direction too (`Bridges.s10l_incr_neg`, the mirror of
  `CoarseSphereAverageIncrementInput_holds`); the oscillation has a Gaussian tail beyond
  `blockConst` (`full_coarse_above_cutoff_oscillation_tail`); layering in the oscillation level and
  Cauchy–Schwarz (`s10l_layer_bound`) conclude.

With it, `PairSrcInputsG` holds for every canonical pair in both orders and ASM-5's field 4 follows
from `XferS11Inputs p` and `UniformEstimates p` only (`s10l_pairSrcInputsG_full`,
`s10l_asm5_pairMixedBoundG_full`).
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace PositiveQMetric.Bridges

open HigherDimLQGMetric

variable {d : ℕ} [NeZero d] {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  {W : WhiteNoiseIndex d → Ω → ℝ}

/-- **The sphere-average increment in the negative direction**: `E e^{u(H_r(z) − G(z))} ≤
e^{C u² (1 + log(r/s))}` for `u > 0`, `s ≤ r` (the mirror of
`CoarseSphereAverageIncrementInput_holds`: `G(z) − H_r(z)` is centred Gaussian). -/
theorem s10l_incr_neg (hd : 2 ≤ d) (hW : IsWhiteNoise P W)
    (K : NoiseKernel d) {H : Ω → Distribution d} (hHm : Measurable H)
    (hp : ∀ φ : Test d, (fun ω => H ω φ) =ᵐ[P] W (testNoiseVector K (smoothPinnedTest φ))) :
    ∃ C : ℝ, 0 < C ∧ ∀ (s r : Scale), s.1 ≤ r.1 → ∀ (z : Space d) (G : Space d → Ω → ℝ),
      (∀ ω, Continuous fun x => G x ω) → (∀ x, Measurable (G x)) →
      (∀ x, G x =ᵐ[P] W (KernelBand.wnsPt K s.1 x)) → ∀ u : ℝ, 0 < u →
      Integrable (fun ω => Real.exp (u * (sphereAvg (H ω) r.1 z - G z ω))) P ∧
        ∫ ω, Real.exp (u * (sphereAvg (H ω) r.1 z - G z ω)) ∂P ≤
          Real.exp (C * u ^ 2 * (1 + Real.log (r.1 / s.1))) := by
  have := hW.isProbabilityMeasure
  obtain ⟨A, hA, hbound⟩ := exists_integral_sq_coarse_sub_sphereAvg_le hd hW K hHm hp
  refine ⟨2 * max A 1, by positivity, fun s r hsr z G hGc hGm hGW u hu => ?_⟩
  obtain ⟨hXG, hX0⟩ := gaussian_coarse_sub_sphereAvg hd hW K hHm hp s r z hGm hGW
  set X : Ω → ℝ := fun ω => G z ω - sphereAvg (H ω) r.1 z
  have e : (fun ω => Real.exp (u * (sphereAvg (H ω) r.1 z - G z ω))) =
      fun ω => Real.exp ((-u) * X ω) := by
    funext ω
    congr 1
    simp only [X]
    ring
  rw [e]
  have hX2 := hbound s r hsr z G hGc hGm hGW
  have hvar : Var[X; P] = ∫ ω, X ω ^ 2 ∂P := variance_of_integral_eq_zero hXG.aemeasurable hX0
  have hlaw : HasLaw X (gaussianReal 0 (Var[X; P]).toNNReal) P := by
    refine ⟨hXG.aemeasurable, ?_⟩
    rw [hXG.map_eq_gaussianReal]
    congr 1
  have hint : Integrable (fun ω => Real.exp ((-u) * X ω)) P := by
    have hg : Integrable (fun x : ℝ => Real.exp ((-u) * x)) (P.map X) := by
      rw [hlaw.map_eq]; exact integrable_exp_mul_gaussianReal (-u)
    exact hg.comp_aemeasurable hXG.aemeasurable
  refine ⟨hint, ?_⟩
  have hmgf := mgf_gaussianReal hlaw (-u)
  rw [mgf] at hmgf
  rw [hmgf]
  apply Real.exp_le_exp.mpr
  have hv0 : 0 ≤ Var[X; P] := variance_nonneg X P
  have hlog : 0 ≤ Real.log (r.1 / s.1) :=
    Real.log_nonneg ((one_le_div s.2).mpr hsr)
  rw [Real.coe_toNNReal _ hv0, hvar, zero_mul, zero_add, neg_sq]
  have hA1 : A ≤ max A 1 := le_max_left _ _
  have h1 : (1 : ℝ) ≤ max A 1 := le_max_right _ _
  have hu2 : 0 ≤ u ^ 2 := sq_nonneg u
  nlinarith [mul_le_mul_of_nonneg_right hX2 hu2, mul_nonneg hlog (sub_nonneg.mpr h1),
    mul_nonneg hu2 (mul_nonneg hlog (sub_nonneg.mpr h1)),
    mul_nonneg hu2 (sub_nonneg.mpr hA1)]

end PositiveQMetric.Bridges

namespace PositiveQMetric.S14

open S11 Bridges Interfaces Assembly
open HigherDimLFPP HigherDimLFPP.Perc

attribute [local instance] epigraphBorel

variable {p : Parameters}

/-- The signed unit vector `±e_i` of a fine edge. -/
def s10lEdgeVec {d : ℕ} (i : Fin d) (neg : Bool) : Fin d → ℝ :=
  if neg then -Pi.single i 1 else Pi.single i 1

theorem s10l_edgeVec_norm {d : ℕ} (i : Fin d) (neg : Bool) : ‖s10lEdgeVec i neg‖ ≤ 1 := by
  refine (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun j => ?_
  unfold s10lEdgeVec
  split_ifs <;> by_cases h : j = i <;> simp [h]

/-- The target node of a signed fine edge is `b ± ρ e_i`, `ρ = r 2^{-m}`. -/
theorem s10l_latNode_edge {d : ℕ} (z : Fin d → ℝ) (r : ℝ) (m : ℕ) (b : Zd d) (i : Fin d)
    (neg : Bool) :
    latNode z r m (coreEdgeTarget b i neg) =
      latNode z r m b + (r * rscale m) • s10lEdgeVec i neg := by
  funext j
  simp only [latNode, coreEdgeTarget, s10lEdgeVec, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    HigherDimLFPP.DGZ.latPt]
  by_cases h : j = i
  · subst h
    split_ifs <;> simp <;> ring
  · split_ifs <;> simp [h]

/-- An `ENNReal` rearrangement used for the pointwise domination. -/
theorem s10l_ennreal_rearr (W : ℝ≥0∞) {a b c e f g : ℝ} (ha : 0 ≤ a) (hc : 0 < c)
    (he : 0 ≤ e) (hg : 0 < g) (h : a * b / c = e * f / g) :
    ENNReal.ofReal a * (ENNReal.ofReal b * W) / ENNReal.ofReal c =
      ENNReal.ofReal e * (ENNReal.ofReal f * (W / ENNReal.ofReal g)) := by
  have l : ENNReal.ofReal a * (ENNReal.ofReal b * W) / ENNReal.ofReal c =
      ENNReal.ofReal (a * b / c) * W := by
    rw [ENNReal.ofReal_div_of_pos hc, ENNReal.ofReal_mul ha, div_eq_mul_inv, div_eq_mul_inv]
    ring
  have r : ENNReal.ofReal e * (ENNReal.ofReal f * (W / ENNReal.ofReal g)) =
      ENNReal.ofReal (e * f / g) * W := by
    rw [ENNReal.ofReal_div_of_pos hg, ENNReal.ofReal_mul he, div_eq_mul_inv, div_eq_mul_inv]
    ring
  rw [l, r, h]

/-- **Theorem 11.1(3) on the source model, for the fine edges.** For a canonical rule `E`, the
unweighted distance of `E(srcField)` between the ends of a fine edge, constrained to the edge
buffer and normalized by the tight profile and the sphere average, has a bounded `q`-th moment,
uniformly in the edge. -/
theorem s10l_srcUpperMoment [NeZero p.d] (est : UniformEstimates p) {E : Rule p}
    (hE : Canonical p E) :
    ∃ q : ℝ, 0 < q ∧ ∃ M : ℝ≥0∞, M ≠ ⊤ ∧ ∀ (z : Fin p.d → ℝ) (r : ℝ), 0 < r →
      ∀ (m : ℕ) (b : Zd p.d) (i : Fin p.d) (neg : Bool),
      ∫⁻ ω, ((E (srcField p.d ω)).toExtMetric.weightedDistOn (fun _ => 1)
          {x | ‖(coordEquiv p.d).symm x - latNode z r m b‖ < 2 * r * rscale m}
          (coordEquiv p.d (latNode z r m b),
            coordEquiv p.d (latNode z r m (coreEdgeTarget b i neg))) /
        ENNReal.ofReal (s10lRuleProfile p E (r * rscale m) * Real.exp (p.ξ.1 *
          HigherDimLQGMetric.sphereAvg (srcField p.d ω) (r * rscale m)
            (coordEquiv p.d (latNode z r m b))))) ^ q ∂srcP ≤ M := by
  obtain ⟨q, hq, hU1⟩ := s10l_raw_upper_moment est
  have hsymm : Continuous fun x : Space p.d => (coordEquiv p.d).symm x :=
    PiLp.continuous_ofLp 2 _
  set Vs : Set (Space p.d) := coordEquiv p.d '' Metric.ball (0 : Fin p.d → ℝ) (3 / 2) with hVs
  have hVo : IsOpen Vs := by
    rw [hVs, Equiv.image_eq_preimage_symm]
    exact Metric.isOpen_ball.preimage hsymm
  let V : TopologicalSpace.Opens (Space p.d) := ⟨Vs, hVo⟩
  have hVc : IsConnected (V : Set (Space p.d)) :=
    ((convex_ball (0 : Fin p.d → ℝ) (3 / 2)).isConnected
      (Metric.nonempty_ball.mpr (by norm_num))).image _ (continuous_coordEquiv p.d).continuousOn
  set Kc : Set (Space p.d) := coordEquiv p.d '' Metric.closedBall (0 : Fin p.d → ℝ) (3 / 2)
    with hKc
  have hKcc : IsCompact Kc := (isCompact_closedBall _ _).image (continuous_coordEquiv p.d)
  have hVK : (V : Set (Space p.d)) ⊆ Kc := image_mono Metric.ball_subset_closedBall
  have h0V : coordEquiv p.d 0 ∈ (V : Set (Space p.d)) :=
    ⟨0, Metric.mem_ball_self (by norm_num), rfl⟩
  have hyV : ∀ (i : Fin p.d) (neg : Bool),
      coordEquiv p.d (s10lEdgeVec i neg) ∈ (V : Set (Space p.d)) := fun i neg =>
    ⟨_, by
      rw [Metric.mem_ball, dist_zero_right]
      exact (s10l_edgeVec_norm i neg).trans_lt (by norm_num), rfl⟩
  have hex := fun (i : Fin p.d) (neg : Bool) => hU1 V hVc _ _ h0V (hyV i neg) Kc hKcc hVK
  choose Mf hMf hmom using hex
  refine ⟨q, hq, ∑ i, ∑ neg, Mf i neg,
    ENNReal.sum_ne_top.mpr fun i _ => ENNReal.sum_ne_top.mpr fun neg _ => hMf i neg,
    fun z r hr m b i neg => ?_⟩
  have hle : Mf i neg ≤ ∑ i, ∑ neg, Mf i neg :=
    (Finset.single_le_sum (f := fun neg => Mf i neg) (fun _ _ => zero_le)
      (Finset.mem_univ neg)).trans
      (Finset.single_le_sum (f := fun i => ∑ neg, Mf i neg) (fun _ _ => zero_le)
        (Finset.mem_univ i))
  refine le_trans ?_ hle
  have hρ : 0 < r * rscale m := mul_pos hr (rscale_pos m)
  set n0 := latNode z r m b with hn0
  set U' : Set (Space p.d) := {x | ‖(coordEquiv p.d).symm x - n0‖ < 2 * r * rscale m}
    with hU'def
  obtain ⟨C, hC, hDC⟩ := s10lRuleSeq_spec hE
  have hBorel : Measurable fun h => epi (E h) := hE.1
  have hU' : IsOpen U' := isOpen_lt ((hsymm.sub continuous_const).norm) continuous_const
  have hK : IsCompact (coordEquiv p.d '' Metric.closedBall n0 (2 * r * rscale m)) :=
    (isCompact_closedBall _ _).image (continuous_coordEquiv p.d)
  have hsub : U' ⊆ coordEquiv p.d '' Metric.closedBall n0 (2 * r * rscale m) := fun x hx =>
    ⟨(coordEquiv p.d).symm x, by
      rw [Metric.mem_closedBall, dist_eq_norm]; exact (show _ < _ from hx).le,
      (coordEquiv p.d).apply_symm_apply x⟩
  have hcl : IsCompact (closure U') :=
    hK.of_isClosed_subset isClosed_closure (closure_minimal hsub hK.isClosed)
  set x0 : Space p.d := coordEquiv p.d n0 with hx0
  set y0 : Space p.d := coordEquiv p.d (latNode z r m (coreEdgeTarget b i neg)) with hy0
  let F : Distribution p.d → ℝ≥0∞ := fun h =>
    (E h).toExtMetric.weightedDistOn (fun _ => 1) U' (x0, y0) /
      ENNReal.ofReal (s10lRuleProfile p E (r * rscale m) * Real.exp (p.ξ.1 *
        HigherDimLQGMetric.sphereAvg h (r * rscale m) x0))
  have hFm : Measurable F := by
    refine Measurable.div (s10l_measurable_weightedOpen hBorel continuous_const
      (fun _ => one_pos) hU' hcl x0 y0) ?_
    exact ENNReal.measurable_ofReal.comp (measurable_const.mul (Real.measurable_exp.comp
      (measurable_const.mul (HigherDimLQGMetric.measurable_sphereAvg_left _ x0))))
  change ∫⁻ ω, F (srcField p.d ω) ^ q ∂srcP ≤ _
  have hlaw1 : srcP.map (srcField p.d) = fieldLaw p := srcField_law p
  have hlaw2 : C.P.map C.field = fieldLaw p := hC.2.2.2.2.1
  have hCfm : Measurable C.field := hC.2.2.2.1
  rw [← lintegral_map (hFm.pow_const q) (srcField_measurable p.d), hlaw1, ← hlaw2,
    lintegral_map (hFm.pow_const q) hCfm]
  have hsy : ∀ u : Fin p.d → ℝ,
      (coordEquiv p.d).symm (x0 + (r * rscale m) • coordEquiv p.d u) = n0 + (r * rscale m) • u :=
    fun u => rfl
  have h0 : x0 + (r * rscale m) • coordEquiv p.d 0 = x0 := by
    apply (coordEquiv p.d).symm.injective
    rw [hsy, smul_zero, add_zero]
    rfl
  have h1 : x0 + (r * rscale m) • coordEquiv p.d (s10lEdgeVec i neg) = y0 := by
    apply (coordEquiv p.d).symm.injective
    rw [hsy, hy0, s10l_latNode_edge]
    rfl
  have himg : (fun u => x0 + (⟨r * rscale m, hρ⟩ : Scale).1 • u) '' Kc ⊆ U' := by
    rintro _ ⟨u, ⟨u', hu', rfl⟩, rfl⟩
    show ‖(coordEquiv p.d).symm (x0 + (r * rscale m) • coordEquiv p.d u') - n0‖ <
      2 * r * rscale m
    rw [hsy, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hρ.le]
    have hu : ‖u'‖ ≤ 3 / 2 := mem_closedBall_zero_iff.mp hu'
    nlinarith
  have hM := hmom i neg (s10lRuleSeq p E) C hC ⟨r * rscale m, hρ⟩ x0 U' himg
  simp only [h0, h1] at hM
  refine le_trans (le_of_eq (lintegral_congr_ae ?_)) hM
  filter_upwards [hDC] with ω hω
  simp only [F]
  rw [hω]
  rfl

/-- **The field `hmomY` of `PairSrcInputsG`** (fine-edge moments at `r > 0`) for a canonical rule
with its tight profile: `S10lRuleFineMomentInput E (s10lRuleProfile p E)`. -/
theorem s10l_ruleFineMoment [NeZero p.d] (H : XferS11Inputs p) (est : UniformEstimates p)
    {E : Rule p} (hE : Canonical p E) :
    S10lRuleFineMomentInput E (s10lRuleProfile p E) := by
  classical
  have hd : 2 ≤ p.d := s19_two_le_dim p
  set ξ := p.ξ.1 with hξdef
  have hξ : 0 < ξ := p.ξ.2
  set c := s10lRuleProfile p E with hcdef
  have hcpos := s10l_ruleProfile_pos est hE
  obtain ⟨q, hq, M, hM, hmomU⟩ := s10l_srcUpperMoment est hE
  set pm : ℝ := q / 4 with hpm
  have hpm0 : 0 < pm := by positivity
  have e4 : 4 * pm = q := by rw [hpm]; ring
  obtain ⟨Cc, hCc, hinc⟩ := Bridges.s10l_incr_neg hd (srcW_spec p.d) (srcKernel p.d)
    (S11.srcH_measurable p.d) (S11.srcH_pairing p.d)
  set M2 : ℝ≥0∞ := ENNReal.ofReal (Real.exp (Cc * (4 * pm * ξ) ^ 2 * (1 + Real.log 1)))
    with hM2
  obtain ⟨L, hL, htail⟩ := full_coarse_above_cutoff_oscillation_tail (srcW_spec p.d)
    (srcKernel p.d)
  set R : ℝ := 2 * Real.sqrt p.d with hR
  have hR0 : 0 ≤ R := by positivity
  set B : ℝ := HigherDimLFPP.Osc.blockConst p.d L R with hB
  set s2 : ℝ := 2 * (R ^ 2 * L) with hs2
  have hd0 : (0 : ℝ) < p.d := by exact_mod_cast (show 0 < p.d by omega)
  have hs2pos : 0 < s2 := by
    have : 0 < R := by positivity
    positivity
  set A' : ℝ → ℝ≥0∞ := fun t => ENNReal.ofReal (1 * Real.exp (ξ * t)) ^ pm with hA'
  set Cm : ℝ≥0∞ := (A' B + ∑' k : ℕ, A' (B + ((k : ℝ) + 1)) *
      ENNReal.ofReal (2 * Real.exp (-(k : ℝ) ^ 2 / s2)) ^ (1 / 2 : ℝ)) *
    (M2 ^ (1 / 2 : ℝ) * M ^ (1 / 2 : ℝ)) ^ (1 / 2 : ℝ) with hCm
  refine ⟨pm, hpm0, Cm, ?_, fun z r hr m b i neg => ?_⟩
  · have h1 : A' B ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg hpm0.le ENNReal.ofReal_ne_top
    have h2 := (s10l_tsum_gauss_lt_top 1 ξ pm B s2 zero_le_one hpm0 hs2pos).ne
    have h3 : M2 ^ (1 / 2 : ℝ) ≠ ⊤ :=
      ENNReal.rpow_ne_top_of_nonneg (by norm_num) ENNReal.ofReal_ne_top
    have h4 : M ^ (1 / 2 : ℝ) ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg (by norm_num) hM
    exact ENNReal.mul_ne_top (ENNReal.add_ne_top.mpr ⟨h1, h2⟩)
      (ENNReal.rpow_ne_top_of_nonneg (by norm_num) (ENNReal.mul_ne_top h3 h4))
  have hmomz := hmomU z r hr m b i neg
  set ρ : ℝ := r * rscale m with hρdef
  have hρ : 0 < ρ := mul_pos hr (rscale_pos m)
  have h2ρ : 2 * r * rscale m = 2 * ρ := by rw [hρdef]; ring
  set n0 := latNode z r m b with hn0
  set x0 : Space p.d := coordEquiv p.d n0 with hx0
  set y0 : Space p.d := coordEquiv p.d (latNode z r m (coreEdgeTarget b i neg)) with hy0
  set U' : Set (Space p.d) := {x | ‖(coordEquiv p.d).symm x - n0‖ < 2 * r * rscale m}
    with hU'def
  set G : Space p.d → SrcΩ → ℝ := srcPairG p.d z r m with hGdef
  obtain ⟨hGc, hGm, hGW⟩ := srcPairG_spec p.d z hr m
  have hsymm : Continuous fun x : Space p.d => (coordEquiv p.d).symm x :=
    PiLp.continuous_ofLp 2 _
  have hU'o : IsOpen U' := isOpen_lt ((hsymm.sub continuous_const).norm) continuous_const
  have hK : IsCompact (coordEquiv p.d '' Metric.closedBall n0 (2 * r * rscale m)) :=
    (isCompact_closedBall _ _).image (continuous_coordEquiv p.d)
  have hsub : U' ⊆ coordEquiv p.d '' Metric.closedBall n0 (2 * r * rscale m) := fun x hx =>
    ⟨(coordEquiv p.d).symm x, by
      rw [Metric.mem_closedBall, dist_eq_norm]; exact (show _ < _ from hx).le,
      (coordEquiv p.d).apply_symm_apply x⟩
  have hcl : IsCompact (closure U') :=
    hK.of_isClosed_subset isClosed_closure (closure_minimal hsub hK.isClosed)
  -- the edge buffer lies in the oscillation ball
  have hUball : ∀ x ∈ U', x ∈ Metric.closedBall x0 (R * ρ) := by
    intro x hx
    rw [Metric.mem_closedBall, dist_eq_norm]
    have e1 : x - x0 = coordEquiv p.d ((coordEquiv p.d).symm x - n0) := rfl
    rw [e1]
    refine (norm_coordEquiv_le _).trans ?_
    have h3 : ‖(coordEquiv p.d).symm x - n0‖ ≤ 2 * ρ := by
      have := (show _ < 2 * r * rscale m from hx)
      rw [h2ρ] at this
      exact this.le
    calc Real.sqrt p.d * ‖(coordEquiv p.d).symm x - n0‖ ≤ Real.sqrt p.d * (2 * ρ) :=
          mul_le_mul_of_nonneg_left h3 (Real.sqrt_nonneg _)
      _ = R * ρ := by rw [hR]; ring
  -- the random variables
  set pin : SrcΩ → ℝ := fun ω => HigherDimLQGMetric.sphereAvg (S11.srcH p.d ω) 1 0 with hpin
  set S : SrcΩ → ℝ := fun ω => HigherDimLQGMetric.sphereAvg (S11.srcH p.d ω) ρ x0 with hS
  set W1 : SrcΩ → ℝ≥0∞ := fun ω =>
    (E (srcField p.d ω)).toExtMetric.weightedDistOn (fun _ => 1) U' (x0, y0) with hW1
  set Zr : SrcΩ → ℝ≥0∞ := fun ω =>
    W1 ω / ENNReal.ofReal (c ρ * Real.exp (ξ * (S ω - pin ω))) with hZr
  set U : SrcΩ → ℝ≥0∞ := fun ω => ENNReal.ofReal (Real.exp (ξ * (S ω - G x0 ω))) with hU
  set Z := fun ω => (U ω * Zr ω) ^ pm with hZ
  set X := fun ω : SrcΩ => (ENNReal.ofReal (Real.exp (ξ * pin ω)) *
    (E (srcField p.d ω)).toExtMetric.weightedDistOn (fun x => Real.exp (-ξ * G x ω)) U'
      (x0, y0) / ENNReal.ofReal (c ρ)) ^ pm with hX
  set Bad : ℕ → Set SrcΩ := fun k =>
    {ω | ∃ x ∈ Metric.closedBall x0 (R * ρ), B + k < |G x ω - G x0 ω|} with hBad
  -- measurability
  have hpinm : Measurable pin :=
    (HigherDimLQGMetric.measurable_sphereAvg_left 1 0).comp (S11.srcH_measurable p.d)
  have hSm : Measurable S :=
    (HigherDimLQGMetric.measurable_sphereAvg_left ρ x0).comp (S11.srcH_measurable p.d)
  have hW1m : Measurable W1 :=
    s10l_measurable_weightedOpen (hE.1.comp (srcField_measurable p.d)) continuous_const
      (fun _ => one_pos) hU'o hcl x0 y0
  have hZrm : Measurable Zr :=
    hW1m.div (ENNReal.measurable_ofReal.comp (measurable_const.mul (Real.measurable_exp.comp
      (measurable_const.mul (hSm.sub hpinm)))))
  have hUm : Measurable U :=
    ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp (measurable_const.mul
      (hSm.sub (hGm x0))))
  have hZm : AEMeasurable Z srcP := (hUm.mul hZrm).aemeasurable.pow_const pm
  -- the label is `X` a.s.
  have hXeq : ∀ᵐ ω ∂srcP,
      fineEdgeNorm (ruleVerPF E) p.ξ.1 (srcPairG p.d) c z r m b i neg ω ^ pm = X ω := by
    filter_upwards [ruleVer_ae H hE] with ω hω
    simp only [hX]
    congr 1
    unfold fineEdgeNorm ruleVerPF
    rw [hω, LSCMetric.toExtMetric_scaleR, Bridges.weightedDistOn_scaleR,
      ← Bridges.weightedDistOn_toFin]
    rfl
  -- pointwise domination at oscillation level `t`
  have hbound : ∀ ω (t : ℝ), (∀ x ∈ Metric.closedBall x0 (R * ρ), |G x ω - G x0 ω| ≤ t) →
      X ω ≤ A' t * Z ω := by
    intro ω t ht
    have hw : ∀ x ∈ U', Real.exp (-ξ * G x ω) ≤ Real.exp (ξ * t - ξ * G x0 ω) * 1 := by
      intro x hx
      have h := ht x (hUball x hx)
      rw [mul_one]
      apply Real.exp_le_exp.mpr
      have h' := neg_abs_le (G x ω - G x0 ω)
      nlinarith
    have hmono := ExtMetric.weightedDistOn_mono_weight (E (srcField p.d ω)).toExtMetric U' hw
      (x0, y0)
    rw [ExtMetric.weightedDistOn_const_mul _ (fun _ => (1 : ℝ)) U' (x0, y0)
      (Real.exp_pos _)] at hmono
    have hc0 := hcpos ρ hρ
    have hrhs : A' t * Z ω = (ENNReal.ofReal (1 * Real.exp (ξ * t)) *
        (U ω * Zr ω)) ^ pm := by
      simp only [hA', hZ, ENNReal.mul_rpow_of_nonneg _ _ hpm0.le]
    rw [hrhs]
    simp only [hX]
    refine ENNReal.rpow_le_rpow ?_ hpm0.le
    refine (ENNReal.div_le_div_right (mul_le_mul' le_rfl hmono) _).trans (le_of_eq ?_)
    simp only [hU, hZr]
    refine s10l_ennreal_rearr _ (Real.exp_pos _).le hc0 (by positivity)
      (mul_pos hc0 (Real.exp_pos _)) ?_
    have hc0' : c ρ ≠ 0 := hc0.ne'
    have hE0 : Real.exp (ξ * (S ω - pin ω)) ≠ 0 := (Real.exp_pos _).ne'
    rw [div_eq_div_iff hc0' (mul_ne_zero hc0' hE0)]
    have key : Real.exp (ξ * pin ω) * Real.exp (ξ * t - ξ * G x0 ω) *
        Real.exp (ξ * (S ω - pin ω)) = Real.exp (ξ * t) * Real.exp (ξ * (S ω - G x0 ω)) := by
      rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
      congr 1
      ring
    linear_combination (c ρ) * key
  -- domination by layers
  have hdom : ∀ ω, X ω ≤ A' B * Z ω ∨
      ∃ k, ω ∈ Bad k ∧ X ω ≤ A' (B + ((k : ℝ) + 1)) * Z ω := by
    intro ω
    obtain ⟨T0, hT0⟩ := (isCompact_closedBall x0 (R * ρ)).exists_bound_of_continuousOn
      (((hGc ω).sub continuous_const).continuousOn :
        ContinuousOn (fun x => G x ω - G x0 ω) (Metric.closedBall x0 (R * ρ)))
    have hex : ∃ k : ℕ, ∀ x ∈ Metric.closedBall x0 (R * ρ), |G x ω - G x0 ω| ≤ B + k := by
      refine ⟨⌈T0 - B⌉₊, fun x hx => ?_⟩
      have h1 : |G x ω - G x0 ω| ≤ T0 := by simpa [Real.norm_eq_abs] using hT0 x hx
      have h2 := Nat.le_ceil (T0 - B)
      linarith
    by_cases h0 : ∀ x ∈ Metric.closedBall x0 (R * ρ), |G x ω - G x0 ω| ≤ B
    · exact Or.inl (hbound ω B h0)
    · right
      have hnspec := Nat.find_spec hex
      have hn0 : Nat.find hex ≠ 0 := by
        intro h
        apply h0
        intro x hx
        have := hnspec x hx
        rw [h] at this
        simpa using this
      obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hn0
      have hkmin : ¬ ∀ x ∈ Metric.closedBall x0 (R * ρ), |G x ω - G x0 ω| ≤ B + k :=
        Nat.find_min hex (by omega)
      refine ⟨k, ?_, ?_⟩
      · push Not at hkmin
        obtain ⟨x, hx, hlt⟩ := hkmin
        exact ⟨x, hx, hlt⟩
      · refine hbound ω _ fun x hx => ?_
        have := hnspec x hx
        rw [hk] at this
        push_cast at this
        linarith
  have hlayer := s10l_layer_bound srcP X Z hZm (A' B) (fun k => A' (B + ((k : ℝ) + 1))) Bad hdom
  -- the bad events
  have hbad : ∀ k : ℕ, srcP (Bad k) ≤ ENNReal.ofReal (2 * Real.exp (-(k : ℝ) ^ 2 / s2)) :=
    fun k => htail ⟨ρ, hρ⟩ G hGc hGW x0 R (k : ℝ) hR0 (Nat.cast_nonneg k)
  -- the Gaussian factor
  have hU4 : ∫⁻ ω, U ω ^ (4 * pm) ∂srcP ≤ M2 := by
    set φ : SrcΩ → ℝ := fun w => Real.exp (4 * pm * ξ *
      (HigherDimLQGMetric.sphereAvg (S11.srcH p.d w) ρ x0 - G x0 w)) with hφ
    have e : ∀ ω, U ω ^ (4 * pm) = ENNReal.ofReal (φ ω) := fun ω => by
      simp only [hU, hφ, hS]
      rw [ENNReal.ofReal_rpow_of_nonneg (Real.exp_pos _).le (by positivity), ← Real.exp_mul]
      congr 2
      ring
    simp only [e]
    obtain ⟨hint, hle⟩ := hinc ⟨ρ, hρ⟩ ⟨ρ, hρ⟩ le_rfl x0 G hGc hGm hGW (4 * pm * ξ)
      (by positivity)
    rw [← ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun _ => (Real.exp_pos _).le)]
    apply ENNReal.ofReal_le_ofReal
    have hr2 : (⟨ρ, hρ⟩ : Scale).1 / (⟨ρ, hρ⟩ : Scale).1 = 1 := div_self hρ.ne'
    rw [hr2] at hle
    exact hle
  -- the metric factor (Theorem 11.1(3) on `srcP`)
  have hZr4 : ∫⁻ ω, Zr ω ^ (4 * pm) ∂srcP ≤ M := by
    rw [e4]
    refine le_trans (le_of_eq (lintegral_congr_ae ?_)) hmomz
    have hconv := (s10l_srcH_isWholeSpaceLGF p.d).ae_exists_tendsto_sphereAvgSeq hd hρ x0
    filter_upwards [hconv] with ω hω
    obtain ⟨a, ha⟩ := hω
    have hsf : srcField p.d ω = HigherDimLQGMetric.addConst (S11.srcH p.d ω)
        (-S13.srcPin (S11.srcH p.d) ω) := rfl
    have hsa : HigherDimLQGMetric.sphereAvg (srcField p.d ω) ρ x0 = S ω - pin ω := by
      rw [hsf, HigherDimLQGMetric.sphereAvg_addConst_of_tendsto (by omega : 1 ≤ p.d) ha,
        sub_eq_add_neg]
      rfl
    simp only [hZr, hW1]
    rw [hsa]
  have hZ2 : ∫⁻ ω, Z ω ^ (2 : ℝ) ∂srcP ≤ M2 ^ (1 / 2 : ℝ) * M ^ (1 / 2 : ℝ) := by
    have e : ∀ ω, Z ω ^ (2 : ℝ) =
        (fun ω => U ω ^ (2 * pm)) ω * (fun ω => Zr ω ^ (2 * pm)) ω := by
      intro ω
      simp only [hZ]
      rw [← ENNReal.rpow_mul, ENNReal.mul_rpow_of_nonneg _ _ (by positivity), mul_comm pm 2]
    simp only [e]
    have hcs := ENNReal.lintegral_mul_le_Lp_mul_Lq srcP Real.HolderConjugate.two_two
      (hUm.aemeasurable.pow_const (2 * pm)) (hZrm.aemeasurable.pow_const (2 * pm))
    have eU : ∀ ω, (U ω ^ (2 * pm)) ^ (2 : ℝ) = U ω ^ (4 * pm) := fun ω => by
      rw [← ENNReal.rpow_mul]; ring_nf
    have eY : ∀ ω, (Zr ω ^ (2 * pm)) ^ (2 : ℝ) = Zr ω ^ (4 * pm) := fun ω => by
      rw [← ENNReal.rpow_mul]; ring_nf
    simp only [eU, eY] at hcs
    refine hcs.trans ?_
    exact mul_le_mul' (ENNReal.rpow_le_rpow hU4 (by norm_num))
      (ENNReal.rpow_le_rpow hZr4 (by norm_num))
  rw [lintegral_congr_ae hXeq]
  refine hlayer.trans ?_
  rw [hCm]
  refine mul_le_mul' (add_le_add le_rfl (ENNReal.tsum_le_tsum fun k => ?_))
    (ENNReal.rpow_le_rpow hZ2 (by norm_num))
  exact mul_le_mul' le_rfl (ENNReal.rpow_le_rpow (hbad k) (by norm_num))

/-- **`PairSrcInputsG` for a canonical pair** (`E` `PreStrong`), with the tight rule profiles,
from the transfer bundle and `UniformEstimates` only. -/
theorem s10l_pairSrcInputsG_full [NeZero p.d] (H : XferS11Inputs p) (est : UniformEstimates p)
    {D E : Rule p} (hD : Canonical p D) (hE : Canonical p E) (hEpre : PreStrong p E) :
    Nonempty (PairSrcInputsG p D E (s10lRuleProfile p D) (s10lRuleProfile p E)) :=
  s10l_pairSrcInputsG H est hD hE hEpre (s10l_ruleFineMoment H est hE)

/-- **The analytic fields of `PairSrcInputsG` for every canonical pair, both orders**, in exactly
the form `asm5_pairMixedBound_of_srcG` consumes. -/
theorem s10l_pairSrcInputsG_both [NeZero p.d] (H : XferS11Inputs p) (est : UniformEstimates p) :
    ∀ D E : Rule p, Canonical p D → PreStrong p D → Canonical p E → PreStrong p E →
      ∃ cD cE : ℝ → ℝ, (∀ r, 0 < r → 0 < cD r) ∧ (∀ r, 0 < r → 0 < cE r) ∧
        Nonempty (PairSrcInputsG p D E cD cE) ∧ Nonempty (PairSrcInputsG p E D cE cD) :=
  fun _ _ hD hDpre hE hEpre =>
    ⟨_, _, s10l_ruleProfile_pos est hD, s10l_ruleProfile_pos est hE,
      s10l_pairSrcInputsG_full H est hD hE hEpre, s10l_pairSrcInputsG_full H est hE hD hDpre⟩

/-- **ASM-5's field 4** from the transfer bundle and `UniformEstimates` only. -/
theorem s10l_asm5_pairMixedBoundG_full (p : Parameters) [NeZero p.d] (H : XferS11Inputs p)
    (est : UniformEstimates p) : S01.ASM5PairMixedBoundInput p :=
  asm5_pairMixedBound_of_srcG p H (s10l_pairSrcInputsG_both H est)

end PositiveQMetric.S14

#print axioms PositiveQMetric.Bridges.s10l_incr_neg
#print axioms PositiveQMetric.S14.s10l_srcUpperMoment
#print axioms PositiveQMetric.S14.s10l_ruleFineMoment
#print axioms PositiveQMetric.S14.s10l_pairSrcInputsG_full
#print axioms PositiveQMetric.S14.s10l_pairSrcInputsG_both
#print axioms PositiveQMetric.S14.s10l_asm5_pairMixedBoundG_full
