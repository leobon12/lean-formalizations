import NonposCharge.Defs.S04
import PositiveQMetric.Appendix.A56
import PositiveQMetric.S14.BridgedReplica
import Mathlib.Probability.Independence.InfinitePi

/-!
# Checks of the definitions for Section 4

* `MeshPoints.exists_extension`: mesh points exist after an extension of the probability space by uniform variables, for every white noise; so
  the statements about all `X : MeshPoints S ξ` are not empty.
* `Setup.hasLawGivenNoise_const`, `Setup.HasLawGivenNoise.map_eq`: the notion of a conditional law given the noise is satisfied by constants with Dirac measures, and
  it determines the law.
* `MeshPoints.hasLawGivenNoise_pair`: two different mesh points are independent given the noise and have the laws of Definition 4.3, in the sense of
  `HasLawGivenNoise`. So the hypothesis of Lemma 4.5 (`two_point_tilting`) is the one which is needed for the edges.
Nothing here is a result of the text.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology Set Function
open PositiveQMetric HigherDimLQGMetric
open HigherDimLFPP.Perc (Zd)
open scoped NNReal ENNReal unitInterval

namespace NonposCharge

variable {d : ℕ}

/-! ### A sampler for the mesh points -/

/-- The radial retraction of `ℝ^d` to the closed ball with center `c` and radius `r > 0`. -/
def ballRetract (c : Space d) (r : ℝ) (x : Space d) : Space d := c + (r / max r ‖x - c‖) • (x - c)

theorem continuous_ballRetract (c : Space d) {r : ℝ} (hr : 0 < r) : Continuous (ballRetract c r) := by
  have h : ∀ x : Space d, max r ‖x - c‖ ≠ 0 := fun x => (hr.trans_le (le_max_left _ _)).ne'
  unfold ballRetract
  exact continuous_const.add ((continuous_const.div (by fun_prop) h).smul (by fun_prop))

theorem ballRetract_mem (c : Space d) {r : ℝ} (hr : 0 < r) (x : Space d) : ballRetract c r x ∈ Metric.closedBall c r := by
  have hm : 0 < max r ‖x - c‖ := hr.trans_le (le_max_left _ _)
  rw [mem_closedBall_iff_norm, ballRetract, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos hr hm),
    div_mul_eq_mul_div, div_le_iff₀ hm]
  exact mul_le_mul_of_nonneg_left (le_max_right _ _) hr.le

theorem ballRetract_of_mem {c : Space d} {r : ℝ} (hr : 0 < r) {x : Space d} (hx : x ∈ Metric.closedBall c r) :
    ballRetract c r x = x := by
  rw [mem_closedBall_iff_norm] at hx
  rw [ballRetract, max_eq_left hx, div_self hr.ne', one_smul, add_sub_cancel]

/-- For every `b` and every ball there is a measurable function `Φ(f,u)` with values in the ball, which depends only on the values of `f` in the ball, such that for uniform `u` the law of
`Φ(f,u)` is the normalized restriction of `e^{bf} dx` to the ball. -/
theorem exists_sampler [NeZero d] (b : ℝ) (c : Space d) {r : ℝ} (hr : 0 < r) :
    ∃ Φ : C(Space d, ℝ) → I → Space d, Measurable (uncurry Φ) ∧ (∀ f u, Φ f u ∈ Metric.closedBall c r) ∧
      (∀ f g : C(Space d, ℝ), EqOn f g (Metric.closedBall c r) → Φ f = Φ g) ∧
      ∀ f : C(Space d, ℝ), (volume : Measure I).map (Φ f) =
        ProbabilityTheory.cond (volume.withDensity fun x => ENNReal.ofReal (Real.exp (b * f x))) (Metric.closedBall c r) := by
  set B : Set (Space d) := Metric.closedBall c r with hB
  have hBm : MeasurableSet B := measurableSet_closedBall
  have hBc : IsCompact B := isCompact_closedBall c r
  set ν : C(Space d, ℝ) → Measure (Space d) := fun f =>
    volume.withDensity fun x => ENNReal.ofReal (Real.exp (b * f x)) with hν
  have hdens : ∀ f : C(Space d, ℝ), Measurable fun x => ENNReal.ofReal (Real.exp (b * f x)) := fun f =>
    (Real.continuous_exp.comp (continuous_const.mul f.continuous)).measurable.ennreal_ofReal
  have hjoint : Measurable fun p : C(Space d, ℝ) × Space d => ENNReal.ofReal (Real.exp (b * p.1 p.2)) := by
    have h : Measurable fun p : C(Space d, ℝ) × Space d => p.1 p.2 := by
      have h1 := measurable_uncurry_of_continuous_of_measurable (u := fun (x : Space d) (f : C(Space d, ℝ)) => f x)
        (fun f => f.continuous) (fun x => ContinuousMap.measurable_eval x)
      exact h1.comp measurable_swap
    exact (Real.measurable_exp.comp (h.const_mul b)).ennreal_ofReal
  have hνA : ∀ A : Set (Space d), MeasurableSet A → Measurable fun f => ν f A := fun A hA => by
    have : (fun f => ν f A) = fun f : C(Space d, ℝ) => ∫⁻ x in A, ENNReal.ofReal (Real.exp (b * f x)) :=
      funext fun f => withDensity_apply _ hA
    rw [this]; exact hjoint.lintegral_prod_right'
  have hpos : ∀ f, ν f B ≠ 0 := fun f h => by
    rw [hν, withDensity_apply _ hBm, lintegral_eq_zero_iff (hdens f)] at h
    have h0 : (volume.restrict B) ≠ 0 := by
      rw [Ne, Measure.restrict_eq_zero]
      exact (Metric.measure_closedBall_pos volume c hr).ne'
    have : (ae (volume.restrict B)).NeBot := ae_neBot.2 h0
    obtain ⟨x, hx⟩ := h.exists
    exact (ENNReal.ofReal_pos.2 (Real.exp_pos _)).ne' hx
  have hfin : ∀ f, ν f B ≠ ∞ := fun f => by
    rw [hν, withDensity_apply _ hBm]
    obtain ⟨M, hM⟩ := hBc.bddAbove_image
      (Real.continuous_exp.comp (continuous_const.mul f.continuous) : Continuous fun x => Real.exp (b * f x)).continuousOn
    refine ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hBc.measure_lt_top.ne)
      ((setLIntegral_mono measurable_const fun x hx => ENNReal.ofReal_le_ofReal (hM (mem_image_of_mem _ hx))).trans
        (setLIntegral_const B _).le)
  -- the kernel, for the function which is retracted to the ball
  set ret : C(Space d, ℝ) → C(Space d, ℝ) := fun f => f.comp ⟨ballRetract c r, continuous_ballRetract c hr⟩ with hret
  have hretm : Measurable ret := ContinuousMap.measurable_iff_eval.2 fun x => ContinuousMap.measurable_eval _
  let κ : Kernel C(Space d, ℝ) (Space d) :=
    { toFun := fun f => ProbabilityTheory.cond (ν (ret f)) B
      measurable' := by
        refine Measure.measurable_of_measurable_coe _ fun A hA => ?_
        simp only [ProbabilityTheory.cond_apply hBm]
        exact ((hνA B hBm).inv.mul (hνA _ (hBm.inter hA))).comp hretm }
  have hκ : ∀ f, κ f = ProbabilityTheory.cond (ν (ret f)) B := fun f => rfl
  have : IsMarkovKernel κ := ⟨fun f => by rw [hκ]; exact cond_isProbabilityMeasure_of_finite (hpos _) (hfin _)⟩
  obtain ⟨Φ, hΦm, hΦ⟩ := PositiveQMetric.Appendix.lemmaA5_sampleKernel κ
  have hκB : ∀ f, κ f Bᶜ = 0 := fun f => by
    rw [hκ, ProbabilityTheory.cond_apply hBm, inter_compl_self, measure_empty, mul_zero]
  have hκret : ∀ f, κ (ret f) = κ f := fun f => by
    rw [hκ, hκ]
    congr 2
    ext x
    exact congrArg f (ballRetract_of_mem hr (ballRetract_mem c hr x))
  refine ⟨fun f u => ballRetract c r (Φ (ret f) u), ?_, fun f u => ballRetract_mem c hr _, fun f g hfg => ?_, fun f => ?_⟩
  · exact (continuous_ballRetract c hr).measurable.comp (hΦm.comp (hretm.prodMap measurable_id))
  · have : ret f = ret g := by
      ext x; exact hfg (ballRetract_mem c hr x)
    simp only [this]
  · have hae : (fun u => ballRetract c r (Φ (ret f) u)) =ᵐ[volume] Φ (ret f) := by
      have h1 : ∀ᵐ x ∂((volume : Measure I).map (Φ (ret f))), x ∈ B := by
        rw [hΦ]; exact hκB _
      filter_upwards [ae_of_ae_map hΦm.of_uncurry_left.aemeasurable h1] with u hu
      exact ballRetract_of_mem hr hu
    rw [Measure.map_congr hae, hΦ, hκret, hκ]
    have hrB : ∀ A, MeasurableSet A → ν (ret f) (B ∩ A) = ν f (B ∩ A) := fun A hA => by
      rw [hν, withDensity_apply _ (hBm.inter hA), withDensity_apply _ (hBm.inter hA)]
      refine setLIntegral_congr_fun (hBm.inter hA) fun x hx => ?_
      change ENNReal.ofReal (Real.exp (b * f (ballRetract c r x))) = _
      rw [ballRetract_of_mem hr hx.1]
    ext A hA
    rw [ProbabilityTheory.cond_apply hBm, ProbabilityTheory.cond_apply hBm, hrB A hA]
    have := hrB univ MeasurableSet.univ
    rw [inter_univ] at this
    rw [this]

/-- Mesh points exist after an extension of the probability space by independent uniform variables. -/
theorem MeshPoints.exists_extension [NeZero d] (K : NoiseKernel d) (ξ : ℝ) {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {W : WhiteNoiseIndex d → Ω → ℝ} (hW : IsWhiteNoise P W) :
    ∃ S : Setup K (P.prod (Measure.infinitePi fun _ : ℕ × Zd d => (volume : Measure I))),
      (∀ v ω, S.W v ω = W v ω.1) ∧ Nonempty (MeshPoints S ξ) := by
  have := hW.isProbabilityMeasure
  set Q : Measure (ℕ × Zd d → I) := Measure.infinitePi fun _ => volume with hQ
  have hfst : (P.prod Q).map Prod.fst = P := by rw [Measure.map_fst_prod, measure_univ, one_smul]
  have hsnd : (P.prod Q).map Prod.snd = Q := by rw [Measure.map_snd_prod, measure_univ, one_smul]
  obtain ⟨S, hS⟩ := Setup.exists_setup (PositiveQMetric.S14.isWhiteNoise_comp_of_map measurable_fst (hfst.symm ▸ hW)) K
  have hm : ∀ p : ℕ × Zd d, Measurable fun ω : Ω × (ℕ × Zd d → I) => ω.2 p := fun p =>
    (measurable_pi_apply p).comp measurable_snd
  have hunif : ∀ p : ℕ × Zd d, (P.prod Q).map (fun ω : Ω × (ℕ × Zd d → I) => ω.2 p) = volume := fun p => by
    rw [show (fun ω : Ω × (ℕ × Zd d → I) => ω.2 p) = (fun u : ℕ × Zd d → I => u p) ∘ Prod.snd from rfl,
      ← Measure.map_map (measurable_pi_apply _) measurable_snd, hsnd]
    exact Measure.infinitePi_map_eval _ _
  have hr : ∀ k : ℕ, 0 < rhoZero * (2 : ℝ) ^ (-(k : ℝ)) := fun k => by unfold rhoZero; positivity
  choose Φ h1 h2 h3 h4 using fun (k : ℕ) (n : Zd d) => exists_sampler (d := d) (-betaPar d ξ) (vtx k n) (hr k)
  refine ⟨S, fun v ω => by rw [hS], ⟨{
    unif := fun k n ω => ω.2 (k, n)
    sampler := Φ
    measurable_unif := fun k n => hm (k, n)
    map_unif := fun k n => ?_
    iIndepFun_unif := ?_
    indepFun_noise := ?_
    measurable_sampler := h1
    sampler_mem := h2
    sampler_congr := h3
    map_sampler_eq := h4 }⟩⟩
  · exact hunif (k, n)
  · refine (iIndepFun_iff_map_fun_eq_infinitePi_map (X := fun (p : ℕ × Zd d) (ω : Ω × (ℕ × Zd d → I)) => ω.2 p) hm).2 ?_
    rw [show (fun (ω : Ω × (ℕ × Zd d → I)) (p : ℕ × Zd d) => ω.2 p) = Prod.snd from rfl, hsnd, hQ]
    exact congrArg _ (funext fun p => (hunif p).symm)
  · have h : IndepFun (Prod.snd : Ω × (ℕ × Zd d → I) → _) (Prod.fst : Ω × (ℕ × Zd d → I) → Ω) (P.prod Q) :=
      (indepFun_prod measurable_id measurable_id).symm
    have h' := h.comp measurable_id (Measurable.of_eval (f := fun (ω : Ω) (v : WhiteNoiseIndex d) => W v ω) fun v => hW.measurable v)
    refine h'.congr (Eventually.of_forall fun ω => rfl) (Eventually.of_forall fun ω => ?_)
    funext v
    rw [hS]; rfl

/-! ### Positions of the mesh -/

theorem ellZero_pos (hd : 0 < d) : 0 < ellZero d := by unfold ellZero; positivity

theorem meshL_pos (hd : 0 < d) : 0 < meshL d := by unfold meshL ellZero; positivity

/-- The numbers of Definitions 4.1, 4.3 for `d = 3`. -/
theorem mesh_constants_three : ellZero 3 = 24 ∧ rZero 3 = 4608 ∧ meshL 3 = 96 := by
  unfold meshL ellZero rZero; norm_num

/-- Different vertices of one level have different positions. -/
theorem vtx_injective (hd : 0 < d) (k : ℕ) : Injective (vtx (d := d) k) := fun n n' h => by
  funext i
  have h1 := congrArg (fun x : Space d => x i) h
  simp only [vtx, HigherDimLFPP.DGZ.latPt_apply] at h1
  have h2 : meshL d * (2 : ℝ) ^ (-(k : ℝ)) ≠ 0 := (mul_pos (meshL_pos hd) (by positivity)).ne'
  exact_mod_cast mul_left_cancel₀ h2 h1

namespace Setup

variable [NeZero d] {K : NoiseKernel d} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- `μ_t^{(k)}` gives positive mass to every ball. -/
theorem mu_closedBall_pos (S : Setup K P) (ξ : ℝ) {k : ℕ} {t : ℝ≥0} (hkt : (k : ℝ≥0) ≤ t) (ω : Ω) (c : Space d) {r : ℝ}
    (hr : 0 < r) : 0 < S.mu ξ k t ω (Metric.closedBall c r) := by
  have hkt' : (k : ℝ) ≤ t := by exact_mod_cast hkt
  have hm : Measurable fun x => ENNReal.ofReal
      (Real.exp (-betaPar d ξ * S.H k t x ω - 1 / 2 * betaPar d ξ ^ 2 * (t - k) * Real.log 2)) :=
    (Real.continuous_exp.comp ((continuous_const.mul (S.continuous_H hkt' ω)).sub continuous_const)).measurable.ennreal_ofReal
  refine pos_iff_ne_zero.2 fun h => ?_
  rw [mu, withDensity_apply _ measurableSet_closedBall, lintegral_eq_zero_iff hm] at h
  have : (ae (volume.restrict (Metric.closedBall c r))).NeBot := ae_neBot.2 <| by
    rw [Ne, Measure.restrict_eq_zero]; exact (Metric.measure_closedBall_pos volume c hr).ne'
  obtain ⟨x, hx⟩ := h.exists
  exact (ENNReal.ofReal_pos.2 (Real.exp_pos _)).ne' hx

/-- A constant has the Dirac measure as its law given the noise. -/
theorem hasLawGivenNoise_const (S : Setup K P) {E : Type*} [MeasurableSpace E] [MeasurableSingletonClass E] (e : E) :
    S.HasLawGivenNoise (fun _ => e) (fun _ => Measure.dirac e) := fun G _ => by simp only [lintegral_dirac]

/-- A conditional law given the noise which is not random is the law. In particular `HasLawGivenNoise` is not always true. -/
theorem HasLawGivenNoise.map_eq (S : Setup K P) {E : Type*} [MeasurableSpace E] {Z : Ω → E} (hZ : Measurable Z)
    {ν : Measure E} (h : S.HasLawGivenNoise Z fun _ => ν) : P.map Z = ν := by
  have := S.isProbabilityMeasure
  ext A hA
  have hG : Measurable[(noiseBlockSigma P S.W univ).prod inferInstance]
      (fun p : Ω × E => A.indicator (1 : E → ℝ≥0∞) p.2) :=
    (measurable_one.indicator hA).comp (@measurable_snd Ω E (noiseBlockSigma P S.W univ) _)
  have h1 := h _ hG
  simp only [lintegral_indicator_one hA, lintegral_const, measure_univ, mul_one] at h1
  rw [← h1, Measure.map_apply hZ hA, ← lintegral_indicator_one (hZ hA)]
  rfl

end Setup

/-! ### Pairs of mesh points have the conditional law of Lemma 4.5 -/

/-- If `U` is a pair of independent uniform variables which is independent of `j`, then given `j` the points `a(j,U₁)`, `b(j,U₂)` are independent with the laws of `a(j,·)` and `b(j,·)`. -/
theorem lintegral_sample_pair {Ω α E : Type*} [MeasurableSpace Ω] [MeasurableSpace α] [MeasurableSpace E] {P : Measure Ω}
    [IsProbabilityMeasure P] {j : Ω → α} (hj : Measurable j) {U : Ω → I × I} (hU : Measurable U)
    (hlaw : P.map U = (volume : Measure I).prod volume) (h : IndepFun j U P) {a b : α → I → E}
    (ha : Measurable (uncurry a)) (hb : Measurable (uncurry b)) {G : α × (E × E) → ℝ≥0∞} (hG : Measurable G) :
    ∫⁻ ω, G (j ω, (a (j ω) (U ω).1, b (j ω) (U ω).2)) ∂P =
      ∫⁻ ω, ∫⁻ z, G (j ω, z) ∂(((volume : Measure I).map (a (j ω))).prod ((volume : Measure I).map (b (j ω)))) ∂P := by
  have : IsProbabilityMeasure (P.map j) := (Measure.isProbabilityMeasure_map_iff hj.aemeasurable).2 inferInstance
  have hF : Measurable fun p : α × (I × I) => G (p.1, (a p.1 p.2.1, b p.1 p.2.2)) :=
    hG.comp (measurable_fst.prodMk ((ha.comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd))).prodMk
      (hb.comp (measurable_fst.prodMk (measurable_snd.comp measurable_snd)))))
  have h1 : ∀ x : α, ∫⁻ z, G (x, z) ∂(((volume : Measure I).map (a x)).prod ((volume : Measure I).map (b x))) =
      ∫⁻ u : I × I, G (x, (a x u.1, b x u.2)) ∂((volume : Measure I).prod volume) := fun x => by
    have hax : Measurable (a x) := ha.of_uncurry_left
    have hbx : Measurable (b x) := hb.of_uncurry_left
    rw [Measure.map_prod_map _ _ hax hbx, lintegral_map (f := fun z => G (x, z)) (hG.comp measurable_prodMk_left)
      (hax.prodMap hbx)]
    rfl
  simp only [h1]
  rw [← lintegral_map (f := fun p : α × (I × I) => G (p.1, (a p.1 p.2.1, b p.1 p.2.2))) hF (hj.prodMk hU),
    (indepFun_iff_map_prod_eq_prod_map_map hj.aemeasurable hU.aemeasurable).1 h, hlaw,
    lintegral_prod _ hF.aemeasurable, lintegral_map hF.lintegral_prod_right' hj]

/-- `H_{k,t}` is measurable with respect to the completed `σ`-algebra of the whole noise. -/
theorem Setup.measurable_bandC_noise [NeZero d] {K : NoiseKernel d} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (S : Setup K P) {s t : ℝ} (hst : s ≤ t) : Measurable[noiseBlockSigma P S.W univ] (S.bandC s t) := by
  refine (@ContinuousMap.measurable_iff_eval _ _ _ _ _ _ _ _ _ _ _ (noiseBlockSigma P S.W univ) _).2 fun x => ?_
  have he : (fun ω => S.bandC s t ω x) = S.H s t x := funext fun ω => S.bandC_apply hst ω x
  rw [he]
  have h := S.band_le hst
  refine measurable_wnsComplete_of_ae_eq (h.measurable x) ?_ (h.ae_eq x)
  have hv : HigherDimLFPP.bandVec K.1 ((2 : ℝ) ^ (-t)) ((2 : ℝ) ^ (-s)) x ∈ supportedNoiseVectors (univ : Set (ℝ × Space d)) :=
    (Eventually.of_forall fun p hp => (hp (mem_univ p)).elim :
      ∀ᵐ p ∂(volume : Measure (ℝ × Space d)), p ∉ (univ : Set (ℝ × Space d)) → _ = (0 : ℝ))
  exact (measurable_pi_apply (⟨_, hv⟩ : supportedNoiseVectors (univ : Set (ℝ × Space d)))).comp
    (comap_measurable (fullNoiseRestriction S.W univ))

namespace MeshPoints

variable [NeZero d] {K : NoiseKernel d} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {S : Setup K P} {ξ : ℝ}

/-- Given the noise, two different mesh points are independent, with the laws of Definition 4.3. So Lemma 4.5 (`two_point_tilting`) applies to them. -/
theorem hasLawGivenNoise_pair (X : MeshPoints S ξ) (t : ℝ≥0) {k k' : ℕ} (hk : (k : ℝ≥0) ≤ t) (hk' : (k' : ℝ≥0) ≤ t)
    (n n' : Zd d) (hne : (k, n) ≠ (k', n')) :
    S.HasLawGivenNoise (fun ω => (X.pt t k n ω, X.pt t k' n' ω)) (fun ω =>
      (ProbabilityTheory.cond (S.mu ξ k t ω) (meshBall k n)).prod
        (ProbabilityTheory.cond (S.mu ξ k' t ω) (meshBall k' n'))) := by
  intro G hG
  have hP := S.isProbabilityMeasure
  have hU : Measurable fun ω => (X.unif k n ω, X.unif k' n' ω) := (X.measurable_unif k n).prodMk (X.measurable_unif k' n')
  have hUlaw : P.map (fun ω => (X.unif k n ω, X.unif k' n' ω)) = (volume : Measure I).prod volume := by
    rw [(indepFun_iff_map_prod_eq_prod_map_map (X.measurable_unif k n).aemeasurable
      (X.measurable_unif k' n').aemeasurable).1 (X.iIndepFun_unif.indepFun hne), X.map_unif, X.map_unif]
  have hWm : Measurable fun ω v => S.W v ω := Measurable.of_eval fun v => S.whiteNoise.measurable v
  have hind : @IndepFun Ω Ω (I × I) _ (noiseBlockSigma P S.W univ) _ id
      (fun ω => (X.unif k n ω, X.unif k' n' ω)) P := by
    refine (@IndepFun_iff Ω _ Ω (I × I) (noiseBlockSigma P S.W univ) _ _ _ P).2 ?_
    rintro A B ⟨A', hA', rfl⟩ hB
    obtain ⟨hA1, A'', hA2, hAA⟩ := hA'
    have hB' : MeasurableSet[MeasurableSpace.comap (fun ω (p : ℕ × Zd d) => X.unif p.1 p.2 ω) inferInstance] B := by
      obtain ⟨B', hB1, rfl⟩ := hB
      exact ⟨(fun u : ℕ × Zd d → I => (u (k, n), u (k', n'))) ⁻¹' B',
        ((measurable_pi_apply _).prodMk (measurable_pi_apply _)) hB1, rfl⟩
    have hA3 : MeasurableSet[MeasurableSpace.comap (fun ω v => S.W v ω) inferInstance] A'' := by
      obtain ⟨C, hC, rfl⟩ := hA2
      exact ⟨(fun (w : WhiteNoiseIndex d → ℝ) (f : supportedNoiseVectors (univ : Set (ℝ × Space d))) => w f) ⁻¹' C,
        (Measurable.of_eval fun f => measurable_pi_apply _) hC, rfl⟩
    have h1 := (IndepFun_iff _ _ P).1 X.indepFun_noise B A'' hB' hA3
    have e1 : (id ⁻¹' A' ∩ B : Set Ω) =ᵐ[P] (A'' ∩ B : Set Ω) := hAA.inter (EventuallyEqSet.refl _ _)
    rw [measure_congr e1, inter_comm, h1, preimage_id, measure_congr hAA, mul_comm]
  have hk1 : (k : ℝ) ≤ t := by exact_mod_cast hk
  have hk1' : (k' : ℝ) ≤ t := by exact_mod_cast hk'
  have hΦ : ∀ {j : ℕ} (m : Zd d), (j : ℝ) ≤ t → @Measurable (Ω × I) (Space d) ((noiseBlockSigma P S.W univ).prod _) _
      (uncurry fun ω => X.sampler j m (S.bandC j t ω)) := fun {j} m hj =>
    (X.measurable_sampler j m).comp (@Measurable.prodMk _ ((noiseBlockSigma P S.W univ).prod _) _ _ _ _ _ _
      ((S.measurable_bandC_noise hj).comp (@measurable_fst Ω I (noiseBlockSigma P S.W univ) _))
      (@measurable_snd Ω I (noiseBlockSigma P S.W univ) _))
  have h := @lintegral_sample_pair Ω Ω (Space d) _ (noiseBlockSigma P S.W univ) _ P hP id
    (measurable_id'' (wnsComplete_le _ P)) _ hU hUlaw hind _ _ (hΦ n hk1) (hΦ n' hk1') G hG
  simp only [id_eq, X.map_sampler hk, X.map_sampler hk'] at h
  exact h

end MeshPoints
end NonposCharge
