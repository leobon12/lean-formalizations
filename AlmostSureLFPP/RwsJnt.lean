import AlmostSureLFPP.RwsDet
import NonposCharge.Proofs.S10Lcl

/-!
# C7: the weight rule under a joint limit law

`ae_weyl`: `f_n` are random points of a space `X` with coordinates `c`, `a`, `b`, which carry the code of a weight `h_n`, the metric `E_n` and the metric `e^{h_n}·E_n`. If the laws of `(W, f_n)` converge to `ν`, then `ν`-almost surely
`famMet b = e^{h₀}·famMet a`, as soon as `a`, `b` have the properties of C6 and `c` is the code of `h₀(W)`. `ae_code`: the last condition holds if `h_n → h₀(W)` almost surely.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology TopologicalSpace
open PositiveQMetric HigherDimLQGMetric NonposCharge NonposCharge.Proofs
open NonposCharge.Proofs.S10Loc NonposCharge.Proofs.S10Scl NonposCharge.Proofs.S10Lcl NonposCharge.Proofs.S10Lim
open scoped NNReal ENNReal unitInterval BoundedContinuousFunction

namespace AlmostSureLFPP.Rws
variable {d : ℕ}

/-! ### Multiples -/

theorem liminf_const_mul_ge {c : ℝ≥0∞} (hc : c ≠ ∞) (u : ℕ → ℝ≥0∞) : c * liminf u atTop ≤ liminf (fun n => c * u n) atTop := by
  have hm : Monotone fun x : ℝ≥0∞ => c * x := fun _ _ h => mul_le_mul_right h c
  exact (hm.map_liminf_of_continuousAt (F := atTop) u (ENNReal.continuous_const_mul hc).continuousAt).le

/-- `c·M` in `LSC(F)` -/
def smulF (c : PosReal) (F : Polycube d) (M : LSCOn F.1) : LSCOn F.1 :=
  ⟨fun p => ENNReal.ofReal c * M p, (ENNReal.continuous_const_mul ENNReal.ofReal_ne_top).comp_lowerSemicontinuous M.2 fun _ _ h => mul_le_mul_right h _⟩

theorem continuous_smulF (c : PosReal) (F : Polycube d) : Continuous (smulF c F) := by
  have := (lscOn_compact_metrizable F.1).2
  refine continuous_iff_seqContinuous.2 fun M M₀ hM => ?_
  obtain ⟨h1, h2⟩ := (lscOn_tendsto_iff _ _ _).1 hM
  refine (lscOn_tendsto_iff F.1 _ _).2 ⟨fun p q hp => ?_, fun q => ?_⟩
  · exact (mul_le_mul_right (h1 p q hp) _).trans (liminf_const_mul_ge ENNReal.ofReal_ne_top _)
  · obtain ⟨p, hp, hlim⟩ := h2 q
    exact ⟨p, hp, ENNReal.Tendsto.const_mul hlim (Or.inr ENNReal.ofReal_ne_top)⟩

theorem smulMet_fam {D : ExtMetric (Space d)} (hD : IsLocallyRegular D) (c : PosReal) (F : Polycube d) : (smulMet c D).fam F = smulF c F (D.fam F) := by
  refine Appendix.EpigraphFun.ext fun p => ?_
  rw [(Nor.isLocallyRegular_smulMet hD c).fam_apply]
  change _ = ENNReal.ofReal c * D.fam F p
  rw [hD.fam_apply, smulMet, affMet_intDist]
  congr 1
  have h : ∀ x : Space d, affE 1 0 x = x := fun x => by rw [affE_apply, Positive.val_one, one_smul, zero_add]
  have h' : (affE 1 (0 : Space d) '' (F : Set (Space d))) = F := by simp only [h, image_id']
  rw [h, h, h']

/-- an additive constant in the weight is a factor -/
theorem weyl_ew_add {D : ExtMetric (Space d)} (hD : IsLocallyRegular D) (g : C(Space d, ℝ)) (k : ℝ) : weylMet D (ew (g + ContinuousMap.const _ k)) = smulMet (expPos k) (weylMet D (ew g)) := by
  have h := Sys.weyl_add_const hD 1 k g.continuous
  simp only [one_mul] at h
  exact h

/-! ### Joint limits -/

variable [NeZero d] {K : NoiseKernel d} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

theorem ae_weyl (S : Setup K P) {X : Type*} [TopologicalSpace X] [MeasurableSpace X] {f : ℕ → Ω → X} (hf : ∀ n, Measurable (f n)) {ν : NoiseLaw d X}
    (hlim : Tendsto (fun n => S.lawWith (f n)) atTop (𝓝 ν)) {c : X → ℕ → I} {a b : X → FamLSC d} (hc : Continuous c) (hcm : Measurable c)
    (ha : Continuous a) (ham : Measurable a) (hb : Continuous b) (hbm : Measurable b) {E : ℕ → Ω → ExtMetric (Space d)} (hE : ∀ n ω, IsLocallyRegular (E n ω))
    {h : ℕ → Ω → C(Space d, ℝ)} {h₀ : Noise d → C(Space d, ℝ)} (hcf : ∀ n ω, c (f n ω) = eH d (h n ω)) (haf : ∀ n ω, a (f n ω) = (E n ω).fam)
    (hbf : ∀ n ω, b (f n ω) = (weylMet (E n ω) (ew (h n ω))).fam) (hν : ∀ᵐ p ∂ν.toMeasure, c p.2 = eH d (h₀ p.1))
    (hLa : ∀ᵐ p ∂ν.toMeasure, LimO (a p.2)) (hLb : ∀ᵐ p ∂ν.toMeasure, LimO (b p.2)) :
    ∀ᵐ p ∂ν.toMeasure, famMet (b p.2) = weylMet (famMet (a p.2)) (ew (h₀ p.1)) ∧
      ∀ (U : Set (Space d)) (F : Polycube d), IsOpen U → (F : Set (Space d)) ⊆ U → (famMet (b p.2)).fam F = resPsi U F fun G => b p.2 G.1 := by
  have := S10Lim.compactSpace_famLSC (d := d)
  have := S10Lim.metrizableSpace_famLSC (d := d)
  have := S10Lim.borelSpace_famLSC (d := d)
  have := S10Lim.secondCountable_of_compact (FamLSC d)
  filter_upwards [ae_limit S hf hlim (g := fun x => (c x, a x, b x)) (hc.prodMk (ha.prodMk hb)) (hcm.prodMk (ham.prodMk hbm)) (𝒢 := {fun _ => univ})
    (fun ε _ => ⟨_, rfl, fun n => by rw [compl_univ, measure_empty]; exact zero_le⟩), hν, hLa, hLb] with p hp hp' ha' hb'
  obtain ⟨_, -, n, ω, hn, -, H⟩ := hp
  have h1 : Tendsto (fun k => c (f (n k) (ω k))) atTop (𝓝 (c p.2)) := (continuous_fst.tendsto _).comp H
  have h2 : Tendsto (fun k => a (f (n k) (ω k))) atTop (𝓝 (a p.2)) := ((continuous_fst.comp continuous_snd).tendsto _).comp H
  have h3 : Tendsto (fun k => b (f (n k) (ω k))) atTop (𝓝 (b p.2)) := ((continuous_snd.comp continuous_snd).tendsto _).comp H
  simp only [hcf, haf, hbf] at h1 h2 h3
  rw [hp'] at h1
  have hg : Tendsto (fun k => h (n k) (ω k)) atTop (𝓝 (h₀ p.1)) := isEmbedding_eH.tendsto_nhds_iff.2 h1
  have hM := tendsto_pi_nhds.1 h2
  have hM' := tendsto_pi_nhds.1 h3
  exact ⟨famMet_weyl (fun k => hE (n k) (ω k)) hM ha' hg hM' hb',
    fun U F hU hF => resPsi_eq (fun k => weylMet_isLocallyRegular (hE (n k) (ω k)) (ew_cont _) (ew_pos _)) hM' hb' hU hF⟩

/-- almost sure convergence gives convergence of the joint laws with the noise -/
theorem tendsto_lawWith (S : Setup K P) {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [OpensMeasurableSpace X] {f : ℕ → Ω → X} {f₀ : Ω → X} (hf : ∀ n, Measurable (f n)) (hf₀ : Measurable f₀)
    (h : ∀ᵐ ω ∂P, Tendsto (fun n => f n ω) atTop (𝓝 (f₀ ω))) : Tendsto (fun n => S.lawWith (f n)) atTop (𝓝 (S.lawWith f₀)) := by
  have := S.isProbabilityMeasure
  refine noiseLaw_tendsto_iff.2 fun m v Φ => ?_
  have hW := measurable_noise S
  have hΦ : Measurable fun p : Noise d × X => Φ (fun i => p.1 (v i), p.2) := Φ.continuous.measurable.comp (measurable_co v)
  have e : ∀ g : Ω → X, Measurable g → ∫ p, Φ (fun i => p.1 (v i), p.2) ∂(S.lawWith g).toMeasure = ∫ ω, Φ (fun i => S.W (v i) ω, g ω) ∂P := fun g hg =>
    integral_map (hW.prodMk hg).aemeasurable hΦ.aestronglyMeasurable
  rw [e _ hf₀]
  simp only [fun n => e _ (hf n)]
  refine tendsto_integral_of_dominated_convergence (fun _ => ‖Φ‖) (fun n => (hΦ.comp (hW.prodMk (hf n))).aestronglyMeasurable) (integrable_const _)
    (fun n => Eventually.of_forall fun ω => Φ.norm_coe_le_norm _) ?_
  filter_upwards [h] with ω hω
  exact (Φ.continuous.tendsto _).comp (tendsto_const_nhds.prodMk_nhds hω)

/-- the marginal of a joint limit law -/
theorem marg_eq (S : Setup K P) {X E : Type*} [TopologicalSpace X] [MeasurableSpace X] [TopologicalSpace E] [MeasurableSpace E] [CompactSpace E] [MetrizableSpace E] [BorelSpace E]
    {f : ℕ → Ω → X} (hf : ∀ n, Measurable (f n)) {ν : NoiseLaw d X} (hlim : Tendsto (fun n => S.lawWith (f n)) atTop (𝓝 ν)) {g : X → E} (hg : Continuous g) (hgm : Measurable g)
    {ρ : NoiseLaw d E} (h : Tendsto (fun n => S.lawWith fun ω => g (f n ω)) atTop (𝓝 ρ)) : ν.toMeasure.map (Prod.map id g) = ρ.toMeasure :=
  map_unique S hf hlim hg hgm h

theorem ae_code (S : Setup K P) {X : Type*} [TopologicalSpace X] [MeasurableSpace X] {f : ℕ → Ω → X} (hf : ∀ n, Measurable (f n)) {ν : NoiseLaw d X}
    (hlim : Tendsto (fun n => S.lawWith (f n)) atTop (𝓝 ν)) {c : X → ℕ → I} (hc : Continuous c) (hcm : Measurable c) {h : ℕ → Ω → C(Space d, ℝ)} {h₀ : Noise d → C(Space d, ℝ)}
    (hcf : ∀ n ω, c (f n ω) = eH d (h n ω)) (hm : ∀ n, Measurable (h n)) (hm₀ : Measurable h₀) (hh : ∀ᵐ ω ∂P, Tendsto (fun n => h n ω) atTop (𝓝 (h₀ fun v => S.W v ω))) :
    ∀ᵐ p ∂ν.toMeasure, c p.2 = eH d (h₀ p.1) := by
  have hW := measurable_noise S
  have he : Measurable (eH d) := isEmbedding_eH.continuous.measurable
  have h1 : Tendsto (fun n => S.lawWith fun ω => c (f n ω)) atTop (𝓝 (S.lawWith fun ω => eH d (h₀ fun v => S.W v ω))) := by
    simp only [hcf]
    exact tendsto_lawWith S (fun n => he.comp (hm n)) (he.comp (hm₀.comp hW)) (hh.mono fun ω hω => (isEmbedding_eH.continuous.tendsto _).comp hω)
  have h2 := marg_eq S hf hlim hc hcm h1
  have hms : MeasurableSet {p : Noise d × (ℕ → I) | p.2 = eH d (h₀ p.1)} := measurableSet_eq_fun measurable_snd (he.comp (hm₀.comp measurable_fst))
  have h3 : ∀ᵐ p ∂(S.lawWith fun ω => eH d (h₀ fun v => S.W v ω)).toMeasure, p.2 = eH d (h₀ p.1) :=
    (ae_map_iff (hW.prodMk (he.comp (hm₀.comp hW))).aemeasurable hms).2 (Eventually.of_forall fun _ => rfl)
  rw [← h2] at h3
  exact ae_of_ae_map (measurable_id.prodMap hcm).aemeasurable h3

end AlmostSureLFPP.Rws
