import CriticalCase.CD.Rooting.RootedField
import CriticalCase.CD.Main.Prop72
import CriticalCase.CD.Rooting.Localization
import CriticalCase.CD.Radial.RootCompletion
import CriticalCase.CD.Radial.EnvProper
import CriticalCase.CD.Radial.EnvField
import CriticalCase.CD.Radial.Lemma71Plug
import CriticalCase.CD.Deficit.SumPlug
import CriticalCase.Chaos.BarrierPlug
import CriticalCase.Chaos.LimitPlug
import CriticalCase.Chaos.KilledPlug
import ConformalDimension.Rooting.LocalComparisonTranslate
import HigherDimLQGMetric.Metric.WeylCompose

/-!
# RID2: the rooted local bound (PLAN-CD-ENDGAME, step RID2; P72's `hroot`)

Source: CD l. 1190–1212 (localization l. 1197–1205, clipping l. 1195, local identity l. 1208–1212). Plan:
`planning/PLAN-CD-ENDGAME.md` (ruling CR28), step RID2; normative statement: `planning/drafts/PLAN-CD-ENDGAME/Probe.lean`,
`-- STEP RID2`. Report: `planning/reports/P-CD-E-RID2.md`.

**Early start** (plan rule D-6): the predecessors FS, RLW, ID and RCB are not landed, so the headline is
`Main.rootedLocalBound_crit_of`, whose extra hypotheses are their PROBE statements verbatim (`hFS`, `hRLW`, `hID`, `hRCB`;
the definitions `rootedField`, `rootedBand` are the landed ones of `CriticalCase.CD.Rooting`). TR is not used.

* **Deterministic Weyl part** (`RID2.isLocalWeylModel_add_of_weylScale`, `RID2.ofReal_eq_weylScale_of_isLocalWeylModel`,
  `RID2.localComparison_crit`): two length metrics that are local Weyl models over the same base, with weights differing by
  a continuous `g` (the singular weight bounded below near the root), are related by the Weyl scaling `e^{ξ g}`; hence, at
  a weight difference constant on `B(0, 2ρ)`, CDL's `LocalComparison` holds.
* **A measurable inward integral of a band function** (`RID2.jF`, `RID2.measurable_jF`): `J_X(x)` evaluates the band at the
  root `x`, which is not a measurable functional of `(x, F)` for the product σ-algebra on band functions (uncountably many
  coordinates). `jF` reads `F` along finite-range approximations of `(t, x)` and agrees with `J_X(x)` whenever `F` is
  continuous at the points `(t, x)`, `t > 0` (`RID2.jF_eq_of_continuousAt`); this holds for the unrooted band (everywhere)
  and for the rooted band (`RID2.continuousAt_rootBand`), where it gives `jF ≤ T ⇒ J ≤ T` (`RID2.realJ_le_of_jF_le`).
* **A measurable kernel** (`RID2.lintegral_indicator_le_toMeasurable`): for a finite measure and an arbitrary (possibly non-measurable)
  set `Y`, `∫ 1_Y g ≤ ∫_{A} g` for the measurable `A = (toMeasurable Yᶜ)ᶜ ⊆ Y`. This is how the rooted localization is
  used without measurability of the rooted sample in `q`.
* **Headline** `Main.rootedLocalBound_crit_of`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory Filter Topology Set Metric ProbabilityTheory
open scoped ENNReal NNReal
open HigherDimLFPP (Rd WN IsWhiteNoise)

namespace CriticalCase.CD.Main.RID2

open ConformalDimension ConformalDimension.Radial ConformalDimension.Graph HigherDimLQGMetric
open CriticalCase.CD.Radial

variable {d : ℕ}

/-! ### Deterministic part: Weyl scalings of local Weyl models -/

section Weyl

/-- A Weyl scaling `D₂ = e^{ξ g}·D₀` of a local Weyl model `D₀` of `φ` over `M` (away from `x`) is a local Weyl model of
`φ + g` over `M` (HigherDimLQGMetric's composition `weylScale_of_eq_weylScale` and locality
`internal_weyl_eq_of_internal_eq`). -/
theorem isLocalWeylModel_add_of_weylScale {ξ : ℝ} {φ : Rd d → ℝ} {x : Rd d} {M D₀ D₂ : ContMetric d}
    {g : C(Rd d, ℝ)} (hloc : Rooting.IsLocalWeylModel ξ φ x M D₀)
    (hD₂ : ∀ a b, ENNReal.ofReal (D₂.1 (a, b)) = weylScale ξ g D₀ a b) :
    Rooting.IsLocalWeylModel ξ (fun z => φ z + g z) x M D₂ := by
  intro y hy
  obtain ⟨U, ψ, E, hU, hyU, hxU, hψ, hE, hint⟩ := hloc y hy
  have hEl : E.IsLength := isLength_of_eq_weylScale E hE
  refine ⟨U, g + ψ, weylMetric ξ g E hEl, hU, hyU, hxU, fun u hu => ?_, fun a b => ?_, fun a _ b _ => ?_⟩
  · rw [ContinuousMap.add_apply, hψ u hu, add_comm]
  · rw [weylMetric_spec, weylScale_of_eq_weylScale hE]
  · exact internal_weyl_eq_of_internal_eq hU hD₂ (weylMetric_spec hEl) hint (fun _ _ => rfl) a b

/-- **Identification of two local Weyl models.** If `D₀, D₁` are length metrics, local Weyl models (away from `x`) over the
same `M` of weights `φ₀, φ₁` with `φ₁ = φ₀ + g` off `x` (`g` continuous), and `ξ φ₁` is bounded below near `x`, then
`D₁ = e^{ξ g}·D₀`. Both `D₁` and `e^{ξ g}·D₀` (a length metric and a local Weyl model of `φ₁`) are the singular Weyl
scaling `e^{ξ φ₁}·M` (CDL's `IsLocalWeylModel.ofReal_eq_singWeylScale`). -/
theorem ofReal_eq_weylScale_of_isLocalWeylModel {ξ : ℝ} {φ₀ φ₁ : Rd d → ℝ} {x : Rd d} {M D₀ D₁ : ContMetric d}
    {g : C(Rd d, ℝ)} (h₀ : Rooting.IsLocalWeylModel ξ φ₀ x M D₀) (hL₀ : D₀.IsLength)
    (h₁ : Rooting.IsLocalWeylModel ξ φ₁ x M D₁) (hL₁ : D₁.IsLength)
    (hφ : ∀ z, z ≠ x → φ₁ z = φ₀ z + g z)
    (hbdd : ∃ c r, 0 < r ∧ ∀ y, y ≠ x → dist y x < r → c ≤ ξ * φ₁ y) (a b : Rd d) :
    ENNReal.ofReal (D₁.1 (a, b)) = weylScale ξ g D₀ a b := by
  have hE := weylMetric_spec (ξ := ξ) (f := g) hL₀
  have hlocE := isLocalWeylModel_add_of_weylScale h₀ hE
  have hlocE' : Rooting.IsLocalWeylModel ξ φ₁ x M (weylMetric ξ g D₀ hL₀) := by
    intro y hy
    obtain ⟨U, ψ, E', hU, hyU, hxU, hψ, hE', hint⟩ := hlocE y hy
    refine ⟨U, ψ, E', hU, hyU, hxU, fun u hu => ?_, hE', hint⟩
    rw [hψ u hu, hφ u fun h => hxU (h ▸ hu)]
  rw [h₁.ofReal_eq_singWeylScale hL₁ hbdd,
    ← hlocE'.ofReal_eq_singWeylScale (weylMetric_isLength hL₀) hbdd, hE]

variable [NeZero d]

/-- The singular critical weight is bounded below near the root on `critGood` (as in RC's `rootCont_of_completion`). -/
theorem exists_le_critSingW {γ ξ : ℝ} (hγ : 0 < γ) (hξ : 0 < ξ) {e : envSpace d} (he : e ∈ critGood d ξ)
    (f : C(Rd d, ℝ)) :
    ∃ b r, 0 < r ∧ ∀ y : Rd d, y ≠ 0 → dist y 0 < r → b ≤ ξ * RootCompletion.critSingW γ ξ e f y := by
  obtain ⟨δ, hδ, hT⟩ := RootCompletion.exists_le_sing hγ hξ he 0
  have hf := f.continuous.continuousAt (x := (0 : Rd d))
  rw [Metric.continuousAt_iff] at hf
  obtain ⟨r₁, hr₁, hf1⟩ := hf 1 one_pos
  refine ⟨ξ * (-(ξ⁻¹ * Real.log (jInt ξ e 0)) + (f 0 - 1)), min δ r₁, lt_min hδ hr₁, fun y hy hyr => ?_⟩
  have h1 := hT y hy (by rw [← dist_zero_right]; exact hyr.trans_le (min_le_left _ _))
  have h2 := hf1 (hyr.trans_le (min_le_right _ _))
  rw [Real.dist_eq] at h2
  have h3 : f 0 - 1 ≤ f y := by linarith [(abs_lt.1 h2).1]
  refine mul_le_mul_of_nonneg_left ?_ hξ.le
  simp only [RootCompletion.critSingW]
  linarith

/-- **The local identity at a rooted sample** (CD l. 1208–1212, deterministic form). Let `D₀` (the rooted metric
centred at the root) be a length metric and a local Weyl model at `0` over `M = D(h(βe))` of the weight
`critSingW(e, f₀) + c`, and `D₁` (the environment metric with perturbation `f`) a length metric and a local Weyl model of
`critSingW(e, f)`, `e ∈ critGood`. If `f = f₀ − f₀(0)` on `B(0, 2ρ)` and `D₀` escapes the sphere `|w| = ρ` at cost `m`,
then `LocalComparison D₀ D₁ (B(0, 2ρ)) 0 ρ Λ m` with `Λ = e^{ξ(−f₀(0) − c)}`: the weights differ by the continuous
function `f − f₀ − c`, constant on `B(0, 2ρ)`, so `D₁` is the Weyl scaling of `D₀` by it. -/
theorem localComparison_crit {γ ξ : ℝ} (hγ : 0 < γ) (hξ : 0 < ξ) {e : envSpace d} (he : e ∈ critGood d ξ)
    {M D₀ D₁ : ContMetric d} {f f₀ : C(Rd d, ℝ)} {c ρ m : ℝ}
    (h₀ : Rooting.IsLocalWeylModel ξ (fun z => RootCompletion.critSingW γ ξ e f₀ z + c) 0 M D₀)
    (hL₀ : D₀.IsLength)
    (h₁ : Rooting.IsLocalWeylModel ξ (RootCompletion.critSingW γ ξ e f) 0 M D₁) (hL₁ : D₁.IsLength)
    (hρ : 0 < ρ) (hf : ∀ z : Rd d, ‖z‖ < 2 * ρ → f z = f₀ z - f₀ 0)
    (hesc : ∀ w : Rd d, ‖w‖ = ρ → m ≤ D₀.1 (0, w)) :
    Rooting.LocalComparison D₀ D₁ (Metric.ball 0 (2 * ρ)) 0 ρ (Real.exp (ξ * (-f₀ 0 - c))) m := by
  set g : C(Rd d, ℝ) := f - f₀ - ContinuousMap.const (Rd d) c with hg
  have hW : ∀ a b, ENNReal.ofReal (D₁.1 (a, b)) = weylScale ξ g D₀ a b :=
    ofReal_eq_weylScale_of_isLocalWeylModel h₀ hL₀ h₁ hL₁
      (fun z _ => by simp only [hg, RootCompletion.critSingW, ContinuousMap.sub_apply,
        ContinuousMap.const_apply]; ring)
      (exists_le_critSingW hγ hξ he f)
  refine Rooting.LocalComparison.of_weylScale hW hL₀ Metric.isOpen_ball (fun z hz => ?_) hρ
    (Metric.closedBall_subset_ball (by linarith)) (fun w hw => hesc w (by rwa [sub_zero] at hw))
  rw [mem_ball_zero_iff] at hz
  simp only [hg, ContinuousMap.sub_apply, ContinuousMap.const_apply, hf z hz]
  ring

end Weyl

/-! ### A measurable inward integral of a band function -/

section JF

/-- Finite-range approximations of the points of `ℝ × ℝ^d` (Mathlib's `SimpleFunc.approxOn` of the identity). -/
def apx (n : ℕ) : SimpleFunc (ℝ × Rd d) (ℝ × Rd d) :=
  SimpleFunc.approxOn id measurable_id univ 0 (mem_univ _) n

theorem tendsto_apx (p : ℝ × Rd d) : Tendsto (fun n => apx n p) atTop (𝓝 p) :=
  SimpleFunc.tendsto_approxOn measurable_id (mem_univ _) (by rw [closure_univ]; exact mem_univ _)

/-- Reading a function along a finite-range simple function is jointly measurable. -/
theorem measurable_eval_simpleFunc (a : SimpleFunc (ℝ × Rd d) (ℝ × Rd d)) :
    Measurable fun q : (ℝ × Rd d) × (ℝ × Rd d → ℝ) => q.2 (a q.1) := by
  have e : (fun q : (ℝ × Rd d) × (ℝ × Rd d → ℝ) => q.2 (a q.1)) = fun q =>
      ∑ v ∈ a.range, (a ⁻¹' {v}).indicator (fun _ => (1 : ℝ)) q.1 * q.2 v := by
    funext q
    rw [Finset.sum_eq_single (a q.1)]
    · rw [indicator_of_mem (show q.1 ∈ a ⁻¹' {a q.1} from rfl), one_mul]
    · intro v _ hv
      rw [indicator_of_notMem (show q.1 ∉ a ⁻¹' {v} from fun h => hv h.symm), zero_mul]
    · intro h
      exact absurd (a.mem_range_self q.1) h
  rw [e]
  refine Finset.measurable_sum _ fun v _ => ?_
  exact ((measurable_const.indicator (a.measurableSet_fiber v)).comp measurable_fst).mul
    ((measurable_pi_apply v).comp measurable_snd)

/-- **A measurable inward integral of a band function** `F : ℝ × ℝ^d → ℝ` at the root `x`:
`∫_0^∞ liminf_n e^{ξ(F(apx_n(t, x)) − γ t)} dt` (in `[0, ∞]`). Equal to `∫_0^∞ e^{ξ(F(t, x) − γ t)} dt` when `F` is
continuous at every `(t, x)`, `t > 0` (`jF_eq_of_continuousAt`). -/
def jF (ξ γ : ℝ) (x : Rd d) (F : ℝ × Rd d → ℝ) : ℝ≥0∞ :=
  ∫⁻ t in Ioi (0 : ℝ), liminf (fun n => ENNReal.ofReal (Real.exp (ξ * (F (apx n (t, x)) - γ * t)))) atTop

theorem measurable_jF (ξ γ : ℝ) : Measurable fun p : Rd d × (ℝ × Rd d → ℝ) => jF ξ γ p.1 p.2 := by
  refine Measurable.lintegral_prod_right' (f := fun q : (Rd d × (ℝ × Rd d → ℝ)) × ℝ =>
    liminf (fun n => ENNReal.ofReal (Real.exp (ξ * (q.1.2 (apx n (q.2, q.1.1)) - γ * q.2)))) atTop) ?_
  refine Measurable.liminf fun n => ?_
  have h1 : Measurable fun q : (Rd d × (ℝ × Rd d → ℝ)) × ℝ => q.1.2 (apx n (q.2, q.1.1)) :=
    (measurable_eval_simpleFunc (apx n)).comp ((measurable_snd.prodMk measurable_fst.fst).prodMk measurable_fst.snd)
  exact ENNReal.measurable_ofReal.comp
    (Real.measurable_exp.comp (measurable_const.mul (h1.sub (measurable_const.mul measurable_snd))))

theorem jF_eq_of_continuousAt {ξ γ : ℝ} {x : Rd d} {F : ℝ × Rd d → ℝ}
    (hF : ∀ t : ℝ, 0 < t → ContinuousAt F (t, x)) :
    jF ξ γ x F = ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (ξ * (F (t, x) - γ * t))) := by
  refine setLIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
  refine Tendsto.liminf_eq ?_
  have h1 : Tendsto (fun n => F (apx n (t, x))) atTop (𝓝 (F (t, x))) :=
    (hF t ht).tendsto.comp (tendsto_apx (t, x))
  exact (ENNReal.continuous_ofReal.tendsto _).comp ((Real.continuous_exp.tendsto _).comp
    (tendsto_const_nhds.mul (h1.sub tendsto_const_nhds)))

/-- At a band function continuous at every `(t, x)` whose integrand is integrable, `jF` is `ofReal` of the inward
integral. -/
theorem jF_eq_ofReal {ξ γ : ℝ} {x : Rd d} {F : ℝ × Rd d → ℝ} (hF : ∀ t : ℝ, 0 < t → ContinuousAt F (t, x))
    (hint : IntegrableOn (fun t => Real.exp (ξ * (F (t, x) - γ * t))) (Ioi 0)) :
    jF ξ γ x F = ENNReal.ofReal (∫ t in Ioi (0 : ℝ), Real.exp (ξ * (F (t, x) - γ * t))) := by
  rw [jF_eq_of_continuousAt hF, ofReal_integral_eq_lintegral_ofReal hint
    (Eventually.of_forall fun t => (Real.exp_pos _).le)]

/-- **Continuity of the rooted band** at positive scales (jointly in scale and point), for a continuous band `F` and a
continuous radial path `X`. -/
theorem continuousAt_rootBand (γ : ℝ) (x : Rd d) {F : ℝ → Rd d → ℝ}
    (hF : Continuous fun p : ℝ × Rd d => F p.1 p.2) {X : ℝ → ℝ} (hX : Continuous X) {t : ℝ} (ht : 0 < t)
    (y : Rd d) : ContinuousAt (fun p : ℝ × Rd d => CriticalCase.Chaos.rootBand γ x F X p.1 p.2) (t, y) := by
  set c : ℝ → ℝ := fun u => X u - F u x with hcdef
  have hc : Continuous c := hX.sub (hF.comp (continuous_id.prodMk continuous_const))
  have hsub : Continuous fun p : ℝ × Rd d => p.2 - x := continuous_snd.sub continuous_const
  have h2 : Continuous fun p : ℝ × Rd d => ConformalDimension.Chaos.bandG p.1 (p.2 - x) :=
    ConformalDimension.Chaos.continuous_bandG.comp (continuous_fst.prodMk hsub)
  have h3 : Continuous fun p : ℝ × Rd d => CriticalCase.Chaos.Rooting.kap p.1 (p.2 - x) :=
    (CriticalCase.Chaos.Rooting.continuous_kap (d := d)).comp (f := fun p : ℝ × Rd d => (p.1, p.2 - x))
      (continuous_fst.prodMk hsub)
  have h4 : Continuous fun p : ℝ × Rd d =>
      ∫ u in (0 : ℝ)..p.1, c u * CriticalCase.Chaos.Rooting.kapD u (p.2 - x) := by
    refine intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
      (f := fun (p : ℝ × Rd d) (u : ℝ) => c u * CriticalCase.Chaos.Rooting.kapD u (p.2 - x)) ?_ continuous_fst
    exact (hc.comp continuous_snd).mul (CriticalCase.Chaos.Rooting.continuous_kapD.comp
      (continuous_snd.prodMk (continuous_fst.snd.sub continuous_const)))
  have hg : Continuous fun p : ℝ × Rd d => F p.1 p.2 + γ * ConformalDimension.Chaos.bandG p.1 (p.2 - x) +
      (CriticalCase.Chaos.Rooting.kap p.1 (p.2 - x) * c p.1 -
        ∫ u in (0 : ℝ)..p.1, c u * CriticalCase.Chaos.Rooting.kapD u (p.2 - x)) :=
    (hF.add (continuous_const.mul h2)).add ((h3.mul (hc.comp continuous_fst)).sub h4)
  refine hg.continuousAt.congr ?_
  filter_upwards [(isOpen_lt continuous_const continuous_fst).mem_nhds (show (0 : ℝ) < (t, y).1 from ht)]
    with p hp
  simp only [CriticalCase.Chaos.rootBand]
  rw [CriticalCase.Chaos.Rooting.radialProj_of_pos x p.2 _ hp]

/-- **The rooted inward integral is bounded by `jF`**: at the rooted band, `jF ≤ T` gives `J = ∫_0^∞ e^{ξ X_t} dt ≤ T`
(ROOT-A's `rootBand_self_of_pos`; the rooted band is continuous at positive scales). -/
theorem realJ_le_of_jF_le {ξ T : ℝ} (hT : 0 ≤ T) {x : Rd d} {F : ℝ → Rd d → ℝ}
    (hF : Continuous fun p : ℝ × Rd d => F p.1 p.2) (X : C(ℝ≥0, ℝ))
    (h : jF ξ (Real.sqrt (2 * d)) x (fun p => CriticalCase.Chaos.rootBand (Real.sqrt (2 * d)) x F
      (fun u => X u.toNNReal) p.1 p.2) ≤ ENNReal.ofReal T) :
    Lemma71.realJ ξ X ≤ T := by
  have hX : Continuous fun u : ℝ => X u.toNNReal := X.continuous.comp continuous_real_toNNReal
  rw [jF_eq_of_continuousAt fun t ht => continuousAt_rootBand _ x hF hX ht x] at h
  have e : ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (ξ * (CriticalCase.Chaos.rootBand (Real.sqrt (2 * d)) x F
      (fun u => X u.toNNReal) t x - Real.sqrt (2 * d) * t))) =
      ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (ξ * X t.toNNReal)) := by
    refine setLIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
    rw [CriticalCase.CD.Rooting.rootBand_self_of_pos _ x F _ ht, add_sub_cancel_left]
  rw [e] at h
  rw [Lemma71.realJ, integral_eq_lintegral_of_nonneg_ae (f := fun s : ℝ => Real.exp (ξ * X s.toNNReal))
    (Eventually.of_forall fun t => (Real.exp_pos _).le)
    (Real.continuous_exp.comp (continuous_const.mul hX)).aestronglyMeasurable]
  exact ENNReal.toReal_le_of_le_ofReal hT h

end JF

/-! ### A measurable kernel of an arbitrary set -/

/-- For a finite measure and an arbitrary set `Y`, `∫ 1_Y g ≤ ∫_A g` with the measurable `A = (toMeasurable μ Yᶜ)ᶜ ⊆ Y`
(no measurability of `Y` or `g`). -/
theorem lintegral_indicator_le_toMeasurable {α : Type*} [MeasurableSpace α] (μ : Measure α) [IsFiniteMeasure μ] (Y : Set α)
    (g : α → ℝ≥0∞) : ∫⁻ a, Y.indicator g a ∂μ ≤ ∫⁻ a in (toMeasurable μ Yᶜ)ᶜ, g a ∂μ := by
  obtain ⟨h, hm, hle, heq⟩ := exists_measurable_le_lintegral_eq μ (Y.indicator g)
  rw [heq]
  set N := toMeasurable μ Yᶜ with hN
  have hNm : MeasurableSet N := measurableSet_toMeasurable _ _
  set B : Set α := {a | h a ≠ 0} with hB
  have hBm : MeasurableSet B := hm (measurableSet_singleton 0).compl
  have hBY : B ⊆ Y := fun a ha => by
    by_contra hY
    have h1 := hle a
    rw [indicator_of_notMem hY] at h1
    exact ha (le_antisymm h1 bot_le)
  have hnull : μ (N ∩ B) = 0 := by
    have h1 : μ N ≤ μ (N \ B) := by
      rw [hN, measure_toMeasurable]
      refine measure_mono fun a ha => ⟨subset_toMeasurable μ Yᶜ ha, fun hb => ha (hBY hb)⟩
    have h2 := measure_inter_add_sdiff N hBm (μ := μ)
    have h3 : μ (N \ B) ≠ ∞ := measure_ne_top _ _
    have h4 : μ (N ∩ B) + μ (N \ B) ≤ 0 + μ (N \ B) := by rw [h2, zero_add]; exact h1
    exact le_antisymm ((ENNReal.add_le_add_iff_right h3).1 h4) bot_le
  rw [← lintegral_indicator hNm.compl]
  refine lintegral_mono_ae ?_
  have hae : ∀ᵐ a ∂μ, a ∉ N ∩ B := measure_eq_zero_iff_ae_notMem.1 hnull
  filter_upwards [hae] with a ha
  by_cases hb : a ∈ B
  · have haN : a ∈ Nᶜ := fun hN' => ha ⟨hN', hb⟩
    rw [indicator_of_mem haN]
    calc h a ≤ Y.indicator g a := hle a
      _ = g a := indicator_of_mem (hBY hb) g
  · have : h a = 0 := by simpa [hB] using hb
    rw [this]
    exact bot_le

/-- An almost sure property is carried by a set of full measure (no measurability asked). -/
theorem exists_set_of_ae {α : Type*} [MeasurableSpace α] {μ : Measure α} {p : α → Prop} (h : ∀ᵐ x ∂μ, p x) :
    ∃ s : Set α, (∀ᵐ x ∂μ, x ∈ s) ∧ ∀ x ∈ s, p x :=
  ⟨{x | p x}, h, fun _ hx => hx⟩

/-! ### The localization -/

section Loc

variable [NeZero d]

/-- **The localization set at level `T`** of `(root, band, field)` (CD l. 1197–1200): `jF ≤ T` (the inward integral),
`|c| ≤ T` (the constant of (7.7), ID's `cc`) and escape distance `D_h(x, ∂B(x, ρ)) ≥ T⁻¹`. -/
def locSetJ (ξ ρ T : ℝ) (D : DistRd d → ContMetric d) (cc : Rd d → (ℝ × Rd d → ℝ) → DistRd d → ℝ) :
    Set (Rd d × (ℝ × Rd d → ℝ) × DistRd d) :=
  {p | jF ξ (Real.sqrt (2 * d)) p.1 p.2.1 ≤ ENNReal.ofReal T ∧ |cc p.1 p.2.1 p.2.2| ≤ T ∧
    T⁻¹ ≤ Rooting.sphDist (D p.2.2) p.1 ρ}

omit [NeZero d] in
theorem measurableSet_locSetJ (ξ ρ T : ℝ) {D : DistRd d → ContMetric d} (hD : Measurable D)
    {cc : Rd d → (ℝ × Rd d → ℝ) → DistRd d → ℝ}
    (hcc : Measurable fun p : Rd d × (ℝ × Rd d → ℝ) × DistRd d => cc p.1 p.2.1 p.2.2) :
    MeasurableSet (locSetJ ξ ρ T D cc) :=
  (measurableSet_le ((measurable_jF ξ _).comp (measurable_fst.prodMk measurable_snd.fst)) measurable_const).inter
    ((measurableSet_le hcc.abs measurable_const).inter (measurableSet_le measurable_const
      ((Rooting.measurable_sphDist_comp hD ρ).comp (measurable_snd.snd.prodMk measurable_fst))))

variable {Ω : Type} [MeasurableSpace Ω]

/-- **The localization event** `G ⊆ ℝ^d × Ω` at levels `(L, T)` (CD l. 1197–1205): the barrier event `E_L(K)` and the
localization at level `T` of the unrooted `(root, band, field)`. -/
def locG (P : Measure Ω) (W : WN d → Ω → ℝ) (ξ ρ : ℝ) (D : DistRd d → ContMetric d)
    (cc : Rd d → (ℝ × Rd d → ℝ) → DistRd d → ℝ) (K : Set (Rd d)) (L T : ℝ) : Set (Rd d × Ω) :=
  {p | p.2 ∈ MinkowskiContent.Chaos.barrier P W (Real.sqrt (2 * d)) L K ∧
    (p.1, (fun q : ℝ × Rd d => ConformalDimension.Chaos.bandField P W q.1 q.2 p.2),
      ConformalDimension.Chaos.hbar P W p.2) ∈ locSetJ ξ ρ T D cc}

theorem measurableSet_locG {P : Measure Ω} {W : WN d → Ω → ℝ} (hd : 2 ≤ d) (hW : IsWhiteNoise P W) (ξ ρ : ℝ)
    {D : DistRd d → ContMetric d} (hD : Measurable D) {cc : Rd d → (ℝ × Rd d → ℝ) → DistRd d → ℝ}
    (hcc : Measurable fun p : Rd d × (ℝ × Rd d → ℝ) × DistRd d => cc p.1 p.2.1 p.2.2) {K : Set (Rd d)}
    (hK : IsCompact K) (L T : ℝ) : MeasurableSet (locG P W ξ ρ D cc K L T) := by
  have hhbar : Measurable (ConformalDimension.Chaos.hbar P W) :=
    (ConformalDimension.Chaos.isNormalizedLGF_hbar hd hW).1.measurable
  have hband : Measurable fun ω => (fun q : ℝ × Rd d => ConformalDimension.Chaos.bandField P W q.1 q.2 ω) :=
    measurable_pi_iff.mpr fun q => (ConformalDimension.Chaos.isBandField_bandField hW).measurable q.1 q.2
  exact ((CriticalCase.Chaos.measurableSet_barrier _ _ hK).preimage measurable_snd).inter
    ((measurableSet_locSetJ ξ ρ T hD hcc).preimage
      (measurable_fst.prodMk ((hband.comp measurable_snd).prodMk (hhbar.comp measurable_snd))))

end Loc

/-! ### The environment side: completion and properness under `P_*` -/

section Env

variable [NeZero d] {ξ : ℝ} {D : DistRd d → ContMetric d}

/-- Under `P_*`, for a deterministic `f` with `|f| ≤ 1`: `e ∈ critGood`, the critical environment metric is proper (RCP),
a length metric and a local Weyl model at `0` of the singular weight over `D(h(βe))` (RC's `completion_of_isMonoCauchy`,
with the Cauchy property from root continuity `hroot`, i.e. RCB). -/
theorem ae_envGood (hroot : RootCompletion.CritRootContStatement d ξ D) (hd : 2 ≤ d) (hξ : 0 < ξ)
    (hD : IsStrongExpMetric d ξ (Real.sqrt (2 * d)) D) {f : C(Rd d, ℝ)} (hf : ∀ z, |f z| ≤ 1) :
    ∀ᵐ e ∂(critLaw d ξ (Field.residualLaw d)), e ∈ critGood d ξ ∧
      ProperSpace (P72Local.envMetricCrit D (Real.sqrt (2 * d)) ξ e f).Space ∧
      (P72Local.envMetricCrit D (Real.sqrt (2 * d)) ξ e f).IsLength ∧
      Rooting.IsLocalWeylModel ξ (RootCompletion.critSingW (Real.sqrt (2 * d)) ξ e f) 0
        (D (Field.envField 0 (brownianPart ξ e))) (P72Local.envMetricCrit D (Real.sqrt (2 * d)) ξ e f) := by
  have hβ := map_brownianPart_critLaw (d := d) (μG := Field.residualLaw d) hξ
  have hMC := RootCompletion.ae_isMonoCauchy_critCut_of_rootCont hd hξ hD
    (fun _ _ _ hξ' _ => map_brownianPart_critLaw hξ') hroot f
  have hprop := envMetricCrit_proper_of (@fun _ _ _ _ hξ' _ => map_brownianPart_critLaw hξ') hd hξ hD f hf
  filter_upwards [(ae_critGood_critLaw (μG := Field.residualLaw d) hξ).2,
    RootCompletion.ae_weyl_brownianPart hD hβ, hMC, hprop] with e he hW hM hP
  exact ⟨he, hP, RootCompletion.completion_of_isMonoCauchy hd hξ he hW f hM hP⟩

end Env

/-! ### The rooted local bound at fixed levels `(L, T)` -/

section Bound

variable [NeZero d] {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {W : WN d → Ω → ℝ} {ξ : ℝ}
  {D : DistRd d → ContMetric d}

open CriticalCase.CD.Rooting (rootedField rootedBand) in
/-- **The rooted local bound at levels `(L, T)`**, from FS (`hFS`, at this white noise), RLW (`hRLW`), ID's data and
properties (`S`, `f₀`, `cc`, `hSm`, `hccm`, `hIDL`) and the environment event `henv` (RCB + RCP). Witnesses:
`Ω' = (Ω × C(ℝ≥0, ℝ)) × 𝕋`, `ν x` = the rooted law restricted to a measurable kernel of the rooted localization (and `0`
off a Lebesgue-null set of roots), `R x ω' = D(rootedField)`, `S` from ID, `f x = f` (the clip of `f₀ − f₀(0)`),
`A = L`, `C = C₀/L` ((7.3)), `m = T⁻¹`, `[Λ₁, Λ₂] = [e^{−ξ(T + |f₀(0)|)}, e^{ξ(T + |f₀(0)|)}]`. -/
theorem rootedLocalBound_locG [IsProbabilityMeasure P] (hd : 2 ≤ d) (hξ : 0 < ξ)
    (hD : IsStrongExpMetric d ξ (Real.sqrt (2 * d)) D) (hW : IsWhiteNoise P W)
    (hFS : ∀ {L : ℝ}, 0 < L → ∀ {Z : Ω → Measure (Rd d)}, Measurable Z →
      (∀ᵐ ω ∂P, CriticalCase.Chaos.IsBarrierLimit d (Real.sqrt (2 * d)) L
        (CriticalCase.Chaos.bandPathFun P W ω) (Z ω)) →
      ∀ {Q : Measure C(ℝ≥0, ℝ)}, CriticalCase.Prob.IsQL L Q →
      ∀ {Ψ : Rd d → (ℝ × Rd d → ℝ) → DistRd d → ℝ≥0∞},
      (Measurable fun p : Rd d × (ℝ × Rd d → ℝ) × DistRd d => Ψ p.1 p.2.1 p.2.2) →
      ∫⁻ ω, ∫⁻ x, Ψ x (fun p => ConformalDimension.Chaos.bandField P W p.1 p.2 ω)
          (ConformalDimension.Chaos.hbar P W ω) ∂(Z ω) ∂P =
        ENNReal.ofReal L * ∫⁻ x, ∫⁻ q, Ψ x (rootedBand P W x q) (rootedField P W x q) ∂(P.prod Q))
    (hRLW : ∀ {L : ℝ}, 0 < L → ∀ {Q : Measure C(ℝ≥0, ℝ)}, CriticalCase.Prob.IsQL L Q →
      ∀ᵐ x ∂(volume : Measure (Rd d)), ∀ᵐ q ∂(P.prod Q),
        (D (rootedField P W x q)).IsLength ∧ ProperSpace (D (rootedField P W x q)).Space ∧
        ConformalDimension.Rooting.IsLocalWeylModel ξ
          (CriticalCase.CD.Rooting.rootFieldDens x (CriticalCase.CD.Rooting.rootPath P W x q)) x
          (D (ConformalDimension.Chaos.hbar P W q.1)) (D (rootedField P W x q)))
    {M : Ω → Measure (Rd d)}
    (hM : ∀ᵐ ω ∂P, CriticalCase.Chaos.IsCritLimit d (Real.sqrt (2 * d))
      (CriticalCase.Chaos.bandPathFun P W ω) (M ω))
    {S : Rd d → (Ω × C(ℝ≥0, ℝ)) × UnitAddCircle → envSpace d} {f₀ : C(Rd d, ℝ)}
    {cc : Rd d → (ℝ × Rd d → ℝ) → DistRd d → ℝ} (hSm : ∀ x, Measurable (S x))
    (hccm : Measurable fun p : Rd d × (ℝ × Rd d → ℝ) × DistRd d => cc p.1 p.2.1 p.2.2)
    (hIDL : ∀ L : ℝ, 0 < L → ∀ Q : Measure C(ℝ≥0, ℝ), CriticalCase.Prob.IsQL L Q →
        (∀ x, ((P.prod Q).prod circleLaw).map (S x) = barrierEnvLaw d Q (Field.residualLaw d)) ∧
        (∀ x, ∀ᵐ q ∂((P.prod Q).prod circleLaw), jInt ξ (S x q) 0 = Lemma71.realJ ξ q.1.2) ∧
        ∀ᵐ x ∂(volume : Measure (Rd d)), ∀ᵐ q ∂((P.prod Q).prod circleLaw),
          ConformalDimension.Rooting.IsLocalWeylModel ξ
            (fun z => RootCompletion.critSingW (Real.sqrt (2 * d)) ξ (S x q) f₀ z +
              cc x (rootedBand P W x q.1) (rootedField P W x q.1))
            0 (D (Field.envField 0 (brownianPart ξ (S x q))))
            (ConformalDimension.Rooting.transl x (D (rootedField P W x q.1))))
    {f : C(Rd d, ℝ)} (hf1 : ∀ z, |f z| ≤ 1) {ρ : ℝ} (hρ : 0 < ρ)
    (hfeq : ∀ z : Rd d, ‖z‖ < 2 * ρ → f z = f₀ z - f₀ 0)
    (henv : ∀ᵐ e ∂(critLaw d ξ (Field.residualLaw d)), e ∈ critGood d ξ ∧
      ProperSpace (P72Local.envMetricCrit D (Real.sqrt (2 * d)) ξ e f).Space ∧
      (P72Local.envMetricCrit D (Real.sqrt (2 * d)) ξ e f).IsLength ∧
      Rooting.IsLocalWeylModel ξ (RootCompletion.critSingW (Real.sqrt (2 * d)) ξ e f) 0
        (D (Field.envField 0 (brownianPart ξ e))) (P72Local.envMetricCrit D (Real.sqrt (2 * d)) ξ e f))
    {K : Set (Rd d)} (hKc : IsCompact K) {L T : ℝ} (hL : 0 < L) (hT : 0 < T) :
    P72.RootedLocalBound D ξ P (fun ω => D (ConformalDimension.Chaos.hbar P W ω)) M K
      (locG P W ξ ρ D cc K L T) := by
  classical
  have hγ := CriticalCase.CD.Rooting.gammaCrit_pos hd
  have hγd := CriticalCase.CD.Rooting.gammaCrit_sq d
  have hDm : Measurable D := hD.measurable
  have hKm : MeasurableSet K := hKc.measurableSet
  obtain ⟨Q, hQ, h73⟩ := exists_isQL_barrierEnvLaw_le (d := d) (μG := Field.residualLaw d) hξ
    Field.isDilationInvariant_residualLaw hL
  have : IsProbabilityMeasure Q := hQ.1
  obtain ⟨C₀, hC₀⟩ := h73 T hT
  obtain ⟨hlaw, hJ0, hmodel⟩ := hIDL L hL Q hQ
  set μ' : Measure ((Ω × C(ℝ≥0, ℝ)) × UnitAddCircle) := (P.prod Q).prod circleLaw with hμ'
  have hfst : μ'.map Prod.fst = P.prod Q := by rw [hμ', Measure.map_fst_prod, measure_univ, one_smul]
  obtain ⟨Good, hGood, hGoodP⟩ := exists_set_of_ae ((hRLW hL hQ).and hmodel)
  -- the rooted localization and a measurable kernel of it
  set Y : Rd d → Set ((Ω × C(ℝ≥0, ℝ)) × UnitAddCircle) := fun x =>
    {ω' | (x, rootedBand P W x ω'.1, rootedField P W x ω'.1) ∈ locSetJ ξ ρ T D cc} with hYdef
  set A : Rd d → Set ((Ω × C(ℝ≥0, ℝ)) × UnitAddCircle) := fun x => (toMeasurable μ' (Y x)ᶜ)ᶜ with hAdef
  have hAm : ∀ x, MeasurableSet (A x) := fun x => (measurableSet_toMeasurable _ _).compl
  have hAY : ∀ x, A x ⊆ Y x := fun x ω' h => by
    by_contra hy
    exact h (subset_toMeasurable _ _ hy)
  set ν : Rd d → Measure ((Ω × C(ℝ≥0, ℝ)) × UnitAddCircle) := fun x =>
    if x ∈ Good then μ'.restrict (A x) else 0 with hνdef
  -- clause 2: (7.3) on the localized rooted law
  have hcl2 : ∀ x, ∀ g : envSpace d → ℝ≥0∞, Measurable g →
      ∫⁻ ω', g (S x ω') ∂(ν x) ≤
        ENNReal.ofReal (C₀ / L) * ∫⁻ e, g e ∂(critLaw d ξ (Field.residualLaw d)) := by
    intro x g hg
    by_cases hx : x ∈ Good
    · have hνx : ν x = μ'.restrict (A x) := by simp only [hνdef, hx, ↓reduceIte]
      rw [hνx]
      set Φ : envSpace d → ℝ≥0∞ := fun e => (Iic T).indicator (1 : ℝ → ℝ≥0∞) (jInt ξ e 0) * g e with hΦdef
      have hΦm : Measurable Φ :=
        ((measurable_const.indicator measurableSet_Iic).comp (ConformalDimension.Radial.measurable_jInt ξ 0)).mul hg
      have h1 : ∫⁻ ω' in A x, g (S x ω') ∂μ' ≤ ∫⁻ ω', Φ (S x ω') ∂μ' := by
        rw [← lintegral_indicator (hAm x)]
        refine lintegral_mono_ae ?_
        filter_upwards [hJ0 x] with ω' hω'
        by_cases hA : ω' ∈ A x
        · rw [indicator_of_mem hA]
          have hY : (x, rootedBand P W x ω'.1, rootedField P W x ω'.1) ∈ locSetJ ξ ρ T D cc := hAY x hA
          have hJ : Lemma71.realJ ξ ω'.1.2 ≤ T :=
            realJ_le_of_jF_le hT.le (MinkowskiContent.Field.continuous_bandField ω'.1.1) ω'.1.2 hY.1
          have hmem : jInt ξ (S x ω') 0 ∈ Iic T := by rw [hω']; exact hJ
          simp only [hΦdef]
          rw [indicator_of_mem hmem, Pi.one_apply, one_mul]
        · rw [indicator_of_notMem hA]
          exact bot_le
      have h2 : ∫⁻ ω', Φ (S x ω') ∂μ' = ∫⁻ e, Φ e ∂(barrierEnvLaw d Q (Field.residualLaw d)) := by
        rw [← hlaw x, lintegral_map hΦm (hSm x)]
      have hL0 : ENNReal.ofReal L ≠ 0 := by
        rw [Ne, ENNReal.ofReal_eq_zero, not_le]; exact hL
      rw [← ENNReal.mul_le_mul_iff_right hL0 ENNReal.ofReal_ne_top]
      calc ENNReal.ofReal L * ∫⁻ ω' in A x, g (S x ω') ∂μ'
          ≤ ENNReal.ofReal L * ∫⁻ e, Φ e ∂(barrierEnvLaw d Q (Field.residualLaw d)) := by
            rw [← h2]; gcongr
        _ ≤ ENNReal.ofReal C₀ * ∫⁻ e, g e ∂(critLaw d ξ (Field.residualLaw d)) := hC₀ g hg
        _ = ENNReal.ofReal L * (ENNReal.ofReal (C₀ / L) *
              ∫⁻ e, g e ∂(critLaw d ξ (Field.residualLaw d))) := by
            rw [← mul_assoc, ← ENNReal.ofReal_mul hL.le, mul_div_cancel₀ _ hL.ne']
    · have hνx : ν x = 0 := by simp only [hνdef, hx, ↓reduceIte]
      rw [hνx, lintegral_zero_measure]
      exact bot_le
  refine ⟨(Ω × C(ℝ≥0, ℝ)) × UnitAddCircle, inferInstance, ν, fun x ω' => D (rootedField P W x ω'.1), S,
    fun _ => f, L, C₀ / L, ρ, T⁻¹, Real.exp (-(ξ * (T + |f₀ 0|))), Real.exp (ξ * (T + |f₀ 0|)), inv_pos.2 hT,
    Real.exp_pos _, fun _ => hf1, ?_, fun x _ => ⟨hSm x, hcl2 x⟩, ?_⟩
  · -- clause 1: the rooted density comparison (barrier localization and FS)
    intro Φ hΦ
    obtain ⟨Z, hZm', hZ, -⟩ := CriticalCase.Chaos.exists_barrierLimit hd hγ hγd hW hL
    have hZm : Measurable Z := Measure.measurable_of_measurable_coe Z hZm'
    have hres := CriticalCase.Chaos.ae_restrict_eq_of_mem_barrier hd hγ hγd hW hM hL hZ hKc
    set Ψ : Rd d → (ℝ × Rd d → ℝ) → DistRd d → ℝ≥0∞ := fun x F h =>
      ((K ×ˢ (univ : Set ((ℝ × Rd d → ℝ) × DistRd d))) ∩ locSetJ ξ ρ T D cc).indicator
        (fun p => Φ (p.1, D p.2.2)) (x, F, h) with hΨdef
    have hΨ : Measurable fun p : Rd d × (ℝ × Rd d → ℝ) × DistRd d => Ψ p.1 p.2.1 p.2.2 :=
      (hΦ.comp (measurable_fst.prodMk (hDm.comp measurable_snd.snd))).indicator
        ((hKm.prod MeasurableSet.univ).inter (measurableSet_locSetJ ξ ρ T hDm hccm))
    have hFS' := hFS hL hZm hZ hQ hΨ
    have hstepA : ∀ᵐ ω ∂P, ∫⁻ x in K, (locG P W ξ ρ D cc K L T).indicator 1 (x, ω) *
          Φ (x, D (ConformalDimension.Chaos.hbar P W ω)) ∂(M ω) ≤
        ∫⁻ x, Ψ x (fun p => ConformalDimension.Chaos.bandField P W p.1 p.2 ω)
          (ConformalDimension.Chaos.hbar P W ω) ∂(Z ω) := by
      filter_upwards [hres] with ω hω
      by_cases hb : ω ∈ MinkowskiContent.Chaos.barrier P W (Real.sqrt (2 * d)) L K
      · rw [hω hb, ← lintegral_indicator hKm]
        refine lintegral_mono fun x => ?_
        by_cases hxK : x ∈ K
        · rw [indicator_of_mem hxK]
          by_cases hG : (x, ω) ∈ locG P W ξ ρ D cc K L T
          · rw [indicator_of_mem hG, Pi.one_apply, one_mul]
            simp only [hΨdef]
            rw [indicator_of_mem (show (x, (fun p => ConformalDimension.Chaos.bandField P W p.1 p.2 ω),
              ConformalDimension.Chaos.hbar P W ω) ∈ (K ×ˢ (univ : Set ((ℝ × Rd d → ℝ) × DistRd d))) ∩
                locSetJ ξ ρ T D cc from ⟨⟨hxK, mem_univ _⟩, hG.2⟩)]
          · rw [indicator_of_notMem hG, zero_mul]
            exact bot_le
        · rw [indicator_of_notMem hxK]
          exact bot_le
      · have h0 : ∀ x, (locG P W ξ ρ D cc K L T).indicator 1 (x, ω) *
            Φ (x, D (ConformalDimension.Chaos.hbar P W ω)) = 0 := fun x => by
          rw [indicator_of_notMem (fun h => hb h.1), zero_mul]
        simp only [h0, lintegral_zero]
        exact bot_le
    have hstepC : ∀ᵐ x ∂(volume : Measure (Rd d)),
        ∫⁻ q, Ψ x (rootedBand P W x q) (rootedField P W x q) ∂(P.prod Q) ≤
          K.indicator (fun x => ∫⁻ ω', Φ (x, D (rootedField P W x ω'.1)) ∂(ν x)) x := by
      filter_upwards [hGood] with x hx
      by_cases hxK : x ∈ K
      · rw [indicator_of_mem hxK]
        have hνx : ν x = μ'.restrict (A x) := by simp only [hνdef, hx, ↓reduceIte]
        rw [hνx]
        have hpt : ∀ ω' : (Ω × C(ℝ≥0, ℝ)) × UnitAddCircle,
            Ψ x (rootedBand P W x ω'.1) (rootedField P W x ω'.1) =
              (Y x).indicator (fun ω' => Φ (x, D (rootedField P W x ω'.1))) ω' := by
          intro ω'
          by_cases hy : ω' ∈ Y x
          · simp only [hΨdef]
            rw [indicator_of_mem hy, indicator_of_mem (show (x, rootedBand P W x ω'.1, rootedField P W x ω'.1) ∈
              (K ×ˢ (univ : Set ((ℝ × Rd d → ℝ) × DistRd d))) ∩ locSetJ ξ ρ T D cc from ⟨⟨hxK, mem_univ _⟩, hy⟩)]
          · simp only [hΨdef]
            rw [indicator_of_notMem hy, indicator_of_notMem (show (x, rootedBand P W x ω'.1, rootedField P W x ω'.1) ∉
              (K ×ˢ (univ : Set ((ℝ × Rd d → ℝ) × DistRd d))) ∩ locSetJ ξ ρ T D cc from fun h => hy h.2)]
        calc ∫⁻ q, Ψ x (rootedBand P W x q) (rootedField P W x q) ∂(P.prod Q)
            = ∫⁻ q, Ψ x (rootedBand P W x q) (rootedField P W x q) ∂(μ'.map Prod.fst) := by rw [hfst]
          _ ≤ ∫⁻ ω', Ψ x (rootedBand P W x ω'.1) (rootedField P W x ω'.1) ∂μ' :=
            lintegral_map_le _ measurable_fst.aemeasurable
          _ = ∫⁻ ω', (Y x).indicator (fun ω' => Φ (x, D (rootedField P W x ω'.1))) ω' ∂μ' :=
            lintegral_congr hpt
          _ ≤ ∫⁻ ω' in A x, Φ (x, D (rootedField P W x ω'.1)) ∂μ' := lintegral_indicator_le_toMeasurable μ' (Y x) _
      · rw [indicator_of_notMem hxK]
        have h0 : ∀ q, Ψ x (rootedBand P W x q) (rootedField P W x q) = 0 := fun q => by
          simp only [hΨdef]
          rw [indicator_of_notMem (show (x, rootedBand P W x q, rootedField P W x q) ∉
            (K ×ˢ (univ : Set ((ℝ × Rd d → ℝ) × DistRd d))) ∩ locSetJ ξ ρ T D cc from fun h => hxK h.1.1)]
        simp only [h0, lintegral_zero]
        exact le_rfl
    calc ∫⁻ ω, ∫⁻ x in K, (locG P W ξ ρ D cc K L T).indicator 1 (x, ω) *
          Φ (x, D (ConformalDimension.Chaos.hbar P W ω)) ∂(M ω) ∂P
        ≤ ∫⁻ ω, ∫⁻ x, Ψ x (fun p => ConformalDimension.Chaos.bandField P W p.1 p.2 ω)
            (ConformalDimension.Chaos.hbar P W ω) ∂(Z ω) ∂P := lintegral_mono_ae hstepA
      _ = ENNReal.ofReal L * ∫⁻ x, ∫⁻ q, Ψ x (rootedBand P W x q) (rootedField P W x q) ∂(P.prod Q) := hFS'
      _ ≤ ENNReal.ofReal L * ∫⁻ x, K.indicator
            (fun x => ∫⁻ ω', Φ (x, D (rootedField P W x ω'.1)) ∂(ν x)) x := by
          gcongr ENNReal.ofReal L * ?_
          exact lintegral_mono_ae hstepC
      _ = ENNReal.ofReal L * ∫⁻ x in K, ∫⁻ ω', Φ (x, D (rootedField P W x ω'.1)) ∂(ν x) := by
          rw [lintegral_indicator hKm]
  · -- clause 3: the local identity at a localized scale
    intro x _
    by_cases hx : x ∈ Good
    · obtain ⟨hR, hI⟩ := hGoodP x hx
      have hR' := ae_of_ae_map (μ := μ') measurable_fst.aemeasurable (by rw [hfst]; exact hR)
      -- the environment event, pulled back through `S x` by clause 2
      set N := toMeasurable (critLaw d ξ (Field.residualLaw d))
        {e | ¬ (e ∈ critGood d ξ ∧
          ProperSpace (P72Local.envMetricCrit D (Real.sqrt (2 * d)) ξ e f).Space ∧
          (P72Local.envMetricCrit D (Real.sqrt (2 * d)) ξ e f).IsLength ∧
          Rooting.IsLocalWeylModel ξ (RootCompletion.critSingW (Real.sqrt (2 * d)) ξ e f) 0
            (D (Field.envField 0 (brownianPart ξ e))) (P72Local.envMetricCrit D (Real.sqrt (2 * d)) ξ e f))}
        with hNdef
      have hNm : MeasurableSet N := measurableSet_toMeasurable _ _
      have hN0 : critLaw d ξ (Field.residualLaw d) N = 0 := by
        rw [hNdef, measure_toMeasurable]; exact ae_iff.1 henv
      have hNν : ∀ᵐ ω' ∂(ν x), S x ω' ∉ N := by
        have h := hcl2 x (N.indicator 1) (measurable_one.indicator hNm)
        rw [lintegral_indicator_one hNm, hN0, mul_zero] at h
        have e1 : (fun ω' => N.indicator (1 : envSpace d → ℝ≥0∞) (S x ω')) =
            (S x ⁻¹' N).indicator 1 := by
          funext ω'; by_cases hω' : S x ω' ∈ N
          · rw [indicator_of_mem hω', indicator_of_mem (show ω' ∈ S x ⁻¹' N from hω')]
            rfl
          · rw [indicator_of_notMem hω', indicator_of_notMem (show ω' ∉ S x ⁻¹' N from hω')]
        rw [e1, lintegral_indicator_one ((hSm x) hNm), nonpos_iff_eq_zero] at h
        exact measure_eq_zero_iff_ae_notMem.1 h
      have hνx : ν x = μ'.restrict (A x) := by simp only [hνdef, hx, ↓reduceIte]
      rw [hνx] at hNν ⊢
      filter_upwards [ae_restrict_of_ae hR', ae_restrict_of_ae hI, hNν, ae_restrict_mem (hAm x)]
        with ω' h1 h2 h3 h4
      have hEnv : S x ω' ∈ critGood d ξ ∧
          ProperSpace (P72Local.envMetricCrit D (Real.sqrt (2 * d)) ξ (S x ω') f).Space ∧
          (P72Local.envMetricCrit D (Real.sqrt (2 * d)) ξ (S x ω') f).IsLength ∧
          Rooting.IsLocalWeylModel ξ (RootCompletion.critSingW (Real.sqrt (2 * d)) ξ (S x ω') f) 0
            (D (Field.envField 0 (brownianPart ξ (S x ω'))))
            (P72Local.envMetricCrit D (Real.sqrt (2 * d)) ξ (S x ω') f) := by
        by_contra hc
        exact h3 (subset_toMeasurable _ _ hc)
      obtain ⟨he, hprop, hlen, hloc⟩ := hEnv
      have hY : (x, rootedBand P W x ω'.1, rootedField P W x ω'.1) ∈ locSetJ ξ ρ T D cc := hAY x h4
      obtain ⟨-, hcT, hsph⟩ := hY
      have hcT' := abs_le.1 hcT
      refine ⟨h1.2.1, hprop, Real.exp (ξ * (-f₀ 0 - cc x (rootedBand P W x ω'.1) (rootedField P W x ω'.1))),
        ⟨?_, ?_⟩, Metric.ball 0 (2 * ρ), ?_⟩
      · rw [Real.exp_le_exp]
        have h0 : 0 ≤ ξ * (T + |f₀ 0| - f₀ 0 - cc x (rootedBand P W x ω'.1) (rootedField P W x ω'.1)) :=
          mul_nonneg hξ.le (by linarith [le_abs_self (f₀ 0)])
        linarith
      · rw [Real.exp_le_exp]
        have h0 : 0 ≤ ξ * (T + |f₀ 0| + f₀ 0 + cc x (rootedBand P W x ω'.1) (rootedField P W x ω'.1)) :=
          mul_nonneg hξ.le (by linarith [neg_abs_le (f₀ 0)])
        linarith
      · refine localComparison_crit hγ hξ he h2 (Rooting.isLength_transl x h1.1) hloc hlen hρ hfeq
          (fun w hw => ?_)
        rw [Rooting.transl_apply, zero_add]
        refine hsph.trans (csInf_le ⟨0, ?_⟩ (mem_image_of_mem _ ?_))
        · rintro _ ⟨y, -, rfl⟩
          exact (D (rootedField P W x ω'.1)).nonneg _ _
        · rw [mem_sphere, dist_eq_norm, add_sub_cancel_right]
          exact hw
    · have hνx : ν x = 0 := by simp only [hνdef, hx, ↓reduceIte]
      rw [hνx, ae_zero]
      exact Filter.eventually_bot

end Bound

end CriticalCase.CD.Main.RID2

namespace CriticalCase.CD.Main

open ConformalDimension ConformalDimension.Radial ConformalDimension.Graph HigherDimLQGMetric
open CriticalCase.CD.Radial

variable {d : ℕ} [NeZero d] {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {W : WN d → Ω → ℝ} {ξ : ℝ}
  {D : DistRd d → ContMetric d}

set_option linter.unusedVariables false in
/-- **RID2, early-start form** (plan rule D-6; PLAN-CD-ENDGAME step RID2, statement `-- STEP RID2` of the probe, with the
PROBE statements of FS (`hFS`), RLW (`hRLW`), ID (`hID`) and RCB (`hRCB`) as hypotheses, verbatim up to the landed names
`CriticalCase.CD.Rooting.rootedField`, `…rootedBand`, `…rootPath`; TR is not needed). For every `k`, countably many
measurable localizations `G ℓ` (the barrier event at level `L = a + 1` and the localization at level `T = b + 1`,
`ℓ = ⟨a, b⟩`) cover the closed ball `B̄(0, k)` almost surely, and each carries P72's rooted local bound
(`P72.RootedLocalBound`). CD l. 1190–1212. -/
theorem rootedLocalBound_crit_of
    (hFS : ∀ {d : ℕ} [NeZero d] {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {W : WN d → Ω → ℝ}
      [IsProbabilityMeasure P], 2 ≤ d → IsWhiteNoise P W →
      ∀ {L : ℝ}, 0 < L → ∀ {Z : Ω → Measure (Rd d)}, Measurable Z →
      (∀ᵐ ω ∂P, CriticalCase.Chaos.IsBarrierLimit d (Real.sqrt (2 * d)) L
        (CriticalCase.Chaos.bandPathFun P W ω) (Z ω)) →
      ∀ {Q : Measure C(ℝ≥0, ℝ)}, CriticalCase.Prob.IsQL L Q →
      ∀ {Ψ : Rd d → (ℝ × Rd d → ℝ) → DistRd d → ℝ≥0∞},
      (Measurable fun p : Rd d × (ℝ × Rd d → ℝ) × DistRd d => Ψ p.1 p.2.1 p.2.2) →
      ∫⁻ ω, ∫⁻ x, Ψ x (fun p => ConformalDimension.Chaos.bandField P W p.1 p.2 ω)
          (ConformalDimension.Chaos.hbar P W ω) ∂(Z ω) ∂P =
        ENNReal.ofReal L * ∫⁻ x, ∫⁻ q, Ψ x (CriticalCase.CD.Rooting.rootedBand P W x q)
          (CriticalCase.CD.Rooting.rootedField P W x q) ∂(P.prod Q))
    (hRLW : ∀ {d : ℕ} [NeZero d] {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {W : WN d → Ω → ℝ} {ξ : ℝ}
      {D : DistRd d → ContMetric d} [IsProbabilityMeasure P], 2 ≤ d → 0 < ξ →
      IsStrongExpMetric d ξ (Real.sqrt (2 * d)) D → IsWhiteNoise P W →
      ∀ {L : ℝ}, 0 < L → ∀ {Q : Measure C(ℝ≥0, ℝ)}, CriticalCase.Prob.IsQL L Q →
      ∀ᵐ x ∂(volume : Measure (Rd d)), ∀ᵐ q ∂(P.prod Q),
        (D (CriticalCase.CD.Rooting.rootedField P W x q)).IsLength ∧
        ProperSpace (D (CriticalCase.CD.Rooting.rootedField P W x q)).Space ∧
        ConformalDimension.Rooting.IsLocalWeylModel ξ
          (CriticalCase.CD.Rooting.rootFieldDens x (CriticalCase.CD.Rooting.rootPath P W x q)) x
          (D (ConformalDimension.Chaos.hbar P W q.1)) (D (CriticalCase.CD.Rooting.rootedField P W x q)))
    (hID : ∀ {d : ℕ} [NeZero d] {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {W : WN d → Ω → ℝ} {ξ : ℝ}
      {D : DistRd d → ContMetric d} [IsProbabilityMeasure P], 2 ≤ d → 0 < ξ →
      IsStrongExpMetric d ξ (Real.sqrt (2 * d)) D → IsWhiteNoise P W →
      ∃ (S : Rd d → (Ω × C(ℝ≥0, ℝ)) × UnitAddCircle → envSpace d) (f₀ : C(Rd d, ℝ))
        (cc : Rd d → (ℝ × Rd d → ℝ) → DistRd d → ℝ),
        (∀ x, Measurable (S x)) ∧
        (Measurable fun p : Rd d × (ℝ × Rd d → ℝ) × DistRd d => cc p.1 p.2.1 p.2.2) ∧
        (∀ᵐ ω ∂P, Continuous fun x => cc x (fun p => ConformalDimension.Chaos.bandField P W p.1 p.2 ω)
          (ConformalDimension.Chaos.hbar P W ω)) ∧
        ∀ L : ℝ, 0 < L → ∀ Q : Measure C(ℝ≥0, ℝ), CriticalCase.Prob.IsQL L Q →
          (∀ x, ((P.prod Q).prod circleLaw).map (S x) = barrierEnvLaw d Q (Field.residualLaw d)) ∧
          (∀ x, ∀ᵐ q ∂((P.prod Q).prod circleLaw), jInt ξ (S x q) 0 = Lemma71.realJ ξ q.1.2) ∧
          ∀ᵐ x ∂(volume : Measure (Rd d)), ∀ᵐ q ∂((P.prod Q).prod circleLaw),
            ConformalDimension.Rooting.IsLocalWeylModel ξ
              (fun z => RootCompletion.critSingW (Real.sqrt (2 * d)) ξ (S x q) f₀ z +
                cc x (CriticalCase.CD.Rooting.rootedBand P W x q.1)
                  (CriticalCase.CD.Rooting.rootedField P W x q.1))
              0 (D (Field.envField 0 (brownianPart ξ (S x q))))
              (ConformalDimension.Rooting.transl x (D (CriticalCase.CD.Rooting.rootedField P W x q.1))))
    (hRCB : ∀ {d : ℕ} [NeZero d] {ξ : ℝ} {D : DistRd d → ContMetric d}, 2 ≤ d → 0 < ξ →
      IsStrongExpMetric d ξ (Real.sqrt (2 * d)) D → RootCompletion.CritRootContStatement d ξ D)
    [IsProbabilityMeasure P] (hd : 2 ≤ d) (hξ : 0 < ξ)
    (hD : IsStrongExpMetric d ξ (Real.sqrt (2 * d)) D) (hW : IsWhiteNoise P W)
    {M : Ω → Measure (Rd d)} (hMm : Measurable M)
    (hM : ∀ᵐ ω ∂P, CriticalCase.Chaos.IsCritLimit d (Real.sqrt (2 * d))
      (CriticalCase.Chaos.bandPathFun P W ω) (M ω)) :
    ∀ k : ℕ, ∃ G : ℕ → Set (Rd d × Ω), (∀ ℓ, MeasurableSet (G ℓ)) ∧
      (∀ᵐ ω ∂P, ∃ ℓ, ∀ x ∈ Metric.closedBall (0 : Rd d) k, (x, ω) ∈ G ℓ) ∧
      ∀ ℓ, CriticalCase.CD.Main.P72.RootedLocalBound D ξ P
        (fun ω => D (ConformalDimension.Chaos.hbar P W ω)) M (Metric.closedBall (0 : Rd d) k) (G ℓ) := by
  have hγ := CriticalCase.CD.Rooting.gammaCrit_pos hd
  have hγd := CriticalCase.CD.Rooting.gammaCrit_sq d
  have hDm : Measurable D := hD.measurable
  obtain ⟨S, f₀, cc, hSm, hccm, hccc, hIDL⟩ := hID hd hξ hD hW
  -- the deterministic radius and the clipped perturbation (CD l. 1195)
  obtain ⟨ρ, hρ, hρf⟩ : ∃ ρ : ℝ, 0 < ρ ∧ ∀ z : Rd d, ‖z‖ < 2 * ρ → |f₀ z - f₀ 0| ≤ 1 := by
    have hc := f₀.continuous.continuousAt (x := (0 : Rd d))
    rw [Metric.continuousAt_iff] at hc
    obtain ⟨δ, hδ, hδf⟩ := hc 1 one_pos
    refine ⟨δ / 2, by positivity, fun z hz => ?_⟩
    have h := hδf (show dist z 0 < δ by rw [dist_zero_right]; linarith)
    rw [Real.dist_eq] at h
    exact h.le
  set f : C(Rd d, ℝ) := ⟨fun z => max (-1) (min 1 (f₀ z - f₀ 0)), by fun_prop⟩ with hfdef
  have hf1 : ∀ z, |f z| ≤ 1 := fun z => by
    simp only [hfdef, ContinuousMap.coe_mk]
    rw [abs_le]
    exact ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩
  have hfeq : ∀ z : Rd d, ‖z‖ < 2 * ρ → f z = f₀ z - f₀ 0 := fun z hz => by
    have h := abs_le.1 (hρf z hz)
    simp only [hfdef, ContinuousMap.coe_mk]
    rw [min_eq_right h.2, max_eq_right h.1]
  have henv := RID2.ae_envGood (hRCB hd hξ hD) hd hξ hD hf1
  intro k
  have hKc : IsCompact (Metric.closedBall (0 : Rd d) k) := isCompact_closedBall _ _
  refine ⟨fun ℓ => RID2.locG P W ξ ρ D cc (Metric.closedBall (0 : Rd d) k)
      (((Nat.unpair ℓ).1 + 1 : ℕ) : ℝ) (((Nat.unpair ℓ).2 + 1 : ℕ) : ℝ),
    fun ℓ => RID2.measurableSet_locG hd hW ξ ρ hDm hccm hKc _ _, ?_, fun ℓ => ?_⟩
  · -- the localizations cover `B̄(0, k)` almost surely (CD l. 1197–1203)
    filter_upwards [CriticalCase.Chaos.ae_forall_compact_barrier hγ hγd hW,
      CriticalCase.CD.Deficit.ae_jX_crit hd hW hξ, hccc] with ω hbar hJ hcc
    obtain ⟨a, ha⟩ := hbar _ hKc
    obtain ⟨hint, -, -, -, hb⟩ := hJ
    obtain ⟨A, B, hA, hAB⟩ := hb _ hKc
    obtain ⟨Cc, hCc⟩ := hKc.exists_bound_of_continuousOn hcc.continuousOn
    obtain ⟨m, hm, hmK⟩ : ∃ m : ℝ, 0 < m ∧ ∀ x ∈ Metric.closedBall (0 : Rd d) k,
        m ≤ Rooting.sphDist (D (ConformalDimension.Chaos.hbar P W ω)) x ρ := by
      obtain ⟨x₀, hx₀, hmin⟩ := hKc.exists_isMinOn ⟨0, Metric.mem_closedBall_self (Nat.cast_nonneg k)⟩
        (Rooting.continuous_sphDist_right (D (ConformalDimension.Chaos.hbar P W ω)) ρ).continuousOn
      exact ⟨Rooting.sphDist (D (ConformalDimension.Chaos.hbar P W ω)) x₀ ρ,
        Rooting.sphDist_pos _ _ hρ, fun x hx => hmin hx⟩
    obtain ⟨b, hb'⟩ := exists_nat_gt (max B (max Cc m⁻¹))
    have hB : B < b := lt_of_le_of_lt (le_max_left _ _) hb'
    have hCc' : Cc < b := lt_of_le_of_lt (le_max_of_le_right (le_max_left _ _)) hb'
    have hm' : m⁻¹ < b := lt_of_le_of_lt (le_max_of_le_right (le_max_right _ _)) hb'
    refine ⟨Nat.pair a b, fun x hx => ?_⟩
    simp only [Nat.unpair_pair]
    have hT1 : (b : ℝ) ≤ ((b + 1 : ℕ) : ℝ) := by push_cast; linarith
    have hT0 : (0 : ℝ) < ((b + 1 : ℕ) : ℝ) := by positivity
    refine ⟨MinkowskiContent.Chaos.barrier_mono (by push_cast; linarith) subset_rfl ha, ?_, ?_, ?_⟩
    · show RID2.jF ξ (Real.sqrt (2 * d)) x (fun q : ℝ × Rd d => ConformalDimension.Chaos.bandField P W q.1 q.2 ω) ≤
        ENNReal.ofReal ((b + 1 : ℕ) : ℝ)
      rw [RID2.jF_eq_ofReal (fun t _ => (MinkowskiContent.Field.continuous_bandField ω).continuousAt) (hint x)]
      refine ENNReal.ofReal_le_ofReal ?_
      have h := (hAB x hx).2
      exact (h.trans hB.le).trans hT1
    · have h := hCc x hx
      rw [Real.norm_eq_abs] at h
      exact (h.trans hCc'.le).trans hT1
    · have h1 : ((b + 1 : ℕ) : ℝ)⁻¹ ≤ m := by
        rw [inv_le_comm₀ hT0 hm]
        exact hm'.le.trans hT1
      exact h1.trans (hmK x hx)
  · -- each localization carries the rooted local bound
    exact RID2.rootedLocalBound_locG hd hξ hD hW
      (@fun _ hL _ hZm hZ _ hQ _ hΨ => hFS hd hW hL hZm hZ hQ hΨ) (@fun _ hL _ hQ => hRLW hd hξ hD hW hL hQ) hM hSm hccm
      hIDL hf1 hρ hfeq henv hKc (by positivity) (by positivity)

end CriticalCase.CD.Main
